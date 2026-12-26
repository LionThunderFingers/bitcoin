#!/usr/bin/env python3
# Distributed under the MIT software license, see the accompanying
# file COPYING or http://www.opensource.org/licenses/mit-license.php.
"""Test that merkle path nodes of a taproot control block past -taprootcontrolfreenodes count as datacarrier bytes.

A script-path spend reveals a control block of 33 bytes plus 32 bytes per merkle node. The nodes only have to be
the siblings the output key was built from, so they can be arbitrary data, and nothing else counted them. Each node
past the free depth (default 3) is now charged as 32 datacarrier bytes: the -datacarriersize limit (default 83) and
-datacarriercost apply. The internal key is not charged.

Every script-path spend has the leaf `<real key> CHECKSIG` with a real Schnorr signature, a known shape that charges
nothing by itself, so the whole charge is the control block. The node runs Knots policy defaults (-corepolicy=0
undoes the -corepolicy the test framework adds) and is restarted with the arguments of each check, all of which
use testmempoolaccept on spends of outputs funded once.
"""
from random import randbytes

from test_framework.key import (
    TaggedHash,
    compute_xonly_pubkey,
    generate_privkey,
    sign_schnorr,
    tweak_add_privkey,
    tweak_add_pubkey,
)
from test_framework.messages import (
    COutPoint,
    CTransaction,
    CTxIn,
    CTxInWitness,
    CTxOut,
    ser_string,
)
from test_framework.script import (
    CScript,
    OP_1,
    OP_CHECKSIG,
    OP_RETURN,
    OP_TRUE,
    SIGHASH_DEFAULT,
    TaprootSignatureHash,
)
from test_framework.script_util import script_to_p2wsh_script
from test_framework.test_framework import BitcoinTestFramework
from test_framework.util import (
    assert_equal,
    assert_greater_than,
)
from test_framework.wallet import MiniWallet

FUNDING = 100_000
FEE = 2_000
DEFAULTS = ["-corepolicy=0", "-acceptnonstdtxn=0"]
EXCEEDED = "txn-datacarrier-exceeded"
OP_TRUE_SCRIPT = CScript([OP_TRUE])


def script_path_output(depth):
    """A P2TR output with a tree of `depth` random sibling nodes over the leaf `<key> CHECKSIG`."""
    priv = generate_privkey()
    leaf = CScript([compute_xonly_pubkey(priv)[0], OP_CHECKSIG])
    path = [randbytes(32) for _ in range(depth)]
    internal = compute_xonly_pubkey(generate_privkey())[0]
    h = TaggedHash("TapLeaf", bytes([0xc0]) + ser_string(bytes(leaf)))
    for node in path:
        h = TaggedHash("TapBranch", min(h, node) + max(h, node))
    output_key, negated = tweak_add_pubkey(internal, TaggedHash("TapTweak", internal + h))
    control = bytes([0xc0 | negated]) + internal + b"".join(path)
    return {"spk": CScript([OP_1, output_key]), "leaf": leaf, "priv": priv, "control": control}


class MempoolTaprootControlBlockTest(BitcoinTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self.setup_clean_chain = True
        self.extra_args = [DEFAULTS]

    def fund(self, spks):
        """Pay each scriptPubKey from one confirmed transaction and return the outpoints."""
        funding = self.wallet.create_self_transfer_multi(num_outputs=len(spks), amount_per_output=FUNDING)["tx"]
        for txout, spk in zip(funding.vout, spks):
            txout.scriptPubKey = spk
        funding.rehash()
        self.nodes[0].sendrawtransaction(funding.serialize().hex(), 0)
        self.generate(self.wallet, 1)
        return [COutPoint(int(funding.rehash(), 16), i) for i in range(len(spks))]

    def script_spend(self, inputs, annex=None):
        """One transaction spending each (output, outpoint) by script path with the leaf key."""
        tx = CTransaction()
        tx.version = 2
        tx.vin = [CTxIn(outpoint, nSequence=0xfffffffe) for _, outpoint in inputs]
        tx.vout = [CTxOut((FUNDING - FEE) * len(inputs), script_to_p2wsh_script(OP_TRUE_SCRIPT))]
        spent = [CTxOut(FUNDING, out["spk"]) for out, _ in inputs]
        tx.wit.vtxinwit = [CTxInWitness() for _ in inputs]
        for i, (out, _) in enumerate(inputs):
            sighash = TaprootSignatureHash(tx, spent, SIGHASH_DEFAULT, i, scriptpath=True, leaf_script=out["leaf"], annex=annex)
            stack = [sign_schnorr(out["priv"], sighash), bytes(out["leaf"]), out["control"]]
            tx.wit.vtxinwit[i].scriptWitness.stack = stack + ([annex] if annex is not None else [])
        return tx

    def simple_spend(self, outpoint, spk, witness_stack_fn):
        tx = CTransaction()
        tx.version = 2
        tx.vin = [CTxIn(outpoint, nSequence=0xfffffffe)]
        tx.vout = [CTxOut(FUNDING - FEE, script_to_p2wsh_script(OP_TRUE_SCRIPT))]
        tx.wit.vtxinwit = [CTxInWitness()]
        tx.wit.vtxinwit[0].scriptWitness.stack = witness_stack_fn(tx, [CTxOut(FUNDING, spk)])
        return tx

    def check(self, tx, accepted, reason=None, details=None):
        res = self.nodes[0].testmempoolaccept([tx.serialize().hex()])[0]
        if accepted:
            assert res["allowed"], f"expected accepted, got {res}"
        else:
            assert not res["allowed"], "expected refused, got accepted"
            if reason is not None:
                assert_equal(res["reject-reason"], reason)
            if details is not None:
                assert_equal(res["reject-details"], f"{reason}, {details}")

    def restart(self, *args):
        self.restart_node(0, DEFAULTS + list(args))

    def run_test(self):
        self.wallet = MiniWallet(self.nodes[0])
        self.generate(self.wallet, 160)

        # Outputs. One per depth 0..7, a second at depth 5 and one at depth 3 for the two-input spends, a
        # key-path P2TR, a P2WSH, two annexed spends, and three at depth 4 that are sent to the mempool.
        depth_out = {d: script_path_output(d) for d in range(8)}
        out5b, out3b = script_path_output(5), script_path_output(3)
        annex0, annex6 = script_path_output(0), script_path_output(6)
        weight_outs = [script_path_output(4) for _ in range(3)]
        four_outs = [script_path_output(4) for _ in range(3)]
        keypath_priv = generate_privkey()
        internal = compute_xonly_pubkey(keypath_priv)[0]
        keypath_spk = CScript([OP_1, tweak_add_pubkey(internal, TaggedHash("TapTweak", internal))[0]])
        fullcount_out = script_path_output(7)  # sent to the mempool under -datacarrierfullcount=0
        wsh_spk = script_to_p2wsh_script(OP_TRUE_SCRIPT)

        spks = ([depth_out[d]["spk"] for d in range(8)] + [out5b["spk"], out3b["spk"], annex0["spk"], annex6["spk"]]
                + [o["spk"] for o in weight_outs] + [o["spk"] for o in four_outs] + [keypath_spk, wsh_spk, fullcount_out["spk"]])
        points = iter(self.fund(spks))
        depth_pt = {d: next(points) for d in range(8)}
        pt5b, pt3b, pt_a0, pt_a6 = (next(points) for _ in range(4))
        weight_pts = [next(points) for _ in range(3)]
        four_pts = [next(points) for _ in range(3)]
        pt_key, pt_wsh, pt_fullcount = next(points), next(points), next(points)

        spend = {d: self.script_spend([(depth_out[d], depth_pt[d])]) for d in range(8)}
        two_5_5 = self.script_spend([(depth_out[5], depth_pt[5]), (out5b, pt5b)])
        two_5_3 = self.script_spend([(depth_out[5], depth_pt[5]), (out3b, pt3b)])
        three_4 = self.script_spend(list(zip(four_outs, four_pts)))
        op_return = CTxOut(0, CScript([OP_RETURN, bytes(20)]))  # 22 byte script, counted in full
        depth4_opreturn = self.script_spend([(depth_out[4], depth_pt[4])])
        depth4_opreturn.vout.append(op_return)
        depth5_opreturn = self.script_spend([(depth_out[5], depth_pt[5])])
        depth5_opreturn.vout.append(op_return)
        for tx, out, point in ((depth4_opreturn, depth_out[4], depth_pt[4]), (depth5_opreturn, depth_out[5], depth_pt[5])):
            # outputs changed: sign again
            tx.wit.vtxinwit[0].scriptWitness.stack[0] = sign_schnorr(out["priv"], TaprootSignatureHash(tx, [CTxOut(FUNDING, out["spk"])], SIGHASH_DEFAULT, 0, scriptpath=True, leaf_script=out["leaf"]))
        annex = bytes([0x50]) + randbytes(20)
        annexed0 = self.script_spend([(annex0, pt_a0)], annex=annex)
        annexed6 = self.script_spend([(annex6, pt_a6)], annex=annex)

        def sign_keypath(tx, spent):
            tweaked = tweak_add_privkey(keypath_priv, TaggedHash("TapTweak", internal))
            return [sign_schnorr(tweaked, TaprootSignatureHash(tx, spent, SIGHASH_DEFAULT, 0))]
        keypath = self.simple_spend(pt_key, keypath_spk, sign_keypath)
        p2wsh = self.simple_spend(pt_wsh, wsh_spk, lambda tx, spent: [bytes(OP_TRUE_SCRIPT)])

        def accepts(args, accepted, rejected=()):
            """Restart with args, then every depth in accepted passes and every one in rejected is EXCEEDED."""
            self.restart(*args)
            for d in accepted:
                self.check(spend[d], True)
            for d in rejected:
                self.check(spend[d], False, EXCEEDED)

        self.log.info("defaults: depth 0..3 free, 4 and 5 charged 32 and 64 under the 83 byte limit, 6 and 7 refused")
        accepts([], range(6), (6, 7))

        self.log.info("the refusal says how many of the bytes came from control blocks")
        self.check(spend[7], False, EXCEEDED, "128 > 83, 128 from taproot control blocks")

        self.log.info("two inputs add up: depth 5 + 5 is 128 bytes, depth 5 + 3 is 64")
        self.check(two_5_5, False, EXCEEDED, "128 > 83, 128 from taproot control blocks")
        self.check(two_5_3, True)

        self.log.info("three inputs at depth 4 are 96 bytes, and an OP_RETURN output shares the 83 byte limit")
        self.check(three_4, False, EXCEEDED, "96 > 83, 96 from taproot control blocks")
        self.check(depth4_opreturn, True)
        self.check(depth5_opreturn, False, EXCEEDED, "86 > 83, 64 from taproot control blocks")

        self.log.info("key-path and P2WSH spends are not charged, even where nothing is allowed")
        self.restart("-datacarriersize=0")
        self.check(keypath, True)
        self.check(p2wsh, True)

        self.log.info("an annex is still refused as before, and does not hide the control block")
        self.restart()
        self.check(annexed0, False, "bad-witness-taproot-annex")
        self.check(annexed6, False, EXCEEDED)

        self.log.info("-datacarriersize=0: depth 3 is free, depth 4 is refused")
        accepts(["-datacarriersize=0"], (0, 3), (4, 5, 6, 7))

        self.log.info("-datacarriersize=32 takes depth 4 (32 bytes), =31 does not")
        accepts(["-datacarriersize=32"], (3, 4), (5, 6, 7))
        accepts(["-datacarriersize=31"], (3,), (4, 5))

        self.log.info("-datacarrier=0 leaves no room for a charge at all")
        accepts(["-datacarrier=0"], (3,), (4,))

        self.log.info("-taprootcontrolfreenodes=7: depth 7 is free")
        accepts(["-taprootcontrolfreenodes=7"], range(8))
        self.check(two_5_5, True)

        self.log.info("-taprootcontrolfreenodes=7 with a limit of 0 still takes depth 7, and 6 free nodes charges depth 7 at 32")
        accepts(["-taprootcontrolfreenodes=7", "-datacarriersize=0"], (7,))
        accepts(["-taprootcontrolfreenodes=6", "-datacarriersize=32"], (6, 7), ())
        accepts(["-taprootcontrolfreenodes=6", "-datacarriersize=31"], (6,), (7,))

        self.log.info("-taprootcontrolfreenodes=0: depth 1 costs 32 bytes")
        accepts(["-taprootcontrolfreenodes=0", "-datacarriersize=32"], (0, 1), (2, 3))
        accepts(["-taprootcontrolfreenodes=0", "-datacarriersize=31"], (0,), (1,))

        self.log.info("-taprootcontrolfreenodes=128 and above never charges")
        accepts(["-taprootcontrolfreenodes=128", "-datacarriersize=0"], range(8))
        accepts(["-taprootcontrolfreenodes=4294967295", "-datacarriersize=0"], range(8))

        self.log.info("-corepolicy=1 does not charge")
        self.restart_node(0, ["-corepolicy=1"])
        self.check(spend[7], True)
        self.check(two_5_5, True)

        self.log.info("extra weight: a charged byte adds -datacarriercost - 1 weight units to the mempool vsize")
        for idx, (args, per_byte) in enumerate((
            ([], 4),                        # the default: 1 vbyte per data byte, 4 weight units
            (["-datacarriercost=2"], 8),
            (["-datacarriercost=0.25"], 1),  # one weight unit per byte: no extra weight
        )):
            self.restart(*args)
            tx = self.script_spend([(weight_outs[idx], weight_pts[idx])])
            self.nodes[0].sendrawtransaction(tx.serialize().hex(), 0)
            extra = 32 * (per_byte - 1)  # CalculateExtraTxWeight: 32 charged bytes x (weight per data byte - 1)
            expected = (tx.get_weight() + extra + 3) // 4
            got = self.nodes[0].getmempoolentry(tx.rehash())["vsize"]
            self.log.info(f"  {args or 'defaults'}: vsize {tx.get_vsize()}, extra weight {extra}, expected {expected}, mempool {got}")
            assert_equal(got, expected)
            if extra:
                assert_greater_than(got, tx.get_vsize())
            else:
                assert_equal(got, tx.get_vsize())
            self.generate(self.wallet, 1)

        self.log.info("-acceptnonstdtxn=1 and -acceptnonstddatacarrier=1 do not turn the charge off")
        accepts(["-acceptnonstdtxn=1"], (3,), (7,))
        accepts(["-acceptnonstddatacarrier=1"], (3,), (7,))

        self.log.info("-datacarrierfullcount=0 keeps the weight but not the limit: depth 7 is accepted and still grows the vsize")
        self.restart("-datacarrierfullcount=0")
        self.check(spend[7], True)
        tx = self.script_spend([(fullcount_out, pt_fullcount)])
        self.nodes[0].sendrawtransaction(tx.serialize().hex(), 0)
        extra = 4 * 32 * 3  # 4 nodes past the 3 free ones x 32 bytes x (default 4 weight units per data byte - 1)
        expected = (tx.get_weight() + extra + 3) // 4
        got = self.nodes[0].getmempoolentry(tx.rehash())["vsize"]
        self.log.info(f"  vsize {tx.get_vsize()}, extra weight {extra}, expected {expected}, mempool {got}")
        assert_equal(got, expected)
        assert_greater_than(got, tx.get_vsize())
        self.generate(self.wallet, 1)

        self.log.info("-notaprootcontrolfreenodes means no free nodes: depth 1 costs 32 bytes")
        accepts(["-notaprootcontrolfreenodes", "-datacarriersize=32"], (0, 1), (2, 3))
        accepts(["-notaprootcontrolfreenodes", "-datacarriersize=31"], (0,), (1,))

        self.log.info("an invalid -taprootcontrolfreenodes stops the node at startup")
        self.stop_node(0)
        for bad in ("-1", "abc", "", "1.5", "3x", "4294967296"):
            self.nodes[0].assert_start_raises_init_error(
                extra_args=DEFAULTS + [f"-taprootcontrolfreenodes={bad}"],
                expected_msg=f"Error: Invalid -taprootcontrolfreenodes value '{bad}': must be an integer from 0 to 4294967295",
            )


if __name__ == '__main__':
    MempoolTaprootControlBlockTest(__file__).main()
