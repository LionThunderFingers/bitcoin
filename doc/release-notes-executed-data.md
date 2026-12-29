Policy
------

- The datacarrier count now also counts the bytes of an input that its script
  execution delivered but never used: data pushed to the stack and dropped
  without being read, including witness items the static count cannot see, and
  the pushes and opcodes of a branch the spend did not take. They count toward
  `-datacarriersize`, so a transaction past the limit is refused with
  `txn-datacarrier-exceeded`, and one whose script the count cannot follow is
  refused with `txn-datacarrier-untraceable`. Per-input allowances keep real
  spends at nothing: three hash locks, the first of them free up to 64 bytes of
  preimage and the others up to 32, each against a single script push credited
  up to 32 bytes and only when the lock held, ten key hashes a script names
  rather than pushes, six of those in code that did not run, 16 bytes of
  untaken numbers, 80 bytes of untaken code and 64 bytes of small values. The new
  `-datacarrierexecuted` option (default: 1) turns the extra count off, and
  `-corepolicy` turns it off with `-datacarrierfullcount`, which it needs.
  A refusal after the scripts ran gives in its details (`reject-details` in
  `testmempoolaccept`, and the `sendrawtransaction` error) the bytes counted,
  the limit, and how many of them came from executed data.
  Consensus and block validation are untouched: the count reads the policy
  script-validation pass of mempool acceptance only.
