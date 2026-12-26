Policy
------

- The datacarrier count now also counts the merkle path of a taproot
  script-path spend. Each node of a control block past the first
  `-taprootcontrolfreenodes` (default: 3) counts as 32 bytes toward
  `-datacarriersize` and is weighted by `-datacarriercost`. No script-path
  spend on mainnet in blocks 973074 to 983906 used more than 3 nodes. The
  internal key is not counted. Only native P2TR inputs with a well-formed
  control block size are counted. `-notaprootcontrolfreenodes` charges every
  node, a value of 7 or more never charges, and `-corepolicy` sets it to 128.
  A refusal's details (`reject-details` in `testmempoolaccept`, and the
  `sendrawtransaction` error) give the bytes counted, the limit, and how many
  of them came from control blocks. Consensus and block validation are
  untouched.
