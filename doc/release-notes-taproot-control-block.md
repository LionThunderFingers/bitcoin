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
  Consensus and block validation are untouched.
