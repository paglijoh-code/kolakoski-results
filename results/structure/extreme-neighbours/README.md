# Lopsided long words force two extreme neighbours

The note gives sufficient conditions for uniform balance of smooth words over {1,2}. If two near-maximal biases of the same sign rarely occur in neighbouring expansions of a 22, then all long smooth words are balanced. A second criterion uses intervals of heights with no such pair.

Theorem 5 bounds a weighted sum over heights with no such pair when uniform balance fails. In particular, a bounded ratio between longest and shortest tiles would force these heights to be finite. The hypotheses are open.

The main counting arguments and the weighted estimate are by hand. The strongest numerical constants import the computer-assisted density bound. Run `./check.sh` to verify the ratios through height 20. Run `./check.sh --full` for heights through 30. The two largest tables together require about 9 GiB. Both commands require a C++17 compiler.
