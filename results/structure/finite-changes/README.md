# finite-changes: files and how to check

- `NOTE.md`: statements and proofs.
- `code/surgery.py`: builds the finite graph, finds the ten-state core, enumerates every exit, and prints the counts (128, 272, lags, 25 sites, 9 changes) and witnesses.
- `code/collars.py`: recomputes the core, shows there is no five-edge walk outside it, and tabulates the flank lengths of Theorem B.
- `code/brute.py N L`: the referee's independent brute force over smooth words; compares the central pairs found with the records of `surgery.py`.
- `expected/`: expected outputs.
- `check.sh`: reruns all three and compares (about 10 seconds).
