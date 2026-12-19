# marked-repetitions: files and how to check

- `NOTE.md`: statements and proofs.
- `code/ten.py`: reruns the parity table of the hand proof that equal columns are at least 10 apart, checks formula (6), and lists every short candidate word with the reason it is excluded.
- `code/sixteen.py CAP`: the exhaustive search over all smooth words of length up to 15 and all colour paths, proving that equal columns are at least 16 apart (computer-assisted); also lists the length-16 words that survive to depth CAP.
- `code/squares.py PMAX`: all squares among smooth words with root length up to PMAX, and why none can be marked.
- `code/kcheck.py`: checks on a prefix of K (squares, least distance between equal columns, near-containments and margins of parallel pairs) and the {1,3} control.
- `expected/`: expected outputs.
- `check.sh`: reruns all four and compares (about 1.5 minutes).
