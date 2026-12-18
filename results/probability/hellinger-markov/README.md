# hellinger-markov: files and how to check

- `NOTE.md`: statement and proof.
- `code/hellinger.py`: checks the exact identities of the proof on a nonreversible three-state chain, the two deterministic inequalities, and the Hellinger losses of the counterexample.
- `code/maximal.py`: the referee's direct evaluation of the deterministic sums in the maximal bound, on many test sequences.
- `expected/`: expected outputs.
- `check.sh`: reruns both and compares (about 2 seconds).
