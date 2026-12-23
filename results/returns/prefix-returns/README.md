# returns/prefix-returns

`NOTE.md` (version 2): exact return formula and staircase theorem (Sections 1–3), the scans and the bounds R(n) > 125,179,746·n for n > 99,667 and R(n) > 10,811,872,312·n for n > 8,622,646 (Section 4), ice(K) = 16/9 (Section 5), the isolation theorem (Section 6).

**What is computer-assisted.**

| Statement | Computation | Programs |
|---|---|---|
| Theorem 4 | scan of 7·10⁸ cuts | two: `anchor.cpp`, `cross91.cpp` |
| Theorem 4′ | scan to 9.9·10¹⁰ cuts, Section 4.3 | two: `scan35.cpp`, `scan34.cpp` |
| the constants of Theorems 4 and 4′ | Lemma 4.2 | one: `return_bound.cpp` |
| Theorem 6 | search over gap words | one: `isolate.cpp` with `stats91.py` |

`./check.sh` (about 6 minutes, 2 threads, up to 2.3 GB) reruns `control91.py`, `staircase.py`, `return_bound.cpp`, `isolate.cpp`, `stats91.py`, `anchor.cpp` and `proof_checks.py`. For Section 4.3 it runs `orbit.cpp` (the values of P^r(2) and H_j), `scan_bounds.py` (the arithmetic), a test of `scan34.cpp` against direct generation of K, and the first two of its 73 pieces. It compares everything with `expected/`.

**Long runs, each behind an option.**
- `./check.sh --scan34`: the whole scan with the second program, 3.6 hours on two cores, 2.3 GB. Output `expected/scan34_full.log`.
- `./check.sh --scan35`: the first program up to the cut 118,741,535,290, about 45 minutes on four cores, 5 GB. This is enough for the bounds in Theorem 4′. It is not enough for its last statement, that no cut up to 99,012,092,369 has the column 0^∞: that also needs the value J = 40 at the cut 79,161,021,730, and this range shows only J ≥ 36 there. Output `expected/scan35.log`.
- `./check.sh --cross`: the second program for Theorem 4, about 8·10⁹ letters.

The lists of cuts with at least 23 leading zeros are not in the folder. `evaluate.py` prints a digest of the list for each program, and equal digests mean equal lists. `scan35` was run once to the cut 901,999,951,872 (5.2 hours); its list of 108,498 cuts has the digest that `expected/scan34_full.log` gives for that range. After the long run of `scan34` its source was given comments and a second path for processors without AVX-512; both paths were then compared with the stored lists on the first 2.9·10⁹ cuts.
