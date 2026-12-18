# density-bound: reproducing the certificate

Statement and proof: `NOTE.md`. Faithfulness table: `FAITHFULNESS.md`.

## Quick check (about 2–4 minutes, under 1 GB)

    ./check.sh

It compiles both programs (g++ -O2, OpenMP) and runs them on smaller towers: d = 20, 24, 26 levels with r = d/2 counted
rows and ppm 900, 400, 250 (all 2^d roots, both signs). It checks
1. program A (`code/passage.cpp`) and program B (`code/search.cpp`, independently written) agree exactly on live counts,
   longest length and maximal cost, and both match `expected/small_d*.txt`;
2. chunk additivity: two block ranges of program A sum exactly to the unchunked run;
3. `code/minpair.cpp` reproduces `expected/minpair_h1-16.txt` (minimal expanded length of two input letters; 496 at h = 16);
4. the three smooth-word recognizers agree on small instances (`code/recog.cpp`).

## Full certificate (50 ppm, d = 28, r = 15, all 2^28 roots)

The tower table has 2^28·2 entries of 8 bytes = 4 GiB; peak memory about 4.2 GB. Use a machine with ≥ 6 GB RAM and 4 cores.

    code/run_full_A.sh 50 4     # program A, four restart-safe chunks per sign; about 1 h per sign
    code/run_full_B.sh 50 4     # program B; about 1.8 h per sign

Both finish with `FULL_RUN_CERTIFIED` / `FULL_RUN_EXHAUSTED` if no word reaches the length cap 2048.
Expected totals (sums over chunks; the original chunk logs, with timing, are in `expected/full-run/`):

| sign | live nonempty words | longest | max cost B (10⁻⁶ units) |
|---|---:|---:|---:|
| +1 | 351,263,364,217 | 977 | 3,588,876,400 |
| −1 | 349,509,639,175 | 1008 | 3,391,681,950 |

Program B's four chunks for sign −1 total 349,509,639,175 as well (longest 1008); its sign +1 run was a single run with
the same total and longest as program A. The files `expected/full-run/programA_*` and `programB_*` are those logs.
(The "hist" lines of program B, a histogram of live words by length, were dropped from the copies.)

Parameters of `passage 28 15 50 2048 28 [sign]`: levels, counted rows, ppm, length cap, log₂ number of roots, optional sign.
The environment variables `BLO`/`BHI` select a block range (chunking); without them the full range is run.
Program B: `search run d r ppm cap logroots sign [B] [samples] [kcheckmax]` (`BLO`/`BHI` give batch ranges).

## Files

* `code/passage.cpp`: program A. Table by bottom-up doubling, 64-bit packed edges (28 bits destination, 22 bits length,
  14 bits signed discrepancy, every pack range-checked), online smoothness stack.
* `code/search.cpp`, `code/smooth.h`: program B. Opposite bit convention, table by composition of a 14-level bottom table with
  literal top words, a different online recognizer, a literal-expansion self-test (`search selftest`), a test against K's own
  columns (`kcheck`) and a positive control on a long prefix of K (`KWALK=1`).
* `code/minpair.cpp`: minimal length of the expansion of two consecutive input letters after h levels.
* `code/recog.cpp`: compares the definition of finite smooth, a generative characterisation, program B's recognizer and
  program A's stack; arguments `NB NT NG NK`. The refereed run used `recog 30 160 64 300` and `recog 1 100 100 300`.
* `expected/`: logged outputs for the checks and the full run.
