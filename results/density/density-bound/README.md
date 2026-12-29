# density-bound: reproducing the certificates

Statement and proof: `NOTE.md`.

The sharper bound for K, [0.49998, 0.50002] (Theorem D), has its own programs, logs and check in [`ppm20/`](ppm20/README.md). This page is about the
two searches behind Theorems A, B and C.

Two exhaustive searches: 28 levels, 15 rows, 50 ppm (Theorems A and B, the prefixes of K), and 26 levels, one row, 100 ppm (Theorem C, every
finite smooth word).
Both were run in full with two separately implemented programs, with equal totals.

## Quick check (about 3.5 minutes on one core, less with three; under 3 GB)

    ./check.sh

It compiles both programs (g++ -O2, OpenMP) and runs them on smaller towers: d = 20, 24, 26 levels with r = d/2 counted
rows and ppm 900, 400, 250, and d = 20, 24 levels with one row and ppm 900, 600 (all 2^d roots, both signs). It checks
1. program A (`code/passage.cpp`) and program B (`code/search.cpp`, independently written) agree exactly on live counts,
   longest length and maximal cost, and both match `expected/small_d*.txt`;
2. chunk additivity: two block ranges of program A sum exactly to the unchunked run;
3. `code/minpair.cpp` reproduces `expected/minpair_h1-16.txt` (minimal expanded length of two input letters; 496 at h = 16);
4. the three smooth-word recognizers agree on small instances (`code/recog.cpp`);
5. with one counted row both signs have equal totals;
6. the logs in `expected/full-run/`: in each program every root is covered exactly once, every part ended by exhaustion, the sums are those of
   `NOTE.md`, and the totals of A and B are equal (`code/smooth_check.py`, no search);
7. the additive constant of Theorem C (`code/ends.cpp`), and Lemma 3 letter by letter on random smooth words.

Exit code 0: all passed; 1: a check failed; 2: nothing failed, but a log is incomplete.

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

## Every smooth word (Theorem C: 100 ppm, d = 26, r = 1, all 2^26 roots, sign +1)

    code/run_smooth_A.sh        # program A, 16 restart-safe chunks, one after the other; about 8 core-hours
    code/run_smooth_B.sh        # program B, 32 chunks; about 17 core-hours

Table 1 GiB; peak about 1.7 GB for A while the table is built, 1.1 GB for B. One sign is enough (NOTE.md, §5). Totals (sums over the chunks):

| program | live nonempty words | longest | max cost B (10⁻⁶ units) |
|---|---:|---:|---:|
| A | 430,005,263,805 | 1399 | 1,600,784,100 |
| B | 430,005,263,805 | 1399 | 1,600,784,100 |

A chunk is a range `BLO` ≤ block < `BHI`. A block of program A is 2^13 consecutive roots (8192 blocks for d = 26), a batch of program B is 2^12 roots
with the same residue modulo 2^14 (16384 batches). So 16 and 32 chunks of 512 cover all roots. The logs of the chunks are collected in
`expected/full-run/smooth_programA.log` and `smooth_programB.log`, without the "hist" lines.

## Parameters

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
* `code/ends.cpp`: largest |#2 − #1| in the expansion of one letter through i ≤ 25 levels.
* `code/smooth_check.py`: checks 6 and 7 above. Standard library only.
* `code/run_full_*.sh`, `code/run_smooth_*.sh`: the long runs.
* `code/recog.cpp`: compares the definition of finite smooth, a generative characterisation, program B's recognizer and
  program A's stack; arguments `NB NT NG NK`. The refereed run used `recog 30 160 64 300` and `recog 1 100 100 300`.
* `expected/`: logged outputs for the checks and the full run.
