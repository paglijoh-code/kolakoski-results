# entropy-bound: files and how to check

- `NOTE.md`: the standalone note (statement and proof).
- `code/`: programs for the computer-assisted part (Lemma 1 of the note) and for the exact-arithmetic checks.
  - `unweighted_search.cpp`, `unweighted_recheck.cpp`: bound 5926 on the sum of cubed label multiplicities (two implementations).
  - `weighted_search.cpp`, `weighted_recheck.cpp`: weighted bound with constant 3650 (two implementations).
  - `literal_check.cpp`: independent literal-expansion cross-checks on small cases and the witness.
  - `constants_and_witness.py`: exact checks of the exponent 9.87 and the extremal example (sum of cubes 5926).
- `expected/`: the outputs these programs must produce.
- `check.sh`: recompiles with `g++ -O2` and diffs against `expected/`.

## Running time

`bash check.sh` runs a fast subset (about 30 seconds): the constants and witness, the literal cross-checks,
and the weighted search for h = 2..14.

`bash check.sh full` adds the exhaustive searches: the unweighted search and its re-check, the weighted search
for h = 15..18 and the weighted re-check. On a shared 4-core machine under load these took about 17, 13, 6 and
10 minutes respectively (about 45 minutes in total, measured on 4 cores shared with other jobs; memory under 1 GB).
Expected output for every program is in `expected/`.

For h = 18 several roots attain the maximum ratio exactly 3650 and the one printed depends on thread scheduling,
so `check.sh` compares that line without the root.
