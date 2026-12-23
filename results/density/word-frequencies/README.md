# density/word-frequencies

`NOTE.md`: explicit bounds for the lower and upper frequency in the Kolakoski sequence K of every word of length at most 38, around the value predicted by Dekking; the same, slightly wider, for every long smooth word. Consequence: every smooth word of length at most 38 occurs in every long enough smooth word, with at least 84 % of the expected frequency.

- Words with second derivative of length at most 1 (all lengths up to 6): by hand, from the public computer-assisted letter bounds in `../density-bound` and `../block-discrepancy`.
- Longer words: 30 exhaustive searches, valid for every long smooth word, and 44 for the better constants in K at depths 3 and 4.
- Parity: a window of at most 25 letters of K, seen at a uniform place, gives the parity of this place with probability at most 0.535 in the limit (Corollary 2).
- Structure: at depth k, 2^(k−1) independent signed sums decide the difference between the counts of the words and their complements.

**Not claimed:** that any word has a frequency in K; anything about words of length 39 or more.

## Quick check

    ./check.sh

About two minutes on one core (2.1 GHz), below 0.5 GB. Needs g++ (C++17) and Python 3 with the standard library only. It runs

1. the letter searches published in `../density-bound` for 20 and 24 levels (four runs), with the program of this note;
2. the counts of that program against rows written out letter by letter;
3. all 74 searches of the shorter list (20 levels), comparing live words, longest live word and largest cost;
4. the tables from both lists, and `code/audit.py`, which rebuilds the classes, the coverage of all words, the bounds by hand, both tables and the bounds of Corollary 2 from the statements of the note without importing the other files.

The searches of the longer list (24 levels) are not rerun by `check.sh`; only the arithmetic based on them is. The 30 with one row and four of the 44 with twelve rows were repeated in full by `code/second.cpp`, see §10 of the note.

## Longer run

    g++ -std=c++17 -O3 code/passage.cpp -o passage
    python3 -B code/certificates.py ./passage expected/cert_d24.txt

About 60 to 150 seconds for each line with 24 levels, one core, 0.3 GB. The lines are independent and can be split over several files.

## Files

- `code/passage.cpp`: the search. `code/words.py`: derivatives, depth, class of a word.
- `code/second.cpp`: the separately implemented program; its first lines say how to run it on either list (about 3 minutes for the shorter one, 6 minutes per line for the longer one). `check.sh` does not run it.
- `code/certificates.py`: reruns a list. `code/table.py`: intervals from a list, by length or (`--classes`) for each class; `--parity`: the bounds of Corollary 2.
- `code/literal.py`, `code/audit.py`: tests. `code/update_note.py`: rewrites the generated tables of the note.
- `expected/cert_d20.txt`, `expected/cert_d24.txt`: the shorter and the longer list. One line: word, rows counted, sign, levels, constant in ppm, live words, longest live word, largest cost · 10⁶.
- `expected/parity_d20.txt`, `expected/parity_d24.txt`: bounds for guessing one, two or three parities from a window.
- `expected/classes_d20.txt`, `expected/classes_d24.txt`: both intervals for each of the 364 classes, named by a shortest word. All words of a class have the same interval.
