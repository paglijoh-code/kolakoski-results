# Kolakoski results

Verified results on the Kolakoski sequence K = 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, … (the unique sequence over {1, 2},
starting with 1, that equals its own run-length sequence). Most of them bear on Keane's question: does K have
density 1/2? That question remains open.

**Author:** Johnny Paglino.

**How these results were made.** Every result here was discovered with AI research tools, directed by the author.
Each proof was checked by an independent blind AI referee. Every computation was rerun, and each folder's
`check.sh` reproduces it. Each public note was checked line by line against the refereed version, with every
referee repair applied; anything added for readability that the referee did not see is marked in the note. Treat
the notes as preprints: corrections are welcome as GitHub issues.

**Layout.** Each `results/<topic>/<result>/` folder holds:
- `NOTE.md`, a standalone statement and proof;
- `code/` and `check.sh`, if the result is computer-assisted;
- `CHANGELOG.md`.

## Results, in order of importance


### Headline results

Start here. Each one stands alone.

1. **[The discrepancy of K is unbounded](results/discrepancy/range-theorem/NOTE.md)**: The difference between the number of 2s and 1s among K's first N terms is unbounded; its range exceeds log₂log₂N / 6150. The first unconditional growth result of this kind for K.

### Major results

Solid results about K, each with its own note.

2. **[No affine trend fits K's prefix sums](results/discrepancy/no-affine-trend/NOTE.md)**: For every real β, P(n) − βn is unbounded.
3. **[Fit-error rate for K's prefix sums](results/discrepancy/fit-error-rate/NOTE.md)**: The best affine fit to K's prefix sums has error at least ⌊(log₂N)^0.58488⌋·|b − 3/2| for every slope b simultaneously (uses a preprint result of Cassaigne and Henry).

### Supporting and technical results

Conditional criteria, frameworks, and results about relatives of K.

4. **[Address spectra dilate by 3](results/measures/address-spectrum/NOTE.md)**: For complement-symmetric ergodic laws the sorted address spectrum dilates by exactly 3.
5. **[When a regular biased fixed law exists](results/measures/biased-fixed-laws/NOTE.md)**: A regular biased fixed law exists if and only if some double root satisfies three explicit conditions; includes a three-edge lemma. This is a conditional framework.
6. **[Sturmian and tier-3 sibling sequences](results/relatives/sibling-sequences/NOTE.md)**: 63 relatives of K (8 Sturmian, 55 tier-3) satisfy the inheritance hypothesis.

### In preparation

- Density of 2s within 25 ppm of 1/2
- Parity lock is equivalent to morphicity
- An entropy lower bound for K's ancestor histories
- Exact prefix returns
- A barrier theorem for self-reading proofs
- Block discrepancy at most 88 ppm
- Information gap for a nonergodic symmetric measure
- Packing ratio of returns
- A tile-discrepancy criterion for Keane's conjecture

## Citing

Cite a result as: Johnny Paglino, "<title>", kolakoski-results, <folder>, version <tag>,
https://github.com/paglijoh-code/kolakoski-results.

## Licence

Text: CC BY 4.0 (`LICENSE-text`). Code: MIT (`LICENSE-code`).
