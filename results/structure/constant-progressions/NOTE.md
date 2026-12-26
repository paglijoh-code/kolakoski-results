# Two exact maxima for constant arithmetic progressions

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** A constant progression in a smooth word selects equal letters at a fixed spacing. At spacing 9 the longest progression has 86 terms. At spacing 27 it has 97 terms. Both bounds are sharp in the Kolakoski sequence. At each spacing the segment spanning the progression is unique up to reversal and exchange of letters.

**Status.** Computer-assisted. Two implementations of the exhaustive search give the same counts. The [reproduction script](check.sh) also tests both occurrences in the Kolakoski sequence. Both search programs came from the same investigation. We make no priority claim.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

**Claim.** Among smooth words on {1,2}, the greatest number of
equal letters at consecutive terms of a progression of step 9
is 86. For step 27 it is 97. Both are attained in K. At each
step there is exactly one maximizing segment up to reversal
and exchange, taking the segment from first to last selected
letter, inclusive.

Here smooth means repeated run-length differentiation stays
in {1,2} until empty, discarding singleton end runs at each
differentiation. Factors of K pass this test. Their derivatives
are factors of the row of run lengths. More generally taking a
factor of a finite smooth word preserves smoothness. A double
at an end of the factor must be a full run since triples are
forbidden, and a singleton there is discarded. Thus the
derivative is a factor of the derivative, and we can iterate.
Reversal and exchanging the two letters preserve smoothness.

## Exhaustion

For step d start at the empty word. At cut i append only a 1
when d divides i. Otherwise try both letters. Stop each branch
as soon as a triple appears in the word or a derivative.
Every candidate after a possible exchange is visited, by
factor closure. In particular no assumption on extendibility
to an infinite word is needed for the upper bound.

| d | maximal terms | length through last selected letter | words starting in 1 at that length | longest surviving prefix | total surviving prefixes incl. empty |
|---:|---:|---:|---:|---:|---:|
| 9 | 86 | 766 | 2 | 774 | 919492 |
| 27 | 97 | 2593 | 2 | 2619 | 14212916 |

The next term would require length 775 or 2620 respectively.
At each step the two maximizing words are distinct reverses.
The four words are in the [full output](expected/direct92.txt).

[direct92.cpp](code/direct92.cpp) is the simplest certificate
generator. It works breadth first, recomputes each derivative
by scanning runs, and terminates when the frontier is empty.
The asserted depth guard aborts on a longer surviving word.
Use the compile command at the top, with assertions enabled.

[ap92.cpp](code/ap92.cpp) is the incremental implementation used
first, with [output](expected/ap92.txt). It maintains the current run
at each derivative level. A second equal symbol commits a 2
immediately. At a change, only a noninitial single commits a 1.
These are exactly the derivative symbols that survive endpoint
trimming. The 64-level limit is a relaxation for the upper bound.
The breadth-first program checks all levels. Counts agree.

## Attainment

Generate K from 122, reading from the third letter onward as
successive run lengths, alternating the appended colour from 1.
The witnesses start at positions 926,016 and 2,597,578, with positions counted from 1. The following Python verifies the two lower bounds independently of the upper-bound searches.

    k = bytearray([1,2,2])
    i = 2
    while len(k) < 2600171:
        k.extend([1 + i%2] * k[i])
        i += 1
    for p,d,m in [(926016,9,86), (2597578,27,97)]:
        assert len({k[p-1+j*d] for j in range(m)}) == 1

This supplies witnesses even if some other finite smooth words
do not occur in K. No asymptotic statement about arbitrary steps
or frequencies on residue classes follows.
