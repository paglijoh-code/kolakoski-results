# Parity palindromes and Dekking’s conjecture

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Retain the 2s of K and record their position parities. This binary record has arbitrarily long odd palindromes exactly when K contains every smooth word. The central position can vary, and the record discards all physical spacings.

**Status.** The implication through physical realignment was independently read using the finite event-decoding certificate. The decoder source and output are included. The theorem leaves the occurrence of arbitrarily long palindromes open.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## 1. The parity of successive 2s

K=122112… is the one-sided sequence equal to its own list of run lengths. Positions start at one. For a finite word, take its run lengths and delete any singleton runs at the two ends, deleting a lone singleton just once. A word is smooth if iteration reaches the empty word while staying over {1,2}.

Let Q list the parities of the one-based positions of the successive 2s of K. An odd palindrome of radius r consists of one central event and r pairs of events at equal distances in the event index with equal signs. Physical gaps are unrestricted.

> **Theorem.** K contains every finite smooth word if and only if Q has arbitrarily long odd palindromes.

Let X consist of the two-sided words whose iterated full run lists stay over {1,2}. Let Y consist of two-sided limits centred at positions tending to infinity in K. Run-length derivatives of rows in Y lie in Y, since the corresponding finite words can be realized in K with arbitrarily large margins and complete runs.

The proof uses this finite decoding result. Mark a row by indexing its events in increasing order by the integers. Two marked rows in X with identical complete Q records agree after physical alignment except possibly for one interval. After trimming common ends the possible replacements are 112/211, 11212/21211 and 112112/211211. No complete Q record is periodic. The [bundled program](code/decodeevents.py), run by [check.sh](check.sh) against [the recorded output](expected/decodeevents.txt), gives the finite exclusions for the result. Its second, mixed-pair mode checks a companion code used in the same source proof.

### Finite event checks and the single-change deduction


For the companion record M, divide a row into disjoint adjacent pairs on a fixed grid. Record only the mixed pairs, using the first letter of each as its sign. In Q the distance between events is at most three. In M there are at most two intervening pure pairs, since three consecutive pure pairs must alternate their colors and would give three consecutive lengths 2 in the derivative. Thus M gaps are at most six. At fixed grid and signs the intervening letters are forced once the gaps are specified. In Q they are 1s. In M the pure pairs must alternate starting with the first letter of the preceding mixed pair, by no triples.

The program uses an upper language containing every length-n factor of a row in X or of K. Start with triple-free words through length four. Take q<n parent letters beginning with the run containing the first site, expand in both colors, and allow offsets from zero to the first run length minus one. The inequality q+floor(q/3)>=n+1 suffices. At n=5,6 the program checks each candidate's actual length with q=n-1. Induction on n proves coverage, including factors of the one-sided K. The same reasoning covers reflected and complemented factors. Extra candidates cannot invalidate an exclusion.

For Q use 56 consecutive events, for M use 52. The program starts its physical word at the first event, with respectively 122 and 188 letters. It checks that these suffice in every case. For Q the initial parity can be normalized since the entire sign word is then determined up to a common negation. Group the records by their visible signs. Consider disagreements at the middle gap between events r-1 and r in zero-based notation, r=28 or 26.

In every such comparison exactly two gaps differ in the entire record. The differences cancel in their sum. The two affected gaps are at event-index distance 1 or 2 for Q and 2 or 3 for M. All changed physical sites are between the start of the first affected gap and the event ending the second gap, counted with the event itself. The printed columns after the two strings are the event-index distance, the first changed site's offset from the event beginning the first affected gap, and the comparison count. The offset is 1 for Q and 2 or 3 for M. These facts include comparisons made with the two records interchanged.

In a complete comparison, applying the middle-gap result at each differing gap partitions the differing gaps into disjoint pairs. The partner sees the same pair since it too sees exactly two differences. The last affected gap of one pair and first of the next are at least r gap indices apart. Align at any event outside such a pair, giving one alignment for the entire exterior of all the pairs since each pair's length changes sum to zero. Distances between successive physical change starts are at least 28 for Q and at least 2 times 26 minus one, or 51, for M.

### Why multiple changes cannot survive

A change u / v of the above type has equal flanks across the two rows. With at least three common letters at each end, the run containing the letter immediately before u begins there, because one of the differing letters continues it and triples are forbidden. The same argument at the far end gives an entire run ending at the first common site. Read these complete runs, using the extra letter at each end. The two decoded words have equal length. The program gives their unique unordered type by index in the list 'pairs'. Specifically, indices 0,1,2 are the three cyclic changes

    122 / 221,    11212 / 21211,    12112 / 21121.

They map into themselves as a set. All Q changes become cyclic within two steps, all M changes within three. The finite check with three-letter collars uses only the upper language. Because the decoded replacements have equal lengths, the common pieces between them stay synchronized. This observation is needed when decoding a whole string of changes at once.

The distance d between successive starts becomes k, the number of complete runs from the run starting just before one change up to the run starting just before the other. By no triples on the derivative,

    k+floor(k/3) <= d <= 2k-floor(k/3),    k >= ceil((3d-2)/5).

Thus the initial lower bounds 28 and 51 give respectively 28 -> 17 -> 10 and 51 -> 31 -> 19 -> 11 as valid, possibly rounded down, lower bounds. The flanks between changes suffice at each step.

Here is the crucial short-distance exclusion. For two cyclic changes with successive starts at distance d between 10 and 19 inclusive, and five common letters before the first and after the last, the possible paired factors form the empty set. The check tries both orientations of each of the three changes independently, with the intervening letters identical. It does not impose a match between the left flank and the right flank.

On complete rows, if two or more cyclic changes remain, their successive distances are therefore at least 20. Decode again. Every distance remains at least ten, so there are again at least five matching letters between changes. Every individual distance strictly decreases. Tracking two successive changes now gives a contradiction. This proves the single-change assertion.

### Aperiodicity of the event record

If the complete sign record were periodic, compare a lift with itself moved by a period in event indices. The single-change result makes the physical gaps equal outside finitely many events, after realignment. The gaps would be eventually periodic, hence so would the row of letters. If any smooth row had an eventually periodic tail, choose the least positive tail period among all such rows and take run lengths. A nonalternating period gives strictly fewer runs than sites, and an alternating period gives a constant run-length tail. Each case contradicts smoothness or minimality of the period.

## 2. Where the middle event goes

Take a two-sided limit x about the middle 2s of the palindromes.
The events are at positions p_i, i in ℤ, with p₀=0 and p_i
congruent to p_{−i} modulo two. Thus x and its reflection about
zero have the same complete Q record with the same event indexing.
The decoding lemma of §1 allows a **physical realignment**. There is an integer D
such that x(j) and x(D−j) agree except possibly on one finite
interval. The possible trimmed differences are

    112 / 211,     11212 / 21211,     112112 / 211211.

We check the registration explicitly. On the far right the two
increasing lists of 2 positions agree, up to an index offset r:

    p_i = D − p_{−(i+r)}    for all sufficiently large i.

Reducing modulo two, the sign at i+r is the sign at i with
the same fixed flip D mod 2. A nonzero r makes this sign tail
periodic with period 2|r|. This is impossible: translating a
periodic tail to the centre and taking a two-sided limit would
give a periodic complete Q record, excluded by the decoding lemma.
Thus r=0 and D is even. The same identity holds on the far left
by reflection.

If the comparison is exact, the identity extends to all events
by their order. In particular D=0 and x is symmetric about the
central 2. Otherwise the shortest interval of disagreement is
preserved by j↦D−j. On each exterior the corresponding events
have opposite indices, since reflection matches them from the
far end right up to the interval. Hence the set of indices in
the interval is invariant under i↦−i and is a nonempty consecutive
block. It contains an **odd** number of events. Each word in the last two
displayed pairs has two 2s. Only 112 / 211 remains.

## 3. Both cases give a complemented K tail

In the exact case the central 2 is a singleton. Its run list
is symmetric about a 1 and every higher run list has the same
property. These higher rows must be the reflection Z of K about
its first site: expand the central 1 and right neighbour 2 with
centre colour 1 through arbitrarily many levels, recovering the
growing prefixes of K. Thus x is CZ, where C exchanges 1 and 2.

In the remaining case compare the two rows through the central
112 / 211. Both neighbours are 2 by exclusion of triples, and
the enlarged blocks consist of complete runs. Their run lists
are 122 / 221. These new centres have both neighbours 1 and
differentiate to the same pair in reverse order. At all heights
these comparisons agree on their exterior. Let A_n be the
common right tail immediately after the centre at depth n≥1.
If E_c expands a run list starting with colour c, then

    A_n = 1 E₂(A_{n+1})             (n≥1).

Indeed the adjoining 1 finishes the enlarged central block and
the next run has colour 2. Each substitution increases agreement
length by at least one, so the entire system has at most one
solution. Let T=K₃K₄… . Run 3 begins at site 4, whence
T=2 E₁(T) and E₂(1T)=T. Therefore A_n=1T at every n≥1.
At the original centre the common right tail instead equals

    2 E₁(A₁) = C(1T).

In particular Y contains a row with a complemented tail of K.
The step from the system of tail equations to its unique solution
matters. One need not assume that the original row repeats in
its derivative tower.

Every Y word occurs far enough out in K to be complemented by
that tail. Thus the language of Y is complement closed. It
contains both letters, doubles and turns by the run rule.
For any longer smooth word its shorter trimmed derivative occurs
in Y by induction, hence arbitrarily far along K. Expanding
those occurrences in K gives the word or its complement, using
adjacent runs for any trimmed singletons. One choice occurs
arbitrarily far out and therefore lies in Y. Closure supplies
both. This proves Dekking.

Conversely CZ is smooth since Z has run list Z. With full
language every centred window of CZ occurs in K. Its paired 2s
are equidistant from a central 2, so their position parities
match, giving odd Q palindromes of unbounded length.
