# structure/self-reader-barrier

`NOTE.md` constructs words over {1, 2, 1+2^s} that read themselves literally (their run lengths are their letters), alternate the parity of their run values as the Kolakoski sequence K does, agree with K on any prefix, follow K's binary crossing rule to any fixed depth, and use the third value arbitrarily rarely, with aperiodic rays and, optionally, polynomial factor complexity or an omitted phase block. In all of them the opposite-seed count is linear in the row length at every depth: linearly many cuts with next letter 1 and linearly many with next letter 2 share one infinite parity ray. So any proof that the opposite-seed count of K is subexponential (which, by a reduction from the author's unpublished work, stated in the note as an input, would prove Dekking's conjecture that K contains every smooth word) must use that K's run values are exactly the integers 1 and 2.

The note also proves two facts about K: first returns to a phase of depth n ≥ 2 have square-free name sequences, and the largest phase fibre is at most 3 + 4m·B(L), where m is the opposite-seed count and B(L) = 2 + 2⌈log_{4/3} L⌉.

Only Theorems 1–2 and the three results of §5 are published here. A variant with all long interval means in a narrow window around 3/2, and several conditional tests on K from the same source work, are not part of this release.

`check.sh` (about fifteen seconds; standard-library Python 3) reruns finite sanity checks: the crossing identities of §2 exhaustively at small parameters, random self-readers over {1, 2, Q}, the square list on a prefix of K and inequality (5.2) on rows of K. No proof step depends on them.
