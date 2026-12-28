# Checking the depth test

The depth test of Section 6.5 of the [paper](../paper.pdf) allows each cut to begin inside its first run. This is essential. At q = 167,755,536 in the long K example, the first letters are 22|1|22|1|2|11|22. The raw run lengths begin 212112 and the next run lengths begin 111. Thus this top suffix cannot start at a full boundary for three levels, even though both waits are enormous. The test uses marks.

## What to check

The program [boundary.cpp](../code/boundary.cpp) checks two files by literal expansion. Run `./check.sh` in the parent directory. Each line of [marked.txt](marked.txt) or [loops.txt](loops.txt) gives a string of instructions, a nonempty preperiod A, a nonempty repeating word B, the change in the height of t over one cycle, and the change in the negative height of its fourfold image. Read the instructions from the outside in. Digits 1 and 2 are the colours without deletion. Digits 3 and 4 use colours 1 and 2 with deletion. A deletion is legal only at a doubled first run. The first file covers all marked possibilities through depth 14. The second file uses zero marks through depth 26.

For each accepted string the checker expands A and B separately, lifting the phase of B across A at each step. The length of the input B at each expansion is even, so all phases recur. The checker verifies the two inequalities on the first A and B and checks both cycle gains are nonnegative. Further repetitions are legal. The search that supplied the loops matched forward paths against backwards paths from the same colours. No correctness assumption about this search is needed.

For each remaining child the program tries **both** input letters at every step until it sees a violation. Reaching depth 100 without a violation causes a test failure. The longest legal input in any rejected branch actually has length 12. A rejected parent has no live child, since dropping the innermost operation still leaves an infinite input, and an ultimately periodic input stays ultimately periodic. This proves completeness by induction. See [all totals](../expected/boundary.txt).

| Search | Verified loops | Rejected children | Largest legal tree, nonempty nodes | Maximal legal depth among rejections |
| --- | ---: | ---: | ---: | ---: |
| With marks through depth 14 | 3,025 | 3,911 | 73 | 12 |
| Zero marks through depth 26 | 113 | 65 | 35 | 7 |

The two seventh letters occur among the certified rays at depth 14. Every smooth ray satisfying the top inequality must start 221221. Indeed 22 is forced by positivity, 1 by no triples and 2 by positivity. After 2212 the fifth letter could be 1 only if the sixth were 2 by positivity. The resulting 221212 has run lengths 21111 and after trimming gives 2111, impossible. The sixth letter after 22122 must be 1. Thus the common prefix of all the depth-14 examples is exactly 221221.

## Only for the additional full-boundary restriction

The two surviving strings at depth 19 share the prefix 22122112222221111 of length 17. These colours are necessary for an infinite solution **with every mark zero**. They do not constrain solutions starting inside a higher tile. The [common prefix](prefix.txt) forced by these 17 colours has length 1,636. Start with the empty word w and process the colours c from right to left, replacing w by E_c(w1), where the last 1 is appended as a letter. The next run always contributes at least one symbol, irrespective of its eventual length. This rule preserves a common prefix. If two inputs disagree at their next position, their first differing run lengths are 1 and 2, so the common part grows by exactly that one additional letter. The first 1,434 letters agree with the earlier computation. The exchanged prefix occurs in K at site 40,967,911, in fact for all 1,636 letters. The checker verifies the occurrence and the absence of the original first 1,434 letters within the first 60 million letters. This is neither a hypothesis about all smooth solutions nor an occurrence of the marked configuration of Proposition 2.

## What changes after depth 20

[children.txt](children.txt) supplies thirteen further loops for the seven parents and six children in Appendix A.3. The same direct program checks them and exhausts all legal input prefixes for each of the remaining twenty-two children. The longest legal branch among these rejections has length 6. In particular the first parent is alive at depth 20 but all four extensions fail. Changing only the mark at position 8 in the next two parents changes the unique permitted next colour. The last two rows of the paper’s table force exactly the same two walks, since the suffixes 32 and 11 both force 12. Their unique next pairs are different. See [the check](../expected/boundary.txt).

For the periodic-tail test use [rule.cpp](../code/rule.cpp) and [the full counts](../expected/rule.txt). Run `./check.sh --full`. These counts use a necessary prefix condition. A string counted here need not admit any infinite input satisfying both inequalities. The 96,915 depth-20 prefixes are therefore an upper bound. For every period p from 1 to 20 the code repeats the last p digits, excluding an illegal mark at the join. It reports the number of legal joins, the greatest depth of the first forced violation, and the number failing at that last depth. The 1,685,800 tests count choices of prefix and p, with possible repetitions of the same infinite directive.

At each level retain the final provisional colour, including the first letter of the run whose length is still unknown. Supplying its length a adds a−1 copies of that colour and one letter of the opposite colour. When a new innermost pair has colour c, it forces c if unmarked and c followed by its opposite if marked. If the preceding pair is marked we have already consumed the first c, which must be 2. Feed only these increments through the provisional runs. At the bottom the four ordinary expansions have no provisional runs. Their next colours and the provisional colours are the bits in the program. A table stores the change and minimum of each walk over a piece. This is exactly the same prefix computation as expanding the marked pairs backwards with an extra 1 at every level. The latter calculation was also run independently. It gave the same depth counts and final failure for every period.

Changing the representation sometimes preserves the visible prefix. It cannot always rescue a survivor. For example the depth-10 survivor 2421112134 forces 119 letters. Among all 257 survivors at depth 11, no forced prefix is comparable to it by inclusion. The longest agreement is 93 letters. The checker compares the words themselves, including the possibility that the depth-11 word might be shorter. Thus even if one may change any earlier colour or mark, keeping this 119-letter start is impossible at the next depth.

## A depth-46 certificate

In the 62-digit example in §6.7, the last 16 digits encode the starting part of A. Take 402 letters forced by those digits and append 111121212121. Only the first 46 digits enter the marked tower. [branch.cpp](../code/branch.cpp) expands the 414 letters of A and the 512 ones of B through the inner 29 levels directly. Each input period there has even length. A table for the remaining 17 levels and the four ordinary expansions verifies return of all other phases. Its two signed height minima over the cycle are −1,918 and −28,181, inside the available gains of 42,537 and 99,252. Repetition adds 60,108 and 0. See [the exact outputs](../expected/branch.txt). This certifies every depth up to 46 for Conjecture A. A constant input tail cannot be used unchanged one level higher because it contains triples.

The search for this certificate used the phase state after initial segments of the deeper forced word. It tried short continuations and compared phases before and after a block of equal letters. A return of all 50 phases requires a return in every projection onto the innermost levels. Screening progressively larger projections reduced the number of full expansions. A return alone can lose height. The two gains and the minima along the cycle still have to be checked. The proof uses only the final data, so it does not depend on how the search was pruned.

An earlier certificate at depth 40 on this same branch had both gains strictly positive. This witness has zero net lower gain and still works.

## A two-step rule and a larger smooth example

For each proposed block of two pairs test the forced prefixes of both walks. Among passing blocks maximize the product of the two final margins, with the lexicographically first choice breaking a tie. See §6.8 for the definition and Appendix A.4 for the counterexample. [boundary.cpp](../code/boundary.cpp) checks the trap at depth 24. Its preferred block 24 fails for every infinite input, although both 21 and 22 work.

The first 20 digits of the depth-46 certificate give a more promising start. The rule produced a 68-pair string that gives the smooth-row bound in §6.8. [measure.cpp](../code/measure.cpp) verifies the score without making any assumption about the selection rule. See [the results](../expected/measure.txt). The program builds the inner prefix explicitly, then uses signed gains and prefix minima to handle the outer expansions. It does not have to store a word with trillions of letters.

To replay the two-step search separately, use a compiler with 128-bit unsigned integers. The deep run can take well over half an hour. It is not required for the proof check.

```sh
c++ -std=c++17 -O3 -DDEEP_RULE code/rule.cpp -o build/deep
build/deep
```

The columns give the depth, the chosen digits, and the two margins. This search only tests forced prefixes. Reaching a given depth here does not certify an ultimately periodic input at that depth.

## Repeating a block after a surviving start

The final rows in [rule.txt](../expected/rule.txt) cover all 75 surviving unmarked strings at depths 20 to 26. For each period from one to six, the table counts choices of start and block which pass the forced-prefix test for one block and have a legal join to the next copy. Every such repetition eventually fails. The last column is the latest forced failure for that period. A separate calculation expanded the pairs from the inside out with a provisional 1 at every level. It gave the same six counts and last failures. Neither calculation rules out a choice of a different block each time.

## A phase return alone can fail

Use the 62 digits s in §6.7. For depth k take as A the indicated number of initial letters forced by the suffix starting at position k+1, then append the string in the third column. Use the indicated B repeatedly. Both of these examples return to all their starting phases with both signed gains zero over B. Both fail.

| k | Initial letters | Append | B | Heights after A | Least changes within B |
| --- | ---: | --- | --- | --- | --- |
| 48 | 501 | 12112112111 | 512 copies of 2 | 101,581 and 82,959 | −21,278 and −95,264 |
| 50 | 103 | 22212122121221 | 1,024 copies of 2 | 52,174 and 132,767 | −86,881 and −386,727 |

The coordinates are h in the upper word and −h in the lower word, including its first three letters. At depth 48 the lower coordinate falls to −12,305. At depth 50 the two coordinates have minima −34,707 and −253,960 within the cycle. The search computed these minima by composing signed prefix summaries. To reproduce them in [branch.cpp](../code/branch.cpp), use 18 outer levels, the indicated k, A and B, and replace the last assertion by the appropriate failure comparison. A separate direct rerun confirmed the depth-48 row. The depth-50 row was confirmed later by a second program. Neither enters a positive certificate. This rules out only the listed inputs, not either depth.
