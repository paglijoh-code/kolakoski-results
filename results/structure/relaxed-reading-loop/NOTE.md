# A seven-letter obstruction to a relaxed Kolakoski reader

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Consider a reader that may use any previously written site with the required seven-letter suffix and parity, instead of consuming sites in their original order. From the genuine initial singleton inventory, it can mark every smooth word of length at most six and then cycle while omitting the smooth word 2212212. The loop uses 34 reads and 52 writes.

**Status.** The explicit streams and token accounting were checked by an independent AI reader after two corrections. The conclusion concerns the relaxed reader. The actual Kolakoski sequence contains 2212212 at sites 231–237. To check this, start at 122 and for i from 3 onward append as many letters as the value at site i, using 1 at odd i and 2 at even i, until site 237 is written.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Definitions

Words use 1 and 2. A run is a maximal constant block. The derivative records run lengths, dropping an initial or terminal run of length one (once if these coincide). A word is smooth when it can be differentiated to the empty word using only 1 and 2 as run lengths. The omitted word W = 2212212 has successive derivatives 2121, 11, 2 and the empty word, so is smooth.

Number sites from 1 and use inclusive intervals. For any stream S, let L(S,j) be the pair consisting of j modulo 2 and the seven letters ending at j, padding the left with a fixed origin symbol if j < 7. Write e(S,j) for the unit vector of this label. The finite control records each stream's last six letters (with analogous padding), its index parity, and the set of shorter smooth words that have occurred in the read stream. Neither stream may contain W or any nonsmooth seven-letter window.

Initially the read stream is 12, the written stream 122, and inventory is one token L(122,3). For each next read R[i], first consume one available token L(R,i). Then append R[i] copies of the opposite of the last written letter, crediting one token per written site with its label. Thus the colour written is 1 for odd i and 2 for even i. A covering loop returns to the same control with no component of inventory decreased. Such a loop can repeat because every debit available in one traversal remains available at the corresponding step of the next.

## Exact streams

Take R[1..53] as in the table, followed by the period V = R[54..87]. Spaces in the strings are for grouping only.

    V = 212211212212 112 2122112122 122112112

Here Y is the written stream. Each table row expands the read sites shown, alternating colour by the absolute input index. The first two inputs simply account for the prescribed initial 122.

    read sites   R            output sites   Y
      1–10       1221121221      1–15        122112122122112
     11–20       2211211221     16–30        112212112122112
     21–30       2112122112     31–45        112122122112122
     31–40       1121221221     46–60        121121122122112
     41–50       1212212112     61–75        122122112112122
     51–53       112            76–79        1211
     54–60       2122112        80–90        22122112122
     61–65       12212          91–98        12211211
     66–68       112            99–102       2122
     69–78       2122112122    103–118       1121122121121122
     79–87       122112112     119–131       1221121221211

## Access and all marks

**Proof.** The table gives R[1..65] = Y[1..65]. Through read 65 take the token at the very same site. It has already been written, since the total lengths after the first two inputs exceed the input count by one and this excess never decreases. At cut 53 the inventory is exactly the sum of e(Y,j) over j = 54,...,79. At cut 65 it is the sum over j = 66,...,98.

The length-six words starting at 1–9 and 12–20 in R, in order, are

    122112 221121 211212 112122 121221 212212 122122 221221 212211
    211211 112112 121122 211221 112212 122121 221211 212112 121121

This exhausts the length-six possibilities. To see this, reject 111, 222, 12121, 21212, 112211 and 221122, each of which would give a run of length three or three consecutive equal run lengths surviving differentiation. The ten admissible length-four strings are the binary strings without triples. Extending by one with these exclusions gives, in lexicographic order,

    11211 11212 11221 12112 12122 12211 12212
    21121 21122 21211 21221 22112 22121 22122.

These have respectively 1,1,1,2,1,1,2,2,1,1,2,1,1,1 possible last letters on extension to length six, totalling 18. Each length-five string is thus a prefix of a listed length-six word. Their prefixes cover all ten length-four possibilities and all shorter possibilities. All marks have been set by cut 25.

For reads 66–87 take the tokens at sites 78–99 in order. Indeed R[60..87] = Y[72..99] by the table, with even shift 12, so every seven-letter label matches. Sites 78–98 were already present at cut 65. Input 66 writes site 99, which is consumed only at read 87. No debit uses its own credit.

## Window checks

In the table Y has runs of one or two. Its windows’ retained lengths are consecutive in R, which has no triples (both matched read intervals occur in Y). Five retained lengths have sum at least six. At six the sole triple-free choice is 11211, requiring a further site on each side to retain both singleton ends. At seven either a singleton end requires another site or the five are 21112, impossible. Thus five cannot survive in seven sites. A triple-free word of length at most four differentiates to at most two letters (even four singleton runs lose both ends), which always differentiate to empty after finitely many steps.

The only starts of 221221 in Y[1..131] are 8, 35, 53, 62, 80, 89 and 117. In each case the next letter is 1. Thus Y avoids W. Every read window matches a written one by the access check, so both restrictions hold on R too.

## Return and inventory comparison

Both read cuts 53 and 87 are odd and have suffix 112112. The corresponding write cuts 79 and 131 are odd with suffix 221211. All marks persist. The following two equalities from the table certify the comparison of counts, including the six preceding symbols in each case.

    R[48..67] = Y[112..131] = 112112 21221121221211
    R[62..87] = Y[74..99]   = 221211 22122112122122112112

Consequently the debits at 54–67 match credits at 118–131 (shift 64), and those at 68–87 match credits at 80–99 (shift 12). Both shifts preserve parity. These disjoint credit intervals are for comparing multiplicities only. The actual order of payment was checked separately. The exact surplus is the sum of e(Y,j) over j = 100,...,117, a nonnegative vector. At the first departure, read site 66 takes the token from written site 78, although the letters read and written at site 66 differ. Thus control returns after 34 inputs and 52 outputs with every count at least its old value. Repetition gives the claimed path.
