# A change of direction and Dekking’s conjecture

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** A deterministic path through certain even sites of the Kolakoski sequence chooses left or right at each step. Arbitrarily long strings of left choices followed by a right choice are equivalent to the occurrence of every smooth word. The same holds with the directions reversed. Without a required change of direction, arbitrarily long constant strings characterize two particular rows in the hull.

**Status.** Both equivalences are proved without a bound on the number of failed returns. Whether such strings occur for unbounded lengths remains open.

**Disclosure.** Developed with AI research tools directed by the author. An independent blind reviewer checked the arguments, including the reverse direction for prescribed choices.

## 1. The path

K starts 122112 and lists its own run lengths. Write P(e) for the sum of the first e letters, λ=P−1 and ρ=P+1. Let E consist of the even sites e at which Kₑ=1 and P(e) is odd. Run e is a singleton 2. Its neighbours λ(e) and ρ(e) are even sites carrying 1. Their prefix sums differ by three, so exactly one neighbour belongs to E. Call it G(e), and record L if it is λ(e), R if it is ρ(e). Iterating G gives a strictly increasing path since every e in E exceeds 2. For example, the first step from 10 goes to 14.

Write H for K beginning at site 3 and Hₙ for its length-n prefix. Then H starts with 2 followed by alternating runs of lengths H starting in colour 1. This follows by reading from the last letter of run 2. Thus a stretch of H of length n immediately after e extends at an L step to a stretch of length 1 plus the letter sum of Hₙ immediately after G(e). The corresponding rule at R reads backwards before the site. Both length recursions start at zero.

We use [Reading the Kolakoski sequence from right to left, §§6.2–6.3](../three-predecessors/NOTE.md), including Proposition C2 and its remark. A smooth word admits repeated run-length reading over 1 and 2 after trimming incomplete end runs. Dekking’s conjecture here means that K contains every smooth word. The two-sided hull X_K consists of rows all of whose finite factors occur arbitrarily late in K. Reading complete runs at a boundary preserves membership, because a list of runs can be recovered from its expansion with one framing letter on either side. Recurrence of a one-sided word means every prefix occurs arbitrarily late.

## 2. What unbounded choice runs mean, with no row assumption

Let [w] denote rev(H) w H, up to translation. The following three conditions are equivalent.

* For every m an E path starts with m choices L.
* For every m an E path starts with m choices R.
* Both [11221] and [12211] belong to X_K.

A run may start anywhere on a path since each later site is itself in E.

**Proof.** A run of m choices L gives a prefix of H after the final site, which carries 1. Its length grows by the recurrence in §1. A run of R gives the reversed prefix immediately before the final 1. In this case the emitted 2 is a singleton, so reading backwards from P(e) sees that single 2 and then expansions of the preceding letters in reverse order beginning with colour 1. The final sites tend to infinity since G increases strictly. Compactness gives a row with 1H on the right, or with rev(H)1 on the left. Proposition C2 lists the three smooth completions [212], [11221], [12211]. In the second case apply the list to the reversal of the row in the full smooth shift. Reversal fixes [212] and interchanges the others. In both cases the bordering 1 excludes [212]. Reading run lengths interchanges the two alternatives by Proposition C2(a), so both belong to X_K.

Conversely, an alternative row supplies arbitrarily late occurrences of 1Hₙ and rev(Hₙ)1 for every n, where Hₙ is the length-n prefix. Decode either word from the indicated 1 at site y. The nearest 2 in Hₙ is a singleton for n≥2. Its run index r is even with Kᵣ=1. In the forward case P(r)=y+1, and in the backward case P(r)=y−1. The next complete runs, read away from the indicated 1, give the beginning of H at the parent in that direction. To retain k letters it suffices to start with n at least two plus the sum of Hₖ. Take the starting occurrence sufficiently long and late for m+2 decodings. All recovered parent sites are even. From the second recovered parent onwards their P-values are odd too, since each is one away from an even site. Reading the last m steps forward through these E sites gives L in the first case and R in the second. This proves the equivalence.

Thus unbounded constant runs imply recurrence of H. Recurrence of H is equivalent to **K recurrent or these runs unbounded**, by Proposition C2(b) and recurrence passing to a suffix. The question whether H recurrence alone forces the two alternative rows in the K-recurrent case is not settled by this argument.

## 3. Requiring the run to stop changes the target

Arbitrarily large m with some E path beginning LᵐR are equivalent to Dekking. The same holds with RᵐL.

**Proof.** For LᵐR the sites λʲ(e) are even through j=m+1. At j=m+1 the unchosen site has even P, so λᵐ⁺²(e) is odd. This realizes unbounded finite lengths of the even λ chain. Step 2 of §6.3 of the cited note gives Dekking.

For RᵐL use ρ instead. The unchosen site ρᵐ⁺¹(e) is even with even P, so ρᵐ⁺²(e) is odd. All sites through that odd one carry 1 because each preceding even site carrying 1 emits a singleton 2. The backward expansion in §2 therefore gives long reversed H prefixes before that odd site. The next step uses a singleton 1 and then runs beginning with colour 2, giving reversed exchanged prefixes. By §2 the alternative H rows belong to X_K, so H is recurrent and the infinitely occurring language is closed under reversal by the remark after Proposition C2. It consequently contains exchanged H prefixes of unbounded length. This gives closure under exchange of the language of H, hence Dekking by the same Step 2.

Conversely, assume Dekking. Every finite choice string is then realized on E. To see this, start from the final eligible history prefix 01 at an even site. Work backwards through the required choices, undoing the indicated crossing and prepending 0 as detailed below. Specifically, C(x) lists the parities of x,P(x),… . Crossing a letter t acts by Tₜ(bs)=(1−b)T_(1+b)^t(s), since the run after P(x) has colour 1+b for b=x mod 2. This is invertible by induction on precision. For even e the move from C(P(e)) to the chosen neighbour uses inverse T₂ for L or T₁ for R. Undo it using T₂ for L or inverse T₁ for R. The crossing flips the first bit, so the old history again starts 01. This produces a finite prescribed history at the end cut of a singleton word 1. It can be realized by taking a two-sided smooth row with a distinguished 1 and successively padding it in the prescribed colours. At each stage choose colour 2 for bit 0 and colour 1 for bit 1 for the run ending at the carried cut, then carry its end into the expansion. Include one exterior letter on each side of the expanded block so all runs can be read back. A string of m choices requires m+2 bits. Both colour expansions are smooth. Each full finite pad occurs arbitrarily late in K because X_K is the full smooth shift. Decoding its framed runs reconstructs the site and the prescribed end-cut bits. The end cut is therefore in E and follows the required choices by uniqueness. This includes both strings above.

So with omission of even one smooth word, every sufficiently long constant stretch of either sign must continue forever. The argument gives no estimate for this threshold. It does not decide if such a stretch exists.
