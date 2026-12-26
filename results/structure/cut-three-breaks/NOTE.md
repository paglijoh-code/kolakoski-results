# Bounded gaps between finite breaks at cut 3 characterize Dekking’s conjecture

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Compare the column at cut 3 with the columns at later cuts, both directly and after exchange of all bits. Bounded gaps among the finite disagreement heights characterize full occurrence of smooth words, either for the ordinary comparison alone or for the union. Full occurrence supplies a witness at every height.

**Status.** The equivalence was independently checked using the two placement lemmas. The placements and realization argument are included below. Unbounded heights alone and exact later matches remain distinct questions.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Statement

K=122112… lists its own run lengths. A finite word is smooth if iterating the operation of listing run lengths and deleting singleton end runs stays over {1,2} until empty. Delete a lone singleton just once. The cut x follows x letters. Put P(x)=the sum of its first x letters and C(x)=(Pⁱ(x) mod 2) for i≥0. For y>3 compare C(y) with C(3) or its bitwise complement. A break height is the number of matching bits before the first mismatch. Ignore exact matches. Let S₊ and S₋ collect the finite break heights for the ordinary and complementary comparisons, respectively.

> K contains every smooth word if and only if S₊ has bounded gaps, and if and only if S₊∪S₋ has bounded gaps. Under full occurrence, each set contains every height.

Here bounded gaps mean that some fixed length meets the set in every sufficiently late interval of consecutive integer heights.

## The band placements used

Write λ=P−1, ρ=P+1, Aᵢ=λⁱ(3), Bᵢ=ρⁱ(3), and Wᵢ=K(Aᵢ,Bᵢ]. The band W₀ is empty. From Wᵢ expand each letter into its run in K and include the adjacent site on either side to obtain Wᵢ₊₁.

Take y>3 matching the ordinary or complementary comparison through the first i bits. There is an occurrence in K(λⁱ(y),ρⁱ(y)] of Wᵢ in the ordinary case, or its reversal in the complementary case. The maps on cuts are respectively

    z ↦ z + Pⁱ(y) − Pⁱ(3),
    z ↦ Pⁱ(y) + Pⁱ(3) − z.

At i=0 both take 3 to y. To pass from i to i+1 assume also agreement with the chosen comparison at bit i. For translation the shift is even. For reflection the sum s=Pⁱ(y)+Pⁱ(3) is odd, so run n corresponds to run s−n+1 of the same parity. Thus corresponding runs have the same colours, and the interior lengths agree by induction. The outside runs need only supply a single site each, whose colour agrees by the same parity test. The central cut Pⁱ(3) maps to Pⁱ(y), so their images after expansion again fix the indicated translation or reflection. This proves the maps through the break height itself.

We have B₁=6=A₃ and ρ≥λ, hence B_d≥A_{d+2} for d≥1. For Aₖ≤y<Aₖ₊₁ with k≥2, y belongs to both [Aₖ₋₁,Bₖ₋₁] and [Aₖ,Bₖ]. By monotonicity the whole image fits at heights i+k−1 and i+k. For k=1 the latter containment still holds. When tracking the original left cut, even if it becomes a right cut, a continuing translation preserves parity and orientation. A continuing reflection flips both. At the break a translation flips only parity and a reflection flips only orientation.

## From bounded gaps to full occurrence

Take a word recurring arbitrarily late, and a fixed parity p of its starting cut that occurs arbitrarily late. For a sufficiently late instance at a, choose r with Aᵣ≤a<Aᵣ₊₁. The word fits in Wᵣ, because Bᵣ≥Aᵣ₊₂ and the gaps Aᵣ₊₂−Aᵣ₊₁ grow unboundedly. If S₋ is bounded, use ordinary continuing placements. If S₋ is unbounded, use complementary continuing placements. The chosen kind always has unbounded finite break heights. A height is reachable if its band contains a carried copy, regardless of whether a smaller band also contains it. For any finite interval [u,v] of reachable heights choose a witness whose break exceeds v and whose band index k is at least 2. Finitely many cuts can give only finitely many finite break heights, so the two conditions can be imposed together. The two placements give the whole interval [u+k−1,v+k]. Repetition moves the interval to higher levels and increases its length by one each time.

A sufficiently long reachable interval now contains a break. When using ordinary placements with bounded S₋, choose an ordinary break. With unbounded S₋, use either kind. Until the break, the tracked parity plus the orientation bit (0 forward, 1 reversed) is p modulo two. At the break it becomes 1−p. If the word is reversed, use one more continuing reflection, available in the case of unbounded S₋, to restore the forward orientation. This preserves the new value of the sum. Thus the original word occurs again with starting parity 1−p. Starting arbitrarily far out makes such forward occurrences arbitrarily late.

The words 1, 2, 12 and 21 recur because runs alternate and have lengths at most two. Every other nonempty smooth word has a shorter nonempty trimmed derivative. Inductively choose a late occurrence of that derivative at the parity that supplies the desired run colour. Restore any trimmed singleton ends with the adjacent runs. Infinitely many choices recover infinitely many occurrences of the desired word. This proves full occurrence. If S₊ alone has bounded gaps the same proof uses only ordinary placements.

## Realizing finite columns

Suppose every smooth word occurs in K. To prescribe a finite string of bits start with an empty word and a distinguished cut inside it. At each bit b, let h count the letters to the left of the distinguished cut in the current word. Expand the letters as runs, beginning with colour 1+((b−h) mod 2), and include a single opposite-coloured pad at each end. Mark the cut after the left pad and the first h complete runs. For the empty word, use the two letters 2−b, 1+b and mark their change. The trimmed derivative is exactly the previous word, so all constructed words are smooth.

Realize the last word in K. The two changes next to its pads identify the complete runs, or just one change for the empty parent. Reading them back recovers the parent occurrence. Its left cut has parity b−h modulo two by the first run colour, and its distinguished cut therefore has parity b. The distinguished cut of the expanded word is the prefix sum of that parent cut. Iterating gives the prescribed bits in their construction order, starting at a positive cut since the first pad requires a preceding run.

Prescribe t agreeing bits and one mismatching bit against either reference. Four possible additional two-bit strings give four distinct positive cuts, so at least one exceeds 3. Therefore both break sets contain every t≥0.
