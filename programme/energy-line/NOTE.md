# The tile-energy programme for Keane's question: a conditional record

**Author:** Johnny Paglino

**What this is.** A record of a second line of attack on Keane's question (does the Kolakoski sequence K have density 1/2?).
It turns the question into a growth rate for one explicit quantity, the energy of tile discrepancies, and follows that
target through five reformulations until it returns to the original question in another form. It is published so that
others can see what is proved along the way, where each reformulation leads, and why the line stopped. Nothing here proves
or disproves Keane's conjecture.

**Status.** Frozen, 20 December 2026, under a stopping rule fixed in advance (a no-go round and two further rounds with
the hardest step unchanged). **Nothing in this record has been refereed.** Items in §§2–3 carry one of the labels
*[proved in-house, unrefereed]*, *[computed]* (finite computation, rerun independently of the round that produced it) or
*[heuristic]*. Unlabelled statements in §§4–6 summarise in-house, unrefereed work. Read "proved" as "a written proof exists and was read, but no blind referee has checked it".

**Disclosure.** This record was produced with AI research tools, directed by the author. The computations it quotes were
rerun; the proofs were read by the author's tools but not refereed.

---

## 1. The setting

**Expansion.** Reading K's run lengths gives K again. Reading backwards, a word can be *expanded*: each letter x is
replaced by a run of x equal letters, the runs alternating between 1 and 2. The expansion is determined by the word and one
free bit, its *phase* (whether the first run is 1s or 2s). Expanding a single letter a through n levels, with phases
z = (z₁, …, z_n), gives a *tile* W_n(z, a). K is assembled from such tiles at every depth.

**Discrepancy and energy.** Write d_n(z, a) = #₂W_n(z, a) − #₁W_n(z, a) and

  A_n = Σ_{z, a} d_n(z, a)²,

the sum over all 2^n phase vectors and both letters. The phases left over after expanding a tile define permutations of the
phase vectors; they generate a self-similar group Γ (an automaton group, studied by MacAulay [M]). The discrepancies satisfy
an exact recursion, and with c_n the one-step correlation between a tile and its neighbour under the permutation,

  A_{n+1} = (3 + 2c_n) A_n.      [proved in-house, unrefereed]

So the energy grows by a factor 3 per level if consecutive tiles are uncorrelated, faster if they are positively correlated.

**Data.** [computed] A_n grows at about 2.9 per level; c_n rises from −0.053 at n = 20 to −0.006 at n = 26, staying
negative. Among the first 2²⁸ cuts of K every letter together with every column of phase bits of length ≤ 22 occurs
([released](../../results/structure/parity-lock-morphicity/NOTE.md), §6).

## 2. The reduction chain

| Step | Statement | Status |
|---|---|---|
| 1 | **Moment criterion.** Let V_n = r_n A_n / 2^{n+1}, where r_n is a concentration ratio (a sixth-moment-weighted squared discrepancy one permutation step away, divided by the mean squared discrepancy A_n/2^{n+1}). If V_n = o(1.887^n), every shift-invariant probability measure on the hull of smooth words gives letter 2 frequency 1/2; in particular K has density 1/2. The threshold improved from 2^{3n/4} to 1.887^n when a depth-18 length certificate raised the minimum tile-length growth rate from √2 to 1.498. | proved in-house, unrefereed; certificate computed |
| 2 | **Energy target.** limsup A_n^{1/n} ≤ 3.594 together with limsup r_n^{1/n} < 1.05 gives step 1. Only growth rates enter; no pointwise bound on c_n is needed. | proved in-house, unrefereed |
| 3 | **Cocycle form.** The tile discrepancies form a cocycle; along Haar-typical (free) phase sequences, (2/3)^n D_n → 0 almost surely. This is balance for free phases and says nothing about K's actual phases. Energy growth ≤ 3 is equivalent to a resolvent bound (R): approximate eigenfunctions of one explicit averaging operator P F(x) = ⅓[F(1x) + F(2x) + F(2b⁻¹x)], with eigenvalue r ∈ (√(2/3), 1), have small mean. The target 3.594 of step 2 needs (R) only for r ∈ (0.894, 1). | proved in-house, unrefereed |
| 4 | **No-go test.** (R) is equivalent to a coupling bound on the first grade of a graded backward shift. The standard argument that turns uniform statements into a spectral gap for Γ (wall 1 below) fails here at an exact quantifier, and a gapless odometer model satisfies (R). So the target is not shown to need a spectral gap. (The model satisfies (R) because its correlations are nonpositive by construction, so it proves no step for K.) | proved in-house, unrefereed |
| 5 | **Charge-parity form (LCP).** (R) follows from a charge-parity bound: on populous bands of returning intervals of length about D, the excess of even charges is at most e^{o(k)} D^{−5/9}. LCP gives energy growth ≤ 3·(3/2)^{4/9} ≈ 3.5924 < 3.594 (a thin margin). | proved in-house, unrefereed |
| 6 | **Exact cancellation.** Every nonzero contribution to the trace that controls (R) needs 4 ∣ B_{m−4}, from the actual sections of Γ's generators. | proved in-house, unrefereed |
| 7 | **Stationary form (EOM).** (R) also follows from EOM: Σ_{j≤H}(ρ(2j) − ρ(2j−1)) ≤ H^{5/12} for the stationary match frequencies ρ of expansion words, through a randomised dyadic window-to-tile transfer that needs no worst-case starting point. | proved in-house, unrefereed |

**Where it stops.** The alternating letter sum of a parent window is the discrepancy of the child word it expands to. So
EOM says that the mean-square discrepancy of windows of length H is at most H^{1+δ} with δ < 0.445, and the energy target
says the same for complete tiles with δ < 0.4455. After five reformulations the line asks for power-saving cancellation in
the L² discrepancy of K-type words, which is the original question in another coordinate system.

## 3. Checks against the data

* **Worst starting vector.** [computed] The trace route bounds every starting vector, so the worst one must also grow at
  ≤ 3.594 per level. For m = 3, 4, 5, 6 the worst-vector growth over 14 levels is 2.63, 2.82, 3.17, 3.30: below the target,
  but rising with m. The route is not refuted; m ≥ 7 is the next test.
* **LCP search.** [computed; the anchor checks, the fits and the m = 3 bands to depth 15 were rerun] On every band with signal, the even excess decays much faster than D^{−0.5545}, the critical
  exponent (fitted exponents 1.3–1.7 at the largest depths, m = 3–6 up to depth 18–19), and the normalised supremum does
  not grow with depth. Caveat: the populous bands that LCP covers are reached only for m = 3 and 4, so the test runs mostly on
  other bands, which makes it stricter than LCP. The off-diagonal part of the trace is negative for all depths ≥ 6, and the trace grows at about 3.0
  per level against the 3.594 target.
* **EOM on K.** [computed] Along K itself (one phase path, a proxy for the stationary law) the cumulative quantity stays
  near −0.23 for H = 16 to 65,536, and V(H)/H falls from 0.35 to 0.07: square-root-type discrepancy, with ample room.
  This is evidence that the target is true, not a step towards proving it.

## 4. Where the line meets the known walls

* **Wall 1, a uniform spectral gap for Γ.** In the first rounds of the line, the restricted spectral gap, and an angle
  condition that would give the correlation bound, both imply a uniform spectral gap for the level graphs of Γ, which is
  open. Step 4 shows the energy target itself is not shown to need it.
* **Realised digits.** The entropy route needs only 0.415 bits per level of phase information; K shows about 1.05 bits
  [computed], but the only proved floor is far weaker. The gap between free phases (step 3, where balance holds) and K's
  actual phases is the recurring obstruction of the whole project: tools prove things for free or random phases, and K's
  phases are one fixed, sparse, non-product sequence.
* **Coherence at unbounded depth.** [proved in-house, unrefereed] Every property of the seed that is local in depth,
  linear in a slack, or of finite smoothness also holds in single-scale models where the correlation bound fails; and a
  single-scale transport defect forces limsup c_n ≥ 3/4 (a pumping lemma). The correlation is discontinuous at the
  renormalisation fixed point under vanishing defects. So any proof must use all scales of the actual seed at once.

## 5. Tools that may be useful elsewhere

* The moment criterion (step 1), and the identity A_{n+1} = (3 + 2c_n)A_n.
* The equivalence of energy growth with a scalar resolvent bound for one explicit operator (step 3), and the graded
  backward-shift picture (step 4).
* The trace identity expressing the trace character through charge-parity signs on returning intervals, with the exact
  cancellation of step 6.
* The randomised dyadic window-to-tile transfer (step 7), which converts window statements to tile statements without a
  worst-case start factor.
* The pumping lemma and the renormalisation dilution facts: local word frequencies converge at rate (2/3)^M, and defects
  dilute at the same rate.

## 6. What would reopen the line

A mechanism for power-saving (or any sub-linear-in-L²) cancellation of discrepancy that uses the actual expansion of K, or
a change of route that lowers the required exponent. A proof of the spectral gap (wall 1) would not suffice on its own: the
correlation bound needs the angle condition, which is stronger.

## 7. Related work

* [M] N. MacAulay, *Group theory of the Kolakoski sequence*, arXiv:2605.14234: the permutation automata of iterated
  run-length decoding, which generate Γ.
* [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequencies of patterns in smooth sequences over the alphabet
  {1,3}*, arXiv:2604.11387 (also EPTCS 445, arXiv:2606.13846): unique ergodicity once the sequence of derivative types is fixed. Over {1,2} the types are not
  fixed but transported by the phases, which is where this line's difficulty sits.
* The released results this line builds on and sits beside: [density bound](../../results/density/density-bound/NOTE.md),
  [tile-discrepancy criterion](../../results/density/tile-theorem/NOTE.md),
  [barrier theorem](../../results/structure/barrier-theorem/NOTE.md); the companion record
  [biased-component programme](../biased-component/NOTE.md) and the [map of the walls](../walls/NOTE.md).
