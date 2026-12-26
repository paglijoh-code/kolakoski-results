# Ordinary splits at cut 3 and exchanged components of the Kolakoski hull

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Suppose K omits a smooth word and the ordinary finite disagreement heights at cut 3 are unbounded. The run-length derivative is then noninjective on the minimal subsystems in the hull. In one actual prefix limit, more than 22.22% of the ergodic decomposition has support whose letter-exchanged image is distinct and remains in the hull.

**Status.** The first result and the 1/32 bound are by hand. The stronger estimate uses a computer-assisted bound for K. Both arguments received independent review. The prefix limit is taken along a subsequence. Its ergodic mass can be spread among many components.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## 1. Noninjectivity on minimal subsystems

Use K=122112… on sites 1,2,…, P(x) its prefix sum, λ=P−1,
ρ=P+1 and C(x) the parities of x,P(x),P²(x),… in that order.

**Claim.** Suppose K omits a smooth word. If for arbitrarily large
finite t there exists y>3 with C(y) agreeing with C(3) in exactly
t bits initially, then the run-length derivative D is not injective
on the spatial minimal subsystems of the two-sided hull X_K.
In fact there are minimal systems M,N with DN=M for which M,CM,N,CN
all lie in X_K and at least one of M≠CM and N≠CN holds. Here C acting
on words or systems means exchange of the letters 1 and 2.

Neither injectivity nor the existence of those splits is assumed
known. One later cut having the identical infinite history is not
a finite split.

## Two words at consecutive levels

Write A_t=λᵗ(3), B_t=ρᵗ(3), W_t=K(A_t,B_t]. A split at t gives
a positive odd translate of W_t. Start at the empty interval at 3
and its copy at y. At level i the reference cut Pⁱ(3) inside the
interval and its copy Pⁱ(y) have equal parity for i<t. Hence the
expansion into alternating runs agrees including one extra site
from each adjacent run. These are the indicated λ,ρ updates.
The final shift measured at that reference cut is Pᵗ(y)−Pᵗ(3),
positive and odd.

Take t≥2 and w=W_{t−1} restricted to sites after A_t, thus
w=K(A_t,B_{t−1}]. Its length tends to infinity. Indeed B₁=A₃=6,
so B_{t−1}≥A_{t+1} and A_{t+1}−A_t tends to infinity by no 111.
Both w and its actual expansion u=K(P(A_t),P(B_{t−1})] are inside
W_t. Consequently both have copies at the opposite parity in K.

Expanding the opposite-parity copy of w gives the exchange Cu of
u. Expanding the two copies of u gives both alternating expansions
E₁(u),E₂(u), with the subscript the first run colour. These four
words u,Cu,E₁(u),E₂(u) occur in K. They need not occur together.

## Passage to minimal systems

Centre u at a middle site and take a two-sided subsequential
limit z. Then z and Cz are in X_K, the set of bi-infinite sequences
whose factors occur in K. For every finite factor f of z, both
E₁(f) and E₂(f) occur in K by restricting the two expansions of
a sufficiently long u to the runs of this factor.

Choose M spatially minimal inside the shift orbit closure of z.
Then CM⊆X_K. For any y in M, either two-sided alternating expansion
based at a run start at 0 belongs to X_K along with its exchange,
by the assertion about finite factors. Take N spatially minimal
inside the orbit closure of one expansion. It has CN⊆X_K.
Also DN=M. Indeed, at any run start in a limit of translates of
that expansion, the approximants eventually have a run start there
and the readout lies in M by closedness. Thus DN⊆M, giving equality
by minimality. All systems are nonempty and closed. D on a system
means taking all run-length sequences at run starts.

## Why one pair must be distinct

Use [Finitely many subsystems, §1.2](../finitely-many-subsystems/NOTE.md), inputs 1 and 5.
D takes spatial minimal systems to spatial minimal systems. Under
omission, M or DM admits a continuous sign φ with φ∘S=−φ for
the one-site shift S. The first return to run starts is minimal
there for each spatial minimal system.

Here is the local argument from the proof of Lemma 2.2 in that note. For any minimal
Z=CZ the system DZ cannot carry such a sign. On the run starts
of Z consider the clopen condition

    φ(Dx) = (−1)^(x₀).

Both signs flip at the next run start, so the condition is invariant.
Exactly one of x and Cx satisfies it, contradicting minimality of
the run-start map. Thus N=CN would rule out the sign on M and
M=CM would rule it out on DM. They cannot both hold. Distinct
exchanged minimal systems have equal derivative, proving the claim.
The argument uses neither a finite family nor a cycle nor a
nonmorphicity assumption.


## 2. A lower bound on exchanged-component mass

Let X_K be the two-sided hull of K, S the shift and C the exchange
of 1 and 2. For a shift-invariant probability μ on X_K let e(μ) be
the mass in its ergodic decomposition of the class

    G = {ξ ergodic, Y=supp ξ, CY⊆X_K and CY≠Y}.

The support Y need not be minimal. This class is measurable by
countably many tests of positivity of cylinder probabilities and
membership of finite words in the language. The function e is affine
by uniqueness of the ergodic decomposition. In particular it does
not ask for an atom at any one component, or any weight on Cξ.

**Claim.** Assume K omits a smooth word and has unbounded finite
split heights at cut 3 as defined in §1.
Then some limit μ of actual uniform K prefix laws satisfies
e(μ)>0.2222. Both assumptions are open. The conclusion concerns a
subsequence of prefixes, with no averaging in height.

## Two intervals inside one prefix

Use the notation and padding argument of §1.
Take split heights t tending to infinity, t≥5. W_t=K(A_t,B_t] has
a later copy at odd shift. Since B₃=A₆=16, monotonicity gives
B_{t−2}≥A_{t+1}. Set a=A_t, b=A_{t+1} and use three words

    w=K(a,b],    u=K(P(a),P(b)],    v=K(P²(a),P²(b)].

They all lie inside W_t, since the right endpoints are at most
B_{t−2}, B_{t−1}, B_t respectively. The intervals are disjoint
since b=P(a)−1. As u and v are the actual expansions of w and u,
expanding the odd translates of w and u gives Cu and Cv in K.

Take N=P²(b). We have N≤4b and |v|≥|u|≥b−a. Since
b=P(a)−1≥(4a−5)/3 and b tends to infinity, liminf |v|/N≥1/16.

Pass to a common subsequence on which the proportions |u|/N, |v|/N
converge to α, β and the uniform site laws on the prefix, u and v
converge to μ, η and ν. Equivalently count fixed centred patterns,
ignoring bounded endpoint losses. The limits are shift-invariant
on X_K. The remaining sites form at most three intervals and give
a nonnegative invariant remainder of mass 1−α−β. Thus

    e(μ) ≥ α e(η) + β e(ν).

Both C(supp η) and C(supp ν) lie in X_K. Indeed every finite window
of a support point appears inside the corresponding words, so its
exchange occurs in K. This also holds for almost every component
support, by the countable cylinder description.

## Derivative and the weights

Let B be the clopen set of run starts. Dξ means conditioning on B
and then reading run lengths, indexed at that start. For an ergodic
law ξ this is ergodic, with support D(Y) for Y=supp ξ. The support
identity follows by continuity on the compact open section Y∩B.
Use [Omission markers](../omission-markers/NOTE.md),
Lemma 3.1 and Theorem C. A missing smooth word implies a missing
typed key by tile embedding, Lemma 0.2.

For any ergodic ξ, if Y=CY then D(Y) has no parity marker, meaning
no word whose occurrences in each point all have one parity. Indeed
for each word of D(Y) both starting colours of its expansion occur
with their run boundaries in Y. A point generic for ξ sees both
framed words, since each framed cylinder has positive mass. The
corresponding run indices differ by an odd number. Consequently Y
and D(Y) cannot both be exchange invariant. Otherwise neither D(Y)
nor D²(Y) has a parity marker, contrary to Theorem C applied to Dξ.

Finally v is an exact union of the runs read from u. Therefore
ν(B)=α/β and Dν=η, by counting starts of runs in v and dropping
bounded margins for each fixed window. If π is the ergodic
decomposition of ν, that of η is the pushforward under ξ↦Dξ of

    ξ(B) dπ(ξ) / ν(B).

This follows by conditioning the mixture and using ergodicity of
each derivative. Also ξ(B)≥1/2 since runs have length at most two.
For π-almost every ξ, both its support and the derivative support
have exchanges inside X_K, using the positive weight just shown.
Thus at least one of ξ,Dξ belongs to G. Writing 1_G for its indicator,

    e(μ) ≥ β ∫ [1_G(ξ) + ξ(B) 1_G(Dξ)] dπ(ξ)
         ≥ β/2 ≥ 1/32.

## A stronger bound using the prefix density

The integrand in brackets is at least ξ(B) in either case. This gives

    e(μ) ≥ βν(B) = α.

Since b=P(a)−1, the length of u is P(b)−b−1. Consequently

    α = lim (P(b)−b−1)/P²(b)
      = lim (1 − b/P(b) − 1/P(b)) / (P²(b)/P(b)).

By [the prefix density bound, Theorem B](../../density/density-bound/NOTE.md#4-transfer-to-k), the lower and upper limits of P(n)/n lie between 1.499975 and 1.500025. Apply the lower bound at b and the upper bound at P(b). Both arguments tend to infinity, so

    e(μ) ≥ (1 − 1/1.499975) / 1.500025 > 0.2222.

This is a lower bound for the combined weight of the indicated components. It gives no lower bound for any one component. □
