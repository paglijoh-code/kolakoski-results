# Following the even site of a double 22

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** When failures of marked returns are bounded in each row, a test along doubles gives a return after two prefix sums at many specified kinds of cuts. A second test on the minimal subsystems can eliminate all sufficiently late failing sites.

**Status.** Conditional results. Neither the row bound nor the hypotheses on the minimal systems are established for K. The separate periodicity argument needs no row bound.

**Disclosure.** Developed with AI research tools directed by the author. Independent blind readers verified the two arguments.

## Recovering the history after two prefix sums

K=122112… lists its own run lengths. Sites are one-based.
Cut x follows x letters. P(x) is their sum, λ=P−1, ρ=P+1.
Exponents denote iteration. C(x) is the sequence of parities
of P^i(x) from i=0.

## Exact premise and conclusion

Call (a,b] strongly supplied if for each finite r there are
arbitrarily large y carrying the same b−a letters after y
and satisfying C(y)|r=C(a)|r. This notation means agreement
through the first r bits. Include a=b for the empty-cut test.
Let N_i=P^i(2) and call (N_i,N_{i+1}] a row.

**Assumption.** There is a uniform bound on the number of
pairwise site-disjoint nonempty intervals failing strong supply
in any one row. By [Four missing sites](../signed-gaps/NOTE.md), finite liminf F(n)/n suffices, where F counts distinct length-n words occurring positively but finitely often. We use the strong version throughout.

**Claim.** For every sufficiently late x, each of the following
tests suffices for **arbitrarily late actual matches to C(P²(x))
at every finite precision**.

1. Cut x is not between the two letters of a double 22.
2. It is between them. Start at the even-numbered **site** e₀
   of that double. Iterate

       e_{j+1} = 2 floor(P(e_j)/2).

   Write S_j=L if e_j is the left 2 in its double, R if the
   right 2. The test succeeds if for **any** i≥0

       S_{2i}=S_{2i+1}.

The threshold on x is independent of the time i of the first
such equality. Each even site bearing 2 emits a run 22 at
sites P(e_j)−1 and P(e_j), so this is a forward test on K
itself. A strict surviving gap would require L,R or R,L on
each aligned pair. The boundary between pairs has no such rule.

## The gap input

Use the [signed gap classification](../signed-gaps/NOTE.md#remaining-positive-gaps). Unless every late cut is strongly
supplied, each late cut lacking strong supply at the empty cut lies strictly between
the ends u,u+4 of a positive gap between consecutive maximal
strongly supplied intervals. No internal cut has strong supply,
since even a maximal empty interval there would separate those
entries. The four intervening sites lack strong supply. The gap
continues forever from u to u′=ρ(u), with right endpoint
λ(u+4)=u′+4. The words are D=1221 alternating with X=2211
or Y=1122. From D, even u gives X and odd u gives Y.
X requires even u and Y requires odd u, and both give D.
## Proof

If P²(x) lacks strong supply then so do x and P(x) since
a match with one extra bit maps to a match under P. Take x
past the gap threshold. A cut at offset k from u maps under P
to offset (sum of the first k gap letters)−1 from u′.

| Gap | Image offsets for k=1,2,3 | Next gap |
|---|---|---|
| D | 0,2,4 | X or Y |
| X | 1,3,4 | D |
| Y | 0,1,3 | D |

An endpoint at offset 0 or 4 is strongly supplied. From X or Y
any surviving interior cut reaches D at offset 1 or 3 and
then exits. Only x=u+2 in D can survive two steps. It lies
in a double 22 and goes to offset 2 in X or Y, then 3 or 1
in D. In particular this exceptional direction really does
remain internal for two steps if such a gap exists.

Number the gaps along the chain from this D by j, with left
cut u_j. A site of offset k in gap j means site u_j+k.
The table distinguishes the parity of the **left cut** from
the side of the **even site**. Braces list the two sites of
the 22 run in the next gap, by offsets from u_{j+1}.

| Gap j | u_j mod 2 | e_j−u_j | S_j | Run e_j in next gap | e_{j+1}−u_{j+1} | S_{j+1} |
|---|---|---|---|---|---|---|
| D | 0 | 2 | L | {1,2} | 2 | R |
| D | 1 | 3 | R | {3,4} | 3 | L |
| X | 0 | 2 | R | {2,3} | 2 or 3 | L or R |
| Y | 1 | 3 | L | {2,3} | 2 or 3 | L or R |

Indeed for offset k with letter 2 the run ends at the prefix
sum through k minus one in next-gap coordinates. In D the
next left cut has the same parity as u_j by the requirement
on X or Y. At the other step its parity is unrestricted by
the table. In every row the even site of the emitted double
is exactly the even site of the next gap's double. This
establishes the table inductively for the **actual** path e_j.

Every even j now forces opposite sides. Contraposition gives
the claimed matches. Their source is the strong supply of a cut
outside the surviving strict interiors, with any fixed extra
bits available before an application of P. Thus the conclusion
concerns copies in K even when the violation occurs much later
than the requested cut. □

## Scope

As one concrete case, a sufficiently late central 22 in 212212
gives the P² conclusion via a separate exclusion. Its parent run index is an
even site bearing a singleton 2, since the two neighbouring
runs are singletons. A late D gap is preceded in its chain by
X or Y. Its middle 22 must instead come from an even site
inside a double, by the last two rows of the table. Here one
takes the threshold past the first gap of each of the finitely
many surviving chains.

This is one step earlier than the general P³ conclusion for
the indicated cuts. Obtaining it for **all** sufficiently late
cuts would exclude every surviving positive gap. A surviving
chain has arbitrarily late D centres and the first table shows
their P² images still fail. No such exclusion is proved here.

## When equal parity pairs force exact returns

For this section suppose K omits some smooth word and its two-sided hull X_K has finitely many minimal subsystems. The hull consists of rows all of whose finite words occur arbitrarily late in K. Smoothness means that one can keep reading run lengths over 1 and 2 after trimming partial end runs. A minimal subsystem is a nonempty closed shift-invariant subset with no smaller such subset.

Reading run lengths at a run start permutes these subsystems. Write Y→Z for a step in the expansion direction and J for letter exchange. The step is free if JZ=Z, locked otherwise. We use [Finitely many subsystems (FM), §§1–2](../../structure/finitely-many-subsystems/NOTE.md). At a locked step a sufficiently long word of Y at a sufficiently late actual cut forces its cut parity and expands into Z. At a free step either colour gives an expansion in Z. Two free steps cannot be consecutive, by the omission argument in FM §2.2. This part of the proof of Lemma 2.2 only uses omission and the minimal systems.

At the locked step following a free step Y→Z write 1+β(z) for the unique legal starting colour of the lift of z in Z into the next system. The two sets admitting the two colours are closed and cover Z. An intersection would make the next system meet its exchange, contradicting lockedness. Thus β is continuous. It flips under the shift S since the colour alternates. Consequently

    s(Y) = β(Jz) + β(z) modulo two

is independent of z by shift invariance and minimality.

**Claim.** If all free steps have s=0, every actual ρ orbit whose parities eventually come in equal consecutive pairs has an eventually periodic parity itinerary. At each sufficiently late cut of this orbit there are arbitrarily late **exact** matches to its column in K. This part has no row hypothesis.

Under the additional row bound for strong supply, if every free step has s=0 then every sufficiently late site has strong supply. This gives arbitrarily late matches at each finite precision, without asserting an exact match at every late site.

For example s(Y)=0 when the free step is followed by two locked steps. Let γ select the bit at the second lock and let c(z) be γ evaluated on the expansion of z starting in colour 1+β(z). Then c(Sz)=c(z)+z₀ modulo two since a shift crosses the first emitted run of length z₀. As z₀+(Jz)₀=3, the expression c(Jz)+c(z)+β(z) is shift invariant. Compare its constant value at z and Jz to get β(Jz)=β(z).

### The two actual occurrences

Let u_i=ρⁱ(u), b_i=u_i mod 2, indexing from a cut after which b_{2j}=b_{2j+1}. Choose L above the uniform thresholds of FM Lemma 1.1. A marker is a length-L word of one minimal subsystem. Take G from FM Remark 1.2 so every G letters contain a length-L minimal marker. Among late even indices find i<j with identical G letters immediately **before** the cuts u_i,u_j. Use starts beyond all FM thresholds. Choose one common marker at the same offset.

If the two parity tails differ, let t be the first differing position counting from zero. Then t is even and they **also differ at t+1**.

From each starting interval [a,b] expand to [P(a),ρ(b)], i.e. append just the first site of the next run to the ordinary image. Keep the ordinary image of the chosen marker inside. The right endpoints are exactly the ρ iterates in question. For the first t expansions the two words stay identical and offsets agree. Indeed equal endpoint parities and equal lengths give equal starting parities, determining all colours including the appended one.

At age t the marker words are identical but their starting parities differ, since the right endpoint parities differ and offsets agree. By FM Lemma 1.1 their common phase Y must be free. At age t+1 the two entire words are complementary and **still have equal lengths and offsets**, since we expanded equal words with opposite colours and appended one letter in each. Hence the two marker starts have opposite parities again by the right endpoint test. But these are exchanged marker words of Z. At the locked step out of Z their parity difference equals s(Y): take z extending one marker and Jz extending the other, since the entire long marker forces the lift colour. Thus s(Y)=1, a contradiction.

So the two tails agree forever. This gives periodicity from i, and the ρ itinerary determines the whole column by the itinerary argument in [Four missing sites](../signed-gaps/NOTE.md#remaining-positive-gaps). Later iterates one or more periods apart supply actual witnesses.

### Removing gaps

If cut 3 has a later match at every precision its strong pads already cover the tail. Otherwise by the signed gap classification, any arbitrarily late bad sites would give a persistent chain of four-site gaps. From a 1221 member onward the left cut follows ρ. The gap table

    1221 → 2211 → 1221    first colours 1,1
    1221 → 1122 → 1221    first colours 2,2

gives precisely the paired itinerary. Periodicity makes the same marked cut and next bad letter recur arbitrarily late, impossible. This proves the claim. □
