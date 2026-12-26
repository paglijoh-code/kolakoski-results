# Restarting comparisons with the beginning of the Kolakoski sequence

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** At a positive cut, match the following letters to the beginning of K, exchanging 1 and 2 if needed. At the first mismatch, start a new match. After the initial match, the successive lengths are 1, 2, 4 or 7, and the parses from any two starting cuts eventually meet. A rule on run indices gives the common cuts and the signed imbalance of the intervening blocks.

**Status.** The proofs are by hand. An independent AI reader checked the finite transition table, synchronization and signed count in the source proof.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Statement

Let K on 1 and 2 equal its run lengths, with beginning 122112. Use cuts just before the next letter, starting at 0. At a positive cut y, compare the suffix to K or its exchange, according to which begins with the next letter. Let $F(y)$ be the cut before the first mismatch. Restart by applying F there. Define

$$
 a_z=K_{z+1},\quad P(z)=\sum_{j=1}^z K_j,\quad D(z)=P(z)+1,\quad U(z)=P(P(z))+1.
$$


1. From every positive starting cut y, at most two applications of F suffice to reach a cut $U(s)$. On these cuts

$$
 F(U(z))=U(H(z)),\quad
 H(z)-z=
 \begin{cases}
 2 & z\ {\rm even},\ a_z a_{z+1}=21,\\
 3 & z\ {\rm even},\ a_z a_{z+1}=22,\\
 1 & \text{otherwise}.
 \end{cases}
$$

Here juxtaposition denotes a string, not multiplication.
2. From $U(s)$ the parse visits every $U(z)$ for even $z\ge s$ with $a_z=2$. Consecutive such z differ by at most six. Thus any two parses eventually meet and follow the same orbit.
3. In each step from $U(z)$ to $U(H(z))$, the signed count of 2s minus 1s is

$$
 \sum_{\substack{z\le t<H(z)\\ t\ {\rm even},\ a_t=1}}(-1)^{P(t)} .
$$

Each step carries at most one summand.

## Proof

### Reading the mismatch
 K cannot have a least positive eventual period p. The number of changes in a late cycle would be strictly between 0 and p, since changes and doubles occur infinitely often. Moving a late run start by p gives this smaller eventual period for the lengths, themselves K. Thus a comparison from $y>0$ always ends, since infinite agreement even after exchange would give period $2y$.

The reference run lengths are K in either orientation. Compare with the remaining length of the current run and then the full lengths. At unequal lengths the two sides agree on the first letter, then differ since only one changes colour. Consequently $F(y)$ is one site past a run boundary if y starts at a boundary. All other y already have form $D(i)$, being inside a double.

At $D(i)$ compare $K_{i+2},K_{i+3},\ldots$ with K beginning at $K_{a_i}$. Indeed, for $a_i=1$ the run just ended, and for $a_i=2$ the one remaining site consumes the initial length 1. If c lengths match, we obtain $F(D(i))=D(i+1+c)$. The following table gives $j=i+1+c$.

| Beginning at $a_i$ | c | $j-i$ | $P(j)-P(i)$ |
|---|---|---|---|
| 12 | 0 | 1 | 1 |
| 21 | 0 | 1 | 2 |
| 22 | 1 | 2 | 4 |
| 1121 | 2 | 3 | 4 |
| 112212 | 4 | 5 | 7 |

The entries follow by comparison with 12211 or 22. The list is complete since triples are impossible and 112211 would give three successive complete doubles, hence 222 in the run lengths. If i lies inside a double then $a_i\ne a_{i+1}$, so $j=i+1$ is a boundary. Thus after at most two restarts in total we reach $D(P(s))$ for some s.

### Grouping whole runs
 Take $i=P(z)$. A run of 2s (z odd) is consumed in full by 21 or 22 in the table, meaning $j=P(z+1)$. A single 1 is consumed in full by 12. A double 11 followed by a single 2 uses 1121, consuming two runs, and a double 11 followed by 22 uses 112212, consuming three runs, of lengths 2,2,1. This gives H.

### Meeting
 A jump by two skips only an odd index. A jump by three skips an odd index and an even one with letter 1. No even index carrying 2 can be skipped. Among any three successive even indices, one must carry 2. Otherwise the intervening letters are both 2 by exclusion of 111, giving 12121 with three consecutive interior singleton runs, also impossible. This proves the meeting assertion, since H is strictly increasing on each orbit in the sense $H(z)>z$.

### Signs
 Steps of lengths 2 and 4 use the prefixes 12 and 1221 or their exchanges, hence contribute zero. Rows 12 and 112212 of the table give lengths 1 and 7. Both have $a_i=1$, so $D(i)=P(i+1)$ and the first sign equals $(-1)^i$. The whole signed count equals that first sign since 1221121 has signed count $-1$. In row 12 the only qualifying t is z. In row 112212 it is $z+2$ with $P(z+2)=P(z)+4$, giving the very same sign. The other rows have no qualifying t, which proves the formula. $\square$

## A separate coupling of the two readings of a cut

The following estimate concerns a randomized parent map, with one common fair bit at each step. An independent reader checked the three-step contraction. This estimate does not compare the means of arbitrary prefixes of K.

Write $K=122112\ldots$ for the sequence on $\{1,2\}$ equal to its own list of run lengths. Set $P(x)=\sum_{i=1}^x K_i$ for $x\ge0$ and $a(y)=\max\{x:P(x)\le y\}$. For a real function on nonnegative cuts put

$$
 Lf(y)=\tfrac12[f(a(y))+f(a(y+1))],\qquad Jf(y)=f(y)-f(y-1)\quad(y\ge1).
$$

For all $h\ge0$ and bounded jumps,

$$
 \|J L^h f\|_\infty\le (7/8)^{\lfloor h/3\rfloor}\|Jf\|_\infty .
$$

Start all cuts of any integer interval $[u,v]$ together. At each step apply $y\mapsto a(y+B)$ to every current cut using the same fresh fair bit $B$. The probability they have not all coalesced by step $h$ is at most $(v-u)(7/8)^{\lfloor h/3\rfloor}$. In particular $L^h f(y)\to f(1)$ for every fixed $y$.

### Proof

1. Subtract adjacent averages. The middle term cancels, so

$$
 J Lf(y)=\tfrac12\sum_{x\ge1:\ P(x)\in\{y,y+1\}}Jf(x).
$$

Indeed $a$ increases by one just at the positive image cuts of $P$. This formula includes $y=1$. Write $R$ for the nonnegative operator on the right acting on the jump sequence. Each row has at most two summands, hence $R\mathbf1\le\mathbf1$.
2. A row of $R^3$ has at most eight terms with multiplicity, each of weight $1/8$. All eight require every encountered row of $R$ in the three steps to have two terms. The first step would then give consecutive indices $x,x+1$. To branch fully at both, $x,x+1,x+2$ must all be positive images of $P$. Their preimages are three consecutive indices. Full branching at those three in turn would require four consecutive positive images of $P$. Their three successive gaps would give 111 in K, impossible because its runs have length one or two. Thus $R^3\mathbf1\le7\mathbf1/8$. Positivity and iteration give the estimate.
3. The random maps preserve weak order. The expected difference of the images of $v,u$ is $L^h f(v)-L^h f(u)$ for $f(y)=y$, bounded by summing the jump estimate. A nonzero difference is at least one. This proves the probability bound. Finally $a(1)=a(2)=1$, so $L^h f(1)=f(1)$. Sum the same jump estimate from 1 to any fixed cut. $\square$
