# A one-height square-cost estimate fails in the Kolakoski sequence

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** A finite potential on parity histories corrects the cost of crossing a letter. A proposed convergence argument compared the squared difference of its two possible exits at one height with twice the previous squared budget. At height four the excess per input cut has lower limit greater than 5/784 in K itself.

**Status.** Computer-assisted proof using Theorem B of the density bound and two signed run counts certified below. The bound refutes the specified estimate. Convergence and estimates combining several heights remain open.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## The estimate at height four

Let K start 122112 and be its own run lengths. Put $P(n)=\sum_{i=1}^n K_i$, $P(0)=0$. Encode the parities of $x,P(x),\ldots,P^{j-1}(x)$ by −1 for even and +1 for odd, giving $z_j(x)$. Write $d(a)=2a-3$ and $s(t)=(3+t)/2$. Crossing a letter a acts on a string by

$$
 g_a(t,v)=(-t,g_{s(t)}^a v),
$$

fixing the empty string. The exponent means composition. This is the action on K because the next $a=K_{x+1}$ sites after cut P(x) all have colour $s(t)$.

Start with $b_0=1$. For $z=(t,v)$ of length j+1 set

$$
 C_a(z)=t\sum_{l=0}^{a-1} b_j(g_{s(t)}^l v),\qquad
 C_a(z)+H_{j+1}(g_a z)-H_{j+1}(z)=d(a)b_{j+1}(z)\quad (a=1,2).
$$

Use the mean-zero potential H on this finite set. Define $G_j(z)=H_{j+1}(g_2 z)-H_{j+1}(g_1 z)$.

**Claim.** At j=4, the proposed nonpositive upper limit for the excess fails. In fact

$$
\liminf_{n\to\infty}\frac{784}{n}
\left(\sum_{x<n}G_4(z_5(x))^2-2\sum_{y<P(n)}b_4(z_4(y))^2\right)>5.
$$

Cuts in sums start at zero. This concerns the specific estimate on K.

## 1. Check the finite coefficients

The maps are permutations by induction. At fixed first sign t the maps $g_1^{-1}g_2$ and $g_2g_1^{-1}$ act on the suffix by $g_{s(t)}$ and $g_{s(-t)}$, respectively. Induction and the first-bit flip give transitivity. Adding the two equations determines H up to a constant, since a difference of solutions equals the average of its values at the two exits and propagates its maximum to both. Subtracting determines b. It therefore suffices to exhibit the coefficients.

Write $t,r,w,p,q$ for successive signs, using only as many as needed. At each step add the two equations to check H and use
$2b_{j+1}=t b_j(g_{s(t)}v)+G_j$.
The first two pairs $(H,b)$ are $(3t/4,t/2)$ and $(tr/4,-tr/2)$. At depth three the pairs are $H_3=h_t rw,\ b_3=k_t rw$, with $h_+=-1/4,\ h_-=1/2,\ k_+=3/4,\ k_-=1/4$. Indeed the first slot sends $(r,w)$ to $(-r,tw)$ and two slots restore it.

At depth four take $H_4=h_{t,r}wp$, with $h=(1/4,0,-3/4,-1/2)$ in order ++,+−,−+,−−. With $a=1$ the suffix $(r,w,p)$ goes to $(-r,tw,ep)$, where e is 1 for positive t and r otherwise. With $a=2$ it goes to $(r,w,tp)$. The equation for h is

$$
 2h_{t,r}=2t k_r+e k_{-r}+t(e h_{-t,-r}+h_{-t,r}).
$$

The exit difference in units $wp/4$ is $(-1,1,-1,-1)$. Substitution gives $b_4=twp[r=-1]/2$, where brackets denote an indicator.

At depth five write $H_5=h_{t,r,w}pq/56$. After one or two slots the first two suffix signs are as at depth three. The multipliers U and J on pq for those two choices follow from the crossing rule. For positive t they are r and −1. For negative t, U is 1 for positive r and −w for negative r. Here J is rw. Equivalently $J=U(t,r,w)U(t,-r,tw)$. Put $A=tr[w=-1]$, $B=-trU[tw=-1]$, so $C_1=(pq/2)A,\ C_2=(pq/2)(A+B)$.

In order +++, ++−, +−+, +−−, −++, −+−, −−+, −−− take $h=(-5,44,6,-25,-1,-47,-11,13)$. The first three rows below sum to twice h. The last is half the second minus half the first.

| Expression | +++ | ++− | +−+ | +−− | −++ | −+− | −−+ | −−− |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $U h_{-t,-r,tw}$ | −11 | 13 | 1 | 47 | −25 | 6 | −44 | −5 |
| $J h_{-t,r,w}$ | 1 | 47 | 11 | −13 | −5 | −44 | −6 | −25 |
| $28(2A+B)$ | 0 | 28 | 0 | −84 | 28 | −56 | 28 | 56 |
| $28G_4/(pq)$ | 6 | 17 | 5 | −30 | 10 | −25 | 19 | −10 |

Each displayed H has zero mean. Squaring the last row at each sign triple gives

$$
 784G_4^2=304.5+8t-42r-174w-108tr-108tw-20.5rw+176trw.
$$


## 2. Sum in the order of K

Write $R(n), W(n), T(n), V(n)$ for sums through cuts $0\le x<n$ of $r,w,tr,rw$, respectively. Let $D(n)=2P(n)-3n$. The increment in $P^2$ is $s(t)K_{x+1}$. At a positive t, w is therefore unchanged on passing to the next cut. At a negative t the product rw is unchanged because the increments in P and $P^2$ agree. Thus the sums of tw and trw are bounded by pairing adjacent cuts starting on the respective signs. The sum of t is bounded too.

The scaled cost subtracted in the claim is $196(P(n)-R(P(n)))$ by the formula for $b_4$. Using $2P(n)=3n+D(n)$, the scaled excess before division by n is

$$
 10.5n-42R(n)-174W(n)-108T(n)-20.5V(n)-98D(n)+196R(P(n))+O(1).
$$



## 3. Count the two kinds of starts

A finite word is smooth if one can repeatedly read run lengths, discarding edge runs of length one at each reading, staying over the alphabet 1,2 until empty. Prefixes of K are smooth because each derivative is a factor of K. Complementing a word, written $\bar Z$, leaves its run lengths unchanged.

For a smooth word Z, write $q_Z(y)=(-1)^{\#\text{ twos in }Z[1,y]}$. Write Q(Z) for its sum over cuts before all letters and B(Z) for its sum over starts of maximal runs. Let $A_1,A_{11},A_2,A_{22}$ denote the contributions to B from the four indicated run words.

We need two estimates.

* **Signed runs.** For smooth Z, both $|A_1|$ and $|A_{11}|$ are at most $0.002|Z|+O(1)$ by the appendix.
* **Prefix discrepancy bound.** In K, limsup |D(n)|/n ≤ 0.00005, by [Density of 2s within 25 ppm of 1/2](../../density/density-bound/NOTE.md), Theorem B. In particular P(n)/n < 1.51 eventually.

Contributions of singleton 2 runs alternate because intervening 22 runs add an even number of twos. A 22 run contributes zero to Q. Thus $Q=A_1+2A_{11}+O(1)$. Also

$$
 q_Z(y)[Z_{y+1}\ne Z_{y+2}]=(q_Z(y)-q_Z(y+2))/2.
$$

Sum over adjacent pairs. The unequal terms telescope up to bounded endpoints. As Z has no triples, equal pairs are exactly double starts, so $Q=A_{11}+A_{22}+O(1)$. Consequently $B=2(A_1+A_{11})+O(1)$. We have $|Q|\le .006|Z|+O(1)$ and $|B|\le .008|Z|+O(1)$.

Put $X=K[1,n]$ and $Y=K[1,P(n)]$. At any cut y the counts of ones and twos are $2y-P(y)$ and $P(y)-y$. Therefore $R(n)=-Q(\bar X)$, $T(n)=Q(X)$. The n run starts of Y are precisely $y=P(x)$ for $x<n$, so $W(n)=-B(\bar Y)$ and $V(n)=B(Y)$. There is no assumption about the limiting distribution of the three signs.

Applying the bounds in §2 gives a lower limit at least

$$
 10.5-(42+108+196\cdot1.51)\cdot.006
 -(174+20.5)\cdot1.51\cdot.008-98\cdot.00005>5 .
$$

This proves the stated failure.

## Appendix. Two signed run certificates

Run [check.sh](check.sh) with a C++17 compiler to compare the output of [runs22.cpp](code/runs22.cpp) with the [two recorded lines](expected/runs22.out). The two largest transition tables together require about 192 MiB.

Fix a requested run length $m$ equal to 1 or 2. Write $A$ for the signed count of maximal runs of ones of that length. Expand each driver letter into that many copies of the current colour, then toggle the colour. Stack 22 expansions. The state records the next colour at each level, least significant bit first from top to bottom, with bit zero denoting colour 1.

For each state and input, store the new state, output length, score $A$ with positive initial sign and sign multiplier $(-1)^{\#\text{ output twos}}$. With one level the score is 1 exactly for colour 1 and input $m$. Only colour 2 with input 1 reverses the sign. To add a top level, pass its colour once or twice through the old table, carrying the old state, then toggle the new top bit. For successive outputs add lengths, multiply signs and combine scores as $S_x+\sigma_x S_y$, where $\sigma_x$ is the multiplier of the first output. At the bottom, successive runs have different colours even across these joins. Each length and absolute score is at most $2^{22}$.

For either starting sign $\sigma$ track the integer excess
$$
10^6\sigma A(\text{output})-2000|\text{output}|.
$$
Even 128 inputs fit in signed 64-bit arithmetic. The program builds the tree of smooth words through length 128 by the derivative test in §3. Pruning uses factor closure from Lemma 1 of the [density bound](../../density/density-bound/NOTE.md). From every state and both signs it extends a branch only while every nonempty prefix has positive excess. Reaching depth 128 this way would fail the check. For runs 1 and 11 the longest surviving prefixes have lengths 79 and 57 respectively, with peak excesses 352260000 and 221000000.

Given any smooth driver, repeatedly remove a nonempty prefix of nonpositive excess when possible, carrying the resulting state and sign. Each suffix remains smooth. Any remainder has all nonempty prefixes positive and hence appears in the search. Its bounded excess bounds the original excess from above by additivity. Using both initial signs gives $|A|\le 0.002|\text{output}|+352.26$ for complete outputs.

Finally take 22 derivatives of Z, continuing with the empty word if necessary. Reconstruct the retained interval with its actual colours at every level. Each step loses at most one additional singleton at each end and at most doubles the previous loss, so at most $2(2^{22}-1)$ sites are lost in total. Trimming can change at most two retained boundary runs and multiplying all retained signs by a common sign leaves the absolute value unchanged. The lost sites therefore contribute only a uniform additive constant.
