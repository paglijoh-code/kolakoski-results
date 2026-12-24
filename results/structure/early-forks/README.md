# structure/early-forks

`NOTE.md` asks how early two columns of the Kolakoski sequence K split. The *column* of a cut of K lists the letters after its images under repeated expansion. Two cuts *fork at t* if their columns agree in exactly t digits. With D₀ = 1, let D_{j+1} be one more than the sum of the first D_j letters of K. The note proves:
- **a finite test:** if there is a fork at t anywhere in K, there is one among the cuts up to D_{2^t}. If K is not morphic, there is such a fork for every t;
- **a second bound:** 2^t can be replaced by r_t + O(t), where r_t counts the stretches of cuts with new strings of t digits before the first fork;
- **a criterion for density 1/2:** it is enough that one fork occurs at or below D_{Ct} for some t in every interval [H, ΛH], and that certain bias gaps of the expansion tree have block sums that tend to 0.
- **the same count for words** (added in version 1.1): a bound for the place where some word of n letters first starts in K at cuts of both parities. If the bias gaps are as above and K is not morphic, slow growth of the number of words seen with two next letters before this place, or complexity O(n log n), at suitable lengths, gives density 1/2.

The first two statements and the bound for words have no hypothesis. **The hypotheses of the criteria are open**, and the one on forks contains that K is not morphic. Nothing follows for Keane's question.

`check.sh` runs three programs (about 20 seconds, Python 3 with numpy): exact data on the first forks for t ≤ 30 and on words of up to 4096 letters, and finite checks of the lemmas. No proof depends on them, and they do not test the hypotheses.
