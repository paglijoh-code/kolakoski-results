# structure/early-forks

`NOTE.md` asks how early two columns of the Kolakoski sequence K split. The *column* of a cut of K lists the letters after its images under repeated expansion. Two cuts *fork at t* if their columns agree in exactly t digits. With D₀ = 1, let D_{j+1} be one more than the sum of the first D_j letters of K. The note proves:
- **a finite test:** if there is a fork at t anywhere in K, there is one among the cuts up to D_{2^t}. If K is not morphic, there is such a fork for every t;
- **a second bound:** 2^t can be replaced by r_t + O(t), where r_t counts the stretches of cuts with new strings of t digits before the first fork;
- **a criterion for density 1/2:** it is enough that one fork occurs at or below D_{Ct} for some t in every interval [H, ΛH], and that certain bias gaps of the expansion tree have block sums that tend to 0.

The first two statements have no hypothesis. **Both hypotheses of the criterion are open**, and the one on forks contains that K is not morphic. Nothing follows for Keane's question.

`check.sh` runs two programs (about 10 seconds, Python 3 with numpy): exact data on the first forks for t ≤ 30, and finite checks of the lemmas. No proof depends on them, and they do not test the hypotheses.
