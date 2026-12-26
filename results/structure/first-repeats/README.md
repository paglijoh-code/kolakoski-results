# structure/first-repeats

`NOTE.md` studies the first repeated word R(n) of n letters in the Kolakoski sequence K and the columns (parity histories) of its cuts. Della Corte's Conjecture 1 says that no two different cuts have the same column; we call this (DC). **(DC) is open.**

- **Theorem 1 (no hypothesis):** (DC) holds if and only if, for infinitely many t, the first pair of cuts whose columns agree in t digits agrees in exactly t digits.
- **Theorem 2:** let B_t be the number of strings of t digits that are seen with both next letters before the first pair of cuts that agrees in *exactly* t digits. If K is not morphic, liminf B_t is 0 or ∞, and it is 0 exactly under (DC).
- **Theorem 3 (no average):** the first repeated word starts at cuts of different parity for infinitely many n, or R(n) ≤ Cn^{1.0002} for all n (n^{1.2016} by hand); if (DC) fails, the second case holds.
- **Theorem 4 (no hypothesis):** if there is a parity conflict of length n, the first one, L(n), satisfies L(n) ≤ n + P^{b(n)+1}(R(n) − n) ≤ (5/3)^{b(n)+1}R(n), where b(n) counts the words seen with both next letters before the conflict. It implies an earlier bound of [early forks](../early-forks/NOTE.md) and gives Theorem 1 of [first conflict](../first-conflict/NOTE.md) with a rate.
- **Theorem 9:** if P(N) = λN + o(N^τ), τ = ln(13/9)/ln λ, **which is open**, then (DC), R(n)/n → ∞, "R(n) = L(n) infinitely often", "b(n) = 0 infinitely often" and "b(n) bounded along infinitely many n with L(n) < ∞" are equivalent.
- **Theorem 5, Proposition 8:** for the expansion tree of [mean square gaps](../mean-square-gaps/NOTE.md), under Σν_a < ∞, R(n) = O(n) exactly when (DC) fails; under this or ΣΔ_h < ∞, parity conflicts are never at linear distance; **both conditions are open**.

There is no program and no `check.sh` in this folder: no proof uses a computation of ours. The sharper constants in Theorem 3, and optionally in Theorem 9, import the computer-assisted Theorem C of [density bound](../../density/density-bound/NOTE.md). The table in Section 7 is for orientation only.
