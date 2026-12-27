import ReturnsNative

/-!
# The Lemma 4.2 search of `returns/prefix-returns`, run by `native_decide`

From all `2^23` states, every live smooth word has bottom-row weight at most `752,253`
(`547,812,125` live nodes; the search returns their number plus one, and fails at `752,252`),
and every prefix of every tile's bottom row weighs at most `167,273` (the note's
`code/return_bound.cpp`). About ten minutes on 18 cores.
-/

namespace Kol.RN

theorem l42_search_run : l42search ≠ 0 := by native_decide

theorem l42_peak_run : l42peak = true := by native_decide

end Kol.RN
