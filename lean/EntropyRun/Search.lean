import EntropyNative

/-!
# The two searches of `entropy/entropy-bound`, Lemma 1

`native_decide`: several minutes on 18 cores. The program is `EntropyNative.lean`; its correctness is
proved in `KolakoskiCore/EntropySearch.lean`.
-/

namespace Kol.EN

theorem weighted_run : weightedOK 0 19 = true := by native_decide

theorem unweighted_run : unweightedOK 18 = true := by native_decide

end Kol.EN
