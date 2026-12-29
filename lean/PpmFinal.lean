import PpmPos
import PpmNeg
import PpmSeeds

/-!
# The frequency of 2s in the Kolakoski word lies within 20 ppm of one half

`share_20ppm`: for every `ε > 0` the share of 2s among the first `N` letters is between
`0.49998 − ε` and `0.50002 + ε` for all large `N`. The search ran in 512 separate modules, each with
one `native_decide`; two further evaluations check the starting cuts.
-/

namespace Kol.Ppm
open Kol Filter

theorem past_pos : Past 25000 29 4096 := aall.past
theorem past_neg : Past (-25000) 29 4096 := ball.past

lemma start_pos : Adm 25000 29 6 :=
  adm_of_seed false le_rfl (by
    rw [show seg 0 (6 - 6) = [] by decide, show seg (6 - 6) 6 = [false, true, true, false, false, true] by decide]; exact seed_pos)

lemma start_neg : Adm (-25000) 29 8 :=
  adm_of_seed true (by norm_num) (by
    rw [show seg 0 (8 - 6) = [false, true] by decide,
      show seg (8 - 6) 8 = [true, false, false, true, false, true] by decide]; exact seed_neg)

/-- **The 20 ppm density bound.** -/
theorem share_20ppm {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N in atTop,
    49998 / 100000 - ε ≤ DB.q N ∧ DB.q N ≤ 50002 / 100000 + ε :=
  freq past_pos past_neg start_pos start_neg (by norm_num) (by norm_num) hε

/-- The same for the lower and the upper limiting share. -/
theorem limits_20ppm : 49998 / 100000 ≤ liminf DB.q atTop ∧
    limsup DB.q atTop ≤ 50002 / 100000 ∧ liminf DB.q atTop ≤ limsup DB.q atTop := by
  have b1 : IsBoundedUnder (· ≤ ·) atTop DB.q :=
    ⟨50002 / 100000 + 1, eventually_map.mpr ((share_20ppm one_pos).mono fun _ h => h.2)⟩
  have b2 : IsBoundedUnder (· ≥ ·) atTop DB.q :=
    ⟨49998 / 100000 - 1, eventually_map.mpr ((share_20ppm one_pos).mono fun _ h => h.1)⟩
  refine ⟨le_of_forall_sub_le fun ε e0 => ?_, le_of_forall_pos_le_add fun ε e0 => ?_,
    liminf_le_limsup b1 b2⟩
  · exact le_liminf_of_le b1.isCoboundedUnder_ge ((share_20ppm e0).mono fun _ h => h.1)
  · exact limsup_le_of_le b2.isCoboundedUnder_le ((share_20ppm e0).mono fun _ h => h.2)

end Kol.Ppm
