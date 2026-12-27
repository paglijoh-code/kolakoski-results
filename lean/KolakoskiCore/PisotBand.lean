/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.PisotBandAlg
import KolakoskiCore.PisotBandCert

/-!
# No Pisot number in `[1.499, 1.501]`

The narrowest form of [HM] that the published notes use: no Pisot number lies in the band
`[1.499, 1.501]`. For an algebraic integer `x > 1` whose other conjugates lie in the open unit
disc, `PisotBandAlg` builds an integer sequence `u` with `u 0 = 1`, not `1, 0, 0, …`, whose
energy partial sums stay at most `1` (`Good`). The certificate tree of `PisotBandCert`,
checked by the kernel in pieces, shows that no such sequence exists for `x` in the band
(`chk_sound`).
-/

namespace Kol.HM

open Polynomial

/-- **[HM], narrow form.** No Pisot number lies in `[1.499, 1.501]`. -/
theorem no_pisot_in_band {x : ℝ} (h1 : 1.499 ≤ x) (h2 : x ≤ 1.501) (hint : IsIntegral ℤ x)
    (hconj : ∀ θ : ℂ, aeval θ (minpoly ℤ x) = 0 → θ ≠ x → ‖θ‖ < 1) : False := by
  obtain ⟨h0, hg⟩ := us_good hint hconj (by linarith) (by linarith)
  refine chk_sound Band.jobs Band.jobs_sound Band.skel [1] 149900000 150100000 0 x (us x)
    (by simp) Band.skel_ok (by simp only [D]; push_cast; linarith)
    (by simp only [D]; push_cast; linarith) h1 h2 (by simp [pfx, h0]) h0 hg
    (us_nonzero hint hconj h1 h2) (fun h => absurd h (by decide))

end Kol.HM
