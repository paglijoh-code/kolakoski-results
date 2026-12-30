import OpWorst
import OpSeq

/-! structure/one-path: Theorem 3 (two kinds of cuts), Remark (1) of section 7, and the condition on e_m of
section 8. -/
namespace Kol.Op
open Filter Topology Kol.Tr
open Finset (range)
open Kol.Lc.Cut (ee)
variable {t : ℕ}

lemma geo_ac : Ac fun t => 5*(3/4:ℝ)^t :=
  of_summable (fun t => by positivity) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 5)

/-- (A) follows from A(h; e) → 0 with e shifted by one, η_t = e_{t-1}. -/
theorem condA_of_eta (H : Ac Lc.Cut.eta) : CondA := by
  have h := ((H.smul 13).add (fun t => mul_nonneg (by norm_num) (eta0 t))
    (fun t => mul_nonneg (by norm_num) (eta0 (t+1))) ((H.ups eta0 1).smul 13)).add
    (fun t => add_nonneg (mul_nonneg (by norm_num) (eta0 t)) (mul_nonneg (by norm_num) (eta0 (t+1))))
    (fun t => mul_nonneg (by norm_num) (eta0 (t+2))) ((H.ups eta0 2).smul 13)
  exact Ac.mono xs_nonneg h (Eventually.of_forall fun t => by
    linarith [thirteen_a t,eta0 t,eta0 (t+1),eta0 (t+2)])

lemma ee_eq (t : ℕ) (h : 1 ≤ t) : Lc.Cut.eta t = ee (t-1) := by
  rw [← Lc.Cut.eta_ee,Nat.sub_add_cancel h]

/-- A(h; e) → 0 and A(h; η) → 0 are the same condition. -/
theorem ac_ee : Ac ee ↔ Ac Lc.Cut.eta := by
  constructor
  · intro H
    exact Ac.mono eta0 (H.downs Lc.Cut.ee_nonneg 1)
      ((eventually_ge_atTop 1).mono fun t h => (ee_eq t h).le)
  · intro H
    exact Ac.mono Lc.Cut.ee_nonneg (H.ups eta0 1)
      (Eventually.of_forall fun t => (Lc.Cut.eta_ee t).ge)

/-- Section 8: (A) holds if A(h; e) → 0. -/
theorem condA_of_ee (H : Ac ee) : CondA := condA_of_eta (ac_ee.1 H)

/-- **Lemma 13(a)** as stated in the note. -/
theorem thirteen (t : ℕ) (h : 1 ≤ t) : xs t ≤ 13*(ee (t-1)+ee t+ee (t+1)) ∧ bb t ≤ ee (t-1) := by
  have a := thirteen_a t
  have b := eta0 t
  have c := eta0 (t+1)
  have d := eta0 (t+2)
  have e := thirteen_b_le t
  rw [Lc.Cut.eta_ee (t+1)] at a d
  rw [Lc.Cut.eta_ee t] at a c
  rw [ee_eq t h] at a b e
  exact ⟨by linarith,e⟩

/-- Section 8: the condition (F), k·Σ_{m≥k} e_m² → 0, implies (A). -/
theorem condA_of_F (H : Tendsto (fun h : ℕ => (h:ENNReal)*Tl ee h) atTop (𝓝 0)) : CondA :=
  condA_of_ee (of_tail H)

/-- Section 8: Σ e_m < ∞ implies (A). -/
theorem condA_of_sum (H : Summable ee) : CondA := condA_of_ee (of_summable Lc.Cut.ee_nonneg H)

/-- Theorem 3, if K contains every smooth word: A(h; b) → 0 is enough. -/
theorem three_dekking (hD : Tgt.Dekking) (H : Ac bb) : CondA :=
  condA_of_eta (by rwa [show Lc.Cut.eta = bb from funext fun n => (thirteen_b hD n).symm])

/-- **Theorem 3 (two kinds of cuts).** If A(h; y) → 0, then (A) holds. -/
theorem theorem_three (H : Ac yy) : CondA := by
  by_cases hD : Tgt.Dekking
  · exact three_dekking hD (Ac.mono bb_nonneg H (Eventually.of_forall fun t => le_max_left _ _))
  · obtain ⟨E0,h⟩ := seven_one hD
    have a := Ac.sum (f := fun i t => yy (t-i)) (fun i t => yy_nonneg _) (fun i => H.downs yy_nonneg i) (E0+1)
    have b := a.add (fun t => Finset.sum_nonneg fun i _ => yy_nonneg _) (fun t => by positivity) geo_ac
    exact Ac.mono xs_nonneg b ((eventually_ge_atTop 2).mono h)

/-- Theorem 3 with the conclusion of Theorem 1. -/
theorem three_density (H : Ac yy) :
    ∃ φ : ℝ, Tendsto DB.q atTop (𝓝 φ) ∧ (φ = 1/2 ↔ ¬ PL.Morphic k) := theorem_one (theorem_three H)

/-- Section 7, Remark (1). -/
theorem remark_one (hD : Tgt.Dekking) : Ac yy ↔ Ac ee := by
  rw [ac_ee]
  constructor
  · intro H
    exact Ac.mono eta0 H (Eventually.of_forall fun t => (thirteen_b hD t).ge.trans (le_max_left _ _))
  · intro H
    have x : Ac xs := condA_of_eta H
    exact Ac.mono yy_nonneg (H.add eta0 xs_nonneg x) (Eventually.of_forall fun t =>
      max_le ((thirteen_b_le t).trans (le_add_of_nonneg_right (xs_nonneg t)))
        ((cc_le_xs t).trans (le_add_of_nonneg_left (eta0 t))))

end Kol.Op
