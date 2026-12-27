import MovingDepth
import EndsFinal
import BlockDiscRun

/-! moving-depth, the numerical constants. Theorem B of density-bound comes from the searches in
`DensityRun` (`native_decide`), Theorem C from the end table (`native_decide`) and the hypothesis
`LiveCheck` (the depth-26 search). -/
namespace Kol.Pairs
open Filter Topology
open DB.Finite (LiveCheck)

lemma lower_run : Lower (1.499974995 : ℝ) := by
  filter_upwards [DS.density_bound (ε := 1/10^9) (by norm_num),eventually_ge_atTop 1] with x h hx
  have x0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have q := h.1
  have e := BDK.P_h x
  have f : BDK.h x = (Kol.d (pre x) : ℝ) := by
    have := BDK.d_seg_h (Nat.zero_le x)
    have z := BDK.P_h 0
    rw [P_zero] at z
    rw [show seg 0 x = pre x from rfl] at this
    push_cast at z
    linarith
  rw [f] at e
  unfold DB.q at q
  rw [le_div_iff₀ (by linarith)] at q
  norm_num at q ⊢
  linarith

lemma upper_of (D : ℝ) (K : ℝ) (h : ∀ u v : ℕ, u ≤ v → |(Kol.d (seg u v) : ℝ)| ≤ D*((v : ℝ)-u)+K) :
    Upper ((3+D)/2) (K/2+2) := by
  intro x z xz
  have a := (abs_le.1 (h x z xz)).2
  rw [BDK.d_seg_h xz] at a
  have b := BDK.P_h x
  have c := BDK.P_h z
  linarith

lemma log_gap {b : ℝ} (b1 : (1.49997499 : ℝ) < b) :
    Real.log b-Real.log 1.49997499 ≤ b/1.49997499-1 := by
  rw [← Real.log_div (by linarith) (by norm_num)]
  exact Real.log_le_sub_one_of_pos (by positivity)

lemma log_low {b : ℝ} (b1 : (3/2 : ℝ) < b) : (0.4054 : ℝ) < Real.log b := by
  have a := abs_le.1 Real.log_three_near_10
  have c := abs_le.1 Real.log_two_near_10
  have d := Real.log_lt_log (by norm_num) b1
  rw [Real.log_div (by norm_num) (by norm_num)] at d
  norm_num at a c ⊢
  linarith [a.1,c.2]

lemma log_a : (1/250 : ℝ) < Real.log 1.49997499 := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.49997499 by norm_num)
  norm_num at this ⊢
  linarith

/-- **The claim of the note**, given the search behind Theorem C of density-bound. -/
theorem moving_depth (search : LiveCheck) :
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (fun k => (F (φ k) : ℝ)/(φ k*Real.log (φ k))) atTop (𝓝 0) →
      ∀ᶠ k in atTop, ∀ J, FirstRow J (φ k) → ∀ s : ℕ, ⌈(J : ℝ)/(8000 : ℕ)⌉₊ ≤ s → s ≤ J →
        Row (1/250) s (J-s)) ∧
    (Tendsto (fun n : ℕ => (F n : ℝ)/(n*Real.log n)) atTop (𝓝 0) →
      ∀ᶠ s : ℕ in atTop, Row (1/250) s (7999*s)) := by
  have U := upper_of (100/10^6) 2769 fun u v h => DB.Finite.block_of_search search h
  refine depths (m := 8000) (a := 1.49997499) (a' := 1.499974995) (K := 2774) (by decide)
    (by norm_num) (by norm_num) lower_run (by norm_num) U (by norm_num) (by norm_num)
    (by norm_num) log_a (by linarith [log_low (b := (3+100/10^6)/2) (by norm_num)]) ?_
  have g := log_gap (b := (3+100/10^6)/2) (by norm_num)
  have l := log_low (b := (3+100/10^6)/2) (by norm_num)
  have : ((3+100/10^6)/2 : ℝ)/1.49997499-1 < 0.00005001 := by norm_num
  push_cast
  linarith

/-- The same with 5999 bits, from Theorem B alone. -/
theorem moving_depth_b :
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (fun k => (F (φ k) : ℝ)/(φ k*Real.log (φ k))) atTop (𝓝 0) →
      ∀ᶠ k in atTop, ∀ J, FirstRow J (φ k) → ∀ s : ℕ, ⌈(J : ℝ)/(6000 : ℕ)⌉₊ ≤ s → s ≤ J →
        Row (1/250) s (J-s)) ∧
    (Tendsto (fun n : ℕ => (F n : ℝ)/(n*Real.log n)) atTop (𝓝 0) →
      ∀ᶠ s : ℕ in atTop, Row (1/250) s (5999*s)) := by
  obtain ⟨C,hC⟩ := BDK.every_block
  have U := upper_of (150/10^6) |C| fun u v h => (hC u v h).trans (add_le_add le_rfl (le_abs_self C))
  have C0 := abs_nonneg C
  refine depths (m := 6000) (a := 1.49997499) (a' := 1.499974995) (K := |C|+4) (by decide)
    (by norm_num) (by norm_num) lower_run (by norm_num) U (by positivity) (by linarith)
    (by norm_num) log_a (by linarith [log_low (b := (3+150/10^6)/2) (by norm_num)]) ?_
  have g := log_gap (b := (3+150/10^6)/2) (by norm_num)
  have l := log_low (b := (3+150/10^6)/2) (by norm_num)
  have : ((3+150/10^6)/2 : ℝ)/1.49997499-1 < 0.0000667 := by norm_num
  push_cast
  linarith

#print axioms moving_depth
#print axioms moving_depth_b
end Kol.Pairs
