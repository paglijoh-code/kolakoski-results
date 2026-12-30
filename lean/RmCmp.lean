import RmThree
import LcTen

/-! structure/rate-and-morphicity, §1.2 and §1.5: (F) compared with other rates. -/
namespace Kol.Rm
open Finset Filter Topology Kol.Lc.Cut
open Kol.Hist (Col)
variable {x : ℕ → ℝ} {τ : ℝ}

/-- e_m = o(1/m) implies (F). -/
theorem condF_of_rate (H : Tendsto (fun m : ℕ => (m:ℝ)*ee m) atTop (𝓝 0)) : CondF :=
  Op.tail_of_rate Lc.Cut.ee_nonneg H

/-- For monotone e_m the two are equivalent. -/
theorem condF_iff_rate (m : Antitone ee) : CondF ↔ Tendsto (fun m : ℕ => (m:ℝ)*ee m) atTop (𝓝 0) :=
  (Op.nonincreasing Lc.Cut.ee_nonneg m).out 3 2

/-- A monotone summable sequence is o(1/m). -/
theorem rate_of_sum (x0 : ∀ t, 0 ≤ x t) (m : Antitone x) (H : Summable x) :
    Tendsto (fun t : ℕ => (t:ℝ)*x t) atTop (𝓝 0) := Op.Ac.rate x0 m (Op.of_summable x0 H)

/-- If Σe_m < ∞: a uniform frequency, and the test for 1/2. -/
theorem summable_case (H : Summable ee) : ∃ φ : ℝ, FS.UFreq φ ∧ (φ = 1/2 ↔ ¬ PL.Morphic k) := by
  obtain ⟨φ,h⟩ := ten_K H
  have u : FS.UFreq φ := by
    intro r r0
    obtain ⟨N,hN⟩ := h r r0
    exact ⟨N,fun n hn a => hN a n hn⟩
  exact ⟨φ,u,by rw [Mor.eight_iff u,not_not]⟩

/-- If Σe_m < ∞, then (K1). -/
theorem k1_of_sum (H : Summable ee) : K1 := k1_of_ac (Op.of_summable Lc.Cut.ee_nonneg H)

/-- If Σe_m < ∞, then (K2) with every exponent. -/
theorem k2_of_sum (H : Summable ee) (hτ : 0 < τ) : K2t τ := by
  intro t t0
  obtain ⟨φ,h⟩ := ten_K H
  obtain ⟨N,hN⟩ := h (t/8) (by positivity)
  have near (a n : ℕ) (hn : N+1 ≤ n) : |bI a (a+n)-(2*φ-1)| ≤ t/4 := by
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have g := hN a n (by omega)
    have l : (seg a (a+n)).length = n := by rw [length_seg]; omega
    have c := DZ.count_add (seg a (a+n))
    rw [l] at c
    have e : bI a (a+n) = 2*(((seg a (a+n)).count true:ℝ)/n)-1 := by
      rw [← bI_be (Nat.le_add_right a n)]
      unfold be d
      have c' : ((seg a (a+n)).count true:ℝ)+(seg a (a+n)).count false = n := by exact_mod_cast c
      rw [l]; push_cast
      field_simp; linarith
    rw [e,show 2*(((seg a (a+n)).count true:ℝ)/n)-1-(2*φ-1) = 2*(((seg a (a+n)).count true:ℝ)/n-φ) by ring,
      abs_mul,abs_two]
    linarith
  refine ⟨((N+1:ℕ):ℝ)^τ,fun a b hT n n1 n2 => ?_⟩
  have B0 : (0:ℝ) < (b:ℝ)-a := sub_pos.2 (by exact_mod_cast hT.lt)
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  rcases Nat.lt_or_ge n (N+1) with c | c
  · have one : 1 ≤ ((N+1:ℕ):ℝ)^τ*(n:ℝ)^(-τ) := by
      rw [Real.rpow_neg n0.le,← div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos n0 _)]
      exact Real.rpow_le_rpow n0.le (Nat.cast_le.2 c.le) hτ.le
    have : ((Ico a b).filter fun s => s+n ≤ b ∧ t ≤ |bI s (s+n)-bI a b|).card ≤ b-a :=
      (card_filter_le _ _).trans (by rw [Nat.card_Ico])
    have : (((Ico a b).filter fun s => s+n ≤ b ∧ t ≤ |bI s (s+n)-bI a b|).card:ℝ) ≤ (b:ℝ)-a := by
      rw [← Nat.cast_sub hT.lt.le]; exact Nat.cast_le.2 this
    exact this.trans (le_mul_of_one_le_left B0.le one)
  · have : ((Ico a b).filter fun s => s+n ≤ b ∧ t ≤ |bI s (s+n)-bI a b|) = ∅ := by
      refine filter_eq_empty_iff.2 fun s _ g => ?_
      have g1 := near s n c
      have g2 := near a (b-a) (by omega)
      rw [show a+(b-a) = b by have := hT.lt; omega] at g2
      have g3 := abs_sub_le (bI s (s+n)) (2*φ-1) (bI a b)
      rw [abs_sub_comm (2*φ-1)] at g3
      linarith [g.2]
    rw [this,card_empty,Nat.cast_zero]
    positivity

/-- e_m = 1/(m·log m) satisfies the condition in (F) and is not summable. (The values at 0 and 1 are 0.) -/
theorem log_example : Tendsto (fun h : ℕ => (h:ENNReal)*Op.Tl (fun m => 1/((m:ℝ)*Real.log m)) h) atTop (𝓝 0) ∧
    ¬Summable fun m : ℕ => 1/((m:ℝ)*Real.log m) := by
  have nn (m : ℕ) : 0 ≤ 1/((m:ℝ)*Real.log m) :=
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg m) (Real.log_natCast_nonneg m))
  constructor
  · refine Op.tail_of_rate nn ?_
    have l : Tendsto (fun m : ℕ => (Real.log m)⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    refine l.congr' (eventually_atTop.2 ⟨1,fun m hm => ?_⟩)
    have : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  · rw [← summable_condensed_iff_of_eventually_nonneg (Eventually.of_forall nn)]
    · intro H
      have l2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      refine Real.not_summable_one_div_natCast ((H.mul_left (Real.log 2)).congr fun k => ?_)
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      rcases eq_or_ne k 0 with rfl | k0
      · simp
      · have : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.2 k0
        field_simp
    · refine eventually_atTop.2 ⟨2,fun m hm => ?_⟩
      have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
      have l0 : 0 < Real.log m := Real.log_pos (by linarith)
      have l1 : Real.log m ≤ Real.log ((m+1:ℕ):ℝ) :=
        Real.log_le_log (by linarith) (Nat.cast_le.2 (Nat.le_succ m))
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul (Nat.cast_le.2 (Nat.le_succ m)) l1 l0.le (Nat.cast_nonneg _)

/-- e_m = 1/i² for m = 2^i, i ≥ 1, and 0 for all other m. -/
noncomputable def exS : ℕ → ℝ := Op.sp (fun j => 2^(j+1)) fun j => 1/((j+1:ℕ):ℝ)^2

/-- It is summable, but k·Σ_{m≥k}e_m² is unbounded. -/
theorem sparse_example : Summable exS ∧ ∀ B : ℝ, ∃ h : ℕ, ENNReal.ofReal B < (h:ENNReal)*Op.Tl exS h := by
  have inj := (Op.pw_gap (c := 2) le_rfl).1.injective
  constructor
  · refine (inj.summable_iff fun t ht => Op.sp_off fun ⟨j,hj⟩ => ht ⟨j,hj⟩).1 ?_
    have : exS ∘ (fun j : ℕ => 2^(j+1)) = fun j => 1/((j+1:ℕ):ℝ)^2 := funext fun j => Op.sp_at (a := fun j => 1/((j+1:ℕ):ℝ)^2) inj j
    change Summable (exS ∘ fun j : ℕ => 2^(j+1))
    rw [this]
    exact (summable_nat_add_iff (f := fun j : ℕ => 1/(j:ℝ)^2) 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  · intro B
    have l := tendsto_pow_const_div_const_pow_of_one_lt 4 (one_lt_two (α := ℝ))
    have p : (0:ℝ) < 1/(|B|+1) := by positivity
    obtain ⟨i,hi,h1⟩ := ((l.eventually (gt_mem_nhds p)).and (eventually_ge_atTop 1)).exists
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    refine ⟨2^(j+1),?_⟩
    have one : ENNReal.ofReal (exS (2^(j+1))^2) ≤ Op.Tl exS (2^(j+1)) := by
      exact le_tsum (fun t => ENNReal.ofReal (exS (2^(j+1)+t)^2)) 0
    refine lt_of_lt_of_le ?_ (mul_le_mul_right one _)
    have v : exS (2^(j+1)) = 1/((j+1:ℕ):ℝ)^2 :=
      Op.sp_at (a := fun j => 1/((j+1:ℕ):ℝ)^2) inj j
    rw [v,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have q : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
    have big : |B|+1 < (2:ℝ)^(j+1)/((j+1:ℕ):ℝ)^4 := by
      have := one_div_lt_one_div_of_lt (by positivity) hi
      rwa [one_div_one_div,one_div_div] at this
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    rw [Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)^(j+1)*(1/((j+1:ℕ):ℝ)^2)^2 = (2:ℝ)^(j+1)/((j+1:ℕ):ℝ)^4 by
      field_simp]
    linarith [le_abs_self B]

end Kol.Rm
