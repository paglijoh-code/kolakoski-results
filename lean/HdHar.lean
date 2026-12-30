import HdPos
import XbMain
import DkLate
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# measures/history-density, Theorem 2: the harmonic sums over the second half

* `mean_top`: the mean of the sum of 1/j over the sites j of the second half, for site 0 in the first half, tends to γ.
* `short_le`: the part with j < δ·(distance to the end of the cell) has the mean at most δ.
* `halves`: the two halves of a cell and their lengths.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt

variable {x y : ℤ → Bool}

/-- Σ 1/j over 1 ≤ j < n. -/
noncomputable def Hm' (n : ℕ) : ℝ := ∑ j ∈ Finset.Ico 1 n, (1:ℝ)/j

lemma Hm'_succ {n : ℕ} (h : 1 ≤ n) : Hm' (n+1) = Hm' n+1/n := by unfold Hm'; rw [Finset.sum_Ico_succ_top h]
lemma Hm'_nonneg (n : ℕ) : 0 ≤ Hm' n := Finset.sum_nonneg fun _ _ => by positivity
lemma Hm'_le (n : ℕ) : Hm' n ≤ n := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j hj => ?_).trans ?_
  · have := (Finset.mem_Ico.1 hj).1
    exact div_le_one_of_le₀ (by exact_mod_cast this) (by positivity)
  · rw [Nat.card_Ico,nsmul_eq_mul,mul_one]; exact_mod_cast Nat.sub_le _ _
lemma Hm'_sub {a b : ℕ} (a1 : 1 ≤ a) (ab : a ≤ b) : ∑ j ∈ Finset.Ico a b, (1:ℝ)/j = Hm' b-Hm' a :=
  eq_sub_of_add_eq' (Finset.sum_Ico_consecutive _ a1 ab)
lemma Hm'_sum (L : ℕ) : ∑ b ∈ Finset.Ico 1 (L+1), Hm' b = L*Hm' (L+1)-L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Ico_succ_top (by omega),ih,Hm'_succ (n := L+1) (by omega)]
    push_cast; field_simp; ring
lemma Hm'_har (n : ℕ) : Hm' (n+1) = (harmonic n:ℝ) := by
  induction n with
  | zero => simp [Hm']
  | succ n ih => rw [Hm'_succ (by omega),ih,harmonic_succ]; push_cast; rw [one_div]
lemma Hm'_lim : Tendsto (fun n : ℕ => Hm' (n+1)-Real.log n) atTop (𝓝 Real.eulerMascheroniConstant) := by
  simp only [Hm'_har]; exact Real.tendsto_harmonic_sub_log
lemma Hm'_bd {n : ℕ} (h : 1 ≤ n) : ‖Hm' (n+1)-Real.log n‖ ≤ 1 := by
  have a := harm le_rfl h
  have e : ∑ j ∈ Finset.Ico 1 n, (1:ℝ)/j = Hm' n := rfl
  rw [Hm'_succ h]
  rw [e,Nat.cast_one,div_one,div_one] at a
  have : 0 ≤ 1/(n:ℝ) := by positivity
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [a.1,a.2]

/-- Mass transport in the h-cells, for a function that is bounded on the rows. -/
lemma tile_mean (h : ℕ) {φ : (ℤ → Bool) → ℝ} (m : Measurable φ) {C : ℝ} (b : ∀ x ∈ Xs, |φ x| ≤ C) :
    ∫ x, tileAvg h φ x ∂nu = ∫ x, φ x ∂nu := by
  have mX : MeasurableSet Xs := DZ.isClosed_Xs.measurableSet
  have t := integral_tileAvg_mul nu_mem h (m.indicator mX) (g := fun _ => 1) measurable_const (M := max C 0) (N := 1)
    (fun x => by
      by_cases q : x ∈ Xs
      · rw [indicator_of_mem q]; exact (b x q).trans (le_max_left _ _)
      · rw [indicator_of_notMem q,abs_zero]; exact le_max_right _ _) (fun _ => by norm_num) fun _ _ _ _ _ => rfl
  simp only [mul_one] at t
  rw [← integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => show tileAvg h (Xs.indicator φ) x = tileAvg h φ x by
      unfold tileAvg; congr 1
      exact Finset.sum_congr rfl fun z _ => indicator_of_mem (zsh_mem_Xs hx z) _),t]
  exact integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => indicator_of_mem hx _)

/-- The length of the h-cell as a natural number. -/
def lN (h : ℕ) (x : ℤ → Bool) : ℕ := (th h x-tl h x).toNat
lemma lN_cast (h : ℕ) (hx : x ∈ Xs) : (lN h x:ℤ) = th h x-tl h x := by
  have := tl_nonpos_th_pos h hx; exact Int.toNat_of_nonneg (by omega)
lemma lN_ln (h : ℕ) (hx : x ∈ Xs) : (lN h x:ℝ) = ln h x := by
  have := lN_cast h hx; unfold ln; exact_mod_cast this
lemma lN_pos (h : ℕ) (hx : x ∈ Xs) : 1 ≤ lN h x := by
  have := lN_cast h hx; have := tl_nonpos_th_pos h hx; omega
lemma tn_le (h : ℕ) (hx : x ∈ Xs) : tn h x ≤ 2^h := by
  have := tn_cast h hx; have := (tile_bounds h hx).2; exact_mod_cast (by omega : (tn h x:ℤ) ≤ 2^h)
lemma tn_zsh (h : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl h x ≤ z ∧ z < th h x) : (tn h (zsh z x):ℤ) = th h x-z := by
  rw [tn_cast h (zsh_mem_Xs hx z)]; exact (tile_zsh h hx hz).2

lemma mean_Hm (h : ℕ) : ∫ x, Hm' (tn h x) ∂nu = ∫ x, (Hm' (lN h x+1)-1) ∂nu := by
  have m : Measurable fun x => Hm' (tn h x) := (measurable_from_top (f := Hm')).comp (measurable_tn h)
  rw [← tile_mean h m (C := 2^h) fun x hx => by
    rw [abs_of_nonneg (Hm'_nonneg _)]; exact (Hm'_le _).trans (by exact_mod_cast tn_le h hx)]
  refine integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => ?_)
  have L0 : (0:ℝ) < lN h x := by exact_mod_cast lN_pos h hx
  show (∑ z ∈ Finset.Ico (tl h x) (th h x), Hm' (tn h (zsh z x)))/ln h x = _
  rw [← lN_ln h hx,div_eq_iff L0.ne']
  have e : ∑ z ∈ Finset.Ico (tl h x) (th h x), Hm' (tn h (zsh z x)) = ∑ b ∈ Finset.Ico 1 (lN h x+1), Hm' b := by
    have l := lN_cast h hx
    refine Finset.sum_bij (fun z _ => tn h (zsh z x)) (fun z hz => ?_) (fun a ha b hb q => ?_) (fun b hb => ?_)
      fun _ _ => rfl
    · have hz := Finset.mem_Ico.1 hz
      have := tn_zsh h hx hz
      exact Finset.mem_Ico.2 ⟨by omega,by omega⟩
    · have := tn_zsh h hx (Finset.mem_Ico.1 ha)
      have := tn_zsh h hx (Finset.mem_Ico.1 hb)
      have q : tn h (zsh a x) = tn h (zsh b x) := q
      omega
    · have hb := Finset.mem_Ico.1 hb
      have hz : tl h x ≤ th h x-b ∧ th h x-b < th h x := ⟨by omega,by omega⟩
      have := tn_zsh h hx hz
      exact ⟨th h x-b,Finset.mem_Ico.2 hz,by omega⟩
  rw [e,Hm'_sum]; ring

lemma measurable_lN (h : ℕ) : Measurable (lN h) :=
  (measurable_from_top (f := Int.toNat)).comp ((measurable_th h).sub (measurable_tl h))

lemma lN_le (h : ℕ) (hx : x ∈ Xs) : lN h x ≤ 2^(h+1) := by
  have := lN_cast h hx; have := tile_bounds h hx
  have : (lN h x:ℤ) ≤ 2^(h+1) := by rw [pow_succ]; omega
  exact_mod_cast this

lemma mean_lN : Tendsto (fun h => ∫ x, Hm' (lN h x+1) ∂nu-Es.el h) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have mH (h : ℕ) : Measurable fun x => Hm' (lN h x+1) :=
    (measurable_from_top (f := fun n => Hm' (n+1))).comp (measurable_lN h)
  have mL (h : ℕ) : Measurable fun x => Real.log (lN h x) :=
    (measurable_from_top (f := fun n : ℕ => Real.log n)).comp (measurable_lN h)
  have t := tendsto_integral_of_dominated_convergence (μ := nu) (F := fun h x => Hm' (lN h x+1)-Real.log (lN h x))
    (f := fun _ => Real.eulerMascheroniConstant) (fun _ => (1:ℝ)) (fun h => ((mH h).sub (mL h)).aestronglyMeasurable)
    (integrable_const _) (fun h => (ae_Xs nu_mem).mono fun x hx => Hm'_bd (lN_pos h hx)) (by
      filter_upwards [ae_Xs nu_mem,ln_tendsto nu_mem] with x hx l
      refine Hm'_lim.comp (tendsto_natCast_atTop_iff (R := ℝ) |>.1 (l.congr fun h => (lN_ln h hx).symm)))
  rw [integral_const,probReal_univ,one_smul] at t
  refine t.congr fun h => ?_
  have iH : Integrable (fun x => Hm' (lN h x+1)) nu := .of_bound (mH h).aestronglyMeasurable ((2^(h+1)+1:ℕ):ℝ)
    ((ae_Xs nu_mem).mono fun x hx => by
      rw [Real.norm_of_nonneg (Hm'_nonneg _)]
      exact (Hm'_le _).trans (Nat.cast_le.2 (Nat.succ_le_succ (lN_le h hx))))
  have iL : Integrable (fun x => Real.log (lN h x)) nu := .of_bound (mL h).aestronglyMeasurable ((2^(h+1):ℕ):ℝ)
    ((ae_Xs nu_mem).mono fun x hx => by
      have : (1:ℝ) ≤ lN h x := by exact_mod_cast lN_pos h hx
      rw [Real.norm_of_nonneg (Real.log_nonneg this)]
      exact (Real.log_le_self (by linarith)).trans (Nat.cast_le.2 (lN_le h hx)))
  rw [integral_sub iH iL]
  congr 1
  exact integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => congrArg Real.log (lN_ln h hx))

/-- The sum of 1/j over the second half, if site 0 lies in the first half of its (h+1)-cell. -/
noncomputable def At (h : ℕ) (x : ℤ → Bool) : ℝ := ∑ j ∈ Finset.Ico (tn h x) (tn (h+1) x), (1:ℝ)/j

lemma At_eq (h : ℕ) (hx : x ∈ Xs) : At h x = Hm' (tn (h+1) x)-Hm' (tn h x) := Hm'_sub (tn_pos h hx) (tn_mono h hx)

lemma int_Hm (h : ℕ) : Integrable (fun x => Hm' (tn h x)) nu :=
  .of_bound ((measurable_from_top (f := Hm')).comp (measurable_tn h)).aestronglyMeasurable ((2^h:ℕ):ℝ)
    ((ae_Xs nu_mem).mono fun x hx => by
      show ‖Hm' (tn h x)‖ ≤ _
      rw [Real.norm_of_nonneg (Hm'_nonneg _)]; exact (Hm'_le _).trans (Nat.cast_le.2 (tn_le h hx)))

/-- **The constant γ.** -/
theorem mean_top : Tendsto (fun h => ∫ x, At h x ∂nu) atTop (𝓝 gam) := by
  have a := (mean_lN.comp (tendsto_add_atTop_nat 1)).sub mean_lN |>.add Xb.el_step
  rw [sub_self,zero_add] at a
  refine a.congr fun h => ?_
  rw [integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => At_eq h hx),integral_sub (int_Hm _) (int_Hm _),
    mean_Hm,mean_Hm]
  have i (h : ℕ) : Integrable (fun x => Hm' (lN h x+1)) nu :=
    .of_bound ((measurable_from_top (f := fun n => Hm' (n+1))).comp (measurable_lN h)).aestronglyMeasurable
      ((2^(h+1)+1:ℕ):ℝ) ((ae_Xs nu_mem).mono fun x hx => by
        show ‖Hm' (lN h x+1)‖ ≤ _
        rw [Real.norm_of_nonneg (Hm'_nonneg _)]
        exact (Hm'_le _).trans (Nat.cast_le.2 (Nat.succ_le_succ (lN_le h hx))))
  rw [integral_sub (i _) (integrable_const _),integral_sub (i _) (integrable_const _)]
  show ∫ x, Hm' (lN (h+1) x+1) ∂nu-Es.el (h+1)-_+_ = _
  ring

/-! ### The halves -/

/-- **The two halves of the (h+1)-cell of site 0**: c is the end of the cell of its first letter in the row h. -/
theorem halves (h : ℕ) (hx : x ∈ Xs) : ∃ c : ℤ, tl (h+1) x < c ∧ c ≤ th (h+1) x ∧
    c = th h (zsh (tl (h+1) x) x)+tl (h+1) x ∧ tl h (zsh (tl (h+1) x) x) = 0 ∧
    ∀ z, tl (h+1) x ≤ z → z < th (h+1) x → (z < c → (tn h (zsh z x):ℤ) = c-z) ∧
      (c ≤ z → tn h (zsh z x) = tn (h+1) (zsh z x)) := by
  have hy : DD^[h] x ∈ Xs := Sr.it_Xs h hx
  set y := DD^[h] x
  have b := tl_nonpos_th_pos 1 hy
  have m := Dk.En_mono h hx
  have tl' : tl (h+1) x = Dk.En h x (tl 1 y) := by rw [← Dk.En_zero,Sr.En_comp,Dk.En_zero]
  have th' : th (h+1) x = Dk.En h x (th 1 y) := by rw [← Dk.En_one,Sr.En_comp,Dk.En_one]
  have two : th 1 y ≤ tl 1 y+2 := by
    have q := tile_bounds 1 (zsh_mem_Xs hy (tl 1 y))
    have := (tile_zsh 1 hy (z := tl 1 y) ⟨le_rfl,by omega⟩).2
    omega
  have s := Dk.tile_start h hx (i := tl 1 y) (z := tl (h+1) x) ⟨by rw [tl'],by rw [tl']; exact m (by omega)⟩
  refine ⟨Dk.En h x (tl 1 y+1),by rw [tl']; exact m (by omega),by rw [th']; exact m.monotone (by omega),
    by rw [s.2]; ring,by rw [s.1,tl',sub_self],fun z z0 z1 => ?_⟩
  obtain ⟨i,hi⟩ := Dk.exists_tile h hx z
  have e := (Dk.tile_start h hx hi).2
  have i0 : tl 1 y ≤ i := by
    by_contra q
    have := m.monotone (show i+1 ≤ tl 1 y by omega)
    omega
  have i1 : i < th 1 y := by
    by_contra q
    have := m.monotone (show th 1 y ≤ i by omega)
    omega
  have t := tn_cast h (zsh_mem_Xs hx z)
  constructor
  · intro zc
    have : i < tl 1 y+1 := m.lt_iff_lt.1 (hi.1.trans_lt zc)
    obtain rfl : i = tl 1 y := by omega
    rw [t,e]
  · intro zc
    have : tl 1 y+1 < i+1 := m.lt_iff_lt.1 (zc.trans_lt hi.2)
    have q : i+1 = th 1 y := by omega
    have := tn_zsh (h+1) hx ⟨z0,z1⟩
    rw [q,← th'] at e
    omega

/-- For each j, at most j sites of a cell lie in its first half with the site j in its second half. -/
lemma few (h : ℕ) (hx : x ∈ Xs) (j : ℕ) : ((Finset.Ico (tl (h+1) x) (th (h+1) x)).filter
    fun z => tn h (zsh z x) ≤ j ∧ j < tn (h+1) (zsh z x)).card ≤ j := by
  obtain ⟨c,-,-,-,-,H⟩ := halves h hx
  refine (Finset.card_le_card (t := Finset.Ico (c-j) c) fun z hz => ?_).trans (by simp)
  obtain ⟨a,b,d⟩ := Finset.mem_filter.1 hz
  have a := Finset.mem_Ico.1 a
  have q := H z a.1 a.2
  rcases lt_or_ge z c with p | p
  · have := q.1 p; exact Finset.mem_Ico.2 ⟨by omega,p⟩
  · have := q.2 p; omega

/-- The part of the sum with j < δ·(distance to the end). -/
noncomputable def Yt (δ : ℝ) (h : ℕ) (x : ℤ → Bool) : ℝ :=
  ∑ j ∈ (Finset.Ico (tn h x) (tn (h+1) x)).filter (fun j : ℕ => ¬δ*tn (h+1) x ≤ j), (1:ℝ)/j

lemma Yt_nonneg (δ : ℝ) (h : ℕ) (x : ℤ → Bool) : 0 ≤ Yt δ h x := Finset.sum_nonneg fun _ _ => by positivity
lemma Yt_le (δ : ℝ) (h : ℕ) (hx : x ∈ Xs) : Yt δ h x ≤ (2^(h+1):ℕ) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ico 1 (tn (h+1) x)) (fun j hj => ?_)
    fun _ _ _ => by positivity).trans ((Hm'_le _).trans (Nat.cast_le.2 (tn_le _ hx)))
  have := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
  have := tn_pos h hx
  exact Finset.mem_Ico.2 ⟨by omega,by omega⟩
lemma meas_two (F : ℕ → ℕ → ℝ) (h : ℕ) : Measurable fun x => F (tn h x) (tn (h+1) x) := by
  have a : Measurable fun p : ℕ × ℕ => F p.1 p.2 := measurable_of_countable _
  exact a.comp ((measurable_tn h).prodMk (measurable_tn (h+1)))
lemma measurable_Yt (δ : ℝ) (h : ℕ) : Measurable (Yt δ h) :=
  meas_two (fun a b => ∑ j ∈ (Finset.Ico a b).filter (fun j : ℕ => ¬δ*b ≤ j), (1:ℝ)/j) h

/-- **Short distances contribute at most δ.** -/
theorem short_le {δ : ℝ} (h0 : 0 < δ) (h : ℕ) : ∫ x, Yt δ h x ∂nu ≤ δ := by
  rw [← tile_mean (h+1) (measurable_Yt δ h) (C := (2^(h+1):ℕ)) fun x hx => by
    rw [abs_of_nonneg (Yt_nonneg _ _ _)]; exact Yt_le δ h hx]
  have w : ∫ _, δ ∂nu = δ := by rw [integral_const,probReal_univ,one_smul]
  refine le_trans ?_ w.le
  refine integral_mono_of_nonneg ((ae_Xs nu_mem).mono fun x hx =>
    div_nonneg (Finset.sum_nonneg fun _ _ => Yt_nonneg _ _ _) (ln_pos _ hx).le) (integrable_const _) ?_
  refine (ae_Xs nu_mem).mono fun x hx => ?_
  show _/_ ≤ δ
  have L0 : (0:ℝ) < lN (h+1) x := by exact_mod_cast lN_pos _ hx
  rw [← lN_ln _ hx,div_le_iff₀ L0]
  set L := lN (h+1) x with hL
  set J := (Finset.Ico 1 (L+1)).filter fun j : ℕ => (j:ℝ) < δ*L
  have cJ : (J.card:ℝ) ≤ δ*L := by
    have s : J ⊆ Finset.Ico 1 ⌈δ*L⌉₊ := fun j hj => by
      obtain ⟨a,b⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 a).1,Nat.lt_ceil.2 b⟩
    have c := Finset.card_le_card s
    rw [Nat.card_Ico] at c
    have d := Nat.ceil_lt_add_one (show 0 ≤ δ*L by positivity)
    have p : 0 < ⌈δ*(L:ℝ)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have : ((J.card+1:ℕ):ℝ) ≤ ⌈δ*(L:ℝ)⌉₊ := Nat.cast_le.2 (by omega)
    push_cast at this; linarith
  have one (z : ℤ) (hz : z ∈ Finset.Ico (tl (h+1) x) (th (h+1) x)) : Yt δ h (zsh z x) ≤
      ∑ j ∈ J, if tn h (zsh z x) ≤ j ∧ j < tn (h+1) (zsh z x) then (1:ℝ)/j else 0 := by
    have hz := Finset.mem_Ico.1 hz
    have t := tn_zsh (h+1) hx hz
    have l := lN_cast (h+1) hx
    have p := tn_pos h (zsh_mem_Xs hx z)
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => by positivity
    obtain ⟨a,b⟩ := Finset.mem_filter.1 hj
    have a := Finset.mem_Ico.1 a
    have le : tn (h+1) (zsh z x) ≤ L := by omega
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega,by omega⟩,?_⟩,a⟩
    exact (not_le.1 b).trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.2 le) h0.le)
  refine (Finset.sum_le_sum one).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul J _ 1 fun j hj => ?_).trans (by rw [nsmul_eq_mul,mul_one]; exact cJ)
  have j1 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).1
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_one_of_le₀ (Nat.cast_le.2 (few h hx j)) (Nat.cast_nonneg _)
end Kol.Hd
