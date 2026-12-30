import SrHalf
import SrJs

/-! short-returns, (5.7) and (5.8): the information of one level, cell by cell. The (m+1)-cell of
site 0 has a first half (its first m-cell) and, below the letter 2, a second half. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

lemma th_succ (m : ℕ) (x : ℤ → Bool) :
    th (m+1) x = Dk.En m x (st (DD^[m] x)+rs (hd (DD^[m] x)) 1) := by
  induction m generalizing x with
  | zero => simp [th,Dk.En]
  | succ m ih => rw [th,ih (DD x),Dk.En,Function.iterate_succ_apply]

lemma it_Xs (m : ℕ) (hx : x ∈ Xs) : DD^[m] x ∈ Xs := by
  induction m generalizing x with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih (DD_mem_Xs hx)

/-- The sequence seen from the first site of the (m+1)-cell of site 0. -/
def s0 (m : ℕ) (x : ℤ → Bool) : ℤ → Bool := zsh (tl (m+1) x) x
/-- The sequence seen from the end of the first half. -/
def s1 (m : ℕ) (x : ℤ → Bool) : ℤ → Bool := zsh (th m (s0 m x)) (s0 m x)
/-- The (m+1)-cell has two halves: it lies below the letter 2. -/
def Two (m : ℕ) (x : ℤ → Bool) : Prop := th m (s0 m x) < th (m+1) x-tl (m+1) x
/-- λ_t: the share of the first half. -/
noncomputable def lam (m : ℕ) (x : ℤ → Bool) : ℝ := ln m (s0 m x)/ln (m+1) x

/-- The places of the halves. -/
lemma places (m : ℕ) (hx : x ∈ Xs) :
    s0 m x ∈ Xs ∧ s1 m x ∈ Xs ∧ tl m (s0 m x) = 0 ∧ 0 < th m (s0 m x) ∧
    th m (s0 m x) ≤ th (m+1) x-tl (m+1) x ∧
    (Two m x → tl m (s1 m x) = 0 ∧ th m (s1 m x) = th (m+1) x-tl (m+1) x-th m (s0 m x)) := by
  have hy := it_Xs m hx
  have hN := noTri_of_mem_Xs hy
  have r1 := rs_one (noTri_hd hN) (isRS_hd hN)
  have e0 := tl_succ m x
  have e1 := th_succ m x
  set i := st (DD^[m] x)
  have mo := En_mono m hx
  have i1 := mo (show i < i+1 by omega)
  have a := En_zsh m hx (z := tl (m+1) x) (i := i) ⟨e0.ge,by omega⟩
  have X0 : s0 m x ∈ Xs := zsh_mem_Xs hx _
  have t0 : tl m (s0 m x) = 0 := by
    rw [← En_zero,s0,a,add_zero]; omega
  have t1 : th m (s0 m x) = Dk.En m x (i+1)-tl (m+1) x := by rw [← En_one,s0,a]
  have r : s1 m x = zsh (Dk.En m x (i+1)) x := by
    rw [s1,t1]; unfold s0; rw [zsh_zsh]; congr 1; ring
  refine ⟨X0,zsh_mem_Xs X0 _,t0,by omega,?_,fun w => ?_⟩
  · have := mo.monotone (show i+1 ≤ i+rs (hd (DD^[m] x)) 1 by rw [r1]; split_ifs <;> omega)
    omega
  · have r2 : rs (hd (DD^[m] x)) 1 = 2 := by
      rw [r1]; rw [r1] at e1
      split_ifs at e1 ⊢ with h
      · rfl
      · unfold Two at w; omega
    rw [r2] at e1
    have i2 := mo (show i+1 < i+1+1 by omega)
    have b := En_zsh m hx (z := Dk.En m x (i+1)) (i := i+1) ⟨le_rfl,i2⟩
    rw [← En_zero,← En_one,r,b,b,add_zero,add_assoc,show (1:ℤ)+1 = 2 from rfl]
    omega

/-- An average over the cell is the weighted mean of the averages over its halves. -/
lemma split_two (m : ℕ) (hx : x ∈ Xs) (w : Two m x) (φ : (ℤ → Bool) → ℝ) :
    tileAvg (m+1) φ x = lam m x*tileAvg m φ (s0 m x)+(1-lam m x)*tileAvg m φ (s1 m x) ∧
    0 < lam m x ∧ lam m x < 1 ∧ 1-lam m x = ln m (s1 m x)/ln (m+1) x := by
  obtain ⟨X0,X1,t0,p,q,r⟩ := places m hx
  obtain ⟨t1,h1⟩ := r w
  have w : th m (s0 m x) < th (m+1) x-tl (m+1) x := w
  have l := ln_pos (m+1) hx
  have l0 := ln_pos m X0
  have l1 := ln_pos m X1
  have e : ln (m+1) x = ln m (s0 m x)+ln m (s1 m x) := by
    unfold ln; rw [t0,t1,h1]; push_cast; ring
  have c : 1-lam m x = ln m (s1 m x)/ln (m+1) x := by
    rw [lam,eq_div_iff l.ne',sub_mul,div_mul_cancel₀ _ l.ne']; linarith
  have c1 := div_pos l1 l
  refine ⟨?_,div_pos l0 l,by rw [← c] at c1; linarith,c⟩
  have s : ∑ z ∈ Finset.Ico (tl (m+1) x) (th (m+1) x), φ (zsh z x) =
      ∑ z ∈ Finset.Ico 0 (th m (s0 m x)), φ (zsh z (s0 m x))+
      ∑ z ∈ Finset.Ico 0 (th m (s1 m x)), φ (zsh z (s1 m x)) := by
    have k0 : ∑ z ∈ Finset.Ico 0 (th m (s0 m x)), φ (zsh z (s0 m x)) =
        ∑ z ∈ Finset.Ico (tl (m+1) x) (tl (m+1) x+th m (s0 m x)), φ (zsh z x) := by
      refine Finset.sum_bij (fun z _ => tl (m+1) x+z) (fun z hz => ?_) (fun a _ b _ e => by omega)
        (fun z hz => ⟨z-tl (m+1) x,?_,by omega⟩) fun z _ => ?_
      · rw [Finset.mem_Ico] at *; omega
      · rw [Finset.mem_Ico] at *; omega
      · unfold s0; rw [zsh_zsh]; congr 2; ring
    have k1 : ∑ z ∈ Finset.Ico 0 (th m (s1 m x)), φ (zsh z (s1 m x)) =
        ∑ z ∈ Finset.Ico (tl (m+1) x+th m (s0 m x)) (th (m+1) x), φ (zsh z x) := by
      refine Finset.sum_bij (fun z _ => tl (m+1) x+th m (s0 m x)+z) (fun z hz => ?_)
        (fun a _ b _ e => by omega) (fun z hz => ⟨z-(tl (m+1) x+th m (s0 m x)),?_,by omega⟩) fun z _ => ?_
      · rw [Finset.mem_Ico] at *; omega
      · rw [Finset.mem_Ico] at *; omega
      · unfold s1; rw [zsh_zsh]
        have (t : ℤ) : zsh t (s0 m x) = zsh (tl (m+1) x+t) x := by
          unfold s0; rw [zsh_zsh]; congr 1; ring
        rw [this]; congr 2; ring
    rw [k0,k1,← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  rw [c,lam]
  unfold tileAvg
  rw [s,t0,t1]
  generalize ∑ z ∈ Finset.Ico 0 (th m (s0 m x)), φ (zsh z (s0 m x)) = A
  generalize ∑ z ∈ Finset.Ico 0 (th m (s1 m x)), φ (zsh z (s1 m x)) = B
  field_simp

/-- Below the letter 1 the cell is its only half. -/
lemma split_one (m : ℕ) (hx : x ∈ Xs) (w : ¬ Two m x) :
    tl m x = tl (m+1) x ∧ th m x = th (m+1) x := by
  obtain ⟨X0,-,t0,p,q,-⟩ := places m hx
  unfold Two at w
  have tx := tl_nonpos_th_pos (m+1) hx
  have a := tile_zsh m X0 (z := -tl (m+1) x) (by omega)
  have : zsh (-tl (m+1) x) (s0 m x) = x := by unfold s0; rw [zsh_zsh,neg_add_cancel,zsh_zero]
  rw [this] at a
  omega

/-- The average of a function of the type. -/
lemma avg_type (n m : ℕ) (F : List Bool → ℝ) (x : ℤ → Bool) :
    tileAvg m (fun y => F (kz n y)) x = ∑ v ∈ KS n, pt n m v x*F v := by
  unfold pt tileAvg
  rw [Finset.sum_congr rfl fun v _ => div_mul_eq_mul_div _ _ _,← Finset.sum_div]
  congr 1
  rw [Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _,Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single_of_mem _ (kz_mem_KS n (zsh z x))]
  · rw [indicator_of_mem (s := {y | kz n y = kz n (zsh z x)}) rfl,one_mul]
  · intro v _ hv
    rw [indicator_of_notMem (s := {y | kz n y = v}) (fun k => hv k.symm),zero_mul]

lemma avg_const (m : ℕ) (hx : x ∈ Xs) {φ : (ℤ → Bool) → ℝ} {c : ℝ}
    (h : ∀ z, tl m x ≤ z → z < th m x → φ (zsh z x) = c) : tileAvg m φ x = c := by
  rw [tileAvg,Finset.sum_congr rfl fun z hz => h z (Finset.mem_Ico.1 hz).1 (Finset.mem_Ico.1 hz).2,
    Finset.sum_const,nsmul_eq_mul,card_tile m hx,mul_div_cancel_left₀ _ (ln_pos m hx).ne']

lemma pt_nonneg (n m : ℕ) (v : List Bool) (hx : x ∈ Xs) : 0 ≤ pt n m v x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) (ln_pos m hx).le
lemma pt_le (n m : ℕ) (v : List Bool) (hx : x ∈ Xs) : pt n m v x ≤ 1 :=
  (abs_le.1 (tileAvg_abs_le m (ind_le n v) hx)).2
lemma pt_sum (n m : ℕ) (hx : x ∈ Xs) : ∑ v ∈ KS n, pt n m v x = 1 := by
  have := avg_type n m (fun _ => 1) x
  rw [avg_const m hx fun _ _ _ => rfl] at this
  rw [this]; exact Finset.sum_congr rfl fun v _ => (mul_one _).symm

/-- A type has a positive share exactly when it occurs. -/
lemma pt_zero (n m : ℕ) (v : List Bool) (hx : x ∈ Xs) :
    pt n m v x = 0 ↔ ∀ z, tl m x ≤ z → z < th m x → kz n (zsh z x) ≠ v := by
  rw [pt,tileAvg,div_eq_zero_iff,or_iff_left (ln_pos m hx).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _]
  refine ⟨fun h z a b k => ?_,fun h z hz => ?_⟩
  · have := h z (Finset.mem_Ico.2 ⟨a,b⟩)
    rw [indicator_of_mem (s := {y | kz n y = v}) k] at this
    exact one_ne_zero this
  · exact indicator_of_notMem (s := {y | kz n y = v})
      (h z (Finset.mem_Ico.1 hz).1 (Finset.mem_Ico.1 hz).2) _

lemma Ent_const {n m : ℕ} (h : n ≤ m) (hx : x ∈ Xs) {z : ℤ} (a : tl m x ≤ z) (b : z < th m x) :
    Ent n m (zsh z x) = Ent n m x :=
  Finset.sum_congr rfl fun v _ => by
    rw [pt_type h (zsh_mem_Xs hx z) hx (kz_zsh m hx ⟨a,b⟩)]

/-- The information of the level m+1 in the cell of site 0, in nats. -/
noncomputable def inf (n m : ℕ) (x : ℤ → Bool) : ℝ := Ent n (m+1) x-tileAvg (m+1) (Ent n m) x

/-- Δ_n: the distance of the laws of the n-type in the two halves. -/
noncomputable def Del (n m : ℕ) (x : ℤ → Bool) : ℝ :=
  open Classical in if Two m x then (∑ v ∈ KS n, |pt n m v (s0 m x)-pt n m v (s1 m x)|)/2 else 0

lemma inf_two {n m : ℕ} (h : n ≤ m) (hx : x ∈ Xs) (w : Two m x) :
    inf n m x = ∑ v ∈ KS n, JT (lam m x) (pt n m v (s0 m x)) (pt n m v (s1 m x)) := by
  obtain ⟨X0,X1,-⟩ := places m hx
  have a (v : List Bool) := (split_two m hx w ({y | kz n y = v}.indicator fun _ => 1)).1
  have b := (split_two m hx w (Ent n m)).1
  rw [avg_const m X0 fun z a b => Ent_const h X0 a b,avg_const m X1 fun z a b => Ent_const h X1 a b] at b
  rw [inf,b]
  unfold Ent JT
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sub_sub]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by rw [pt,a v]; rfl
lemma tileAvg_one (m : ℕ) (hx : x ∈ Xs) (w : ¬ Two m x) (φ : (ℤ → Bool) → ℝ) :
    tileAvg (m+1) φ x = tileAvg m φ x := by
  obtain ⟨a,b⟩ := split_one m hx w
  unfold tileAvg ln; rw [a,b]
lemma inf_one {n m : ℕ} (h : n ≤ m) (hx : x ∈ Xs) (w : ¬ Two m x) : inf n m x = 0 := by
  rw [inf,tileAvg_one m hx w,avg_const m hx fun z a b => Ent_const h hx a b,sub_eq_zero]
  exact Finset.sum_congr rfl fun v _ => by rw [pt,tileAvg_one m hx w]; rfl

/-- **(5.7)** in one cell. -/
theorem inf_bounds {n m : ℕ} (h : n ≤ m) (hx : x ∈ Xs) :
    2*(lam m x*(1-lam m x)*Del n m x^2) ≤ inf n m x ∧ inf n m x ≤ Del n m x*Real.log 2 := by
  classical
  by_cases w : Two m x
  · obtain ⟨X0,X1,-⟩ := places m hx
    obtain ⟨-,l0,l1,-⟩ := split_two m hx w fun _ => 0
    rw [inf_two h hx w,Del,ite_eq_left w]
    exact ⟨js_low l0 l1 (fun v _ => pt_nonneg n m v X0) (fun v _ => pt_nonneg n m v X1) (pt_sum n m X0)
      (pt_sum n m X1),js_up l0 l1 (fun v _ => pt_nonneg n m v X0) (fun v _ => pt_nonneg n m v X1)
      ((pt_sum n m X0).trans (pt_sum n m X1).symm)⟩
  · rw [inf_one h hx w,Del,ite_eq_right w]; norm_num

lemma measurable_pt (n m : ℕ) (v : List Bool) : Measurable (pt n m v) :=
  measurable_tileAvg m (meas_ind n v)
lemma measurable_Ent (n m : ℕ) : Measurable (Ent n m) :=
  Finset.measurable_fun_sum _ fun v _ => Real.continuous_negMulLog.measurable.comp (measurable_pt n m v)

/-- Averaging over the cells does not change the mean. -/
lemma avg_mean (hη : η ∈ MX) (m : ℕ) {φ : (ℤ → Bool) → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x ∈ Xs, |φ x| ≤ C) : ∫ x, tileAvg m φ x ∂η = ∫ x, φ x ∂η := by
  classical
  have := MX.prob hη
  have mX : MeasurableSet (Xs : Set (ℤ → Bool)) := DZ.isClosed_Xs.measurableSet
  obtain ⟨x0,h0⟩ := (ae_Xs hη).exists
  have C0 := (abs_nonneg _).trans (hC x0 h0)
  have t := integral_tileAvg_mul hη m (φ := Xs.indicator φ) (g := fun _ => 1) (hφ.indicator mX)
    measurable_const (M := C) (N := 1) (fun x => by
      by_cases h : x ∈ Xs
      · rw [indicator_of_mem h]; exact hC x h
      · rw [indicator_of_notMem h,abs_zero]; exact C0) (fun _ => by rw [abs_one]) (fun _ _ _ _ _ => rfl)
  simp only [mul_one] at t
  have a : ∫ x, tileAvg m φ x ∂η = ∫ x, tileAvg m (Xs.indicator φ) x ∂η := by
    refine integral_congr_ae ((ae_Xs hη).mono fun x hx => ?_)
    unfold tileAvg; congr 1
    exact Finset.sum_congr rfl fun z _ => (indicator_of_mem (zsh_mem_Xs hx z) φ).symm
  rw [a,t]
  exact integral_congr_ae ((ae_Xs hη).mono fun x hx => indicator_of_mem hx φ)

lemma Ent_abs (n m : ℕ) : ∀ x ∈ Xs, |Ent n m x| ≤ (KS n).card := fun x hx => by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones,Nat.cast_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have a := pt_nonneg n m v hx
  rw [abs_of_nonneg (Real.negMulLog_nonneg a (pt_le n m v hx)),Nat.cast_one]
  linarith [Real.negMulLog_le_one_sub_self a]

lemma avg_int (hη : η ∈ MX) (m : ℕ) {φ : (ℤ → Bool) → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x ∈ Xs, |φ x| ≤ C) : Integrable (tileAvg m φ) η := by
  have := MX.prob hη
  refine .of_bound (measurable_tileAvg m hφ).aestronglyMeasurable C ((ae_Xs hη).mono fun x hx => ?_)
  rw [Real.norm_eq_abs,tileAvg,abs_div,abs_of_pos (ln_pos m hx),div_le_iff₀ (ln_pos m hx)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun z _ => hC _ (zsh_mem_Xs hx z)).trans (le_of_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,card_tile m hx,mul_comm]

lemma inf_int (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) : Integrable (inf n m) η :=
  (Ent_int hη (h.trans (Nat.le_succ m))).sub (avg_int hη (m+1) (measurable_Ent n m) (Ent_abs n m))

/-- The information of a level is the mean of the information in the cells. -/
theorem Inf_mean (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) : Inf η n m = ∫ x, inf n m x ∂η := by
  rw [Inf_eq hη h,← Ent_eq hη h,← Ent_eq hη (h.trans (Nat.le_succ m))]
  unfold inf
  rw [integral_sub (Ent_int hη (h.trans (Nat.le_succ m)))
    (avg_int hη (m+1) (measurable_Ent n m) (Ent_abs n m)),avg_mean hη _ (measurable_Ent n m) (Ent_abs n m)]

end Kol.Sr
#print axioms Kol.Sr.inf_bounds
#print axioms Kol.Sr.Inf_mean
