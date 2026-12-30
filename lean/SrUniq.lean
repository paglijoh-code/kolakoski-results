import SrTwo

/-! short-returns, (5.8) and Theorem U(a): the n-types that occur in one half only, and those that
occur once in the cell. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

/-- The cell of height h of site 0 contains no second n-cell of the type of the n-cell of site 0:
every site of the h-cell with this n-type lies in the n-cell of site 0. For h > n this is ρ_n > h. -/
def Once (n h : ℕ) (x : ℤ → Bool) : Prop :=
  ∀ z, tl h x ≤ z → z < th h x → kz n (zsh z x) = kz n x → tl n x ≤ z ∧ z < th n x

/-- The n-type of site 0 occurs in both halves of its (m+1)-cell. -/
def Both (n m : ℕ) (x : ℤ → Bool) : Prop :=
  Two m x ∧ pt n m (kz n x) (s0 m x) ≠ 0 ∧ pt n m (kz n x) (s1 m x) ≠ 0

lemma tile_le {n h : ℕ} (k : n ≤ h) (hx : x ∈ Xs) : tl h x ≤ tl n x ∧ th n x ≤ th h x := by
  induction h, k using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ h _ ih => have := tile_mono h hx; omega

lemma Once.anti {n h h' : ℕ} (k : h ≤ h') (hx : x ∈ Xs) (o : Once n h' x) : Once n h x := fun z a b => by
  have := tile_le k hx
  exact o z (by omega) (by omega)
lemma once_low {n h : ℕ} (k : h ≤ n) (hx : x ∈ Xs) : Once n h x := fun z a b _ => by
  have := tile_le k hx; omega

lemma s0_zsh (m : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl (m+1) x ≤ z ∧ z < th (m+1) x) :
    s0 m (zsh z x) = s0 m x := by
  unfold s0; rw [(tile_zsh _ hx hz).1,zsh_zsh]; congr 1; ring
lemma s1_zsh (m : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl (m+1) x ≤ z ∧ z < th (m+1) x) :
    s1 m (zsh z x) = s1 m x := by unfold s1; rw [s0_zsh m hx hz]
lemma two_zsh (m : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl (m+1) x ≤ z ∧ z < th (m+1) x) :
    Two m (zsh z x) ↔ Two m x := by
  unfold Two; rw [s0_zsh m hx hz,(tile_zsh _ hx hz).1,(tile_zsh _ hx hz).2,sub_sub_sub_cancel_right]

/-- The sites of the two halves, as sites of the cell. -/
lemma half_sites (m : ℕ) (hx : x ∈ Xs) (w : Two m x) :
    (∀ z, 0 ≤ z → z < th m (s0 m x) → zsh z (s0 m x) = zsh (tl (m+1) x+z) x ∧
      tl (m+1) x ≤ tl (m+1) x+z ∧ tl (m+1) x+z < th (m+1) x) ∧
    ∀ z, 0 ≤ z → z < th m (s1 m x) → zsh z (s1 m x) = zsh (tl (m+1) x+th m (s0 m x)+z) x ∧
      tl (m+1) x ≤ tl (m+1) x+th m (s0 m x)+z ∧ tl (m+1) x+th m (s0 m x)+z < th (m+1) x := by
  obtain ⟨-,-,-,p,q,r⟩ := places m hx
  have := (r w).2
  refine ⟨fun z a b => ⟨?_,by omega,by omega⟩,fun z a b => ⟨?_,by omega,by omega⟩⟩
  · unfold s0; rw [zsh_zsh]; congr 1; ring
  · unfold s1; rw [zsh_zsh]; nth_rw 2 [s0]; rw [zsh_zsh]; congr 1; ring

/-- A type that occurs once in the cell does not occur in the other half. -/
lemma once_other {n m : ℕ} (h : n ≤ m) (hx : x ∈ Xs) (w : Two m x) :
    (∀ z, 0 ≤ z → z < th m (s0 m x) → Once n (m+1) (zsh z (s0 m x)) →
      pt n m (kz n (zsh z (s0 m x))) (s1 m x) = 0) ∧
    ∀ z, 0 ≤ z → z < th m (s1 m x) → Once n (m+1) (zsh z (s1 m x)) →
      pt n m (kz n (zsh z (s1 m x))) (s0 m x) = 0 := by
  obtain ⟨X0,X1,t0,p,q,r⟩ := places m hx
  obtain ⟨t1,e1⟩ := r w
  obtain ⟨h0,h1⟩ := half_sites m hx w
  constructor
  · intro z a b o
    refine (pt_zero n m _ X1).2 fun u c d k => ?_
    rw [t1] at c
    obtain ⟨f,g⟩ := (h0 z a b).2
    obtain ⟨f',g'⟩ := (h1 u c d).2
    have tz := tile_zsh _ hx ⟨f,g⟩
    have := o (th m (s0 m x)+u-z) (by rw [(h0 z a b).1,tz.1]; omega) (by rw [(h0 z a b).1,tz.2]; omega)
      (by rw [← k,(h0 z a b).1,(h1 u c d).1,zsh_zsh]; congr 2; ring)
    have v := (tile_le h (zsh_mem_Xs X0 z)).2
    rw [(tile_zsh m X0 (z := z) (by omega)).2] at v
    omega
  · intro z a b o
    refine (pt_zero n m _ X0).2 fun u c d k => ?_
    rw [t0] at c
    obtain ⟨f,g⟩ := (h1 z a b).2
    obtain ⟨f',g'⟩ := (h0 u c d).2
    have tz := tile_zsh _ hx ⟨f,g⟩
    have := o (u-th m (s0 m x)-z) (by rw [(h1 z a b).1,tz.1]; omega) (by rw [(h1 z a b).1,tz.2]; omega)
      (by rw [← k,(h1 z a b).1,(h0 u c d).1,zsh_zsh]; congr 2; ring)
    have v := (tile_le h (zsh_mem_Xs X1 z)).1
    rw [(tile_zsh m X1 (z := z) (by omega)).1] at v
    omega

lemma avg_le (m : ℕ) (hx : x ∈ Xs) {φ ψ : (ℤ → Bool) → ℝ}
    (h : ∀ z, tl m x ≤ z → z < th m x → φ (zsh z x) ≤ ψ (zsh z x)) : tileAvg m φ x ≤ tileAvg m ψ x :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun z hz =>
    h z (Finset.mem_Ico.1 hz).1 (Finset.mem_Ico.1 hz).2) (ln_pos m hx).le

/-- log(L_{m+1}/L_m), the growth of the cell of site 0. -/
noncomputable def lg (m : ℕ) (x : ℤ → Bool) : ℝ := Real.log (ln (m+1) x/ln m x)

lemma lg_nonneg (m : ℕ) (hx : x ∈ Xs) : 0 ≤ lg m x := by
  refine Real.log_nonneg ((one_le_div (ln_pos m hx)).2 ?_)
  have := tile_mono m hx
  unfold ln; exact_mod_cast (by omega : th m x-tl m x ≤ th (m+1) x-tl (m+1) x)
lemma lg_eq (m : ℕ) (hx : x ∈ Xs) : lg m x = Real.log (ln (m+1) x)-Real.log (ln m x) :=
  Real.log_div (ln_pos _ hx).ne' (ln_pos _ hx).ne'
lemma measurable_lg (m : ℕ) : Measurable (lg m) := ((measurable_ln _).div (measurable_ln _)).log
lemma lg_one (m : ℕ) (hx : x ∈ Xs) (w : ¬ Two m x) : lg m x = 0 := by
  obtain ⟨a,b⟩ := split_one m hx w
  have : ln (m+1) x = ln m x := by unfold ln; rw [a,b]
  rw [lg,this,div_self (ln_pos m hx).ne',Real.log_one]

/-- The growth seen from the sites of the two halves. -/
lemma lg_half (m : ℕ) (hx : x ∈ Xs) (w : Two m x) :
    (∀ z, 0 ≤ z → z < th m (s0 m x) → lg m (zsh z (s0 m x)) = -Real.log (lam m x)) ∧
    ∀ z, 0 ≤ z → z < th m (s1 m x) → lg m (zsh z (s1 m x)) = -Real.log (1-lam m x) := by
  obtain ⟨X0,X1,t0,p,q,r⟩ := places m hx
  obtain ⟨t1,-⟩ := r w
  obtain ⟨h0,h1⟩ := half_sites m hx w
  constructor <;> intro z a b
  · rw [lg,ln_zsh m X0 (by omega),(h0 z a b).1,ln_zsh _ hx (h0 z a b).2,lam,← Real.log_inv,inv_div]
  · rw [lg,ln_zsh m X1 (by omega),(h1 z a b).1,ln_zsh _ hx (h1 z a b).2,(split_two m hx w fun _ => 0).2.2.2,
      ← Real.log_inv,inv_div]

/-- A lower bound for the information in a cell from bounds in its halves. -/
lemma inf_ge {n m : ℕ} (h : n ≤ m) (hx : x ∈ Xs) {φ : (ℤ → Bool) → ℝ} {F G : List Bool → ℝ}
    (h0 : ¬ Two m x → ∀ z, tl (m+1) x ≤ z → z < th (m+1) x → φ (zsh z x) ≤ 0)
    (h1 : Two m x → (∀ z, 0 ≤ z → z < th m (s0 m x) → φ (zsh z (s0 m x)) ≤ F (kz n (zsh z (s0 m x)))) ∧
      (∀ z, 0 ≤ z → z < th m (s1 m x) → φ (zsh z (s1 m x)) ≤ G (kz n (zsh z (s1 m x)))) ∧
      ∀ v, lam m x*(pt n m v (s0 m x)*F v)+(1-lam m x)*(pt n m v (s1 m x)*G v) ≤
        JT (lam m x) (pt n m v (s0 m x)) (pt n m v (s1 m x))) :
    tileAvg (m+1) φ x ≤ inf n m x := by
  by_cases w : Two m x
  · obtain ⟨X0,X1,t0,p,q,r⟩ := places m hx
    obtain ⟨t1,-⟩ := r w
    obtain ⟨a,b,c⟩ := h1 w
    obtain ⟨s,l0,l1,-⟩ := split_two m hx w φ
    have A := avg_le m X0 (φ := φ) (ψ := fun y => F (kz n y)) fun z u v => a z (by omega) v
    have B := avg_le m X1 (φ := φ) (ψ := fun y => G (kz n y)) fun z u v => b z (by omega) v
    rw [avg_type] at A B
    rw [s,inf_two h hx w]
    refine (add_le_add (mul_le_mul_of_nonneg_left A l0.le)
      (mul_le_mul_of_nonneg_left B (sub_pos.2 l1).le)).trans ?_
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => c v
  · rw [inf_one h hx w,← avg_const (m+1) hx (φ := fun _ => 0) fun _ _ _ => rfl]
    exact avg_le (m+1) hx (h0 w)

open Classical in
/-- **(5.8)** in one cell. -/
theorem inf_once {n m : ℕ} (h : n ≤ m) (hx : x ∈ Xs) :
    tileAvg (m+1) ({y | Once n (m+1) y}.indicator (lg m)) x ≤ inf n m x := by
  refine inf_ge h hx (F := fun v => if pt n m v (s1 m x) = 0 then -Real.log (lam m x) else 0)
    (G := fun v => if pt n m v (s0 m x) = 0 then -Real.log (1-lam m x) else 0) (fun w z a b => ?_)
    fun w => ?_
  · refine indicator_apply_le' (fun _ => ?_) fun _ => le_rfl
    exact (lg_one m (zsh_mem_Xs hx z) fun c => w ((two_zsh m hx ⟨a,b⟩).1 c)).le
  obtain ⟨X0,X1,-⟩ := places m hx
  obtain ⟨-,l0,l1,-⟩ := split_two m hx w fun _ => 0
  have a0 := neg_nonneg.2 (Real.log_nonpos l0.le l1.le)
  have a1 := neg_nonneg.2 (Real.log_nonpos (sub_pos.2 l1).le (by linarith : 1-lam m x ≤ 1))
  obtain ⟨o0,o1⟩ := once_other h hx w
  obtain ⟨g0,g1⟩ := lg_half m hx w
  refine ⟨fun z a b => ?_,fun z a b => ?_,fun v => ?_⟩
  · refine indicator_apply_le' (fun o => ?_) fun _ => by split_ifs <;> [exact a0; exact le_rfl]
    rw [ite_eq_left (o0 z a b o),g0 z a b]
  · refine indicator_apply_le' (fun o => ?_) fun _ => by split_ifs <;> [exact a1; exact le_rfl]
    rw [ite_eq_left (o1 z a b o),g1 z a b]
  · have p := pt_nonneg n m v X0
    have q := pt_nonneg n m v X1
    have J := JT_nonneg l0 l1 p q
    by_cases e : pt n m v (s1 m x) = 0 <;> by_cases f : pt n m v (s0 m x) = 0
    · rw [e,f]; rw [e,f] at J; simpa using J
    · rw [ite_eq_left e,e,JT_left]; simp only [zero_mul,mul_zero,add_zero]; exact (mul_assoc _ _ _).ge
    · rw [ite_eq_left f,f,JT_right]; simp only [zero_mul,mul_zero,zero_add]; exact (mul_assoc _ _ _).ge
    · rw [ite_eq_right e,ite_eq_right f]; simpa using J

open Classical in
/-- A type that occurs in one half only gives the half; in general it leaves at most one bit. -/
theorem inf_both {n m : ℕ} (h : n ≤ m) (hx : x ∈ Xs) :
    tileAvg (m+1) (fun y => lg m y-{y | Both n m y}.indicator (fun _ => Real.log 2) y) x ≤ inf n m x := by
  have l2 := Real.log_nonneg (one_le_two (α := ℝ))
  let D (v : List Bool) : ℝ := if pt n m v (s0 m x) ≠ 0 ∧ pt n m v (s1 m x) ≠ 0 then Real.log 2 else 0
  refine inf_ge h hx (F := fun v => -Real.log (lam m x)-D v)
    (G := fun v => -Real.log (1-lam m x)-D v) (fun w z a b => ?_) fun w => ?_
  · rw [lg_one m (zsh_mem_Xs hx z) fun c => w ((two_zsh m hx ⟨a,b⟩).1 c),zero_sub,neg_nonpos]
    exact indicator_nonneg (fun _ _ => l2) _
  obtain ⟨X0,X1,-⟩ := places m hx
  obtain ⟨-,l0,l1,-⟩ := split_two m hx w fun _ => 0
  obtain ⟨h0,h1⟩ := half_sites m hx w
  obtain ⟨g0,g1⟩ := lg_half m hx w
  have key (y : ℤ → Bool) (z : ℤ) (e : y = zsh z x) (hz : tl (m+1) x ≤ z ∧ z < th (m+1) x) :
      {y | Both n m y}.indicator (fun _ => Real.log 2) y = D (kz n y) := by
    subst e
    have : zsh z x ∈ {y | Both n m y} ↔ pt n m (kz n (zsh z x)) (s0 m x) ≠ 0 ∧
        pt n m (kz n (zsh z x)) (s1 m x) ≠ 0 := by
      change Both _ _ _ ↔ _
      unfold Both; rw [two_zsh m hx hz,s0_zsh m hx hz,s1_zsh m hx hz]
      exact and_iff_right w
    rw [indicator_apply]
    exact if_congr this rfl rfl
  refine ⟨fun z a b => ?_,fun z a b => ?_,fun v => ?_⟩
  · rw [key _ _ (h0 z a b).1 (h0 z a b).2,g0 z a b]
  · rw [key _ _ (h1 z a b).1 (h1 z a b).2,g1 z a b]
  · have p := pt_nonneg n m v X0
    have q := pt_nonneg n m v X1
    by_cases f : pt n m v (s0 m x) = 0
    · have d : D v = 0 := ite_eq_right fun c => c.1 f
      rw [d,f,JT_right]; linarith
    by_cases e : pt n m v (s1 m x) = 0
    · have d : D v = 0 := ite_eq_right fun c => c.2 e
      rw [d,e,JT_left]; linarith
    · have d : D v = Real.log 2 := ite_eq_left ⟨f,e⟩
      rw [d]
      have := JT_two l0 l1 (p.lt_of_ne (Ne.symm f)) (q.lt_of_ne (Ne.symm e))
      linarith

lemma measurable_s0 (m : ℕ) : Measurable (s0 m) := by
  have : Measurable fun q : (ℤ → Bool) × ℤ => zsh q.2 q.1 :=
    measurable_from_prod_countable_left fun z => measurable_zsh z
  exact this.comp (measurable_id.prodMk (measurable_tl (m+1)))
lemma measurable_s1 (m : ℕ) : Measurable (s1 m) := by
  have : Measurable fun q : (ℤ → Bool) × ℤ => zsh q.2 q.1 :=
    measurable_from_prod_countable_left fun z => measurable_zsh z
  exact this.comp ((measurable_s0 m).prodMk ((measurable_th m).comp (measurable_s0 m)))

lemma meas_once (n h : ℕ) : MeasurableSet {x | Once n h x} := by
  have e : {x | Once n h x} = ⋂ z : ℤ, ({x | tl h x ≤ z} ∩ {x | z < th h x} ∩
      ⋃ v, ({x | kz n (zsh z x) = v} ∩ {x | kz n x = v}))ᶜ ∪ ({x | tl n x ≤ z} ∩ {x | z < th n x}) := by
    ext x
    simp only [Once,Set.mem_iInter,Set.mem_union,Set.mem_compl_iff,Set.mem_inter_iff,Set.mem_iUnion,
      Set.mem_ofPred_eq]
    refine forall_congr' fun z => ?_
    have : (∃ v, kz n (zsh z x) = v ∧ kz n x = v) ↔ kz n (zsh z x) = kz n x :=
      ⟨fun ⟨v,a,b⟩ => a.trans b.symm,fun a => ⟨_,a,rfl⟩⟩
    rw [this]; tauto
  rw [e]
  refine .iInter fun z => .union (.compl (.inter (.inter ?_ ?_) (.iUnion fun v => .inter ?_ ?_))) (.inter ?_ ?_)
  · exact measurableSet_le (measurable_tl h) measurable_const
  · exact measurableSet_lt measurable_const (measurable_th h)
  · exact measurable_zsh z (measurableSet_kz_eq n v)
  · exact measurableSet_kz_eq n v
  · exact measurableSet_le (measurable_tl n) measurable_const
  · exact measurableSet_lt measurable_const (measurable_th n)

lemma meas_both (n m : ℕ) : MeasurableSet {x | Both n m x} := by
  have e : {x | Both n m x} = {x | th m (s0 m x) < th (m+1) x-tl (m+1) x} ∩
      ⋃ v, ({x | kz n x = v} ∩ ({x | pt n m v (s0 m x) = 0}ᶜ ∩ {x | pt n m v (s1 m x) = 0}ᶜ)) := by
    ext x
    simp only [Both,Two,Set.mem_inter_iff,Set.mem_iUnion,Set.mem_compl_iff,Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun h => ⟨_,rfl,h⟩,?_⟩
    rintro ⟨v,rfl,h⟩; exact h
  rw [e]
  refine .inter (measurableSet_lt ((measurable_th m).comp (measurable_s0 m))
    ((measurable_th _).sub (measurable_tl _))) (.iUnion fun v => .inter (measurableSet_kz_eq n v)
      (.inter (.compl ?_) (.compl ?_)))
  · exact ((measurable_pt n m v).comp (measurable_s0 m)) (measurableSet_singleton 0)
  · exact ((measurable_pt n m v).comp (measurable_s1 m)) (measurableSet_singleton 0)

lemma lg_abs (m : ℕ) (hx : x ∈ Xs) : |lg m x| ≤ (m+1)*Real.log 2 := by
  rw [abs_of_nonneg (lg_nonneg m hx),lg_eq m hx]
  have := (log_ln_bounds (m+1) hx).2
  push_cast at this
  linarith [(log_ln_bounds m hx).1]

lemma lg_int (hη : η ∈ MX) (m : ℕ) : Integrable (lg m) η := by
  have := MX.prob hη
  exact .of_bound (measurable_lg m).aestronglyMeasurable _ ((ae_Xs hη).mono fun x hx => lg_abs m hx)

/-- **(5.8)**, for the level h = m+1. -/
theorem five_eight (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) :
    ∫ x, {y | Once n (m+1) y}.indicator (lg m) x ∂η ≤ Inf η n m := by
  have b : ∀ x ∈ Xs, |{y | Once n (m+1) y}.indicator (lg m) x| ≤ (m+1)*Real.log 2 := fun x hx =>
    (norm_indicator_le_norm_self (lg m) x).trans (lg_abs m hx)
  have me := (measurable_lg m).indicator (meas_once n (m+1))
  rw [Inf_mean hη h,← avg_mean hη (m+1) me b]
  exact integral_mono_ae (avg_int hη _ me b) (inf_int hη h) ((ae_Xs hη).mono fun x hx => inf_once h hx)

/-- The information of a level is at least H(J_h | T_h) minus the probability, in bits, that the type
is in both halves. -/
theorem Inf_both (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) :
    ∫ x, Real.log (ln (m+1) x) ∂η-∫ x, Real.log (ln m x) ∂η-η.real {x | Both n m x}*Real.log 2 ≤
      Inf η n m := by
  have := MX.prob hη
  have l2 := Real.log_nonneg (one_le_two (α := ℝ))
  have b : ∀ x ∈ Xs, |lg m x-{y | Both n m y}.indicator (fun _ => Real.log 2) x| ≤
      (m+1)*Real.log 2+Real.log 2 := fun x hx => by
    refine (abs_sub _ _).trans (add_le_add (lg_abs m hx) ?_)
    by_cases c : x ∈ {y | Both n m y}
    · rw [indicator_of_mem c,abs_of_nonneg l2]
    · rw [indicator_of_notMem c,abs_zero]; exact l2
  have me : Measurable fun x => lg m x-{y | Both n m y}.indicator (fun _ => Real.log 2) x :=
    (measurable_lg m).sub (measurable_const.indicator (meas_both n m))
  have e : ∫ x, (lg m x-{y | Both n m y}.indicator (fun _ => Real.log 2) x) ∂η =
      ∫ x, Real.log (ln (m+1) x) ∂η-∫ x, Real.log (ln m x) ∂η-η.real {x | Both n m x}*Real.log 2 := by
    rw [integral_sub (lg_int hη m) ((integrable_const _).indicator (meas_both n m)),
      integral_indicator_const _ (meas_both n m),smul_eq_mul,
      ← integral_sub (log_ln_int (m+1) hη) (log_ln_int m hη)]
    congr 1
    exact integral_congr_ae ((ae_Xs hη).mono fun x hx => lg_eq m hx)
  rw [Inf_mean hη h,← e,← avg_mean hη (m+1) me b]
  exact integral_mono_ae (avg_int hη _ me b) (inf_int hη h) ((ae_Xs hη).mono fun x hx => inf_both h hx)

open Classical in
/-- k = min{ρ_n−1, H}: the greatest height at most H at which the n-type of site 0 is still alone. -/
noncomputable def kk (n H : ℕ) (x : ℤ → Bool) : ℕ := Nat.findGreatest (fun h => Once n h x) H

lemma kk_spec {n H : ℕ} (h : n ≤ H) (hx : x ∈ Xs) : n ≤ kk n H x ∧ kk n H x ≤ H ∧ Once n (kk n H x) x ∧
    ∀ m ≤ H, Once n m x ↔ m ≤ kk n H x := by
  classical
  have o := once_low (le_refl n) hx
  have s : Once n (kk n H x) x := Nat.findGreatest_spec (P := fun h => Once n h x) h o
  exact ⟨Nat.le_findGreatest h o,Nat.findGreatest_le _,s,fun m a =>
    ⟨fun b => Nat.le_findGreatest a b,fun b => s.anti b hx⟩⟩

lemma lg_sum {n k : ℕ} (h : n ≤ k) (hx : x ∈ Xs) :
    ∑ m ∈ Finset.Ico n k, lg m x = Real.log (ln k x/ln n x) := by
  rw [Finset.sum_congr rfl fun m _ => lg_eq m hx,Finset.sum_Ico_sub (fun m => Real.log (ln m x)) h,
    Real.log_div (ln_pos _ hx).ne' (ln_pos _ hx).ne']

/-- **Theorem U(a)**, in nats. -/
theorem theorem_U_a {n H : ℕ} (h : n ≤ H) :
    ∫ x, Real.log (ln (kk n H x) x/ln n x) ∂nu ≤ ENT n H := by
  rw [five_six h]
  have e : ∫ x, Real.log (ln (kk n H x) x/ln n x) ∂nu =
      ∑ m ∈ Finset.Ico n H, ∫ x, {y | Once n (m+1) y}.indicator (lg m) x ∂nu := by
    rw [← integral_finsetSum _ fun m _ => (lg_int nu_mem m).indicator (meas_once n (m+1))]
    refine integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => ?_)
    obtain ⟨a,b,-,c⟩ := kk_spec h hx
    beta_reduce
    rw [← lg_sum a hx,← Finset.sum_subset (Finset.Ico_subset_Ico_right b)]
    · refine Finset.sum_congr rfl fun m hm => (indicator_of_mem (s := {y | Once n (m+1) y}) ?_ _).symm
      rw [Finset.mem_Ico] at hm
      exact (c (m+1) (by omega)).2 (by omega)
    · intro m hm hn
      rw [Finset.mem_Ico] at hm hn
      refine indicator_of_notMem (s := {y | Once n (m+1) y}) (fun o => hn ?_) _
      have := (c (m+1) (by omega)).1 o; omega
  rw [e]
  exact Finset.sum_le_sum fun m hm => five_eight nu_mem (Finset.mem_Ico.1 hm).1

end Kol.Sr
#print axioms Kol.Sr.theorem_U_a
#print axioms Kol.Sr.Inf_both
