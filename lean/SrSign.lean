import SrMass
import SrUniq

/-! short-returns, Section 4: the signs of the cells inside a tile, and the laws with a transfer.

`par a b x` is the parity of the number of places i with a ≤ i < b that carry the letters 2, 2 at i
and i+1. The sign of an n-cell of a tile is this parity from the start of the tile to the start of
the cell. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Od Set MeasureTheory Filter Topology
variable {x y : ℤ → Bool} {η : Law} {g : (ℤ → Bool) → Bool} {n H : ℕ}

/-- The parity of the number of places 22 in [a,b). -/
def par (a b : ℤ) (x : ℤ → Bool) : Bool := (∑ i ∈ Finset.Ico a b, (dd (zsh i x)).toNat).bodd

lemma par_self (a : ℤ) (x : ℤ → Bool) : par a a x = false := by simp [par]
lemma par_add {a b c : ℤ} (h : a ≤ b) (k : b ≤ c) (x : ℤ → Bool) :
    par a c x = (par a b x ^^ par b c x) := by
  unfold par
  rw [← Nat.bodd_add,← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
    Finset.Ico_union_Ico_eq_Ico h k]
lemma par_one (a : ℤ) (x : ℤ → Bool) : par a (a+1) x = dd (zsh a x) := by
  have : Finset.Ico a (a+1) = {a} := by ext i; simp only [Finset.mem_Ico,Finset.mem_singleton]; omega
  unfold par
  rw [this,Finset.sum_singleton]
  cases dd (zsh a x) <;> rfl
lemma par_zsh (a b z : ℤ) (x : ℤ → Bool) : par a b (zsh z x) = par (a+z) (b+z) x := by
  unfold par
  rw [← Finset.sum_Ico_add' (fun i => (dd (zsh i x)).toNat) a b z]
  simp only [zsh_zsh]
lemma measurable_par (a b : ℤ) : Measurable (par a b) :=
  (measurable_of_countable Nat.bodd).comp (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_of_countable Bool.toNat).comp (measurable_dd.comp (measurable_zsh i)))

/-- (4.2): a transfer grows by the parity. -/
lemma transfer (t : ∀ k : ℤ, g (zsh 1 (zsh k x)) = (dd (zsh k x) ^^ g (zsh k x))) {a b : ℤ}
    (h : a ≤ b) : g (zsh b x) = (par a b x ^^ g (zsh a x)) := by
  induction b, h using Int.leInduction with
  | base => rw [par_self,Bool.false_xor]
  | succ b h ih =>
    have := t b
    rw [zsh_zsh,add_comm (1:ℤ)] at this
    rw [this,ih,par_add h (by omega : b ≤ b+1),par_one]
    cases par a b x <;> cases dd (zsh b x) <;> simp

/-- The sign of the n-cell of site 0 in the H-cell of site 0. -/
def sgn (n H : ℕ) (x : ℤ → Bool) : Bool := par (tl H x) (tl n x) x

lemma measurable_sgn (n H : ℕ) : Measurable (sgn n H) :=
  measurable_at (F := fun p x => par p (tl n x) x)
    (fun p => measurable_at (F := fun q x => par p q x) (measurable_par p) (measurable_tl n))
    (measurable_tl H)

lemma sgn_zsh (hx : x ∈ Xs) {z : ℤ} (hz : tl H x ≤ z ∧ z < th H x) :
    sgn n H (zsh z x) = par (tl H x) (tl n (zsh z x)+z) x := by
  unfold sgn
  rw [par_zsh,(tile_zsh H hx hz).1]; congr 1; ring

/-- The sites whose n-cell has the type v and the sign s in its H-cell. -/
def Qs (n H : ℕ) (v : List Bool) (s : Bool) : Set (ℤ → Bool) := {y | kz n y = v ∧ sgn n H y = s}
lemma meas_Qs (n H : ℕ) (v : List Bool) (s : Bool) : MeasurableSet (Qs n H v s) :=
  (measurableSet_kz_eq n v).inter (measurable_sgn n H (measurableSet_singleton s))

/-- `p_t(v,s)` for the H-cell t of site 0. -/
noncomputable def ps (n H : ℕ) (v : List Bool) (s : Bool) (x : ℤ → Bool) : ℝ :=
  tileAvg H ((Qs n H v s).indicator fun _ => 1) x
/-- `M_n(t)` for the H-cell t of site 0. -/
noncomputable def Mn (n H : ℕ) (x : ℤ → Bool) : ℝ := ∑ v ∈ KS n, min (ps n H v false x) (ps n H v true x)

lemma ind_one (A : Set (ℤ → Bool)) (x : ℤ → Bool) : |A.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ A
  · rw [indicator_of_mem h,abs_one]
  · rw [indicator_of_notMem h,abs_zero]; exact zero_le_one
lemma avg_nonneg (m : ℕ) (A : Set (ℤ → Bool)) (hx : x ∈ Xs) :
    0 ≤ tileAvg m (A.indicator fun _ => 1) x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) (ln_pos m hx).le
lemma measurable_ps (n H : ℕ) (v : List Bool) (s : Bool) : Measurable (ps n H v s) :=
  measurable_tileAvg H (measurable_const.indicator (meas_Qs n H v s))
lemma measurable_Mn (n H : ℕ) : Measurable (Mn n H) :=
  Finset.measurable_fun_sum _ fun v _ => (measurable_ps n H v _).min (measurable_ps n H v _)

lemma ind_congr {A B : Set (ℤ → Bool)} (h : x ∈ A ↔ y ∈ B) :
    A.indicator (fun _ => (1:ℝ)) x = B.indicator (fun _ => 1) y := by
  by_cases a : x ∈ A
  · rw [indicator_of_mem a,indicator_of_mem (h.1 a)]
  · rw [indicator_of_notMem a,indicator_of_notMem fun b => a (h.2 b)]

lemma ps_add (n H : ℕ) (v : List Bool) (x : ℤ → Bool) :
    ps n H v false x+ps n H v true x = pt n H v x := by
  unfold ps pt tileAvg
  rw [← add_div,← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases k : kz n (zsh z x) = v
  · rw [indicator_of_mem (s := {y | kz n y = v}) k]
    by_cases s : sgn n H (zsh z x) = false
    · rw [indicator_of_mem (s := Qs n H v false) ⟨k,s⟩,
        indicator_of_notMem (s := Qs n H v true) fun q => Bool.false_ne_true (s.symm.trans q.2)]
      exact add_zero _
    · rw [indicator_of_notMem (s := Qs n H v false) fun q => s q.2,
        indicator_of_mem (s := Qs n H v true) ⟨k,by simpa using s⟩,zero_add]
  · rw [indicator_of_notMem (s := {y | kz n y = v}) k,
      indicator_of_notMem (s := Qs n H v false) fun q => k q.1,
      indicator_of_notMem (s := Qs n H v true) fun q => k q.1,add_zero]

lemma Mn_nonneg (n H : ℕ) (hx : x ∈ Xs) : 0 ≤ Mn n H x :=
  Finset.sum_nonneg fun _ _ => le_min (avg_nonneg H _ hx) (avg_nonneg H _ hx)
/-- Always `M_n ≤ 1/2`. -/
lemma Mn_le (n H : ℕ) (hx : x ∈ Xs) : Mn n H x ≤ 1/2 := by
  have : 2*Mn n H x ≤ ∑ v ∈ KS n, pt n H v x := by
    unfold Mn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← ps_add]
    linarith [min_le_left (ps n H v false x) (ps n H v true x),
      min_le_right (ps n H v false x) (ps n H v true x)]
  rw [pt_sum n H hx] at this; linarith
lemma Mn_int (h : η ∈ MX) (n H : ℕ) : Integrable (Mn n H) η := by
  have := MX.prob h
  refine .of_bound (measurable_Mn n H).aestronglyMeasurable (1/2) ?_
  filter_upwards [ae_Xs h] with x hx
  rw [Real.norm_of_nonneg (Mn_nonneg n H hx)]; exact Mn_le n H hx

/-! ### Averages over a cell -/
lemma avg_zsh (m : ℕ) (φ : (ℤ → Bool) → ℝ) (hx : x ∈ Xs) {z : ℤ} (hz : tl m x ≤ z ∧ z < th m x) :
    tileAvg m φ (zsh z x) = tileAvg m φ x := by
  obtain ⟨a,b⟩ := tile_zsh m hx hz
  unfold tileAvg
  rw [ln_zsh m hx hz,a,b]; congr 1
  have := Finset.sum_Ico_add' (fun i => φ (zsh i x)) (tl m x-z) (th m x-z) z
  rw [sub_add_cancel,sub_add_cancel] at this
  rw [← this]
  simp only [zsh_zsh]

/-- The sites where the function w of the n-type and the position differs from g. -/
def Er (g : (ℤ → Bool) → Bool) (n : ℕ) (w : List Bool → ℤ → Bool) : Set (ℤ → Bool) :=
  {x | w (kz n x) (tl n x) ≠ g x}
lemma meas_Er (hg : Measurable g) (n : ℕ) (w : List Bool → ℤ → Bool) : MeasurableSet (Er g n w) := by
  classical
  have : Er g n w = ⋃ v ∈ KS n, {x | kz n x = v} ∩ {x | w v (tl n x) ≠ g x} := by
    ext x
    simp only [Er,Set.mem_ofPred_eq,mem_iUnion,exists_prop,Set.mem_inter_iff]
    exact ⟨fun h => ⟨_,kz_mem_KS n x,rfl,h⟩,fun ⟨v,_,a,b⟩ => a ▸ b⟩
  rw [this]
  exact (KS n).measurableSet_biUnion fun v _ => (measurableSet_kz_eq n v).inter
    (meas_eq ((measurable_of_countable (w v)).comp (measurable_tl n)) hg).compl

/-- The points along whose orbit g is a transfer. -/
def Tr (g : (ℤ → Bool) → Bool) (x : ℤ → Bool) : Prop :=
  x ∈ Xs ∧ ∀ k : ℤ, g (zsh 1 (zsh k x)) = (dd (zsh k x) ^^ g (zsh k x))
lemma Tr.zsh (h : Tr g x) (z : ℤ) : Tr g (zsh z x) :=
  ⟨zsh_mem_Xs h.1 z,fun k => by have := h.2 (k+z); rwa [← zsh_zsh k z x] at this⟩

lemma two_starts (hx : Tr g x) (hy : Tr g y) (w : List Bool → ℤ → Bool) (tx : tl n x = 0)
    (ty : tl n y = 0) (k : kz n x = kz n y) (e : g x ≠ g y) :
    tileAvg n ((Er g n w).indicator fun _ => 1) x+tileAvg n ((Er g n w).indicator fun _ => 1) y = 1 := by
  have lx := ln_int n hx.1
  have ly := ln_int n hy.1
  have p := ln_pos n hx.1
  have l : ln n x = ln n y := by rw [ln_eq n hx.1,ln_eq n hy.1,k]
  have t : th n y = th n x := by rw [k] at lx; omega
  unfold tileAvg
  rw [tx,ty,t,← l,← add_div,← Finset.sum_add_distrib,div_eq_one_iff_eq p.ne',← card_tile n hx.1,tx,
    Finset.card_eq_sum_ones,Nat.cast_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mem_Ico] at hz
  have a := tile_zsh n hx.1 (z := z) (by omega)
  have b := tile_zsh n hy.1 (z := z) (by omega)
  have ka := kz_zsh n hx.1 (z := z) (by omega)
  have kb := kz_zsh n hy.1 (z := z) (by omega)
  have ga := transfer hx.2 hz.1
  have gb := transfer hy.2 hz.1
  have pp : par 0 z x = par 0 z y := by
    unfold par
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [Finset.mem_Ico] at hi
    have u := same_tile n hx.1 hy.1 k (tx.trans ty.symm) (z := i) (by omega) (by omega)
    have v := same_tile n hx.1 hy.1 k (tx.trans ty.symm) (z := i+1) (by omega) (by omega)
    unfold dd zsh
    rw [zero_add,add_comm (1:ℤ),u,v]
  rw [zsh_zero] at ga gb
  have q : g (zsh z x) ≠ g (zsh z y) := by
    rw [ga,gb,pp]; intro h; exact e (Bool.xor_right_inj.1 h)
  simp only [indicator,Er,Set.mem_ofPred_eq,a.1,b.1,ka,kb,tx,ty,k,Nat.cast_one]
  revert q
  generalize w (kz n y) (0-z) = c
  cases c <;> cases g (zsh z x) <;> cases g (zsh z y) <;> simp

/-- Some value at the start of the cells of type v makes w wrong at half of the sites. -/
lemma majority (g : (ℤ → Bool) → Bool) (n : ℕ) (w : List Bool → ℤ → Bool) (v : List Bool) :
    ∃ b : Bool, ∀ x, Tr g x → kz n x = v → g (zsh (tl n x) x) ≠ b →
      1/2 ≤ tileAvg n ((Er g n w).indicator fun _ => 1) x := by
  classical
  have st : ∀ x, Tr g x → tl n (zsh (tl n x) x) = 0 ∧ kz n (zsh (tl n x) x) = kz n x ∧
      tileAvg n ((Er g n w).indicator fun _ => 1) (zsh (tl n x) x) =
        tileAvg n ((Er g n w).indicator fun _ => 1) x := fun x hx => by
    have q := tl_nonpos_th_pos n hx.1
    have q' : tl n x ≤ tl n x ∧ tl n x < th n x := by omega
    exact ⟨by rw [(tile_zsh n hx.1 q').1,sub_self],kz_zsh n hx.1 q',avg_zsh n _ hx.1 q'⟩
  by_cases h : ∃ x0, Tr g x0 ∧ kz n x0 = v ∧ g (zsh (tl n x0) x0) = true ∧
      tileAvg n ((Er g n w).indicator fun _ => 1) x0 < 1/2
  · obtain ⟨x0,a,b,c,d⟩ := h
    refine ⟨true,fun x hx k e => ?_⟩
    obtain ⟨s1,s2,s3⟩ := st x hx
    obtain ⟨t1,t2,t3⟩ := st x0 a
    have := two_starts (hx.zsh _) (a.zsh _) w s1 t1 (by rw [s2,t2,k,b]) (by rw [c]; exact e)
    rw [s3,t3] at this; linarith
  · refine ⟨false,fun x hx k e => ?_⟩
    by_contra q
    exact h ⟨x,hx,k,by simpa using e,not_le.1 q⟩

/-- **(4.1)** for a function g with g∘S = g + d. -/
theorem four_one (h : η ∈ MX) (hg : Measurable g) (t : ∀ᵐ y ∂η, g (zsh 1 y) = (dd y ^^ g y))
    (w : List Bool → ℤ → Bool) (nH : n ≤ H) : ∫ x, Mn n H x ∂η ≤ 2*η.real (Er g n w) := by
  classical
  have := MX.prob h
  have tr : ∀ᵐ x ∂η, Tr g x := by
    filter_upwards [ae_Xs h,ae_all_zsh h t] with x a b using ⟨a,b⟩
  choose b hb using majority g n w
  have mE := meas_Er hg n w
  have ms : Measurable fun y => g (zsh (tl n y) y) :=
    measurable_at (F := fun p y => g (zsh p y)) (fun p => hg.comp (measurable_zsh p)) (measurable_tl n)
  let A : List Bool → Set (ℤ → Bool) := fun v => {y | kz n y = v ∧ g (zsh (tl n y) y) = !b v}
  have mA : ∀ v, MeasurableSet (A v) := fun v =>
    (measurableSet_kz_eq n v).inter (ms (measurableSet_singleton _))
  let B : List Bool → Set (ℤ → Bool) := fun v => Er g n w ∩ {y | kz n y = v}
  have mB : ∀ v, MeasurableSet (B v) := fun v => mE.inter (measurableSet_kz_eq n v)
  have iA : ∀ v m, Integrable (tileAvg m ((A v).indicator fun _ => 1)) η := fun v m =>
    avg_int h m (measurable_const.indicator (mA v)) fun x _ => ind_one _ x
  have iB : ∀ v m, Integrable (tileAvg m ((B v).indicator fun _ => 1)) η := fun v m =>
    avg_int h m (measurable_const.indicator (mB v)) fun x _ => ind_one _ x
  have one : ∀ᵐ x ∂η, Mn n H x ≤ ∑ v ∈ KS n, tileAvg H ((A v).indicator fun _ => 1) x := by
    filter_upwards [tr] with x hx
    refine Finset.sum_le_sum fun v _ => ?_
    have q : tileAvg H ((A v).indicator fun _ => 1) x = ps n H v (!b v ^^ g (zsh (tl H x) x)) x := by
      unfold ps tileAvg; congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mem_Ico] at hz
      have le : tl H x ≤ tl n (zsh z x)+z := by
        have a := tile_le nH (zsh_mem_Xs hx.1 z)
        rw [(tile_zsh H hx.1 hz).1] at a; omega
      have e := transfer hx.2 le
      refine ind_congr (and_congr Iff.rfl ?_)
      rw [zsh_zsh,e,sgn_zsh hx.1 hz]
      cases par (tl H x) (tl n (zsh z x)+z) x <;> cases b v <;> cases g (zsh (tl H x) x) <;> decide
    rw [q]
    cases (!b v ^^ g (zsh (tl H x) x))
    · exact min_le_left _ _
    · exact min_le_right _ _
  have two : ∀ v, η.real (A v) ≤ 2*η.real (B v) := fun v => by
    rw [← integral_indicator_one (mA v),← integral_indicator_one (mB v)]
    have k := avg_mean h n (measurable_const.indicator (mB v)) (φ := (B v).indicator fun _ => 1)
      fun x _ => ind_one _ x
    change ∫ x, (A v).indicator (fun _ => (1:ℝ)) x ∂η ≤ 2*∫ x, (B v).indicator (fun _ => (1:ℝ)) x ∂η
    rw [← k,← integral_const_mul]
    refine integral_mono_ae ((integrable_const _).indicator (mA v)) ((iB v n).const_mul 2) ?_
    filter_upwards [tr] with x hx
    by_cases a : x ∈ A v
    · have q := hb v x hx a.1 (by rw [a.2]; cases b v <;> decide)
      have e : tileAvg n ((B v).indicator fun _ => 1) x =
          tileAvg n ((Er g n w).indicator fun _ => 1) x := by
        unfold tileAvg; congr 1
        refine Finset.sum_congr rfl fun z hz => ?_
        have kz' : kz n (zsh z x) = v := (kz_zsh n hx.1 (Finset.mem_Ico.1 hz)).trans a.1
        by_cases c : zsh z x ∈ Er g n w
        · rw [indicator_of_mem c,indicator_of_mem (show zsh z x ∈ B v from ⟨c,kz'⟩)]
        · rw [indicator_of_notMem c,indicator_of_notMem fun q : zsh z x ∈ B v => c q.1]
      rw [indicator_of_mem a,e]; linarith
    · rw [indicator_of_notMem a]
      exact mul_nonneg zero_le_two (avg_nonneg n _ hx.1)
  calc _ ≤ ∫ x, ∑ v ∈ KS n, tileAvg H ((A v).indicator fun _ => 1) x ∂η :=
        integral_mono_ae (Mn_int h n H) (integrable_finsetSum _ fun v _ => iA v H) one
    _ = ∑ v ∈ KS n, η.real (A v) := by
        rw [integral_finsetSum _ fun v _ => iA v H]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [avg_mean h H (measurable_const.indicator (mA v)) fun x _ => ind_one _ x]
        exact integral_indicator_one (mA v)
    _ ≤ ∑ v ∈ KS n, 2*η.real (B v) := Finset.sum_le_sum fun v _ => two v
    _ = _ := by rw [← Finset.mul_sum,sum_kz]

open scoped symmDiff in
/-- Every measurable function is close to a function of the n-type and the position. -/
theorem close (h : η ∈ MX) (hg : Measurable g) {ε : ℝ} (e : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∃ w, η.real (Er g n w) ≤ ε := by
  classical
  have := MX.prob h
  obtain ⟨G,R,-,hG,hw⟩ := exists_window (μ := η) (A := {x | g x = true})
    (hg (measurableSet_singleton _)) (half_pos e)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_short h R).eventually_lt_const (half_pos e))
  refine ⟨N,fun n hn => ⟨fun v t => decide (∃ y ∈ Xs, y ∈ G ∧ y ∉ Short n R ∧ kz n y = v ∧ tl n y = t),?_⟩⟩
  refine le_trans ?_ ((measureReal_union_le (μ := η) ({x | g x = true} ∆ G) (Short n R)).trans
    (by linarith [hN n hn]))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_Xs h] with x hx q
  by_cases s : x ∈ Short n R
  · exact Or.inr s
  left
  have k : (∃ y ∈ Xs, y ∈ G ∧ y ∉ Short n R ∧ kz n y = kz n x ∧ tl n y = tl n x) ↔ x ∈ G := by
    refine ⟨fun ⟨y,hy,yG,ys,a,b⟩ => (hw y x fun z hz => ?_).1 yG,fun xG => ⟨x,hx,xG,s,rfl,rfl⟩⟩
    simp only [Short,Set.mem_ofPred_eq,not_or,not_lt] at ys
    rw [abs_lt] at hz
    exact same_tile n hy hx a b (by omega) (by omega)
  have q : decide (∃ y ∈ Xs, y ∈ G ∧ y ∉ Short n R ∧ kz n y = kz n x ∧ tl n y = tl n x) ≠ g x := q
  rw [decide_eq_decide.2 k] at q
  by_cases c : x ∈ G
  · right; refine ⟨c,fun r : g x = true => q ?_⟩
    rw [r]; exact decide_eq_true c
  · left; refine ⟨?_,c⟩
    rw [decide_eq_false c] at q
    change g x = true
    revert q; cases g x <;> simp

/-- **Proposition 5**, case 1: a law on which d has a transfer. -/
theorem case_one (h : η ∈ MX) (c : Cob η dd) {ε : ℝ} (e : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ H, n ≤ H → ∫ x, Mn n H x ∂η ≤ ε := by
  obtain ⟨g,hg,t⟩ := c
  obtain ⟨N,hN⟩ := close h hg (half_pos e)
  refine ⟨N,fun n a H b => ?_⟩
  obtain ⟨w,hw⟩ := hN n a
  linarith [four_one h hg t w b]

#print axioms case_one
end Kol.Sr
