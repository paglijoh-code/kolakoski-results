import SrSign

/-! short-returns, Section 4: a law on which the runs 22 have no transfer. -/
namespace Kol.Sr
open Kol.FG hiding sg
open Kol.TT Kol.TZ Kol.FL Kol.Od Set MeasureTheory Filter Topology
variable {x y : ℤ → Bool} {η : Law} {n H : ℕ}

/-- The inverse of the skew product `Tw dd`. -/
def Tb (p : (ℤ → Bool) × Bool) : (ℤ → Bool) × Bool := (zsh (-1) p.1,dd (zsh (-1) p.1) ^^ p.2)

lemma tb_tw (p : (ℤ → Bool) × Bool) : Tb (Tw dd p) = p := by
  unfold Tb Tw
  refine Prod.ext (by change zsh (-1) (zsh 1 p.1) = p.1; rw [zsh_zsh]; exact zsh_zero _) ?_
  change (dd (zsh (-1) (zsh 1 p.1)) ^^ (dd p.1 ^^ p.2)) = p.2
  rw [zsh_zsh,show (-1:ℤ)+1 = 0 by norm_num,zsh_zero]
  cases dd p.1 <;> cases p.2 <;> rfl

lemma tb_mp (h : η ∈ MX) : MeasurePreserving Tb (η.prod coin) (η.prod coin) := by
  have := MX.prob h
  have m : Measurable fun y : ℤ → Bool => dd (zsh (-1) y) := measurable_dd.comp (measurable_zsh _)
  exact (mp_zsh h (-1)).skew_product (g := fun y s => (dd (zsh (-1) y) ^^ s))
    (meas_xor (m.comp measurable_fst) measurable_snd) (.of_forall fun y => coin_flip _)

theorem tb_ergodic (g : Gd η) (c : ¬ Cob η dd) : Ergodic Tb (η.prod coin) := by
  have := MX.prob g.1
  have t := tw_ergodic measurable_dd g.2 c
  refine ⟨tb_mp g.1,⟨fun s hs e => t.aeconst_set hs ?_⟩⟩
  have i : Tw dd ⁻¹' (Tb ⁻¹' s) = s := by
    ext p; change Tb (Tw dd p) ∈ s ↔ p ∈ s; rw [tb_tw]
  have a := t.toMeasurePreserving.quasiMeasurePreserving.preimage_ae_eq e
  rw [i] at a; exact a.symm

lemma tw_iter (i : ℕ) (x : ℤ → Bool) : (Tw dd)^[i] (x,false) = (zsh i x,par 0 i x) := by
  induction i with
  | zero => rw [Function.iterate_zero_apply,Nat.cast_zero,zsh_zero,par_self]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    unfold Tw
    refine Prod.ext ?_ ?_
    · change zsh 1 (zsh i x) = _
      rw [zsh_zsh,Nat.cast_succ,add_comm]
    · change (dd (zsh i x) ^^ par 0 i x) = _
      rw [Nat.cast_succ,par_add (Int.natCast_nonneg i) (by omega : (i:ℤ) ≤ i+1),par_one,Bool.xor_comm]

lemma tb_iter (i : ℕ) (x : ℤ → Bool) : Tb^[i] (x,false) = (zsh (-i) x,par (-i) 0 x) := by
  induction i with
  | zero => rw [Function.iterate_zero_apply,Nat.cast_zero,neg_zero,zsh_zero,par_self]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    unfold Tb
    have e : (-((i+1:ℕ):ℤ)) = -1+-i := by push_cast; ring
    refine Prod.ext ?_ ?_
    · change zsh (-1) (zsh (-i) x) = _
      rw [zsh_zsh,e]
    · change (dd (zsh (-1) (zsh (-i) x)) ^^ par (-i) 0 x) = _
      rw [zsh_zsh,e,par_add (by omega : (-1+-i:ℤ) ≤ -1+-i+1) (by omega : (-1+-i+1:ℤ) ≤ 0),par_one,
        show (-1+-i+1:ℤ) = -i by ring]

/-- The test function: a site in an n-cell of type v, with the second coordinate at the start of
the cell. -/
noncomputable def Fs (n : ℕ) (v : List Bool) (p : (ℤ → Bool) × Bool) : ℝ :=
  {y | kz n y = v}.indicator (fun _ => 1) p.1*sg (p.2 ^^ par (tl n p.1) 0 p.1)

lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> norm_num [sg]
lemma sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> norm_num [sg]
lemma sg_xor (a b : Bool) : sg (a ^^ b) = sg a*sg b := by cases a <;> cases b <;> norm_num [sg]

lemma measurable_Fs (n : ℕ) (v : List Bool) : Measurable (Fs n v) := by
  have m : Measurable fun y => par (tl n y) 0 y :=
    measurable_at (F := fun p y => par p 0 y) (fun p => measurable_par p 0) (measurable_tl n)
  exact ((meas_ind n v).comp measurable_fst).mul
    (measurable_sg.comp (meas_xor measurable_snd (m.comp measurable_fst)))
lemma Fs_le (n : ℕ) (v : List Bool) (p : (ℤ → Bool) × Bool) : |Fs n v p| ≤ 1 := by
  unfold Fs; rw [abs_mul,sg_abs,mul_one]; exact ind_le n v _
lemma Fs_not (n : ℕ) (v : List Bool) (y : ℤ → Bool) (b : Bool) : Fs n v (y,!b) = -Fs n v (y,b) := by
  unfold Fs
  rw [show ((!b) ^^ par (tl n y) 0 y) = !(b ^^ par (tl n y) 0 y) by
    cases b <;> cases par (tl n y) 0 y <;> rfl,sg_not,mul_neg]

/-- A bounded function that is odd in the second coordinate has mean 0. -/
lemma odd_mean [IsProbabilityMeasure η] {f : (ℤ → Bool) × Bool → ℝ} (m : Measurable f)
    (b : ∀ p, |f p| ≤ 1) (o : ∀ y, f (y,true) = -f (y,false)) :
    Integrable f (η.prod coin) ∧ ∫ p, f p ∂η.prod coin = 0 := by
  have i : Integrable f (η.prod coin) := .of_bound m.aestronglyMeasurable 1 (.of_forall b)
  refine ⟨i,?_⟩
  rw [integral_prod _ i]
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
  change ∫ s, f (y,s) ∂coin = 0
  rw [coin_int fun s => f (y,s),o,add_neg_cancel,zero_div]

lemma ae_false [IsFiniteMeasure η] {p : (ℤ → Bool) × Bool → Prop} (h : ∀ᵐ z ∂η.prod coin, p z) :
    ∀ᵐ x ∂η, p (x,false) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x a
  have := coin_null.1 (ae_iff.1 a)
  by_contra q
  exact (eq_empty_iff_forall_notMem.1 this) false q

/-- The two sums along the orbit, to the right and to the left. -/
noncomputable def Srt (n : ℕ) (v : List Bool) (x : ℤ → Bool) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, Fs n v (zsh i x,par 0 i x)
noncomputable def Sl (n : ℕ) (v : List Bool) (x : ℤ → Bool) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, Fs n v (zsh (-(i+1:ℕ)) x,par (-(i+1:ℕ)) 0 x)

theorem sums_zero (g : Gd η) (c : ¬ Cob η dd) (n : ℕ) (v : List Bool) : ∀ᵐ x ∂η,
    Tendsto (fun m : ℕ => Srt n v x m/m) atTop (𝓝 0) ∧ Tendsto (fun m : ℕ => Sl n v x m/m) atTop (𝓝 0) := by
  have := MX.prob g.1
  obtain ⟨i1,e1⟩ := odd_mean (η := η) (measurable_Fs n v) (Fs_le n v) fun y => Fs_not n v y false
  obtain ⟨i2,e2⟩ := odd_mean (η := η) (f := fun p => Fs n v (Tb p))
    ((measurable_Fs n v).comp (tb_mp g.1).measurable) (fun p => Fs_le n v _) fun y => by
      rw [← Fs_not]
      congr 1
      refine Prod.ext rfl ?_
      change (dd (zsh (-1) y) ^^ true) = !(dd (zsh (-1) y) ^^ false)
      cases dd (zsh (-1) y) <;> rfl
  have a := ae_false ((tw_ergodic measurable_dd g.2 c).ae_tendsto_birkhoffAverage i1)
  have b := ae_false ((tb_ergodic g c).ae_tendsto_birkhoffAverage i2)
  rw [e1] at a; rw [e2] at b
  filter_upwards [a,b] with x a b
  constructor
  · refine a.congr fun m => ?_
    rw [birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div,Srt]
    simp only [tw_iter]
  · refine b.congr fun m => ?_
    rw [birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div,Sl]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Function.iterate_succ_apply' Tb,tb_iter]

/-- The difference of the two shares is read off from the two sums. -/
lemma ps_sub (nH : n ≤ H) (hx : x ∈ Xs) (v : List Bool) :
    |ps n H v false x-ps n H v true x| =
      |Srt n v x (th H x).toNat+Sl n v x (-tl H x).toNat|/ln H x := by
  have lp := ln_pos H hx
  obtain ⟨t0,t1⟩ := tl_nonpos_th_pos H hx
  have f : ∀ z ∈ Finset.Ico (tl H x) (th H x),
      (Qs n H v false).indicator (fun _ => (1:ℝ)) (zsh z x)-(Qs n H v true).indicator (fun _ => 1) (zsh z x)
        = {y | kz n y = v}.indicator (fun _ => 1) (zsh z x)*sg (sgn n H (zsh z x)) := fun z _ => by
    by_cases k : kz n (zsh z x) = v
    · rw [indicator_of_mem (s := {y | kz n y = v}) k]
      by_cases s : sgn n H (zsh z x) = false
      · rw [indicator_of_mem (s := Qs n H v false) ⟨k,s⟩,
          indicator_of_notMem (s := Qs n H v true) fun q => Bool.false_ne_true (s.symm.trans q.2),s]
        norm_num [sg]
      · have s' : sgn n H (zsh z x) = true := by simpa using s
        rw [indicator_of_notMem (s := Qs n H v false) fun q => s q.2,
          indicator_of_mem (s := Qs n H v true) ⟨k,s'⟩,s']
        norm_num [sg]
    · rw [indicator_of_notMem (s := {y | kz n y = v}) k,
        indicator_of_notMem (s := Qs n H v false) fun q => k q.1,
        indicator_of_notMem (s := Qs n H v true) fun q => k q.1,sub_zero,zero_mul]
  have le : ∀ z ∈ Finset.Ico (tl H x) (th H x), tl H x ≤ tl n (zsh z x)+z ∧ tl n (zsh z x)+z ≤ z :=
    fun z hz => by
      have a := tile_le nH (zsh_mem_Xs hx z)
      rw [(tile_zsh H hx (Finset.mem_Ico.1 hz)).1] at a
      have := (tl_nonpos_th_pos n (zsh_mem_Xs hx z)).1
      omega
  have r : ∀ z ∈ Finset.Ico (tl H x) (th H x), ∀ e : Bool, (par (tl H x) z x ^^ e) = par (tl H x) 0 x →
      {y | kz n y = v}.indicator (fun _ => (1:ℝ)) (zsh z x)*sg (sgn n H (zsh z x)) =
        sg (par (tl H x) 0 x)*Fs n v (zsh z x,e) := fun z hz e he => by
    obtain ⟨l1,l2⟩ := le z hz
    have p := par_add l1 l2 x
    unfold Fs
    dsimp only
    rw [par_zsh,zero_add,sgn_zsh hx (Finset.mem_Ico.1 hz),mul_left_comm,← sg_xor,← he,p]
    congr 2
    cases par (tl H x) (tl n (zsh z x)+z) x <;> cases par (tl n (zsh z x)+z) z x <;> cases e <;> rfl
  have R : ∑ z ∈ Finset.Ico (0:ℤ) (th H x),
      {y | kz n y = v}.indicator (fun _ => (1:ℝ)) (zsh z x)*sg (sgn n H (zsh z x)) =
        sg (par (tl H x) 0 x)*Srt n v x (th H x).toNat := by
    rw [Srt,Finset.mul_sum]
    refine Finset.sum_bij' (fun z _ => z.toNat) (fun i _ => (i:ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro z hz; rw [Finset.mem_Ico] at hz; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro z hz; rw [Finset.mem_Ico] at hz; omega
    · intro i _; omega
    · intro z hz
      rw [Finset.mem_Ico] at hz
      rw [Int.toNat_of_nonneg hz.1]
      refine r z (Finset.mem_Ico.2 (by omega)) _ ?_
      rw [par_add t0 hz.1]
      cases par (tl H x) 0 x <;> cases par 0 z x <;> rfl
  have L : ∑ z ∈ Finset.Ico (tl H x) (0:ℤ),
      {y | kz n y = v}.indicator (fun _ => (1:ℝ)) (zsh z x)*sg (sgn n H (zsh z x)) =
        sg (par (tl H x) 0 x)*Sl n v x (-tl H x).toNat := by
    rw [Sl,Finset.mul_sum]
    refine Finset.sum_bij' (fun z _ => (-z-1).toNat) (fun i _ => (-(i+1:ℕ):ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro z hz; rw [Finset.mem_Ico] at hz; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro z hz; rw [Finset.mem_Ico] at hz; omega
    · intro i _; omega
    · intro z hz
      rw [Finset.mem_Ico] at hz
      rw [show (-((-z-1).toNat+1:ℕ):ℤ) = z by omega]
      refine r z (Finset.mem_Ico.2 (by omega)) _ ?_
      rw [← par_add hz.1 hz.2.le]
  have e : ps n H v false x-ps n H v true x =
      sg (par (tl H x) 0 x)*(Srt n v x (th H x).toNat+Sl n v x (-tl H x).toNat)/ln H x := by
    unfold ps tileAvg
    rw [← sub_div,← Finset.sum_sub_distrib,Finset.sum_congr rfl f,
      ← Finset.Ico_union_Ico_eq_Ico t0 (by omega : (0:ℤ) ≤ th H x),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),R,L]
    ring
  rw [e,abs_div,abs_mul,sg_abs,one_mul,abs_of_pos lp]

/-- Both ends of the tiles recede. -/
lemma recede (h : η ∈ MX) : ∀ᵐ x ∂η, Tendsto (fun H => (th H x).toNat) atTop atTop ∧
    Tendsto (fun H => (-tl H x).toNat) atTop atTop := by
  filter_upwards [ae_exhaust h,ae_Xs h] with x a hx
  constructor <;> refine tendsto_atTop.2 fun R => ?_
  all_goals
    obtain ⟨m,b,c⟩ := a R
    filter_upwards [eventually_ge_atTop m] with H hH
    have := tile_le hH hx
    omega

/-- **Proposition 5**, case 2: if d has no transfer, `M_n(T_H)` tends to 1/2, for every n. -/
theorem case_two (g : Gd η) (c : ¬ Cob η dd) :
    ∀ᵐ x ∂η, ∀ n, Tendsto (fun H => Mn n H x) atTop (𝓝 (1/2)) := by
  have all : ∀ᵐ x ∂η, ∀ (n : ℕ) (v : List Bool), Tendsto (fun m : ℕ => Srt n v x m/m) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ => Sl n v x m/m) atTop (𝓝 0) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun v => sums_zero g c n v
  filter_upwards [all,recede g.1,ae_Xs g.1] with x a ⟨r1,r2⟩ hx n
  have d : ∀ v, Tendsto (fun H => |ps n H v false x-ps n H v true x|) atTop (𝓝 0) := fun v => by
    have u := (((a n v).1.comp r1).abs).add (((a n v).2.comp r2).abs)
    rw [abs_zero,add_zero] at u
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ u
    filter_upwards [eventually_ge_atTop n] with H hH
    rw [ps_sub hH hx v]
    obtain ⟨t0,t1⟩ := tl_nonpos_th_pos H hx
    have lp := ln_pos H hx
    have l : ln H x = ((th H x).toNat:ℝ)+((-tl H x).toNat:ℝ) := by
      unfold ln
      have : th H x-tl H x = ((th H x).toNat:ℤ)+((-tl H x).toNat:ℤ) := by omega
      exact_mod_cast congrArg (Int.cast (R := ℝ)) this
    have b : ∀ (s : ℕ → ℝ) (m : ℕ), s 0 = 0 → (m:ℝ) ≤ ln H x → |s m|/ln H x ≤ |s m/m| := fun s m s0 hm => by
      rcases Nat.eq_zero_or_pos m with rfl | p
      · rw [s0,abs_zero,zero_div]; exact abs_nonneg _
      · rw [abs_div,Nat.abs_cast]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (Nat.cast_pos.2 p) hm
    have b1 := b (Srt n v x) (th H x).toNat (by simp [Srt]) (by rw [l]; linarith [Nat.cast_nonneg (α := ℝ) (-tl H x).toNat])
    have b2 := b (Sl n v x) (-tl H x).toNat (by simp [Sl]) (by rw [l]; linarith [Nat.cast_nonneg (α := ℝ) (th H x).toNat])
    refine le_trans ?_ (add_le_add b1 b2)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) lp.le
  have e : ∀ H, Mn n H x = 1/2-(∑ v ∈ KS n, |ps n H v false x-ps n H v true x|)/2 := fun H => by
    have s := pt_sum n H hx
    rw [← s,← sub_div,← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← ps_add]
    rcases le_total (ps n H v false x) (ps n H v true x) with q | q
    · rw [min_eq_left q,abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right q,abs_of_nonneg (by linarith)]; ring
  have s := ((tendsto_finsetSum (KS n) fun v _ => d v).div_const 2).const_sub (1/2)
  rw [Finset.sum_const_zero,zero_div,sub_zero] at s
  exact s.congr fun H => (e H).symm

/-- The means tend to 1/2 as well. -/
theorem case_two_mean (g : Gd η) (c : ¬ Cob η dd) (n : ℕ) :
    Tendsto (fun H => ∫ x, Mn n H x ∂η) atTop (𝓝 (1/2)) := by
  have := MX.prob g.1
  have t := tendsto_integral_of_dominated_convergence (μ := η) (F := fun H x => Mn n H x)
    (f := fun _ => 1/2) (fun _ => 1/2) (fun H => (measurable_Mn n H).aestronglyMeasurable)
    (integrable_const _) (fun H => by
      filter_upwards [ae_Xs g.1] with x hx
      rw [Real.norm_of_nonneg (Mn_nonneg n H hx)]; exact Mn_le n H hx)
    ((case_two g c).mono fun x a => a n)
  simpa using t

#print axioms case_two_mean
end Kol.Sr
