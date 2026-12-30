import SrFive
import SrCopy

/-! short-returns, Theorem 1(c) and (d). -/
namespace Kol.Sr
open Kol.FG hiding sg
open Kol.TT Kol.TZ Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {n H : ℕ}

/-- Uniform form of: the mean of `M_n` and the mean entropy, divided by n, tend to 0. -/
lemma ent_zero (h : bal = 0) {ε : ℝ} (e : 0 < ε) : ∃ N, ∀ n, N ≤ n → ∀ H, n ≤ H → ENT n H ≤ ε*n := by
  have t := proposition_six.2.2.2.2.2
  rw [h,zero_mul] at t
  obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually_lt_const e)
  refine ⟨N+1,fun n a H b => (theorem_one_a b).trans ?_⟩
  exact ((div_lt_iff₀ (Nat.cast_pos.2 (by omega))).1 (hN n (by omega))).le

/-- The tile `T_H` has a list F of at most `2^{εn}` types, each with one sign σ, that contains the
type and the sign of all n-cells except for a share at most ε of the sites. -/
def Lst (ε : ℝ) (n H : ℕ) (x : ℤ → Bool) : Prop :=
  ∃ (F : Finset (List Bool)) (σ : List Bool → Bool), F ⊆ KS n ∧ (F.card:ℝ) ≤ 2^(ε*n) ∧
    1-ε ≤ ∑ v ∈ F, ps n H v (σ v) x

lemma Ent_nonneg (n H : ℕ) (hx : x ∈ Xs) : 0 ≤ Ent n H x :=
  Finset.sum_nonneg fun v _ => Real.negMulLog_nonneg (pt_nonneg n H v hx) (pt_le n H v hx)

/-- The list: the types with share at least `2^{-εn}`, each with its more frequent sign. -/
lemma lst_of {ε : ℝ} (e : 0 < ε) (n0 : 0 < n) (hx : x ∈ Xs)
    (h : Ent n H x/(ε*n*Real.log 2)+Mn n H x ≤ ε) : Lst ε n H x := by
  classical
  have l2 := Real.log_pos one_lt_two
  have n1 : (0:ℝ) < n := Nat.cast_pos.2 n0
  have D : 0 < ε*n*Real.log 2 := by positivity
  let F := (KS n).filter fun v => (2:ℝ)^(-(ε*n)) ≤ pt n H v x
  let σ : List Bool → Bool := fun v => decide (ps n H v false x ≤ ps n H v true x)
  have pp : (0:ℝ) < 2^(-(ε*n)) := Real.rpow_pos_of_pos two_pos _
  have sF : ∑ v ∈ F, pt n H v x+∑ v ∈ (KS n).filter (fun v => ¬ (2:ℝ)^(-(ε*n)) ≤ pt n H v x), pt n H v x = 1 := by
    rw [← pt_sum n H hx]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  refine ⟨F,σ,Finset.filter_subset _ _,?_,?_⟩
  · have a : (F.card:ℝ)*2^(-(ε*n)) ≤ 1 := by
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum F (fun v => pt n H v x) _ fun v hv =>
        (Finset.mem_filter.1 hv).2).trans ?_
      have := Finset.sum_nonneg (s := (KS n).filter (fun v => ¬ (2:ℝ)^(-(ε*n)) ≤ pt n H v x))
        fun v _ => pt_nonneg n H v hx
      linarith
    rwa [Real.rpow_neg zero_le_two,← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos two_pos _)] at a
  · have b : ∑ v ∈ (KS n).filter (fun v => ¬ (2:ℝ)^(-(ε*n)) ≤ pt n H v x), pt n H v x ≤
        Ent n H x/(ε*n*Real.log 2) := by
      rw [le_div_iff₀ D,Finset.sum_mul]
      refine le_trans (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun v _ _ => Real.negMulLog_nonneg (pt_nonneg n H v hx) (pt_le n H v hx))
      have p := pt_nonneg n H v hx
      rcases p.eq_or_lt with q | q
      · rw [← q,zero_mul,Real.negMulLog_zero]
      · have k := Real.log_lt_log q (not_le.1 (Finset.mem_filter.1 hv).2)
        rw [Real.log_rpow two_pos] at k
        rw [Real.negMulLog,neg_mul,← mul_neg]
        exact mul_le_mul_of_nonneg_left (by linarith) p
    have c : ∑ v ∈ F, pt n H v x-∑ v ∈ F, ps n H v (σ v) x ≤ Mn n H x := by
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.sum_le_sum fun v _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun v _ _ => le_min (avg_nonneg H _ hx) (avg_nonneg H _ hx))
      rw [← ps_add]
      by_cases q : ps n H v false x ≤ ps n H v true x
      · rw [show σ v = true from decide_eq_true q,min_eq_left q]; linarith
      · rw [show σ v = false from decide_eq_false q,min_eq_right (le_of_not_ge q)]; linarith
    linarith

/-- **Theorem 1(c).** If 𝔟 = 0, then uniformly in H ≥ n the exceptional tiles have probability
tending to 0. The tile is `T_H` of a point drawn from ν, so its law is `P_H`. -/
theorem theorem_one_c (h : bal = 0) {ε δ : ℝ} (e : 0 < ε) (d : 0 < δ) :
    ∃ N, ∀ n, N ≤ n → ∀ H, n ≤ H → nu.real {x | ¬ Lst ε n H x} ≤ δ := by
  have l2 := Real.log_pos one_lt_two
  have ed : 0 < ε*δ/2 := by positivity
  obtain ⟨N1,h1⟩ := ent_zero h (show 0 < ε*δ/2*(ε*Real.log 2) by positivity)
  obtain ⟨N2,h2⟩ := theorem_one_b' h ed
  refine ⟨N1+N2+1,fun n a H b => ?_⟩
  have n1 : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have D : 0 < ε*n*Real.log 2 := by positivity
  have i1 := (Ent_int nu_mem b).div_const (ε*n*Real.log 2)
  have i2 := Mn_int nu_mem n H
  have m := mul_meas_ge_le_integral_of_nonneg (μ := nu)
    (f := fun x => Ent n H x/(ε*n*Real.log 2)+Mn n H x) ((ae_Xs nu_mem).mono fun x hx =>
      add_nonneg (div_nonneg (Ent_nonneg n H hx) D.le) (Mn_nonneg n H hx)) (i1.add i2) ε
  rw [integral_add i1 i2,integral_div] at m
  have u : (∫ x, Ent n H x ∂nu)/(ε*n*Real.log 2) ≤ ε*δ/2 := by
    rw [div_le_iff₀ D]
    refine (h1 n (by omega) H b).trans_eq ?_
    ring
  have w := h2 n (by omega) H b
  have q : nu.real {x | ¬ Lst ε n H x} ≤ nu.real {x | ε ≤ Ent n H x/(ε*n*Real.log 2)+Mn n H x} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs nu_mem] with x hx k
    by_contra c
    exact k (lst_of e (by omega) hx (not_le.1 c).le)
  exact q.trans (le_of_mul_le_mul_left (m.trans (by linarith)) e)

/-! ### Copies with a sign -/
open Classical in
/-- The number of n-cells in the H-cell of site 0 with the type of the n-cell of site 0 and sign s. -/
noncomputable def Ns (n H : ℕ) (s : Bool) (x : ℤ → Bool) : ℕ :=
  ((Finset.Ico (tl H x) (th H x)).filter fun z =>
    (tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x) ∧ sgn n H (zsh z x) = s).card

lemma Ns_add (n H : ℕ) (x : ℤ → Bool) : Ns n H false x+Ns n H true x = NN n H x := by
  classical
  unfold Ns NN
  rw [← Finset.filter_filter (fun z => tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x),
    ← Finset.filter_filter (fun z => tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x)]
  rw [← Finset.card_filter_add_card_filter_not (s := (Finset.Ico (tl H x) (th H x)).filter fun z =>
    tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x) (fun z => sgn n H (zsh z x) = false)]
  simp only [Bool.not_eq_false]

/-- All copies have the same length, so the share of the sites is the share of the copies. -/
lemma ps_eq (h : n ≤ H) (hx : x ∈ Xs) (s : Bool) :
    ps n H (kz n x) s x = Ns n H s x*ln n x/ln H x := by
  classical
  set v := kz n x with hv
  have up {z : ℤ} (hz : tl H x ≤ z ∧ z < th H x) (k : kz n (zsh z x) = v) :
      let s := z+tl n (zsh z x)
      (tl H x ≤ s ∧ s < th H x) ∧ tl n (zsh s x) = 0 ∧ kz n (zsh s x) = v ∧ s ≤ z ∧ z < s+Lty v := by
    have hy := zsh_mem_Xs hx z
    have t := tl_nonpos_th_pos n hy
    have a := tile_le h hy
    have b := tile_zsh H hx hz
    have c := tile_zsh n hy (z := tl n (zsh z x)) ⟨le_rfl,by omega⟩
    have d := kz_zsh n hy (z := tl n (zsh z x)) ⟨le_rfl,by omega⟩
    rw [zsh_zsh] at c d
    have l := ln_int n hy
    rw [k] at l d
    rw [add_comm] at c d
    exact ⟨by omega,by omega,d,by omega,by omega⟩
  have down {s z : ℤ} (hs : tl H x ≤ s ∧ s < th H x) (s0 : tl n (zsh s x) = 0) (k : kz n (zsh s x) = v)
      (hz : s ≤ z ∧ z < s+Lty v) :
      (tl H x ≤ z ∧ z < th H x) ∧ kz n (zsh z x) = v ∧ z+tl n (zsh z x) = s := by
    have hy := zsh_mem_Xs hx s
    have a := tile_le h hy
    have b := tile_zsh H hx hs
    have l := ln_int n hy
    rw [k,s0] at l
    have c := tile_zsh n hy (z := z-s) (by omega)
    have d := kz_zsh n hy (z := z-s) (by omega)
    rw [zsh_zsh,sub_add_cancel] at c d
    exact ⟨by omega,d.trans k,by omega⟩
  have sg_eq {r z : ℤ} (hr : tl H x ≤ r ∧ r < th H x) (r0 : tl n (zsh r x) = 0)
      (hz : tl H x ≤ z ∧ z < th H x) (q : z+tl n (zsh z x) = r) :
      sgn n H (zsh z x) = sgn n H (zsh r x) := by
    rw [sgn_zsh hx hz,sgn_zsh hx hr,r0,zero_add,← q,add_comm]
  have e : ∑ z ∈ Finset.Ico (tl H x) (th H x), (Qs n H v s).indicator (fun _ => (1:ℝ)) (zsh z x) =
      (((Finset.Ico (tl H x) (th H x)).filter fun z => kz n (zsh z x) = v ∧ sgn n H (zsh z x) = s).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases c : kz n (zsh z x) = v ∧ sgn n H (zsh z x) = s
    · rw [ite_eq_left c]; exact indicator_of_mem (s := Qs n H v s) c _
    · rw [ite_eq_right c]; exact indicator_of_notMem (s := Qs n H v s) c _
  have f : ((Finset.Ico (tl H x) (th H x)).filter fun z =>
      kz n (zsh z x) = v ∧ sgn n H (zsh z x) = s).card = Ns n H s x*Lty v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z => z+tl n (zsh z x)) (t :=
      (Finset.Ico (tl H x) (th H x)).filter fun z =>
        (tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x) ∧ sgn n H (zsh z x) = s)]
    · rw [Ns,← smul_eq_mul]
      refine Finset.sum_const_nat fun r hr => ?_
      simp only [Finset.mem_filter,Finset.mem_Ico] at hr
      have : (((Finset.Ico (tl H x) (th H x)).filter fun z => kz n (zsh z x) = v ∧
          sgn n H (zsh z x) = s).filter fun z => z+tl n (zsh z x) = r) = Finset.Ico r (r+Lty v) := by
        ext z
        simp only [Finset.mem_filter,Finset.mem_Ico]
        constructor
        · rintro ⟨⟨a,b,-⟩,c⟩
          have := up a b
          rw [c] at this; exact this.2.2.2
        · intro a
          obtain ⟨p,q,t⟩ := down hr.1 hr.2.1.1 hr.2.1.2 a
          exact ⟨⟨p,q,(sg_eq hr.1 hr.2.1.1 p t).trans hr.2.2⟩,t⟩
      rw [this,Int.card_Ico]; omega
    · intro z hz
      simp only [Finset.coe_filter,Finset.mem_Ico,Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨a,b,c,-⟩ := up hz.1 hz.2.1
      exact ⟨a,⟨b,c⟩,(sg_eq a b hz.1 rfl).symm.trans hz.2.2⟩
  unfold ps tileAvg
  rw [e,f,ln_eq n hx]; push_cast; rfl

/-- The share of the copies of the type of site 0 that have the less frequent sign. -/
noncomputable def Mi (n H : ℕ) (x : ℤ → Bool) : ℝ :=
  min (ps n H (kz n x) false x) (ps n H (kz n x) true x)/pt n H (kz n x) x

lemma measurable_Mi (n H : ℕ) : Measurable (Mi n H) :=
  meas_key n (F := fun v x => min (ps n H v false x) (ps n H v true x)/pt n H v x) fun v =>
    ((measurable_ps n H v _).min (measurable_ps n H v _)).div (measurable_pt n H v)

lemma ratio_bounds (n H : ℕ) (v : List Bool) (hx : x ∈ Xs) :
    0 ≤ min (ps n H v false x) (ps n H v true x)/pt n H v x ∧
      min (ps n H v false x) (ps n H v true x)/pt n H v x ≤ 1 := by
  have a : 0 ≤ ps n H v false x := avg_nonneg H _ hx
  have b : 0 ≤ ps n H v true x := avg_nonneg H _ hx
  have p := pt_nonneg n H v hx
  refine ⟨div_nonneg (le_min a b) p,div_le_one_of_le₀ ?_ p⟩
  rw [← ps_add]; linarith [min_le_left (ps n H v false x) (ps n H v true x)]

lemma Mi_int (n H : ℕ) : Integrable (Mi n H) nu :=
  .of_bound (measurable_Mi n H).aestronglyMeasurable 1 ((ae_Xs nu_mem).mono fun x hx => by
    have r := ratio_bounds n H (kz n x) hx
    exact (Real.norm_of_nonneg r.1).trans_le r.2)

/-- The mean share of the copies with the less frequent sign is the mean of `M_n`. -/
lemma Mi_mean (n H : ℕ) : ∫ x, Mi n H x ∂nu = ∫ x, Mn n H x ∂nu := by
  classical
  let φ : (ℤ → Bool) → ℝ := Xs.indicator (Mi n H)
  have mX : MeasurableSet (Xs : Set (ℤ → Bool)) := measurableSet_Xs
  have hφ : Measurable φ := (measurable_Mi n H).indicator mX
  have a := avg_mean nu_mem H hφ (C := 1) fun x hx => by
    change |Xs.indicator (Mi n H) x| ≤ 1
    rw [indicator_of_mem hx]
    have r := ratio_bounds n H (kz n x) hx
    exact (abs_of_nonneg r.1).trans_le r.2
  have b : ∫ x, φ x ∂nu = ∫ x, Mi n H x ∂nu := integral_congr_ae ((ae_Xs nu_mem).mono fun x hx =>
    indicator_of_mem hx _)
  rw [← b,← a]
  refine integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => ?_)
  have c : tileAvg H φ x = tileAvg H (fun y => (fun v =>
      min (ps n H v false x) (ps n H v true x)/pt n H v x) (kz n y)) x := by
    unfold tileAvg; congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_Ico] at hz
    change Xs.indicator (Mi n H) (zsh z x) = _
    rw [indicator_of_mem (zsh_mem_Xs hx z)]
    unfold Mi ps pt
    rw [avg_zsh H _ hx hz,avg_zsh H _ hx hz,avg_zsh H _ hx hz]
  change tileAvg H φ x = Mn n H x
  rw [c,avg_type n H (fun v => min (ps n H v false x) (ps n H v true x)/pt n H v x)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases (pt_nonneg n H v hx).eq_or_lt with q | q
  · have s := ps_add n H v x
    have p1 : 0 ≤ ps n H v false x := avg_nonneg H _ hx
    have p2 : 0 ≤ ps n H v true x := avg_nonneg H _ hx
    rw [← q,zero_mul,show ps n H v false x = 0 by linarith,show ps n H v true x = 0 by linarith,min_self]
  · exact mul_div_cancel₀ _ q.ne'

/-- If the share is at most δ, one sign belongs to all but a share δ of the copies. -/
lemma one_sign (h : n ≤ H) (hx : x ∈ Xs) {δ : ℝ} (d : Mi n H x ≤ δ) :
    ∃ s, (1-δ)*NN n H x ≤ Ns n H s x := by
  have a := ps_eq h hx false
  have b := ps_eq h hx true
  have c := share_eq h hx
  have l := ln_pos n hx
  have L := ln_pos H hx
  have N0 : (0:ℝ) < NN n H x := Nat.cast_pos.2 (NN_pos h hx)
  have p : 0 < pt n H (kz n x) x := by rw [c]; positivity
  have s : (Ns n H false x:ℝ)+Ns n H true x = NN n H x := by rw [← Nat.cast_add,Ns_add]
  unfold Mi at d
  rw [div_le_iff₀ p] at d
  have key : ∀ i : ℕ, (i:ℝ)*ln n x/ln H x ≤ δ*pt n H (kz n x) x → (i:ℝ) ≤ δ*NN n H x := fun i k => by
    rw [c,← mul_div_assoc,div_le_div_iff_of_pos_right L,← mul_assoc] at k
    exact le_of_mul_le_mul_right k l
  rcases min_choice (ps n H (kz n x) false x) (ps n H (kz n x) true x) with q | q
  · rw [q,a] at d
    exact ⟨true,by linarith [key _ d]⟩
  · rw [q,b] at d
    exact ⟨false,by linarith [key _ d]⟩

/-- **Theorem 1(d).** H = 2n. The site and its tile are drawn from ν, so the tile has the law
`P_{2n}` and the site is uniform in it. -/
theorem theorem_one_d (h : bal = 0) {c δ : ℝ} (c1 : 1 < c) (c2 : c < 3/2) (d : 0 < δ) :
    Tendsto (fun n : ℕ => nu.real {x | ¬ (c^n ≤ NN n (2*n) x ∧ ∃ s, (1-δ)*NN n (2*n) x ≤ Ns n (2*n) s x)})
      atTop (𝓝 0) := by
  have c0 : 0 < c := zero_lt_one.trans c1
  have lc : Real.log c < gam := (Real.log_lt_log c0 c2).trans_le gam_ge
  have t1 := (copies_zero h zero_le_one).2 _ (sub_pos.2 lc)
  have t2 := mean_prob (F := fun n x => Mi n (2*n) x)
    (fun n => (ae_Xs nu_mem).mono fun x hx => (ratio_bounds n (2*n) (kz n x) hx).1)
    (fun n => Mi_int n (2*n)) (by
      simp only [Mi_mean]
      rw [Metric.tendsto_atTop]
      intro ε e
      obtain ⟨N,hN⟩ := theorem_one_b' h (half_pos e)
      refine ⟨N,fun n a => ?_⟩
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (mean_bounds nu_mem n (2*n)).1]
      linarith [hN n a (2*n) (by omega)]) d
  have t := t1.add t2
  rw [add_zero] at t
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ t
  filter_upwards [eventually_gt_atTop 0] with n n0
  have n1 : (0:ℝ) < n := Nat.cast_pos.2 n0
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (measureReal_union_le _ _)
  filter_upwards [ae_Xs nu_mem] with x hx k
  have T : n+⌈(1:ℝ)*n⌉₊ = 2*n := by rw [one_mul,Nat.ceil_natCast]; ring
  by_contra q
  have q1 : ¬ gam-Real.log c ≤ |Real.log (NN n (n+⌈(1:ℝ)*n⌉₊) x)/n-gam*1| := fun a => q (Or.inl a)
  have q2 : ¬ δ ≤ Mi n (2*n) x := fun a => q (Or.inr a)
  refine k ⟨?_,one_sign (by omega) hx (not_le.1 q2).le⟩
  rw [T,mul_one] at q1
  have a := (abs_lt.1 (not_le.1 q1)).1
  have b : Real.log c < Real.log (NN n (2*n) x)/n := by linarith
  rw [lt_div_iff₀ n1,mul_comm,← Real.log_pow] at b
  exact ((Real.log_lt_log_iff (pow_pos c0 n) (Nat.cast_pos.2 (NN_pos (by omega) hx))).1 b).le

#print axioms theorem_one_c
#print axioms theorem_one_d
end Kol.Sr
