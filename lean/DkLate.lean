import DkShell

/-! dekking-law, Theorem 8.4: late returns of types. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {η : Law}

/-- The number of the first tile to the right with the same type and first letter. -/
noncomputable def tau (h : ℕ) (x : ℤ → Bool) : ℕ := sInf {j : ℕ | 1 ≤ j ∧ kz h (zsh (En h x j) x) = kz h x}

lemma exists_tile (h : ℕ) (hx : x ∈ Xs) (z : ℤ) : ∃ i, En h x i ≤ z ∧ z < En h x (i+1) := by
  have up (n : ℕ) : En h x 0+n ≤ En h x n := by have := En_add h hx 0 n; rwa [zero_add] at this
  obtain ⟨i,a,b⟩ := Int.exists_greatest_of_bdd (P := fun i => En h x i ≤ z) ⟨(z-En h x 0).toNat,fun i hi => by
    rcases le_total i 0 with g | g
    · omega
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le g
      have := up n; omega⟩ ⟨-((En h x 0-z).toNat:ℤ),by
    have := En_add h hx (-((En h x 0-z).toNat:ℤ)) (En h x 0-z).toNat
    rw [neg_add_cancel] at this; omega⟩
  refine ⟨i,a,?_⟩
  by_contra! n
  have := b _ n
  omega

lemma tile_start (h : ℕ) (hx : x ∈ Xs) {i z : ℤ} (hz : En h x i ≤ z ∧ z < En h x (i+1)) :
    tl h (zsh z x) = En h x i-z ∧ th h (zsh z x) = En h x (i+1)-z := by
  have e := En_zsh h hx hz
  exact ⟨by rw [← En_zero,e,add_zero],by rw [← En_one,e]⟩
lemma kz_start (h : ℕ) (hx : x ∈ Xs) {i z : ℤ} (hz : En h x i ≤ z ∧ z < En h x (i+1)) :
    kz h (zsh (En h x i) x) = kz h (zsh z x) := by
  have b := tile_start h hx hz
  have := kz_zsh h (zsh_mem_Xs hx z) (z := En h x i-z) (by omega)
  rwa [zsh_zsh,sub_add_cancel] at this
lemma start_mem (h : ℕ) (hx : x ∈ Xs) (i : ℤ) : zsh (En h x i) x ∈ Aset h := by
  have m := En_mono h hx (show i < i+1 by omega)
  have b := (tile_start h hx (z := En h x i) ⟨le_rfl,m⟩).1
  have := (ends_mem_Aset h (zsh_mem_Xs hx (En h x i))).1
  rwa [b,sub_self,zsh_zero] at this

/-- The first return of the h-address lies in a tile with the same type and first letter. -/
lemma tau_of_return (h : ℕ) (hx : x ∈ Xs) {t : ℕ} (t1 : 1 ≤ t) (e : lab h (zsh t x) = lab h x) :
    ∃ i : ℕ, 1 ≤ i ∧ En h x i ≤ t ∧ kz h (zsh (En h x i) x) = kz h x := by
  obtain ⟨i,hi⟩ := exists_tile h hx t
  have ap := apart h hx t1 e
  have p := tl_nonpos_th_pos h hx
  have i1 : 1 ≤ i := by
    by_contra! n
    have := (En_mono h hx).monotone (show i+1 ≤ 1 by omega)
    rw [En_one] at this; omega
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
  exact ⟨n,by omega,hi.1,(kz_start h hx hi).trans ((addr_iff_key h (zsh_mem_Xs hx t) hx).1 (lab_iff.1 e)).1⟩
lemma tau_spec (h : ℕ) (hx : x ∈ Xs) (r : Rt h x) : 1 ≤ tau h x ∧ kz h (zsh (En h x (tau h x)) x) = kz h x := by
  obtain ⟨i,a,-,c⟩ := tau_of_return h hx (ret_spec r).1 (ret_spec r).2
  exact Nat.sInf_mem (s := {j : ℕ | 1 ≤ j ∧ kz h (zsh (En h x j) x) = kz h x}) ⟨i,a,c⟩
lemma tau_En (h : ℕ) (hx : x ∈ Xs) (r : Rt h x) : En h x (tau h x) ≤ Th h x := by
  obtain ⟨i,a,b,c⟩ := tau_of_return h hx (ret_spec r).1 (ret_spec r).2
  have : tau h x ≤ i := Nat.sInf_le ⟨a,c⟩
  exact ((En_mono h hx).monotone (by exact_mod_cast this)).trans b

/-- The number of h-tiles that start in (0,T]. -/
noncomputable def cnt (h T : ℕ) (x : ℤ → Bool) : ℝ :=
  ∑ t ∈ Finset.range T, (Aset h).indicator (1 : (ℤ → Bool) → ℝ) (zsh ((t+1:ℕ):ℤ) x)
lemma meas_shift (h : ℕ) (z : ℤ) : MeasurableSet (zsh z ⁻¹' Aset h) := measurable_zsh _ (measurableSet_Aset h)
lemma cnt_int [IsFiniteMeasure η] (h t : ℕ) :
    Integrable (fun x => (Aset h).indicator (1 : (ℤ → Bool) → ℝ) (zsh (t:ℤ) x)) η :=
  (integrable_const (1:ℝ)).indicator (meas_shift h t)
lemma measurable_cnt (h T : ℕ) : Measurable (cnt h T) := by
  refine Finset.measurable_sum _ fun t _ => ?_
  exact (measurable_one.indicator (measurableSet_Aset h)).comp (measurable_zsh _)
lemma cnt_nonneg (h T : ℕ) (x : ℤ → Bool) : 0 ≤ cnt h T x :=
  Finset.sum_nonneg fun _ _ => Set.indicator_apply_nonneg fun _ => zero_le_one
lemma cnt_mean (hη : η ∈ MX) (h T : ℕ) : ∫ x, cnt h T x ∂η = T*η.real (Aset h) := by
  have := MX.prob hη
  unfold cnt
  rw [integral_finsetSum _ fun t _ => cnt_int h (t+1),Finset.sum_congr rfl fun t _ => ?_,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  change ∫ x, (zsh ((t+1:ℕ):ℤ) ⁻¹' Aset h).indicator (1 : (ℤ → Bool) → ℝ) x ∂η = _
  rw [integral_indicator_one (meas_shift h _),
    (mp_zsh hη _).measureReal_preimage (measurableSet_Aset h).nullMeasurableSet]
lemma cnt_tail (hη : η ∈ MX) (h T : ℕ) {s : ℝ} (hs : 0 < s) :
    η.real {x | s < cnt h T x} ≤ T*η.real (Aset h)/s := by
  have := MX.prob hη
  have k := mul_meas_ge_le_integral_of_nonneg (μ := η) (.of_forall (cnt_nonneg h T))
    (integrable_finsetSum _ fun t _ => cnt_int h (t+1)) s
  rw [cnt_mean hη] at k
  rw [le_div_iff₀ hs,mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (show {x | s < cnt h T x} ⊆ {x | s ≤ cnt h T x} from fun x (a : s < cnt h T x) => a.le) (measure_ne_top _ _)) hs.le).trans k

lemma tau_cnt (h : ℕ) (hx : x ∈ Xs) (r : Rt h x) {T : ℕ} (hT : Th h x ≤ T) : (tau h x:ℝ) ≤ cnt h T x := by
  classical
  have e : cnt h T x = ((Finset.range T).filter fun t : ℕ => zsh ((t+1:ℕ):ℤ) x ∈ Aset h).card := by
    rw [Finset.card_filter,Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases q : zsh ((t+1:ℕ):ℤ) x ∈ Aset h
    · rw [indicator_of_mem q,ite_eq_left q]; simp
    · rw [indicator_of_notMem q,ite_eq_right q]; simp
  have p := (tl_nonpos_th_pos h hx).2
  have mo := (En_mono h hx).monotone
  have lo (j : ℕ) (j1 : 1 ≤ j) : 0 < En h x j := by
    have := mo (show (1:ℤ) ≤ j by omega)
    rw [En_one] at this; omega
  rw [e,Nat.cast_le]
  have c : (Finset.Icc 1 (tau h x)).card = tau h x := by simp
  rw [← c]
  refine Finset.card_le_card_of_injOn (fun j => (En h x j).toNat-1) (fun j hj => ?_) fun i hi j hj ij => ?_
  · have hj := Finset.mem_Icc.1 hj
    have a := lo j hj.1
    have b := (mo (show (j:ℤ) ≤ tau h x by omega)).trans (tau_En h hx r)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (show (En h x j).toNat-1 < T by omega),?_⟩)
    rw [show ((((En h x j).toNat-1+1:ℕ):ℤ)) = En h x j by omega]
    exact start_mem h hx j
  · have a := lo i (Finset.mem_Icc.1 hi).1
    have b := lo j (Finset.mem_Icc.1 hj).1
    have ij : (En h x i).toNat-1 = (En h x j).toNat-1 := ij
    exact_mod_cast (En_mono h hx).injective (show En h x i = En h x j by omega)

/-! ### The rate of the tile starts inside a component -/
/-- Ξ[D_h]. -/
noncomputable def Us (h : ℕ) (x : ℤ → Bool) : ℝ := (Kp x).real (Aset h)
lemma measurable_Us (h : ℕ) : Measurable (Us h) := meas_kp _ (measurableSet_Aset h)

lemma good_iter (g : Good x) (j : ℕ) : Palm^[j] (Kp x) = Kp (DD^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,(g j).2.2.1]

theorem start_rate : ∀ᵐ x ∂nu, Tendsto (fun h : ℕ => -Real.log (Us h x)/h) atTop (𝓝 gam) := by
  have B : ∀ᵐ y ∂np, |Real.log (mk y)| ≤ Real.log 2 := np_ac.ae_le (mk_bounds.mono fun y b => by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by linarith) (by linarith))
  have I : Integrable (fun y => Real.log (mk y)) np :=
    .of_bound measurable_mk.log.aestronglyMeasurable (Real.log 2) B
  have N := ae_of_ae_map measurable_DD.aemeasurable (np_ergodic.ae_tendsto_birkhoffAverage I)
  refine ae_comp (measurableSet_tendsto_fun (fun h => (measurable_Us h).log.neg.div_const _) measurable_const) ?_
  filter_upwards [to_comp N,to_comp mk_bounds,good_ae,kp_good] with ω n _ g gd
  filter_upwards [n,g] with x n g
  refine n.congr fun h => ?_
  have g1 : Kp x ∈ MX := (g 0).2.1.1
  rw [birk_eq,Us,DZ.Ray.Aset_prod g1,Real.log_inv,neg_neg,Real.log_prod]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [good_iter g,Function.iterate_succ_apply]; rfl
  · intro j _
    have := (mb_bounds (MX.iterate_palm g1 (j+1))).1
    exact (by linarith : 0 < mb (Palm^[j+1] (Kp x))).ne'

lemma ev_zero {A : ℕ → Set (ℤ → Bool)} (mA : ∀ n, MeasurableSet (A n)) (h : ∀ᵐ x ∂nu, ∀ᶠ n in atTop, x ∉ A n) :
    Tendsto (fun n => nu.real (A n)) atTop (𝓝 0) := by
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := nu) (L := atTop) (A := ∅) .empty mA
    (h.mono fun x a => a.mono fun n b => iff_of_false b (notMem_empty x))
  rw [measure_empty] at this
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this

lemma fast_starts {e : ℝ} (he : 0 < e) :
    Tendsto (fun h : ℕ => nu.real {x | Real.exp (-((gam-e)*h)) < Us h x}) atTop (𝓝 0) := by
  refine ev_zero (fun h => measurableSet_lt measurable_const (measurable_Us h)) ?_
  filter_upwards [start_rate] with x r
  filter_upwards [r.eventually (lt_mem_nhds (show gam-e < gam by linarith)),eventually_gt_atTop 0] with h a h0 b
  have b : Real.exp (-((gam-e)*h)) < Us h x := b
  rw [lt_div_iff₀ (by exact_mod_cast h0)] at a
  have := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans b)).2 b
  linarith

/-- A return of the address before time T needs many tile starts. -/
theorem late_types {α e : ℝ} (he : 0 < e) : Tendsto (fun h : ℕ =>
    nu.real {x | (Th h x:ℝ) ≤ Real.exp ((gam+α-2*e)*h) ∧ Real.exp (α*h) < tau h x}) atTop (𝓝 0) := by
  have E : Tendsto (fun h : ℕ => Real.exp (-(e*h))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop he)
  have S := (fast_starts he).add E
  rw [add_zero] at S
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun h => ?_) S
  let T := ⌊Real.exp ((gam+α-2*e)*h)⌋₊
  let C : Set (ℤ → Bool) := {x | Us h x ≤ Real.exp (-((gam-e)*h)) ∧ Real.exp (α*h) < cnt h T x}
  have mC : MeasurableSet C := (measurableSet_le (measurable_Us h) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_cnt h T))
  have hC : nu.real C ≤ Real.exp (-(e*h)) := by
    refine nu_le mC ?_
    filter_upwards [kp_good,kp_self] with ω g s
    have := MX.prob g.1
    by_cases u : (Kp ω).real (Aset h) ≤ Real.exp (-((gam-e)*h))
    · refine (measureReal_mono (show C ⊆ {x | Real.exp (α*h) < cnt h T x} from fun x a => a.2)
        (measure_ne_top _ _)).trans
        ((cnt_tail g.1 h T (Real.exp_pos _)).trans ?_)
      rw [div_le_iff₀ (Real.exp_pos _)]
      refine (mul_le_mul (Nat.floor_le (Real.exp_pos _).le) u measureReal_nonneg (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,← Real.exp_add]
      exact Real.exp_le_exp.2 (le_of_eq (by ring))
    · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (t := {x | ¬Kp x = Kp ω}) (fun x a b => u ?_) (ae_iff.1 s)
      have a := a.1
      rwa [Us,b] at a
  refine le_trans ?_ ((measureReal_union_le _ C).trans (add_le_add_right hC _))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_Xs nu_mem,rt_ae nu_mem] with x hx r a
  by_cases u : Us h x ≤ Real.exp (-((gam-e)*h))
  · exact Or.inr ⟨u,lt_of_lt_of_le a.2 (tau_cnt h hx (r h) (Nat.le_floor a.1))⟩
  · exact Or.inl (not_le.1 u)

/-- Late tiles give late sites, with almost the same probability. -/
theorem late_sites {α e a b : ℝ} (he : 0 < e) (ba : b < a)
    (H : ∃ᶠ h : ℕ in atTop, a ≤ nu.real {x | Real.exp (α*h) < tau h x}) :
    ∃ᶠ h : ℕ in atTop, b ≤ nu.real {x | Real.exp ((gam+α-2*e)*h) < Th h x} := by
  refine (H.and_eventually ((late_types (α := α) he).eventually (gt_mem_nhds (sub_pos.2 ba)))).mono fun h k => ?_
  have : nu.real {x | Real.exp (α*h) < tau h x} ≤
      nu.real {x | (Th h x:ℝ) ≤ Real.exp ((gam+α-2*e)*h) ∧ Real.exp (α*h) < tau h x}+
      nu.real {x | Real.exp ((gam+α-2*e)*h) < Th h x} := by
    refine (measureReal_mono (fun x a => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    exact (le_or_gt (Th h x:ℝ) (Real.exp ((gam+α-2*e)*h))).imp (fun b => ⟨b,a⟩) id
  linarith [k.1,k.2]

/-- Late returns with a probability that does not tend to 0 bound χ₊ from below. -/
theorem often_chip {c a : ℝ} (ha : 0 < a) (H : ∃ᶠ h : ℕ in atTop, a ≤ nu.real {x | Real.exp (c*h) < Th h x}) :
    c ≤ gam*chip := by
  by_contra! n
  have z := ev_zero (A := fun h : ℕ => {x | Real.exp (c*h) < Th h x}) (fun h => measurableSet_lt measurable_const
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_Th h))) (by
      filter_upwards [chip_spec] with x l
      filter_upwards [l.1 (c-gam*chip) (by linarith),eventually_gt_atTop 0] with h k h0 b
      have b : Real.exp (c*h) < Th h x := b
      have k : Real.log (Th h x)/h < c := by rw [add_sub_cancel] at k; exact k
      rw [div_lt_iff₀ (by exact_mod_cast h0)] at k
      exact absurd ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans b)).2 b) (not_lt.2 k.le))
  obtain ⟨h,p,q⟩ := (H.and_eventually (z.eventually (gt_mem_nhds ha))).exists
  linarith

/-- **Theorem 8.4.** -/
theorem theorem_84 {α a : ℝ} (ha : 0 < a)
    (H : ∃ᶠ h : ℕ in atTop, a ≤ nu.real {x | Real.exp (α*h) < tau h x}) :
    1+α/gam ≤ chip ∧ α/Real.log 2 ≤ bal := by
  have g0 := gam_pos
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have k : gam+α ≤ gam*chip := by
    refine le_of_forall_pos_le_add fun e he => ?_
    have := often_chip (half_pos ha) (late_sites (e := e/2) (half_pos he) (half_lt_self ha) H)
    linarith
  have B := mul_le_mul_of_nonneg_left theorem_81.2.2.2 g0.le
  have e : gam*(1+bal*Real.log 2/gam) = gam+bal*Real.log 2 := by field_simp
  refine ⟨?_,by rw [div_le_iff₀ l2]; linarith⟩
  refine le_of_mul_le_mul_left ?_ g0
  rw [mul_add,mul_div_cancel₀ _ g0.ne']; linarith

end Kol.Dk
#print axioms Kol.Dk.theorem_84
#print axioms Kol.Dk.late_sites
