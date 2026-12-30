import HdLim

/-!
# measures/history-density, Theorem 1

* `theorem_one_a`: under Q the copies of site 0 have a density on the right and the same density on the left, and it is
  the limit of the densities of the n-types. `theorem_one_a_fair`: the same for row ν and an independent fair column.
* `theorem_one_b`: under Q the density is almost surely positive or almost surely 0.
* `theorem_one_c`, `theorem_one_c_fair`: M_h/L_h tends to the density. `theorem_one_kac`: if the density is almost
  surely positive, the mean of density times distance to the next copy on the right is 1.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq Asymptotics
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal

/-- What Theorem 1(a) says about one row with its columns: both one-sided densities exist and equal `d 1 z`, the
densities of all n-types exist on both sides, and they tend to `d 1 z`. -/
structure Dns (z : Z) : Prop where
  right : Tendsto (rt 1 (Sw ⊤ z)) atTop (𝓝 (d 1 z))
  left : Tendsto (rt (-1) (Sw ⊤ z)) atTop (𝓝 (d 1 z))
  tright : ∀ n : ℕ, Tendsto (rt 1 (Sw n z)) atTop (𝓝 (D 1 n z))
  tleft : ∀ n : ℕ, Tendsto (rt (-1) (Sw n z)) atTop (𝓝 (D 1 n z))
  lim : Tendsto (fun n : ℕ => D 1 n z) atTop (𝓝 (d 1 z))

theorem Lw.dns {μ : Measure Z} [IsFiniteMeasure μ] (h : Lw μ) : ∀ᵐ z ∂μ, Dns z := by
  filter_upwards [dens h 1,dens h (-1),d_symm h 1,ae_all_iff.2 (lim_D h 1),ae_all_iff.2 (lim_D h (-1)),
    ae_all_iff.2 (D_symm h 1)] with z a b c e f g
  refine ⟨a,c ▸ b,e,fun n => g n ▸ f n,?_⟩
  exact tendsto_atTop_iInf fun m n hmn => D_anti 1 (by exact_mod_cast hmn) z

instance : IsProbabilityMeasure (Q.map pt) :=
  (Measure.isProbabilityMeasure_map_iff Uq.measurable_pt.aemeasurable).2 inferInstance

/-- **Theorem 1(a)**, under Q. -/
theorem theorem_one_a : ∀ᵐ w ∂Q, Dns (pt w) := ae_of_ae_map Uq.measurable_pt.aemeasurable lw_Q.dns
/-- **Theorem 1(a)**, last sentence: row ν, fair independent column. -/
theorem theorem_one_a_fair : ∀ᵐ z ∂(nu.prod fm), Dns z := by
  have : IsFiniteMeasure Pr := by unfold Pr; infer_instance
  exact lw_Pr.dns

/-! ### Part (b) -/

lemma cn_lift {w : Om} (h : Uq.Ok w) (N : ℕ) : cn 1 (Sw ⊤ (pt (T w))) N ≤ cn 1 (Sw ⊤ (pt w)) (2*N) := by
  classical
  have nt := noTri_of_mem_Xs h.1
  have r0 := isRS_hd nt
  have nh := noTri_hd nt
  have ex (k : ℕ) (hk : 1*(k:ℤ) ∈ Sw ⊤ (pt (T w))) (k0 : 0 < k) :
      ∃ j : ℕ, InRun w.1 j k ∧ 1*(j:ℤ) ∈ Sw ⊤ (pt w) ∧ 0 < j := by
    rw [one_mul,Sw_top] at hk
    obtain ⟨j,a,-,b,c,-⟩ := lift_copy h hk
    have c' := c (by exact_mod_cast k0)
    lift j to ℕ using c'.le
    exact ⟨j,a,by rw [one_mul,Sw_top]; exact b,by exact_mod_cast c'⟩
  let f : ℕ → ℕ := fun k => if q : 1*(k:ℤ) ∈ Sw ⊤ (pt (T w)) ∧ 0 < k then (ex k q.1 q.2).choose else 0
  have fs (k : ℕ) (hk : 1*(k:ℤ) ∈ Sw ⊤ (pt (T w))) (k0 : 0 < k) :
      InRun w.1 (f k) k ∧ 1*((f k : ℕ):ℤ) ∈ Sw ⊤ (pt w) ∧ 0 < f k := by
    have e : f k = (ex k hk k0).choose := dite_eq_left ⟨hk,k0⟩
    rw [e]; exact (ex k hk k0).choose_spec
  have f0 : f 0 = 0 := dite_eq_right fun q => lt_irrefl _ q.2
  unfold cn
  refine Finset.card_le_card_of_injOn f (fun k hk => ?_) ?_
  · have hk := Finset.mem_filter.1 hk
    have kN := Finset.mem_range.1 hk.1
    refine Finset.mem_filter.2 ?_
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [f0]; exact ⟨Finset.mem_range.2 (by omega),rfl,fun _ _ => rfl⟩
    · have a := fs k hk.2 k0
      refine ⟨Finset.mem_range.2 ?_,a.2.1⟩
      have b := a.1.2
      have c := (rs_bounds nh r0 (k+1)).1
      push_cast at c
      have s := st_cases w.1
      omega
  · intro k hk l hl e
    have hk := (Finset.mem_filter.1 hk).2
    have hl := (Finset.mem_filter.1 hl).2
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rcases Nat.eq_zero_or_pos l with rfl | l0
      · rfl
      · have := (fs l hl l0).2.2
        rw [f0] at e; omega
    · rcases Nat.eq_zero_or_pos l with rfl | l0
      · have := (fs k hk k0).2.2
        rw [f0] at e; omega
      · have a := (fs k hk k0).1
        rw [e] at a
        exact_mod_cast Uq.InRun.uniq nt a (fs l hl l0).1

lemma rt_lift {w : Om} (h : Uq.Ok w) (N : ℕ) : rt 1 (Sw ⊤ (pt (T w))) N ≤ 2*rt 1 (Sw ⊤ (pt w)) (2*N) := by
  have : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [rt,rt,this,← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have c : (cn 1 (Sw ⊤ (pt (T w))) N : ℝ) ≤ cn 1 (Sw ⊤ (pt w)) (2*N) := by exact_mod_cast cn_lift h N
  rcases Nat.eq_zero_or_pos N with rfl | n0
  · simp
  · have : (0:ℝ) < N := by exact_mod_cast n0
    push_cast
    rw [show 2*((cn 1 (Sw ⊤ (pt w)) (2*N) : ℝ)/(2*N)) = cn 1 (Sw ⊤ (pt w)) (2*N)/N by field_simp]
    gcongr

/-- **Theorem 1(b).** -/
theorem theorem_one_b : (∀ᵐ w ∂Q, 0 < d 1 (pt w)) ∨ ∀ᵐ w ∂Q, d 1 (pt w) = 0 := by
  have m : MeasurableSet {w : Om | d 1 (pt w) = 0} :=
    ((measurable_d 1).comp Uq.measurable_pt) (measurableSet_singleton 0)
  have sub : {w : Om | d 1 (pt w) = 0} ≤ᵐ[Q] T ⁻¹' {w | d 1 (pt w) = 0} := by
    filter_upwards [theorem_one_a,T_mp.quasiMeasurePreserving.ae theorem_one_a,ok_ae] with w a b c (e : d 1 (pt w) = 0)
    have r := a.right
    rw [e] at r
    have r' : Tendsto (fun N : ℕ => 2*rt 1 (Sw ⊤ (pt w)) (2*N)) atTop (𝓝 (2*0)) :=
      ENNReal.Tendsto.const_mul (r.comp (tendsto_id.const_mul_atTop' two_pos)) (.inr (by simp))
    rw [mul_zero] at r'
    exact le_antisymm (le_of_tendsto_of_tendsto' b.right r' (rt_lift c)) bot_le
  rcases T_ergodic.ae_empty_or_univ_of_ae_le_preimage m.nullMeasurableSet sub with h | h
  · left
    filter_upwards [ae_eq_empty.1 h |> measure_eq_zero_iff_ae_notMem.1] with w hw
    exact pos_iff_ne_zero.2 hw
  · right
    exact eventuallyEqSet_univ.1 h

/-! ### Part (c) -/

lemma count_o {σ : ℤ} {S : Set ℤ} {e : ℝ≥0∞} (he : e ≠ ⊤) (h : Tendsto (rt σ S) atTop (𝓝 e)) :
    (fun N : ℕ => (cn σ S N : ℝ)-e.toReal*N) =o[atTop] fun N : ℕ => (N:ℝ) := by
  have t : Tendsto (fun N : ℕ => (cn σ S N : ℝ)/N) atTop (𝓝 e.toReal) := by
    refine ((ENNReal.tendsto_toReal he).comp h).congr fun N => ?_
    exact ENNReal.toReal_ofReal (by positivity)
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN q
    exact absurd q (by exact_mod_cast hN.ne')
  · have := t.sub_const e.toReal
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp

lemma cell_count {h a b : ℕ} {z : Z} (ha : th h z.1 = a) (hb : tl h z.1 = -b) :
    Mc h z+1 = cn 1 (Sw ⊤ z) a+cn (-1) (Sw ⊤ z) (b+1) ∨ a = 0 := by
  classical
  by_cases a0 : a = 0
  · exact .inr a0
  left
  have mem (j : ℤ) : ty (mv j z) = ty z ↔ j ∈ Sw ⊤ z := by
    have q : (ty (mv j z)).1 = z.1 j := congrArg z.1 (zero_add j)
    constructor
    · intro e
      exact ⟨q.symm.trans (congrArg Prod.fst e),fun m _ => congrFun (congrArg Prod.snd e) m⟩
    · intro e
      exact Prod.ext (q.trans e.1) (funext fun m => e.2 m (ENat.natCast_lt_top m))
  set A := ((Finset.range a).filter fun k : ℕ => 1*(k:ℤ) ∈ Sw ⊤ z).image fun k : ℕ => (k:ℤ)
  set B := ((Finset.range (b+1)).filter fun k : ℕ => -1*(k:ℤ) ∈ Sw ⊤ z).image fun k : ℕ => -(k:ℤ)
  have z0 : (0:ℤ) ∈ Sw ⊤ z := ⟨rfl,fun _ _ => rfl⟩
  have U : Cp h z (ty z) = A ∪ B := by
    ext j
    rw [mem_Cp,mem,ha,hb,Finset.mem_union,Finset.mem_image,Finset.mem_image]
    simp only [Finset.mem_filter,Finset.mem_range,one_mul,neg_one_mul]
    constructor
    · rintro ⟨⟨p,q⟩,r⟩
      rcases le_total 0 j with s | s
      · lift j to ℕ using s
        exact .inl ⟨j,⟨by omega,r⟩,rfl⟩
      · obtain ⟨k,rfl⟩ := Int.exists_eq_neg_ofNat s
        exact .inr ⟨k,⟨by omega,r⟩,rfl⟩
    · rintro (⟨k,⟨p,q⟩,rfl⟩ | ⟨k,⟨p,q⟩,rfl⟩)
      · exact ⟨⟨by omega,by omega⟩,q⟩
      · exact ⟨⟨by omega,by omega⟩,q⟩
  have I : A ∩ B = {0} := by
    ext j
    simp only [A,B,Finset.mem_inter,Finset.mem_image,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k,-,p⟩,⟨l,-,q⟩⟩; omega
    · rintro rfl
      exact ⟨⟨0,⟨by omega,by simpa using z0⟩,by simp⟩,⟨0,⟨by omega,by simpa using z0⟩,by simp⟩⟩
  have cA : A.card = cn 1 (Sw ⊤ z) a := Finset.card_image_of_injective _ Nat.cast_injective
  have cB : B.card = cn (-1) (Sw ⊤ z) (b+1) :=
    Finset.card_image_of_injective _ (neg_injective.comp Nat.cast_injective)
  have := Finset.card_union_add_card_inter A B
  rw [← U,I,Finset.card_singleton,cA,cB] at this
  exact this

theorem cell_lim {z : Z} (hz : z.1 ∈ Xs) (ex : ∀ R : ℕ, ∃ m, tl m z.1 ≤ -(R:ℤ) ∧ (R:ℤ) ≤ th m z.1) (h : Dns z) :
    Tendsto (fun h : ℕ => (Mc h z : ℝ)/ln h z.1) atTop (𝓝 (d 1 z).toReal) := by
  have ne : d 1 z ≠ ⊤ := ((d_one 1 z).trans_lt ENNReal.one_lt_top).ne
  have p (m : ℕ) := tl_nonpos_th_pos m hz
  let a : ℕ → ℕ := fun m => (th m z.1).toNat
  let b : ℕ → ℕ := fun m => (-tl m z.1).toNat
  have ea (m : ℕ) : th m z.1 = a m := (Int.toNat_of_nonneg (p m).2.le).symm
  have eb (m : ℕ) : tl m z.1 = -b m := by
    have : ((b m : ℕ):ℤ) = -tl m z.1 := Int.toNat_of_nonneg (by have := (p m).1; omega)
    omega
  have ma : Monotone a := monotone_nat_of_le_succ fun m => by
    have := (tile_mono m hz).2; rw [ea,ea] at this; exact_mod_cast this
  have mb : Monotone b := monotone_nat_of_le_succ fun m => by
    have := (tile_mono m hz).1; rw [eb,eb] at this; omega
  have Ta : Tendsto a atTop atTop := tendsto_atTop_atTop_of_monotone ma fun R => by
    obtain ⟨m,hm⟩ := ex R; have := hm.2; rw [ea] at this; exact ⟨m,by exact_mod_cast this⟩
  have Tb : Tendsto b atTop atTop := tendsto_atTop_atTop_of_monotone mb fun R => by
    obtain ⟨m,hm⟩ := ex R; have := hm.1; rw [eb] at this; exact ⟨m,by omega⟩
  have L (m : ℕ) : ln m z.1 = (a m : ℝ)+b m := by
    unfold ln; rw [ea,eb]; push_cast; ring
  have Lp (m : ℕ) : (1:ℝ) ≤ a m := by
    have := (p m).2; rw [ea] at this; exact_mod_cast this
  have oa := (count_o ne h.right).comp_tendsto Ta
  have ob := (count_o ne h.left).comp_tendsto ((tendsto_add_atTop_nat 1).comp Tb)
  have oc : (fun _ : ℕ => (d 1 z).toReal-1) =o[atTop] fun m : ℕ => ln m z.1 := by
    refine isLittleO_const_left.2 (.inr ?_)
    refine tendsto_abs_atTop_atTop.comp (tendsto_atTop_mono (fun m => ?_) (tendsto_natCast_atTop_atTop.comp Ta))
    rw [L]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have oa' := oa.trans_isBigO (k := fun m : ℕ => ln m z.1) (IsBigO.of_bound 1 (.of_forall fun m => by
    show ‖((a m : ℕ):ℝ)‖ ≤ 1*‖ln m z.1‖
    rw [L,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have ob' := ob.trans_isBigO (k := fun m : ℕ => ln m z.1) (IsBigO.of_bound 1 (.of_forall fun m => by
    show ‖((b m+1 : ℕ):ℝ)‖ ≤ 1*‖ln m z.1‖
    rw [L,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    push_cast; have := Lp m; linarith))
  have s := ((oa'.add ob').add oc).tendsto_div_nhds_zero.add_const (d 1 z).toReal
  rw [zero_add] at s
  refine s.congr fun m => ?_
  have c := (cell_count (ea m) (eb m)).resolve_right fun q => by
    have := Lp m; rw [q] at this; norm_num at this
  have c' : (Mc m z : ℝ)+1 = cn 1 (Sw ⊤ z) (a m)+cn (-1) (Sw ⊤ z) (b m+1) := by exact_mod_cast c
  have l0 : (a m : ℝ)+b m ≠ 0 := by have := Lp m; positivity
  rw [L]
  show (((cn 1 (Sw ⊤ z) (a m) : ℝ)-(d 1 z).toReal*(a m : ℕ))+((cn (-1) (Sw ⊤ z) (b m+1) : ℝ)-(d 1 z).toReal*((b m+1 : ℕ):ℝ))+
    ((d 1 z).toReal-1))/((a m : ℝ)+b m)+(d 1 z).toReal = _
  rw [div_add' _ _ _ l0]
  congr 1
  push_cast
  linarith

/-- **Theorem 1(c)**, first sentence. -/
theorem theorem_one_c : ∀ᵐ w ∂Q, Tendsto (fun h : ℕ => (Mc h (pt w) : ℝ)/ln h w.1) atTop (𝓝 (d 1 (pt w)).toReal) := by
  filter_upwards [theorem_one_a,ok_ae,ae_row (ae_exhaust nu_mem)] with w a b c
  exact cell_lim (z := pt w) b.1 c a
/-- The same for row ν and a fair independent column. -/
theorem theorem_one_c_fair :
    ∀ᵐ z ∂(nu.prod fm), Tendsto (fun h : ℕ => (Mc h z : ℝ)/ln h z.1) atTop (𝓝 (d 1 z).toReal) := by
  filter_upwards [theorem_one_a_fair,Measure.quasiMeasurePreserving_fst.ae (ae_Xs nu_mem),
    Measure.quasiMeasurePreserving_fst.ae (ae_exhaust nu_mem)] with z a b c
  exact cell_lim b c a

theorem kac_pos {μ : Measure Z} [IsFiniteMeasure μ] (h : Lw μ) (σ : ℤ) :
    ∫⁻ z, d σ z*(Ga σ ⊤ z : ℝ≥0∞) ∂μ.restrict {z | 0 < d σ z} = μ {z | 0 < d σ z} := by
  have U : {z | 0 < d σ z} = ⋃ n : ℕ, Ev σ (n:ℝ≥0∞)⁻¹ := by
    ext z
    simp only [mem_iUnion,Ev,Set.mem_ofPred_eq]
    constructor
    · intro p
      obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt p.ne'
      exact ⟨n,hn.le⟩
    · rintro ⟨n,hn⟩
      exact lt_of_lt_of_le (by simp) hn
  have M : Monotone fun n : ℕ => Ev σ (n:ℝ≥0∞)⁻¹ := fun m n hmn z hz =>
    (ENNReal.inv_le_inv.2 (by exact_mod_cast hmn)).trans (show (m:ℝ≥0∞)⁻¹ ≤ d σ z from hz)
  rw [U,setLIntegral_iUnion_of_directed _ M.directed_le,M.directed_le.measure_iUnion]
  exact iSup_congr fun n => kac_eq h σ (by simp)

/-- **Theorem 1(c)**, second sentence: E_Q[d·τ] = 1, where τ = `Ga 1 ⊤` is the distance to the next copy on the
right. -/
theorem theorem_one_kac (h : ∀ᵐ w ∂Q, 0 < d 1 (pt w)) :
    ∫⁻ w, d 1 (pt w)*(Ga 1 ⊤ (pt w) : ℝ≥0∞) ∂Q = 1 := by
  have m : MeasurableSet {z : Z | 0 < d 1 z} := measurableSet_lt measurable_const (measurable_d 1)
  have h' : ∀ᵐ z ∂Q.map pt, z ∈ {z : Z | 0 < d 1 z} := (ae_map_iff Uq.measurable_pt.aemeasurable m).2 h
  have k := kac_pos lw_Q 1
  rw [Measure.restrict_eq_self_of_ae_mem h',(prob_compl_eq_zero_iff m).1 (mem_ae_iff.1 h')] at k
  have e : ∫⁻ z, d 1 z*(Ga 1 ⊤ z : ℝ≥0∞) ∂Q.map pt = ∫⁻ w, d 1 (pt w)*(Ga 1 ⊤ (pt w) : ℝ≥0∞) ∂Q :=
    lintegral_map ((measurable_d 1).mul (measurable_GE 1 ⊤)) Uq.measurable_pt
  exact e.symm.trans k

end Kol.Hd
