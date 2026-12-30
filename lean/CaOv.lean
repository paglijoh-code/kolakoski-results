import CaFour

/-! structure/cut-averages, §1.3 and §6: the overlap of two laws, conditional laws, and the
stopping argument that turns a lower bound for all overlaps into bounded relative entropies. -/
namespace Kol.Ca
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl gi cp Agr nm fm LL SS Sg Sg_congr Sg_mono Sg_add Sg_mul Sg_const Sg_snoc)
open Real (log)
open scoped NNReal

/-- ov(α,β) = 1-sup_E |α(E)-β(E)|. -/
noncomputable def ov (α β : Measure R) : ℝ :=
  1-⨆ E : {E : Set R // MeasurableSet E}, |α.real E-β.real E|

lemma part_sum' (μ : Measure R) [IsFiniteMeasure μ] {A : Set R} (hA : MeasurableSet A) (m : ℕ) :
    Sg m (fun w => μ.real (cy w ∩ A)) = μ.real A := by
  rw [Sg_mass (p := fun w => μ.real (cy w ∩ A)) (fun w => ?_),cy_nil,univ_inter]
  have h1 : cy (w++[true]) ∩ A ⊆ cy (w++[true]) := inter_subset_left
  have h2 : cy (w++[false]) ∩ A ⊆ cy (w++[false]) := inter_subset_left
  have h := measureReal_union (μ := μ) ((cy_disj w).mono h1 h2) ((cy_meas _).inter hA)
  rw [← union_inter_distrib_right,← cy_split] at h
  exact h.symm
lemma tot (μ : Measure R) [IsProbabilityMeasure μ] (n : ℕ) : Sg n (fun w => μ.real (cy w)) = 1 := by
  rw [Sg_mass (cy_add μ),cy_nil,probReal_univ]
open Classical in
lemma level (μ : Measure R) [IsFiniteMeasure μ] (p : List Bool → Prop) (n : ℕ) :
    μ.real {x | p (ρ n x)} = Sg n fun w => if p w then μ.real (cy w) else 0 := by
  rw [← part_sum' μ (pre_meas p n) n]
  refine Sg_congr fun w hw => ?_
  split_ifs with h
  · congr 1; ext x
    refine ⟨fun k => k.1,fun k => ⟨k,?_⟩⟩
    have : ρ w.length x = w := k
    rw [hw] at this
    change p (ρ n x); rwa [this]
  · have : cy w ∩ {x | p (ρ n x)} = ∅ := by
      ext x
      refine ⟨fun ⟨k,l⟩ => h ?_,fun k => k.elim⟩
      have : ρ w.length x = w := k
      rw [hw] at this
      change p (ρ n x) at l; rwa [this] at l
    rw [this,measureReal_empty]

section
variable (α β : Measure R) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
lemma diff_le (E : Set R) : |α.real E-β.real E| ≤ 1 := by
  have a1 := measureReal_nonneg (μ := α) (s := E)
  have a2 := measureReal_nonneg (μ := β) (s := E)
  have a3 := measureReal_le_one (μ := α) (s := E)
  have a4 := measureReal_le_one (μ := β) (s := E)
  rw [abs_le]; constructor <;> linarith
open Classical in
/-- The overlap is at most the common mass on the strings of length n. -/
theorem ov_le (n : ℕ) : ov α β ≤ Sg n fun w => min (α.real (cy w)) (β.real (cy w)) := by
  set E : Set R := {x | (fun w => β.real (cy w) < α.real (cy w)) (ρ n x)} with hE
  have b : |α.real E-β.real E| ≤ ⨆ E : {E : Set R // MeasurableSet E}, |α.real E-β.real E| :=
    le_ciSup (f := fun E : {E : Set R // MeasurableSet E} => |α.real E-β.real E|)
      ⟨1,by rintro _ ⟨E,rfl⟩; exact diff_le α β E⟩ ⟨E,pre_meas (fun w => β.real (cy w) < α.real (cy w)) n⟩
  have e : α.real E+Sg n (fun w => min (α.real (cy w)) (β.real (cy w))) = β.real E+1 := by
    rw [← tot α n,hE,level α fun w => β.real (cy w) < α.real (cy w),
      level β fun w => β.real (cy w) < α.real (cy w),← Sg_add,← Sg_add]
    refine Sg_congr fun w _ => ?_
    split_ifs with h
    · rw [min_eq_right h.le,add_comm]
    · rw [min_eq_left (not_lt.1 h)]
  have := le_abs_self (α.real E-β.real E)
  rw [ov]; linarith
open Classical in
lemma one_side {c : ℝ} (h : ∀ n, c ≤ Sg n fun w => min (α.real (cy w)) (β.real (cy w)))
    (E : Set R) : α.real E-β.real E ≤ 1-c := by
  have lev (p : List Bool → Prop) (n : ℕ) : α.real {x | p (ρ n x)}-β.real {x | p (ρ n x)} ≤ 1-c := by
    have k : α.real {x | p (ρ n x)}+Sg n (fun w => min (α.real (cy w)) (β.real (cy w))) ≤
        β.real {x | p (ρ n x)}+1 := by
      rw [← tot α n,level α p,level β p,← Sg_add,← Sg_add]
      refine Sg_mono fun w _ => ?_
      have := min_le_left (α.real (cy w)) (β.real (cy w))
      have := min_le_right (α.real (cy w)) (β.real (cy w))
      split_ifs <;> linarith
    linarith [h n]
  have op {U : Set R} (hU : IsOpen U) : α.real U-β.real U ≤ 1-c := by
    obtain ⟨V,h1,h2,rfl⟩ := DZ.Ray.open_exhaust hU
    have t (μ : Measure R) [IsFiniteMeasure μ] :
        Tendsto (fun m => μ.real (V m)) atTop (𝓝 (μ.real (⋃ m, V m))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop h2)
    refine le_of_tendsto' ((t α).sub (t β)) fun m => ?_
    have : V m = {x | (fun w => ∃ y ∈ V m, ρ m y = w) (ρ m x)} := by
      ext x
      refine ⟨fun k => ⟨x,k,rfl⟩,fun ⟨y,k,e⟩ => ?_⟩
      exact (DZ.Ray.mem_Fil.1 (h1 m) y x (pre_agr.1 e)).1 k
    rw [this]; exact lev (fun w => ∃ y ∈ V m, ρ m y = w) m
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨U,h1,h2,h3⟩ := E.exists_isOpen_lt_add (μ := β) (measure_ne_top _ _)
    (ε := ENNReal.ofReal ε) (by simpa using hε)
  have a := op h2
  have b := measureReal_mono (μ := α) h1
  have d : β.real U ≤ β.real E+ε := by
    have := ENNReal.toReal_mono (by finiteness) h3.le
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at this
  linarith
/-- A lower bound for the common mass on all lengths is one for the overlap. -/
theorem le_ov {c : ℝ} (h : ∀ n, c ≤ Sg n fun w => min (α.real (cy w)) (β.real (cy w))) :
    c ≤ ov α β := by
  have : Nonempty {E : Set R // MeasurableSet E} := ⟨⟨∅,MeasurableSet.empty⟩⟩
  have : ⨆ E : {E : Set R // MeasurableSet E}, |α.real E-β.real E| ≤ 1-c := by
    refine ciSup_le fun E => abs_le'.2 ⟨one_side α β h E,?_⟩
    rw [neg_sub]
    exact one_side β α (fun n => (h n).trans_eq (Sg_congr fun w _ => min_comm _ _)) E
  rw [ov]; linarith
end

/-! ### Conditional laws -/

/-- μ^w(E) = μ(wE)/μ[w] (`cnd_real`). -/
noncomputable def cnd (μ : Measure R) (w : List Bool) : Measure R :=
  (μ.real (cy w))⁻¹.toNNReal • (μ.restrict (cy w)).map tl^[w.length]
lemma meas_iter (n : ℕ) : Measurable (tl^[n]) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp meas_tl
lemma cnd_real (μ : Measure R) [IsFiniteMeasure μ] (w : List Bool) {E : Set R}
    (hE : MeasurableSet E) :
    (cnd μ w).real E = μ.real (cy w ∩ tl^[w.length] ⁻¹' E)/μ.real (cy w) := by
  rw [cnd,measureReal_nnreal_smul_apply,real_map (meas_iter _) hE,
    measureReal_restrict_apply (meas_iter _ hE),Real.coe_toNNReal _ (inv_nonneg.2 measureReal_nonneg),
    inter_comm,inv_mul_eq_div]
lemma cy_app (w v : List Bool) : cy w ∩ tl^[w.length] ⁻¹' cy v = cy (w++v) := by
  induction w with
  | nil => rw [cy_nil,univ_inter]; rfl
  | cons i u ih =>
    ext x
    have h1 (z : List Bool) : x ∈ cy (i::z) ↔ x 0 = i ∧ tl x ∈ cy z := by
      simp only [cy,mem_ofPred_eq,length_cons]
      rw [DZ.Ray.pre_cons,List.cons.injEq]
    rw [Set.mem_inter_iff,h1,List.cons_append,h1,← ih,Set.mem_inter_iff,and_assoc]
    rfl
lemma cnd_cy (μ : Measure R) [IsFiniteMeasure μ] (w v : List Bool) :
    (cnd μ w).real (cy v) = μ.real (cy (w++v))/μ.real (cy w) := by
  rw [cnd_real _ _ (cy_meas v),cy_app]
instance cnd_fin (μ : Measure R) [IsFiniteMeasure μ] (w : List Bool) : IsFiniteMeasure (cnd μ w) := by
  unfold cnd; infer_instance
lemma cnd_prob (μ : Measure R) [IsFiniteMeasure μ] {w : List Bool} (h : 0 < μ.real (cy w)) :
    IsProbabilityMeasure (cnd μ w) := by
  refine ⟨?_⟩
  have := cnd_cy μ w []
  rw [cy_nil,append_nil,div_self h.ne'] at this
  rw [← ENNReal.toReal_eq_one_iff]; exact this

/-! ### Bounded relative entropy -/

section
variable (P Q : Measure R) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  (hP : ∀ w, 0 < P.real (cy w)) (hQ : ∀ w, 0 < Q.real (cy w))
/-- The relative entropy of P to Q on n letters. -/
noncomputable def KL (P Q : Measure R) (n : ℕ) : ℝ := Sg n fun w => ll (P.real (cy w)) (Q.real (cy w))
include hP hQ
/-- Bounded relative entropies give P ≪ Q. -/
theorem KL_ac {K : ℝ} (hK : ∀ n, KL P Q n ≤ K) : P ≪ Q := by
  replace hK : ∀ n, KL P Q n ≤ |K|+1 := fun n => (hK n).trans (by linarith [le_abs_self K])
  have K0 : 0 < |K|+1 := by positivity
  generalize |K|+1 = K at hK K0
  rw [ac_iff,null_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  obtain ⟨T,hT⟩ := exists_nat_ge (Real.exp (K/ε+1))
  have T0 : (0:ℝ) < T := (Real.exp_pos _).trans_le hT
  have lT : K/ε+1 ≤ log T := (Real.le_log_iff_exp_le T0).2 hT
  set bad : List Bool → Prop := fun w => T*Q.real (cy w) < P.real (cy w) with hb
  have st (N : ℕ) : K/ε*P.real (hit bad [] N) ≤ K := by
    have := stop P Q (bad := bad) (a := K/ε) (b := 0)
      (c := fun w => ll (P.real (cy w)) (Q.real (cy w))-P.real (cy w)+Q.real (cy w))
      (fun w => ?_) (fun w h => ?_) (fun w _ => ?_) N []
    · simp only [List.nil_append] at this
      have e : (fun w => ll (P.real (cy w)) (Q.real (cy w))-P.real (cy w)+Q.real (cy w)) =
          fun w => ll (P.real (cy w)) (Q.real (cy w))+((-1)*P.real (cy w)+Q.real (cy w)) := by
        funext w; ring
      rw [e,Sg_add,Sg_add,Sg_mul,tot,tot] at this
      have k := hK N
      rw [KL] at k; linarith
    · have := log_sum (hP (w++[true])) (hP (w++[false])) (hQ (w++[true])) (hQ (w++[false]))
      rw [cy_add P,cy_add Q] at this
      linarith [cy_add P w,cy_add Q w]
    · have p := hP w
      have q := hQ w
      have l : log T ≤ log (P.real (cy w)/Q.real (cy w)) :=
        Real.log_le_log T0 ((le_div_iff₀ q).2 h.le)
      have := mul_le_mul_of_nonneg_left (lT.trans l) p.le
      rw [zero_mul,ll]; linarith
    · linarith [ll_ge (hP w) (hQ w)]
  have lim := le_of_tendsto' ((hit_lim P (bad := bad) []).const_mul (K/ε)) st
  have sub : P.real (Big P Q) ≤ P.real (Hit bad []) := by
    rw [Big_eq]; exact measureReal_mono (iInter_subset _ T)
  have : K/ε*P.real (Hit bad []) ≤ K/ε*ε := by rwa [div_mul_cancel₀ _ hε.ne']
  have := le_of_mul_le_mul_left this (by positivity)
  linarith

variable {c : ℝ} (hc : 0 < c)
  (hs : ∀ w j, P.real (cy (w++[j]))*Q.real (cy w) ≤ 2*(P.real (cy w)*Q.real (cy (w++[j]))))
  (hov : ∀ w n, c ≤ Sg n fun v =>
    min (P.real (cy (w++v))/P.real (cy w)) (Q.real (cy (w++v))/Q.real (cy w)))
/-- The quotient has grown by the factor 2/c since the string w. -/
def Up (P Q : Measure R) (c : ℝ) (w u : List Bool) : Prop :=
  2/c*(P.real (cy w)*Q.real (cy u)) ≤ P.real (cy u)*Q.real (cy w)
include hc hov
/-- Such growth has probability at most 1-c/2. -/
lemma Up_le (w : List Bool) (N : ℕ) :
    P.real (hit (Up P Q c w) w N) ≤ (1-c/2)*P.real (cy w) := by
  have p := hP w
  have q := hQ w
  have a := stop P Q (bad := Up P Q c w) (a := -Q.real (cy w)) (b := 2/c*P.real (cy w))
    (c := fun _ => 0) (fun _ => by simp) (fun u h => by rw [Up] at h; linarith) (fun _ _ => le_rfl) N w
  rw [Sg_const,mul_zero] at a
  have b := stop P Q (bad := Up P Q c w) (a := 1/P.real (cy w)) (b := -(1/Q.real (cy w)))
    (c := fun u => max (P.real (cy u)/P.real (cy w)-Q.real (cy u)/Q.real (cy w)) 0)
    (fun u => by
      refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
      rw [← cy_add P u,← cy_add Q u,add_div,add_div]
      have := le_max_left (P.real (cy (u++[true]))/P.real (cy w)-Q.real (cy (u++[true]))/Q.real (cy w)) 0
      have := le_max_left (P.real (cy (u++[false]))/P.real (cy w)-Q.real (cy (u++[false]))/Q.real (cy w)) 0
      linarith)
    (fun u _ => le_trans (le_of_eq (by ring)) (le_max_left _ _)) (fun _ _ => le_max_right _ _) N w
  have e : Sg N (fun v => max (P.real (cy (w++v))/P.real (cy w)-Q.real (cy (w++v))/Q.real (cy w)) 0)+
      Sg N (fun v => min (P.real (cy (w++v))/P.real (cy w)) (Q.real (cy (w++v))/Q.real (cy w))) = 1 := by
    have t : Sg N (fun v => 1/P.real (cy w)*P.real (cy (w++v))) = 1 := by
      rw [Sg_mul,Sg_mass (p := fun v => P.real (cy (w++v))) (fun v => by
        rw [← append_assoc,← append_assoc]; exact cy_add P _),append_nil]
      field_simp
    rw [← Sg_add,← t]
    refine Sg_congr fun v _ => ?_
    rw [one_div_mul_eq_div]
    rcases le_total (P.real (cy (w++v))/P.real (cy w)) (Q.real (cy (w++v))/Q.real (cy w)) with h | h
    · rw [min_eq_left h,max_eq_right (by linarith)]; ring
    · rw [min_eq_right h,max_eq_left (by linarith)]; ring
  have o := hov w N
  set X := P.real (hit (Up P Q c w) w N) with hX
  set Y := Q.real (hit (Up P Q c w) w N) with hY
  have x1 : X ≤ P.real (cy w) := measureReal_mono fun x hx => hx.1
  have y1 : Y/Q.real (cy w) ≤ c/2 := by
    rw [div_le_iff₀ q]
    have h1 : 2/c*P.real (cy w)*Y ≤ Q.real (cy w)*P.real (cy w) := by
      have := mul_le_mul_of_nonneg_left x1 q.le; linarith
    have h2 : (2/c*Y)*P.real (cy w) ≤ Q.real (cy w)*P.real (cy w) := by linarith
    have h3 := le_of_mul_le_mul_right h2 p
    have : Y = c/2*(2/c*Y) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have z : X/P.real (cy w) ≤ 1-c/2 := by
    have e1 : 1/P.real (cy w)*X = X/P.real (cy w) := by ring
    have e2 : -(1/Q.real (cy w))*Y = -(Y/Q.real (cy w)) := by ring
    rw [e1,e2] at b; linarith
  rwa [div_le_iff₀ p] at z
omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] hP hQ hc in
lemma c_le_one [IsProbabilityMeasure P] (h : 0 < P.real (cy ([] : List Bool))) : c ≤ 1 := by
  have := hov [] 0
  simp only [Sg,append_nil,div_self h.ne'] at this
  exact this.trans (min_le_left _ _)
include hs
/-- The stopping argument (6.2): the P-mean of log(P/Q) grows by at most 2 log(4/c)/c. -/
lemma grow (N : ℕ) : ∀ w, Sg N (fun v => P.real (cy (w++v))*
    (log (P.real (cy (w++v))/Q.real (cy (w++v)))-log (P.real (cy w)/Q.real (cy w)))) ≤
      2*log (4/c)/c*P.real (cy w) := by
  have c1 := c_le_one P Q hov (hP [])
  have l1 : 0 < log (4/c) := Real.log_pos (by rw [lt_div_iff₀ hc]; linarith)
  set M := 2*log (4/c)/c with hM
  have M0 : 0 ≤ M := by positivity
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro w
  set X : List Bool → ℝ := fun u => log (P.real (cy u)/Q.real (cy u)) with hX
  have r0 (u) : 0 < P.real (cy u)/Q.real (cy u) := div_pos (hP u) (hQ u)
  have notup {u} (h : ¬Up P Q c w u) : X u-X w ≤ log (2/c) := by
    rw [hX]; beta_reduce
    rw [← Real.log_div (r0 u).ne' (r0 w).ne']
    refine Real.log_le_log (div_pos (r0 u) (r0 w)) ?_
    rw [Up,not_le] at h
    rw [div_div_div_eq,div_le_iff₀ (mul_pos (hQ u) (hP w))]; linarith
  have l2 : log (2/c)+log 2 = log (4/c) := by
    rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
  have stp (u j) : X (u++[j]) ≤ X u+log 2 := by
    rw [hX]; beta_reduce
    rw [← Real.log_mul (r0 u).ne' (by norm_num)]
    refine Real.log_le_log (r0 _) ?_
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (hQ _) (hQ _)]
    linarith [hs u j]
  -- the bound from a string u on, for fewer than N or exactly N further letters
  have main (n : ℕ) : ∀ u, (n ≤ N) → (Up P Q c w u → n < N) → X u-X w ≤ log (4/c) →
      Sg n (fun v => P.real (cy (u++v))*(X (u++v)-X w)) ≤
        log (4/c)*P.real (cy u)+M*P.real (hit (Up P Q c w) u n) := by
    induction n with
    | zero =>
      intro u _ _ h
      simp only [Sg,append_nil]
      have a := mul_le_mul_of_nonneg_left h (hP u).le
      have b : 0 ≤ M*P.real (hit (Up P Q c w) u 0) := mul_nonneg M0 measureReal_nonneg
      linarith
    | succ n jh =>
      intro u hn hu h
      by_cases k : Up P Q c w u
      · rw [hit_bad k]
        have a := ih (n+1) (hu k) u
        have e : (fun v => P.real (cy (u++v))*(X (u++v)-X w)) = fun v =>
            P.real (cy (u++v))*(X (u++v)-X u)+(X u-X w)*P.real (cy (u++v)) := by funext v; ring
        rw [e,Sg_add,Sg_mul,Sg_mass (p := fun v => P.real (cy (u++v))) (fun v => by
          rw [← append_assoc,← append_assoc]; exact cy_add P _),append_nil]
        have b := mul_le_mul_of_nonneg_right h (hP u).le
        linarith
      · rw [hit_add P k,Sg]
        have o := notup k
        have a := jh (u++[true]) (by omega) (fun _ => by omega) (by linarith [stp u true])
        have b := jh (u++[false]) (by omega) (fun _ => by omega) (by linarith [stp u false])
        simp only [append_assoc,List.singleton_append] at a b
        have e := cy_add P u
        rw [← e]; linarith
  have nw : ¬Up P Q c w w := by
    rw [Up,not_le]
    have := mul_pos (hP w) (hQ w)
    have : 1 < 2/c := by rw [lt_div_iff₀ hc]; linarith
    nlinarith
  have a := main N w le_rfl (fun k => absurd k nw) (by rw [sub_self]; exact l1.le)
  have b := mul_le_mul_of_nonneg_left (Up_le P Q hP hQ hc hov w N) M0
  have e : log (4/c)+M*(1-c/2) = M := by rw [hM]; field_simp; ring
  calc _ ≤ _ := a
    _ ≤ log (4/c)*P.real (cy w)+M*((1-c/2)*P.real (cy w)) := by linarith
    _ = (log (4/c)+M*(1-c/2))*P.real (cy w) := by ring
    _ = _ := by rw [e]
/-- **The stopping argument**: a lower bound c for the overlaps of all conditional laws bounds
the relative entropies of P to Q, and P ≪ Q. -/
theorem overlap_bound : (∀ n, KL P Q n ≤ 2*log (4/c)/c) ∧ P ≪ Q := by
  have a (n) : KL P Q n ≤ 2*log (4/c)/c := by
    have := grow P Q hP hQ hc hs hov n []
    simp only [List.nil_append,cy_nil,probReal_univ,div_one,Real.log_one,sub_zero,mul_one] at this
    exact this
  exact ⟨a,KL_ac P Q hP hQ a⟩
end
end Kol.Ca
