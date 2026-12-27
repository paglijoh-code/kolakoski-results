import DkWalk

/-! dekking-law, Theorem 4.1(b): the fork walk as a probability measure on one-sided sequences, and its
mutual singularity with Dekking's law. -/
namespace Kol.Dk
open Kol.CX Kol.FG Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
variable {u v w : List Bool} {z : Bool} {h n : ℕ} {x : ℕ → Bool}

/-! ### One-sided cylinders -/
/-- The prefix of length n. -/
def pw (x : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => x i
lemma pw_length (x : ℕ → Bool) (n : ℕ) : (pw x n).length = n := by simp [pw]
lemma pw_succ (x : ℕ → Bool) (n : ℕ) : pw x (n+1) = pw x n ++ [x n] := by
  rw [pw,List.ofFn_succ_last]; rfl
lemma pw_pre (x : ℕ → Bool) {i j : ℕ} (hij : i ≤ j) : pw x i <+: pw x j := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih => rw [pw_succ]; exact ih.trans (List.prefix_append _ _)

/-- The one-sided cylinder of w. -/
def Cy (w : List Bool) : Set (ℕ → Bool) := {x | pw x w.length = w}
lemma measurable_pw (n : ℕ) : Measurable[_,⊤] fun x : ℕ → Bool => pw x n := by
  have a : Measurable fun x : ℕ → Bool => (fun i : Fin n => x i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  exact @Measurable.comp _ _ _ _ _ ⊤ (fun f : Fin n → Bool => List.ofFn f) _
    (@Measurable.of_discrete _ _ _ ⊤ _ _) a
lemma meas_pw (n : ℕ) (P : List Bool → Prop) : MeasurableSet {x : ℕ → Bool | P (pw x n)} :=
  measurable_pw n (t := {w | P w}) trivial
lemma meas_Cy (w : List Bool) : MeasurableSet (Cy w) := meas_pw w.length (· = w)

lemma mem_Cy_iff (hn : w.length ≤ n) : x ∈ Cy w ↔ w <+: pw x n := by
  constructor
  · intro h; rw [← (h : pw x w.length = w)]; exact pw_pre x hn
  · intro h
    refine (List.prefix_or_prefix_of_prefix (pw_pre x hn) h).elim (fun a => ?_) fun a => ?_
    · exact a.eq_of_length (pw_length _ _)
    · exact (a.eq_of_length (pw_length _ _).symm).symm

lemma Cy_sub (h : u <+: v) : Cy v ⊆ Cy u := fun x hx => by
  refine (mem_Cy_iff h.length_le).2 ?_
  rw [(hx : pw x v.length = v)]; exact h
lemma Cy_disj (h : ¬ u <+: v) (g : ¬ v <+: u) : Disjoint (Cy u) (Cy v) := by
  refine Set.disjoint_left.2 fun x a b => ?_
  have a' := (mem_Cy_iff (le_max_left u.length v.length)).1 a
  have b' := (mem_Cy_iff (le_max_right u.length v.length)).1 b
  exact (List.prefix_or_prefix_of_prefix a' b').elim h g

/-- Dekking's law, seen from the site 0 to the right. -/
noncomputable def mu1 : Measure (ℕ → Bool) := nu.map fun x n => x n
lemma meas_right : Measurable fun (x : ℤ → Bool) (n : ℕ) => x n :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _
instance : IsProbabilityMeasure mu1 := by unfold mu1; infer_instance
theorem mu1_Cy (w : List Bool) : mu1.real (Cy w) = m w := by
  rw [mu1,map_measureReal_apply meas_right (meas_Cy w)]
  unfold m; congr 1; ext x
  simp only [Cy,cyl,pw,TT.wd,mem_preimage,Set.mem_ofPred_eq,zero_add]

/-! ### The coins -/
noncomputable def coin : Measure Bool := (2⁻¹:ℝ≥0∞) • (Measure.dirac true+Measure.dirac false)
lemma coin_z (z : Bool) : coin {z} = 2⁻¹ := by cases z <;> simp [coin]
instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin,smul_apply,add_apply,measure_univ,smul_eq_mul]
  rw [one_add_one_eq_two,ENNReal.inv_mul_cancel (by simp) (by simp)]⟩
lemma coin_not : coin.map (!·) = coin := by
  refine Measure.ext_of_singleton fun z => ?_
  rw [Measure.map_apply .of_discrete (measurableSet_singleton z),coin_z]
  rw [show (fun x : Bool => !x) ⁻¹' {z} = {!z} by ext x; cases x <;> cases z <;> simp,coin_z]
noncomputable def coins : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin
instance : IsProbabilityMeasure coins := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- Turn the coin n over. -/
def flip (n : ℕ) (o : ℕ → Bool) : ℕ → Bool := fun i => if i = n then !o i else o i
lemma mp_flip (n : ℕ) : MeasurePreserving (flip n) coins coins := by
  have mf : ∀ i : ℕ, Measurable (fun b : Bool => if i = n then !b else b) := fun i => .of_discrete
  refine ⟨measurable_pi_iff.2 fun i => (mf i).comp (measurable_pi_apply i),?_⟩
  have := Measure.infinitePi_map_pi (μ := fun _ : ℕ => coin) mf
  refine this.trans ?_
  unfold coins
  congr 1; funext i
  by_cases e : i = n
  · simp only [e,ite_true]; exact coin_not
  · simp only [e,ite_false]; exact Measure.map_id'

open Classical in
/-- One step: the coin decides, unless its letter is forbidden. -/
noncomputable def step (w : List Bool) (c : Bool) : Bool := if DB.Smooth (w ++ [c]) then c else !c
/-- The walk. -/
noncomputable def walk (o : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => walk o n ++ [step (walk o n) (o n)]
noncomputable def pt (o : ℕ → Bool) (n : ℕ) : Bool := step (walk o n) (o n)

lemma pw_pt (o : ℕ → Bool) (n : ℕ) : pw (pt o) n = walk o n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw_succ,ih]; rfl
lemma walk_length (o : ℕ → Bool) (n : ℕ) : (walk o n).length = n := by rw [← pw_pt,pw_length]

lemma step_smooth (hw : DB.Smooth w) (c : Bool) : DB.Smooth (w ++ [step w c]) := by
  classical
  rw [step]
  split_ifs with g
  · exact g
  · obtain ⟨y,hy⟩ := smooth_ext hw
    rcases Bool.eq_or_eq_not y c with e | e
    · exact absurd (e ▸ hy) g
    · exact e ▸ hy
lemma walk_smooth (o : ℕ → Bool) (n : ℕ) : DB.Smooth (walk o n) := by
  induction n with
  | zero => exact DB.smooth_prefix (List.nil_prefix (l := [true])) (R_nil true)
  | succ n ih => exact step_smooth ih _

lemma walk_flip (o : ℕ → Bool) {k n : ℕ} (hk : k ≤ n) : walk (flip n o) k = walk o k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : flip n o k = o k := by unfold flip; rw [ite_eq_right (by omega)]
    rw [walk,walk,ih (by omega),e]

lemma meas_coord (n : ℕ) (s : Set Bool) : MeasurableSet {o : ℕ → Bool | o n ∈ s} :=
  (measurable_pi_apply (X := fun _ : ℕ => Bool) n) (MeasurableSet.of_discrete (s := s))

lemma meas_walk (n : ℕ) : ∀ w, MeasurableSet {o | walk o n = w} := by
  induction n with
  | zero => intro w; exact MeasurableSet.const ([] = w)
  | succ n ih =>
    intro w
    have e : {o : ℕ → Bool | walk o (n+1) = w} =
        ⋃ v : List Bool, {o | walk o n = v} ∩ {o | v ++ [step v (o n)] = w} := by
      ext o; simp [walk]
    rw [e]
    refine MeasurableSet.iUnion fun v => (ih v).inter ?_
    exact meas_coord n {c | v ++ [step v c] = w}

lemma measurable_pt : Measurable pt := measurable_pi_iff.2 fun n => measurable_to_bool (by
  have e : (fun o => pt o n) ⁻¹' {true} =
      ⋃ v : List Bool, {o | walk o n = v} ∩ {o | step v (o n) = true} := by
    ext o; simp [pt]
  rw [e]
  refine MeasurableSet.iUnion fun v => (meas_walk n v).inter ?_
  exact meas_coord n {c | step v c = true})

/-- The fork walk, a probability measure on one-sided sequences. -/
noncomputable def lam : Measure (ℕ → Bool) := coins.map pt
instance : IsProbabilityMeasure lam := by unfold lam; infer_instance

lemma lam_walk (w : List Bool) : lam.real (Cy w) = coins.real {o | walk o w.length = w} := by
  rw [lam,map_measureReal_apply measurable_pt (meas_Cy w)]
  congr 1; ext o
  change pw (pt o) w.length = w ↔ _
  rw [pw_pt]; rfl

lemma half (n : ℕ) (w : List Bool) (z : Bool) :
    coins.real ({o | walk o n = w} ∩ {o | o n = z}) = coins.real {o | walk o n = w}/2 := by
  have mz (z : Bool) : MeasurableSet {o : ℕ → Bool | o n = z} :=
    meas_coord n {z}
  have e : coins.real ({o | walk o n = w} ∩ {o | o n = !z}) =
      coins.real ({o | walk o n = w} ∩ {o | o n = z}) := by
    rw [← (mp_flip n).measureReal_preimage (((meas_walk n w).inter (mz z)).nullMeasurableSet)]
    congr 1; ext o
    simp only [mem_inter_iff,mem_preimage,Set.mem_ofPred_eq,walk_flip o le_rfl]
    have : flip n o n = !o n := by simp [flip]
    rw [this]
    cases o n <;> cases z <;> simp
  have s := measureReal_inter_add_sdiff (μ := coins) (s := {o | walk o n = w}) (mz z)
    (measure_ne_top _ _)
  have d : {o | walk o n = w} \ {o : ℕ → Bool | o n = z} = {o | walk o n = w} ∩ {o | o n = !z} := by
    ext o; simp only [Set.mem_sdiff,mem_inter_iff,Set.mem_ofPred_eq]
    cases o n <;> cases z <;> simp
  rw [d,e] at s; linarith

/-- The cylinders of the fork walk have the masses of Theorem 4.1. -/
theorem lam_Cy (w : List Bool) : lam.real (Cy w) = l w := by
  classical
  induction w using List.reverseRecOn with
  | nil => rw [l_nil,lam_walk]; simp [walk]
  | append_singleton w z ih =>
    rw [lam_walk] at ih ⊢
    rw [List.length_append,List.length_singleton]
    by_cases g : DB.Smooth (w ++ [z])
    swap
    · rw [l_null g]
      have : {o : ℕ → Bool | walk o (w.length+1) = w ++ [z]} = ∅ := by
        refine eq_empty_of_forall_notMem fun o ho => g ?_
        rw [← (ho : _ = _)]; exact walk_smooth o _
      rw [this,measureReal_empty]
    have e : {o : ℕ → Bool | walk o (w.length+1) = w ++ [z]} =
        {o | walk o w.length = w} ∩ {o | step w (o w.length) = z} := by
      ext o
      simp only [mem_inter_iff,Set.mem_ofPred_eq,walk]
      constructor
      · intro k
        obtain ⟨a,b⟩ := List.append_inj' k rfl
        rw [a] at b
        exact ⟨a,by simpa using b⟩
      · rintro ⟨a,b⟩; rw [a,b]
    rw [e]
    by_cases r : R w
    · rw [l_fork r,← ih,← half _ w z]
      congr 2; ext o
      change step w _ = z ↔ _ = z
      rw [step,ite_eq_left (r _)]
    · rw [l_forced r g,← ih]
      congr 1
      refine inter_eq_left.2 fun o _ => ?_
      change step w _ = z
      rw [step]
      rcases Bool.eq_or_eq_not (o w.length) z with a | a
      · rw [a,ite_eq_left g]
      · rw [a,ite_eq_right (other r g),Bool.not_not]

/-! ### Singularity -/
lemma Sf_disj (h : ℕ) (T : Finset (List Bool)) (hT : T ⊆ Sf h) :
    (T : Set (List Bool)).PairwiseDisjoint Cy := fun _ hu _ hv ne =>
  Cy_disj (fun p => ne (Sh_anti (mem_Sf.1 (hT hu)) (mem_Sf.1 (hT hv)) p))
    fun p => ne (Sh_anti (mem_Sf.1 (hT hv)) (mem_Sf.1 (hT hu)) p).symm

lemma mu1_union (h : ℕ) (T : Finset (List Bool)) (hT : T ⊆ Sf h) :
    mu1.real (⋃ w ∈ T, Cy w) = ∑ w ∈ T, m w := by
  rw [measureReal_biUnion_finset (Sf_disj h T hT) fun w _ => meas_Cy w]
  exact Finset.sum_congr rfl fun w _ => mu1_Cy w
lemma lam_union (h : ℕ) (T : Finset (List Bool)) (hT : T ⊆ Sf h) :
    lam.real (⋃ w ∈ T, Cy w) = ∑ w ∈ T, l w := by
  rw [measureReal_biUnion_finset (Sf_disj h T hT) fun w _ => meas_Cy w]
  exact Finset.sum_congr rfl fun w _ => lam_Cy w

lemma sum_l (h : ℕ) : ∑ w ∈ Sf h, l w = 1 := by
  induction h with
  | zero =>
    have q (z : Bool) : l [z] = 1/2 := by
      have := (cel_mass z []).2
      simpa [cel] using this
    rw [Sf,Finset.sum_pair (by simp),q,q]; norm_num
  | succ h ih =>
    rw [sum_Sf,← ih]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [ch_l (mem_Sf.1 hw)]
    rw [← Finset.mul_sum,Fin.sum_univ_three]
    simp [ql]; norm_num

lemma sum_m (h : ℕ) : ∑ w ∈ Sf h, m w = 1 := by
  rw [Finset.sum_congr rfl fun w hw => Sh_mass (mem_Sf.1 hw),Finset.sum_const,card_Sf,nsmul_eq_mul,mM]
  push_cast; field_simp

lemma rh_bounds : 98559/100000 < rh ∧ rh < 9856/10000 := by
  have a : √6 < 2.4494898 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have a' : 2.4494897 < √6 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have b : √3 < 1.7320509 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have b' : 1.7320508 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have e : 1/√6 = √6/6 := by
    rw [div_eq_div_iff (by positivity) (by norm_num),Real.mul_self_sqrt (by norm_num),one_mul]
  have f : 1/√3 = √3/3 := by
    rw [div_eq_div_iff (by positivity) (by norm_num),Real.mul_self_sqrt (by norm_num),one_mul]
  rw [rh,e,f]; constructor <;> linarith
lemma rh_pos : 0 < rh := by linarith [rh_bounds.1]
lemma rh_lt : rh < 1 := by linarith [rh_bounds.2]

open Classical in
/-- The points whose word in S_h is heavier for the fork walk. -/
noncomputable def heavy (h : ℕ) : Finset (List Bool) := (Sf h).filter fun w => m w < l w

lemma heavy_m (h : ℕ) : mu1.real (⋃ w ∈ heavy h, Cy w) ≤ rh^h := by
  classical
  rw [mu1_union h (heavy h) (Finset.filter_subset _ _),← hellinger]
  refine (Finset.sum_le_sum (g := fun w => √(m w*l w)) fun w hw => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Real.sqrt_nonneg _)
  have := (Finset.mem_filter.1 hw).2
  exact Real.le_sqrt_of_sq_le (by nlinarith [m_nonneg w])

lemma heavy_l (h : ℕ) : lam.real (⋃ w ∈ heavy h, Cy w)ᶜ ≤ rh^h := by
  classical
  have M : MeasurableSet (⋃ w ∈ heavy h, Cy w) := Finset.measurableSet_biUnion _ fun w _ => meas_Cy w
  rw [measureReal_compl M,probReal_univ,lam_union h (heavy h) (Finset.filter_subset _ _),← sum_l h,
    ← Finset.sum_filter_add_sum_filter_not (Sf h) (fun w => m w < l w) l]
  change _+_-∑ w ∈ (Sf h).filter _, l w ≤ _
  rw [add_sub_cancel_left,← hellinger]
  refine (Finset.sum_le_sum (g := fun w => √(m w*l w)) fun w hw => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Real.sqrt_nonneg _)
  have := not_lt.1 (Finset.mem_filter.1 hw).2
  exact Real.le_sqrt_of_sq_le (by nlinarith [l_nonneg w])

lemma limsup_null {P : Measure (ℕ → Bool)} [IsFiniteMeasure P] {A : ℕ → Set (ℕ → Bool)}
    (h : ∀ n, P.real (A n) ≤ rh^n) : P (limsup A atTop) = 0 := by
  refine measure_limsup_atTop_eq_zero ?_
  have s : Summable fun n => P.real (A n) :=
    .of_nonneg_of_le (fun _ => measureReal_nonneg) h (summable_geometric_of_lt_one rh_pos.le rh_lt)
  have := s.tsum_ofReal_ne_top
  refine ne_of_eq_of_ne (tsum_congr fun n => ?_) this
  exact (ofReal_measureReal (measure_ne_top _ _)).symm

/-- **Theorem 4.1(b)**: Dekking's law and the fork walk are mutually singular. -/
theorem singular : mu1 ⟂ₘ lam := by
  have M (h : ℕ) : MeasurableSet (⋃ w ∈ heavy h, Cy w) :=
    Finset.measurableSet_biUnion _ fun w _ => meas_Cy w
  refine ⟨limsup (fun h => ⋃ w ∈ heavy h, Cy w) atTop,.measurableSet_limsup M,limsup_null heavy_m,?_⟩
  refine measure_mono_null (t := limsup (fun h => (⋃ w ∈ heavy h, Cy w)ᶜ) atTop) (fun x hx => ?_)
    (limsup_null heavy_l)
  rw [mem_compl_iff,mem_limsup_iff_frequently_mem,not_frequently] at hx
  exact mem_limsup_iff_frequently_mem.2 hx.frequently

end Kol.Dk
#print axioms Kol.Dk.lam_Cy
#print axioms Kol.Dk.mu1_Cy
#print axioms Kol.Dk.singular
