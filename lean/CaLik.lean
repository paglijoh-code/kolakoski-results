import CaRay
import CaEnt

/-! structure/cut-averages, Section 3: stopping at bad strings, and the singular part of a law on
rays read from the quotients of its masses on cylinders. -/
namespace Kol.Ca
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl gi cp Sg Sg_congr Sg_mono Sg_add Sg_mul Sg_const Sg_snoc)
open Real (log)

/-! ### Stopping at the first bad prefix -/

lemma pre_meas (p : List Bool → Prop) (n : ℕ) : MeasurableSet {x : R | p (ρ n x)} := by
  have e : {x : R | p (ρ n x)} = ⋃ w ∈ {w : List Bool | p w ∧ w.length = n}, cy w := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,cy,exists_prop]
    refine ⟨fun h => ⟨ρ n x,⟨h,DZ.Ray.length_pre _ _⟩,by rw [DZ.Ray.length_pre]⟩,?_⟩
    rintro ⟨w,⟨h1,rfl⟩,h2⟩; rwa [h2]
  rw [e]
  exact MeasurableSet.biUnion (to_countable _) fun w _ => cy_meas w

/-- The rays in [w] with a bad prefix of length between |w| and |w|+N. -/
def hit (bad : List Bool → Prop) (w : List Bool) (N : ℕ) : Set R :=
  {x | x ∈ cy w ∧ ∃ n, w.length ≤ n ∧ n ≤ w.length+N ∧ bad (ρ n x)}
/-- The rays in [w] with a bad prefix of length at least |w|. -/
def Hit (bad : List Bool → Prop) (w : List Bool) : Set R :=
  {x | x ∈ cy w ∧ ∃ n, w.length ≤ n ∧ bad (ρ n x)}
variable {bad : List Bool → Prop}
lemma hit_meas (w : List Bool) (N : ℕ) : MeasurableSet (hit bad w N) := by
  have e : hit bad w N = cy w ∩ ⋃ n, ⋃ (_ : w.length ≤ n ∧ n ≤ w.length+N), {x | bad (ρ n x)} := by
    ext x; simp only [hit,mem_ofPred_eq,mem_inter_iff,mem_iUnion,exists_prop,and_assoc]
  rw [e]
  exact (cy_meas w).inter (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => pre_meas _ n)
lemma Hit_eq (w : List Bool) : Hit bad w = ⋃ N, hit bad w N := by
  ext x
  simp only [Hit,hit,mem_ofPred_eq,mem_iUnion]
  exact ⟨fun ⟨h,n,h1,h2⟩ => ⟨n,h,n,h1,by omega,h2⟩,fun ⟨_,h,n,h1,_,h2⟩ => ⟨h,n,h1,h2⟩⟩
lemma Hit_meas (w : List Bool) : MeasurableSet (Hit bad w) := by
  rw [Hit_eq]; exact MeasurableSet.iUnion fun N => hit_meas w N
lemma hit_mono (w : List Bool) : Monotone (hit bad w) := fun N M h x ⟨h0,n,h1,h2,h3⟩ =>
  ⟨h0,n,h1,by omega,h3⟩
lemma hit_bad {w : List Bool} (h : bad w) (N : ℕ) : hit bad w N = cy w := by
  ext x
  exact ⟨fun h => h.1,fun hx => ⟨hx,w.length,le_rfl,by omega,by rwa [show ρ w.length x = w from hx]⟩⟩
lemma hit_zero {w : List Bool} (h : ¬bad w) : hit bad w 0 = ∅ := by
  ext x
  refine ⟨fun ⟨hx,n,h1,h2,h3⟩ => h ?_,fun h => h.elim⟩
  obtain rfl : n = w.length := by omega
  rwa [show ρ w.length x = w from hx] at h3
lemma hit_succ {w : List Bool} (h : ¬bad w) (N : ℕ) :
    hit bad w (N+1) = hit bad (w++[true]) N ∪ hit bad (w++[false]) N := by
  ext x
  constructor
  · rintro ⟨hx,n,h1,h2,h3⟩
    have hn : w.length+1 ≤ n := by
      by_contra q
      obtain rfl : n = w.length := by omega
      rw [show ρ w.length x = w from hx] at h3; exact h h3
    rw [cy_split] at hx
    exact hx.imp (fun k => ⟨k,n,by simpa using hn,by simp; omega,h3⟩)
      fun k => ⟨k,n,by simpa using hn,by simp; omega,h3⟩
  · intro hx
    rw [show x ∈ hit bad w (N+1) ↔ _ from Iff.rfl,hit,mem_ofPred_eq,cy_split]
    rcases hx with ⟨k,n,h1,h2,h3⟩ | ⟨k,n,h1,h2,h3⟩ <;> simp at h1 h2
    · exact ⟨Or.inl k,n,by omega,by omega,h3⟩
    · exact ⟨Or.inr k,n,by omega,by omega,h3⟩
lemma cy_add (μ : Measure R) [IsFiniteMeasure μ] (w : List Bool) :
    μ.real (cy (w++[true]))+μ.real (cy (w++[false])) = μ.real (cy w) := by
  conv_rhs => rw [cy_split]
  rw [measureReal_union (cy_disj w) (cy_meas _)]
lemma hit_add (μ : Measure R) [IsFiniteMeasure μ] {w : List Bool} (h : ¬bad w) (N : ℕ) :
    μ.real (hit bad w (N+1)) = μ.real (hit bad (w++[true]) N)+μ.real (hit bad (w++[false]) N) := by
  have h1 : hit bad (w++[true]) N ⊆ cy (w++[true]) := fun _ h => h.1
  have h2 : hit bad (w++[false]) N ⊆ cy (w++[false]) := fun _ h => h.1
  rw [hit_succ h,measureReal_union ((cy_disj w).mono h1 h2) (hit_meas _ _)]
lemma sub_iter {c : List Bool → ℝ} (hc : ∀ w, c w ≤ c (w++[true])+c (w++[false])) (N : ℕ) :
    ∀ w, c w ≤ Sg N fun v => c (w++v) := by
  induction N with
  | zero => intro w; simp [Sg]
  | succ N ih =>
    intro w
    have h1 := ih (w++[true])
    have h2 := ih (w++[false])
    simp only [append_assoc,singleton_append] at h1 h2
    exact (hc w).trans (add_le_add h1 h2)

/-- **Stopping.** If the cost c of a string is at most the sum of the costs of its two children, is
at least a·μ+b·μ′ on bad strings and is not negative on the others, then the bad rays below w are
paid for by the total cost N letters further. -/
theorem stop (μ μ' : Measure R) [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {c : List Bool → ℝ}
    {a b : ℝ} (hc : ∀ w, c w ≤ c (w++[true])+c (w++[false]))
    (h1 : ∀ w, bad w → a*μ.real (cy w)+b*μ'.real (cy w) ≤ c w) (h0 : ∀ w, ¬bad w → 0 ≤ c w)
    (N : ℕ) : ∀ w, a*μ.real (hit bad w N)+b*μ'.real (hit bad w N) ≤ Sg N fun v => c (w++v) := by
  induction N with
  | zero =>
    intro w
    by_cases h : bad w
    · rw [hit_bad h]; exact (h1 w h).trans (sub_iter hc 0 w)
    · rw [hit_zero h]; simpa [Sg] using h0 w h
  | succ N ih =>
    intro w
    by_cases h : bad w
    · rw [hit_bad h]; exact (h1 w h).trans (sub_iter hc _ w)
    · have q1 := ih (w++[true])
      have q2 := ih (w++[false])
      simp only [append_assoc,singleton_append] at q1 q2
      rw [hit_add μ h,hit_add μ' h]
      change _ ≤ Sg N (fun v => c (w++true::v))+Sg N (fun v => c (w++false::v))
      linarith
lemma hit_lim (μ : Measure R) [IsFiniteMeasure μ] (w : List Bool) :
    Tendsto (fun N => μ.real (hit bad w N)) atTop (𝓝 (μ.real (Hit bad w))) := by
  rw [Hit_eq]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (hit_mono w))
lemma Sg_tendsto {n : ℕ} {F : ℕ → List Bool → ℝ} {G : List Bool → ℝ}
    (h : ∀ w, Tendsto (fun N => F N w) atTop (𝓝 (G w))) :
    Tendsto (fun N => Sg n (F N)) atTop (𝓝 (Sg n G)) := by
  induction n generalizing F G with
  | zero => exact h []
  | succ n ih => exact (ih fun w => h (true::w)).add (ih fun w => h (false::w))

/-! ### The singular part -/

/-- The rays along which μ[w]/μ′[w] is not bounded. -/
def Big (μ μ' : Measure R) : Set R :=
  {x | ∀ T : ℕ, ∃ n, T*μ'.real (cy (ρ n x)) < μ.real (cy (ρ n x))}
lemma Big_eq (μ μ' : Measure R) :
    Big μ μ' = ⋂ T : ℕ, Hit (fun w => T*μ'.real (cy w) < μ.real (cy w)) [] := by
  ext x; simp [Big,Hit]
lemma Big_meas (μ μ' : Measure R) : MeasurableSet (Big μ μ') := by
  rw [Big_eq]; exact MeasurableSet.iInter fun T => Hit_meas _

section
variable (μ μ' : Measure R) [IsFiniteMeasure μ] [IsFiniteMeasure μ']
/-- The maximal inequality. -/
lemma maximal (T : ℕ) : T*μ'.real (Hit (fun w => T*μ'.real (cy w) < μ.real (cy w)) []) ≤
    μ.real univ := by
  refine le_of_tendsto' ((hit_lim μ' []).const_mul _) fun N => ?_
  have := stop (bad := fun w => T*μ'.real (cy w) < μ.real (cy w)) μ μ' (c := fun _ => 0) (a := -1)
    (b := T) (fun _ => by simp) (fun w h => by linarith) (fun _ _ => le_rfl) N []
  rw [Sg_const,mul_zero] at this
  have q := measureReal_mono (μ := μ)
    (subset_univ (hit (fun w => T*μ'.real (cy w) < μ.real (cy w)) [] N))
  linarith
lemma Big_null : μ' (Big μ μ') = 0 := by
  by_contra h
  have h : 0 < μ'.real (Big μ μ') := by
    rw [measureReal_def]; exact ENNReal.toReal_pos h (measure_ne_top _ _)
  obtain ⟨T,hT⟩ := exists_nat_gt (μ.real univ/μ'.real (Big μ μ'))
  rw [div_lt_iff₀ h] at hT
  have := maximal μ μ' T
  have q : μ'.real (Big μ μ') ≤ μ'.real (Hit (fun w => T*μ'.real (cy w) < μ.real (cy w)) []) := by
    refine measureReal_mono ?_
    rw [Big_eq]; exact iInter_subset _ T
  have := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) T)
  linarith
/-- Off the set `Big`, μ has no part that is singular to μ′. -/
lemma Big_ac {E : Set R} (h : μ' E = 0) : μ (E \ Big μ μ') = 0 := by
  rw [Big_eq,sdiff_iInter]
  refine measure_iUnion_null fun T => ?_
  set H := Hit (fun w => T*μ'.real (cy w) < μ.real (cy w)) [] with hH
  have hm : MeasurableSet H := Hit_meas _
  have := le_cy (μ := μ.restrict Hᶜ) (μ' := μ') (c := T) (fun w => by
    rw [measureReal_restrict_apply (cy_meas w)]
    by_cases b : T*μ'.real (cy w) < μ.real (cy w)
    · have : cy w ∩ Hᶜ = ∅ := by
        refine eq_empty_of_forall_notMem fun x ⟨h1,h2⟩ => h2 ?_
        exact ⟨by simp,w.length,Nat.zero_le _,by rwa [show ρ w.length x = w from h1]⟩
      rw [this,measureReal_empty]; positivity
    · exact (measureReal_mono inter_subset_left).trans (by push_cast; linarith)) E
  rw [h,mul_zero] at this
  have q := le_antisymm this (zero_le)
  rw [Measure.restrict_apply' hm.compl] at q
  exact q
/-- The part of μ that is singular to μ′ is the restriction of μ to `Big μ μ'`. -/
theorem sing_eq : μ.singularPart μ' = μ.restrict (Big μ μ') := by
  have ac : μ.restrict (Big μ μ')ᶜ ≪ μ' := fun E h => by
    rw [Measure.restrict_apply' (Big_meas μ μ').compl]; exact Big_ac μ μ' h
  refine (Measure.eq_singularPart (Measure.measurable_rnDeriv (μ.restrict (Big μ μ')ᶜ) μ')
    ⟨(Big μ μ')ᶜ,(Big_meas μ μ').compl,?_,?_⟩ ?_).symm
  · rw [Measure.restrict_apply (Big_meas μ μ').compl]; simp
  · rw [compl_compl]; exact Big_null μ μ'
  · rw [Measure.withDensity_rnDeriv_eq _ _ ac]
    exact (Measure.restrict_add_restrict_compl (Big_meas μ μ')).symm
/-- A set that is null for μ′ has all its μ-mass in `Big`. -/
lemma Big_top {E : Set R} (h : μ' E = 0) (A : Set R) :
    μ.real (E ∩ A) ≤ μ.real (Big μ μ' ∩ A) := by
  have q : μ (E ∩ A) ≤ μ (Big μ μ' ∩ A) := by
    have : E ∩ A ⊆ (Big μ μ' ∩ A) ∪ (E \ Big μ μ') := fun x hx => by
      by_cases k : x ∈ Big μ μ'
      · exact Or.inl ⟨k,hx.2⟩
      · exact Or.inr ⟨hx.1,k⟩
    refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
    rw [Big_ac μ μ' h,add_zero]
  exact ENNReal.toReal_mono (measure_ne_top _ _) q
lemma ac_iff : μ ≪ μ' ↔ μ (Big μ μ') = 0 := by
  refine ⟨fun h => h (Big_null μ μ'),fun h E hE => ?_⟩
  have := Big_ac μ μ' hE
  refine le_antisymm ((measure_mono (t := (E \ Big μ μ') ∪ Big μ μ') fun x hx => ?_).trans
    ((measure_union_le _ _).trans (by rw [this,h,add_zero]))) (zero_le)
  by_cases k : x ∈ Big μ μ'
  · exact Or.inr k
  · exact Or.inl ⟨hx,k⟩
omit [IsFiniteMeasure μ] [IsFiniteMeasure μ'] in
/-- On `Big` the quotient exceeds T at arbitrarily long prefixes. -/
lemma Big_late (h' : ∀ w, 0 < μ'.real (cy w)) {x : R} (hx : x ∈ Big μ μ') (T m : ℕ) :
    ∃ n, m ≤ n ∧ T*μ'.real (cy (ρ n x)) < μ.real (cy (ρ n x)) := by
  have : ∃ T' : ℕ, T ≤ T' ∧ ∀ n < m, μ.real (cy (ρ n x)) ≤ T'*μ'.real (cy (ρ n x)) := by
    clear hx
    induction m with
    | zero => exact ⟨T,le_rfl,fun n h => absurd h (by omega)⟩
    | succ m ih =>
      obtain ⟨T',h1,h2⟩ := ih
      obtain ⟨U,hU⟩ := exists_nat_ge (μ.real (cy (ρ m x))/μ'.real (cy (ρ m x)))
      rw [div_le_iff₀ (h' _)] at hU
      refine ⟨max T' U,le_max_of_le_left h1,fun n hn => ?_⟩
      have a : (T':ℝ) ≤ (max T' U:ℕ) := by exact_mod_cast le_max_left _ _
      have b : (U:ℝ) ≤ (max T' U:ℕ) := by exact_mod_cast le_max_right _ _
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with q | rfl
      · exact (h2 n q).trans (mul_le_mul_of_nonneg_right a (h' _).le)
      · exact hU.trans (mul_le_mul_of_nonneg_right b (h' _).le)
  obtain ⟨T',h1,h2⟩ := this
  obtain ⟨n,hn⟩ := hx T'
  refine ⟨n,?_,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (h' _).le) hn⟩
  by_contra q
  exact absurd (h2 n (by omega)) (not_le.2 hn)
end

/-! ### The cost of a string with an extreme quotient -/

/-- The entropy of a lopsided pair is small. -/
lemma lop {ε : ℝ} (hε : 0 < ε) : ∃ T : ℕ, ∀ p q : ℝ, 0 < p → 0 < q → T*q < p ∨ T*p < q →
    -ε*(p+q) ≤ ll p (p+q)+ll q (p+q) := by
  have c := Real.binEntropy_continuous.tendsto 0
  rw [Real.binEntropy_zero,Metric.tendsto_nhds_nhds] at c
  obtain ⟨δ,hδ,h⟩ := c ε hε
  obtain ⟨T,hT⟩ := exists_nat_gt (1/δ)
  have key (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (k : T*q < p) :
      -ε*(p+q) ≤ ll p (p+q)+ll q (p+q) := by
    have s : 0 < p+q := by positivity
    have b := h (x := q/(p+q)) (by
      rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity),div_lt_iff₀ s]
      rw [div_lt_iff₀ hδ] at hT
      have := mul_lt_mul_of_pos_right hT hq
      have := mul_lt_mul_of_pos_right k hδ
      nlinarith)
    rw [Real.dist_eq,sub_zero] at b
    have b := (abs_lt.1 b).2
    have e : (p+q)*Real.binEntropy (q/(p+q)) = -(ll p (p+q)+ll q (p+q)) := by
      have e1 : 1-q/(p+q) = p/(p+q) := by field_simp; ring
      rw [Real.binEntropy,e1,Real.log_inv,Real.log_inv,ll,ll]; field_simp; ring
    have := mul_lt_mul_of_pos_left b s
    rw [e] at this; linarith
  refine ⟨T,fun p q hp hq k => k.elim (key p q hp hq) fun k => ?_⟩
  have := key q p hq hp k
  rw [add_comm q p] at this; linarith
end Kol.Ca
