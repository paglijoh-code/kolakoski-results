import UqHeight

/-!
# structure/unique-or-repeated, Proposition 7: forced choices

`Fo V s m`: the word V fixes no column that begins with s₁…s_{m−1} followed by the other letter (places are
counted from 0 here). `prop_seven_a`: at least F forced places have mass at most p^F. `prop_seven_b`: if every
column fixed by a nonempty word has infinitely many forced places, then Case U holds, and every nonempty word
fixes a set of fair measure 0.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (gw)
open scoped ENNReal

lemma agrS {n : ℕ} {s t : R} : Agr (n+1) s t ↔ Agr n s t ∧ s n = t n :=
  ⟨fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩,fun h i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with g | rfl
    · exact h.1 i g
    · exact h.2⟩

/-- The place m is forced for the column s. -/
def Fo (V : List Bool) (s : R) (m : ℕ) : Prop := ∀ t, Agr m t s → t m ≠ s m → gw V t ≠ t

open Classical in
/-- Columns fixed by V with at least F forced places among m,…,m+n−1. -/
noncomputable def FF' (V : List Bool) (m n F : ℕ) : Set R :=
  {s | gw V s = s ∧ F ≤ ((Finset.range n).filter fun i => Fo V s (m+i)).card}

lemma count_succ (V : List Bool) (s : R) (m n : ℕ) [DecidablePred fun i => Fo V s (m+i)]
    [DecidablePred fun i => Fo V s (m+1+i)] [Decidable (Fo V s m)] :
    ((Finset.range (n+1)).filter fun i => Fo V s (m+i)).card =
      ((Finset.range n).filter fun i => Fo V s (m+1+i)).card + if Fo V s m then 1 else 0 := by
  rw [Finset.card_filter,Finset.card_filter,Finset.sum_range_succ']
  exact congrArg₂ (·+·) (Finset.sum_congr rfl fun i _ => by simp only [show m+(i+1) = m+1+i by ring])
    (by simp only [add_zero])

lemma level (V : List Bool) (P : Measure R) {p : ℝ≥0∞} (hP : ∀ n v, P (Cy (n+1) v) ≤ p*P (Cy n v)) (n : ℕ) :
    ∀ (m F : ℕ) (v : R), P (Cy m v ∩ FF' V m n F) ≤ p^F*P (Cy m v) := by
  classical
  induction n with
  | zero =>
    intro m F v
    cases F with
    | zero => rw [pow_zero,one_mul]; exact measure_mono inter_subset_left
    | succ F =>
      have : Cy m v ∩ FF' V m 0 (F+1) = ∅ := by
        ext s; simp only [FF',mem_inter_iff,Set.mem_ofPred_eq,mem_empty_iff_false,iff_false]
        rintro ⟨-,-,h⟩; simp at h
      rw [this,measure_empty]; exact bot_le
  | succ n ih =>
    intro m F v
    by_cases h : ∃ s ∈ Cy m v, gw V s = s ∧ Fo V s m
    · obtain ⟨s,hs,-,fo⟩ := h
      have hs := DZ.Ray.mem_Cy.1 hs
      cases F with
      | zero => rw [pow_zero,one_mul]; exact measure_mono inter_subset_left
      | succ F =>
        have sub : Cy m v ∩ FF' V m (n+1) (F+1) ⊆ Cy (m+1) s ∩ FF' V (m+1) n F := by
          rintro t ⟨a,b,c⟩
          have ts := (DZ.Ray.mem_Cy.1 a).trans hs.symm
          refine ⟨DZ.Ray.mem_Cy.2 (agrS.2 ⟨ts,by_contra fun q => fo t ts q b⟩),b,?_⟩
          rw [count_succ] at c
          split_ifs at c <;> omega
        refine (measure_mono sub).trans ((ih (m+1) F s).trans ?_)
        have e : Cy m s = Cy m v := by
          ext t; rw [DZ.Ray.mem_Cy,DZ.Ray.mem_Cy]; exact ⟨fun a => a.trans hs,fun a => a.trans hs.symm⟩
        calc p^F*P (Cy (m+1) s) ≤ p^F*(p*P (Cy m s)) := by gcongr; exact hP m s
          _ = _ := by rw [e,pow_succ,mul_assoc]
    · push Not at h
      have sub : Cy m v ∩ FF' V m (n+1) F ⊆ ⋃ b : Bool, Cy (m+1) (Function.update v m b) ∩ FF' V (m+1) n F := by
        rintro t ⟨a,b,c⟩
        refine mem_iUnion.2 ⟨t m,DZ.Ray.mem_Cy.2 (agrS.2 ⟨fun i hi => ?_,by simp⟩),b,?_⟩
        · rw [Function.update_of_ne hi.ne]; exact DZ.Ray.mem_Cy.1 a i hi
        · rwa [count_succ,ite_eq_right (h t a b),add_zero] at c
      refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
      have e : P (Cy m v) = ∑ b : Bool, P (Cy (m+1) (Function.update v m b)) := by
        rw [← tsum_fintype (L := .unconditional _),← measure_iUnion]
        · congr 1
          ext t
          rw [mem_iUnion]
          constructor
          · intro a
            exact ⟨t m,DZ.Ray.mem_Cy.2 (agrS.2 ⟨fun i hi => by
              rw [Function.update_of_ne hi.ne]; exact DZ.Ray.mem_Cy.1 a i hi,by simp⟩)⟩
          · rintro ⟨b,a⟩
            exact DZ.Ray.mem_Cy.2 fun i hi => by
              have := DZ.Ray.mem_Cy.1 a i (by omega)
              rwa [Function.update_of_ne hi.ne] at this
        · intro a b ab
          refine Set.disjoint_left.2 fun t x y => ab ?_
          have x := (agrS.1 (DZ.Ray.mem_Cy.1 x)).2
          have y := (agrS.1 (DZ.Ray.mem_Cy.1 y)).2
          simp only [Function.update_self] at x y
          exact x.symm.trans y
        · exact fun b => DZ.Ray.measurableSet_Cy _ _
      rw [tsum_fintype,e,Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => ih (m+1) F _

/-- **Proposition 7(a).** If a law gives each letter, given the letters before it, probability at most p,
then the columns fixed by V with at least F forced places have mass at most p^F. -/
theorem prop_seven_a (V : List Bool) (P : Measure R) [IsProbabilityMeasure P] {p : ℝ≥0∞}
    (hP : ∀ n v, P (Cy (n+1) v) ≤ p*P (Cy n v)) (F : ℕ) :
    P {s | gw V s = s ∧ ∃ T : Finset ℕ, T.card = F ∧ ∀ m ∈ T, Fo V s m} ≤ p^F := by
  classical
  have sub : {s | gw V s = s ∧ ∃ T : Finset ℕ, T.card = F ∧ ∀ m ∈ T, Fo V s m} ⊆ ⋃ n, FF' V 0 n F := by
    rintro s ⟨a,T,c,h⟩
    refine mem_iUnion.2 ⟨T.sup id+1,a,?_⟩
    rw [← c]
    refine Finset.card_le_card fun m hm => Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_,by rw [zero_add]; exact h m hm⟩
    have := Finset.le_sup (f := id) hm
    simp only [id] at this; omega
  have mo : Monotone fun n => FF' V 0 n F := by
    intro a b ab s h
    exact ⟨h.1,h.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ab)))⟩
  refine (measure_mono sub).trans ?_
  rw [mo.measure_iUnion]
  refine iSup_le fun n => ?_
  have u : Cy 0 (fun _ => false) = univ := by
    ext s; simp only [mem_univ,iff_true]; exact DZ.Ray.mem_Cy.2 fun i hi => absurd hi (by omega)
  have := level V P hP n 0 F fun _ => false
  rwa [u,univ_inter,measure_univ,mul_one] at this

/-- The law of the column of the marked site under Q. -/
noncomputable def Qc : Measure R := Q.map fun w => co w.2

lemma measurable_coS : Measurable fun w : Om => co w.2 := measurable_co.comp measurable_snd
instance : IsProbabilityMeasure Qc := (Measure.isProbabilityMeasure_map_iff measurable_coS.aemeasurable).2 inferInstance

lemma Qc_Cy (n : ℕ) (v : R) : Qc.real (Cy n v) = ∑ a : Bool, 2*nu.real (at0 a)*(Fx.Le [a] v (n+1)/3^(n+1)) := by
  have := Q_dens MeasurableSet.univ n v
  simp only [univ_inter] at this
  rw [← this,Qc,map_measureReal_apply measurable_coS (DZ.Ray.measurableSet_Cy _ _)]
  congr 1; ext w; simp [pt]

/-- Under Q each letter has conditional probability at most 2/3. -/
lemma Qc_step (n : ℕ) (v : R) : Qc (Cy (n+1) v) ≤ ENNReal.ofReal (2/3)*Qc (Cy n v) := by
  rw [← ofReal_measureReal,← ofReal_measureReal,← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Qc_Cy,Qc_Cy,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (Fx.Le [a] v (n+1+1):ℝ) ≤ 2*Fx.Le [a] v (n+1) := by
    rw [Fx.Le_succ]; exact_mod_cast Kol.valsum_le _
  have k : (Fx.Le [a] v (n+1+1):ℝ)/3^(n+1+1) ≤ 2/3*(Fx.Le [a] v (n+1)/3^(n+1)) := by
    rw [pow_succ (3:ℝ) (n+1),div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h
      _ = _ := by field_simp
  have := mul_le_mul_of_nonneg_left k (mul_nonneg zero_le_two (measureReal_nonneg (μ := nu) (s := at0 a)))
  linarith

lemma fm_step (n : ℕ) (v : R) : fm (Cy (n+1) v) ≤ ENNReal.ofReal (1/2)*fm (Cy n v) := by
  rw [← ofReal_measureReal,← ofReal_measureReal,← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Measure.real,Measure.real,DZ.Ray.fm_Cy,DZ.Ray.fm_Cy,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),pow_succ]; ring

/-- Infinitely many forced places on every fixed column: the word fixes a null set. -/
lemma fix_null {V : List Bool} (h : ∀ s, gw V s = s → {m | Fo V s m}.Infinite) (P : Measure R)
    [IsProbabilityMeasure P] {p : ℝ≥0∞} (hp : p < 1) (hP : ∀ n v, P (Cy (n+1) v) ≤ p*P (Cy n v)) :
    P {s | gw V s = s} = 0 := by
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) fun F => ?_) bot_le
  refine (measure_mono fun s hs => ?_).trans (prop_seven_a V P hP F)
  obtain ⟨T,a,b⟩ := (h s hs).exists_subset_card_eq F
  exact ⟨hs,T,b,fun m hm => a hm⟩

/-- **Proposition 7(b).** -/
theorem prop_seven_b (h : ∀ V : List Bool, V ≠ [] → ∀ s, gw V s = s → {m | Fo V s m}.Infinite) :
    CU ∧ ∀ V : List Bool, V ≠ [] → fm {s | gw V s = s} = 0 := by
  refine ⟨?_,fun V hV => fix_null (h V hV) fm (by rw [ENNReal.ofReal_lt_one]; norm_num) fm_step⟩
  have a : ∀ᵐ w ∂Q, ∀ V : List Bool, V ≠ [] → gw V (co w.2) ≠ co w.2 := by
    refine ae_all_iff.2 fun V => eventually_imp_distrib_left.2 fun hV => ?_
    have z := fix_null (h V hV) Qc (by rw [ENNReal.ofReal_lt_one]; norm_num) Qc_step
    exact ae_of_ae_map measurable_coS.aemeasurable (measure_eq_zero_iff_ae_notMem.1 z)
  filter_upwards [a] with w a j j0 c
  rcases lt_or_gt_of_ne j0 with g | g
  · exact a _ (by intro q; have := congrArg List.length q; simp at this; omega) (Cj_fix_neg g c)
  · exact a _ (by intro q; have := congrArg List.length q; simp at this; omega) (Cj_fix g c)

end Kol.Uq
