import EvConv
import CaRay
import AerCross

/-!
# structure/even-spreading, Theorem 2: Haar measure

For a Haar distributed g and independent fair colours z, the bits p(g) and the parities of the lengths
of g at z₁, z₁z₂, … are independent fair bits, and they are independent of the colours. In formulas: the
map that sends (z, g) to z and these bits carries (fair law) × (Haar law) to (fair law) × (fair law).
-/

namespace Kol.Ev
open Fx Finset MeasureTheory
open Kol.Mt (Gc emb Sgn haar_sgn approx ry)
open DZ.Ray (R tl Agr cons eq_of_agr fm Cy)
open scoped Kol.Ca

/-- The words in g₁, g₂ lie in the closed group. -/
lemma GG_Gb {e : Au} (h : e.1 ∈ GG) : e ∈ Gb := by
  have : ∃ g, ac g = e.1 := by
    have : GG ≤ ac.range := (Subgroup.closure_le _).2 (by
      rintro _ ⟨c,rfl⟩
      cases c
      · exact ⟨_,ac_A⟩
      · exact ⟨_,ac_B⟩)
    exact this h
  obtain ⟨g,hg⟩ := this
  have : ga g = e := Subtype.ext hg
  exact this ▸ ga_mem g

/-- An element of the compact group is a tree automorphism in the closed group. -/
lemma gc_au (g : Gc) : ∃ e ∈ Gb, emb e = g.1 := by
  choose e he h using approx g
  have nr : ∀ {m} {a b : Au}, act m a = act m b → Near m a b := fun {m a b} q u =>
    rs_agr.1 (by rw [← act_rs,q,act_rs])
  obtain ⟨f,hf⟩ := lim_au e fun m n hmn => nr ((h m m le_rfl).symm.trans (h n m hmn))
  refine ⟨f,lim_mem (fun m => GG_Gb (he m)) hf,funext fun m => Equiv.ext fun z => ?_⟩
  show act m f z = g.1 m z
  rw [h m m le_rfl,← rs_ex z,act_rs,act_rs]
  exact rs_agr.2 (hf m _)

/-- The digit after v is changed by p of the section at v. -/
lemma app_at (v : List Bool) (e : Au) : e.1 (ry v) v.length = p (sv v e) := by
  induction v generalizing e with
  | nil => rw [List.length_nil,p_app]; exact Bool.false_xor _
  | cons c v ih =>
    have : ry (c::v) = cons c (ry v) := by funext k; cases k <;> rfl
    rw [this,app]; exact ih _

/-- **The meaning of the bits**: `Kol.Mt.sg g ∅` is p(g), and `sg g (vc)` is the parity of the length
of g at v. -/
theorem sg_meaning (g : Gc) : ∃ e ∈ Gb, emb e = g.1 ∧ Mt.sg g [] = p e ∧
    ∀ v c, Mt.sg g (v++[c]) = od (ln v e) := by
  obtain ⟨e,he,h⟩ := gc_au g
  have k : ∀ v, Mt.sg g v = p (sv v e) := fun v => by
    rw [Mt.sg_eq (e := e) (by rw [← h]; rfl),app_at]
  refine ⟨e,he,h,k [],fun v c => ?_⟩
  rw [k,sv_append]
  exact p_sc (sv_mem he v) c

/-- The bits p(g), parity at ∅, parity at z₁, … read along the colours z: the bit with number j is
`sg g (z₁…z_j)`. -/
def bi (g : Gc) (z : R) : R := fun j => Mt.sg g (ρ j z)

lemma measurable_bi : Measurable fun q : R×Gc => bi q.2 q.1 := by
  refine measurable_pi_iff.2 fun j => measurable_to_bool ?_
  have : (fun q : R×Gc => bi q.2 q.1 j) ⁻¹' {true} =
      ⋃ v : List Bool, {z | ρ j z = v} ×ˢ {g | Mt.sg g v = true} := by
    ext ⟨z,g⟩
    simp [bi]
  rw [this]
  refine MeasurableSet.iUnion fun v => MeasurableSet.prod ?_ ?_
  · refine Aer.meas_of_agr j fun {β γ} h => ?_
    have : ρ j β = ρ j γ := by
      unfold DZ.Ray.pre
      exact congrArg List.ofFn (funext fun i => h i i.2)
    show ρ j β = v ↔ ρ j γ = v
    rw [this]
  · exact Mt.measurable_sg v (measurableSet_singleton _)

lemma meas_cy (n : ℕ) (v : R) : MeasurableSet (Cy n v) := Aer.meas_of_agr n fun {β γ} h =>
  show Agr n β v ↔ Agr n γ v from
  ⟨fun a k hk => (h k hk).symm.trans (a k hk),fun a k hk => (h k hk).trans (a k hk)⟩

/-- For a fixed string of colours the bits are independent and fair. -/
theorem bi_law (μ : Measure Gc) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (z : R) :
    μ.map (fun g => bi g z) = fm := by
  have mb : Measurable fun g => bi g z := measurable_bi.comp measurable_prodMk_left
  have := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).2 (inferInstance : IsProbabilityMeasure μ)
  refine DZ.Ray.ext_Cy fun n v => ?_
  rw [Measure.map_apply mb (meas_cy n v),DZ.Ray.fm_Cy]
  have hs := haar_sgn μ
  have M : ∀ n, MeasurableSet {g : Gc | Agr n (bi g z) v} := fun n => mb (meas_cy n v)
  have key : ∀ n, μ.real {g : Gc | Agr n (bi g z) v} = (1/2)^n := by
    intro n
    induction n with
    | zero =>
      have : {g : Gc | Agr 0 (bi g z) v} = Set.univ := Set.eq_univ_of_forall fun g k hk => by omega
      rw [this,probReal_univ,pow_zero]
    | succ n ih =>
      obtain ⟨T,mT,T1,T2⟩ := hs.one (ρ n z)
      have len : ∀ j, (ρ j z).length = j := fun j => DZ.Ray.length_pre j z
      have a1 : ∀ g, Agr n (bi (T g) z) v ↔ Agr n (bi g z) v := fun g =>
        ⟨fun h k hk => (T1 g _ (by rw [len,len]; exact hk)).symm.trans (h k hk),
          fun h k hk => (T1 g _ (by rw [len,len]; exact hk)).trans (h k hk)⟩
      have s1 : ∀ g, Agr (n+1) (bi g z) v ↔ Agr n (bi g z) v ∧ bi g z n = v n := fun g =>
        ⟨fun h => ⟨h.mono (by omega),h n (by omega)⟩,fun h k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with q | rfl
          · exact h.1 k q
          · exact h.2⟩
      have e1 : T ⁻¹' {g : Gc | Agr (n+1) (bi g z) v} =
          {g : Gc | Agr n (bi g z) v} \ {g : Gc | Agr (n+1) (bi g z) v} := by
        ext g
        show Agr (n+1) (bi (T g) z) v ↔ Agr n (bi g z) v ∧ ¬Agr (n+1) (bi g z) v
        rw [s1,s1,a1,show bi (T g) z n = !bi g z n from T2 g]
        by_cases h : Agr n (bi g z) v
        · simp only [h,true_and]
          cases bi g z n <;> cases v n <;> decide
        · simp only [h,false_and]
      have e2 := measureReal_sdiff (μ := μ) (s₁ := {g : Gc | Agr n (bi g z) v})
        (s₂ := {g : Gc | Agr (n+1) (bi g z) v}) (fun g h => ((s1 g).1 h).1) (M (n+1))
      have e3 : μ.real (T ⁻¹' {g : Gc | Agr (n+1) (bi g z) v}) = μ.real {g : Gc | Agr (n+1) (bi g z) v} :=
        congrArg ENNReal.toReal (mT.measure_preimage (M (n+1)).nullMeasurableSet)
      rw [← e1,e3,ih] at e2
      rw [pow_succ]; linarith
  rw [← key n,ofReal_measureReal]; rfl

/-- **Theorem 2.** -/
theorem theorem_two (μ : Measure Gc) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    MeasurePreserving (fun q : R×Gc => (q.1,bi q.2 q.1)) (fm.prod μ) (fm.prod fm) :=
  (MeasurePreserving.id fm).skew_product (g := fun z g => bi g z) measurable_bi
    (ae_of_all _ fun z => bi_law μ z)

end Kol.Ev
#print axioms Kol.Ev.theorem_two
#print axioms Kol.Ev.sg_meaning
