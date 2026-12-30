import EvHaar

/-!
# structure/even-spreading: sections on the compact group

The closed group with its topology and Haar measure (`Kol.Mt.Gc`) is identified with the group `Gb` of
tree automorphisms. The section maps are continuous and preserve Haar measure.
-/

namespace Kol.Ev
open Fx MeasureTheory Filter Topology
open Kol.Mt (Gc G0 Pm emb emb_app approx)
open DZ.Ray (R tl Agr cons eq_of_agr)

lemma near_act {n : ℕ} {e f : Au} : act n e = act n f ↔ Near n e f := by
  constructor
  · intro h u
    rw [← rs_agr,← act_rs,← act_rs,h]
  · intro h
    refine Equiv.ext fun v => ?_
    rw [← rs_ex v,act_rs,act_rs]; exact rs_agr.2 (h _)

lemma emb_inj {e f : Au} (h : emb e = emb f) : e = f :=
  Subtype.ext (Equiv.ext fun u => eq_of_agr fun n => near_act.1 (congrFun h n) u)

/-- The automorphism of the tree of an element of the compact group. -/
noncomputable def au' (g : Gc) : Au := (gc_au g).choose
lemma au_mem (g : Gc) : au' g ∈ Gb := (gc_au g).choose_spec.1
lemma au_emb (g : Gc) : emb (au' g) = g.1 := (gc_au g).choose_spec.2

lemma emb_mem {e : Au} (h : e ∈ Gb) : emb e ∈ Gc := by
  choose g hg using h
  refine mem_closure_of_tendsto (b := atTop) (f := fun n => emb (ga (g n))) ?_ (Eventually.of_forall fun n => ?_)
  · rw [tendsto_pi_nhds]
    intro m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact near_act.2 fun u k hk => hg n u k (by omega)
  · exact ⟨ga (g n),ac_GG (g n),rfl⟩

/-- The element of the compact group of an automorphism in `Gb`. -/
def ofA (e : Au) (h : e ∈ Gb) : Gc := ⟨emb e,emb_mem h⟩

lemma au_of {e : Au} (h : e ∈ Gb) : au' (ofA e h) = e := emb_inj (au_emb _)
lemma of_au (g : Gc) : ofA (au' g) (au_mem g) = g := Subtype.ext (au_emb g)
lemma au_inj {g h : Gc} (e : au' g = au' h) : g = h := Subtype.ext (by rw [← au_emb,← au_emb,e])
lemma au_mul (g h : Gc) : au' (g*h) = au' g*au' h :=
  emb_inj (by rw [map_mul,au_emb,au_emb,au_emb]; rfl)
lemma au_one : au' 1 = 1 := emb_inj (by rw [map_one,au_emb]; rfl)
lemma au_inv (g : Gc) : au' g⁻¹ = (au' g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← au_mul,inv_mul_cancel,au_one])

/-- Does g change the first colour? -/
noncomputable def pC (g : Gc) : Bool := p (au' g)
/-- The section g|_c in the compact group. -/
noncomputable def sC (c : Bool) (g : Gc) : Gc := ofA (sc c (au' g)) (sc_mem (au_mem g) c)

lemma au_sC (c : Bool) (g : Gc) : au' (sC c g) = sc c (au' g) := au_of _
lemma pC_mul (g h : Gc) : pC (g*h) = (pC g ^^ pC h) := by rw [pC,au_mul,p_mul]; rfl
lemma pC_inv (g : Gc) : pC g⁻¹ = pC g := by rw [pC,au_inv,p_inv]; rfl
lemma sC_mul (c : Bool) (g h : Gc) : sC c (g*h) = sC (c ^^ pC h) g*sC c h :=
  au_inj (by rw [au_sC,au_mul,sc_mul,au_mul,au_sC,au_sC]; rfl)
lemma sC_one (c : Bool) : sC c 1 = 1 := au_inj (by rw [au_sC,au_one,sc_one])
lemma sC_inv (c : Bool) (g : Gc) : sC c g⁻¹ = (sC (c ^^ pC g) g)⁻¹ :=
  au_inj (by rw [au_sC,au_inv,sc_inv,au_inv,au_sC]; rfl)

lemma cont_of {Y : Type*} [TopologicalSpace Y] {f : Gc → Y} (n : ℕ)
    (h : ∀ g g' : Gc, g.1 n = g'.1 n → f g = f g') : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open f).2 fun g => ?_)
  refine ⟨(fun g : Gc => g.1 n)⁻¹' {g.1 n},?_,rfl,fun g' h' => h _ _ h'⟩
  exact (isOpen_discrete _).preimage ((continuous_apply n).comp continuous_subtype_val)

lemma near_au {n : ℕ} {g g' : Gc} (h : g.1 n = g'.1 n) : Near n (au' g) (au' g') := by
  rw [← near_act,← emb_app,← emb_app,au_emb,au_emb,h]

lemma cont_pC : Continuous pC := cont_of 1 fun _ _ h => (Near.sec (n := 0) (near_au h) false).1

lemma cont_sC (c : Bool) : Continuous (sC c) := by
  refine continuous_induced_rng.2 (continuous_pi fun n => ?_)
  exact cont_of (n+1) fun g g' h => near_act.2 (Near.sec (near_au h) c).2

/-- **The group is fractal:** every element is the section at c of an element that keeps the first
colour. -/
lemma fractal (c : Bool) (k : Gc) : ∃ g : Gc, pC g = false ∧ sC c g = k := by
  have key : ∀ v ∈ Gb, p v = false → ∃ g ∈ Gb, p g = false ∧ sc c g = v := by
    intro v hv q
    have i := Gb.inv_mem hv
    have d := df_inv hv
    rw [q] at d
    cases c
    · exact ⟨_,glue_even hv i q (by rw [p_inv,q]) (by rw [d]; simp),(jn_sc _ _).1,(jn_sc _ _).2.1⟩
    · exact ⟨_,glue_even i hv (by rw [p_inv,q]) q (by rw [d]; simp),(jn_sc _ _).1,(jn_sc _ _).2.2⟩
  have m := au_mem k
  have fin : ∀ g ∈ Gb, p g = false → sc c g = au' k → ∃ g : Gc, pC g = false ∧ sC c g = k :=
    fun g hg h1 h2 => ⟨ofA g hg,by rw [pC,au_of]; exact h1,au_inj (by rw [au_sC,au_of,h2])⟩
  cases q : p (au' k)
  · obtain ⟨g,h1,h2,h3⟩ := key _ m q
    exact fin g h1 h2 h3
  · have hx := x_ga
    have hc : p (sc c (ga GS.x)) = true ∧ sc c (ga GS.x) ∈ Gb := by
      refine ⟨?_,sc_mem (ga_mem _) c⟩
      cases c
      · rw [hx.2.1]; exact A_ga.1
      · rw [hx.2.2]; exact B_ga.1
    obtain ⟨g,h1,h2,h3⟩ := key ((sc c (ga GS.x))⁻¹*au' k) (Gb.mul_mem (Gb.inv_mem hc.2) m)
      (by rw [p_mul,p_inv,hc.1,q]; rfl)
    refine fin (ga GS.x*g) (Gb.mul_mem (ga_mem _) h1) (by rw [p_mul,hx.1,h2]; rfl) ?_
    rw [sc_mul,h2,Bool.xor_false,h3,mul_inv_cancel_left]

/-- **Sections preserve Haar measure.** -/
theorem haar_sC (μ : Measure Gc) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (c : Bool) :
    μ.map (sC c) = μ := by
  have R := Kol.Mt.right_inv μ
  have mc := (cont_sC c).measurable
  have : IsProbabilityMeasure (μ.map (sC c)) :=
    (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  have r : ∀ k : Gc, (μ.map (sC c)).map (· * k) = μ.map (sC c) := fun k => by
    obtain ⟨g,h1,h2⟩ := fractal c k
    rw [Measure.map_map (measurable_mul_const k) mc]
    have e : (· * k)∘sC c = sC c∘(· * g) := funext fun h => by
      show sC c h*k = sC c (h*g)
      rw [sC_mul,h1,Bool.xor_false,h2]
    rw [e,← Measure.map_map mc (measurable_mul_const g),map_mul_right_eq_self]
  have uniq : ∀ ν : Measure Gc, IsProbabilityMeasure ν → (∀ k : Gc, ν.map (· * k) = ν) → ν = μ.inv := by
    intro ν hν h
    have pi : IsProbabilityMeasure ν.inv :=
      (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 inferInstance
    have l : ν.inv.IsMulLeftInvariant := ⟨fun g => by
      rw [Measure.inv,Measure.map_map (measurable_const_mul g) measurable_inv]
      have e : (g * ·)∘(Inv.inv : Gc → Gc) = Inv.inv∘(· * g⁻¹) := funext fun x => by simp
      rw [e,← Measure.map_map measurable_inv (measurable_mul_const _),h]⟩
    have H : ν.inv.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ
      isCompact_univ (by simp) (by simp) (by simp)
    have := Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν.inv μ
    rw [← this,Measure.inv_inv]
  rw [uniq _ this r,← uniq μ inferInstance fun k => map_mul_right_eq_self μ k]

end Kol.Ev
#print axioms Kol.Ev.haar_sC
