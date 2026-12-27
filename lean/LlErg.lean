import LlFixed
import LlBack
import DkLift

/-! limit-laws, Theorem 4(b) and (c): on a cycle with a free step the ergodic laws are finitely many
on some member only if every member has one law, and this fails only through an eigenvalue −1. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ ProbabilityTheory
open Kol.OM (MinSub cpl cpl_cpl)
open Kol.DZ.Ray (palm_cpl Law_MX Palm_lift)
open Kol.FL (Gd)

variable {Y Y' : Sh BX} {c : Hi BX} {p : ℕ} {μ ν ξ ζ : Measure (ℤ → Bool)}

/-- The ergodic laws carried by Y. -/
def Er (Y : Sh BX) : Set (Measure (ℤ → Bool)) := {ξ | ξ ∈ DZ.Law Y.1 ∧ Ergodic (zsh 1) ξ}

lemma Er.gd (h : ξ ∈ Er Y) : Gd ξ := ⟨Law_MX h.1,h.2⟩

lemma palm_down (h : T Y' = Y) (hν : ν ∈ DZ.Law Y'.1) : Palm ν ∈ DZ.Law Y.1 := by
  have M := MX.palm_mem (Law_MX hν)
  refine ⟨M.1,M.2.1,?_⟩
  rw [Palm_apply ν Y.2.closed.measurableSet.compl]
  refine mul_eq_zero_of_right _ (measure_mono_null (t := Y'.1ᶜ) (fun x hx hw => hx.2 ?_) hν.2.2)
  rw [← DD_of_isRS (mem_Bs_iff.1 hx.1),← h]
  exact ⟨x,hw,rfl⟩

lemma Er.down (h : T Y' = Y) (hξ : ξ ∈ Er Y') : Palm ξ ∈ Er Y :=
  ⟨palm_down h hξ.1,(Er.gd hξ).palm.2⟩

/-- Almost every ergodic component of a law on Y is an ergodic law on Y. -/
lemma comp_er (hμ : μ ∈ DZ.Law Y.1) [IsFiniteMeasure μ] : ∀ᵐ ω ∂μ, cK μ ω ∈ Er Y := by
  have M := Law_MX hμ
  have m := Y.2.closed.measurableSet.compl
  have z : ∀ᵐ ω ∂μ, cK μ ω Y.1ᶜ = 0 := by
    have e : ∫⁻ ω, cK μ ω Y.1ᶜ ∂μ = 0 := by
      rw [← Measure.bind_apply m (cK μ).measurable.aemeasurable,bind_cK]; exact hμ.2.2
    exact (lintegral_eq_zero_iff ((cK μ).measurable_coe m)).1 e
  filter_upwards [z,cK_mem M,cK_ergodic M] with ω a b e
  exact ⟨⟨b.1,b.2.1,a⟩,e⟩

lemma const_comp (hμ : IsProbabilityMeasure μ) (h : ∀ᵐ ω ∂μ, cK μ ω = ν) : μ = ν := by
  conv_lhs => rw [← bind_cK (μ := μ)]
  rw [Measure.bind_congr_right (g := fun _ => ν) h,Measure.bind_const,measure_univ,one_smul]

/-- If ν is the only ergodic law on Y, it is the only law. -/
lemma only_law (h : ∀ ξ ∈ Er Y, ξ = ν) (hμ : μ ∈ DZ.Law Y.1) : μ = ν := by
  have := hμ.1
  exact const_comp hμ.1 ((comp_er hμ).mono fun ω k => h _ k)

/-- The components of the lift of an ergodic law are ergodic lifts of that law. -/
lemma lift_comp (h : T Y' = Y) (hm : MinSub Y'.1) (hζ : ζ ∈ Er Y)
    [IsFiniteMeasure (DZ.lift Y' ζ)] :
    ∀ᵐ ω ∂DZ.lift Y' ζ, cK (DZ.lift Y' ζ) ω ∈ Er Y' ∧ Palm (cK (DZ.lift Y' ζ) ω) = ζ := by
  have L := lift_mem h hm hζ.1
  have hP := Palm_lift h hm hζ.1
  have := hζ.1.1
  have : IsFiniteMeasure (Palm (DZ.lift Y' ζ)) := by rw [hP]; infer_instance
  have h1 : ∀ᵐ ω ∂Palm (DZ.lift Y' ζ), cmp (Palm (DZ.lift Y' ζ)) ω = ζ := by
    have := cmp_of_ergodic (ξ := Palm (DZ.lift Y' ζ)) (by rw [hP]; exact Law_MX hζ.1)
      (by rw [hP]; exact hζ.2)
    exact this.mono fun ω k => k.trans hP
  exact (comp_er L).and (palm_components (Law_MX L) (p := (· = ζ)) h1)

lemma lift_er (h : T Y' = Y) (hm : MinSub Y'.1) (hζ : ζ ∈ Er Y) : ∃ ξ ∈ Er Y', Palm ξ = ζ := by
  have L := lift_mem h hm hζ.1
  have := L.1
  obtain ⟨ω,a,b⟩ := (lift_comp h hm hζ).exists
  exact ⟨_,a,b⟩

lemma palm_image (h : T Y' = Y) (hm : MinSub Y'.1) : Palm '' Er Y' = Er Y :=
  Subset.antisymm (image_subset_iff.2 fun _ k => Er.down h k)
    fun _ k => by obtain ⟨ξ,a,b⟩ := lift_er h hm k; exact ⟨ξ,a,b⟩

/-- At a free step an ergodic law with no eigenvalue −1 below it is the lift of its derivative. -/
lemma lift_free (h : T Y' = Y) (hm : MinSub Y'.1) (hξ : ξ ∈ Er Y') (n : ¬ Locked (Palm ξ)) :
    DZ.lift Y' (Palm ξ) = ξ := by
  have L := lift_mem h hm (Er.down h hξ).1
  have := L.1
  have s := (lemma1_3 (Er.gd hξ).1 hξ.2).2 n
  refine const_comp L.1 ((lift_comp h hm (Er.down h hξ)).mono fun ω k => ?_)
  rcases Kol.Dk.lemma_73b (Er.gd hξ) (Er.gd k.1) k.2.symm with e | e
  · exact e
  · exact e.trans s

/-- At a free step an ergodic law with eigenvalue −1 has two ergodic lifts. -/
lemma two_lifts (h : T Y' = Y) (hm : MinSub Y'.1) (hs : DZ.Sym Y'.1) (hζ : ζ ∈ Er Y)
    (l : Locked ζ) : ∃ ξ ∈ Er Y', ∃ ξ' ∈ Er Y', ξ' ≠ ξ ∧ Palm ξ' = Palm ξ := by
  obtain ⟨ξ,hξ,rfl⟩ := lift_er h hm hζ
  have g := Er.gd hξ
  have g' := g.cpl
  refine ⟨ξ,hξ,ξ.map cpl,⟨⟨g'.1.1,g'.1.2.1,?_⟩,g'.2⟩,
    fun e => (lemma1_3 g.1 hξ.2).1 e l,palm_cpl g.1⟩
  rw [Measure.map_apply measurable_cpl' Y'.2.closed.measurableSet.compl]
  refine measure_mono_null (show cpl ⁻¹' Y'.1ᶜ ⊆ Y'.1ᶜ from fun x hx k => hx (hs x k)) hξ.1.2.2

/-- No eigenvalue −1 before a free step. -/
def NoLock (c : Hi BX) : Prop :=
  ∀ i, DZ.Sym (c.1 (i+1)).1 → ∀ ζ ∈ Er (c.1 i), ¬ Locked ζ

lemma NoLock.lift (h : NoLock c) (C : Cyc c p) (n : ℕ) (hξ : ξ ∈ Er (c.1 n)) :
    Palm^[n] ξ ∈ Er (c.1 0) ∧ ml c (Palm^[n] ξ) n = ξ := by
  induction n generalizing ξ with
  | zero => exact ⟨hξ,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (Er.down (c.2 n) hξ)
    refine ⟨a,?_⟩
    change DZ.lift (c.1 (n+1)) (ml c (Palm^[n] (Palm ξ)) n) = ξ
    rw [b]
    by_cases s : DZ.Sym (c.1 (n+1)).1
    · exact lift_free (c.2 n) (C.min _) hξ (h n s _ (Er.down (c.2 n) hξ))
    · exact lift_Palm (C.min _) s hξ.1

/-- **Theorem 4(c).** Every member of a cycle with a free step has exactly one law if and only if no
ergodic law just before a free step has the eigenvalue −1. -/
theorem four_c (C : Cyc c p) (free : ∃ i, DZ.Sym (c.1 i).1) :
    (∀ i, ∃! μ, μ ∈ DZ.Law (c.1 i).1) ↔ NoLock c := by
  constructor
  · intro u i s ζ hζ l
    obtain ⟨ξ,a,ξ',b,n,-⟩ := two_lifts (c.2 i) (C.min _) s hζ l
    exact n ((u (i+1)).unique b.1 a.1)
  · intro h
    obtain ⟨i,hi⟩ := free
    obtain ⟨q,hs⟩ := C.sym_succ hi
    obtain ⟨ν,hν,e⟩ := C.fixed hs
    have base : ∀ ξ ∈ Er (c.1 0), ξ = ν := fun ξ hξ =>
      C.only hs hξ.1.1 hν.1 (fun k => by
        have hξ' : ξ ∈ Er (c.1 (k*p)) := by rwa [show c.1 (k*p) = c.1 0 from C.per' k 0]
        obtain ⟨a,b⟩ := h.lift C (k*p) hξ'
        exact ⟨_,a.1,b⟩) fun k => ⟨_,hν,C.fix_iter e k⟩
    intro i
    refine ⟨ml c ν i,ml_mem C.min hν i,fun μ hμ => only_law (fun ξ hξ => ?_) hμ⟩
    obtain ⟨a,b⟩ := h.lift C i hξ
    rw [← b,base _ a]

lemma finite_all (C : Cyc c p) {i : ℕ} (h : (Er (c.1 i)).Finite) (j : ℕ) : (Er (c.1 j)).Finite := by
  have down (n : ℕ) : ∀ j, (Er (c.1 (j+n))).Finite → (Er (c.1 j)).Finite := by
    induction n with
    | zero => exact fun _ k => k
    | succ n ih =>
      intro j k
      refine ih j ?_
      rw [← palm_image (c.2 (j+n)) (C.min _)]
      exact k.image _
  have big : j ≤ j*p := Nat.le_mul_of_pos_right _ C.pos
  refine down (j*p+i-j) j ?_
  rwa [show j+(j*p+i-j) = j*p+i by omega,C.per']

/-- **Theorem 4(b).** If one member of a cycle with a free step has only finitely many ergodic laws,
then every member has exactly one law. -/
theorem four_b (C : Cyc c p) (free : ∃ i, DZ.Sym (c.1 i).1)
    (h : ∃ i, (Er (c.1 i)).Finite) : ∀ i, ∃! μ, μ ∈ DZ.Law (c.1 i).1 := by
  obtain ⟨i,h⟩ := h
  have F := finite_all C h
  refine (four_c C free).2 fun j s ζ hζ l => ?_
  have mono : Monotone fun j => (Er (c.1 j)).ncard := monotone_nat_of_le_succ fun j => by
    change (Er (c.1 j)).ncard ≤ (Er (c.1 (j+1))).ncard
    rw [← palm_image (c.2 j) (C.min _)]
    exact ncard_image_le (F _)
  have e : (Palm '' Er (c.1 (j+1))).ncard = (Er (c.1 (j+1))).ncard := by
    rw [palm_image (c.2 j) (C.min _)]
    refine le_antisymm (mono (Nat.le_succ j)) ?_
    have := mono (show j+1 ≤ j+p by have := C.pos; omega)
    change (Er (c.1 (j+1))).ncard ≤ (Er (c.1 (j+p))).ncard at this
    rwa [C.per] at this
  obtain ⟨ξ,a,ξ',b,n,q⟩ := two_lifts (c.2 j) (C.min _) s hζ l
  exact n (injOn_of_ncard_image_eq e (F _) b a q)

/-- The two cases of Theorem 4(b). -/
theorem four_b_cases (C : Cyc c p) (free : ∃ i, DZ.Sym (c.1 i).1) :
    (∀ i, ∃! μ, μ ∈ DZ.Law (c.1 i).1) ∨ ∀ i, (Er (c.1 i)).Infinite := by
  by_cases h : ∃ i, (Er (c.1 i)).Finite
  · exact .inl (four_b C free h)
  · exact .inr fun i k => h ⟨i,k⟩

end Kol.Ll
#print axioms Kol.Ll.four_c
#print axioms Kol.Ll.four_b_cases
