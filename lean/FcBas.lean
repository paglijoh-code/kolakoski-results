import FcCode

/-! results/structure/finite-covers: neighbourhoods given by finite windows, and uniformity. -/
namespace Kol.Fc
open Set

/-- A decreasing sequence of open equivalence relations whose classes form neighbourhood bases. -/
structure Bas (Y : Type*) [TopologicalSpace Y] where
  E : ℕ → Y → Y → Prop
  refl : ∀ N x, E N x x
  symm : ∀ N x y, E N x y → E N y x
  trans : ∀ N x y z, E N x y → E N y z → E N x z
  anti : ∀ N M x y, N ≤ M → E M x y → E N x y
  op : ∀ N x, IsOpen {y | E N x y}
  nb : ∀ x U, U ∈ nhds x → ∃ N, ∀ y, E N x y → y ∈ U

variable {Y I T : Type*} [TopologicalSpace Y]

/-- On a compact space a cover by open sets is refined by the classes of one of the relations. -/
theorem Bas.cover [CompactSpace Y] (B : Bas Y) (U : Y → Set Y) (hU : ∀ x, U x ∈ nhds x) :
    ∃ N, ∀ x, ∃ z, ∀ y, B.E N x y → y ∈ U z := by
  choose n hn using fun x => B.nb x (U x) (hU x)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x => {y | B.E (n x) x y})
    (fun x => B.op _ x) (fun x _ => mem_iUnion.2 ⟨x,B.refl _ _⟩)
  refine ⟨t.sup n,fun x => ?_⟩
  obtain ⟨z,hz⟩ := mem_iUnion.1 (ht (mem_univ x))
  obtain ⟨h1,h2⟩ := mem_iUnion.1 hz
  exact ⟨z,fun y hy => hn z y (B.trans _ _ _ _ h2 (B.anti _ _ _ _ (Finset.le_sup h1) hy))⟩

/-- A continuous map to a discrete space is constant on the classes of one of the relations. -/
theorem Bas.unif [CompactSpace Y] [TopologicalSpace T] [DiscreteTopology T] (B : Bas Y)
    {f : Y → T} (hf : Continuous f) : ∃ N, ∀ x y, B.E N x y → f x = f y := by
  obtain ⟨N,h⟩ := B.cover (fun x => f⁻¹' {f x}) fun x =>
    ((isOpen_discrete {f x}).preimage hf).mem_nhds rfl
  refine ⟨N,fun x y e => ?_⟩
  obtain ⟨z,hz⟩ := h x
  have a : f x = f z := hz x (B.refl _ _)
  have b : f y = f z := hz y e
  rw [a,b]

/-- Such maps are continuous. -/
lemma Bas.cont [TopologicalSpace T] (B : Bas Y) {f : Y → T} {N : ℕ}
    (h : ∀ x y, B.E N x y → f x = f y) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (continuousAt_const (y := f x)).congr ?_
  filter_upwards [(B.op N x).mem_nhds (B.refl _ _)] with y hy using h x y hy

/-- The product with a discrete space. -/
def Bas.prod (B : Bas Y) (I : Type*) [TopologicalSpace I] [DiscreteTopology I] : Bas (Y × I) where
  E N x y := B.E N x.1 y.1 ∧ x.2 = y.2
  refl N x := ⟨B.refl _ _,rfl⟩
  symm N x y h := ⟨B.symm _ _ _ h.1,h.2.symm⟩
  trans N x y z h k := ⟨B.trans _ _ _ _ h.1 k.1,h.2.trans k.2⟩
  anti N M x y h k := ⟨B.anti _ _ _ _ h k.1,k.2⟩
  op N x := by
    have a : IsOpen {y : Y × I | B.E N x.1 y.1} := (B.op N x.1).preimage continuous_fst
    have b : IsOpen {y : Y × I | x.2 = y.2} :=
      (isOpen_discrete {i | x.2 = i}).preimage continuous_snd
    exact a.inter b
  nb x U h := by
    obtain ⟨V,hV,W,hW,s⟩ := mem_nhds_prod_iff.1 h
    obtain ⟨N,hN⟩ := B.nb _ _ hV
    refine ⟨N,fun y hy => s ⟨hN _ hy.1,?_⟩⟩
    rw [← hy.2]
    exact mem_of_mem_nhds hW

lemma open_coord {J C : Type*} [TopologicalSpace C] [DiscreteTopology C] (s : Finset J)
    (x : J → C) : IsOpen {y : J → C | ∀ i ∈ s, x i = y i} := by
  have : {y : J → C | ∀ i ∈ s, x i = y i} = ⋂ i ∈ s, (fun y : J → C => y i)⁻¹' {c | x i = c} := by
    ext; simp [eq_comm]
  rw [this]
  exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)

lemma nhds_coord {J C : Type*} [TopologicalSpace C] {x : J → C} {U : Set (J → C)}
    (h : U ∈ nhds x) : ∃ s : Finset J, ∀ y, (∀ i ∈ s, x i = y i) → y ∈ U := by
  obtain ⟨V,h1,h2,h3⟩ := mem_nhds_iff.1 h
  obtain ⟨s,u,h4,h5⟩ := isOpen_pi_iff.1 h2 x h3
  exact ⟨s,fun y hy => h1 (h5 fun i hi => by rw [← hy i hi]; exact (h4 i hi).2)⟩

/-- Windows [-N,N) of two-sided sequences. -/
def rowBas (A : Set Row) : Bas A where
  E N x y := ∀ i : ℤ, -N ≤ i → i < N → x.1 i = y.1 i
  refl _ _ _ _ _ := rfl
  symm _ _ _ h i a b := (h i a b).symm
  trans _ _ _ _ h k i a b := (h i a b).trans (k i a b)
  anti _ _ _ _ h k i a b := k i (by omega) (by omega)
  op N x := by
    have := (open_coord (Finset.Ico (-(N:ℤ)) N) x.1).preimage
      (continuous_subtype_val : Continuous (Subtype.val : A → Row))
    convert this using 1
    ext y
    simp [and_imp]
  nb x U h := by
    obtain ⟨V,hV,s⟩ := mem_nhds_subtype A x U |>.1 h
    obtain ⟨F,hF⟩ := nhds_coord hV
    refine ⟨F.sup Int.natAbs+1,fun y hy => s (hF _ fun i hi => ?_)⟩
    have := Finset.le_sup (f := Int.natAbs) hi
    exact hy i (by omega) (by omega)

/-- The first N places of one-sided sequences. -/
def seqBas (C : Type*) [TopologicalSpace C] [DiscreteTopology C] : Bas (ℕ → C) where
  E N x y := ∀ i < N, x i = y i
  refl _ _ _ _ := rfl
  symm _ _ _ h i a := (h i a).symm
  trans _ _ _ _ h k i a := (h i a).trans (k i a)
  anti _ _ _ _ h k i a := k i (by omega)
  op N x := by simpa using open_coord (Finset.range N) x
  nb x U h := by
    obtain ⟨F,hF⟩ := nhds_coord h
    refine ⟨F.sup id+1,fun y hy => hF _ fun i hi => ?_⟩
    have := Finset.le_sup (f := id) hi
    exact hy i (by simp only [id] at this; omega)

end Kol.Fc
