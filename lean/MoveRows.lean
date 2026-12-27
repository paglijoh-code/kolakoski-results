import MoveCore

/-! moving-cuts: limit rows of letters with their histories. -/
namespace Kol.Move
open List Function Kol.Hist

/-- A row: at every coordinate the next letter and a complete history. -/
abbrev Rw := ℤ → Bool × (ℕ → Bool)
def sh (i : ℤ) (r : Rw) : Rw := fun j => r (j+i)
/-- The row seen from the cut a. -/
def rw (a : ℕ) : Rw := fun i => (k (a+i).toNat,Col (a+i).toNat)

/-- Agreement of two rows at distance at most m, to m history bits. -/
def Ag (m : ℕ) (r s : Rw) : Prop :=
  ∀ i ∈ Finset.Icc (-(m : ℤ)) m, (r i).1 = (s i).1 ∧ ∀ j ∈ Finset.range m, (r i).2 j = (s i).2 j

lemma Ag.sym {m : ℕ} {r s : Rw} (h : Ag m r s) : Ag m s r :=
  fun i hi => ⟨(h i hi).1.symm,fun j hj => ((h i hi).2 j hj).symm⟩
lemma Ag.trans {m : ℕ} {r s t : Rw} (h : Ag m r s) (h' : Ag m s t) : Ag m r t :=
  fun i hi => ⟨(h i hi).1.trans (h' i hi).1,fun j hj => ((h i hi).2 j hj).trans ((h' i hi).2 j hj)⟩
lemma Ag.mono {m n : ℕ} {r s : Rw} (h : Ag n r s) (l : m ≤ n) : Ag m r s := by
  intro i hi
  rw [Finset.mem_Icc] at hi
  obtain ⟨a,b⟩ := h i (Finset.mem_Icc.2 ⟨by omega,by omega⟩)
  exact ⟨a,fun j hj => b j (Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))⟩
lemma Ag.shift {m : ℕ} {r s : Rw} (i : ℤ) (h : Ag (m+i.natAbs) r s) : Ag m (sh i r) (sh i s) := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨a,b⟩ := h (j+i) (Finset.mem_Icc.2 ⟨by omega,by omega⟩)
  exact ⟨a,fun t ht => b t (Finset.mem_range.2 (by have := Finset.mem_range.1 ht; omega))⟩

lemma isOpen_Ag (m : ℕ) (r : Rw) : IsOpen {s | Ag m s r} := by
  have e : {s | Ag m s r} = ⋂ i ∈ Finset.Icc (-(m : ℤ)) m,
      ({s : Rw | (s i).1 = (r i).1} ∩ ⋂ j ∈ Finset.range m, {s : Rw | (s i).2 j = (r i).2 j}) := by
    ext s
    simp only [Ag,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff]
  rw [e]
  refine isOpen_biInter_finset fun i _ => IsOpen.inter ?_ (isOpen_biInter_finset fun j _ => ?_)
  · exact (isOpen_discrete ({(r i).1} : Set Bool)).preimage (continuous_apply i).fst
  · have c : Continuous fun s : Rw => (s i).2 j :=
      (continuous_apply j).comp (continuous_snd.comp (continuous_apply i))
    exact (isOpen_discrete ({(r i).2 j} : Set Bool)).preimage c

/-- Compactness: an unbounded set of cuts has a limit row. -/
theorem limit_row {S : Set ℕ} (hS : ∀ N, ∃ a ∈ S, N ≤ a) :
    ∃ r : Rw, ∀ m N, ∃ a ∈ S, N ≤ a ∧ Ag m (rw a) r := by
  have ne : (Filter.atTop ⊓ Filter.principal S : Filter ℕ).NeBot := by
    rw [← Filter.frequently_mem_iff_neBot,Filter.frequently_atTop]
    exact fun N => by obtain ⟨a,h,l⟩ := hS N; exact ⟨a,l,h⟩
  obtain ⟨r,hr⟩ := exists_clusterPt_of_compactSpace
    (Filter.map rw (Filter.atTop ⊓ Filter.principal S))
  refine ⟨r,fun m N => ?_⟩
  have o := (isOpen_Ag m r).mem_nhds (show Ag m r r from fun _ _ => ⟨rfl,fun _ _ => rfl⟩)
  have fr := (mapClusterPt_iff_frequently.1 hr) _ o
  have ev : ∀ᶠ a in (Filter.atTop ⊓ Filter.principal S : Filter ℕ), a ∈ S ∧ N ≤ a := by
    refine Filter.Eventually.and ?_ ?_
    · exact Filter.mem_inf_of_right (Filter.mem_principal_self S)
    · exact Filter.mem_inf_of_left (Filter.eventually_ge_atTop N)
  obtain ⟨a,h,⟨s,l⟩⟩ := (fr.and_eventually ev).exists
  exact ⟨a,s,l,h⟩

/-- The spatial hull. -/
def X : Set Rw := {r | ∀ m N, ∃ a ≥ N, Ag m (rw a) r}

lemma X_nonempty : X.Nonempty := by
  obtain ⟨r,h⟩ := limit_row (S := Set.univ) fun N => ⟨N,trivial,le_rfl⟩
  exact ⟨r,fun m N => by obtain ⟨a,-,l,e⟩ := h m N; exact ⟨a,l,e⟩⟩

lemma X_closed : IsClosed X := by
  refine isClosed_of_closure_subset fun r hr m N => ?_
  obtain ⟨s,hs,h⟩ := mem_closure_iff.1 hr _ (isOpen_Ag m r)
    (show Ag m r r from fun _ _ => ⟨rfl,fun _ _ => rfl⟩)
  obtain ⟨a,l,e⟩ := h m N
  exact ⟨a,l,e.trans hs⟩

lemma rw_shift {a : ℕ} {i : ℤ} (h : 0 ≤ (a : ℤ)+i) : sh i (rw a) = rw (a+i).toNat := by
  funext j
  have : (a : ℤ)+(j+i) = ((a+i).toNat : ℤ)+j := by omega
  unfold sh rw
  rw [this]

lemma X_shift {r : Rw} (h : r ∈ X) (i : ℤ) : sh i r ∈ X := by
  intro m N
  obtain ⟨a,l,e⟩ := h (m+i.natAbs) (N+i.natAbs)
  refine ⟨(a+i).toNat,by omega,?_⟩
  rw [← rw_shift (by omega)]
  exact e.shift i

lemma sh_sh (i j : ℤ) (r : Rw) : sh i (sh j r) = sh (i+j) r := by
  funext t; unfold sh; rw [add_assoc]
lemma sh_zero (r : Rw) : sh 0 r = r := by
  funext t; unfold sh; rw [add_zero]
lemma continuous_sh (i : ℤ) : Continuous (sh i) := continuous_pi fun j => continuous_apply (j+i)

/-- A spatial minimal subsystem. -/
structure Mn (Z : Set Rw) : Prop where
  ne : Z.Nonempty
  closed : IsClosed Z
  inv : ∀ r, sh 1 r ∈ Z ↔ r ∈ Z
  min : ∀ C ⊆ Z, C.Nonempty → IsClosed C → (∀ r, sh 1 r ∈ C ↔ r ∈ C) → C = Z

theorem exists_min {Y : Set Rw} (hne : Y.Nonempty) (hc : IsClosed Y)
    (hi : ∀ r, sh 1 r ∈ Y ↔ r ∈ Y) : ∃ Z ⊆ Y, Mn Z := by
  let S : Set (Set Rw) := {C | C.Nonempty ∧ IsClosed C ∧ ∀ r, sh 1 r ∈ C ↔ r ∈ C}
  obtain ⟨A,hAY,hA⟩ := zorn_superset_nonempty S (fun c hcS hch hcne => by
    refine ⟨⋂₀ c,⟨?_,isClosed_sInter fun s hs => (hcS hs).2.1,fun x => ?_⟩,
      fun s hs => Set.sInter_subset_of_mem hs⟩
    · have : Nonempty c := hcne.to_subtype
      rw [Set.sInter_eq_iInter]
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_
        (fun s => (hcS s.2).1) (fun s => (hcS s.2).2.1.isCompact) fun s => (hcS s.2).2.1
      intro s t
      rcases hch.total s.2 t.2 with h|h
      · exact ⟨s,Set.Subset.rfl,h⟩
      · exact ⟨t,h,Set.Subset.rfl⟩
    · simp only [Set.mem_sInter]
      exact forall₂_congr fun s hs => (hcS hs).2.2 x) Y ⟨hne,hc,hi⟩
  exact ⟨A,hAY,hA.prop.1,hA.prop.2.1,hA.prop.2.2,fun C hCA h1 h2 h3 =>
    Set.Subset.antisymm hCA (hA.le_of_le ⟨h1,h2,h3⟩ hCA)⟩

end Kol.Move
#print axioms Kol.Move.limit_row
#print axioms Kol.Move.exists_min
