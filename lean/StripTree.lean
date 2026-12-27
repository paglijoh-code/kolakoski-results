import StripCount

/-! Full binary trees of prefixes, allowing different levels at different nodes. -/
namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

lemma uniqueSplit (p : Split x y i) (q : Split x y j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (p.2 (truncBits h q.1)).elim
  · exact h
  · exact (q.2 (truncBits h p.1)).elim

theorem infinite (w : WholeStrip) : InfiniteMarks := by
  choose a b d h using fun k => transport w k 0
  let f (k : ℕ) : Set.range mark × Set.range mark :=
    (⟨mark (a k),a k,rfl⟩,⟨mark (a k+d k),_,rfl⟩)
  have inj : Function.Injective f := by
    intro i j eq
    have e : mark (a i) = mark (a j) := congrArg (fun p => p.1.val) eq
    have r : mark (a i+d i) = mark (a j+d j) := congrArg (fun p => p.2.val) eq
    have p := (h i).2.2.2
    have q := (h j).2.2.2
    apply uniqueSplit p
    change mark (a i) j = mark (a i+d i) j ∧ mark (a i) (j+1) ≠ mark (a i+d i) (j+1)
    rw [e,r]; exact q
  unfold InfiniteMarks
  by_contra! finite
  have : Finite ℕ := Finite.of_injective f inj
  exact not_finite ℕ

def Tree (H : ℕ) : ℕ → (ℕ → Prop) → Prop
  | 0,A => ∃ x, A x
  | b+1,A => ∃ i < H, ∃ w : Word, ∀ c : Bool,
      Tree H b (fun x => A x ∧ phs (i+1) x = child c w)

lemma Tree.mono {A B : ℕ → Prop} (p : Tree h b A) (e : ∀ x, A x → B x) :
    Tree h b B := by
  induction b generalizing A B with
  | zero =>
    obtain ⟨x,l⟩ := (show ∃ x, A x from p)
    exact ⟨x,e x l⟩
  | succ b ih =>
    rw [Tree] at p ⊢
    obtain ⟨i,l,w,q⟩ := p
    exact ⟨i,l,w,fun c => ih (q c) (fun x t => ⟨e x t.1,t.2⟩)⟩

lemma Tree.witness {A : ℕ → Prop} (p : Tree h b A) : ∃ x, A x := by
  induction b generalizing A with
  | zero => exact p
  | succ b ih =>
    rw [Tree] at p
    obtain ⟨i,_,w,q⟩ := p
    obtain ⟨x,l,r⟩ := ih (q false)
    exact ⟨x,l⟩

lemma different (w : Word) : child false w ≠ child true w := by simp [child]

lemma Tree.two {A : ℕ → Prop} (hb : 0 < b) (p : Tree h b A) :
    ∃ x y, A x ∧ A y ∧ x ≠ y := by
  cases b with
  | zero => omega
  | succ b =>
    rw [Tree] at p
    obtain ⟨i,_,w,q⟩ := p
    obtain ⟨x,l,r⟩ := (q false).witness
    obtain ⟨y,u,v⟩ := (q true).witness
    exact ⟨x,y,l,u,fun e => different w (r.symm.trans (by rw [e,v]))⟩

open Finset
open scoped Classical

lemma Tree.size {A : ℕ → Prop} (p : Tree h b A) (hk : h ≤ k)
    (S : Finset Word) (e : ∀ x, A x → phs k x ∈ S) : 2^b ≤ S.card := by
  induction b generalizing A S with
  | zero =>
    obtain ⟨x,l⟩ := p.witness
    exact card_pos.mpr ⟨_,e x l⟩
  | succ b ih =>
    rw [Tree] at p
    obtain ⟨i,l,w,q⟩ := p
    let T (c : Bool) := S.filter fun z => z.take (i+1) = child c w
    have aux (c : Bool) : 2^b ≤ (T c).card := by
      apply ih (q c)
      intro x t
      exact mem_filter.mpr ⟨e x t.1,by rw [take_phs (show i+1 ≤ k by omega),t.2]⟩
    have sep : Disjoint (T false) (T true) := by
      rw [disjoint_left]
      exact fun _ x y => different w ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
    have sub : T false ∪ T true ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
    have z := card_le_card sub
    rw [card_union_of_disjoint sep] at z
    rw [pow_succ]
    have := aux false
    have := aux true
    omega

#print axioms infinite
#print axioms Tree.size
end Kol.Strips
