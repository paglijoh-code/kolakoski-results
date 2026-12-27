import StripList

namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

def mark (x n : ℕ) := phs n x
def InfiniteMarks := Infinite (Set.range mark)
def Split (x y t : ℕ) := phs t x = phs t y ∧ phs (t+1) x ≠ phs (t+1) y

lemma first (eq : phs t x = phs t y) (ne : mark x ≠ mark y) :
    ∃ j, Split x y (t+j) := by
  classical
  have h : ∃ j, phs (t+j+1) x ≠ phs (t+j+1) y := by
    by_contra! e
    apply ne
    funext n
    exact truncBits (by omega : n ≤ t+n+1) (e n)
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  cases q : Nat.find h with
  | zero => exact eq
  | succ j =>
    exact not_not.mp (Nat.find_min h (show j < Nat.find h by omega))

lemma pigeon (inf : InfiniteMarks) (B t k : ℕ) :
    ∃ x y j, B ≤ x ∧ B ≤ y ∧ Split x y (t+j) ∧ seg x (x+k) = seg y (y+k) := by
  classical
  let : Infinite (Set.range mark) := inf
  let rep (z : Set.range mark) : ℕ := Classical.choose z.property
  have spec (z : Set.range mark) : mark (rep z) = z.val := Classical.choose_spec z.property
  let key (x : ℕ) : Fin (B+1) × List.Vector Bool t × List.Vector Bool k :=
    (⟨min B x,by omega⟩,⟨phs t x,length_phs _ _⟩,⟨seg x (x+k),by rw [length_seg]; omega⟩)
  obtain ⟨p,q,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun z => key (rep z))
  have diff : mark (rep p) ≠ mark (rep q) := by
    rw [spec,spec]; exact fun h => ne (Subtype.ext h)
  have cuts : rep p ≠ rep q := fun z => diff (congrArg mark z)
  have l : min B (rep p) = min B (rep q) := congrArg (fun v => v.1.val) e
  have r : phs t (rep p) = phs t (rep q) := congrArg (fun v => v.2.1.val) e
  obtain ⟨j,h⟩ := first r diff
  exact ⟨_,_,j,by omega,by omega,h,congrArg (fun v => v.2.2.val) e⟩

lemma dropBit (p : Split x y (t+1)) : x.bodd = y.bodd ∧ Split (P x) (P y) t := by
  obtain ⟨e,h⟩ := p
  rw [phs_succ t x,phs_succ t y,List.cons.injEq] at e
  refine ⟨e.1,e.2,fun z => h ?_⟩
  rw [phs_succ (t+1) x,phs_succ (t+1) y,e.1,z]

lemma raiseWord (p : x.bodd = y.bodd) (w : seg x (x+k) = seg y (y+k)) :
    seg (P x) (P x+k) = seg (P y) (P y+k) := by
  have z : seg (P x) (P (x+k)) = seg (P y) (P (y+k)) := by
    rw [← E_seg (by omega),← E_seg (by omega),w,p]
  have h := congrArg List.length z
  rw [length_seg,length_seg] at h
  have b := expand (show x ≤ x+k by omega)
  let m := P (x+k) - P x
  have s : seg (P x) (P x+m) = seg (P y) (P y+m) := by
    rw [show P x+m = P (x+k) by unfold m; omega,
      show P y+m = P (y+k) by unfold m; have := P_mono (show y ≤ y+k by omega); omega,z]
  simpa using MR.seg_sub s le_rfl (show P x+k ≤ P x+m by unfold m; omega)

theorem lateSplit (inf : InfiniteMarks) (B t k : ℕ) :
    ∃ x y, B ≤ x ∧ B ≤ y ∧ Split x y t ∧ seg x (x+k) = seg y (y+k) := by
  obtain ⟨x,y,j,l,r,p,w⟩ := pigeon inf B t k
  induction j generalizing x y with
  | zero => exact ⟨x,y,l,r,p,w⟩
  | succ j ih =>
    obtain ⟨e,q⟩ := dropBit (t := t+j) p
    exact ih (P x) (P y) (l.trans (le_P x)) (r.trans (le_P y)) q (raiseWord e w)

#print axioms lateSplit
end Kol.Strips
