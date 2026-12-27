import RayColour

namespace Kol.Strips
open Finset Kol.Seeds
variable {a b k L G h x y : ℕ}

structure Group {α : Type} (f : ℕ → α) (a L G : ℕ) (S : Finset ℕ) : Prop where
  room : ∀ i ∈ S, a ≤ i ∧ i+L ≤ P a
  colour : ∀ i ∈ S, ∀ j ∈ S, f i = f j
  letters : ∀ i ∈ S, ∀ j ∈ S, seg i (i+L) = seg j (j+L)
  bits : ∀ i ∈ S, ∀ j ∈ S, phs G i = phs G j
  separate : ∀ i ∈ S, ∀ j ∈ S, i < j → i+L ≤ j

lemma residue (h : x%L = y%L) (lt : x < y) : x+L ≤ y := by
  have a := Nat.mod_add_div x L
  have b := Nat.mod_add_div y L
  have u : x/L < y/L := by
    by_contra! q
    have := Nat.mul_le_mul_left L q
    omega
  have v := Nat.mul_le_mul_left L (show x/L+1 ≤ y/L from u)
  rw [Nat.mul_succ] at v
  omega

def ends (a L i : ℕ) : Fin (L+1) := ⟨min L (P a-i),by omega⟩

theorem groups (inf : InfiniteMarks) (l : 0 < L) (hb : 0 < b) (G : ℕ)
    (α : Type) [Finite α] :
    ∃ H B, ∀ a ≥ B, ∀ f : ℕ → α, ∃ S, Group f a L G S ∧ Tree H b (fun i => i ∈ S) := by
  classical
  let T := α × Label L × Label G × Fin L × Fin (L+1)
  obtain ⟨H,B,t⟩ := coloured inf b T
  refine ⟨H,B,?_⟩
  intro a ha f
  let key (i : ℕ) : T := (f i,⟨seg i (i+L),by rw [length_seg]; omega⟩,
    label G i,⟨i%L,Nat.mod_lt _ l⟩,ends a L i)
  obtain ⟨c,r⟩ := t a ha key
  let S := (Icc a (P a)).filter fun i => key i = c
  have mem (i) : i ∈ S ↔ Band a i ∧ key i = c := by simp [S,Band]
  have eq (i) (p : i ∈ S) (j) (q : j ∈ S) : key i = key j :=
    ((mem i).mp p).2.trans ((mem j).mp q).2.symm
  have tr := r.mono (fun i h => (mem i).mpr h)
  obtain ⟨x,y,hx,hy,ne⟩ := tr.two hb
  refine ⟨S,⟨?_,?_,?_,?_,?_⟩,tr⟩
  · intro i hi
    have u := ((mem i).mp hi).1
    have aux (j) (hj : j ∈ S) : min L (P a-i) = min L (P a-j) :=
      congrArg (fun w => w.2.2.2.2.val) (eq i hi j hj)
    have b1 := aux x hx
    have b2 := aux y hy
    have px := ((mem x).mp hx).1.2
    have py := ((mem y).mp hy).1.2
    unfold Band at u
    omega
  · intro i p j q
    exact congrArg Prod.fst (eq i p j q)
  · intro i p j q
    exact congrArg (fun w => w.2.1.val) (eq i p j q)
  · intro i p j q
    exact congrArg (fun w => w.2.2.1.val) (eq i p j q)
  · intro i p j q lt
    exact residue (congrArg (fun w => w.2.2.2.1.val) (eq i p j q)) lt

lemma splitChild {u : Word} {c : Bool}
    (p : phs (k+1) x = child c u) : phs k x = u := by
  rw [snoc,child,child] at p
  exact List.append_inj_left p (by have := congrArg List.length p; simpa using this)

lemma splitAt {u : Word} {c d : Bool} (ne : c ≠ d)
    (p : phs (k+1) x = child c u) (q : phs (k+1) y = child d u) : Split x y k := by
  refine ⟨(splitChild p).trans (splitChild q).symm,?_⟩
  rw [p,q]
  simp [child,ne]

#print axioms groups
end Kol.Strips
