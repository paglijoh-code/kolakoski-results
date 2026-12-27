import RayGraph

/-! A connected infinite family has a connected infinite family of limit
points. This avoids choosing a particular infinite simple path. -/
namespace Kol.Rays
open Kol.Strips Filter
variable {x y z : Ray} {C F K : Set Ray} {m n h b : ℕ}

lemma uniform (fin : K.Finite) (p : Ray → Dir → ℕ → Prop)
    (q : ∀ w ∈ K, ∀ d, ∃ N, ∀ n ≥ N, p w d n) :
    ∃ N, ∀ n ≥ N, ∀ w ∈ K, ∀ d, p w d n := by
  apply threshold fin
  intro w hw
  obtain ⟨n,t⟩ := threshold (Set.finite_univ : (Set.univ : Set Dir).Finite) (p w)
    (fun d _ => q w hw d)
  exact ⟨n,fun i hi d => t i hi d trivial⟩

lemma trap (fin : K.Finite) (cl : Closed (Acc C) K) :
    ∃ N, ∀ n ≥ N, Closed C {x | x ∉ K ∧ ∃ w ∈ K, Near n x w} := by
  have aux (w : Ray) (hw : w ∈ K) (d : Dir) :
      ∃ N, ∀ n ≥ N, ∀ x, x ∉ K → Near n x w → move d x ∈ C →
        move d x ∉ K ∧ move d w ∈ K := by
    have inj (x : Ray) (h : move d x = move d w) : x = w := by
      have := congrArg (move (!d.1,d.2)) h
      rwa [inverse,inverse] at this
    by_cases e : move d w ∈ Acc C
    · have small : (K \ {move d w}).Finite := fin.sdiff
      obtain ⟨N,t⟩ := isolated small (x := move d w) (by simp)
      refine ⟨N,fun n hn x out px _ => ⟨fun r => ?_,cl w hw d e⟩⟩
      have ne : move d x ≠ move d w := fun eq => out ((inj x eq).symm ▸ hw)
      exact t n hn _ ⟨r,ne⟩ (px.moveEq d).symm
    · obtain ⟨N,t⟩ := refuse e
      refine ⟨N,fun n hn x out px cx => ?_⟩
      have eq := inj x (t n hn _ cx (px.moveEq d))
      exact (out (eq.symm ▸ hw)).elim
  obtain ⟨N,h⟩ := uniform fin (fun w d n => ∀ x, x ∉ K → Near n x w → move d x ∈ C →
        move d x ∉ K ∧ move d w ∈ K) aux
  refine ⟨N,?_⟩
  rintro n hn x ⟨out,w,hw,p⟩ d cx
  obtain ⟨t,q⟩ := h n hn w hw d x out p cx
  exact ⟨t,_,q,p.moveEq d⟩

theorem next (con : Connected C) (p : z ∈ Acc C) : (comp (Acc C) z).Infinite := by
  intro fin
  obtain ⟨N,h⟩ := trap fin (sealed _ _)
  obtain ⟨x,hx,out,_⟩ := occurs p N fin
  obtain ⟨M,t⟩ := isolated fin out
  obtain ⟨y,hy,q,e⟩ := occurs p (N+M) fin
  have sub := con _ (h (N+M) (by omega)) y hy ⟨q,z,root _ _,e⟩
  obtain ⟨_,w,l,r⟩ := sub hx
  exact t _ (by omega) w l r

def Large (C : Set Ray) := C.Infinite ∧ Connected C ∧ ∀ x ∈ C, Realized x

lemma derivative (p : Large C) : ∃ D, Large D ∧ D ⊆ Acc C := by
  obtain ⟨x,h⟩ := cluster p.1 p.2.2
  exact ⟨comp (Acc C) x,⟨next p.2.1 h,connected _ _,
    fun _ e => realizedAcc p.2.2 (inside h e)⟩,inside h⟩

#print axioms derivative
end Kol.Rays
