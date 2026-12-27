import ColFringe
namespace Kol.Columns.Balance
open Kol.DB List

lemma inner_nil (k : ℕ) : inner^[k] [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

lemma inner_iter {w : Word} (hw : Smooth w) (n : ℕ) : Smooth (inner^[n] w) := by
  induction n with
  | zero => exact hw
  | succ n ih => rw [Function.iterate_succ_apply']; exact innerSmooth ih

/-- At each cut of the shortened row, keep the common left offset as well as
the two wings. The offset determines the next phase even near an end. -/
lemma descend (n : ℕ) {w : Word} (hw : Smooth w) (ne : inner^[n] w ≠ []) :
    ∃ s l : Word, s.length = n ∧ ∀ u v : Word, inner^[n] w = u ++ v →
      ∃ y : Word, w = (l ++ Wf u s) ++ y ∧ (Bf u s = ones n →
        wing false n <+: (l ++ Wf u s).reverse ∧ wing true n <+: y) := by
  induction n generalizing w with
  | zero =>
    refine ⟨[],[],rfl,fun u v h => ⟨v,h,?_⟩⟩
    intro _
    simp [wing]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at ne
    obtain ⟨s,l,hs,cuts⟩ := ih (innerSmooth hw) ne
    have nz : inner w ≠ [] := fun h => ne (by rw [h,inner_nil])
    obtain ⟨b,p,q,f⟩ := framed hw nz
    let c := b ^^ l.length.bodd
    refine ⟨s ++ [c],p ++ [!b] ++ E b l,by simp [hs],?_⟩
    intro u v h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨y,eq,good⟩ := cuts u v h
    let x := l ++ Wf u s
    have left : p ++ [!b] ++ E b l ++ Wf u (s ++ [c]) = p ++ ([!b] ++ E b x) := by
      simp [x,c,Wf_snoc,E_append,append_assoc]
    rw [left]
    let d := b ^^ x.length.bodd
    refine ⟨(E d y ++ [d ^^ y.length.bodd]) ++ q,?_,?_⟩
    · rw [← f,eq,splitFrame]
      simp only [x,d,append_assoc]
    intro hit
    rw [Bf_snoc,show ones (n+1) = ones n ++ [true] by rw [ones,ones,List.replicate_succ']] at hit
    have hit' := List.append_inj hit (by rw [Bf_length,hs]; simp [ones])
    have g := good hit'.1
    have hd : (b ^^ x.length.bodd) = true := by
      simpa only [x,c,length_append,Nat.bodd_add,Bool.xor_assoc] using (List.cons.inj hit'.2).1
    constructor
    · rw [reverse_append,reverseLeft b x hd]
      exact (extendWing g.1).trans (prefix_append _ _)
    · unfold d
      rw [hd]
      exact (extendWing g.2).trans (prefix_append _ _)

end Kol.Columns.Balance
