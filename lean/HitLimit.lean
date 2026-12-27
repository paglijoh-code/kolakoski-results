import HitGap

namespace Kol.HitPaths
open Kol.Ages Kol.Strips Kol.ReturnGaps Kol.Seeds
variable {a b c d e x y z h n : ℕ}


noncomputable section
variable {W : Submodule F Aug} {v : Aug}

lemma binary (a : F) : a = 0 ∨ a = 1 := (show ∀ b : F, b = 0 ∨ b = 1 by decide) a

lemma separate (h : v ∉ W) : ∃ f : Aug →ₗ[F] F, W ≤ LinearMap.ker f ∧ f v = 1 := by
  have ne : W.mkQ v ≠ 0 := fun e => h ((Submodule.Quotient.mk_eq_zero W).mp e)
  obtain ⟨f,l⟩ := Module.Projective.exists_dual_ne_zero F ne
  refine ⟨f.comp W.mkQ,?_,(binary _).resolve_left l⟩
  intro x hx
  rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).mpr hx,map_zero]

lemma both (h : v ∉ W) (z : ((0,1) : Aug) ∉ W) :
    ∃ f : Aug →ₗ[F] F, W ≤ LinearMap.ker f ∧ f v = 1 ∧ f (0,1) = 1 := by
  obtain ⟨f,l,t⟩ := separate h
  obtain ⟨g,r,u⟩ := separate z
  rcases binary (f (0,1)) with e|e
  · rcases binary (g v) with d|d
    · refine ⟨f+g,?_,by simp [t,d],by simp [e,u]⟩
      intro x a
      rw [LinearMap.mem_ker,LinearMap.add_apply,LinearMap.mem_ker.mp (l a),
        LinearMap.mem_ker.mp (r a),add_zero]
    exact ⟨g,r,d,u⟩
  exact ⟨f,l,t,e⟩

theorem separator (h : v ∉ W) (z : ((0,1) : Aug) ∉ W) :
    ∃ w : Edge → F, W ≤ LinearMap.ker (weight w) ∧ weight w v = 1 := by
  obtain ⟨f,l,t,u⟩ := both h z
  let w (e : Edge) := f (Finsupp.single e 1,0)
  have zero : f (0,0) = 0 := map_zero f
  have left (a : Counts) : eval w a = f (a,0) := by
    induction a using Finsupp.induction_linear with
    | zero => simp [zero]
    | add a b i j =>
      rw [map_add,i,j,← map_add]
      simp
    | single e c =>
      rcases binary c with rfl|rfl
      · simp [zero]
      · simp [eval,Finsupp.linearCombination_single,w]
  have eq : weight w = f := by
    apply LinearMap.ext
    rintro ⟨a,b⟩
    change eval w a + b = f (a,b)
    rw [left]
    rcases binary b with rfl|rfl
    · simp
    rw [← u,← map_add]
    simp [u]
  exact ⟨w,by rw [eq]; exact l,by rw [eq]; exact t⟩

#print axioms separator
end
end Kol.HitPaths
