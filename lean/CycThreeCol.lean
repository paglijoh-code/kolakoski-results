import CycThree
import CycCol

/-! different-means, the Remark on columns in Section 3: every run below a letter b returns. -/
namespace Kol.Cy.Three
open Dat Kol.Tw

lemma itf_eq (k : ℕ) (x : Fin 116) : itf k x = fst^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih _

lemma per (k : ℕ) (x : Fin 116) : fst^[k+11] x = fst^[k+8] x := by
  rw [Function.iterate_add_apply,Function.iterate_add_apply,← itf_eq 11,fper,itf_eq]

lemma ret' (x y : Fin 116) (h : d.R x y) (t : d.big x.val = true) (k : ℕ) :
    d.big (fst^[k+2] x).val = d.big (fst^[k+2] y).val := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases w : k < 11
    · have m : y ∈ wd 116 (d.adj.get x.val) := by
        unfold wd
        exact List.mem_map.mpr ⟨y.val,h,Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩
      have := ret x t y m ⟨k,w⟩
      rwa [itf_eq,itf_eq] at this
    · have := ih (k-3) (by omega)
      rw [show k-3+2 = (k-9)+8 by omega,← per (k-9) x,← per (k-9) y] at this
      rwa [show k-9+11 = k+2 by omega] at this

/-- The rows for b = 16+16u; true stands for b. -/
noncomputable def Yb (u : ℕ) : ℕ → ℕ → Bool :=
  Rb (d.sg (n := 116) u) 15 (z 116 d) fun x => d.big x.val

lemma p_vl (u : ℕ) (x : Fin 116) : Dat.p d u x = vl (16+16*u) (d.big x.val) := by
  unfold Dat.p vl; rfl

lemma head' (u : ℕ) (x : Fin 116) : (d.sg u x).head? = some (fst x) := by
  unfold sg; rw [List.head?_append,head]; rfl

lemma Yb_Y (u i r : ℕ) : Y u i r = vl (16+16*u) (Yb u i r) := p_vl u _

theorem returns (u : ℕ) : Returning (16+16*u) (types (16+16*u) (Yb u)) ∧
    (types (16+16*u) (Yb u)).Finite :=
  returning (ok.cyc u) (by omega) (p_vl u) (head' u) ret'

lemma first_letter (u i : ℕ) : Yb u i 0 = decide (i%3 = 0) := by
  unfold Yb Rb
  rw [xi_zero (ok.cyc u)]
  have a : ∀ j < 3, d.big (Dat.z 116 d j).val = decide (j = 0) := by decide +kernel
  have b : Dat.z 116 d i = Dat.z 116 d (i%3) := by
    unfold Dat.z
    exact congrArg (fun j => Fin.ofNat 116 (d.sd.get j)) (Nat.mod_mod i 3).symm
  rw [b]
  exact a _ (Nat.mod_lt i (by decide))

/-- A letter of the first row and its column form a type. -/
lemma mem_types (b : ℕ) (X : ℕ → ℕ → Bool) (e : X 0 0 = true) :
    (true,col b X 0) ∈ types b X := ⟨0,0,Prod.ext e.symm rfl⟩

lemma no_alt {c : ℕ → Bool} (h : ∀ j, c j = decide (j%3 = 2)) :
    ¬ ∃ N, ∀ n ≥ N, c n ≠ c (n+1) := fun ⟨N,q⟩ => by
  have := q (3*N) (by omega)
  rw [h,h,show 3*N%3 = 0 by omega,show (3*N+1)%3 = 1 by omega] at this
  exact this rfl

/-- The column of the cut 0 of X₀ is 1, 1, b, 1, 1, b, …. -/
theorem col_zero (u k : ℕ) : col (16+16*u) (Yb u) 0 k = decide (k%3 = 2) := by
  have e := first_letter u
  have c : ∀ k, cut (16+16*u) (Yb u) 0 k = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [cut,ih]; rfl
  unfold col
  rw [c,e]
  congr 1
  exact propext (by omega)

end Three

open Kol.Cy.Three Kol.Tw in
/-- **The Remark on columns.** The rows of Theorem 2 as an infinite tower: their types form a finite
returning set for b = 16k, but the column of the first cut does not end in 1,b,1,b,…. So the
condition 16 ∤ b in relatives/two-adic, Theorem 2(ii), cannot be dropped. -/
theorem remark_columns (k : ℕ) (k1 : 1 ≤ k) : ∃ X : ℕ → ℕ → Bool,
    Is (16*k) (fun i r => vl (16*k) (X i r)) ∧ Tower (16*k) X ∧
    Returning (16*k) (types (16*k) X) ∧ (types (16*k) X).Finite ∧
    (true,col (16*k) X 0) ∈ types (16*k) X ∧ (∀ j, col (16*k) X 0 j = decide (j%3 = 2)) ∧
    ¬ ∃ N, ∀ n ≥ N, col (16*k) X 0 n ≠ col (16*k) X 0 (n+1) := by
  obtain ⟨u,rfl⟩ : ∃ u, k = u+1 := ⟨k-1,by omega⟩
  rw [show 16*(u+1) = 16+16*u by ring]
  have b2 : (2:ℕ) ≤ 16+16*u := by omega
  have I : Is (16+16*u) (fun i r => vl (16+16*u) (Yb u i r)) := by
    have : (fun i r => vl (16+16*u) (Yb u i r)) = Y u := by
      funext i r; exact (Yb_Y u i r).symm
    rw [this]; exact is_Y u
  refine ⟨Yb u,I,tower (ok.cyc u) (by omega) (p_vl u),(returns u).1,(returns u).2,
    mem_types _ _ (first_letter u 0),col_zero u,no_alt (col_zero u)⟩

#print axioms remark_columns
end Kol.Cy
