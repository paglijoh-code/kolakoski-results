import CycSub
import TwoFin

/-! different-means, the Remark on columns: the columns of the cuts in the rows of a cycle.

* `Rb`: the rows as sequences of Booleans (true for b). `tower`: they form an infinite tower.
* `col_eq`: the column of a cut is given by the symbol after it. `run`: what a run of b letters does.
* `returning`: a condition on neighbours under which every run below a letter b returns.
-/
namespace Kol.Cy
open Kol.Tw Finset

variable {S : Type} {σ : S → List S} {p h : S → ℕ} {P b : ℕ} {A : ℕ → Finset S} {z : ℕ → S}
  {R : S → S → Prop} {B : S → Bool} {f : S → S}

/-- The rows: true stands for the letter b. -/
def Rb (σ : S → List S) (P : ℕ) (z : ℕ → S) (B : S → Bool) (i r : ℕ) : Bool := B (xi σ P z i r)

lemma vl_Rb (hB : ∀ x, p x = vl b (B x)) (i : ℕ) :
    (fun r => vl b (Rb σ P z B i r)) = Row σ p P z i := funext fun _ => (hB _).symm

theorem tower (H : Cyc σ p h P A z R) (b1 : b ≠ 1) (hB : ∀ x, p x = vl b (B x)) :
    Tower b (Rb σ P z B) := fun i => by
  rw [D_iff b1,vl_Rb hB,vl_Rb hB]
  exact H.der i

/-- The first letter below the letter s comes from the first symbol of its image. -/
lemma xi_dn (H : Cyc σ p h P A z R) (hB : ∀ x, p x = vl b (B x))
    (hf : ∀ x, (σ x).head? = some (f x)) (i s : ℕ) :
    xi σ P z (i+1) (dn b (Rb σ P z B i) s) = f (xi σ P z i s) := by
  have a := H.cat i 1 s 0 (by rw [W_one,H.len]; exact H.pos _)
  have e : (fun m => (W σ 1 (xi σ P z i m)).length) = fun r => vl b (Rb σ P z B i r) := by
    funext m; rw [W_one,H.len]; exact hB _
  rw [e,W_one,← List.head?_eq_getElem?,hf] at a
  exact (Option.some.inj a).symm

lemma xi_cut (H : Cyc σ p h P A z R) (hB : ∀ x, p x = vl b (B x))
    (hf : ∀ x, (σ x).head? = some (f x)) (i s k : ℕ) :
    xi σ P z (k+i) (cut b (sh i (Rb σ P z B)) s k) = f^[k] (xi σ P z i s) := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',← ih,← xi_dn H hB hf,show k+1+i = k+i+1 by omega]
    rfl

/-- The column of the cut before the letter s of the row i. -/
theorem col_eq (H : Cyc σ p h P A z R) (hB : ∀ x, p x = vl b (B x))
    (hf : ∀ x, (σ x).head? = some (f x)) (i s k : ℕ) :
    col b (sh i (Rb σ P z B)) s k = B (f^[k+1] (xi σ P z i s)) := by
  rw [← xi_cut H hB hf]; rfl

/-- The run below a letter b takes the rest of the column before the letter to the rest of the
column after it. -/
theorem run (H : Cyc σ p h P A z R) (b1 : b ≠ 1) (hB : ∀ x, p x = vl b (B x))
    (hf : ∀ x, (σ x).head? = some (f x)) {i s : ℕ} (t : Rb σ P z B i s = true) :
    (G b (Rb σ P z B (i+1) (dn b (Rb σ P z B i) s)))^[b]
      (fun k => B (f^[k+2] (xi σ P z i s))) = fun k => B (f^[k+2] (xi σ P z i (s+1))) := by
  have T := (tower H b1 hB).sh i
  have r : sh i (Rb σ P z B) 0 = Rb σ P z B i := by unfold sh; rw [Nat.zero_add]
  have r1 : sh i (Rb σ P z B) 1 = Rb σ P z B (i+1) := by unfold sh; rw [Nat.add_comm]
  have a := below T s (k := b) (by rw [r,t]; exact le_rfl)
  have e : ∀ s, col b (sh 1 (sh i (Rb σ P z B))) (dn b (sh i (Rb σ P z B) 0) s) =
      fun k => B (f^[k+2] (xi σ P z i s)) := fun s => by
    have c := col_co (b := b) (sh i (Rb σ P z B)) s
    funext k
    have := congrFun c (k+1)
    rw [col_eq H hB hf] at this
    exact this.symm
  have d : dn b (sh i (Rb σ P z B) 0) s+b = dn b (sh i (Rb σ P z B) 0) (s+1) := by
    rw [dn_succ,r,t]; rfl
  rw [d,e,e,r,r1] at a
  exact a.symm

/-- If the rest of the column is the same before and after every letter b, then the types of the
rows form a finite returning set. -/
theorem returning [Finite S] (H : Cyc σ p h P A z R) (b1 : b ≠ 1) (hB : ∀ x, p x = vl b (B x))
    (hf : ∀ x, (σ x).head? = some (f x))
    (q : ∀ x y, R x y → B x = true → ∀ k, B (f^[k+2] x) = B (f^[k+2] y)) :
    Returning b (types b (Rb σ P z B)) ∧ (types b (Rb σ P z B)).Finite := by
  have T := tower H b1 hB
  obtain ⟨cl,has⟩ := types_closed T
  refine ⟨⟨cl,has,fun j u m => ?_⟩,?_⟩
  · obtain ⟨i,s,e⟩ := m
    obtain ⟨t,e⟩ := Prod.mk.inj e
    have c := col_co (b := b) (sh i (Rb σ P z B)) s
    rw [← e] at c
    obtain ⟨hj,-⟩ := co_inj c
    have hu : u = fun k => B (f^[k+2] (xi σ P z i s)) := funext fun k => by
      have := congrFun e (k+1)
      rw [col_eq H hB hf] at this
      exact this
    have r := run H b1 hB hf t.symm
    have r0 : sh i (Rb σ P z B) 0 = Rb σ P z B i := by unfold sh; rw [Nat.zero_add]
    have r1 : sh i (Rb σ P z B) 1 = Rb σ P z B (i+1) := by unfold sh; rw [Nat.add_comm]
    rw [r0,r1] at hj
    rw [hj,hu,r]
    funext k
    exact (q _ _ (H.adj i s) t.symm k).symm
  · refine (Set.finite_range fun x : S => (B x,fun k => B (f^[k+1] x))).subset ?_
    rintro _ ⟨i,s,rfl⟩
    exact ⟨xi σ P z i s,Prod.ext rfl (funext fun k => (col_eq H hB hf i s k).symm)⟩

/-- The run of the row i+1 below the letter s of the row i returns: the column of the cut after it
is the column of the cut before it. -/
def Ret (b : ℕ) (X : ℕ → ℕ → Bool) (i s : ℕ) : Prop :=
  col b (sh (i+1) X) (dn b (X i) (s+1)) = col b (sh (i+1) X) (dn b (X i) s)

/-- The columns before and after a run, in terms of the symbols. -/
lemma col_run (H : Cyc σ p h P A z R) (hB : ∀ x, p x = vl b (B x))
    (hf : ∀ x, (σ x).head? = some (f x)) (i s k : ℕ) :
    col b (sh (i+1) (Rb σ P z B)) (dn b (Rb σ P z B i) s) k = B (f^[k+2] (xi σ P z i s)) := by
  rw [col_eq H hB hf,xi_dn H hB hf]; rfl

theorem types_fin [Finite S] (H : Cyc σ p h P A z R) (hB : ∀ x, p x = vl b (B x))
    (hf : ∀ x, (σ x).head? = some (f x)) :
    (types b (Rb σ P z B)).Finite ∧ (types b (Rb σ P z B)).ncard ≤ Nat.card S := by
  have a : types b (Rb σ P z B) ⊆ Set.range fun x : S => (B x,fun k => B (f^[k+1] x)) := by
    rintro _ ⟨i,s,rfl⟩
    exact ⟨xi σ P z i s,Prod.ext rfl (funext fun k => (col_eq H hB hf i s k).symm)⟩
  refine ⟨(Set.finite_range _).subset a,(Set.ncard_le_ncard a (Set.finite_range _)).trans ?_⟩
  rw [← Set.image_univ,← Set.ncard_univ S]
  exact Set.ncard_image_le Set.finite_univ

#print axioms run
#print axioms returning
end Kol.Cy
