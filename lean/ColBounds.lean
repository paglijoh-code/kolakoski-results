import ColBalance
import KolakoskiCore.DensitySmooth

namespace Kol.Columns.Balance
open Kol.DB Kol.Dek List

def T (m : ℕ) : ℕ := min ((5*m+8)/3) ((61*m+440)/40)

lemma monoT : Monotone T := by
  intro x y h
  unfold T
  omega

lemma thirds : ∀ w : List Bool, Smooth w → 3 * valsum w ≤ 5 * w.length + 2
  | [], _ => by decide
  | [x], _ => by cases x <;> decide
  | [x,y], _ => by cases x <;> cases y <;> decide
  | x::y::z::t, hw => by
    have ih := thirds t (smooth_suffix ⟨[x,y,z],rfl⟩ hw)
    have pre : Smooth [x,y,z] := smooth_prefix ⟨t,rfl⟩ hw
    have small : val x + val y + val z ≤ 5 := by
      by_contra h
      have eq : x = true ∧ y = true ∧ z = true := by
        cases x <;> cases y <;> cases z <;> simp [val] at h ⊢
      obtain ⟨rfl,rfl,rfl⟩ := eq
      have bad := pre 0 3 (by decide)
      omega
    simp only [valsum,map_cons,sum_cons,length_cons] at ih ⊢
    omega

lemma sum_bound {w : List Bool} (hw : Smooth w) : valsum w + 2 ≤ T w.length := by
  have := thirds w hw
  have := sum_cap hw
  unfold T
  omega

lemma expLength (b : Bool) (w : List Bool) : (E b w).length = valsum w := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih => simp [E,ih,valsum]

lemma boundD {w : List Bool} (hw : Smooth w) : w.length ≤ T (Dw w).length := by
  obtain ⟨l,r,b,hl,hr,e⟩ := Finite.peel hw
  have eq := congrArg List.length e
  simp only [length_append,expLength] at eq
  have := sum_bound (Kol.Dek.smooth_Dw hw)
  omega

/-- Discard the two end runs even when they have length two. -/
def inner (w : List Bool) := (rl w).tail.dropLast.map (· == 2)

lemma mid_infix (r : List ℕ) : r.tail.dropLast <:+: dl (d1 r) := by
  cases r with
  | nil => exact ⟨[],[],rfl⟩
  | cons x r =>
    cases r using List.reverseRecOn with
    | nil => exact ⟨[],dl (d1 [x]),rfl⟩
    | append_singleton v y =>
      have last : (x::(v ++ [y])).getLast? = some y := by rw [← cons_append,getLast?_concat]
      have drop : (x::(v ++ [y])).dropLast = x::v := by rw [← cons_append,dropLast_concat]
      by_cases hx : x = 1 <;> by_cases hy : y = 1
      · exact ⟨[],[],by simp [d1,dl,hx,hy]⟩
      · exact ⟨[],[y],by simp [d1,dl,hx,hy]⟩
      · exact ⟨[x],[],by subst y; simp [d1,dl,hx,last,drop]⟩
      · exact ⟨[x],[y],by simp [d1,dl,hx,last,hy]⟩

lemma innerSmooth {w : List Bool} (hw : Smooth w) : Smooth (inner w) := by
  apply smooth_infix _ (Kol.Dek.smooth_Dw hw)
  exact (mid_infix (rl w)).map _

lemma endCost (r : List ℕ) (h : ∀ n ∈ r, n ≤ 2) : r.sum ≤ r.tail.dropLast.sum + 4 := by
  cases r with
  | nil => decide
  | cons x r =>
    have hx := h x mem_cons_self
    cases r using List.reverseRecOn with
    | nil => simp; omega
    | append_singleton v y =>
      have hy := h y (by simp)
      simp
      omega

lemma boundInner {w : List Bool} (hw : Smooth w) :
    w.length ≤ T (inner w).length + 2 := by
  have len : w.length = (rl w).sum := by
    cases w with
    | nil => rfl
    | cons a t => exact (congrArg List.length (unrl_rl a t)).symm.trans (length_unrl _ _)
  have h : ∀ n ∈ rl w, n ≤ 2 := hw 0
  have v : valsum (inner w) = (rl w).tail.dropLast.sum := by
    unfold inner valsum
    rw [map_val_two]
    intro n hn
    have hn' : n ∈ rl w := mem_of_mem_tail (dropLast_subset _ hn)
    have := rl_pos w n hn'
    have := h n hn'
    omega
  have := endCost _ h
  have := sum_bound (innerSmooth hw)
  omega

theorem b1b {w : List Bool} (hw : Smooth w) :
    w.length ≤ T (Dw w).length ∧ w.length ≤ T (inner w).length + 2 :=
  ⟨boundD hw,boundInner hw⟩

#print axioms b1b
end Kol.Columns.Balance
