import CtLow

/-!
# The contact set: lower-bound tables

Public note: `results/returns/contact-set`, Lemma 3.1 with (3.1), and the step from item 3 of
Theorem 4.1 to the bound on the return. The table of width 27 behind Theorem 4.1 is not run here.
-/

namespace Kol
namespace Ct
open DZ DZ.Ray
open scoped ENNReal

/-- A table: a value for each letter and each word. -/
abbrev Tb := Bool → List Bool → ℝ≥0∞

/-- The start: 0 for the letter 1 and 1 for the letter 2. -/
def st0 : Tb := fun s _ => if s then 1 else 0

/-- The new value of the note's update rule. -/
noncomputable def upd (ψ : Tb) : Tb
  | _, [] => 0
  | false, i :: q => qa * min (ψ i (q ++ [false])) (ψ i (q ++ [true]))
  | true, i :: q => max 1 (qa * min (ψ i (q ++ [false]) + ψ i (Bf [i] (q ++ [false])))
      (ψ i (q ++ [true]) + ψ i (Bf [i] (q ++ [true]))))

/-- The tables of width `w` that can occur: the start table; a table made by updating some entries,
each new value being rounded down or not; a table whose entries come from different tables that
occur (updates in place, in any order, or in parallel); and a table of smaller width extended to
longer words. -/
inductive Occ : ℕ → Tb → Prop
  | start (w : ℕ) : Occ w st0
  | update {w : ℕ} {ψ ψ' : Tb} : Occ w ψ → (∀ s p, ψ' s p ≤ max (ψ s p) (upd ψ s p)) → Occ w ψ'
  | mix {w : ℕ} {ψ : Tb} (χ : Bool → List Bool → Tb) : (∀ s p, Occ w (χ s p)) →
      (∀ s p, ψ s p ≤ χ s p s p) → Occ w ψ
  | extend {w w' : ℕ} {ψ : Tb} : w ≤ w' → Occ w ψ → Occ w' fun s p => ψ s (p.take w)

/-- Every stored value is a lower bound for `l` on its cylinder. -/
def Valid (w : ℕ) (ψ : Tb) : Prop := ∀ s v, ψ s (Ray.pre w v) ≤ ll qa s v

lemma pre_snoc (n : ℕ) (v : R) : Ray.pre (n+1) v = Ray.pre n v ++ [v n] := Ray.pre_succ n v

lemma upd_le {w : ℕ} {ψ : Tb} (h : Valid w ψ) (s : Bool) (v : R) :
    upd ψ s (Ray.pre w v) ≤ ll qa s v := by
  rcases w with _ | n
  · have : Ray.pre 0 v = [] := rfl
    rw [this]; cases s <;> exact zero_le
  · have e : Ray.pre n (tl v) ++ [tl v n] = Ray.pre (n+1) (tl v) := (pre_snoc n _).symm
    have h1 := h (v 0) (tl v)
    have h2 := h (v 0) (Ray.g (v 0) (tl v))
    rw [pre_g] at h2
    rw [pre_cons]
    refine le_trans ?_ ((ll_eq qa s v).ge)
    cases s
    · refine le_max_of_le_right ?_
      simp only [upd, Tc, Bool.false_eq_true, ite_false, add_zero]
      refine mul_le_mul' le_rfl (le_trans ?_ h1)
      rw [← e]
      cases tl v n
      · exact min_le_left _ _
      · exact min_le_right _ _
    · simp only [upd, Tc, ite_true, Ib]
      refine max_le_max le_rfl (mul_le_mul' le_rfl (le_trans ?_ (add_le_add h1 h2)))
      rw [← e]
      cases tl v n
      · exact min_le_left _ _
      · exact min_le_right _ _

/-- **Lemma 3.1**: every table that occurs is valid. -/
theorem three_one {w : ℕ} {ψ : Tb} (h : Occ w ψ) : Valid w ψ := by
  induction h with
  | start w =>
    intro s v
    cases s
    · simp [st0]
    · simpa [st0] using one_le_ll qa v
  | update _ h1 ih => exact fun s v => (h1 s _).trans (max_le (ih s v) (upd_le ih s v))
  | mix χ _ h1 ih => exact fun s v => (h1 s _).trans (ih s _ s v)
  | @extend w w' ψ hw _ ih =>
    intro s v
    have : (Ray.pre w' v).take w = Ray.pre w v :=
      List.ext_getElem (by simp [hw]) fun i a b => by simp [Ray.pre]
    change ψ s ((Ray.pre w' v).take w) ≤ _
    rw [this]; exact ih s v

/-- **(3.1)**: a valid table summed over row `n`. The types of the row are those of `one_b`. -/
theorem three_one_row {w : ℕ} {ψ : Tb} (h : Valid w ψ) (n : ℕ) (u : R) :
    qa^n * ((row n (true, u)).map fun t => ψ t.1 (Ray.pre w t.2)).sum ≤ ll qa true u := by
  refine le_trans ?_ (iter_ll_le qa n true u)
  rw [iter_row]
  exact mul_le_mul' le_rfl (List.sum_le_sum fun t _ => h t.1 t.2)

/-- A contact starts with a survivor. -/
theorem survivor {w : ℕ} {ψ : Tb} (h : Valid w ψ) {v : R} (hv : v ∈ Con) :
    ψ true (Ray.pre w v) ≤ 1 := (h true v).trans (le_of_eq hv)

/-- The step from a bound for the offshoot `u` of a contact to one for its return
(Theorem 4.1, item 3). -/
theorem offshoot {u : R} (hv : pu u ∈ Con) {x : ℝ≥0∞} (hx : x ≤ ll qa true u) :
    qa^3 * x + qa^2 * ll qa true (Phi (pu u)) ≤ 1 := by
  have h1 : ll qa true (pu u) = 1 := hv
  rw [return_eq] at h1
  exact (add_le_add (mul_le_mul' le_rfl hx) le_rfl).trans ((le_max_right _ _).trans h1.le)

end Ct
end Kol
#print axioms Kol.Ct.three_one_row
