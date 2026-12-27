import KolakoskiCore.DekkingField

/-! The early exclusions and contact table of three-seed-returns. -/
namespace Kol.Seeds
open Kol.Dek

def scan (base : List Bool) : List Bool → List Bool → Bool
  | [], _ => true
  | c::cs, w =>
    let next := cr 12 c w
    next != base && next != base.map Bool.not && scan base cs next

theorem scan_sound (base : List Bool) (a b : ℕ)
    (h : scan base (seg a b) (phs 12 a) = true) :
    ∀ y, a < y → y ≤ b → phs 12 y ≠ base ∧ phs 12 y ≠ base.map Bool.not := by
  intro y ha hb
  induction d : b-a generalizing a with
  | zero => omega
  | succ d ih =>
    rw [seg_cons (by omega), scan, cr_phs] at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    by_cases hy : y = a+1
    · rw [hy]; exact h.1
    · exact ih (a+1) h.2 (by omega) (by omega)

def row (a w j l r t : ℕ) : Bool :=
  ((fun x => P x - 1)^[j] a == l) &&
  ((fun x => P x + 1)^[j] (a+w) == r) &&
  (P l - 1 == t) && decide (t+w ≤ r) &&
  scan (phs 12 a) (seg a l) (phs 12 a)

def Contact (a w j l r t : ℕ) : Prop :=
  (fun x => P x - 1)^[j] a = l ∧ (fun x => P x + 1)^[j] (a+w) = r ∧
  P l - 1 = t ∧ t+w ≤ r ∧
  ∀ y, a < y → y ≤ l → phs 12 y ≠ phs 12 a ∧ phs 12 y ≠ (phs 12 a).map Bool.not

lemma contact {a w j l r t : ℕ} (h : row a w j l r t = true) : Contact a w j l r t := by
  simp only [row, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, scan_sound _ _ _ h.2⟩

theorem contacts : Contact 8 0 4 33 50 48 ∧ Contact 9 0 12 994 1490 1488 ∧
    Contact 10 1 3 29 43 42 ∧ Contact 11 1 4 48 72 71 := by
  refine ⟨contact ?_, contact ?_, contact ?_, contact ?_⟩ <;> native_decide

theorem small : P 9 - 1 = 13 ∧ P 8 = 12 ∧ k 10 = true ∧ k 11 = true := by decide
#print axioms contacts
#print axioms small
end Kol.Seeds
