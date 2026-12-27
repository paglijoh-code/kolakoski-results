import KolakoskiCore.OMMarker
import KolakoskiCore.InformationGap
import CxSmooth

/-! free-levels: the word estimate in Lemma 4.

For words x = E a y, y = E b w, w = E c v, where v has no three equal letters in a row, twice the
difference of the numbers of 2s and 1s in x is at most |y| − 2|v| up to an additive constant. -/
namespace Kol.FL
open Kol List

/-- The signed count of the 1s of w: the sign changes at each 2. -/
def V : ℤ → List Bool → ℤ
  | _,[] => 0
  | s,x :: w => if x then V (-s) w else s+V s w

lemma V_neg (s : ℤ) (w : List Bool) : V (-s) w = -V s w := by
  induction w generalizing s with
  | nil => simp [V]
  | cons x w ih => cases x <;> simp [V,ih] ; ring

/-- Runs of length two cancel, and each run of length one leaves a sign. -/
lemma alt_E (b : Bool) (w : List Bool) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ 1 ∧ 2*alt (E b w) = V (eps b) w+3*r ∧
      r = if (E b w).length.bodd then 1 else 0 := by
  induction w generalizing b with
  | nil => exact ⟨0,by simp [V,alt]⟩
  | cons x w ih =>
    obtain ⟨r,r0,r1,h,e⟩ := ih (!b)
    cases x
    · refine ⟨1-r,by omega,by omega,?_,?_⟩
      · have : alt (E b (false :: w)) = (val b : ℤ)-alt (E (!b) w) := rfl
        rw [this]
        have v : V (eps b) (false :: w) = eps b+V (eps b) w := rfl
        rw [v]
        rw [eps_not,V_neg] at h
        cases b <;> simp only [val,eps] at h ⊢ <;> simp at h ⊢ <;> linarith
      · have : (E b (false :: w)).length = (E (!b) w).length+1 := rfl
        rw [this,Nat.bodd_succ,e]
        cases (E (!b) w).length.bodd <;> simp
    · refine ⟨r,r0,r1,?_,?_⟩
      · have : alt (E b (true :: w)) = (val b : ℤ)-((val b : ℤ)-alt (E (!b) w)) := rfl
        rw [this]
        have v : V (eps b) (true :: w) = V (-eps b) w := rfl
        rw [v,← eps_not]
        linarith
      · have : (E b (true :: w)).length = (E (!b) w).length+1+1 := rfl
        rw [this,Nat.bodd_succ,Nat.bodd_succ,Bool.not_not,e]

/-- The bounded debt. -/
def debt (s c p q : Bool) : ℤ :=
  if s then (if c then 0 else 2) else if c then (if p || q then 2 else 0) else if q then 2 else 0

/-- Two changes of sign are never adjacent, since v has no three equal letters. -/
lemma V_le (v : List Bool) : ∀ s c p q : Bool, IG.NoTriple (p :: q :: v) →
    V (eps s) (E c v) ≤ (valsum (E c v) : ℤ)-2*v.length+debt s c p q := by
  induction v with
  | nil => intro s c p q _; cases s <;> cases c <;> cases p <;> cases q <;> simp [V,debt,valsum]
  | cons x v ih =>
    intro s c p q h
    have a := ih (if c && !x then !s else s) (!c) q x h.2
    have n := h.1
    cases c <;> cases x
    · have e : E false (false :: v) = false :: E true v := rfl
      rw [e]
      have e1 : V (eps s) (false :: E true v) = eps s+V (eps s) (E true v) := rfl
      have e2 : (valsum (false :: E true v) : ℤ) = 1+valsum (E true v) := by simp [valsum,val]
      rw [e1,e2,length_cons]
      push_cast
      revert a n
      cases s <;> cases p <;> cases q <;> simp [debt,eps] <;> intros <;> linarith
    · have e : E false (true :: v) = false :: false :: E true v := rfl
      rw [e]
      have e1 : V (eps s) (false :: false :: E true v) = eps s+(eps s+V (eps s) (E true v)) := rfl
      have e2 : (valsum (false :: false :: E true v) : ℤ) = 1+(1+valsum (E true v)) := by
        simp [valsum,val]
      rw [e1,e2,length_cons]
      push_cast
      revert a n
      cases s <;> cases p <;> cases q <;> simp [debt,eps] <;> intros <;> linarith
    · have e : E true (false :: v) = true :: E false v := rfl
      rw [e]
      have e1 : V (eps s) (true :: E false v) = V (eps !s) (E false v) := by rw [eps_not]; rfl
      have e2 : (valsum (true :: E false v) : ℤ) = 2+valsum (E false v) := by simp [valsum,val]
      rw [e1,e2,length_cons]
      push_cast
      revert a n
      cases s <;> cases p <;> cases q <;> simp [debt] <;> intros <;> linarith
    · have e : E true (true :: v) = true :: true :: E false v := rfl
      rw [e]
      have e1 : V (eps s) (true :: true :: E false v) = V (eps s) (E false v) := by
        change V (- -eps s) _ = _; rw [neg_neg]
      have e2 : (valsum (true :: true :: E false v) : ℤ) = 2+(2+valsum (E false v)) := by
        simp [valsum,val]
      rw [e1,e2,length_cons]
      push_cast
      revert a n
      cases s <;> cases p <;> cases q <;> simp [debt] <;> intros <;> linarith

lemma debt_le (s c p q : Bool) : debt s c p q ≤ 2 := by
  cases s <;> cases c <;> cases p <;> cases q <;> decide

lemma pad_nt {v : List Bool} (h : IG.NoTriple v) : ∃ p q, IG.NoTriple (p :: q :: v) := by
  cases v with
  | nil => exact ⟨false,false,trivial⟩
  | cons x v =>
    refine ⟨x,!x,fun a => by cases x <;> simp at a,?_⟩
    cases v with
    | nil => trivial
    | cons y v => exact ⟨fun a => by cases x <;> simp at a,h⟩

/-- The word form of |I| ≤ |y|/2 − |v|. -/
theorem word_band {v : List Bool} (h : IG.NoTriple v) (a b c : Bool) :
    |2*d (E a (E b (E c v)))| ≤ ((E b (E c v)).length : ℤ)-2*v.length+5 := by
  obtain ⟨p,q,g⟩ := pad_nt h
  obtain ⟨r,r0,r1,e,_⟩ := alt_E b (E c v)
  have l : ((E b (E c v)).length : ℤ) = valsum (E c v) := by rw [length_E]
  have u := V_le v b c p q g
  have u' := V_le v (!b) c p q g
  have d1 := debt_le b c p q
  have d2 := debt_le (!b) c p q
  rw [eps_not,V_neg] at u'
  rw [d_E,l,abs_le]
  cases a <;> simp only [eps] <;> constructor <;> simp <;> linarith

#print axioms word_band
end Kol.FL
