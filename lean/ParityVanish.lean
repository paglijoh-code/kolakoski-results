import LossRows
import TailD

/-! Eventual vanishing of the exceptional parity count, and the closing form of minimal-losses. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b n x : ℕ}

/-- Recurrent words of length n occurring a positive finite number of times at one starting parity. -/
def Exceptional (n : ℕ) : Set (List Bool) :=
  {w | (∀ N, ∃ c ≥ N, seg c (c+n) = w) ∧
    ∃ p, {c | seg c (c+n) = w ∧ c.bodd = p}.Nonempty ∧ {c | seg c (c+n) = w ∧ c.bodd = p}.Finite}

/-- E(n) of parity-trimming. -/
noncomputable def EP (n : ℕ) := (Exceptional n).ncard

lemma exceptional_finite (n : ℕ) : (Exceptional n).Finite := by
  apply (List.finite_length_eq Bool n).subset
  rintro w ⟨h,_⟩
  obtain ⟨c,_,rfl⟩ := h 0
  simp [length_seg]

lemma phs_one {x y : ℕ} : phs 1 x = phs 1 y ↔ x.bodd = y.bodd := by
  rw [phs_succ,phs_succ]
  simp [phs]

/-- With no exceptional words of this length, recurrence holds at the actual parity. -/
lemma own_parity (h : EP n = 0) (f : Far 0 a (a+n)) : Far 1 a (a+n) := by
  have e : Exceptional n = ∅ := (Set.ncard_eq_zero (exceptional_finite n)).mp h
  by_contra g
  have inn : seg a (a+n) ∈ Exceptional n := by
    refine ⟨fun N => ?_,a.bodd,⟨a,rfl,rfl⟩,?_⟩
    · obtain ⟨c,l,p⟩ := f N
      exact ⟨c,l,by simpa only [Nat.add_sub_cancel_left] using p.word⟩
    · unfold Far at g
      push Not at g
      obtain ⟨N,g⟩ := g
      apply (Set.finite_Iio N).subset
      rintro c ⟨w,p⟩
      by_contra l
      exact g c (not_lt.mp l) ⟨by rw [Nat.add_sub_cancel_left]; exact w,phs_one.mpr p⟩
  rw [e] at inn
  exact inn

/-- Long recurrent intervals are strong once the count vanishes. -/
theorem vanish_strong {n₀ : ℕ} (h : ∀ n ≥ n₀, EP n = 0) (ha : 3 ≤ a) (ab : a ≤ b)
    (l : n₀ ≤ b-a) (f : Far 0 a b) : Strong a b := by
  rw [← far_strong ab]
  intro r
  induction r generalizing a b with
  | zero => exact f
  | succ r ih =>
    apply (far_pad (by omega) ab).mp
    have la := left_grows ha
    have w : b-a ≤ right b-left a := by
      have := SQ.P_add_ge ab
      unfold ReturnGaps.left ReturnGaps.right; omega
    have o : left a ≤ right b := by
      have := SQ.P_add_ge ab
      unfold ReturnGaps.left ReturnGaps.right; omega
    refine ih (by omega) o (l.trans w) ((far_pad (by omega) ab).mpr ?_)
    have := own_parity (n := b-a) (h _ l) (a := a) (by rwa [Nat.add_sub_cancel' ab])
    rwa [Nat.add_sub_cancel' ab] at this

/-- Eventual vanishing gives strong supply of every sufficiently late site. -/
theorem vanish_sites (h : ∃ n₀, ∀ n ≥ n₀, EP n = 0) : ∃ Y, ∀ x ≥ Y, Strong x (x+1) := by
  obtain ⟨n₀,h⟩ := h
  obtain ⟨B,hB⟩ := starts (n₀+1)
  refine ⟨B+3,fun x hx => ?_⟩
  have f : Far 0 x (x+(n₀+1)) := by
    by_contra g
    have := hB x (x+(n₀+1)) (by omega) (by omega) g
    omega
  exact (vanish_strong h (by omega) (by omega) (by omega) f).sub le_rfl (by omega) (by omega)

/-- The remark in minimal-losses, Section 2. -/
theorem vanish_finite (h : ∃ n₀, ∀ n ≥ n₀, EP n = 0) : lossLimit ≠ ⊤ :=
  upper_finite (vanish_sites h)

/-- L = 0 exactly when Dekking's conjecture holds or a later cut has the history of cut 2. -/
theorem zero_disjunction : lossLimit = 0 ↔
    {w | RO.IsFactor w} = {w | TailTwo.Lang w} ∨ TailTwo.ExactTwo :=
  zero_iff.trans TailTwo.published_D

#print axioms vanish_finite
#print axioms zero_disjunction
end Kol.Pairs
