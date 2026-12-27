import StripPairs

namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v t : ℕ}

def Hit (a b d t : ℕ) := Shift t a b d ∧ Split a (a+d) t

lemma crossing (p : Shift t a b d) (lo : a ≤ x) (hi : x ≤ b) (n : ℕ) :
    phs n x = phs n (x+d) ↔ phs n a = phs n (a+d) := by
  rw [← Bf_seg n lo,← Bf_seg n (show a+d ≤ x+d by omega),(p.inner le_rfl lo hi).eq]
  exact ⟨fun e => by simpa only [Binvf_Bf] using congrArg (Binvf (seg (a+d) (x+d))) e,
    fun e => by rw [e]⟩

lemma Hit.atCut (p : Hit a b d t) (lo : a ≤ x) (hi : x ≤ b) : Split x (x+d) t :=
  ⟨(crossing p.1 lo hi _).mpr p.2.1,fun e => p.2.2 ((crossing p.1 lo hi _).mp e)⟩

lemma up (p : Hit a (P a) d (t+1)) : ∃ e, Hit (P a) (P (P a)) e t := by
  have pos := p.1.pos
  have lt := RO.P_lt_iff.mpr (show a < a+d by omega)
  let e := P (a+d)-P a
  have u : P a+e = P (a+d) := Nat.add_sub_of_le lt.le
  obtain ⟨eq,h⟩ := dropBit p.2
  have v : P (P a)+e = P (P a+d) := by
    have l := P_eq_add (le_P a)
    have r := P_eq_add (show a+d ≤ P a+d by have := le_P a; omega)
    rw [← p.1.eq] at r
    omega
  refine ⟨e,⟨by omega,?_,by rw [u]; exact h.1⟩,by rw [u]; exact h⟩
  rw [u,v,← E_seg (le_P a),← E_seg (show a+d ≤ P a+d by have := le_P a; omega),eq,p.1.eq]

lemma upMany (p : Hit a (P a) d (t+j)) :
    ∃ x ≥ a, ∃ e, Hit x (P x) e t := by
  induction j generalizing a d with
  | zero => exact ⟨a,le_rfl,d,p⟩
  | succ j ih =>
    obtain ⟨e,q⟩ := up (t := t+j) p
    obtain ⟨x,h,r,u⟩ := ih q
    exact ⟨x,(le_P a).trans h,r,u⟩

lemma force {u v w : ℕ} (eq : k u = k v) (l : k w ≠ k u) (r : k x ≠ k v) :
    k w = k x := by
  rw [← eq] at r
  exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ l r

lemma prev (a : ℕ) (h : k (a+1) = k (a+2)) : k a ≠ k (a+1) :=
  fun e => FC.no3 a e h.symm

lemma leftPad (s : Shift t a b d) (ha : 2 ≤ a) (r : a+2 ≤ b)
    (eq : P u = a) (step : P (u+1) = a+2) : Shift t (a-1) b d := by
  have h := SQ.P_step u
  have q := (SQ.run_len u).mp (by rcases h with h|h <;> first | exact h.1 | omega)
  rw [eq] at q
  have z := s.letter (x := a) le_rfl (by omega)
  have y := s.letter (x := a+1) (by omega) (by omega)
  have w : k (a-1) = k (a-1+d) := by
    apply force z
    · have := prev (a-1) (by rw [show a-1+1 = a by omega,show a-1+2 = a+1 by omega,q])
      rwa [show a-1+1 = a by omega] at this
    · have := prev (a-1+d) (by rw [show a-1+d+1 = a+d by omega,show a-1+d+2 = a+1+d by omega,
        ← z,← y,q])
      rwa [show a-1+d+1 = a+d by omega] at this
  exact addLeft (by rwa [show a-1+1 = a by omega]) (by omega) w

lemma rightPad (s : Shift t a b d) (r : a+2 ≤ b)
    (hv : 2 ≤ v) (eq : P v = b) (step : P (v-1)+2 = b) : Shift t a (b+1) d := by
  have h := SQ.P_step (v-1)
  rw [Nat.sub_add_cancel (by omega)] at h
  have q := (prev_double v hv).mp (by rcases h with h|h <;> first | exact h.1 | omega)
  rw [eq] at q
  have z := s.letter (x := b-1) (by omega) (by omega)
  have y := s.letter (x := b-2) (by omega) (by omega)
  apply addRight s (by omega)
  apply force z
  · have := FC.no3 (b-2) (by rw [show b-2+1 = b-1 by omega,q])
    rwa [show b-2+2 = b by omega,show b-2+1 = b-1 by omega] at this
  · have := FC.no3 (b-2+d) (by rw [show b-2+d+1 = b-1+d by omega,← y,← z,q])
    rwa [show b-2+d+2 = b+d by omega,show b-2+d+1 = b-1+d by omega] at this

#print axioms upMany
end Kol.Strips
