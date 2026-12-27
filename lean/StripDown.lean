import StripUp

namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

lemma down (ha : 36 ≤ a) (hb : P a ≤ b+10) (p : Hit a b d t) :
    ∃ u v e, a ≤ 2*u ∧ P u ≤ v+10 ∧ Hit u v e (t+1) := by
  let u := BDK.J (a+1)
  let w := BDK.J (b-2)
  let v := w+1
  have l : P u ≤ a+1 ∧ a+1 < P (u+1) := BDK.J_spec _
  have r : P w ≤ b-2 ∧ b-2 < P v := BDK.J_spec _
  have lu := BDK.P_step u
  have rv : P v ≤ P w+2 := BDK.P_step w
  have growth := expand (Nat.zero_le a)
  have size : a+2 ≤ b := by omega
  have hi := PR.P_le_two u
  have hv := PR.P_le_two v
  have uv : u ≤ v := FC.P_le_iff.mp (by omega)
  have near : P u ≤ v+10 := by
    by_cases h : v ≤ a
    · have := expand h
      omega
    · omega
  have s : Shift t (left u) b d := by
    by_cases h : P u = a
    · rw [show left u = a-1 by unfold left; omega]
      exact leftPad p.1 (by omega) size h (by omega)
    · rw [show left u = a by unfold left; omega]
      exact p.1
  have q : Shift t (left u) (right v) d := by
    by_cases h : P v = b
    · rw [show right v = b+1 by unfold right; omega]
      exact rightPad s (by unfold left; omega) (by omega : 2 ≤ v) h
        (by rw [show v-1 = w by unfold v; omega]; omega)
    · rw [show right v = b by unfold right; omega]
      exact s
  have firstCut : left u ≤ a := by unfold left; omega
  have lastCut : a ≤ right v := by unfold right; omega
  have low : left u < P u := by unfold left; omega
  have high : P v < right v := Nat.lt_succ_self _
  obtain ⟨e,j,f,_⟩ := decode q (by omega : 1 ≤ u) uv low high
  refine ⟨u,v,e,by omega,near,j,j.bits,?_⟩
  intro eq
  rw [phs_succ (t+1) u,phs_succ (t+1) (u+e),List.cons.injEq,f] at eq
  apply p.2.2
  apply (crossing q firstCut lastCut _).mpr
  exact (crossing q low.le ((P_mono uv).trans high.le) _).mp eq.2

lemma downMany (B : ℕ) (l : (B+36)*2^j ≤ a) (h : P a ≤ b+10) (p : Hit a b d t) :
    ∃ u v e, B ≤ u ∧ P u ≤ v+10 ∧ Hit u v e (t+j) := by
  induction j generalizing a b d t with
  | zero => simp only [pow_zero,mul_one] at l; exact ⟨a,b,d,by omega,h,p⟩
  | succ j ih =>
    rw [pow_succ,← Nat.mul_assoc] at l
    have bound := Nat.le_mul_of_pos_right (B+36) (show 0 < 2^j by positivity)
    obtain ⟨u,v,e,z,r,q⟩ := down (by omega) h p
    rw [show t+j.succ = t+1+j by omega]
    exact ih (by omega) r q

def WholeStrip := ∀ B, ∃ a ≥ B, ∃ d > 0,
    seg a (P a) = seg (a+d) (P a+d) ∧ mark a ≠ mark (a+d)

def AllSplits := ∀ t B : ℕ, ∃ a b d, B ≤ a ∧ P a ≤ b+10 ∧ Hit a b d t

theorem transport (w : WholeStrip) : AllSplits := by
  intro t B
  obtain ⟨a,l,d,hd,r,e⟩ := w ((B+36)*2^t)
  obtain ⟨j,p⟩ := first (t := 0) (by simp [phs]) e
  rw [Nat.zero_add] at p
  have h : Hit a (P a) d j := ⟨⟨hd,r,p.1⟩,p⟩
  by_cases z : t ≤ j
  · rw [show j = t+(j-t) by omega] at h
    obtain ⟨x,g,s,q⟩ := upMany h
    have := Nat.le_mul_of_pos_right (B+36) (show 0 < 2^t by positivity)
    exact ⟨x,P x,s,by omega,by omega,q⟩
  · have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show t-j ≤ t by omega)
    have q := downMany B ((Nat.mul_le_mul_left _ b).trans l) (Nat.le_add_right (P a) 10) h
    rwa [Nat.add_sub_of_le (by omega)] at q

#print axioms transport
end Kol.Strips
