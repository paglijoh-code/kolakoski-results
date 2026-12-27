import StripCount

namespace Kol.EndsTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
variable {a b c d e i j x y z r q n m N : ℕ}

def Late (q a b : ℕ) := ∀ N, ∃ d ≥ N, Shift q a b d
def Strong (a b : ℕ) := ∀ q, Late q a b
def B (a : ℕ) := Strong a a

lemma Late.sub (p : Late q a b) (l : a ≤ x) (h : x ≤ y) (u : y ≤ b) : Late q x y := by
  intro N
  obtain ⟨d,r,s⟩ := p N
  exact ⟨d,r,s.inner l h u⟩

lemma Strong.sub (p : Strong a b) (l : a ≤ x) (h : x ≤ y) (u : y ≤ b) : Strong x y :=
  fun q => (p q).sub l h u

lemma Strong.forward (p : Strong a b) : Supply a b := by
  intro q
  obtain ⟨d,_,s⟩ := p q 0
  exact ⟨d,s⟩

lemma Late.down (p : Late q a b) (h : r ≤ q) : Late r a b := by
  intro N
  obtain ⟨d,l,s⟩ := p N
  exact ⟨d,l,s.pos,s.eq,truncBits h s.bits⟩

lemma cut : Late q a a ↔ phs q a ∈ Strips.V q := by
  rw [Strips.recurring]
  constructor
  · intro p N
    obtain ⟨d,l,s⟩ := p N
    exact ⟨a+d,by omega,s.bits.symm⟩
  intro p N
  obtain ⟨x,l,e⟩ := p (N+a+1)
  exact ⟨x-a,by omega,by omega,by simp [seg_self],by rw [Nat.add_sub_of_le (by omega : a ≤ x),e]⟩

lemma padOne (ha : 1 ≤ a) (ab : a ≤ b) (s : Shift (q+1) a b d) :
    ∃ e ≥ d, Shift q (left a) (right b) e ∧ left a+e = left (a+d) := by
  have w : Match false (q+1) a b (a+d) (b+d) := ⟨s.eq.symm,s.bits.symm⟩
  have p := w.pad ha ab (by omega) (by omega)
  have len := congrArg List.length (show seg (left (a+d)) (right (b+d)) =
    seg (left a) (right b) from p.word)
  rw [length_seg,length_seg] at len
  have f := P_mono ab
  have g := P_mono (show a+d ≤ b+d by omega)
  have h := expand (Nat.le_add_right a d)
  have u := le_P a
  have v := s.pos
  let e := left (a+d)-left a
  have l : d ≤ e := by unfold e left; omega
  have r : left a+e = left (a+d) := by unfold e left; omega
  have t : right b+e = right (b+d) := by unfold right left at *; omega
  exact ⟨e,l,⟨by omega,by rw [r,t]; exact p.word.symm,by rw [r]; exact p.hist.symm⟩,r⟩

lemma Strong.pad (p : Strong a b) (ha : 1 ≤ a) (ab : a ≤ b) : Strong (left a) (right b) := by
  intro q N
  obtain ⟨d,l,s⟩ := p (q+1) N
  obtain ⟨e,r,h,_⟩ := padOne ha ab s
  exact ⟨e,l.trans r,h⟩

lemma Late.decodeAt (p : Late q x y) (ha : 1 ≤ a) (ab : a ≤ b)
    (l : x < P a) (r : P b < y) : Late (q+1) a b := by
  intro N
  obtain ⟨d,h,s⟩ := p (2*(a+N))
  obtain ⟨e,t,u,_⟩ := decode s ha ab l r
  have := PR.P_le_two (a+e)
  exact ⟨e,by omega,t⟩

lemma Strong.unpad (p : Strong (left a) (right b)) (ha : 1 ≤ a) (ab : a ≤ b) : Strong a b :=
  fun q => ((p q).decodeAt ha ab (by unfold left; have := le_P a; omega)
    (Nat.lt_succ_self _)).down (by omega)

#print axioms Strong.pad
#print axioms Strong.unpad
end Kol.EndsTest
