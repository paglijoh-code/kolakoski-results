import GapCentre

/-! gap-centres: late occurrences of a nonempty record without deep copies meet a gap. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n N M B i j u v L T K s : ℕ} {w m : List Bool}

lemma At.rec' (h : At r a b c) (ax : a ≤ x) (xb : x+w.length ≤ b) (mr : m.length ≤ r)
    (o : Rec w m x) : Rec w m (c+(x-a)) := by
  have s := h.sub (x := x) (z := x+w.length) ax (Nat.le_add_right _ _) xb
  refine ⟨?_,(truncBits mr s.bits).trans o.2⟩
  have := s.word
  rw [Nat.add_sub_cancel_left] at this
  exact this.trans o.1

theorem meets (G : Good Strong M) (A : ¬ Supply 3 3) (R : Rows Strong B) (w0 : 0 < w.length)
    (no : ¬ Deep w m) :
    ∃ N, ∀ x ≥ N, Rec w m x → ∃ e, V M e ∧ e < x+w.length ∧ x < e+4 := by
  obtain ⟨D,N,near'⟩ := near_gap G A R no
  let rad := 2*D+w.length+12
  obtain ⟨L,Z,right'⟩ := changed_right A R rad
  obtain ⟨L1,Z1,left'⟩ := changed_left A R rad
  let L2 := L+L1+D+w.length+4
  obtain ⟨Z2,arms⟩ := long_arms A sup_strong R L2
  obtain ⟨T,hT⟩ := ends (S := Strong) (max M (Z+Z1+Z2+4))
  -- a deep window around a copy of the record would contain a gap
  have clash : ∀ x y, N+rad+8 ≤ x → Rec w m x → x ≤ y+D+w.length → y ≤ x+D+w.length →
      ¬ Strong (y-rad) (y+rad) := by
    intro x y lx o xy yx s
    obtain ⟨g,vg,g1,g2⟩ := near' x (by omega) o
    exact vg.fail G A (y := g+1) (z := g+1) (by omega) le_rfl (by omega) (by omega)
      (s.sub (by omega) le_rfl (by omega))
  refine ⟨N+T+D+rad+8,fun x lx o => ?_⟩
  obtain ⟨e,v,e1,e2⟩ := near' x (by omega) o
  by_contra! far
  have f := far e v
  obtain ⟨a,a',b',h,la,pos⟩ := v
  have ka := (kinds (G.shape h la |>.resolve_left (by omega))).1
  subst ka
  have az : Z+Z1+Z2+4 ≤ a := by
    by_contra! q
    have := hT a e h.1 (by omega)
    omega
  obtain ⟨l1,l2⟩ := arms _ _ _ _ h (by omega)
  by_cases p : e < x+w.length
  · -- the record lies after the gap
    have xe := f p
    obtain ⟨_,⟨Y0,joint⟩,⟨r,Y,ch⟩,_⟩ := left' _ _ _ _ h (by omega) pos
    have s : Strong (e+4) (e+4+L2) := h.2.1.2.2.1.sub le_rfl (by omega) l2
    obtain ⟨t,lt,sh⟩ := s (max r m.length) (Y+Y0+N+rad+8)
    have at' := (shift_at (by omega) t (by omega)).1 sh
    have bits : phs r (e+4+t) = phs r (e+4) := truncBits (le_max_left _ _) at'.bits
    have o' := at'.rec' xe (by omega) (le_max_right _ _) o
    have word := prefix_word (show L1 ≤ L2 by omega) (y := e+4+t) (x := e+4) (by
      have := at'.word; rwa [Nat.add_sub_cancel_left] at this)
    obtain ⟨_,st⟩ := joint (e+4+t) (by omega) word (ch _ (by omega) bits)
    exact clash _ (e+4+t) (by omega) o' (by omega) (by omega) st
  · -- the record lies before the gap
    obtain ⟨_,⟨Y0,joint⟩,⟨r,Y,ch⟩,_⟩ := right' _ _ _ _ h (by omega) pos
    have s : Strong (e-L2) e := h.1.2.2.1.sub (by omega) (by omega) le_rfl
    obtain ⟨t,lt,sh⟩ := s (max r m.length) (Y+Y0+N+rad+8+L2)
    have at' := (shift_at (by omega) t (by omega)).1 sh
    have en := (at'.sub (x := e) (z := e) (by omega) le_rfl le_rfl).bits
    have pos' : e-L2+t+(e-(e-L2)) = e+t := by omega
    rw [pos'] at en
    have bits : phs r (e+t) = phs r e := truncBits (le_max_left _ _) en
    have o' := at'.rec' (x := x) (by omega) (by omega) (le_max_right _ _) o
    have word := suffix_word (show L ≤ L2 by omega) (y := e+t) (x := e) (by omega) (by omega) (by
      have := at'.word
      rwa [pos',show e-L2+t = e+t-L2 by omega] at this)
    obtain ⟨_,st⟩ := joint (e+t) (by omega) word (ch _ (by omega) bits)
    exact clash _ (e+t) (by omega) o' (by omega) (by omega) st

#print axioms meets
end Kol.Pairs
