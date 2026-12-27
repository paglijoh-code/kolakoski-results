import GapCube

/-! signed-gaps: one site beside a gap, followed along the two pad orbits. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N M B t i j u v a' b' c' d' : ℕ} {S : ℕ → ℕ → Prop}
section
variable (H : Sup S) (G : Good S M)
include H G

lemma right_step (h : Nx S a b a' b') (l : M ≤ a) (lo : b ≤ x) (hi : x < a')
    (no : ¬ S (right x) (right x+1)) : right b ≤ right x ∧ right x < left a' ∧
    (x = b ∨ (x = b+1 ∧ b%2 = 1) ∨
     (x = b+1 ∧ IsD b ∧ IsX (right b) ∧ right x = right b+1) ∨
     (x = b+1 ∧ IsX b ∧ IsD (right b) ∧ right x = right b+2) ∨
     (x = b+2 ∧ IsD b ∧ right x = right b+3) ∨
     (x = b+2 ∧ IsY b ∧ IsD (right b) ∧ right x = right b+2)) := by
  have sh := (G.shape h l).resolve_left (by omega)
  obtain ⟨e,f,g⟩ := kinds sh
  have pl := P_mono (show a ≤ x by have := h.1.2.1; omega)
  have pr := P_mono (show x ≤ b+3 by omega)
  have la := left_grows (show 3 ≤ a by have := h.1.1; omega)
  have r : right b = P b+1 := rfl
  have rx : right x = P x+1 := rfl
  have la' : left a = P a-1 := rfl
  have top : P (b+3) ≤ P b+5 := by
    rcases g with ⟨g,_⟩ | ⟨g,_⟩ | ⟨g,_⟩ | ⟨g,_⟩ <;> obtain ⟨_,_,s,_⟩ := g <;> omega
  have n := (G.pad h l).after H G (x := right x) (by omega) (by omega) (by omega) no
  refine ⟨n.1,n.2,?_⟩
  rw [f] at n
  have j : x = b ∨ x = b+1 ∨ x = b+2 ∨ x = b+3 := by omega
  clear sh h pl pr la la' no lo hi top
  rcases j with j | j
  · exact Or.inl j
  refine Or.inr ?_
  rcases g with ⟨g,c,g'⟩ | ⟨g,c,g'⟩ | ⟨g,c,g'⟩ | ⟨g,c,g'⟩ <;> have g0 := g <;>
    obtain ⟨s1,s2,s3,_⟩ := g0 <;> rcases j with rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨rfl,g,g',by omega⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,g,by omega⟩)))
  · omega
  · exact Or.inl ⟨rfl,c⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,g,by omega⟩)))
  · omega
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,g,g',by omega⟩))
  · omega
  · omega
  · exact Or.inl ⟨rfl,c⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,g,g',by omega⟩)))
  · omega

/-- Offset three exits. -/
lemma right_three (h : Nx S a b a' b') (l : M ≤ a) (e : x = b+3) (hi : x < a')
    (no : ¬ S (right x) (right x+1)) : False := by
  obtain ⟨_,_,s⟩ := right_step H G h l (by omega) hi no
  rcases s with s | ⟨s,_⟩ | ⟨s,_⟩ | ⟨s,_⟩ | ⟨s,_⟩ | ⟨s,_⟩ <;> omega

lemma right_two (h : Nx S a b a' b') (l : M ≤ a) (e : x = b+2) (hi : x < a') (k : IsD b)
    (n1 : ¬ S (right x) (right x+1)) (n2 : ¬ S (right (right x)) (right (right x)+1)) :
    False := by
  have la := left_grows (show 3 ≤ a by have := h.1.1; omega)
  obtain ⟨_,v,s⟩ := right_step H G h l (by omega) hi n1
  rcases s with s | ⟨s,_⟩ | ⟨s,_⟩ | ⟨s,_⟩ | ⟨_,_,s⟩ | ⟨_,k',_⟩
  · omega
  · omega
  · omega
  · omega
  · exact right_three H G (G.pad h l) (by omega) s v n2
  · exact not_DY k k'

/-- A positive offset that never exits is one, in an odd gap. -/
lemma right_one (h : Nx S a b a' b') (l : M ≤ a) (lo : b < x) (hi : x < a')
    (no : ∀ s, ¬ S (right^[s] x) (right^[s] x+1)) : b%2 = 1 := by
  have la := left_grows (show 3 ≤ a by have := h.1.1; omega)
  have h1 := G.pad h l
  have h2 := G.pad h1 (by omega)
  have l2 := left_grows (show 3 ≤ left a by have := h.1.1; omega)
  obtain ⟨u1,v1,s1⟩ := right_step H G h l lo.le hi (no 1)
  rcases s1 with s | ⟨_,s⟩ | ⟨_,_,k,s⟩ | ⟨_,_,k,s⟩ | ⟨_,_,s⟩ | ⟨_,_,k,s⟩
  · omega
  · exact s
  · obtain ⟨u2,v2,s2⟩ := right_step H G h1 (by omega) u1 v1 (no 2)
    rcases s2 with e | ⟨_,e⟩ | ⟨_,k',_⟩ | ⟨_,_,k',e⟩ | ⟨_,k',_⟩ | ⟨_,k',_⟩
    · omega
    · have sh := (G.shape h1 (by omega)).resolve_left (by omega)
      rcases (kinds sh).2.2 with ⟨g,_⟩ | ⟨g,_⟩ | ⟨_,g,_⟩ | ⟨g,_⟩
      · exact (not_DX g k).elim
      · exact (not_DX g k).elim
      · omega
      · exact (not_XY k g).elim
    · exact (not_DX k' k).elim
    · exact (right_two H G h2 (by omega) e v2 k' (no 3) (no 4)).elim
    · exact (not_DX k' k).elim
    · exact (not_XY k k').elim
  · exact (right_two H G h1 (by omega) s v1 k (no 2) (no 3)).elim
  · exact (right_three H G h1 (by omega) s v1 (no 2)).elim
  · exact (right_two H G h1 (by omega) s v1 k (no 2) (no 3)).elim

lemma left_step (h : Nx S a b a' b') (l : M ≤ a) (lo : b < x) (hi : x ≤ a')
    (no : ¬ S (left x-1) (left x)) : right b < left x ∧ left x ≤ left a' ∧
    (x = b+4 ∨ (x = b+2 ∧ IsD b ∧ left x = right b+1) ∨ (IsD b ∧ b%2 = 0) ∨
     (IsX b ∧ b%2 = 0) ∨ (x = b+3 ∧ IsD b ∧ IsY (right b) ∧ left x = right b+3) ∨
     (x = b+3 ∧ IsY b ∧ IsD (right b) ∧ left x = right b+2)) := by
  have sh := (G.shape h l).resolve_left (by omega)
  obtain ⟨e,f,g⟩ := kinds sh
  have h1 := G.pad h l
  have pb := P_mono (show b+1 ≤ x by omega)
  have pa := P_mono (show a ≤ b by exact h.1.2.1)
  have ps := P_strictMono (show b < b+1 by omega)
  have r : right b = P b+1 := rfl
  have lx : left x = P x-1 := rfl
  have la' : left a = P a-1 := rfl
  have n : right b < left x := by
    by_contra! w
    exact no (H.sub _ _ _ _ h1.1.2.2.1 (by omega) (by omega) w)
  refine ⟨n,by have := P_mono hi; unfold left; omega,?_⟩
  have j : x = b+4 ∨ x = b+1 ∨ x = b+2 ∨ x = b+3 := by omega
  clear sh h h1 no lo hi pa la' ps pb
  rcases j with j | j
  · exact Or.inl j
  refine Or.inr ?_
  rcases g with ⟨g,c,g'⟩ | ⟨g,c,g'⟩ | ⟨g,c,g'⟩ | ⟨g,c,g'⟩
  · exact Or.inr (Or.inl ⟨g,c⟩)
  · have g0 := g
    obtain ⟨s1,s2,s3,_⟩ := g0
    rcases j with rfl | rfl | rfl
    · omega
    · exact Or.inl ⟨rfl,g,by omega⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,g,g',by omega⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨g,c⟩))
  · have g0 := g
    obtain ⟨s1,s2,s3,_⟩ := g0
    rcases j with rfl | rfl | rfl
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,g,g',by omega⟩)))

/-- Offset one from the right pad orbit exits. -/
lemma left_one (h : Nx S a b a' b') (l : M ≤ a) (e : x = b+1) (hi : x ≤ a')
    (no : ¬ S (left x-1) (left x)) : False := by
  have sh := (G.shape h l).resolve_left (by omega)
  have g := (kinds sh).2.2
  have q := (left_step H G h l (by omega) hi no).1
  have r : right b = P b+1 := rfl
  have lx : left x = P (b+1)-1 := by rw [e]; rfl
  rcases g with ⟨g,_⟩ | ⟨g,_⟩ | ⟨g,_⟩ | ⟨g,_⟩ <;> have s := g.1 <;> omega

/-- Offset two in an odd gap of the first word exits. -/
lemma left_two (h : Nx S a b a' b') (l : M ≤ a) (e : x = b+2) (hi : x ≤ a') (k : IsD b)
    (n1 : ¬ S (left x-1) (left x)) (n2 : ¬ S (left (left x)-1) (left (left x))) :
    False := by
  have la := left_grows (show 3 ≤ a by have := h.1.1; omega)
  have q := left_step H G h l (by omega) hi n1
  have r : right b = P b+1 := rfl
  have lx : left x = P (b+2)-1 := by rw [e]; rfl
  have s := k.2.1
  exact left_one H G (G.pad h l) (by omega) (show left x = right b+1 by omega) q.2.1 n2

lemma left_three (h : Nx S a b a' b') (l : M ≤ a) (lo : b < x) (hi : x < a')
    (no : ∀ s, ¬ S (left^[s] x-1) (left^[s] x)) : b%2 = 0 := by
  have la := left_grows (show 3 ≤ a by have := h.1.1; omega)
  have h1 := G.pad h l
  have h2 := G.pad h1 (by omega)
  have l2 := left_grows (show 3 ≤ left a by have := h.1.1; omega)
  have e := (kinds ((G.shape h l).resolve_left (by omega))).1
  obtain ⟨u1,v1,s1⟩ := left_step H G h l lo hi.le (no 1)
  rcases s1 with s | ⟨_,_,s⟩ | ⟨_,s⟩ | ⟨_,s⟩ | ⟨_,_,k,s⟩ | ⟨_,_,k,s⟩
  · omega
  · exact (left_one H G h1 (by omega) s v1 (no 2)).elim
  · exact s
  · exact s
  · obtain ⟨u2,v2,s2⟩ := left_step H G h1 (by omega) u1 v1 (no 2)
    rcases s2 with e | ⟨_,k',_⟩ | ⟨k',_⟩ | ⟨k',_⟩ | ⟨_,k',_⟩ | ⟨_,_,k',e⟩
    · omega
    · exact (not_DY k' k).elim
    · exact (not_DY k' k).elim
    · exact (not_XY k' k).elim
    · exact (not_DY k' k).elim
    · exact (left_two H G h2 (by omega) e v2 k' (no 3) (no 4)).elim
  · exact (left_two H G h1 (by omega) s v1 k (no 2) (no 3)).elim

omit H in
lemma Good.iter (h : Nx S a b a' b') (l : M ≤ a) (t : ℕ) : M ≤ left^[t] a ∧
    Nx S (left^[t] a) (right^[t] b) (left^[t] a') (right^[t] b') := by
  induction t with
  | zero => exact ⟨l,h⟩
  | succ t ih =>
    have := left_grows (show 3 ≤ left^[t] a by have := ih.2.1.1; omega)
    simp only [Function.iterate_succ_apply']
    exact ⟨by omega,G.pad ih.2 ih.1⟩

variable (A : ¬ Supply 3 3)
include A

/-- A gap that stays positive has no constant colour. -/
lemma no_constant (h : Nx S a b a' b') (l : M ≤ a) (pos : ∀ t, right^[t] b < left^[t] a') (e : ℕ) :
    ¬ ∀ t, right^[t] b%2 = e := by
  intro all
  refine nonperiodic (x := b) (q := 1) (fun s st => ?_) le_rfl 0 fun t _ => ?_
  · have n := (G.iter h l s).2
    exact n.cut H A (Nat.le_succ _) (by omega) (pos s) (n.1.1.trans n.1.2.1)
      (H.strong _ _ (Nat.le_succ _) st)
  · have a := all (t+1)
    have b := all t
    rw [Nat.mod_two_of_bodd] at a b
    rw [← b] at a
    generalize Nat.bodd (right^[t+1] _) = p at *
    generalize Nat.bodd (right^[t] _) = q at *
    revert a
    cases p <;> cases q <;> decide

/-- A site after a right orbit that never gains supply sits at the left end of its gap. -/
theorem right_edge (no : ∀ s, ¬ S (right^[s] x) (right^[s] x+1)) (h : Nx S a b a' b')
    (l : M ≤ a) (lo : a ≤ x) (hi : x < a') :
    x = b ∧ (∀ t, right^[t] b < left^[t] a') := by
  have a0 := h.after H G l lo (by omega) (no 0)
  have all (t : ℕ) : right^[t] b ≤ right^[t] x ∧ right^[t] x < left^[t] a' := by
    induction t with
    | zero => exact a0
    | succ t ih =>
      have g := G.iter h l t
      have := no (t+1)
      simp only [Function.iterate_succ_apply'] at this ⊢
      have := right_step H G g.2 g.1 ih.1 ih.2 this
      exact ⟨this.1,this.2.1⟩
  have pos (t : ℕ) : right^[t] b < left^[t] a' := (all t).1.trans_lt (all t).2
  refine ⟨?_,pos⟩
  by_contra ne
  have lt : b < x := by have := a0.1; omega
  have str (t : ℕ) : right^[t] b < right^[t] x := by
    induction t with
    | zero => exact lt
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      exact Nat.add_lt_add_right (P_strictMono ih) 1
  apply no_constant H G A h l pos 1
  intro t
  have g := G.iter h l t
  exact right_one H G g.2 g.1 (str t) (all t).2 fun s => by
    rw [← Function.iterate_add_apply]; exact no (s+t)

theorem left_edge (no : ∀ s, ¬ S (left^[s] x-1) (left^[s] x)) (h : Nx S a b a' b')
    (l : M ≤ a) (lo : a < x) (hi : x ≤ a') :
    x = a' ∧ (∀ t, right^[t] b < left^[t] a') := by
  have a0 : b < x := by
    by_contra! w
    exact no 0 (H.sub _ _ _ _ h.1.2.2.1 (show a ≤ x-1 by omega) (Nat.sub_le _ _) w)
  have all (t : ℕ) : right^[t] b < left^[t] x ∧ left^[t] x ≤ left^[t] a' := by
    induction t with
    | zero => exact ⟨a0,hi⟩
    | succ t ih =>
      have g := G.iter h l t
      have := no (t+1)
      simp only [Function.iterate_succ_apply'] at this ⊢
      have := left_step H G g.2 g.1 ih.1 ih.2 this
      exact ⟨this.1,this.2.1⟩
  have pos (t : ℕ) : right^[t] b < left^[t] a' := (all t).1.trans_le (all t).2
  refine ⟨?_,pos⟩
  by_contra ne
  have x3 : 3 ≤ x := by have := h.1.1; omega
  have str (t : ℕ) : left^[t] x < left^[t] a' := left_iter_mono x3 (by omega) t
  apply no_constant H G A h l pos 0
  intro t
  have g := G.iter h l t
  exact left_three H G g.2 g.1 (all t).1 (str t) fun s => by
    rw [← Function.iterate_add_apply]; exact no (s+t)
end

#print axioms right_edge
#print axioms left_edge
end Kol.Pairs
