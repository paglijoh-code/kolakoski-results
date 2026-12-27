import StopRuns
import EvenDouble
import AgeGraph

/-! # Marked returns along even-site paths (results/returns/path-turns): gaps and paths

`Gp M b` says that the four sites after cut b form a late gap between consecutive maximal strongly
supplied intervals. An eligible site without supply is the first or the last site of its gap, and
the choices along the path are read from the parities of the successive left ends. -/
namespace Kol.Turns
open List Function Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
open Kol.EndsTest Kol.RO Kol.FC Kol.MR
open Kol.Stop (Elig G turn go turn_iff G_go G_mem G_lt exactly_one letter_left Follows
  follows_const Runs rec_of_runs)

variable {M N B K a b c d e v x y : ℕ}

/-- A late gap of four sites. -/
def Gp (M b : ℕ) := ∃ a b', Nx Strong a b (b+4) b' ∧ M ≤ a

/-- A site e has strong supply. -/
def Site (e : ℕ) := Strong (e-1) e

lemma to_left (h : Elig e) : turn e = false ↔ Elig (left e) := turn_iff h false
lemma to_right (h : Elig e) : turn e = true ↔ Elig (right e) := turn_iff h true

/-- Supply passes along the path, with room on both sides. -/
lemma pass_both (h : Elig e) (s : Site e) : Site (left e) ∧ Site (right e) := by
  have e2 := h.two_lt
  have p := (letter_left (by omega) h.1 h.2.1).2
  have q := Strong.pad s (by omega) (by omega)
  have g := le_P (e-1)
  have l : left (e-1) = P (e-1)-1 := rfl
  have r : right e = P e+1 := rfl
  have l' : left e = P e-1 := rfl
  exact ⟨q.sub (by omega) (by omega) (by omega),q.sub (by omega) (by omega) (by omega)⟩

lemma pass (h : Elig e) (s : Site e) : Site (G e) := by
  unfold G
  split
  · exact (pass_both h s).1
  · exact (pass_both h s).2

lemma right_iter_ge (b t : ℕ) : b ≤ right^[t] b := (Nat.le_add_right _ _).trans (right_far' b t)

section
variable (H : Good Strong M)
include H

lemma Gp.shape (h : Gp M b) : Shape b (b+4) := by
  obtain ⟨a,b',n,l⟩ := h
  exact (H.shape n l).resolve_left (by omega)

lemma Gp.next (h : Gp M b) : Gp M (right b) := by
  have s := (kinds (h.shape H)).2.1
  obtain ⟨a,b',n,l⟩ := h
  have g := left_grows (show 3 ≤ a by have := n.1.1; omega)
  exact ⟨left a,right b',s ▸ H.pad n l,by omega⟩

lemma Gp.iter (h : Gp M b) (t : ℕ) : Gp M (right^[t] b) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [iterate_succ_apply']; exact ih.next H

omit H in
lemma Gp.no (A : ¬ Supply 3 3) (h : Gp M b) (lo : b < e) (hi : e ≤ b+4) : ¬ Site e := by
  obtain ⟨a,b',n,l⟩ := h
  exact n.cut sup_strong A (Nat.sub_le _ _) lo (by omega) (by have := n.1.1; have := n.1.2.1; omega)

omit H in
lemma Gp.ends (h : Gp M b) : 4 ≤ b ∧ M ≤ b ∧ Strong b b ∧ Strong (b+4) (b+4) := by
  obtain ⟨a,b',n,l⟩ := h
  have := n.1.1
  have ab := n.1.2.1
  exact ⟨by omega,by omega,Strong.sub n.1.2.2.1 ab le_rfl le_rfl,
    Strong.sub n.2.1.2.2.1 le_rfl le_rfl n.2.1.2.1⟩

/-- The letters and parities of a gap. -/
lemma Gp.table (h : Gp M b) : P (b+4) = P b+6 ∧
    (b%2 = 0 → P (b+3) = P b+5 ∧ k (b+1) = true) ∧
    (b%2 = 1 → P (b+1) = P b+1 ∧ k (b+2) = true) ∧
    ((IsD b ∧ (right b)%2 = b%2) ∨ (¬ IsD b ∧ IsD (right b))) := by
  obtain ⟨-,-,g⟩ := kinds (h.shape H)
  obtain ⟨-,-,g'⟩ := kinds ((h.next H).shape H)
  rcases g with ⟨d,e,n⟩ | ⟨d,e,n⟩ | ⟨d,e,n⟩ | ⟨d,e,n⟩
  · refine ⟨d.2.2.2,fun _ => ⟨d.2.2.1,two_at (b+2) rfl (by have := d.1; have := d.2.1; omega)⟩,
      fun _ => by omega,Or.inl ⟨d,?_⟩⟩
    rcases g' with ⟨d',_⟩ | ⟨d',_⟩ | ⟨_,q,_⟩ | ⟨d',_⟩
    · exact (not_DX d' n).elim
    · exact (not_DX d' n).elim
    · omega
    · exact (not_XY n d').elim
  · refine ⟨d.2.2.2,fun _ => by omega,
      fun _ => ⟨d.1,two_at (b+3) rfl (by have := d.2; omega)⟩,Or.inl ⟨d,?_⟩⟩
    rcases g' with ⟨d',_⟩ | ⟨d',_⟩ | ⟨d',_⟩ | ⟨_,q,_⟩
    · exact (not_DY d' n).elim
    · exact (not_DY d' n).elim
    · exact (not_XY d' n).elim
    · omega
  · exact ⟨d.2.2.2,fun _ => ⟨d.2.2.1,two_at (b+2) rfl (by have := d.1; have := d.2.1; omega)⟩,
      fun _ => by omega,Or.inr ⟨fun x => not_DX x d,n⟩⟩
  · exact ⟨d.2.2.2,fun _ => by omega,
      fun _ => ⟨d.1,two_at (b+3) rfl (by have := d.2; omega)⟩,Or.inr ⟨fun x => not_DY x d,n⟩⟩

lemma Gp.first (h : Gp M b) : Elig (b+1) ↔ b%2 = 1 ∧ (right b)%2 = 1 := by
  obtain ⟨-,-,o,-⟩ := h.table H
  have r : right b = P b+1 := rfl
  constructor
  · rintro ⟨e,-,p⟩
    have e := mod_of_bodd e
    have p := mod_of_bodd p
    simp only [Bool.cond_true,Bool.cond_false] at e p
    have := (o (by omega)).1
    omega
  · rintro ⟨u,w⟩
    have q := (o u).1
    refine ⟨?_,by rw [Nat.add_sub_cancel]; exact val_one q,?_⟩
    · have : (b+1)%2 = 0 := by omega
      rw [Nat.mod_two_of_bodd] at this
      cases z : (b+1).bodd
      · rfl
      · rw [z] at this; exact absurd this (by decide)
    · have : (P (b+1))%2 = 1 := by omega
      rw [Nat.mod_two_of_bodd] at this
      cases z : (P (b+1)).bodd
      · rw [z] at this; exact absurd this (by decide)
      · rfl

lemma Gp.last (h : Gp M b) : Elig (b+4) ↔ b%2 = 0 ∧ (right b)%2 = 0 := by
  obtain ⟨p4,o,-,-⟩ := h.table H
  have r : right b = P b+1 := rfl
  constructor
  · rintro ⟨e,-,p⟩
    have e := mod_of_bodd e
    have p := mod_of_bodd p
    simp only [Bool.cond_true,Bool.cond_false] at e p
    omega
  · rintro ⟨u,w⟩
    have q := (o u).1
    refine ⟨?_,by rw [show b+4-1 = b+3 by omega]; exact one_at (b+4) rfl (by omega),?_⟩
    · have : (b+4)%2 = 0 := by omega
      rw [Nat.mod_two_of_bodd] at this
      cases z : (b+4).bodd
      · rfl
      · rw [z] at this; exact absurd this (by decide)
    · have : (P (b+4))%2 = 1 := by omega
      rw [Nat.mod_two_of_bodd] at this
      cases z : (P (b+4)).bodd
      · rw [z] at this; exact absurd this (by decide)
      · rfl

/-- An eligible site in a gap is its first or its last site. -/
lemma Gp.edge (h : Gp M b) (E : Elig e) (lo : b < e) (hi : e ≤ b+4) :
    (e = b+1 ∧ b%2 = 1 ∧ (right b)%2 = 1) ∨ (e = b+4 ∧ b%2 = 0 ∧ (right b)%2 = 0) := by
  obtain ⟨-,z,o,-⟩ := h.table H
  have p := mod_of_bodd E.1
  simp only [Bool.cond_false] at p
  rcases (show e = b+1 ∨ e = b+2 ∨ e = b+3 ∨ e = b+4 by omega) with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl,(h.first H).mp E⟩
  · have := (z (by omega)).2
    rw [show b+1 = b+2-1 by omega,E.2.1] at this
    exact Bool.noConfusion this
  · have := (o (by omega)).2
    rw [show b+2 = b+3-1 by omega,E.2.1] at this
    exact Bool.noConfusion this
  · exact Or.inr ⟨rfl,(h.last H).mp E⟩

/-- If supply is still missing after the step, the step stays on the same side of the gap. -/
lemma Gp.stay (h : Gp M b) (E : Elig e) (lo : b < e) (hi : e ≤ b+4) (no : ¬ Site (G e)) :
    (e = b+1 ∧ b%2 = 1 ∧ (right b)%2 = 1 ∧ turn e = true ∧ G e = right b+1) ∨
    (e = b+4 ∧ b%2 = 0 ∧ (right b)%2 = 0 ∧ turn e = false ∧ G e = right b+4) := by
  obtain ⟨b4,-,s,s'⟩ := h.ends
  obtain ⟨p4,-,o,-⟩ := h.table H
  have r : right b = P b+1 := rfl
  have g := le_P b
  rcases h.edge H E lo hi with ⟨rfl,u,w⟩ | ⟨rfl,u,w⟩
  · have q := (o u).1
    have l : left (b+1) = P b := by show P (b+1)-1 = _; omega
    have r' : right (b+1) = right b+1 := by show P (b+1)+1 = _; omega
    cases t : turn (b+1)
    · refine absurd ?_ no
      rw [G_go t]
      show Site (left (b+1))
      rw [l]
      exact Strong.sub (s.pad (by omega) le_rfl) le_rfl (Nat.sub_le _ _) (Nat.le_succ _)
    · exact Or.inl ⟨rfl,u,w,rfl,by rw [G_go t]; exact r'⟩
  · have l : left (b+4) = right b+4 := by show P (b+4)-1 = _; omega
    cases t : turn (b+4)
    · exact Or.inr ⟨rfl,u,w,rfl,by rw [G_go t]; exact l⟩
    · refine absurd ?_ no
      rw [G_go t]
      show Strong (P (b+4)+1-1) (P (b+4)+1)
      exact Strong.sub (s'.pad (by omega) le_rfl) (by show P (b+4)-1 ≤ _; omega) (by omega) le_rfl

variable (A : ¬ Supply 3 3) (R : Rows Strong B)
include A

/-- The left ends of a chain of gaps do not have eventually constant parity. -/
lemma Gp.vary (h : Gp M b) (c : ℕ) : ∃ t, (right^[t] b)%2 ≠ c := by
  by_contra! w
  have h' := h
  obtain ⟨a,b',n,l⟩ := h
  refine no_constant sup_strong H A n l (fun t => ?_) c w
  have q : ∀ t, left^[t] (b+4) = right^[t] b+4 := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih]
      exact (kinds ((h'.iter H t).shape H)).2.1
  rw [q]; omega

/-- Both kinds of switch occur after every gap. -/
lemma Gp.switch (h : Gp M b) (c : ℕ) (hc : c < 2) :
    ∃ v ≥ b, Gp M v ∧ v%2 = c ∧ (right v)%2 = 1-c := by
  obtain ⟨s,hs⟩ := h.vary H A (1-c)
  have h' := h.iter H s
  have ex := h'.vary H A c
  classical
  have f := Nat.find_spec ex
  have m := fun i => @Nat.find_min _ _ ex i
  generalize Nat.find ex = t at f m
  cases t with
  | zero => rw [iterate_zero_apply] at f; omega
  | succ t =>
    refine ⟨right^[t] (right^[s] b),
      (right_iter_ge b s).trans (right_iter_ge _ t),h'.iter H t,?_,?_⟩
    · have := m t (Nat.lt_succ_self t); omega
    · rw [iterate_succ_apply'] at f; omega

/-- Three equal parities followed by the other one occur after every gap. -/
lemma Gp.three (h : Gp M b) : ∃ v ≥ b, Gp M v ∧ (right v)%2 = v%2 ∧
    (right (right v))%2 = v%2 ∧ (right (right (right v)))%2 ≠ v%2 := by
  by_contra! w
  have st (t : ℕ) (p : (right^[t+1] b)%2 = (right^[t] b)%2)
      (q : (right^[t+2] b)%2 = (right^[t] b)%2) : (right^[t+3] b)%2 = (right^[t] b)%2 := by
    simp only [iterate_succ_apply'] at p q ⊢
    exact w _ (right_iter_ge b t) (h.iter H t) p q
  have no (t : ℕ) (p : (right^[t+1] b)%2 = (right^[t] b)%2) :
      (right^[t+2] b)%2 ≠ (right^[t] b)%2 := by
    intro q
    obtain ⟨s,hs⟩ := (h.iter H t).vary H A ((right^[t] b)%2)
    refine hs ?_
    rw [← iterate_add_apply,Nat.add_comm]
    have all (s : ℕ) : (right^[t+s] b)%2 = (right^[t] b)%2 ∧
        (right^[t+s+1] b)%2 = (right^[t] b)%2 ∧ (right^[t+s+2] b)%2 = (right^[t] b)%2 := by
      induction s with
      | zero => exact ⟨rfl,p,q⟩
      | succ s ih =>
        obtain ⟨i,j,l⟩ := ih
        exact ⟨j,l,(st (t+s) (j.trans i.symm) (l.trans i.symm)).trans i⟩
    exact (all s).1
  have two (t : ℕ) : (right^[t+2] b)%2 ≠ (right^[t] b)%2 := by
    by_cases p : (right^[t+1] b)%2 = (right^[t] b)%2
    · exact no t p
    · have g := ((h.iter H t).table H).2.2.2
      have g' := ((h.iter H (t+1)).table H).2.2.2
      simp only [iterate_succ_apply'] at p g' ⊢
      rcases g with ⟨_,g⟩ | ⟨_,g⟩
      · exact absurd g p
      · rcases g' with ⟨_,g'⟩ | ⟨g',_⟩
        · omega
        · exact absurd g g'
  refine nonperiodic (x := b) (q := 4) (fun s q => ?_) (by omega) 0 fun t _ => ?_
  · exact (h.iter H s).no A (Nat.lt_succ_self _) (by omega) (by show Strong (right^[s] b+1-1) _; rwa [Nat.add_sub_cancel])
  · have a := two t
    have b' := two (t+2)
    have q : (right^[t+4] b)%2 = (right^[t] b)%2 := by
      rw [show t+2+2 = t+4 by omega] at b'; omega
    rw [Nat.mod_two_of_bodd,Nat.mod_two_of_bodd] at q
    generalize Nat.bodd (right^[t+4] b) = p at *
    generalize Nat.bodd (right^[t] b) = r at *
    revert q
    cases p <;> cases r <;> decide

include R

/-- Every late site without supply lies in a late gap that has a late preceding gap. -/
lemma late_gap (K : ℕ) : ∃ N, ∀ e ≥ N, ¬ Site e →
    ∃ y, Gp M y ∧ K ≤ y ∧ right y < e ∧ e ≤ right y+4 := by
  obtain ⟨N,hN⟩ := H.between
  obtain ⟨Z,hZ⟩ := roots A sup_strong R
  obtain ⟨T,hT⟩ := ends (S := Strong) (Z+left M+left K)
  refine ⟨N+T+5,fun e he no => ?_⟩
  obtain ⟨a,b,a',b',h,l,lo,hi⟩ := hN (e-1) (by omega)
  have i := h.after sup_strong H l lo (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
  have s := (kinds ((H.shape h l).resolve_left (by omega))).1
  have big : Z+left M+left K < a := by
    by_contra! g
    have := hT a b h.1 g
    omega
  obtain ⟨c,y,c',y',n,e1,e2,e3,e4⟩ := h.parent A sup_strong hZ (by omega)
  have mono {u : ℕ} (g : left u < a) : u ≤ c := by
    by_contra! w
    have := P_mono w.le
    unfold left at e1 g
    omega
  have cM := mono (u := M) (by omega)
  have cK := mono (u := K) (by omega)
  have pos : y < c' := by
    by_contra! g
    have := P_mono g
    unfold left at e3
    unfold right at e2
    omega
  obtain rfl := (kinds ((H.shape n cM).resolve_left (by omega))).1
  exact ⟨y,⟨c,y',n,cM⟩,cK.trans n.1.2.1,by omega,by omega⟩

end

/-- Under the row bound there is a dichotomy: every late interval of bounded width has strong
supply, or the gap analysis applies. -/
lemma cases_row (R : Rows Strong B) : (∀ L, ∃ Z, ∀ a b, Z ≤ a → a ≤ b → b ≤ a+L → Strong a b) ∨
    (¬ Supply 3 3 ∧ ∃ M, Good Strong M) := by
  by_cases A : Supply 3 3
  · exact Or.inl fun L => all_late A L
  · exact Or.inr ⟨A,good A sup_strong R⟩

/-- First claim: opposite choices at e and at G(e) give strong supply at G²(e). -/
theorem opposite (R : Rows Strong B) : ∃ N, ∀ e ≥ N, Elig e → turn e ≠ turn (G e) →
    Site (G (G e)) := by
  rcases cases_row R with h | ⟨A,M,H⟩
  · obtain ⟨Z,h⟩ := h 1
    refine ⟨Z+1,fun e l E _ => ?_⟩
    have a := G_lt E
    have b := G_lt (G_mem E)
    exact h _ _ (by omega) (by omega) (by omega)
  · obtain ⟨N,hN⟩ := late_gap H A R 0
    refine ⟨N,fun e l E t => ?_⟩
    by_contra no
    have n1 := fun s => no (pass (G_mem E) s)
    obtain ⟨y,g,-,lo,hi⟩ := hN e l (fun s => n1 (pass E s))
    have g := g.next H
    rcases g.stay H E lo hi n1 with ⟨-,-,-,u,v⟩ | ⟨-,-,-,u,v⟩
    · rcases (g.next H).stay H (G_mem E) (by omega) (by omega) no with ⟨-,-,-,u',-⟩ | ⟨w,-⟩
      · exact t (u.trans u'.symm)
      · omega
    · rcases (g.next H).stay H (G_mem E) (by omega) (by omega) no with ⟨w,-⟩ | ⟨-,-,-,u',-⟩
      · omega
      · exact t (u.trans u'.symm)

lemma G_iter (E : Elig e) (t : ℕ) : Elig (G^[t] e) ∧ e+t ≤ G^[t] e := by
  induction t with
  | zero => exact ⟨E,le_rfl⟩
  | succ t ih =>
    rw [iterate_succ_apply']
    have := G_lt ih.1
    exact ⟨G_mem ih.1,by omega⟩

lemma pass_iter (E : Elig e) (s : Site e) (t : ℕ) : Site (G^[t] e) := by
  induction t with
  | zero => exact s
  | succ t ih => rw [iterate_succ_apply']; exact pass (G_iter E t).1 ih

/-- A path that never changes its choice follows a constant string. -/
lemma follow_const (E : Elig e) {m : ℕ} {c : Bool} (h : ∀ i < m, turn (G^[i] e) = c) :
    Follows (replicate m c) e := by
  rw [follows_const]
  have all : ∀ i ≤ m, (go c)^[i] e = G^[i] e := fun i hi => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih (by omega),G_go (h i (by omega))]
  exact fun i hi => by rw [all i hi]; exact (G_iter E i).1

/-- Second claim: a uniform delay after which every path has strong supply. -/
theorem delay (R : Rows Strong B) : ∃ h, ∀ e, Elig e → ∀ j ≥ h, Site (G^[j] e) := by
  by_cases A : Supply 3 3
  · obtain ⟨Z,h⟩ := all_late A 1
    refine ⟨Z+1,fun e E j l => ?_⟩
    have := (G_iter E j).2
    exact h _ _ (by omega) (by omega) (by omega)
  obtain ⟨N,hN⟩ := opposite R
  have bd (c : Bool) : ∃ m, ∀ e, ¬ Follows (replicate m c) e := by
    by_contra! w
    exact A (Kol.Ages.twoThree (TailTwo.supply (rec_of_runs w)))
  obtain ⟨m,hm⟩ := bd false
  obtain ⟨n,hn⟩ := bd true
  refine ⟨N+(m+n)+2,fun e E j l => ?_⟩
  obtain ⟨E',f⟩ := G_iter E N
  -- a change of choice within bounded time
  have ch : ∃ i < m+n, turn (G^[i] (G^[N] e)) ≠ turn (G^[i+1] (G^[N] e)) := by
    by_contra! w
    have all : ∀ i ≤ m+n, turn (G^[i] (G^[N] e)) = turn (G^[N] e) := fun i hi => by
      induction i with
      | zero => rfl
      | succ i ih => rw [← w i (by omega),ih (by omega)]
    cases t : turn (G^[N] e)
    · exact hm _ (follow_const E' fun i hi => (all i (by omega)).trans t)
    · exact hn _ (follow_const E' fun i hi => (all i (by omega)).trans t)
  obtain ⟨i,hi,t⟩ := ch
  obtain ⟨E'',f'⟩ := G_iter E' i
  rw [iterate_succ_apply'] at t
  have s := pass_iter (G_mem (G_mem E'')) (hN _ (by omega) E'' t) (j-(N+i+2))
  rw [← iterate_succ_apply' G,← iterate_succ_apply' G,← iterate_add_apply,
    ← iterate_add_apply] at s
  rwa [show j-(N+i+2)+(i+1+1)+N = j by omega] at s

/-- The path that starts at site 10. -/
theorem from_ten : Elig 10 ∧ (range 5).map (fun j => G^[j] 10) = [10,14,22,32,46] := by
  decide +kernel

#print axioms opposite
#print axioms delay
end Kol.Turns
