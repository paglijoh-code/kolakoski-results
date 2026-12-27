import TurnGap
import CxK

/-! # Marked returns along even-site paths: three local tests (results/returns/path-turns) -/
namespace Kol.Turns
open List Function Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
open Kol.EndsTest Kol.RO Kol.FC Kol.MR
open Kol.Stop (Elig G turn go turn_iff G_go G_mem G_lt exactly_one letter_left)

variable {M N B K a b c d e v x y z : ℕ}

lemma bodd_even (h : x%2 = 0) : x.bodd = false := by
  rw [Nat.mod_two_of_bodd] at h
  cases z : x.bodd
  · rfl
  · rw [z] at h; exact absurd h (by decide)

lemma bodd_odd (h : x%2 = 1) : x.bodd = true := by
  rw [Nat.mod_two_of_bodd] at h
  cases z : x.bodd
  · rw [z] at h; exact absurd h (by decide)
  · rfl

/-- Third claim: the centre of a late 22122 has strong supply as a single letter. -/
theorem centre (R : Rows Strong B) : ∃ N, ∀ x ≥ N,
    seg x (x+5) = [true,true,false,true,true] → Site (x+3) := by
  rcases cases_row R with h | ⟨A,M,H⟩
  · obtain ⟨Z,h⟩ := h 1
    exact ⟨Z,fun x l _ => h _ _ (by omega) (by omega) (by omega)⟩
  · obtain ⟨N,hN⟩ := late_gap H A R 2
    refine ⟨N,fun x l w => ?_⟩
    by_contra no
    obtain ⟨y,g,y2,lo,hi⟩ := hN (x+3) (by omega) no
    rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
      seg_cons (by omega)] at w
    simp only [List.cons.injEq] at w
    obtain ⟨w0,w1,w2,w3,w4,-⟩ := w
    have r : right y = P y+1 := rfl
    have p4 := (g.table H).1
    have py := le_P y
    -- the sites next to a gap differ from the next ones
    have before : k (P y) ≠ k (P y-1) := by
      rw [k_P,SQ.k_pred_P (by omega)]; cases y.bodd <;> decide
    have after : k (P (y+4)) ≠ k (P (y+4)-1) := by
      rw [k_P,SQ.k_pred_P (by omega)]; cases (y+4).bodd <;> decide
    have s := ((g.next H).shape H)
    generalize right y = b at *
    have q := (kinds s).2.2
    have D (d : IsD b) : k b = false ∧ k (b+1) = true ∧ k (b+2) = true ∧ k (b+3) = false :=
      ⟨val_one d.1,two_at (b+2) rfl (by have := d.1; have := d.2.1; omega),
        two_at (b+3) rfl (by have := d.2; omega),one_at (b+4) rfl (by have := d.2.2; omega)⟩
    rcases (show x+2 = b ∨ x+2 = b+1 ∨ x+2 = b+2 ∨ x+2 = b+3 by omega) with e | e | e | e
    · rw [show P y = x+1 by omega,show x+1-1 = x by omega,w0,w1] at before
      exact before rfl
    · rcases s.1 with f | f | f
      · have := (D (isD f).2).2.1; rw [← e,w2] at this; exact Bool.noConfusion this
      · obtain ⟨-,-,f,-⟩ := (four_letters f).2; rw [← show x+1+1+1 = b+2 by omega,w3] at f
        exact Bool.noConfusion f
      · obtain ⟨f,-⟩ := (four_letters f).2
        have z : x+1 = b := by omega
        rw [← z,w1] at f; exact Bool.noConfusion f
    · rcases s.1 with f | f | f
      · have := (D (isD f).2).2.2.1; rw [← e,w2] at this; exact Bool.noConfusion this
      · obtain ⟨-,-,-,-,f⟩ := four_letters f
        have z : x+3 = b+3 := by omega
        rw [← z,w3] at f; exact Bool.noConfusion f
      · obtain ⟨-,-,-,f,-⟩ := four_letters f; rw [← e,w2] at f; exact Bool.noConfusion f
    · rw [show P (y+4) = x+4 by omega,show x+4-1 = x+3 by omega,w3,w4] at after
      exact after rfl

/-! ## Predecessors -/

/-- Site y is a singleton 2. -/
def Single (y : ℕ) := 3 ≤ y ∧ k (y-1) = true ∧ k (y-2) = false ∧ k y = false

/-- A singleton 2 is the run emitted by an eligible site. -/
lemma single_iff : Single y ↔ ∃ r ≥ 3, P r = y ∧ r.bodd = false ∧ k (r-1) = false := by
  constructor
  · rintro ⟨y3,a,b,c⟩
    obtain ⟨r,-,e⟩ := Kol.CX.boundary (a := y-1) (by rw [Nat.sub_add_cancel (by omega),a,c]; decide)
    rw [Nat.sub_add_cancel (by omega)] at e
    have r3 : 3 ≤ r := by
      by_contra! w
      have := P_mono (show r ≤ 2 by omega)
      have : P 2 = 3 := by decide
      have : r = 2 ∨ r ≤ 1 := by omega
      rcases this with rfl | t
      · rw [show y = 3 by omega] at b; exact absurd b (by decide)
      · have := P_mono t
        have : P 1 = 1 := by decide
        omega
    refine ⟨r,r3,e,by rw [← k_P,e]; exact c,?_⟩
    cases t : k (r-1)
    · rfl
    · have := (prev_double r (by omega)).mp t
      rw [e,a,b] at this
      exact Bool.noConfusion this
  · rintro ⟨r,r3,rfl,b,l⟩
    have := le_P r
    refine ⟨by omega,by rw [SQ.k_pred_P (by omega),b]; rfl,?_,by rw [k_P,b]⟩
    cases t : k (P r-2)
    · rfl
    · have := (prev_double r (by omega)).mpr (by rw [t,SQ.k_pred_P (by omega),b]; rfl)
      rw [l] at this
      exact Bool.noConfusion this

/-- An eligible site has a predecessor exactly when an adjacent 2 is a singleton. -/
theorem pred_iff (E : Elig y) : (∃ x, Elig x ∧ G x = y) ↔ Single (y-1) ∨ Single (y+1) := by
  have y2 := E.two_lt
  have ye := mod_of_bodd E.1
  simp only [Bool.cond_false] at ye
  constructor
  · rintro ⟨x,X,rfl⟩
    have x2 := X.two_lt
    have s : Single (P x) := single_iff.mpr ⟨x,by omega,rfl,X.1,X.2.1⟩
    have := le_P x
    unfold G
    split
    · exact Or.inr (by rwa [show left x+1 = P x by show P x-1+1 = _; omega])
    · exact Or.inl s
  · intro s
    rcases s with s | s
    · obtain ⟨r,r3,e,b,l⟩ := single_iff.mp s
      have X : Elig r := ⟨b,l,bodd_odd (by omega)⟩
      have z : right r = y := by show P r+1 = _; omega
      have t : turn r = true := (to_right X).mpr (z ▸ E)
      exact ⟨r,X,(G_go t).trans z⟩
    · obtain ⟨r,r3,e,b,l⟩ := single_iff.mp s
      have X : Elig r := ⟨b,l,bodd_odd (by omega)⟩
      have z : left r = y := by show P r-1 = _; omega
      have t : turn r = false := (to_left X).mpr (z ▸ E)
      exact ⟨r,X,(G_go t).trans z⟩

/-- The two adjacent 2s are never both singletons. -/
theorem not_both (E : Elig y) : ¬ (Single (y-1) ∧ Single (y+1)) := by
  rintro ⟨s,t⟩
  have y2 := E.two_lt
  obtain ⟨r,r3,e,b,l⟩ := single_iff.mp s
  obtain ⟨u,-,e',b',-⟩ := single_iff.mp t
  have ru : r < u := by by_contra! w; have := P_mono w; omega
  have be := mod_of_bodd b
  have be' := mod_of_bodd b'
  simp only [Bool.cond_false] at be be'
  have g := P_mono (show r+2 ≤ u by omega)
  have a1 : P r < P (r+1) := P_lt_succ r
  have a2 : P (r+1) < P (r+2) := P_lt_succ (r+1)
  have c0 : k r = false := val_one (by omega)
  have c1 : k (r+1) = false := one_at (r+2) rfl (by omega)
  rcases no_111 (r-1) with h | h | h
  · rw [l] at h; exact Bool.noConfusion h
  · rw [Nat.sub_add_cancel (by omega),c0] at h; exact Bool.noConfusion h
  · rw [show r-1+2 = r+1 by omega,c1] at h; exact Bool.noConfusion h

/-- Hence the predecessor is unique. -/
theorem pred_unique (X : Elig x) (Z : Elig z) (h : G x = G z) : x = z := by
  have x2 := X.two_lt
  have z2 := Z.two_lt
  have s : Single (P x) := single_iff.mpr ⟨x,by omega,rfl,X.1,X.2.1⟩
  have t : Single (P z) := single_iff.mpr ⟨z,by omega,rfl,Z.1,Z.2.1⟩
  have E := G_mem X
  have px := le_P x
  have pz := le_P z
  have key : P x = P z := by
    have n := not_both E
    have hx : G x = P x-1 ∨ G x = P x+1 := by
      unfold G; split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hz : G z = P z-1 ∨ G z = P z+1 := by
      unfold G; split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hx with u | u <;> rcases hz with w | w
    · omega
    · refine (n ⟨?_,?_⟩).elim
      · rwa [show G x-1 = P z by omega]
      · rwa [show G x+1 = P x by omega]
    · refine (n ⟨?_,?_⟩).elim
      · rwa [show G x-1 = P x by omega]
      · rwa [show G x+1 = P z by omega]
    · omega
  rcases Nat.lt_trichotomy x z with l | l | l
  · have := P_lt_iff.mpr l; omega
  · exact l
  · have := P_lt_iff.mpr l; omega

/-! ## The tests -/

/-- Site e is the second site of a 11221 (`c = false`) or the fourth site of a 12211. -/
def Spot (c : Bool) (e : ℕ) := ∃ x, (c = false ∧ e = x+2 ∧ seg x (x+5) = [false,false,true,true,false]) ∨
  (c = true ∧ e = x+4 ∧ seg x (x+5) = [false,true,true,false,false])

/-- Site e is the last 1 of a 1122 (`c = false`) or the first 1 of a 2211. -/
def Short (c : Bool) (e : ℕ) := ∃ x, (c = false ∧ e = x+2 ∧ seg x (x+4) = [false,false,true,true]) ∨
  (c = true ∧ e = x+3 ∧ seg x (x+4) = [true,true,false,false])

lemma five {p q r s t : Bool} : seg x (x+5) = [p,q,r,s,t] ↔
    k x = p ∧ k (x+1) = q ∧ k (x+2) = r ∧ k (x+3) = s ∧ k (x+4) = t := by
  rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
      seg_cons (by omega),seg_self]
  simp only [List.cons.injEq,and_true]

lemma four {p q r s : Bool} : seg x (x+4) = [p,q,r,s] ↔
    k x = p ∧ k (x+1) = q ∧ k (x+2) = r ∧ k (x+3) = s := by
  rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_self]
  simp only [List.cons.injEq,and_true]

lemma Spot.short {c : Bool} (h : Spot c e) : Short c e := by
  obtain ⟨x,⟨rfl,rfl,w⟩ | ⟨rfl,rfl,w⟩⟩ := h
  · obtain ⟨a,b,c,d,-⟩ := five.mp w
    exact ⟨x,Or.inl ⟨rfl,rfl,four.mpr ⟨a,b,c,d⟩⟩⟩
  · obtain ⟨-,a,b,c,d⟩ := five.mp w
    exact ⟨x+1,Or.inr ⟨rfl,rfl,four.mpr ⟨a,b,c,d⟩⟩⟩

/-- Neither spot has a predecessor. -/
theorem Short.no_pred {c : Bool} (E : Elig e) (h : Short c e) : ¬ ∃ x, Elig x ∧ G x = e := by
  rw [pred_iff E]
  obtain ⟨x,⟨-,rfl,w⟩ | ⟨-,rfl,w⟩⟩ := h
  · obtain ⟨a,b,c,d⟩ := four.mp w
    rintro (⟨-,q,-⟩ | ⟨-,-,-,q⟩)
    · rw [show x+2-1-1 = x by omega,a] at q; exact Bool.noConfusion q
    · rw [show x+2+1 = x+3 by omega,d] at q; exact Bool.noConfusion q
  · obtain ⟨a,b,c,d⟩ := four.mp w
    rintro (⟨-,-,q,-⟩ | ⟨-,q,-⟩)
    · rw [show x+3-1-2 = x by omega,a] at q; exact Bool.noConfusion q
    · rw [show x+3+1-1 = x+3 by omega,d] at q; exact Bool.noConfusion q

/-- The letters of a gap 1221. -/
lemma word_D (d : IsD b) : k b = false ∧ k (b+1) = true ∧ k (b+2) = true ∧
    k (b+3) = false := by
  obtain ⟨d1,d2,d3,d4⟩ := d
  exact ⟨val_one d1,two_at (b+2) rfl (by omega),two_at (b+3) rfl (by omega),
    one_at (b+4) rfl (by omega)⟩

section
variable (H : Good Strong M)
include H

/-- A switch of parity puts an eligible site of the next gap on a spot. -/
lemma Gp.spot (h : Gp M v) :
    (v%2 = 0 → (right v)%2 = 1 → Elig (right v+1) ∧ Spot false (right v+1)) ∧
    (v%2 = 1 → (right v)%2 = 0 → Elig (right v+4) ∧ Spot true (right v+4)) := by
  have r : right v = P v+1 := rfl
  have g := h.next H
  have p4 := (h.table H).1
  have pv := le_P v
  have v4 := h.ends.1
  have d (u : (right v)%2 ≠ v%2) : IsD (right v) ∧ (right (right v))%2 = (right v)%2 := by
    rcases (h.table H).2.2.2 with ⟨_,q⟩ | ⟨_,q⟩
    · exact absurd q u
    · refine ⟨q,?_⟩
      rcases (g.table H).2.2.2 with ⟨_,s⟩ | ⟨n,_⟩
      · exact s
      · exact absurd q n
  constructor
  · intro a b
    obtain ⟨d,e⟩ := d (by omega)
    obtain ⟨w0,w1,w2,w3⟩ := word_D d
    refine ⟨(g.first H).mpr ⟨b,by omega⟩,P v,Or.inl ⟨rfl,by omega,five.mpr ⟨?_,?_⟩⟩⟩
    · rw [k_P]; exact bodd_even a
    · rw [r] at w0 w1 w2 w3
      exact ⟨w0,w1,w2,w3⟩
  · intro a b
    obtain ⟨d,e⟩ := d (by omega)
    obtain ⟨w0,w1,w2,w3⟩ := word_D d
    refine ⟨(g.last H).mpr ⟨b,by omega⟩,right v,Or.inr ⟨rfl,rfl,five.mpr ⟨w0,w1,w2,w3,?_⟩⟩⟩
    rw [show right v+4 = P (v+4)-1 by omega,SQ.k_pred_P (by omega),bodd_odd (by omega)]
    rfl

/-- In a gap whose predecessor has the same parity, the eligible edge site has a predecessor. -/
lemma Gp.has_pred (h : Gp M y) (E : Elig e) (lo : right y < e) (hi : e ≤ right y+4)
    (s : (right y)%2 = y%2) : ∃ x, Elig x ∧ G x = e := by
  have r : right y = P y+1 := rfl
  obtain ⟨p4,-,o,-⟩ := h.table H
  rcases (h.next H).edge H E lo hi with ⟨rfl,u,w⟩ | ⟨rfl,u,w⟩
  · have q := (o (by omega)).1
    have X := (h.first H).mpr ⟨by omega,u⟩
    have z : right (y+1) = right y+1 := by show P (y+1)+1 = _; omega
    exact ⟨y+1,X,(G_go ((to_right X).mpr (z ▸ E))).trans z⟩
  · have X := (h.last H).mpr ⟨by omega,u⟩
    have z : left (y+4) = right y+4 := by show P (y+4)-1 = _; omega
    exact ⟨y+4,X,(G_go ((to_left X).mpr (z ▸ E))).trans z⟩

end

/-- Every late eligible site without predecessor has strong supply, unless it is on a spot. -/
theorem no_pred (R : Rows Strong B) : ∃ N, ∀ e ≥ N, Elig e → (¬ ∃ x, Elig x ∧ G x = e) →
    (∀ c, ¬ Spot c e) → Site e := by
  rcases cases_row R with h | ⟨A,M,H⟩
  · obtain ⟨Z,h⟩ := h 1
    exact ⟨Z+1,fun e l _ _ _ => h _ _ (by omega) (by omega) (by omega)⟩
  · obtain ⟨N,hN⟩ := late_gap H A R 0
    refine ⟨N,fun e l E p s => ?_⟩
    by_contra no
    obtain ⟨y,g,-,lo,hi⟩ := hN e l no
    by_cases q : (right y)%2 = y%2
    · exact p (g.has_pred H E lo hi q)
    · rcases (g.next H).edge H E lo hi with ⟨rfl,u,w⟩ | ⟨rfl,u,w⟩
      · exact s false ((g.spot H).1 (by omega) u).2
      · exact s true ((g.spot H).2 (by omega) u).2

/-- The first condition of the tests: every late site has strong supply. -/
def All := ∃ N, ∀ e ≥ N, Site e

/-- A test at the eligible sites in given positions. -/
def Test (T : ℕ → Prop) := ∃ N, ∀ e ≥ N, Elig e → T e → Site e

/-- The two tests at path starts, in the long and in the short form. -/
theorem tests (R : Rows Strong B) :
    [All,Test (Spot false),Test (Spot true),Test (Short false),Test (Short true)].TFAE := by
  have down (T : ℕ → Prop) : All → Test T := fun ⟨N,h⟩ => ⟨N,fun e l _ _ => h e l⟩
  have weak (c : Bool) : Test (Short c) → Test (Spot c) :=
    fun ⟨N,h⟩ => ⟨N,fun e l E s => h e l E s.short⟩
  have up (c : Bool) : Test (Spot c) → All := by
    rintro ⟨N,h⟩
    rcases cases_row R with h | ⟨A,M,H⟩
    · obtain ⟨Z,h⟩ := h 1
      exact ⟨Z+1,fun e l => h _ _ (by omega) (by omega) (by omega)⟩
    · obtain ⟨L,hL⟩ := late_gap H A R N
      refine ⟨L,fun e l => ?_⟩
      by_contra no
      obtain ⟨y,g,yN,-,-⟩ := hL e l no
      obtain ⟨v,vy,gv,p,q⟩ := g.switch H A (if c then 1 else 0) (by split <;> decide)
      have rv := right_iter_ge v 1
      change v ≤ right v at rv
      cases c
      · obtain ⟨E,s⟩ := (gv.spot H).1 p q
        exact (gv.next H).no A (by omega) (by omega) (h _ (by omega) E s)
      · obtain ⟨E,s⟩ := (gv.spot H).2 p q
        exact (gv.next H).no A (by omega) le_rfl (h _ (by omega) E s)
  tfae_have 1 → 4 := down _
  tfae_have 1 → 5 := down _
  tfae_have 4 → 2 := weak _
  tfae_have 5 → 3 := weak _
  tfae_have 2 → 1 := up _
  tfae_have 3 → 1 := up _
  tfae_finish

#print axioms centre
#print axioms pred_iff
#print axioms pred_unique
#print axioms no_pred
#print axioms tests
end Kol.Turns
