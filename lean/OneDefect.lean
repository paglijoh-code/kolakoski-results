import OneChain
import OneSound
import StrongRows

/-! one-defect: the classification into eleven chains. -/
namespace Kol.One
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs Filter
variable {a b c d x y z n B N b' : ℕ}

section
variable (A : ¬ Supply 3 3) (R : Rows Supply B) (U : OneContact)

section
variable (G : ∀ u ≥ 5, GapBound u)
include A R G

/-- A list of gaps of total width at most three has a contact below it. -/
lemma strip_none (hx : 5 ≤ x) (s : Strip x b y b') (w : y ≤ b+3) : Lab none x y := by
  obtain ⟨e,f,n,r⟩ := s.next
  have ey : e ≤ y := by rcases r with r | r <;> omega
  have be : b ≤ e+1 := by have := s.close; rcases r with r | r <;> omega
  have near := s.near
  have xe := n.2.2.1
  rcases (G x hx b e f n (by omega) be).2 with q | q
  · rcases q.width A R with q | q <;> omega
  · have h0 := lab_zero (short_gap A R n (by omega) false)
    have h1 := lab_zero (short_gap A R n (by omega) true)
    unfold cost at q
    have : Lab none x e := by
      by_contra no
      rw [lab_zero no] at q; omega
    obtain ⟨lo,hi,g,u⟩ := this
    exact ⟨lo,hi,g,u.wide (by omega) le_rfl ey (by omega)⟩

include U in
/-- A list of gaps of total width at most four is a single gap. -/
lemma strip_one (hx : 5 ≤ x) (s : Strip x b y b') (w : y ≤ b+4) : Nx Supply x b y b' := by
  obtain ⟨e,f,n,r⟩ := s.next
  rcases r with ⟨rfl,rfl⟩ | ⟨ey,be,ef,fe,s'⟩
  · exact n
  exfalso
  have xe := n.2.2.1
  have bf := n.1.lt n.2.1 xe
  have near := s.near
  have one : Lab none x e := strip_none A R G hx ⟨n.1,n.2.1,xe,by omega,by omega,
    fun c d g l l' => s.root c d g l (by omega)⟩ (by omega)
  have two := strip_none A R G (by omega) s' (by omega)
  have := lab_add A R U (by omega) xe le_rfl ey.le near none
  have := lab_one one
  have := lab_one two
  have := lab_le none x y
  omega

include U in
/-- The chain of a first entry with small gaps up to a contact. -/
theorem first_chain (s : Strip a b (left a) b') (first : ∀ c d, Mx Supply c d → a ≤ c)
    (ha : 5 ≤ a) (n : ℕ)
    (h : ∀ t < n, right^[t] b < left^[t+1] a ∧ left^[t+1] a ≤ right^[t] b+4)
    (con : left^[n+1] a = right^[n] b ∨ left^[n+1] a+1 = right^[n] b) :
    Chain a b (left^[n+1] a-1) (right^[n] b+1) := by
  have e : b' = right b := s.last.first (s.first.pad A sup_supply)
  subst e
  have st : ∀ t ≤ n, Nx Supply (left^[t] a) (right^[t] b) (left^[t+1] a) (right^[t+1] b) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine strip_one A R U G ha s ?_
      rcases Nat.eq_zero_or_pos n with e | e
      · subst e; change left a = b ∨ left a+1 = b at con; change left a ≤ b+4; omega
      · have := (h 0 e).2
        simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using this
    | succ t ih =>
      intro l
      have g := ih (by omega)
      have p := h t (by omega)
      have c := child_strip A g (by rw [← Function.iterate_succ_apply' left]) p.1
      simp only [← Function.iterate_succ_apply' left,← Function.iterate_succ_apply' right] at c
      have := left_iter_ge (show 3 ≤ a by omega) (t+1)
      refine strip_one A R U G (by omega) c ?_
      rcases Nat.eq_or_lt_of_le l with e | e
      · subst e; omega
      · exact (h (t+1) e).2
  exact single_chain A s.first first n st (fun t l => (h t l).1) con
end

include A R in
/-- Without supply at cut 5 the first maximal interval is a root and starts a short list. -/
lemma first_entry (F : ¬ Supply 5 5) : ∃ a b, 6 ≤ a ∧ (b = a ∨ b = a+1) ∧
    Strip a b (left a) (right b) ∧ ∀ c d, Mx Supply c d → a ≤ c := by
  classical
  have ex : ∃ a b, Mx Supply a b := some_max A sup_supply R
  obtain ⟨b,m⟩ := Nat.find_spec ex
  have first : ∀ c d, Mx Supply c d → Nat.find ex ≤ c := fun c d g => Nat.find_min' ex ⟨d,g⟩
  generalize Nat.find ex = a at m first
  have a4 := m.1
  have ab := m.2.1
  have a6 : 6 ≤ a := by
    by_contra! l
    obtain rfl | rfl : a = 4 ∨ a = 5 := by omega
    · have p := (m.pad A sup_supply).2.2.1
      rw [show left 4 = 5 by decide] at p
      refine F (supply_sub p le_rfl le_rfl ?_)
      have := le_P b; unfold right; omega
    · exact F (supply_sub m.2.2.1 le_rfl le_rfl ab)
  have g := left_grows (show 3 ≤ a by omega)
  have ba : b ≤ a+1 := by
    by_contra! l
    obtain ⟨u,v,w,e,_⟩ := m.parent A sup_supply l
    have := first u v w
    have := left_grows (show 3 ≤ u by omega)
    omega
  refine ⟨a,b,a6,by omega,⟨m,m.pad A sup_supply,by omega,le_rfl,by omega,fun c d w l l' => ?_⟩,
    first⟩
  by_contra! o
  obtain ⟨u,v,w',e,_⟩ := w.parent A sup_supply o
  have := P_mono (first u v w')
  unfold left at e l'; omega

/-- The rows of the table: seed, cuts of the defect, word. -/
def table : List ((ℕ × ℕ) × (ℕ × ℕ) × List Bool) :=
  [((6,6),(15,17),[false,false]),((7,7),(27,29),[false,false]),((7,8),(12,14),[false,false]),
   ((8,8),(32,34),[true,false]),((8,9),(22,25),[false,true,false]),
   ((9,9),(993,995),[false,false]),((10,11),(41,44),[true,false,true]),
   ((11,12),(70,73),[false,true,false])]

def table5 : List ((ℕ × ℕ) × (ℕ × ℕ) × List Bool) :=
  [((5,5),(7,9),[true,true]),((4,4),(5,8),[true,false,true]),((4,5),(4,6),[false,true])]

theorem table_words : ∀ r ∈ table5++table, seg r.2.1.1 r.2.1.2 = r.2.2 := by decide +kernel

include A R U in
/-- The eight rows without supply at cut 5. -/
theorem eight (F : ¬ Supply 5 5) :
    ∃ r ∈ table, Chain r.1.1 r.1.2 r.2.1.1 r.2.1.2 := by
  obtain ⟨N,hN⟩ := roots A sup_supply R
  have G : ∀ u ≥ 5, GapBound u := fun u h => gap_bound A R U hN h
  obtain ⟨a,b,a6,ab,s,first⟩ := first_entry A R F
  have w := (list_bound A R U (by omega) (fun u h => G u (by omega)) s).1
  have := cost_le a (left a)
  have := P_extra a
  have mem := search A R U G a6 (by unfold left at *; omega) ab s
  have go := fun n => first_chain A R U G s first (by omega) n
  simp only [left8,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨((6,6),(15,17),[false,false]),by decide,go 2 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨((7,7),(27,29),[false,false]),by decide,go 3 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨((7,8),(12,14),[false,false]),by decide,go 1 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨((8,8),(32,34),[true,false]),by decide,go 3 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨((8,9),(22,25),[false,true,false]),by decide,
      go 2 (by decide +kernel) (by decide +kernel)⟩
  · have g := go 11 (by decide +kernel) (by decide +kernel)
    rw [show left^[11+1] 9-1 = 993 by decide +kernel,
      show right^[11] 9+1 = 995 by decide +kernel] at g
    exact ⟨((9,9),(993,995),[false,false]),by decide,g⟩
  · exact ⟨((10,11),(41,44),[true,false,true]),by decide,
      go 3 (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨((11,12),(70,73),[false,true,false]),by decide,
      go 4 (by decide +kernel) (by decide +kernel)⟩
end

/-- At most one defect, counted by location. -/
def AtMostOne := ∀ x z x' z', Short x z → Short x' z' → x = x' ∧ z = z'

lemma AtMostOne.contact (A : ¬ Supply 3 3) (h : AtMostOne) : OneContact := by
  intro a b a' b' c d c' d' g g'
  have e := h _ _ _ _ (g.short A) (g'.short A)
  obtain rfl : b = d := by omega
  exact g.1.1.last g'.1.1

/-- The first interval without supply at cut 5: a root, with explicit bounds. -/
theorem entry_bounds (A : ¬ Supply 3 3)
    (L : liminf (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop < ⊤) (h : AtMostOne)
    (F : ¬ Supply 5 5) : ∃ a b, Mx Supply a b ∧ (∀ c d, Mx Supply c d → a ≤ c) ∧
      (b = a ∨ b = a+1) ∧ 6 ≤ a ∧ a ≤ 482 ∧ b < left a ∧ left a ≤ b+158 := by
  obtain ⟨B,R⟩ := supply_rows (ENNReal.coe_toNNReal L.ne).symm
  have U := h.contact A
  obtain ⟨N,hN⟩ := roots A sup_supply R
  obtain ⟨a,b,a6,ab,s,first⟩ := first_entry A R F
  have w := (list_bound A R U (by omega) (fun u h => gap_bound A R U hN (by omega)) s).1
  have := cost_le a (left a)
  have := P_extra a
  have p6 := SQ.P_add_ge a6
  rw [show P 6 = 9 by decide] at p6
  exact ⟨a,b,s.first,first,ab,a6,by unfold left at *; omega,by unfold left; omega,by omega⟩

/-- The theorem of the note. -/
theorem one_defect (A : ¬ Supply 3 3)
    (L : liminf (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop < ⊤) (h : AtMostOne) :
    (Supply 5 5 ∧ ∃ r ∈ table5, Chain r.1.1 r.1.2 r.2.1.1 r.2.1.2) ∨
    (¬ Supply 5 5 ∧ ∃ r ∈ table, Chain r.1.1 r.1.2 r.2.1.1 r.2.1.2) := by
  by_cases s : Supply 5 5
  · refine Or.inl ⟨s,?_⟩
    rcases five A s with g | g | g
    · exact ⟨((5,5),(7,9),[true,true]),by decide,g.2⟩
    · exact ⟨((4,4),(5,8),[true,false,true]),by decide,g.2⟩
    · exact ⟨((4,5),(4,6),[false,true]),by decide,g.2⟩
  · obtain ⟨B,R⟩ := supply_rows (ENNReal.coe_toNNReal L.ne).symm
    exact Or.inr ⟨s,eight A R (h.contact A) s⟩

/-- Exactly one defect. -/
theorem exactly_one (A : ¬ Supply 3 3)
    (L : liminf (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop < ⊤) (h : AtMostOne) :
    ∃! p : ℕ × ℕ, Short p.1 p.2 := by
  have key {p q x z : ℕ} (c : Chain p q x z) : ∃! p : ℕ × ℕ, Short p.1 p.2 :=
    ⟨(x,z),(c.defect x z).mpr ⟨rfl,rfl⟩,fun y hy => Prod.ext_iff.mpr ((c.defect _ _).mp hy)⟩
  rcases one_defect A L h with ⟨_,_,_,c⟩ | ⟨_,_,_,c⟩ <;> exact key c

#print axioms table_words
#print axioms entry_bounds
#print axioms one_defect
#print axioms exactly_one
end Kol.One
