import GapChanged

/-! gap-centres: late four-site gaps as a single predicate on their left cuts. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n m N M B i j u v a' b' L T K s : ℕ}

/-- A gap (e,e+4] between consecutive maximal strongly supplied intervals, late enough. -/
def V (M e : ℕ) := ∃ a a' b', Nx Strong a e a' b' ∧ M ≤ a ∧ e < a'

/-- The cut y is one of the three interior cuts of the gap at e. -/
def Ins (e y : ℕ) := e < y ∧ y < e+4

section
variable (G : Good Strong M)
include G

lemma V.next (h : V M e) : V M (right e) := by
  obtain ⟨a,a',b',n,l,p⟩ := h
  obtain ⟨n1,l1,s1⟩ := run_on G n l p 1
  exact ⟨_,_,_,n1,l1,by
    have q := shape_pos s1
    change left^[1] a' = right e+4 at q
    change right e < left^[1] a'
    omega⟩

lemma V.iter (h : V M e) (j : ℕ) : V M (right^[j] e) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [iterate_succ_apply']; exact ih.next G

lemma V.shape (h : V M e) : Shape e (e+4) := by
  obtain ⟨a,a',b',n,l,p⟩ := h
  have s := (run_on G n l p 0).2.2
  have s : Shape e a' := s
  rwa [shape_pos s] at s

lemma V.edge (h : V M e) : left (e+4) = right e+4 := (kinds (h.shape G)).2.1

lemma V.cases (h : V M e) : IsD e ∨ IsX e ∨ IsY e := by
  rcases (kinds (h.shape G)).2.2 with ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩ | ⟨d,_⟩
  · exact Or.inl d
  · exact Or.inl d
  · exact Or.inr (Or.inl d)
  · exact Or.inr (Or.inr d)

lemma V.steps (h : V M e) (d : IsD e) : ((e%2 = 0 ∧ IsX (right e)) ∨ (e%2 = 1 ∧ IsY (right e))) ∧
    right e%2 = e%2 ∧ IsD (right^[2] e) := by
  obtain ⟨a,a',b',n,l,p⟩ := h
  have t := three_steps G n l p d
  exact ⟨t.1,t.2.1,t.2.2.1⟩

lemma V.other (h : V M e) (d : ¬ IsD e) : IsD (right e) := by
  obtain ⟨a,a',b',n,l,p⟩ := h
  exact d_or_next G n l p d

lemma V.even (h : V M e) (d : IsD e) (i : ℕ) : IsD (right^[2*i] e) := by
  induction i with
  | zero => exact d
  | succ i ih =>
    rw [show 2*(i+1) = 2+2*i by omega,iterate_add_apply]
    exact ((h.iter G (2*i)).steps G ih).2.2

lemma V.unique (h : V M e) (g : V M c) (i : Ins e y) (j : Ins c y) : e = c := by
  have eh := shape_pos (show Shape e (e+4) from h.shape G)
  obtain ⟨a,a',b',n,l,p⟩ := h
  obtain ⟨a2,a2',b2',n2,l2,p2⟩ := g
  have s : Shape e a' := (run_on G n l p 0).2.2
  have s2 : Shape c a2' := (run_on G n2 l2 p2 0).2.2
  have q := shape_pos s
  have q2 := shape_pos s2
  have w1 := n.1.2.1
  have w2 := n2.1.2.1
  unfold Ins at i j
  rcases Nat.lt_trichotomy a a2 with g | rfl | g
  · rcases n.2.2.2 a2 c n2.1 with g' | g' <;> omega
  · exact n.1.first n2.1
  · rcases n2.2.2.2 a e n.1 with g' | g' <;> omega

variable (A : ¬ Supply 3 3)
include A

lemma V.fail (h : V M e) (i : e < y) (zy : z ≤ y) (j : z < e+4) (l : 4 ≤ z) : ¬ Strong z y := by
  obtain ⟨a,a',b',n,m,p⟩ := h
  have s : Shape e a' := (run_on G n m p 0).2.2
  have q := shape_pos s
  exact n.cut sup_strong A zy i (by omega) l

omit G in
/-- Late gaps have parents. -/
theorem V.back (R : Rows Strong B) : ∃ Z, ∀ e ≥ Z, V M e → ∃ c, V M c ∧ right c = e := by
  obtain ⟨N,hN⟩ := roots A sup_strong R
  obtain ⟨T,hT⟩ := ends (S := Strong) (N+right M+1)
  refine ⟨T+1,fun e he h => ?_⟩
  obtain ⟨a,a',b',n,l,p⟩ := h
  have la : N+right M+1 < a := by
    by_contra! g
    have := hT a e n.1 g
    omega
  obtain ⟨c,d,c',d',g,rfl,rfl,rfl,rfl⟩ := n.parent A sup_strong hN (by omega)
  refine ⟨d,⟨c,c',d',g,?_,?_⟩,rfl⟩
  · by_contra! q
    have := P_mono q.le
    unfold left right at la; omega
  · by_contra! q
    have := P_mono q
    unfold left right at p; omega

/-- A gap around the image of a cut under P, λ or ρ comes from a gap around the cut. -/
theorem V.pull (R : Rows Strong B) : ∃ Z, ∀ x y, Z ≤ x → V M x → Ins x y → ∀ z,
    y = P z ∨ y = left z ∨ y = right z → ∃ c, V M c ∧ right c = x ∧ Ins c z := by
  obtain ⟨Z,hZ⟩ := V.back A R
  refine ⟨Z,fun x y l h i z o => ?_⟩
  obtain ⟨c,g,rfl⟩ := hZ x l h
  refine ⟨c,g,rfl,?_⟩
  have ed := g.edge G
  unfold Ins at *
  constructor
  · by_contra! q
    have := P_mono q
    unfold left right at *; omega
  · by_contra! q
    have := P_mono q
    have := le_P (c+4)
    unfold left right at *; omega

omit G in
/-- The same through j expansion steps, for the gap alone. -/
theorem V.backs (R : Rows Strong B) (j : ℕ) : ∀ K, ∃ Z, ∀ e ≥ Z, V M e →
    ∃ c ≥ K, V M c ∧ right^[j] c = e := by
  induction j with
  | zero => exact fun K => ⟨K,fun e l h => ⟨e,l,h,rfl⟩⟩
  | succ j ih =>
    intro K
    obtain ⟨Z,hZ⟩ := V.back A R
    obtain ⟨Z1,h1⟩ := ih K
    refine ⟨max Z (right Z1),fun e l h => ?_⟩
    obtain ⟨c,g,rfl⟩ := hZ e (by omega) h
    have : Z1 ≤ c := by
      by_contra! q
      have := P_strictMono q
      have : right Z1 ≤ right c := (le_max_right _ _).trans l
      unfold right at this; omega
    obtain ⟨d,ld,g',rfl⟩ := h1 c this g
    exact ⟨d,ld,g',iterate_succ_apply' _ _ _⟩

omit A in
/-- Every late cut without strong supply is interior to a gap. -/
theorem V.at_fail : ∃ Z, ∀ y ≥ Z, ¬ Strong y y → ∃ e, V M e ∧ Ins e y := by
  obtain ⟨Z,hZ⟩ := G.between
  refine ⟨Z,fun y hy no => ?_⟩
  obtain ⟨a,b,a',b',n,l,lo,hi⟩ := hZ y hy
  have lt : b < y := by
    by_contra! g
    exact no (n.1.2.2.1.sub lo le_rfl g)
  have p : b < a' := by omega
  have s : Shape b a' := (run_on G n l p 0).2.2
  have := shape_pos s
  exact ⟨b,⟨a,a',b',n,l,p⟩,lt,by omega⟩

/-- Both parities appear within a fixed number of steps. -/
theorem V.runs : ∃ R, ∀ e, V M e → ∀ c : Bool, ∃ i < R, (right^[i] e).bodd = c := by
  obtain ⟨R,h⟩ := gap_runs A G
  refine ⟨R,fun e v c => ?_⟩
  obtain ⟨a,a',b',n,l,p⟩ := v
  exact h _ _ _ _ n l p c

/-- Both parities appear among the next few gaps 1221. -/
theorem V.digits : ∃ R, ∀ e, V M e → IsD e → ∀ c : Bool, ∃ i < R, (right^[2*i] e).bodd = c := by
  obtain ⟨R,h⟩ := V.runs G A
  refine ⟨R,fun e v d c => ?_⟩
  obtain ⟨i,hi,q⟩ := h e v c
  refine ⟨i/2,by omega,?_⟩
  rcases Nat.mod_two_eq_zero_or_one i with o | o
  · rwa [show 2*(i/2) = i by omega]
  · rw [← q]
    conv_rhs => rw [show i = 2*(i/2)+1 by omega,iterate_succ_apply']
    exact (bodd_mod ((v.iter G _).steps G (v.even G d _)).2.1).symm

omit G in
/-- Two late gaps are as far apart as wanted. -/
theorem V.apart (R : Rows Strong B) (L : ℕ) : ∃ Z, ∀ e c, Z ≤ e → e < c → V M e → V M c →
    e+L ≤ c := by
  obtain ⟨Z,hZ⟩ := long_arms A sup_strong R L
  obtain ⟨T,hT⟩ := ends (S := Strong) Z
  refine ⟨T+1,fun e c l lt h g => ?_⟩
  obtain ⟨a,a',b',n,_,p⟩ := h
  obtain ⟨a2,a2',b2',n2,_,p2⟩ := g
  have la : Z ≤ a := by
    by_contra! q
    have := hT a e n.1 q.le
    omega
  have w := (hZ _ _ _ _ n la).2
  have a12 : a < a2 := by
    by_contra! q
    rcases q.eq_or_lt with rfl | q
    · have := n.1.first n2.1; omega
    · have := n2.1.lt n.1 q; omega
  rcases n.2.2.2 a2 c n2.1 with q | q
  · omega
  · rcases q.eq_or_lt with rfl | q
    · have := n.2.1.first n2.1; omega
    · have := n.2.1.lt n2.1 q; omega
end

#print axioms V.pull
#print axioms V.backs
#print axioms V.at_fail
#print axioms V.digits
#print axioms V.apart
end Kol.Pairs
