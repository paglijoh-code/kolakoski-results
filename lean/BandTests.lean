import BandCost

/-! Three conventions for marked returns agree on a single chain
(results/returns/meeting-defects, the eleven single chains). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
variable {a b d c g h i j l m n p q r s t u v w x y z D E F N : ℕ}

/-- Copies of a marked word at any other cut, earlier or later. -/
def Other (s t : ℕ) := ∀ q, ∃ y ≠ s, seg y (y+(t-s)) = seg s t ∧ phs q y = phs q s

lemma supply_three : Supply 3 3 ↔ ∀ q, ∃ y > 3, phs q y = phs q 3 := by
  constructor
  · intro h q
    obtain ⟨D,s⟩ := h q
    exact ⟨3+D,by have := s.pos; omega,s.bits.symm⟩
  · intro h q
    obtain ⟨y,hy,e⟩ := h q
    exact ⟨y-3,by omega,by rw [seg_self,seg_self],by
      rw [show 3+(y-3) = y by omega,e]⟩

lemma cut3_iff : Cut3 ↔ ¬ Supply 3 3 := by
  rw [supply_three]; unfold Cut3; push Not; rfl

lemma strong_band (C : Chain a d) (i : ℕ) : Strong (L a i) (R a d i) := by
  have ha : 3 ≤ a := by have := C.lo; omega
  induction i with
  | zero => exact C.late
  | succ i ih =>
    rw [Ls,Rs]
    exact ih.pad (by have := LL ha i; omega) (LR a d i)

lemma whole_iter (h : ∀ q, phs q y = phs q s) (n : ℕ) :
    (P^[n] y).bodd = (P^[n] s).bodd ∧ ∀ q, phs q (P^[n] y) = phs q (P^[n] s) := by
  have all : ∀ q, phs q (P^[n] y) = phs q (P^[n] s) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro q
      have := ih (q+1)
      rw [phs_succ,phs_succ] at this
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (List.cons.inj this).2
  have := all 1
  rw [phs_succ,phs_succ] at this
  exact ⟨(List.cons.inj this).1,all⟩

/-- An exact match with cut 0, 1, 2 or 3 contradicts the failure of supply at cut 3. -/
lemma no_start (A : Cut3) (hs : 4 ≤ s) (hy : y ≤ 3) (h : ∀ q, phs q y = phs q s) : False := by
  have far (n : ℕ) : 4 ≤ P^[n] s := hs.trans (le_P_iter n s)
  have fix (hy : P y = y) : False := by
    refine orbit far (b := y.bodd) (fun n => (Function.iterate_succ_apply' _ _ _).symm)
      (fun n => ?_) A
    rw [← (whole_iter h n).1,Function.iterate_fixed hy]
  obtain ⟨p,hp⟩ := A
  interval_cases y
  · exact fix (by decide)
  · exact fix (by decide)
  · have := (whole_iter h 1).2 p
    rw [show P^[1] 2 = 3 by decide] at this
    exact hp _ (far 1) this.symm
  · exact hp s (by omega) (h p).symm

/-- On a single chain the three conventions agree from cut 4 on. -/
theorem three_tests (C : Chain a d) (M : Max a d) (A : ¬ Supply 3 3) (hs : 4 ≤ s)
    (st : s ≤ t) : List.TFAE [Supply s t, Other s t, Strong s t] := by
  have late (u v : ℕ) (hu : 4 ≤ u) (uv : u ≤ v) (h : Supply u v) : Strong u v := by
    obtain ⟨i,h1,h2⟩ := M u v hu uv h
    exact fun q => (strong_band C i q).sub h1 uv h2
  tfae_have 1 → 3 := late s t hs st
  tfae_have 3 → 1 := fun h q => by
    obtain ⟨D,_,h⟩ := h q 0
    exact ⟨D,h⟩
  tfae_have 1 → 2 := fun h q => by
    obtain ⟨D,h⟩ := h q
    have := h.pos
    exact ⟨s+D,by omega,by rw [show s+D+(t-s) = t+D by omega]; exact h.eq.symm,h.bits.symm⟩
  tfae_have 2 → 1 := fun h => by
    by_contra no
    have no' := no
    unfold Supply at no'
    push Not at no'
    obtain ⟨r,hr⟩ := no'
    have early (q : ℕ) (hq : r ≤ q) (y : ℕ) (ne : y ≠ s) (w : seg y (y+(t-s)) = seg s t)
        (b : phs q y = phs q s) : y < s := by
      by_contra! c
      exact hr ⟨y-s,by omega,by
        rw [show s+(y-s) = y by omega,show t+(y-s) = y+(t-s) by omega,w],by
        rw [show s+(y-s) = y by omega,truncBits hq b]⟩
    obtain ⟨y,ys,w,b⟩ : ∃ y < s, seg y (y+(t-s)) = seg s t ∧ ∀ q, phs q y = phs q s := by
      by_contra! c
      choose! f hf using c
      let q := max r ((Finset.range s).sup f)
      obtain ⟨y,ne,w,b⟩ := h q
      have lt := early q (le_max_left _ _) y ne w b
      exact hf y lt w (truncBits ((Finset.le_sup (f := f)
        (Finset.mem_range.mpr lt)).trans (le_max_right _ _)) b)
    rcases Nat.lt_or_ge y 4 with c | c
    · exact no_start (cut3_iff.mpr A) hs (by omega) b
    · have S : Supply y (y+(t-s)) := fun q => ⟨s-y,by omega,by
        rw [show y+(s-y) = s by omega,show y+(t-s)+(s-y) = t by omega,w],by
        rw [show y+(s-y) = s by omega,b]⟩
      obtain ⟨D,hD,k⟩ := late _ _ c (Nat.le_add_right _ _) S r s
      exact hr ⟨y+D-s,by omega,by
        rw [show s+(y+D-s) = y+D by omega,show t+(y+D-s) = y+(t-s)+D by omega,← w,k.eq],by
        rw [show s+(y+D-s) = y+D by omega,← b,k.bits]⟩
  tfae_finish

/-- The eleven seeds `(a,d)`. -/
def seeds : List (ℕ × ℕ) :=
  [(5,0),(4,0),(4,1),(6,0),(7,0),(7,1),(8,0),(8,1),(9,0),(10,1),(11,1)]

lemma eleven (h : (a,d) ∈ seeds) (S : Supply a (a+d)) : Chain a d := by
  have b : 4 ≤ a ∧ d ≤ 1 ∧ a ≤ 9+2*d := by
    have : ∀ x ∈ seeds, 4 ≤ x.1 ∧ x.2 ≤ 1 ∧ x.1 ≤ 9+2*x.2 := by decide
    exact this _ h
  exact chain b.1 b.2.1 ((classification b.1 b.2.1).mpr b.2.2) S

theorem eleven_tests (h : (a,d) ∈ seeds) (S : Supply a (a+d)) (M : Max a d)
    (A : ¬ Supply 3 3) (hs : 4 ≤ s) (st : s ≤ t) :
    List.TFAE [Supply s t, Other s t, Strong s t] := three_tests (eleven h S) M A hs st

/-! ### The finite claim -/

/-- The eight seeds without supply at cut 5. -/
def eight : List (ℕ × ℕ) := [(6,0),(7,0),(7,1),(8,0),(8,1),(9,0),(10,1),(11,1)]

/-- The later cuts not covered by the bands, before neighbouring bands overlap. -/
def uncovered (a d n : ℕ) : List ℕ := (List.range n).flatMap fun i =>
  (List.range' (R a d i-d+1) (L a (i+1)-1-(R a d i-d))).filter fun y => a < y

/-- The number of bands until the overlap has at least `d` sites. -/
def stops : List ((ℕ × ℕ) × ℕ) := [((6,0),2),((7,0),3),((7,1),2),((8,0),3),((8,1),2),
  ((9,0),11),((10,1),3),((11,1),4)]

theorem table : (stops.all fun ((a,d),n) => decide (L a (n+1)+d ≤ R a d n) &&
    (uncovered a d n).all fun y => decide (phs 5 y ≠ phs 5 a)) ∧
    (stops.map fun ((a,d),n) => (uncovered a d n).length).sum = 54 ∧
    ∀ e ∈ stops, ∀ y ∈ uncovered e.1.1 e.1.2 e.2, y ≤ 441 := by native_decide

lemma stops_eight : ∀ e ∈ eight, ∃ n, (e,n) ∈ stops := by
  have : ∀ e ∈ eight, ∃ s ∈ stops, s.1 = e := by decide
  intro e he
  obtain ⟨⟨_,n⟩,hs,rfl⟩ := this e he
  exact ⟨n,hs⟩

/-- Five mark bits already force a later cut into a band. -/
theorem finite_claim (h : (a,d) ∈ eight) (hy : a < y) (e : phs 5 y = phs 5 a) :
    ∃ i, L a i ≤ y ∧ y+d ≤ R a d i := by
  classical
  have b : 4 ≤ a := by
    have : ∀ x ∈ eight, 4 ≤ x.1 := by decide
    exact this _ h
  have ha : 3 ≤ a := by omega
  obtain ⟨n,hn⟩ := stops_eight _ h
  have T := List.all_eq_true.mp table.1 _ hn
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at T
  have ov (j : ℕ) : L a (n+j+1)+d ≤ R a d (n+j) := by
    induction j with
    | zero => exact T.1
    | succ j ih =>
      rw [← Nat.add_assoc,Ls a (n+j+1),Rs]
      have := expand (show L a (n+j+1) ≤ R a d (n+j) by omega)
      unfold left right
      omega
  have ex : ∃ m, y < L a m := ⟨y,by have := LL ha y; omega⟩
  have s := Nat.find_spec ex
  have mn := fun t => Nat.find_min (H := ex) (m := t)
  have pos : Nat.find ex ≠ 0 := fun z => by
    rw [z] at s
    change y < a at s
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos
  rw [hm] at s
  change y < L a (m+1) at s
  have lm := not_lt.mp (mn m (by omega))
  refine ⟨m,lm,?_⟩
  rcases Nat.lt_or_ge m n with c | c
  · by_contra! u
    have o := LR a d m
    have o' : d ≤ R a d m := (Nat.le_add_left d a).trans (by
      have := Rmono a d (Nat.zero_le m); exact this)
    refine T.2 y ?_ e
    unfold uncovered
    rw [List.mem_flatMap]
    refine ⟨m,List.mem_range.mpr c,List.mem_filter.mpr ⟨?_,by simpa using hy⟩⟩
    rw [List.mem_range'_1]
    omega
  · have := ov (m-n)
    rw [Nat.add_sub_of_le c] at this
    omega

#print axioms three_tests
#print axioms eleven_tests
#print axioms finite_claim
end Kol.Band
