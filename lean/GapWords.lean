import KolakoskiCore.Kseq

/-! signed-gaps: the finite evolution of a gap word of length at most eight.
Letters are Bool, true = 2. The first emitted colour is c. -/
namespace Kol.Pairs.Gap

/-- No three equal consecutive letters. -/
def ok : List Bool → Bool
  | a :: b :: c :: w => !(a == b && b == c) && ok (b :: c :: w)
  | _ => true

/-- Expand as alternating runs starting in colour c, then remove one site at each end. -/
def step (c : Bool) (w : List Bool) : List Bool := (Kol.E c w).tail.dropLast

def D : List Bool := [false,true,true,false]
def X : List Bool := [true,true,false,false]
def Y : List Bool := [false,false,true,true]

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [false :: w,true :: w]

lemma mem_words (w : List Bool) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    simp only [words,List.length_cons,List.mem_flatMap]
    exact ⟨w,ih,by cases a <;> simp⟩

def both (f : Bool → Bool) : Bool := f false && f true
lemma both_iff {f : Bool → Bool} : both f = true ↔ ∀ c, f c = true := by
  simp [both,Bool.and_eq_true]

/-- From lengths six to eight three valid steps increase the length and one never decreases it. -/
def growCheck (n : ℕ) : Bool := (words n).all fun w => !(ok w) || both fun c =>
  let v := step c w
  !(ok v) || (decide (n ≤ v.length) && both fun d =>
    let u := step d v
    !(ok u) || both fun e => !(ok (step e u)) || decide (n < (step e u).length))

lemma grow_check : (growCheck 6 && growCheck 7 && growCheck 8) = true := by decide +kernel

def ranks : List (List Bool × ℕ) := [
  ([false,true],1),
  ([true,false],1),
  ([true,true],2),
  ([false,false,true],2),
  ([false,true,false],3),
  ([false,true,true],3),
  ([true,false,false],2),
  ([true,false,true],4),
  ([true,true,false],3),
  ([false,false,true,false],4),
  ([false,false,true,true],7),
  ([false,true,false,false],4),
  ([false,true,false,true],5),
  ([false,true,true,false],7),
  ([true,false,false,true],6),
  ([true,false,true,false],5),
  ([true,false,true,true],2),
  ([true,true,false,false],7),
  ([true,true,false,true],2),
  ([false,false,true,false,false],8),
  ([false,false,true,false,true],1),
  ([false,false,true,true,false],1),
  ([false,true,false,false,true],1),
  ([false,true,false,true,false],9),
  ([false,true,true,false,false],1),
  ([true,false,false,true,false],1),
  ([true,false,true,false,false],1)]

/-- A height that never increases along an edge and is constant exactly inside a cycle class. -/
def rk (w : List Bool) : ℕ := ((ranks.find? fun p => p.1 == w).map Prod.snd).getD 0

def short (w : List Bool) : Bool := ok w && decide (1 ≤ w.length) && decide (w.length ≤ 5)

def all5 (f : List Bool → Bool) : Bool :=
  (words 1).all f && (words 2).all f && (words 3).all f && (words 4).all f && (words 5).all f

def edgeCheck : Bool := all5 fun w => !(short w) || both fun c =>
  let v := step c w
  !(short v) || decide (rk v ≤ rk w)

def cycleCheck : Bool := all5 fun w => !(short w) || rk w == 7 || both fun c =>
  let v := step c w
  !(short v && rk v == rk w) || both fun d =>
    let u := step d v
    !(short u && rk u == rk w) || both fun e =>
      let z := step e u
      !(short z && rk z == rk w) || e == c

def topCheck : Bool := all5 fun w => !(short w) || !(rk w == 7) || w == D || w == X || w == Y

lemma edge_check : edgeCheck = true := by decide +kernel
lemma cycle_check : cycleCheck = true := by decide +kernel
lemma top_check : topCheck = true := by decide +kernel

lemma all5_spec {f : List Bool → Bool} (h : all5 f = true) {w : List Bool}
    (lo : 1 ≤ w.length) (hi : w.length ≤ 5) : f w = true := by
  have m := mem_words w
  simp only [all5,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  generalize e : w.length = n at *
  interval_cases n
  · exact List.all_eq_true.mp h1 w m
  · exact List.all_eq_true.mp h2 w m
  · exact List.all_eq_true.mp h3 w m
  · exact List.all_eq_true.mp h4 w m
  · exact List.all_eq_true.mp h5 w m

variable {c : ℕ → Bool} {w : ℕ → List Bool}

lemma edge {w : List Bool} {c : Bool} (h : short w = true) (g : short (step c w) = true) :
    rk (step c w) ≤ rk w := by
  have b := h
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at b
  have p := all5_spec edge_check b.1.2 b.2
  rw [h,Bool.not_true,Bool.false_or,both_iff] at p
  have q := p c
  simp only [g,Bool.not_true,Bool.false_or,decide_eq_true_eq] at q
  exact q

lemma cycle {w : List Bool} {c d e : Bool} (h : short w = true) (ne : rk w ≠ 7)
    (g : short (step c w) = true) (gr : rk (step c w) = rk w)
    (i : short (step d (step c w)) = true) (ir : rk (step d (step c w)) = rk w)
    (j : short (step e (step d (step c w))) = true)
    (jr : rk (step e (step d (step c w))) = rk w) : e = c := by
  have b := h
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at b
  have p := all5_spec cycle_check b.1.2 b.2
  rw [h,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at p
  have q := both_iff.mp (p.resolve_left ne) c
  simp only [g,gr,beq_self_eq_true,Bool.and_self,Bool.not_true,Bool.false_or] at q
  have r := both_iff.mp q d
  simp only [i,ir,beq_self_eq_true,Bool.and_self,Bool.not_true,Bool.false_or] at r
  have s := both_iff.mp r e
  simpa only [j,jr,beq_self_eq_true,Bool.and_self,Bool.not_true,Bool.false_or,beq_iff_eq] using s

lemma top {w : List Bool} (h : short w = true) (e : rk w = 7) : w = D ∨ w = X ∨ w = Y := by
  have b := h
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at b
  have p := all5_spec top_check b.1.2 b.2
  simpa only [h,e,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,
    or_assoc] using p

lemma grow {w : List Bool} {c d e : Bool} (lo : 6 ≤ w.length) (hi : w.length ≤ 8)
    (h : ok w = true) (g : ok (step c w) = true) (i : ok (step d (step c w)) = true)
    (j : ok (step e (step d (step c w))) = true) :
    w.length ≤ (step c w).length ∧ w.length < (step e (step d (step c w))).length := by
  have m := mem_words w
  have gc := grow_check
  simp only [Bool.and_eq_true] at gc
  have key : growCheck w.length = true := by
    generalize w.length = n at *
    interval_cases n
    · exact gc.1.1
    · exact gc.1.2
    · exact gc.2
  have p := List.all_eq_true.mp key w m
  rw [h,Bool.not_true,Bool.false_or] at p
  have q := both_iff.mp p c
  simp only [g,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at q
  have r := both_iff.mp q.2 d
  simp only [i,Bool.not_true,Bool.false_or] at r
  have s := both_iff.mp r e
  simp only [j,Bool.not_true,Bool.false_or,decide_eq_true_eq] at s
  exact ⟨q.1,s⟩

/-- A bounded persistent gap word is eventually one of the three words, or its colours are
eventually periodic. -/
theorem evolve (next : ∀ t, w (t+1) = step (c t) (w t)) (good : ∀ t, ok (w t) = true)
    (pos : ∀ t, 1 ≤ (w t).length) (B : ℕ) (bound : ∀ t, (w t).length ≤ B)
    (nine : ∀ t, 9 ≤ (w t).length → (w t).length < (w (t+1)).length) :
    (∃ T, ∀ t ≥ T, w t = D ∨ w t = X ∨ w t = Y) ∨ ∃ T, ∀ t ≥ T, c (t+2) = c t := by
  have three (t : ℕ) (h : 6 ≤ (w t).length) :
      (w t).length ≤ (w (t+1)).length ∧ (w t).length < (w (t+3)).length := by
    by_cases g : (w t).length ≤ 8
    · have := grow (c := c t) (d := c (t+1)) (e := c (t+2)) h g (good t) (by rw [← next]; exact good _)
        (by rw [← next,← next]; exact good _) (by rw [← next,← next,← next]; exact good _)
      rwa [← next,← next,← next] at this
    · have a := nine t (by omega)
      have b := nine (t+1) (by omega)
      have d := nine (t+2) (by rw [show t+1+1 = t+2 by omega] at b; omega)
      rw [show t+1+1 = t+2 by omega] at b
      rw [show t+2+1 = t+3 by omega] at d
      omega
  have five (t : ℕ) : (w t).length ≤ 5 := by
    by_contra! h
    have climb (n : ℕ) : 6+n ≤ (w (t+3*n)).length := by
      induction n with
      | zero => exact h
      | succ n ih =>
        have := (three (t+3*n) (by omega)).2
        rw [show t+3*(n+1) = t+3*n+3 by omega]
        omega
    have := climb B
    have := bound (t+3*B)
    omega
  have sh (t : ℕ) : short (w t) = true := by
    simp only [short,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨good t,pos t⟩,five t⟩
  have anti : Antitone fun t => rk (w t) := antitone_nat_of_succ_le fun t => by
    rw [next]
    exact edge (sh t) (by rw [← next]; exact sh _)
  classical
  have ex : ∃ r, ∃ t, rk (w t) = r := ⟨_,0,rfl⟩
  obtain ⟨T,hT⟩ := Nat.find_spec ex
  have const (t : ℕ) (h : T ≤ t) : rk (w t) = Nat.find ex := by
    have a : rk (w t) ≤ rk (w T) := anti h
    have b := Nat.find_min' ex ⟨t,rfl⟩
    omega
  by_cases e : Nat.find ex = 7
  · exact Or.inl ⟨T,fun t h => top (sh t) ((const t h).trans e)⟩
  · refine Or.inr ⟨T,fun t h => ?_⟩
    have a := const t h
    have b := const (t+1) (by omega)
    have d := const (t+2) (by omega)
    have f := const (t+3) (by omega)
    have i := sh (t+1)
    have j := sh (t+2)
    have l := sh (t+3)
    rw [next (t+2),next (t+1),next t] at f l
    rw [next (t+1),next t] at d j
    rw [next t] at b i
    exact cycle (sh t) (by rw [a]; exact e) i (b.trans a.symm) j (d.trans a.symm) l
      (f.trans a.symm)

/-- The transition table of the three words. -/
lemma table {w : List Bool} {c : Bool} (h : w = D ∨ w = X ∨ w = Y)
    (g : step c w = D ∨ step c w = X ∨ step c w = Y) :
    (w = D ∧ c = false ∧ step c w = X) ∨ (w = D ∧ c = true ∧ step c w = Y) ∨
    (w = X ∧ c = false ∧ step c w = D) ∨ (w = Y ∧ c = true ∧ step c w = D) := by
  revert g
  rcases h with rfl | rfl | rfl <;> cases c <;> decide

#print axioms evolve
#print axioms table
end Kol.Pairs.Gap
