import WmRep

/-!
# structure/self-reading-model, Section 1: the map P of a word, and the word one level lower

`PW W p` is the sum of the first p letters of W, `it W i` its i-th iterate, `good W p` says that the cut p is
good, `raw W z` is the letter that the reading rule asks for at the place z.
-/

namespace Kol.Wm
open List Finset

variable {W W' : ℕ → Bool}

lemma vp (b : Bool) : 1 ≤ val b ∧ val b ≤ 2 := by cases b <;> decide

/-- P(p) = W₁ + … + W_p. -/
def PW (W : ℕ → Bool) (p : ℕ) : ℕ := ∑ i ∈ range p, val (W i)

@[simp] lemma PW_zero : PW W 0 = 0 := by simp [PW]

lemma PW_succ (p : ℕ) : PW W (p+1) = PW W p+val (W p) := by rw [PW,PW,Finset.sum_range_succ]

lemma PW_strict : StrictMono (PW W) :=
  strictMono_nat_of_lt_succ fun p => by rw [PW_succ]; have := vp (W p); omega

lemma PW_congr {X : ℕ} (h : ∀ i < X, W i = W' i) {p : ℕ} (hp : p ≤ X) : PW W p = PW W' p :=
  sum_congr rfl fun i hi => by rw [h i (by have := Finset.mem_range.1 hi; omega)]

lemma le_PW (p : ℕ) : p ≤ PW W p := PW_strict.le_apply

lemma PW_grow {p q : ℕ} (h : p ≤ q) : q-p ≤ PW W q-PW W p ∧ PW W q-PW W p ≤ 2*(q-p) := by
  induction q, h using Nat.le_induction with
  | base => simp
  | succ q h ih =>
    have := vp (W q); have := PW_strict.monotone (f := PW W) h
    rw [PW_succ]; omega

lemma PW_le (p : ℕ) : PW W p ≤ 2*p := by simpa using (PW_grow (W := W) (Nat.zero_le p)).2

/-- Iterates of P. -/
def it (W : ℕ → Bool) (i p : ℕ) : ℕ := (PW W)^[i] p

@[simp] lemma it_zero (p : ℕ) : it W 0 p = p := rfl
lemma it_succ (i p : ℕ) : it W (i+1) p = PW W (it W i p) := Function.iterate_succ_apply' _ _ _
lemma it_succ' (i p : ℕ) : it W (i+1) p = it W i (PW W p) := Function.iterate_succ_apply _ _ _
lemma it_add (i j p : ℕ) : it W (i+j) p = it W i (it W j p) := Function.iterate_add_apply _ _ _ _
lemma it_strict (i : ℕ) : StrictMono (it W i) := PW_strict.iterate i
lemma le_it (i p : ℕ) : p ≤ it W i p := (it_strict i).le_apply

lemma it_mono_left {i j : ℕ} (h : i ≤ j) (p : ℕ) : it W i p ≤ it W j p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [it_add]; exact le_it _ _

lemma it_congr {X : ℕ} (h : ∀ i < X, W i = W' i) : ∀ i p, it W i p ≤ X → it W (i+1) p = it W' (i+1) p
  | 0,p,hp => by rw [it_succ,it_succ]; exact PW_congr h hp
  | i+1,p,hp => by
    have a := it_congr h i p ((it_mono_left (by omega) p).trans hp)
    rw [it_succ (i+1),it_succ (i+1),← a]; exact PW_congr h hp

lemma it_dist {p q : ℕ} (h : p ≤ q) (i : ℕ) :
    q-p ≤ it W i q-it W i p ∧ it W i q-it W i p ≤ 2^i*(q-p) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := PW_grow (W := W) ((it_strict (W := W) i).monotone h)
    rw [it_succ,it_succ,pow_succ]
    refine ⟨by omega,this.2.trans ?_⟩
    calc _ ≤ 2*(2^i*(q-p)) := Nat.mul_le_mul_left 2 ih.2
      _ = _ := by ring

lemma it_le (i p : ℕ) : it W i p ≤ 2^i*p := by
  have h0 : it W i 0 = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [it_succ,ih,PW_zero]
  have := (it_dist (W := W) (Nat.zero_le p) i).2
  rwa [h0,Nat.sub_zero,Nat.sub_zero] at this

/-! ### No triples, growth -/

/-- No three equal neighbours below X. -/
def NoTr (W : ℕ → Bool) (X : ℕ) : Prop := ∀ i, i+2 < X → ¬ (W i = W (i+1) ∧ W (i+1) = W (i+2))

/-- (2) of the note: an interval of l letters without a triple has at least ⌊l/3⌋ letters 2. -/
lemma grow3 {X : ℕ} (h : NoTr W X) (p l : ℕ) (hl : p+l ≤ X) : l+l/3 ≤ PW W (p+l)-PW W p := by
  induction l using Nat.strong_induction_on generalizing p with
  | _ l ih =>
    rcases Nat.lt_or_ge l 3 with a | a
    · have := (PW_grow (W := W) (show p ≤ p+l by omega)).1
      omega
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' a
      have := ih m (by omega) (p+3) (by omega)
      have e := PW_succ (W := W) p
      have e1 := PW_succ (W := W) (p+1)
      have e2 := PW_succ (W := W) (p+2)
      have g := PW_strict.monotone (f := PW W) (show p+3 ≤ p+3+m by omega)
      have n := h p (by omega)
      have : 4 ≤ val (W p)+val (W (p+1))+val (W (p+2)) := by
        revert n; cases W p <;> cases W (p+1) <;> cases W (p+2) <;> decide
      rw [show p+(m+3) = p+3+m by ring]
      rw [show p+2+1 = p+3 by ring] at e2
      rw [show p+1+1 = p+2 by ring] at e1
      omega

lemma grow_step {X : ℕ} (h : NoTr W X) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ X) :
    4*(q-p) ≤ 3*(PW W q-PW W p)+2 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hpq
  have := grow3 h p l hq
  omega

/-- Distances of at least 3 grow by the factor 4/3, up to the summand 2. -/
lemma grow_it {X : ℕ} (h : NoTr W X) {p q g : ℕ} (hpq : p+(2+g) ≤ q) (i : ℕ)
    (hi : ∀ j < i, it W j q ≤ X) : 3^i*2+4^i*g ≤ 3^i*(it W i q-it W i p) := by
  induction i with
  | zero => simp; omega
  | succ i ih =>
    have a := ih fun j hj => hi j (by omega)
    have b := grow_step h ((it_strict i).monotone (show p ≤ q by omega)) (hi i (by omega))
    rw [it_succ,it_succ]
    set u := it W i q-it W i p
    set v := PW W (it W i q)-PW W (it W i p)
    have c := Nat.mul_le_mul_left (3^i) b
    rw [pow_succ,pow_succ]
    nlinarith

/-! ### The raw word -/

/-- The number of the letter that is read at the place z. -/
def up (W : ℕ → Bool) (z : ℕ) : ℕ := Nat.findGreatest (fun p => PW W p ≤ z) z

lemma up_spec (z : ℕ) : PW W (up W z) ≤ z ∧ z < PW W (up W z+1) := by
  have a : PW W (up W z) ≤ z := Nat.findGreatest_spec (P := fun p => PW W p ≤ z) (Nat.zero_le z) (by simp)
  refine ⟨a,?_⟩
  by_contra! h
  have := Nat.le_findGreatest (P := fun p => PW W p ≤ z) ((le_PW _).trans h) h
  have : up W z+1 ≤ up W z := this
  omega

lemma up_unique {z p : ℕ} (h : PW W p ≤ z) (h' : z < PW W (p+1)) : up W z = p := by
  obtain ⟨a,b⟩ := up_spec (W := W) z
  have := PW_strict.lt_iff_lt.1 (a.trans_lt h')
  have := PW_strict.lt_iff_lt.1 (h.trans_lt b)
  omega

/-- The letter that the reading rule asks for at the place z. -/
def raw (W : ℕ → Bool) (z : ℕ) : Bool := (up W z).bodd

lemma raw_P {p s : ℕ} (h : s < val (W p)) : raw W (PW W p+s) = p.bodd := by
  rw [raw,up_unique (p := p) (by omega) (by rw [PW_succ]; omega)]

/-- The cut p is good. -/
def Good (W : ℕ → Bool) (p : ℕ) : Prop := ∀ s < val (W p), W (PW W p+s) = p.bodd

lemma good_iff {p : ℕ} : Good W p ↔ ∀ z, PW W p ≤ z → z < PW W (p+1) → W z = raw W z := by
  constructor
  · intro h z a b
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le a
    have : s < val (W p) := by rw [PW_succ] at b; omega
    rw [h s this,raw_P this]
  · intro h s hs
    rw [h _ (by omega) (by rw [PW_succ]; omega),raw_P hs]

lemma raw_congr {X : ℕ} (h : ∀ i < X, W i = W' i) {z : ℕ} (hz : z < PW W X) : raw W z = raw W' z := by
  obtain ⟨a,b⟩ := up_spec (W := W) z
  have l : up W z < X := PW_strict.lt_iff_lt.1 (a.trans_lt hz)
  unfold raw; congr 1
  refine (up_unique ?_ ?_).symm
  · rwa [← PW_congr h l.le]
  · rwa [← PW_congr h l]

lemma up_next (z : ℕ) : up W (z+1) = up W z ∨ up W (z+1) = up W z+1 ∧ PW W (up W z+1) = z+1 := by
  obtain ⟨a,b⟩ := up_spec (W := W) z
  rcases Nat.lt_or_ge (z+1) (PW W (up W z+1)) with c | c
  · exact Or.inl (up_unique (by omega) c)
  · refine Or.inr ⟨up_unique c ?_,by omega⟩
    have := PW_strict (W := W) (Nat.lt_succ_self (up W z+1))
    simp only [Nat.succ_eq_add_one] at this; omega

lemma up_eq_of_raw {z : ℕ} (h : raw W z = raw W (z+1)) : up W (z+1) = up W z := by
  rcases up_next (W := W) z with a | ⟨a,-⟩
  · exact a
  · unfold raw at h; rw [a,Nat.bodd_succ] at h
    cases (up W z).bodd <;> simp at h

/-- The raw word has no triple. -/
lemma raw_noT (z : ℕ) : ¬ (raw W z = raw W (z+1) ∧ raw W (z+1) = raw W (z+2)) := by
  rintro ⟨a,b⟩
  have a := up_eq_of_raw a; have b := up_eq_of_raw b
  obtain ⟨c,-⟩ := up_spec (W := W) z
  obtain ⟨-,d⟩ := up_spec (W := W) (z+1+1)
  rw [b,a,PW_succ] at d
  have := vp (W (up W z)); omega

/-- The raw word has no five alternating letters, if there is no 111 above. -/
lemma raw_noFive {X : ℕ} (h : NoTr W X) {z : ℕ} (hz : z+4 < PW W X) :
    ∃ j, z ≤ j ∧ j < z+4 ∧ raw W j = raw W (j+1) := by
  by_contra! n
  have s : ∀ j, z ≤ j → j < z+4 → up W (j+1) = up W j+1 ∧ PW W (up W j+1) = j+1 := fun j a b => by
    rcases up_next (W := W) j with c | c
    · exact absurd (by unfold raw; rw [c]) (n j a b)
    · exact c
  have s0 := s z le_rfl (by omega); have s1 := s (z+1) (by omega) (by omega)
  have s2 := s (z+2) (by omega) (by omega); have s3 := s (z+3) (by omega) (by omega)
  rw [show z+3 = z+2+1 by ring,s2.1,show z+2 = z+1+1 by ring,s1.1,s0.1] at s3
  rw [show z+2 = z+1+1 by ring,s1.1,s0.1] at s2
  rw [s0.1] at s1
  set u := up W z
  have o : ∀ p, PW W (p+1) = PW W p+1 → W p = false := fun p hp => by
    rw [PW_succ] at hp; revert hp; cases W p
    · intro _; rfl
    · intro hp; have : val true = 2 := rfl; omega
  have a := o (u+1) (by omega); have b := o (u+1+1) (by omega); have c := o (u+1+1+1) (by omega)
  refine h (u+1) ?_ ⟨by rw [a,b],by rw [b]; exact c.symm⟩
  exact PW_strict.lt_iff_lt.1 (show PW W (u+1+2) < PW W X by
    rw [show u+1+2 = u+1+1+1 by ring]; omega)

/-! ### Lists -/

/-- The n letters behind the cut p, as a list. -/
def ws (W : ℕ → Bool) (p n : ℕ) : List Bool := (List.range n).map fun i => W (p+i)

@[simp] lemma ws_length (p n : ℕ) : (ws W p n).length = n := by simp [ws]

lemma ws_getD {p n i : ℕ} (h : i < n) : (ws W p n).getD i false = W (p+i) := by
  simp [ws,List.getD_eq_getElem?_getD,h]

lemma ws_succ (p n : ℕ) : ws W p (n+1) = ws W p n++[W (p+n)] := by
  simp [ws,List.range_succ]

lemma ws_add (p m n : ℕ) : ws W p (m+n) = ws W p m++ws W (p+m) n := by
  induction n with
  | zero => simp [ws]
  | succ n ih => rw [← add_assoc,ws_succ,ih,ws_succ,append_assoc,add_assoc]

lemma ws_ext {p q n : ℕ} (h : ∀ i < n, W (p+i) = W' (q+i)) : ws W p n = ws W' q n :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

lemma eq_ws {u : List Bool} {p : ℕ} (h : ∀ i < u.length, W (p+i) = u.getD i false) :
    ws W p u.length = u := by
  refine List.ext_getElem (ws_length _ _) fun i a b => ?_
  have := h i b
  rw [List.getD_eq_getElem _ _ b] at this
  simpa [ws] using this

lemma valsum_ws (p n : ℕ) : PW W (p+n) = PW W p+valsum (ws W p n) := by
  induction n with
  | zero => simp [ws,valsum]
  | succ n ih =>
    rw [← add_assoc,PW_succ,ih,ws_succ,valsum_append,add_assoc]; simp [valsum]

/-- The expansion of a stretch of W is a stretch of the raw word. -/
lemma E_ws (p n : ℕ) : E p.bodd (ws W p n) = ws (raw W) (PW W p) (valsum (ws W p n)) := by
  induction n with
  | zero => simp [ws,valsum]
  | succ n ih =>
    rw [ws_succ,E_append,ih,ws_length,valsum_append,ws_add,← valsum_ws,← Nat.bodd_add]
    congr 1
    have v : valsum [W (p+n)] = val (W (p+n)) := by simp [valsum]
    have z : ∀ s < val (W (p+n)), raw W (PW W (p+n)+s) = (p+n).bodd := fun s hs => raw_P hs
    rw [v]
    revert z
    cases W (p+n)
    · intro z; have := z 0 (by decide); simpa [E,ws,val] using this.symm
    · intro z; have a := z 0 (by decide); have b := z 1 (by decide)
      rw [add_zero] at a
      simp [E,ws,val,List.range_succ,a,b]

end Kol.Wm
