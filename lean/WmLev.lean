import WmStep

/-!
# structure/self-reading-model, Section 3: levels, rounds, captured cuts

The rounds are numbered 0, 1, 2, …; round q goes from the level `J q` to the level `J (q+1)`, and the blocks of
its last level have between m and 2m letters, m = `mm (q+1)`. The stage r of the note consists of the rounds
3r, 3r+1, 3r+2. `Pre X n` says that the word is known below A(n+1), with all its properties.
-/

namespace Kol.Wm
open List

/-- A word with its boundaries and its bits. -/
structure St where
  W : ℕ → Bool
  B : ℕ → Prop
  β : ℕ → Bool

/-- A₀ = 256, A_{j+1} = P(A_j). -/
def A (W : ℕ → Bool) (j : ℕ) : ℕ := it W j 256

/-- The periodic word 12121122… . -/
def st (i : ℕ) : Bool := [false,true,false,true,false,false,true,true].getD (i%8) false

/-- The numbers of the construction: the exponents and the level where the tests begin. -/
structure Par where
  E : ℕ
  D : ℕ
  K : ℕ
  j1 : ℕ

variable (p : Par)

/-- The lengths m. -/
def mm (q : ℕ) : ℕ := 128+2*q^(p.E+1)
/-- The number of steps of a round. -/
def hh (q : ℕ) : ℕ := 2+3*Nat.clog 2 (4*mm p (q+1))
/-- The level where round q begins. -/
def J : ℕ → ℕ
  | 0 => 0
  | q+1 => J q+hh p q

lemma J_lt (q : ℕ) : J p q < J p (q+1) := by rw [J,hh]; omega
lemma J_strict : StrictMono (J p) := strictMono_nat_of_lt_succ (J_lt p)

/-- The round of the level j. -/
def rd (j : ℕ) : ℕ := Nat.findGreatest (fun q => J p q ≤ j) j

lemma rd_spec (j : ℕ) : J p (rd p j) ≤ j ∧ j < J p (rd p j+1) := by
  have a : J p (rd p j) ≤ j := Nat.findGreatest_spec (P := fun q => J p q ≤ j) (Nat.zero_le j) (by simp [J])
  refine ⟨a,?_⟩
  by_contra! h
  have := Nat.le_findGreatest (P := fun q => J p q ≤ j) (((J_strict p).le_apply).trans h) h
  have : rd p j+1 ≤ rd p j := this
  omega

lemma rd_unique {j q : ℕ} (h : J p q ≤ j) (h' : j < J p (q+1)) : rd p j = q := by
  obtain ⟨a,b⟩ := rd_spec p j
  have := (J_strict p).lt_iff_lt.1 (a.trans_lt h')
  have := (J_strict p).lt_iff_lt.1 (h.trans_lt b)
  omega

variable {p}

/-- The cut y is captured: y or y−1 is a boundary. -/
def Cpt (B : ℕ → Prop) (y : ℕ) : Prop := B y ∨ ∃ b, B b ∧ y = b+1

/-- The cut y is open: it has an offset between 21 and l−12 in its block. -/
def Opn (B : ℕ → Prop) (y : ℕ) : Prop := ∃ b b', Nx B b b' ∧ b+21 ≤ y ∧ y+12 ≤ b'

open Classical in
/-- The cuts of Test 1. -/
noncomputable def tset (X : St) (j i : ℕ) (a : Bool) (u : ℕ → Bool) (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter fun x => A X.W (j+1-i) ≤ x ∧ x < A X.W (j+1-i+1) ∧ X.W x = a ∧
    (∀ m ≤ i, (it X.W m x).bodd = u m) ∧ Opn X.B (it X.W i x)

/-- The sign (−1)^b. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

variable (p) in
/-- The number of depths in Test 1. -/
def dep (j : ℕ) : ℕ := p.D*Nat.clog 2 (j+2)

variable (p) in
/-- The two lists of tests for the level j+1. -/
structure Tst (X : St) (j : ℕ) : Prop where
  one : ∀ i ≤ dep p j, i ≤ j+1 → ∀ a u q, |∑ x ∈ tset X j i a u q, sg (it X.W (i+1) x).bodd| ≤
    (A X.W (j+2) : ℝ)/(j+1)^p.D
  two : ∀ x e, A X.W (j+1) ≤ x → x+(j+2)^p.K ≤ A X.W (j+2) → 1 ≤ e → e ≤ x →
    ∃ z < (j+2)^p.K, X.W (x+z) ≠ X.W (x+z-e)

/-- The start. -/
structure Bas (X : St) : Prop where
  w : ∀ i < 384, X.W i = st i
  b : ∀ i ≤ 384, X.B i ↔ i = 256 ∨ i = 384

variable (p) in
/-- The properties of the level j+1, the letters between A(j+1) and A(j+2). -/
structure Lev (X : St) (j : ℕ) : Prop where
  bM : X.B (A X.W (j+2))
  blk : ∀ b b', Nx X.B b b' → A X.W (j+1) ≤ b → b' ≤ A X.W (j+2) → ∃ s, Blk X.W (X.β b) b b' s
  ev : ∀ b, X.B b → A X.W (j+1) ≤ b → b ≤ A X.W (j+2) → b.bodd = false
  im : ∀ b, X.B b → A X.W j ≤ b → b ≤ A X.W (j+1) → X.B (PW X.W b)
  sz : ∀ b b', Nx X.B b b' → A X.W (j+1) ≤ b → b' ≤ A X.W (j+2) → b+mm p (rd p (j+1)) ≤ b' ∧
    b' ≤ b+2*mm p (rd p (j+1))*2^(j+1-J p (rd p (j+1)))
  ni : J p (rd p (j+1)) ≠ j+1 → ∀ b, X.B b → A X.W (j+1) ≤ b → b ≤ A X.W (j+2) →
    ∃ a, X.B a ∧ A X.W j ≤ a ∧ a ≤ A X.W (j+1) ∧ PW X.W a = b
  cp : ∀ q, j+1 = J p (q+1) → ∀ x, A X.W (J p (3*(q/3))) ≤ x → x < A X.W (J p (3*(q/3))+1) →
    x%3 = q%3 → Cpt X.B (it X.W (j+1-J p (3*(q/3))) x)

variable (p) in
/-- The levels 0, …, n are finished (without the tests). -/
def Pre (X : St) (n : ℕ) : Prop := Bas X ∧ ∀ j < n, Lev p X j

/-! ### General facts -/

variable {X : St} {n : ℕ}

lemma A_succ (W : ℕ → Bool) (j : ℕ) : A W (j+1) = PW W (A W j) := it_succ _ _
lemma A_add (W : ℕ → Bool) (i j : ℕ) : A W (i+j) = it W i (A W j) := it_add _ _ _
lemma A_mono (W : ℕ → Bool) : Monotone (A W) := fun _ _ h => it_mono_left h _
lemma A_ge (W : ℕ → Bool) (j : ℕ) : 256 ≤ A W j := le_it _ _

lemma it_range {W : ℕ → Bool} {k x : ℕ} (h : A W k ≤ x) (h' : x < A W (k+1)) (i : ℕ) :
    A W (k+i) ≤ it W i x ∧ it W i x < A W (k+i+1) := by
  rw [show k+i+1 = i+(k+1) by ring,add_comm k i,A_add,A_add]
  exact ⟨(it_strict i).monotone h,it_strict i h'⟩

lemma st_sum : PW st 256 = 384 := by decide +kernel

lemma Bas.A1 (h : Bas X) : A X.W 1 = 384 := by
  rw [A_succ,← st_sum]
  exact PW_congr (X := 384) (fun i hi => h.w i hi) (show (256 : ℕ) ≤ 384 by decide)

lemma find_level {W : ℕ → Bool} {n x : ℕ} (h : 256 ≤ x) (h' : x < A W (n+1)) :
    ∃ i ≤ n, A W i ≤ x ∧ x < A W (i+1) := by
  induction n with
  | zero => exact ⟨0,le_rfl,h,h'⟩
  | succ n ih =>
    rcases Nat.lt_or_ge x (A W (n+1)) with a | a
    · obtain ⟨i,i1,i2⟩ := ih a; exact ⟨i,by omega,i2⟩
    · exact ⟨n+1,le_rfl,a,h'⟩

lemma mm_ge (q : ℕ) : 128 ≤ mm p q := by unfold mm; omega

section pre
variable (h : Pre p X n)
include h

lemma Pre.mono {m : ℕ} (hm : m ≤ n) : Pre p X m := ⟨h.1,fun j hj => h.2 j (by omega)⟩

lemma Pre.bA {j : ℕ} (hj : j ≤ n+1) : X.B (A X.W j) := by
  rcases j with _ | _ | j
  · exact (h.1.b _ (show (256 : ℕ) ≤ 384 by decide)).2 (Or.inl rfl)
  · rw [h.1.A1]; exact (h.1.b _ le_rfl).2 (Or.inr rfl)
  · exact (h.2 j (by omega)).bM

/-- A block around each place. -/
lemma Pre.nx {j x : ℕ} (hj : j ≤ n) (h1 : A X.W j ≤ x) (h2 : x < A X.W (j+1)) :
    ∃ b b', Nx X.B b b' ∧ A X.W j ≤ b ∧ b ≤ x ∧ x < b' ∧ b' ≤ A X.W (j+1) :=
  exists_nx (h.bA (by omega)) (h.bA (by omega)) h1 h2

lemma Pre.even {b : ℕ} (hb : X.B b) (h1 : b ≤ A X.W (n+1)) : b.bodd = false := by
  rcases Nat.lt_or_ge b 384 with a | a
  · rcases (h.1.b b (by omega)).1 hb with rfl | rfl <;> decide
  · rcases h1.eq_or_lt with e | e
    · rcases n with _ | n
      · rw [e,h.1.A1]; decide
      · exact (h.2 n (by omega)).ev b hb (by rw [e]; exact A_mono _ (by omega)) h1
    · obtain ⟨i,i1,i2,i3⟩ := find_level (by omega) e
      rcases i with _ | i
      · rw [h.1.A1] at i3; omega
      · exact (h.2 i (by omega)).ev b hb i2 i3.le

/-- The letters before a boundary are 22. -/
lemma Pre.before {b : ℕ} (hb : X.B b) (h0 : 256 < b) (h1 : b ≤ A X.W (n+1)) :
    X.W (b-1) = true ∧ X.W (b-2) = true := by
  obtain ⟨i,i1,i2,i3⟩ := find_level (x := b-1) (by omega) (show b-1 < A X.W (n+1) by omega)
  rcases i with _ | i
  · rw [h.1.A1] at i3
    rcases (h.1.b b (by omega)).1 hb with rfl | rfl
    · omega
    · rw [h.1.w _ (by omega),h.1.w _ (by omega)]; decide
  · obtain ⟨c,c',k,k1,k2,k3,k4⟩ := h.nx i1 i2 i3
    obtain ⟨s,hs⟩ := (h.2 i (by omega)).blk c c' k k1 k4
    have : c' = b := by
      by_contra e
      exact k.2.2.2 b (by omega) (by omega) hb
    rw [← this]; exact hs.last

/-- The letters behind a boundary are 12. -/
lemma Pre.after {b : ℕ} (hb : X.B b) (h1 : b < A X.W (n+1)) : X.W b = false ∧ X.W (b+1) = true := by
  rcases Nat.lt_or_ge b 384 with a | a
  · rcases (h.1.b b (by omega)).1 hb with rfl | rfl
    · rw [h.1.w _ (by omega),h.1.w _ (by omega)]; decide
    · omega
  · obtain ⟨i,i1,i2,i3⟩ := find_level (by omega) h1
    rcases i with _ | i
    · rw [h.1.A1] at i3; omega
    · obtain ⟨c,c',k,k1,k2,k3,k4⟩ := h.nx i1 i2 i3
      obtain ⟨s,hs⟩ := (h.2 i (by omega)).blk c c' k k1 k4
      have : c = b := by
        by_contra e
        exact k.2.2.2 b (by omega) k3 hb
      subst this
      exact ⟨hs.begin 0 (by omega),hs.begin 1 (by omega)⟩

lemma Pre.noTr : NoTr X.W (A X.W (n+1)) := by
  intro x hx e
  rcases Nat.lt_or_ge (x+2) 384 with a | a
  · rw [h.1.w _ (by omega),h.1.w _ (by omega),h.1.w _ a] at e
    have : ∀ y < 384, ¬ (st y = st (y+1) ∧ st (y+1) = st (y+2)) := by decide +kernel
    exact this x (by omega) e
  obtain ⟨i,i1,i2,i3⟩ := find_level (x := x+2) (by omega) hx
  rcases i with _ | i
  · rw [h.1.A1] at i3; omega
  obtain ⟨c,c',k,k1,k2,k3,k4⟩ := h.nx i1 i2 i3
  obtain ⟨s,hs⟩ := (h.2 i (by omega)).blk c c' k k1 k4
  have c0 : 384 ≤ c := by
    rw [← h.1.A1]; exact (A_mono _ (by omega)).trans k1
  have pr := h.before k.1 (by omega) (by omega)
  have b0 := hs.begin 0 (by omega)
  rcases Nat.lt_or_ge x c with f | f
  · rcases (show x+2 = c ∨ x+1 = c by omega) with g | g
    · rw [show x+1 = c-1 by omega,g,pr.1] at e
      rw [add_zero] at b0; rw [b0] at e; simp at e
    · rw [show x = c-1 by omega,pr.1,show c-1+1 = c by omega] at e
      rw [add_zero] at b0; rw [b0] at e; simp at e
  · exact hs.noT x f k3 e

/-- The sum of the letters before a boundary is even. -/
lemma Pre.sum_even {b : ℕ} (hb : X.B b) (h1 : b ≤ A X.W (n+1)) : (PW X.W b).bodd = false := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases Nat.lt_or_ge b 384 with a | a
    · rcases (h.1.b b (by omega)).1 hb with rfl | rfl
      · have : PW X.W 256 = 384 := by rw [← h.1.A1,A_succ]; rfl
        rw [this]; decide
      · omega
    obtain ⟨i,i1,i2,i3⟩ := find_level (x := b-1) (by omega) (show b-1 < A X.W (n+1) by omega)
    obtain ⟨c,c',k,k1,k2,k3,k4⟩ := h.nx i1 i2 i3
    have cb : c' = b := by
      by_contra e
      exact k.2.2.2 b (by omega) (by omega) hb
    subst cb
    have I := ih c k.2.2.1 k.1 (by omega)
    rcases i with _ | i
    · rw [h.1.A1] at i3
      have : c' = 384 := by omega
      rw [this,PW_congr (X := 384) (fun i hi => h.1.w i hi) le_rfl]
      decide +kernel
    · obtain ⟨s,hs⟩ := (h.2 i (by omega)).blk c c' k k1 k4
      rw [hs.even,I]

/-- Captured cuts stay captured. -/
lemma Pre.cpt_step' {j y : ℕ} (hj : j ≤ n) {F : ℕ → Prop}
    (im : ∀ b, X.B b → A X.W j ≤ b → b ≤ A X.W (j+1) → F (PW X.W b))
    (h1 : A X.W j ≤ y) (h2 : y < A X.W (j+1)) (c : Cpt X.B y) : Cpt F (PW X.W y) := by
  rcases c with c | ⟨b,c,rfl⟩
  · exact Or.inl (im y c h1 h2.le)
  · have b1 : A X.W j ≤ b := by
      by_contra f
      have e : A X.W j = b+1 := by omega
      have o := h.even (h.bA (show j ≤ n+1 by omega)) (A_mono _ (by omega))
      have o' := h.even c (by have := A_mono X.W (show j ≤ n+1 by omega); omega)
      rw [e,Nat.bodd_succ,o'] at o; simp at o
    refine Or.inr ⟨PW X.W b,im b c b1 (by omega),?_⟩
    rw [PW_succ,(h.after c (by have := A_mono X.W (show j+1 ≤ n+1 by omega); omega)).1]; rfl

lemma Pre.cpt_step {j y : ℕ} (hj : j < n) (h1 : A X.W j ≤ y) (h2 : y < A X.W (j+1)) (c : Cpt X.B y) :
    Cpt X.B (PW X.W y) := h.cpt_step' hj.le (h.2 j hj).im h1 h2 c

lemma Pre.cpt_it {j y : ℕ} (h1 : A X.W j ≤ y) (h2 : y < A X.W (j+1)) (c : Cpt X.B y) :
    ∀ i, j+i ≤ n → Cpt X.B (it X.W i y) := by
  intro i
  induction i with
  | zero => intro _; exact c
  | succ i ih =>
    intro hi
    obtain ⟨a,b⟩ := it_range h1 h2 i
    rw [it_succ]
    exact h.cpt_step (by omega) a b (ih (by omega))

end pre

end Kol.Wm
