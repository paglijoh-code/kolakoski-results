import AerType
import CtBase

/-! The finite part of Lemma 5 of `results/measures/almost-every-row`: parities of the numbers of
1s in expansions, as functions of a word, and words read between copies of a beginning. -/
namespace Kol.Aer
open List

/-- Number of 1s, modulo 2. -/
def Np : List Bool → Bool
  | [] => false
  | b :: p => (!b ^^ Np p)

/-- Length, modulo 2. -/
def Lp : List Bool → Bool
  | [] => false
  | _ :: p => !Lp p

/-- Number of 1s in the expansion with first letter `c`, modulo 2. -/
def Ap : Bool → List Bool → Bool
  | _, [] => false
  | c, b :: p => ((!c && !b) ^^ Ap (!c) p)

/-- Number of 1s in the twofold expansion with first letters `c`, then `e`, modulo 2. -/
def Bp : Bool → Bool → List Bool → Bool
  | _, _, [] => false
  | c, e, false :: p => ((!c && !e) ^^ Bp (!c) (!e) p)
  | c, e, true :: p => (!c ^^ Bp (!c) e p)

/-- The same for the complement of the word. -/
def Bq : Bool → Bool → List Bool → Bool
  | _, _, [] => false
  | c, e, true :: p => ((!c && !e) ^^ Bq (!c) (!e) p)
  | c, e, false :: p => (!c ^^ Bq (!c) e p)

/-- Every second 1 is counted. -/
def Cp : Bool → List Bool → Bool
  | _, [] => false
  | e, false :: p => (!e ^^ Cp (!e) p)
  | e, true :: p => Cp e p

/-- The 2s with an odd number of 1s before them are counted (even for the other start). -/
def Dp : Bool → List Bool → Bool
  | _, [] => false
  | j, false :: p => Dp (!j) p
  | j, true :: p => (j ^^ Dp j p)

variable {c e j : Bool} {p q p' q' : List Bool}

lemma Np_app (p q : List Bool) : Np (p ++ q) = (Np p ^^ Np q) := by
  induction p with
  | nil => simp [Np]
  | cons b p ih => rw [cons_append, Np, Np, ih, Bool.xor_assoc]

lemma Lp_app (p q : List Bool) : Lp (p ++ q) = (Lp p ^^ Lp q) := by
  induction p with
  | nil => simp [Lp]
  | cons b p ih => rw [cons_append, Lp, Lp, ih]; cases Lp p <;> simp

lemma Ap_app (p q : List Bool) : ∀ c, Ap c (p ++ q) = (Ap c p ^^ Ap (c ^^ Lp p) q) := by
  induction p with
  | nil => intro c; simp [Ap, Lp]
  | cons b p ih =>
    intro c
    rw [cons_append, Ap, Ap, ih, Bool.xor_assoc, Lp]
    congr 3; cases c <;> cases Lp p <;> rfl

lemma Bp_app (p q : List Bool) : ∀ c e,
    Bp c e (p ++ q) = (Bp c e p ^^ Bp (c ^^ Lp p) (e ^^ Np p) q) := by
  induction p with
  | nil => intro c e; simp [Bp, Lp, Np]
  | cons b p ih =>
    intro c e
    cases b
    · rw [cons_append, Bp, Bp, ih, Bool.xor_assoc, Lp, Np]
      congr 3 <;> [cases c <;> cases Lp p <;> rfl; cases e <;> cases Np p <;> rfl]
    · rw [cons_append, Bp, Bp, ih, Bool.xor_assoc, Lp, Np]
      congr 3 <;> [cases c <;> cases Lp p <;> rfl; cases e <;> cases Np p <;> rfl]

lemma Bq_app (p q : List Bool) : ∀ c e,
    Bq c e (p ++ q) = (Bq c e p ^^ Bq (c ^^ Lp p) (e ^^ (Lp p ^^ Np p)) q) := by
  induction p with
  | nil => intro c e; simp [Bq, Lp, Np]
  | cons b p ih =>
    intro c e
    cases b
    · rw [cons_append, Bq, Bq, ih, Bool.xor_assoc, Lp, Np]
      congr 3 <;> cases c <;> cases e <;> cases Lp p <;> cases Np p <;> rfl
    · rw [cons_append, Bq, Bq, ih, Bool.xor_assoc, Lp, Np]
      congr 3 <;> cases c <;> cases e <;> cases Lp p <;> cases Np p <;> rfl

lemma Cp_app (p q : List Bool) : ∀ e, Cp e (p ++ q) = (Cp e p ^^ Cp (e ^^ Np p) q) := by
  induction p with
  | nil => intro e; simp [Cp, Np]
  | cons b p ih =>
    intro e
    cases b
    · rw [cons_append, Cp, Cp, ih, Bool.xor_assoc, Np]
      congr 3; cases e <;> cases Np p <;> rfl
    · rw [cons_append, Cp, Cp, ih, Np]; simp

lemma Dp_app (p q : List Bool) : ∀ j, Dp j (p ++ q) = (Dp j p ^^ Dp (j ^^ Np p) q) := by
  induction p with
  | nil => intro e; simp [Dp, Np]
  | cons b p ih =>
    intro j
    cases b
    · rw [cons_append, Dp, Dp, ih, Np]
      congr 2; cases j <;> cases Np p <;> rfl
    · rw [cons_append, Dp, Dp, ih, Bool.xor_assoc, Np]; simp

/-- Crossing twice from the two letters: twofold expansion. -/
lemma id_one (p : List Bool) : ∀ c e, (Bp c e p ^^ Bp (!c) e p) = ((Lp p ^^ Np p) ^^ Cp e p) := by
  induction p with
  | nil => intro c e; rfl
  | cons b p ih =>
    intro c e
    cases b
    · have := ih (!c) (!e)
      rw [Bp, Bp, Lp, Np, Cp]; revert this
      generalize Bp (!c) (!e) p = a; generalize Bp (!!c) (!e) p = b
      generalize Lp p = l; generalize Np p = n; generalize Cp (!e) p = m
      revert c e a b l n m; decide
    · have := ih (!c) e
      rw [Bp, Bp, Lp, Np, Cp]; revert this
      generalize Bp (!c) e p = a; generalize Bp (!!c) e p = b
      generalize Lp p = l; generalize Np p = n; generalize Cp e p = m
      revert c e a b l n m; decide

/-- The same for the complement; here the lower letter changes as well. -/
lemma id_two (p : List Bool) : ∀ c e, (Bq c e p ^^ Bq (!c) (!e) p) = (Np p ^^ Dp (c == e) p) := by
  induction p with
  | nil => intro c e; rfl
  | cons b p ih =>
    intro c e
    cases b
    · have := ih (!c) e
      rw [Bq, Bq, Np, Dp]; revert this
      rw [show ((!c) == e) = !(c == e) by revert c e; decide]
      generalize Bq (!c) e p = a; generalize Bq (!!c) (!e) p = b
      generalize Np p = n; generalize Dp (!(c == e)) p = m
      revert c e a b n m; decide
    · have := ih (!c) (!e)
      rw [Bq, Bq, Np, Dp]; revert this
      rw [show ((!c) == (!e)) = (c == e) by revert c e; decide]
      generalize Bq (!c) (!e) p = a; generalize Bq (!!c) (!!e) p = b
      generalize Np p = n; generalize Dp (c == e) p = m
      revert c e a b n m; decide

lemma Dp_not (p : List Bool) : ∀ j, (Dp j p ^^ Dp (!j) p) = (Lp p ^^ Np p) := by
  induction p with
  | nil => intro j; rfl
  | cons b p ih =>
    intro j
    cases b
    · have := ih (!j)
      rw [Dp, Dp, Lp, Np]; revert this
      generalize Dp (!j) p = a; generalize Dp (!!j) p = b
      generalize Lp p = l; generalize Np p = n
      revert j a b l n; decide
    · have := ih j
      rw [Dp, Dp, Lp, Np]; revert this
      generalize Dp (!j) p = a; generalize Dp j p = b
      generalize Lp p = l; generalize Np p = n
      revert j a b l n; decide

lemma id_three (p : List Bool) : ∀ c e,
    Ap c p = ((Cp e p ^^ Dp (Np p) p) ^^ ((c ^^ e) && Np p)) := by
  induction p with
  | nil => intro c e; cases c <;> cases e <;> rfl
  | cons b p ih =>
    intro c e
    cases b
    · rw [Ap, ih (!c) (!e), Np, Cp, Dp]
      rw [show (!(!false ^^ Np p)) = Np p by cases Np p <;> rfl]
      generalize Dp (Np p) p = a; generalize Cp (!e) p = b; generalize Np p = n
      revert c e a b n; decide
    · rw [Ap, ih (!c) e, Np, Cp, Dp, show (!true ^^ Np p) = Np p by simp]
      generalize Dp (Np p) p = a; generalize Cp e p = b; generalize Np p = n
      revert c e a b n; decide

/-- All the parities of a word. -/
def ph (p : List Bool) : Bool × Bool × (Bool → Bool) × (Bool → Bool → Bool) ×
    (Bool → Bool → Bool) × (Bool → Bool) × (Bool → Bool) :=
  (Np p, Lp p, fun c => Ap c p, fun c e => Bp c e p, fun c e => Bq c e p, fun e => Cp e p,
    fun j => Dp j p)

lemma ph_app (h : ph p = ph p') (h' : ph q = ph q') : ph (p ++ q) = ph (p' ++ q') := by
  simp only [ph, Prod.mk.injEq, funext_iff] at h h' ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h'
  simp only [Np_app, Lp_app, Ap_app, Bp_app, Bq_app, Cp_app, Dp_app, a1, a2, a3, a4, a5, a6, a7, b1,
    b2, b3, b4, b5, b6, b7, implies_true, and_self]

/-! ### Beginnings that occur again -/

/-- The first `n` letters of a one-sided sequence. -/
abbrev pr (n : ℕ) (y : ℕ → Bool) : List Bool := DZ.Ray.pre n y

/-- The `n` letters from site `i` on. -/
def sg (y : ℕ → Bool) (i n : ℕ) : List Bool := pr n fun k => y (i + k)

/-- The first `K` letters occur again at site `i`. -/
def Rt (K : ℕ) (y : ℕ → Bool) (i : ℕ) : Prop := ∀ k < K, y (i + k) = y k

lemma pr_add (y : ℕ → Bool) (a b : ℕ) : pr (a + b) y = pr a y ++ sg y a b := by
  rw [pr, DZ.Ray.pre, List.ofFn_add]; rfl

lemma sg_eq {y : ℕ → Bool} {i n : ℕ} : sg y i n = pr n y ↔ Rt n y i := by
  simp [pr, sg, DZ.Ray.pre, Rt, funext_iff, Fin.forall_iff]

lemma Rt.mono {y : ℕ → Bool} {K M i : ℕ} (h : Rt M y i) (hK : K ≤ M) : Rt K y i :=
  fun k hk => h k (by omega)

/-- **The words between copies form a semigroup, up to their parities.** -/
theorem exists_stable (y : ℕ → Bool) : ∃ K, ∀ M ≥ K, ∀ i j, Rt M y i → Rt M y j →
    ∃ r, Rt M y r ∧ ph (pr r y) = ph (pr i y ++ pr j y) := by
  classical
  let F (K : ℕ) := {g | ∃ i, Rt K y i ∧ ph (pr i y) = g}
  have an : Antitone F := fun K M h g ⟨i, a, b⟩ => ⟨i, a.mono h, b⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ M ≥ K, F M = F K := by
    obtain ⟨K, hK⟩ := Nat.sInf_mem (Set.range_nonempty fun K => (F K).ncard)
    exact ⟨K, fun M h => Set.eq_of_subset_of_ncard_le (an h)
      (hK.le.trans (Nat.sInf_le ⟨M, rfl⟩))⟩
  refine ⟨K, fun M hM i j hi hj => ?_⟩
  have : ph (pr i y) ∈ F (M + j) := by
    rw [hK _ (by omega), ← hK M hM]; exact ⟨i, hi, rfl⟩
  obtain ⟨t, h1, h2⟩ := this
  refine ⟨t + j, fun k hk => ?_, ?_⟩
  · rw [add_assoc, h1 _ (by omega)]; exact hj k hk
  · rw [pr_add, sg_eq.2 (h1.mono (by omega))]; exact ph_app h2 rfl

/-- **The finite part of Lemma 5.** -/
theorem five_fin {y : ℕ → Bool} {c e c' e' : Bool}
    (h1 : ∃ K, ∀ i, Rt K y i → Np (pr i y) = false)
    (h2 : ∀ K, ∃ i, Rt K y i ∧ Lp (pr i y) = true)
    (h3 : ∀ K, ∃ i, Rt K y i ∧ Lp (pr i y) = false ∧ Ap c (pr i y) = true)
    (h4 : ∃ K, ∀ i, Rt K y i → Lp (pr i y) = false → Bp c e (pr i y) = false)
    (h5 : ∃ K, ∀ i, Rt K y i → Lp (pr i y) = false → Bq c' e' (pr i y) = false) : False := by
  obtain ⟨K0, h0⟩ := exists_stable y
  obtain ⟨K1, h1⟩ := h1
  obtain ⟨K4, h4⟩ := h4
  obtain ⟨K5, h5⟩ := h5
  obtain ⟨M, m0, m1, m4, m5⟩ : ∃ M, K0 ≤ M ∧ K1 ≤ M ∧ K4 ≤ M ∧ K5 ≤ M :=
    ⟨K0 + K1 + K4 + K5, by omega, by omega, by omega, by omega⟩
  obtain ⟨t, t1, t2⟩ := h2 M
  obtain ⟨s, s1, s2, s3⟩ := h3 M
  have key : ∀ i, Rt M y i → Lp (pr i y) = true →
      Cp e (pr i y) = true ∧ Dp (c' == e') (pr i y) = false := by
    intro i a b
    have n := h1 i (a.mono m1)
    obtain ⟨r, r1, r2⟩ := h0 M m0 i i a a
    simp only [ph, Prod.mk.injEq, funext_iff] at r2
    obtain ⟨-, u2, -, u4, u5, -, -⟩ := r2
    have l : Lp (pr r y) = false := by rw [u2, Lp_app, b]; rfl
    have x1 := u4 c e
    have x2 := u5 c' e'
    rw [h4 r (r1.mono m4) l, Bp_app, b, n, Bool.xor_true, Bool.xor_false, id_one, b, n] at x1
    rw [h5 r (r1.mono m5) l, Bq_app, b, n, Bool.xor_true, Bool.xor_false, Bool.xor_true, id_two, n]
      at x2
    exact ⟨by revert x1; generalize Cp e (pr i y) = z; revert z; decide, by simpa using x2.symm⟩
  obtain ⟨a1, a2⟩ := key t t1 t2
  obtain ⟨r, r1, r2⟩ := h0 M m0 s t s1 t1
  have n := h1 s (s1.mono m1)
  simp only [ph, Prod.mk.injEq, funext_iff] at r2
  obtain ⟨-, u2, -, -, -, u6, u7⟩ := r2
  obtain ⟨b1, b2⟩ := key r r1 (by rw [u2, Lp_app, s2, t2]; rfl)
  rw [u6, Cp_app, n, Bool.xor_false, a1] at b1
  rw [u7, Dp_app, n, Bool.xor_false, a2, Bool.xor_false] at b2
  have d := Dp_not (pr s y) (c' == e')
  rw [b2, s2, n] at d
  have d0 : Dp false (pr s y) = false := by
    cases h : (c' == e') <;> rw [h] at b2 d
    · exact b2
    · simpa using d
  have f := id_three (pr s y) c e
  rw [s3, n, d0] at f
  revert b1 f; generalize Cp e (pr s y) = z; revert z; cases c <;> cases e <;> decide

end Kol.Aer
