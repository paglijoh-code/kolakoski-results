import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Crossing algebra for self-readers over `{1, 2, 2^s + 1}`

Section 2.2 of the published note `structure/self-reader-barrier`. Bit sequences are functions
`ℕ → Bool`. A word `V` of positive integers acts on them: bit 0 changes by `|V|`, and the rest is
acted on by the alternating expansion `E (x 0) V`. `S V x n` is the section of `V` at the
first `n` bits of `x`.
-/

namespace Kol
namespace SR

open List

/-- Bit sequences. -/
abbrev Bits := ℕ → Bool

/-- Delete the first bit. -/
def tl (x : Bits) : Bits := fun n => x (n + 1)

/-- The letter `1 + p`. -/
def lt (p : Bool) : ℕ := if p then 2 else 1

/-- Alternating expansion starting with the letter `1 + p`. -/
def E : Bool → List ℕ → List ℕ
  | _, [] => []
  | p, v :: V => replicate v (lt p) ++ E (!p) V

/-- The section of the crossing word `V` at the first `n` bits of `x`. -/
def S : List ℕ → Bits → ℕ → List ℕ
  | V, _, 0 => V
  | V, x, n + 1 => S (E (x 0) V) (tl x) n

/-- The action of a crossing word. -/
def act (V : List ℕ) (x : Bits) : Bits := fun n => x n ^^ (S V x n).length.bodd

/-- The crossing map `g_c` of display (2.1). -/
def g (c : ℕ) (x : Bits) : Bits := act [c] x

@[simp] lemma S_zero (V : List ℕ) (x : Bits) : S V x 0 = V := rfl
lemma S_succ (V : List ℕ) (x : Bits) (n : ℕ) : S V x (n + 1) = S (E (x 0) V) (tl x) n := rfl

lemma act_zero (V : List ℕ) (x : Bits) : act V x 0 = (x 0 ^^ V.length.bodd) := rfl

lemma tl_act (V : List ℕ) (x : Bits) : tl (act V x) = act (E (x 0) V) (tl x) := rfl

/-- Display (2.1). -/
lemma g_zero (c : ℕ) (x : Bits) : g c x 0 = !x 0 := by simp [g, act_zero]

lemma E_append (p : Bool) (U V : List ℕ) : E p (U ++ V) = E p U ++ E (p ^^ U.length.bodd) V := by
  induction U generalizing p with
  | nil => simp [E]
  | cons u U ih => simp [E, ih, Nat.bodd_succ]

lemma E_singleton (p : Bool) (c : ℕ) : E p [c] = replicate c (lt p) := by simp [E]

@[simp] lemma act_nil (x : Bits) : act [] x = x := by
  funext n
  have : ∀ n x, S [] x n = [] := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [S_succ]; exact ih _
  simp [act, this]

lemma S_append (U V : List ℕ) (x : Bits) (n : ℕ) :
    S (U ++ V) x n = S U x n ++ S V (act U x) n := by
  induction n generalizing U V x with
  | zero => rfl
  | succ n ih => rw [S_succ, S_succ, S_succ, E_append, ih, act_zero, tl_act]

lemma act_append (U V : List ℕ) (x : Bits) : act (U ++ V) x = act V (act U x) := by
  funext n
  simp [act, S_append, Nat.bodd_add]

lemma S_congr (V : List ℕ) {x y : Bits} {n : ℕ} (h : ∀ m < n, x m = y m) : S V x n = S V y n := by
  induction n generalizing V x y with
  | zero => rfl
  | succ n ih =>
    rw [S_succ, S_succ, h 0 (by omega)]
    exact ih _ fun m hm => h (m + 1) (by omega)

lemma act_congr (V : List ℕ) {x y : Bits} {n : ℕ} (h : ∀ m ≤ n, x m = y m) :
    act V x n = act V y n := by
  unfold act
  rw [h n le_rfl, S_congr V fun m hm => h m hm.le]

lemma S_add (V : List ℕ) (x : Bits) (m n : ℕ) : S V x (m + n) = S (S V x m) (fun i => x (m + i)) n := by
  induction m generalizing V x with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by ring, S_succ, ih, S_succ]
    congr 1; funext i; show x (m + i + 1) = _; congr 1; ring

lemma length_E (p : Bool) (V : List ℕ) : (E p V).length = V.sum := by
  induction V generalizing p with
  | nil => rfl
  | cons v V ih => simp [E, ih]

/-- The parity of the letter sum of an expansion. -/
lemma sum_E_not (p : Bool) (V : List ℕ) : (E p V).sum + (E (!p) V).sum = 3 * V.sum := by
  induction V generalizing p with
  | nil => rfl
  | cons v V ih =>
    have := ih (!p)
    rw [Bool.not_not] at this
    simp only [E, sum_append, sum_replicate, smul_eq_mul, Bool.not_not, sum_cons]
    cases p <;> simp [lt] at * <;> linarith

lemma bodd3 (n : ℕ) : (3 * n).bodd = n.bodd := by simp [Nat.bodd_mul]

/-! ### Doubling -/

/-- `V` fixes the first `n` bits. -/
def Fx (V : List ℕ) (n : ℕ) : Prop := ∀ x : Bits, ∀ m < n, act V x m = x m

lemma S_sq {V : List ℕ} {n : ℕ} (h : Fx V n) (x : Bits) : S (V ++ V) x n = S V x n ++ S V x n := by
  rw [S_append, S_congr V (h x)]

lemma Fx_sq {V : List ℕ} {n : ℕ} (h : Fx V n) : Fx (V ++ V) (n + 2) := by
  intro x m hm
  rcases Nat.lt_or_ge m n with h1 | h1
  · rw [act_append, h (act V x) m h1, h x m h1]
  · have key : (S (V ++ V) x m).length.bodd = false := by
      obtain rfl | rfl : m = n ∨ m = n + 1 := by omega
      · rw [S_sq h]; simp [Nat.bodd_add]
      · rw [S_add, S_sq h, S_succ, S_zero, length_E]; simp [Nat.bodd_add]
    simp [act, key]

/-- The square formula. -/
lemma sq_len {V : List ℕ} {n : ℕ} (h : Fx V n) (x : Bits) :
    (S (V ++ V) x (n + 2)).length.bodd = ((S V x n).length.bodd && (S V x n).sum.bodd) := by
  rw [S_add, S_sq h, S_succ, S_succ, S_zero, length_E]
  set T := S V x n
  generalize (fun i => x (n + i)) 0 = p
  rw [E_append]
  cases e : T.length.bodd
  · simp [Nat.bodd_add]
  · simp only [Bool.bne_true, sum_append, Bool.true_and]
    rw [sum_E_not, bodd3]

lemma rep_two (a t : ℕ) : replicate (2 ^ (t + 1)) a = replicate (2 ^ t) a ++ replicate (2 ^ t) a := by
  rw [← replicate_add]; congr 1; ring

/-- **Lemma 2.1(i)**, first claim (for every letter `a`). -/
lemma Fx_pow (a t : ℕ) : Fx (replicate (2 ^ t) a) (2 * t) := by
  induction t with
  | zero => intro x m hm; omega
  | succ t ih => rw [rep_two]; exact Fx_sq ih

/-- The section of `1^(2^t)` at `2t` bits. -/
def Sg (t : ℕ) (x : Bits) : List ℕ := S (replicate (2 ^ t) 1) x (2 * t)

/-- `B_t` of the note: the change of bit `2t` under `g_1^(2^t)`. -/
def B (t : ℕ) (x : Bits) : Bool := (Sg t x).length.bodd

lemma B_zero (x : Bits) : B 0 x = true := by simp [B, Sg]

lemma B_succ (t : ℕ) (x : Bits) : B (t + 1) x = (B t x && (Sg t x).sum.bodd) := by
  unfold B Sg
  rw [rep_two]
  exact sq_len (Fx_pow 1 t) x

/-- **Lemma 2.1(ii)**: `B_1 = 1`. -/
lemma B_one (x : Bits) : B 1 x = true := by rw [B_succ, B_zero]; simp [Sg]

/-- **Lemma 2.1(i)**, second claim: `g_2^(2^t)` fixes bit `2t`, for `t ≥ 1`. -/
lemma two_fix (t : ℕ) (x : Bits) : (S (replicate (2 ^ (t + 1)) 2) x (2 * (t + 1))).length.bodd = false := by
  induction t with
  | zero => rw [rep_two, show 2 * (0 + 1) = 0 + 2 by rfl, sq_len (Fx_pow 2 0)]; simp
  | succ t ih =>
    rw [rep_two, show 2 * (t + 1 + 1) = 2 * (t + 1) + 2 by ring, sq_len (Fx_pow 2 (t + 1)), ih]; rfl

/-- `B_{t+1}` depends only on the first `2t` bits. -/
lemma B_congr {t : ℕ} {x y : Bits} (h : ∀ m < 2 * t, x m = y m) : B (t + 1) x = B (t + 1) y := by
  rw [B_succ, B_succ]; unfold B Sg; rw [S_congr _ h]

/-- **Lemma 2.1(ii)**, the dependence on bit `2t - 1`: if `x, y` agree on the first `2t + 1` bits
then `B_{t+2}` changes by `B_{t+1}` times the change of bit `2t + 1`. -/
lemma B_last {t : ℕ} {x y : Bits} (h : ∀ m < 2 * t + 1, x m = y m) :
    (B (t + 2) x ^^ B (t + 2) y) = (B (t + 1) x && (x (2 * t + 1) ^^ y (2 * t + 1))) := by
  have e1 : ∀ x : Bits, Sg (t + 1) x =
      E (x (2 * t + 1)) (S (replicate (2 ^ (t + 1)) 1) x (2 * t + 1)) := by
    intro x
    unfold Sg
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, S_add]; rfl
  have e2 : B (t + 1) y = B (t + 1) x := (B_congr fun m hm => h m (by omega)).symm
  rw [B_succ (t + 1), B_succ (t + 1), e2, e1 x, e1 y, S_congr _ h]
  have e3 : B (t + 1) x = (S (replicate (2 ^ (t + 1)) 1) y (2 * t + 1)).sum.bodd := by
    rw [← e2, B, e1, length_E]
  rw [e3]
  generalize S (replicate (2 ^ (t + 1)) 1) y (2 * t + 1) = T
  have e4 := congrArg Nat.bodd (sum_E_not false T)
  rw [Nat.bodd_add, bodd3] at e4
  rw [← e4, Bool.not_false]
  clear e1 e2 e3 e4
  cases x (2 * t + 1) <;> cases y (2 * t + 1) <;>
    generalize (E false T).sum.bodd = a <;> generalize (E true T).sum.bodd = b <;>
    revert a b <;> decide

/-! ### Iterating `g_1` -/

lemma act_rep (n a : ℕ) (x : Bits) : act (replicate n a) x = (g a)^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [replicate_succ, ← singleton_append, act_append, ih, Function.iterate_succ_apply]; rfl

lemma g_congr (a : ℕ) {x y : Bits} {n : ℕ} (h : ∀ m < n, x m = y m) : ∀ m < n, g a x m = g a y m :=
  fun m hm => act_congr _ fun i hi => h i (by omega)

lemma g_iter_congr (a q : ℕ) {x y : Bits} {n : ℕ} (h : ∀ m < n, x m = y m) :
    ∀ m < n, (g a)^[q] x m = (g a)^[q] y m := by
  induction q generalizing x y with
  | zero => exact h
  | succ q ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih (g_congr a h)

/-- `B_t` is the change of bit `2t` under `g_1^(2^t)`. -/
lemma pow_bit (t : ℕ) (x : Bits) : (g 1)^[2 ^ t] x (2 * t) = (x (2 * t) ^^ B t x) := by
  rw [← act_rep]; rfl

lemma pow_low (t : ℕ) (x : Bits) : ∀ m < 2 * t, (g 1)^[2 ^ t] x m = x m := by
  rw [← act_rep]; exact Fx_pow 1 t x

/-- **Lemma 2.1(ii)**, invariance: `B_t (g_1 x) = B_t x`. -/
lemma B_g (t : ℕ) (x : Bits) : B t (g 1 x) = B t x := by
  have h1 : (g 1)^[2 ^ t] (g 1 x) = g 1 ((g 1)^[2 ^ t] x) :=
    (Function.Commute.iterate_self (g 1) (2 ^ t)) x
  have h2 := pow_bit t (g 1 x)
  rw [h1] at h2
  have h3 : ∀ y : Bits, g 1 y (2 * t) = (y (2 * t) ^^ (S [1] y (2 * t)).length.bodd) := fun _ => rfl
  rw [h3, h3 x, pow_bit, S_congr [1] (pow_low t x)] at h2
  generalize (S [1] x (2 * t)).length.bodd = z at h2
  generalize B t (g 1 x) = a at h2 ⊢
  generalize B t x = b at h2 ⊢
  generalize x (2 * t) = c at h2
  revert a b c z; decide

lemma B_iter (t q : ℕ) (x : Bits) : B t ((g 1)^[q] x) = B t x := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', B_g, ih]

/-- `A_t` of the note. -/
def A (t : ℕ) (x : Bits) : Bool := !x 0 && B t (tl x)

/-- `A_{t+1}` depends only on the first `2t + 1` bits. -/
lemma A_congr {t : ℕ} {x y : Bits} (h : ∀ m < 2 * t + 1, x m = y m) : A (t + 1) x = A (t + 1) y := by
  unfold A
  rw [h 0 (by omega), B_congr (x := tl x) (y := tl y) fun m hm => h (m + 1) (by omega)]

/-- Parity of a number of ones. -/
def xs (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).foldl (fun b i => b ^^ f i) false

@[simp] lemma xs_zero (f : ℕ → Bool) : xs 0 f = false := rfl

lemma xs_succ (n : ℕ) (f : ℕ → Bool) : xs (n + 1) f = (xs n f ^^ f n) := by
  simp [xs, List.range_succ]

lemma xs_congr {n : ℕ} {f h : ℕ → Bool} (e : ∀ i < n, f i = h i) : xs n f = xs n h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xs_succ, xs_succ, ih fun i hi => e i (by omega), e n (by omega)]

lemma xs_add (m n : ℕ) (f : ℕ → Bool) : xs (m + n) f = (xs m f ^^ xs n fun i => f (m + i)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, xs_succ, ih, xs_succ, Bool.xor_assoc]

lemma xs_xor (n : ℕ) (f h : ℕ → Bool) : xs n (fun i => f i ^^ h i) = (xs n f ^^ xs n h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xs_succ, xs_succ, xs_succ, ih]
    cases xs n f <;> cases xs n h <;> cases f n <;> cases h n <;> rfl

lemma xs_and (n : ℕ) (f : ℕ → Bool) (b : Bool) : xs n (fun i => f i && b) = (xs n f && b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [xs_succ, xs_succ, ih]; cases xs n f <;> cases f n <;> cases b <;> rfl

lemma exists_of_xs {n : ℕ} {f : ℕ → Bool} (h : xs n f = true) : ∃ i < n, f i = true := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [xs_succ] at h
    cases e : f n
    · rw [e] at h
      obtain ⟨i, hi, hf⟩ := ih (by simpa using h)
      exact ⟨i, by omega, hf⟩
    · exact ⟨n, by omega, e⟩

/-- **Lemma 2.1(iii)**, display (2.2). -/
theorem A_sum (t : ℕ) (x : Bits) : xs (2 ^ (t + 1)) (fun q => A (t + 1) ((g 1)^[q] x)) = B t x := by
  induction t with
  | zero =>
    rw [B_zero, show 2 ^ (0 + 1) = 1 + 1 by rfl, xs_succ, xs_succ, xs_zero]
    simp only [A, zero_add, B_one, Function.iterate_zero, id, Function.iterate_one, g_zero]
    cases x 0 <;> rfl
  | succ t ih =>
    rw [show 2 ^ (t + 1 + 1) = 2 ^ (t + 1) + 2 ^ (t + 1) by ring, xs_add, ← xs_xor]
    have key : ∀ q, (A (t + 1 + 1) ((g 1)^[q] x) ^^ A (t + 1 + 1) ((g 1)^[2 ^ (t + 1) + q] x)) =
        (A (t + 1) ((g 1)^[q] x) && B (t + 1) x) := by
      intro q
      rw [Function.iterate_add_apply]
      set y := (g 1)^[q] x with hy
      have h1 := pow_low (t + 1) y
      have h2 := pow_bit (t + 1) y
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring] at h1 h2
      have h3 := B_last (t := t) (x := tl y) (y := tl ((g 1)^[2 ^ (t + 1)] y))
        fun m hm => (h1 (m + 1) (by omega)).symm
      have h4 : (tl y (2 * t + 1) ^^ tl ((g 1)^[2 ^ (t + 1)] y) (2 * t + 1)) = B (t + 1) x := by
        show (y (2 * t + 1 + 1) ^^ (g 1)^[2 ^ (t + 1)] y (2 * t + 1 + 1)) = _
        rw [h2, hy, B_iter]
        cases (g 1)^[q] x (2 * t + 1 + 1) <;> cases B (t + 1) x <;> rfl
      rw [h4] at h3
      unfold A
      rw [h1 0 (by omega)]
      cases y 0
      · simpa using h3
      · rfl
    rw [xs_congr fun q _ => key q, xs_and, ih, B_succ t]
    cases B t x <;> simp

/-- Display (2.2) for the `2^(t+1)` cuts after the first one. -/
lemma A_sum' (t : ℕ) (x : Bits) :
    xs (2 ^ (t + 1)) (fun q => A (t + 1) ((g 1)^[1 + q] x)) = B t x := by
  have := A_sum t (g 1 x)
  rw [B_g] at this
  rw [← this]
  apply xs_congr; intro q _
  rw [add_comm 1 q, Function.iterate_add_apply]; rfl

/-- A `t`-candidate whose run has at least `2^(t+1) + 1` cuts has a `(t+1)`-candidate among them,
not the first cut (Lemma 3.1(b)). -/
lemma next_cand {t : ℕ} {x : Bits} (h : A t x = true) :
    ∃ q, 1 ≤ q ∧ q ≤ 2 ^ (t + 1) ∧ A (t + 1) ((g 1)^[q] (tl x)) = true := by
  have hB : B t (tl x) = true := by unfold A at h; simp at h; exact h.2
  rw [← A_sum' t (tl x)] at hB
  obtain ⟨i, hi, hf⟩ := exists_of_xs hB
  exact ⟨1 + i, by omega, by omega, hf⟩

/-- `C_s` of display (2.4), as a function of the ray and the letter of the cut. -/
def C (s : ℕ) (x : Bits) (n : ℕ) : Bool := xs n fun q => A s ((g 1)^[q] (tl x))

/-- **Lemma 2.3(b)**, display (2.5). -/
lemma C_toggle {s : ℕ} {x : Bits} (h : A s x = true) :
    C (s + 1) x (2 ^ (s + 1) + 1) = !C (s + 1) x 1 := by
  have hB : B s (tl x) = true := by unfold A at h; simp at h; exact h.2
  unfold C
  rw [add_comm (2 ^ (s + 1)) 1, xs_add, A_sum' s (tl x), hB]; simp

/-! ### The letter `Q = 2^s + 1` -/

/-- Section parity of crossing `Q` against crossing `1` (Lemma 2.2, second part). -/
lemma S_Q (s : ℕ) (hs : 1 ≤ s) (x : Bits) :
    ((S [2 ^ s + 1] x (2 * s + 1)).length.bodd ^^ (S [1] x (2 * s + 1)).length.bodd) = A s x := by
  rw [S_succ, S_succ, E_singleton, E_singleton, replicate_add, S_append,
    S_congr _ (Fx_pow (lt (x 0)) s (tl x)), length_append, Nat.bodd_add]
  unfold A B Sg
  have h2 : (S (replicate (2 ^ s) 2) (tl x) (2 * s)).length.bodd = false := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    exact two_fix t _
  cases x 0
  · simp [lt]
  · simp [lt, h2]

/-- Crossing `Q` agrees with crossing `1` on the first `2s + 1` bits (Lemma 2.2, first part). -/
lemma g_Q (s : ℕ) (x : Bits) : ∀ m < 2 * s + 1, g (2 ^ s + 1) x m = g 1 x m := by
  intro m hm
  cases m with
  | zero => rw [g_zero, g_zero]
  | succ m =>
    show tl (act _ x) m = tl (act _ x) m
    rw [tl_act, tl_act, E_singleton, E_singleton, replicate_add, act_append]
    exact act_congr _ fun i hi => Fx_pow _ s (tl x) i (by omega)

#guard (List.range 32).all fun n => let x : Bits := fun i => n.testBit i
  xs 8 (fun q => A 3 ((g 1)^[q] x)) == B 2 x

end SR
end Kol
