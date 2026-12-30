import RetMove
import RetLevels
import Mathlib.Combinatorics.HalesJewett

/-!
# Long waits return within a bounded number of generations

* `returns` (Theorem 6): below every odd cut of `K`, after every generation `h`, within
  `2 ^ (C·M)` further generations there are an odd and an even descendant with wait more than `M`.
* `chain`: hence a chain of odd cuts with prescribed lower bounds for the waits.
* `progression` (Corollary 8): one infinite chain that contains, for every `r`, `r` odd cuts with
  waits more than `M` whose depths form an arithmetic progression.
-/

namespace Kol.Ret
open Kol.RG

/-! ### Growth below an odd cut -/

lemma P_gap {K a b : ℕ} (hK : 2 ≤ K) (h : a + K ≤ b) : P a + K ≤ P b := by
  have := P_growth (show a ≤ b by omega)
  have := P_mono (show a ≤ b by omega)
  omega

lemma iter_gap {K a b : ℕ} (hK : 2 ≤ K) (h : a + K ≤ b) (n : ℕ) : P^[n] a + K ≤ P^[n] b := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact P_gap hK ih

lemma two_steps {a b : ℕ} (h2 : a + 2 ≤ b) : P (P a) + 3 ≤ P (P b) := by
  have h3 := P_mono h2
  rw [show a + 2 = a + 1 + 1 by omega, P_succ, P_succ] at h3
  by_cases h : k a = true ∨ k (a + 1) = true
  · refine P_gap (by omega) (le_trans ?_ h3)
    have v1 : ∀ x : Bool, 1 ≤ val x := fun x => by cases x <;> decide
    have := v1 (k a)
    have := v1 (k (a + 1))
    rcases h with h | h
    · have : val (k a) = 2 := by rw [h]; rfl
      omega
    · have : val (k (a + 1)) = 2 := by rw [h]; rfl
      omega
  · push Not at h
    have h4 : k a = false := by simpa using h.1
    have h5 : k (a + 1) = false := by simpa using h.2
    rw [h4, h5] at h3
    refine le_trans ?_ (P_mono h3)
    change _ ≤ P (P a + 1 + 1)
    have h6 : k (P a + 1) = !a.bodd := by
      have h7 := k_P (a + 1)
      rw [P_succ, h4, Nat.bodd_succ] at h7; exact h7
    rw [P_succ, P_succ, k_P, h6]
    cases a.bodd <;> simp [val]

lemma four_steps {q : ℕ} (hq : q.bodd = true) : P^[4] q + 3 ≤ P^[4] (q + 1) := by
  have h1 : P q + 1 ≤ P (q + 1) := by rw [P_succ]; unfold val; split_ifs <;> omega
  have h2 : P (P q) + 2 ≤ P (P (q + 1)) := by
    refine le_trans ?_ (P_mono h1)
    rw [P_succ, k_P, hq]; rfl
  exact two_steps h2

lemma growth {q : ℕ} (hq : q.bodd = true) (n : ℕ) :
    P^[n + 4] q + 2 ≤ P^[n + 4] (q + 1) ∧
      4 ^ n ≤ 3 ^ n * (P^[n + 4] (q + 1) - P^[n + 4] q - 2) := by
  induction n with
  | zero => have := four_steps hq; simp only [zero_add, pow_zero]; omega
  | succ n ih =>
    rw [show n + 1 + 4 = (n + 4) + 1 by omega, Function.iterate_succ_apply' P (n + 4) q,
      Function.iterate_succ_apply' P (n + 4) (q + 1)]
    generalize P^[n + 4] q = a at ih ⊢
    generalize P^[n + 4] (q + 1) = b at ih ⊢
    have h1 := P_growth (show a ≤ b by omega)
    have h2 := P_gap le_rfl ih.1
    refine ⟨h2, ?_⟩
    calc 4 ^ (n + 1) = 4 * 4 ^ n := by ring
      _ ≤ 4 * (3 ^ n * (b - a - 2)) := Nat.mul_le_mul_left _ ih.2
      _ = 3 ^ n * (4 * (b - a - 2)) := by ring
      _ ≤ 3 ^ n * (3 * (P b - P a - 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 ^ (n + 1) * (P b - P a - 2) := by ring

/-- After `3J + 10` generations the descendants of an odd cut fill `4·2^J` places. -/
lemma long {q : ℕ} (hq : q.bodd = true) (J : ℕ) {i : ℕ} (hi : 3 * J + 10 ≤ i) :
    P^[i] q + 4 * 2 ^ J ≤ P^[i] (q + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h0 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  rw [Function.iterate_add_apply P n (3 * J + 10) q,
    Function.iterate_add_apply P n (3 * J + 10) (q + 1)]
  refine iter_gap (K := 4 * 2 ^ J) (by omega) ?_ n
  have h1 := (growth hq (3 * (J + 2))).2
  rw [show 3 * (J + 2) + 4 = 3 * J + 10 by ring] at h1
  have h2 : 2 ^ (J + 2) ≤ P^[3 * J + 10] (q + 1) - P^[3 * J + 10] q - 2 := by
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ h1) (show 0 < 3 ^ (3 * (J + 2)) by positivity)
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  rw [pow_add] at h2
  omega

/-! ### Last visits -/

lemma last_visit {g : ℕ → ℤ} (hg : ∀ i, g (i + 1) ≤ g i + 1) {u v : ℕ} (huv : u ≤ v) {c : ℤ}
    (h1 : g u ≤ c) (h2 : c < g v) :
    ∃ w, u ≤ w ∧ w < v ∧ g w = c ∧ (∀ i, w < i → i ≤ v → c < g i) ∧ g v ≤ c + (v - w : ℕ) := by
  induction v, huv using Nat.le_induction with
  | base => omega
  | succ v huv ih =>
    have h3 := hg v
    by_cases h : c < g v
    · obtain ⟨w, a, b, d, e, f⟩ := ih h
      refine ⟨w, a, by omega, d, fun i h4 h5 => ?_, by omega⟩
      rcases Nat.le_succ_iff.mp h5 with h6 | h6
      · exact e i h4 h6
      · rw [h6]; exact h2
    · refine ⟨v, huv, by omega, by omega, fun i h4 h5 => ?_, by omega⟩
      rw [show i = v + 1 by omega]; exact h2

lemma bal_ht (p n : ℕ) : bal kz p n = ht k (p + n) - ht k p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bal_succ, ih, ← add_assoc, ht_succ, show (p : ℤ) + n = ((p + n : ℕ) : ℤ) by push_cast; rfl,
      kz_nat]
    unfold sg sgn; ring

/-- Two cuts of opposite parity with long waits, in an interval on which the height changes by at
least `M + 2`. -/
lemma two_cuts {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {u v M : ℕ} (huv : u ≤ v)
    (h : (M : ℤ) + 2 ≤ ε * (ht k v - ht k u)) : ∃ p p', (u ≤ p ∧ p < v) ∧ (u ≤ p' ∧ p' < v) ∧
      p.bodd = true ∧ p'.bodd = false ∧ (M : ℕ∞) < wait kz p ∧ (M : ℕ∞) < wait kz p' := by
  have step : ∀ i, ε * ht k (i + 1) ≤ ε * ht k i + 1 := fun i => by
    rw [ht_succ]; unfold sgn; rcases hε with rfl | rfl <;> split_ifs <;> omega
  have key : ∀ c : ℤ, ε * ht k u ≤ c → c + (M + 1) ≤ ε * ht k v → ∃ w, u ≤ w ∧ w < v ∧
      ε * ht k w = c ∧ (M : ℕ∞) < wait kz w := by
    intro c h1 h2
    obtain ⟨w, a, b, d, e, f⟩ := last_visit (g := fun i => ε * ht k i) step huv h1 (by omega)
    refine ⟨w, a, b, d, lt_of_lt_of_le (b := ((M + 1 : ℕ) : ℕ∞)) (by exact_mod_cast M.lt_succ_self)
      (le_wait fun m hm h3 => ?_)⟩
    by_contra hc
    have hc : m < M + 1 := by exact_mod_cast not_le.mp hc
    have h4 := e (w + m) (by omega) (by omega)
    rw [bal_ht] at h3
    rw [show ht k (w + m) = ht k w by omega] at h4
    omega
  rw [mul_sub] at h
  obtain ⟨w, a, b, d, e⟩ := key _ le_rfl (by omega)
  obtain ⟨w', a', b', d', e'⟩ := key (ε * ht k u + 1) (by omega) (by omega)
  have p1 := ht_parity k w
  have p2 := ht_parity k w'
  have h3 : w % 2 ≠ w' % 2 := by rcases hε with rfl | rfl <;> omega
  have o : ∀ x : ℕ, x.bodd = true ∧ x % 2 = 1 ∨ x.bodd = false ∧ x % 2 = 0 := fun x => by
    have := Nat.mod_two_of_bodd x
    cases hx : x.bodd <;> rw [hx] at this <;> simp at this ⊢ <;> exact this
  rcases o w with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases o w' with ⟨h7, h8⟩ | ⟨h7, h8⟩
  · omega
  · exact ⟨w, w', ⟨a, b⟩, ⟨a', b'⟩, h5, h7, e, e'⟩
  · exact ⟨w', w, ⟨a', b'⟩, ⟨a, b⟩, h7, h5, e', e⟩
  · omega

/-! ### Theorem 6 -/

/-- `p` is a descendant of `q`, `j` generations below. -/
def Below (j q p : ℕ) : Prop := P^[j] q ≤ p ∧ p < P^[j] (q + 1)

/-- The number of generations that suffices for the threshold `M`. -/
def DD (M : ℕ) : ℕ := 5 * JJ (M + 1) + 10

lemma DD_le {M : ℕ} (hM : 1 ≤ M) : DD M ≤ 2 ^ (12301 * M) := by
  have h1 := JJ_le (M + 1) (by omega)
  calc DD M ≤ 2 * 2 ^ (6150 * (M + 1)) := by unfold DD; omega
    _ = 2 ^ (6150 * (M + 1) + 1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

lemma DD_bound : ∃ C : ℕ, ∀ M : ℕ, 1 ≤ M → DD M ≤ 2 ^ (C * M) := ⟨12301, fun _ => DD_le⟩

lemma returns_DD (M : ℕ) {q : ℕ} (hq : q.bodd = true) (h : ℕ) :
    ∃ j, h < j ∧ j ≤ h + DD M ∧ ∃ p p', Below j q p ∧ Below j q p' ∧ p.bodd = true ∧
      p'.bodd = false ∧ (M : ℕ∞) < wait kz p ∧ (M : ℕ∞) < wait kz p' := by
  set J := JJ (M + 1) with hJ
  obtain ⟨l, hl, x, hx, y, hy, hxy⟩ := K_moving (M + 1) (by omega)
    (long hq J (i := h + (3 * J + 10)) (by omega))
  rw [Finset.mem_Icc, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at hx hy
  push_cast at hxy
  refine ⟨l + (h + (3 * J + 10)), by omega, by unfold DD; omega, ?_⟩
  rcases le_total y x with e | e
  · obtain ⟨p, p', a, b, c⟩ := two_cuts (M := M) (Or.inl rfl) e (by omega)
    exact ⟨p, p', ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, c⟩
  · obtain ⟨p, p', a, b, c⟩ := two_cuts (M := M) (Or.inr rfl) e (by omega)
    exact ⟨p, p', ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, c⟩

/-- **Theorem 6.** Below every odd cut of `K` long waits return within a bounded number of
generations, exponential in the threshold. -/
theorem returns : ∃ C : ℕ, ∀ M : ℕ, 1 ≤ M → ∃ D ≤ 2 ^ (C * M), ∀ q : ℕ, q.bodd = true →
    ∀ h : ℕ, ∃ j, h < j ∧ j ≤ h + D ∧ ∃ p p', Below j q p ∧ Below j q p' ∧ p.bodd = true ∧
      p'.bodd = false ∧ (M : ℕ∞) < wait kz p ∧ (M : ℕ∞) < wait kz p' := by
  obtain ⟨C, hC⟩ := DD_bound
  exact ⟨C, fun M hM => ⟨DD M, hC M hM, fun _ hq h => returns_DD M hq h⟩⟩

/-! ### Chains -/

/-- A chain of odd cuts below a given odd cut, with prescribed lower bounds `T i` for the waits and
gaps at most `2 ^ (C·T i)`. With `T i = i + 1` the waits tend to infinity; with `T` constant the
gaps are bounded. -/
theorem chain : ∃ C : ℕ, ∀ T : ℕ → ℕ, (∀ i, 1 ≤ T i) → ∀ q : ℕ, q.bodd = true →
    ∃ c e : ℕ → ℕ, c 0 = q ∧ ∀ i, 1 ≤ e i ∧ e i ≤ 2 ^ (C * T i) ∧ Below (e i) (c i) (c (i + 1)) ∧
      (c (i + 1)).bodd = true ∧ (T i : ℕ∞) < wait kz (c (i + 1)) := by
  obtain ⟨C, hC⟩ := DD_bound
  refine ⟨C, fun T hT q hq => ?_⟩
  have h : ∀ i (x : {x : ℕ // x.bodd = true}), ∃ (y : {x : ℕ // x.bodd = true}) (j : ℕ), 1 ≤ j ∧
      j ≤ 2 ^ (C * T i) ∧ Below j x y ∧ (T i : ℕ∞) < wait kz (y : ℕ) := fun i x => by
    obtain ⟨j, h1, h2, p, -, h3, -, h4, -, h5, -⟩ := returns_DD (T i) x.2 0
    exact ⟨⟨p, h4⟩, j, h1, by have := hC _ (hT i); omega, h3, h5⟩
  choose f g h1 h2 h3 h4 using h
  let c : ℕ → {x : ℕ // x.bodd = true} := fun n => Nat.rec ⟨q, hq⟩ f n
  have hc : ∀ i, c (i + 1) = f i (c i) := fun _ => rfl
  refine ⟨fun n => (c n).1, fun n => g n (c n), rfl, fun i => ?_⟩
  dsimp only; rw [hc]
  exact ⟨h1 i (c i), h2 i (c i), h3 i (c i), (f i (c i)).2, h4 i (c i)⟩

/-- `x` has an odd descendant with wait more than `M` exactly `r` generations below. -/
def Reach (M x r : ℕ) : Prop := ∃ p, Below r x p ∧ p.bodd = true ∧ (M : ℕ∞) < wait kz p

lemma between {f : ℕ → ℕ} {a b p : ℕ} (hab : a ≤ b) (h1 : f a ≤ p) (h2 : p < f b) :
    ∃ y, a ≤ y ∧ y < b ∧ f y ≤ p ∧ p < f (y + 1) := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    by_cases h : p < f b
    · obtain ⟨y, h3, h4, h5⟩ := ih h; exact ⟨y, h3, by omega, h5⟩
    · exact ⟨b, hab, by omega, by omega, h2⟩

lemma reach_child {M x r : ℕ} (h : Reach M x (r + 1)) : ∃ y, Below 1 x y ∧ Reach M y r := by
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := h
  rw [Function.iterate_succ_apply] at h1 h2
  obtain ⟨y, a, b, c, d⟩ := between (f := P^[r]) (P_mono (Nat.le_succ x)) h1 h2
  exact ⟨y, ⟨a, b⟩, p, ⟨c, d⟩, h3⟩

lemma reach_next {M x r : ℕ} (hr : r ≤ DD M) (h : Reach M x r) :
    ∃ y s, s ≤ DD M ∧ Below 1 x y ∧ Reach M y s ∧ (r = s + 1 ∨ r = 0) := by
  cases r with
  | succ r => obtain ⟨y, h1, h2⟩ := reach_child h; exact ⟨y, r, by omega, h1, h2, Or.inl rfl⟩
  | zero =>
    obtain ⟨p, ⟨h1, h2⟩, h3, -⟩ := h
    obtain rfl : x = p := by change x ≤ p at h1; change p < x + 1 at h2; omega
    obtain ⟨j, h4, h5, p, -, h6, -, h7, -, h8, -⟩ := returns_DD M h3 0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    obtain ⟨y, h9, h10⟩ := reach_child ⟨p, h6, h7, h8⟩
    exact ⟨y, j, by omega, h9, h10, Or.inr rfl⟩

/-- **Corollary 8.** Below every odd cut there is one infinite chain, each cut a child of the one
before, that contains for every `r` some `r` odd cuts with waits more than `M` whose depths form an
arithmetic progression. -/
theorem progression {q : ℕ} (hq : q.bodd = true) (M : ℕ) : ∃ c : ℕ → ℕ, c 0 = q ∧
    (∀ n, P (c n) ≤ c (n + 1) ∧ c (n + 1) < P (c n + 1)) ∧
      ∀ r : ℕ, ∃ a b : ℕ, 0 < b ∧ ∀ i < r, (c (a + b * i)).bodd = true ∧
        (M : ℕ∞) < wait kz (c (a + b * i)) := by
  let X := {z : ℕ × ℕ // z.2 ≤ DD M ∧ Reach M z.1 z.2}
  have h : ∀ z : X, ∃ w : X, Below 1 z.1.1 w.1.1 ∧ (z.1.2 = w.1.2 + 1 ∨ z.1.2 = 0) := fun z => by
    obtain ⟨y, s, h1, h2, h3, h4⟩ := reach_next z.2.1 z.2.2
    exact ⟨⟨(y, s), h1, h3⟩, h2, h4⟩
  choose f h1 h2 using h
  obtain ⟨j, -, h4, p, -, h5, -, h6, -, h7, -⟩ := returns_DD M hq 0
  let z : ℕ → X := fun n => Nat.rec ⟨(q, j), by omega, p, h5, h6, h7⟩ (fun _ => f) n
  have down : ∀ m n, (z n).1.2 = m → (z (n + m)).1.2 = 0 := by
    intro m
    induction m with
    | zero => exact fun n hn => hn
    | succ m ih =>
      intro n hn
      rw [show n + (m + 1) = n + 1 + m by omega]
      refine ih (n + 1) ?_
      have := h2 (z n)
      change (f (z n)).1.2 = m
      omega
  refine ⟨fun n => (z n).1.1, rfl, fun n => h1 (z n), fun r => ?_⟩
  obtain ⟨b, hb, a, col, hc⟩ := Combinatorics.exists_mono_homothetic_copy (Finset.range r)
    (fun n : ℕ => (⟨(z n).1.2, Nat.lt_succ_iff.mpr (z n).2.1⟩ : Fin (DD M + 1)))
  refine ⟨a + col, b, hb, fun i hi => ?_⟩
  have h8 := congrArg Fin.val (hc i (Finset.mem_range.mpr hi))
  have h9 := down _ _ h8
  rw [show b • i + a + (col : ℕ) = a + col + b * i by rw [smul_eq_mul]; ring] at h9
  obtain ⟨p, ⟨h10, h11⟩, h12⟩ := (z (a + col + b * i)).2.2
  rw [h9] at h10 h11
  change (z (a + col + b * i)).1.1 ≤ p at h10
  change p < (z (a + col + b * i)).1.1 + 1 at h11
  obtain rfl : p = (z (a + col + b * i)).1.1 := by omega
  exact h12

/-- The remark after Corollary 8: two odd cuts of a chain with waits more than 82 are at least five
generations apart, so the common difference is at least 5. -/
theorem five_apart {j q p : ℕ} (hj : 0 < j) (h : Below j q p) (hq : q.bodd = true)
    (h1 : (82 : ℕ) < wait kz q) (h2 : (82 : ℕ) < wait kz p) : 5 ≤ j := by
  have ha : KR.Anc j q p := KR_anc.mpr h
  have h3 : 4 ≤ j := spacing KR (m := 0) hj (by rw [KR_up]; exact ha) h2 h1
  by_contra hc
  obtain rfl : j = 4 := by omega
  have h5 : ((54 : ℕ) : ℕ∞) < ((82 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by norm_num)
  have h6 : ((54 : ℕ) : ℕ∞) < KR.far 4 q p :=
    (h5.trans h1).trans_le (Row.wait_le_far (S := KR) one_pos two_pos ha)
  have h4 : kz (P (q : ℤ).toNat : ℕ) = false := (forced KR ha (lt_min (h5.trans h2) h6)).2.1
  rw [kz_nat, Int.toNat_natCast, k_P, hq] at h4
  exact absurd h4 (by simp)

end Kol.Ret

#print axioms Kol.Ret.returns
#print axioms Kol.Ret.chain
#print axioms Kol.Ret.progression
#print axioms Kol.Ret.five_apart
