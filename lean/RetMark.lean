import RetChain
import KolakoskiCore.Squares

/-!
# The conjecture on two rows four levels apart, and a single marked word

* `ConjectureB`: over all cuts `p` of the Kolakoski sequence `K`, with fourth ancestor `q`, the
  minimum of `d(p)` and `e₄(p)` is unbounded. **This is an open statement**; nothing here proves it.
* `single_marked_word`: `ConjectureB` holds if and only if there is an infinite word `t` for which
  the partial sums of `t` are positive, those of `v = E₁⁴(t)` are at most `0` from the fourth letter
  on, and every finite prefix of `1122v` occurs in `K`, or every finite prefix of its exchange does.
-/

namespace Kol.Ret
open List

/-- **Conjecture B (open).** The minimum of the two distances four levels apart is unbounded
in `K`. -/
def ConjectureB : Prop :=
  ∀ N : ℕ, ∃ p q : ℕ, KR.Anc 4 q p ∧ (N : ℕ∞) < min (wait kz p) (KR.far 4 q p)

/-- The first `n` letters of an infinite word. -/
def pf (t : ℕ → Bool) (n : ℕ) : List Bool := (range n).map t

/-- The infinite word obtained from `t` by expanding once with each first letter in `α`. -/
def img (α : List Bool) (t : ℕ → Bool) (n : ℕ) : Bool := (exs α (pf t (n + 1))).getD n false

/-- `w` occurs in `K`; the first letter of `K` is allowed as a starting point. -/
def Occ (w : List Bool) : Prop := ∃ c : ℕ, w = wd kz c w.length

/-- The word `v = E₁⁴(t)`. -/
def v4 (t : ℕ → Bool) : ℕ → Bool := img [false, false, false, false] t

/-- The three conditions on `t`. -/
def Marked (t : ℕ → Bool) : Prop :=
  (∀ r, 1 ≤ r → 0 < hh (pf t r)) ∧ (∀ r, 4 ≤ r → hh (pf (v4 t) r) ≤ 0) ∧
    ((∀ n, Occ ([false, false, true, true] ++ pf (v4 t) n)) ∨
      ∀ n, Occ (([false, false, true, true] ++ pf (v4 t) n).map not))

/-! ### Words and expansions -/

@[simp] lemma length_pf (t : ℕ → Bool) (n : ℕ) : (pf t n).length = n := by simp [pf]

lemma pf_succ (t : ℕ → Bool) (n : ℕ) : pf t (n + 1) = pf t n ++ [t n] := by
  simp [pf, range_succ]

lemma pf_prefix (t : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : pf t m <+: pf t n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pf, pf, range_add, map_append]; exact prefix_append _ _

lemma ex_append (c : Bool) (u v : List Bool) :
    ex c (u ++ v) = ex c u ++ ex (c ^^ u.length.bodd) v := by
  simp only [ex_eq, E_append]

lemma exs_prefix {u v : List Bool} (h : u <+: v) (α : List Bool) : exs α u <+: exs α v := by
  induction α generalizing u v with
  | nil => exact h
  | cons c α ih =>
    obtain ⟨r, rfl⟩ := h
    exact ih (by rw [ex_append]; exact prefix_append _ _)

lemma le_length_ex (c : Bool) (w : List Bool) : w.length ≤ (ex c w).length := by
  induction w generalizing c with
  | nil => simp
  | cons x w ih => have := ih (!c); cases x <;> simp only [ex, length_cons] <;> omega

lemma le_length_exs (α w : List Bool) : w.length ≤ (exs α w).length := by
  induction α generalizing w with
  | nil => exact le_rfl
  | cons c α ih => exact (le_length_ex c w).trans (ih _)

/-- `img` is the infinite expansion: expanding a prefix gives a prefix. -/
theorem exs_pf (α : List Bool) (t : ℕ → Bool) (m : ℕ) :
    exs α (pf t m) = pf (img α t) (exs α (pf t m)).length := by
  apply ext_getElem (by simp)
  intro i h1 _
  have h3 : i < (exs α (pf t (i + 1))).length := by
    have := le_length_exs α (pf t (i + 1)); rw [length_pf] at this; omega
  have h4 : (pf (img α t) (exs α (pf t m)).length)[i]'(by simpa using h1) =
      (exs α (pf t (i + 1)))[i] := by
    simp [pf, img, getD_eq_getElem?_getD]
    rw [getElem?_eq_getElem (by simpa [pf] using h3)]; rfl
  rw [h4]
  rcases le_total m (i + 1) with h | h
  · exact (exs_prefix (pf_prefix t h) α).getElem h1
  · exact ((exs_prefix (pf_prefix t h) α).getElem h3).symm

lemma ex_not (b c : Bool) (w : List Bool) : ex (b ^^ c) w = (ex c w).map (b ^^ ·) := by
  induction w generalizing c with
  | nil => rfl
  | cons x w ih =>
    have := ih (!c)
    rw [show (b ^^ !c) = !(b ^^ c) by cases b <;> cases c <;> rfl] at this
    cases x <;> simp [ex, this]

lemma exs4 (b : Bool) (w : List Bool) : exs [false, false, false, b] w =
    (exs [false, false, false, false] w).map (b ^^ ·) := by
  have := ex_not b false (exs [false, false, false] w)
  rw [Bool.xor_false] at this; exact this

lemma hh_map (b : Bool) (w : List Bool) : hh (w.map (b ^^ ·)) = -sg b * hh w := by
  induction w with
  | nil => simp [hh]
  | cons x w ih =>
    simp only [hh, map_cons, sum_cons] at ih ⊢
    rw [ih]; cases b <;> cases x <;> simp [sg] <;> ring

lemma hh_append (u v : List Bool) : hh (u ++ v) = hh u + hh v := by simp [hh]

/-- A walk that starts in direction `e` and does not return stays on that side. -/
lemma side {t : ℤ → Bool} {p : ℤ} {n : ℕ} (h : ∀ i, 0 < i → i ≤ n → bal t p i ≠ 0) :
    ∀ i, 0 < i → i ≤ n → 0 < sg (t p) * bal t p i := by
  intro i hi hn
  induction i with
  | zero => omega
  | succ i ih =>
    have h1 := h (i + 1) hi hn
    rw [bal_succ] at h1 ⊢
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · cases e : t p <;> simp [sg, e]
    · have h2 := ih h0 (by omega)
      cases e : t p <;> cases e' : t (p + i) <;> simp only [sg, e, e', ite_true, ite_false,
        Bool.false_eq_true] at h1 h2 ⊢ <;> omega

/-- A property of finite words that always allows one more letter holds along an infinite word. -/
lemma konig {Q : List Bool → Prop} (h0 : Q []) (hs : ∀ w, Q w → ∃ b, Q (w ++ [b])) :
    ∃ t : ℕ → Bool, ∀ n, Q (pf t n) := by
  classical
  choose! f hf using hs
  let W : ℕ → List Bool := fun n => Nat.rec [] (fun _ w => w ++ [f w]) n
  have hW : ∀ n, W (n + 1) = W n ++ [f (W n)] := fun _ => rfl
  refine ⟨fun n => f (W n), fun n => ?_⟩
  have e : ∀ n, pf (fun n => f (W n)) n = W n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pf_succ, ih, hW]
  rw [e]
  induction n with
  | zero => exact h0
  | succ n ih => rw [hW]; exact hf _ ih

/-! ### Words at a cut of `K`, and the way back to the row of run lengths -/

/-- The word `u` stands right after cut `x` of `K`. -/
def At : ℕ → List Bool → Prop
  | _, [] => True
  | x, a :: u => k x = a ∧ At (x + 1) u

lemma at_iff {x : ℕ} {u : List Bool} : At x u ↔ u = wd kz x u.length := by
  induction u generalizing x with
  | nil => simp [At, wd]
  | cons a u ih =>
    rw [At, ih, length_cons, wd_cons, kz_nat, cons.injEq, Nat.cast_add, Nat.cast_one]
    exact and_congr_left fun _ => eq_comm

lemma at_append {x : ℕ} {u v : List Bool} : At x (u ++ v) ↔ At x u ∧ At (x + u.length) v := by
  induction u generalizing x with
  | nil => simp [At]
  | cons a u ih =>
    rw [cons_append, At, ih, At, length_cons, and_assoc, add_assoc, add_comm 1]

lemma At.pre {x : ℕ} {u v : List Bool} (h : At x v) (hu : u <+: v) : At x u := by
  obtain ⟨r, rfl⟩ := hu; exact (at_append.mp h).1

lemma At.bal {x : ℕ} {u : List Bool} (h : At x u) : Ret.bal kz x u.length = hh u := by
  rw [← hh_wd, ← at_iff.mp h]

lemma exs_snoc (α u : List Bool) (z : Bool) : ∃ z', exs α u ++ [z'] <+: exs α (u ++ [z]) := by
  induction α generalizing u z with
  | nil => exact ⟨z, prefix_rfl⟩
  | cons c α ih =>
    have h1 : ex c u ++ [c ^^ u.length.bodd] <+: ex c (u ++ [z]) := by
      rw [ex_append]
      cases z
      · exact prefix_rfl
      · exact ⟨[c ^^ u.length.bodd], by simp [ex]⟩
    obtain ⟨z', h2⟩ := ih (ex c u) (c ^^ u.length.bodd)
    exact ⟨z', h2.trans (exs_prefix h1 α)⟩

/-- Reading run lengths: an expansion at a run start of `K`, without its last run, comes from the
word at the same place of the row of run lengths. -/
lemma desub {A : List Bool} : ∀ {x : ℕ} {b z : Bool}, x.bodd = b → At (P x) (ex b (A ++ [z])) →
    At x A := by
  induction A with
  | nil => intros; trivial
  | cons a A ih =>
    intro x b z hb h
    obtain ⟨y, Y, hY⟩ : ∃ y Y, A ++ [z] = y :: Y := by cases A <;> simp
    have h1 : ex (!b) (A ++ [z]) = (!b) :: (ex (!b) (A ++ [z])).tail := by
      rw [hY]; cases y <;> rfl
    have hk : k (P x + 1) = (if k x then b else !b) := by
      cases e : k x
      · have := k_P (x + 1); rw [P_succ, e] at this
        simpa [val, Nat.bodd_succ, hb] using this
      · simpa [hb] using k_P_succ e
    cases a
    · have h2 : At (P x) (b :: ex (!b) (A ++ [z])) := h
      have h3 := h2.2
      have h4 := h3
      rw [h1] at h4
      have h5 := h4.1
      rw [hk] at h5
      have e : k x = false := by
        cases e : k x
        · rfl
        · rw [e] at h5; cases b <;> simp at h5
      refine ⟨e, ih (b := !b) (z := z) (by simp [Nat.bodd_succ, hb]) ?_⟩
      rw [P_succ, e]; exact h3
    · have h2 : At (P x) (b :: b :: ex (!b) (A ++ [z])) := h
      have h5 := h2.2.1
      rw [hk] at h5
      have e : k x = true := by
        cases e : k x
        · rw [e] at h5; cases b <;> simp at h5
        · rfl
      refine ⟨e, ih (b := !b) (z := z) (by simp [Nat.bodd_succ, hb]) ?_⟩
      rw [P_succ, e]; exact h2.2.2

/-- A complete run of length two before a run start. -/
lemma back {s x : ℕ} (hs : 2 ≤ s) (hx : P x = s) (h : k (s - 1) = k (s - 2)) :
    ∃ y, x = y + 1 ∧ k y = true ∧ P y = s - 2 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · rw [P_zero] at hx; omega
    · omega⟩
  rw [P_succ] at hx
  cases e : k y
  · rw [e] at hx; simp only [val, Bool.false_eq_true, ite_false] at hx
    have hy : 1 ≤ y := by
      by_contra hc
      rw [show y = 0 by omega, P_zero] at hx; omega
    have h1 := SQ.k_pred_P hy
    have h2 := k_P y
    rw [show P y - 1 = s - 2 by omega] at h1
    rw [show P y = s - 1 by omega, h, h1] at h2
    cases y.bodd <;> simp at h2
  · rw [e] at hx; simp only [val, ite_true] at hx
    exact ⟨y, rfl, e, by omega⟩

/-- The first letters of the four images of the letter after cut `n` of `K`. -/
lemma KR_ph4 (n : ℕ) :
    KR.ph 4 n = [n.bodd, (P n).bodd, (P (P n)).bodd, (P (P (P n))).bodd] := by
  simp [Row.ph, KR, kz, k_P]

lemma KR_R4 (n : ℕ) : KR.R 4 n = (P (P (P (P n))) : ℕ) := KR_R 4 n

/-! ### From the conjecture to a marked word -/

/-- Pairs with arbitrarily large distances and top word `w`; `c` is the last phase. -/
def Good (c : Bool) (w : List Bool) : Prop := ∀ N : ℕ, ∃ p q : ℕ, KR.Anc 4 q p ∧
  (N : ℕ∞) < min (wait kz p) (KR.far 4 q p) ∧ KR.ph 4 q = [false, false, false, c] ∧ At q w

lemma good_nil (h : ConjectureB) : ∃ c, Good c [] := by
  by_contra hc
  simp only [not_exists, Good, not_forall] at hc
  obtain ⟨N0, h0⟩ := hc false
  obtain ⟨N1, h1⟩ := hc true
  obtain ⟨p, q, ha, hN⟩ := h (N0 + N1 + 54)
  have lt : ∀ m : ℕ, m ≤ N0 + N1 + 54 → (m : ℕ∞) < min (wait kz p) (KR.far 4 q p) := fun m hm =>
    lt_of_le_of_lt (by exact_mod_cast hm) hN
  have hf := forced KR ha (lt 54 (by omega))
  have hp : KR.ph 4 q = [false, false, false, (P (P (P q))).bodd] := by
    obtain ⟨-, e1, e2, e3, -⟩ := hf
    have : KR.ph 4 q = [KR.x 3 (KR.r 3 q), KR.x 2 (KR.r 2 (KR.r 3 q)),
      KR.x 1 (KR.r 1 (KR.r 2 (KR.r 3 q))), KR.x 0 (KR.r 0 (KR.r 1 (KR.r 2 (KR.r 3 q))))] := rfl
    have h2 := KR_ph4 q
    rw [this, e1, e2, e3] at h2
    rw [this, e1, e2, e3]
    simp only [cons.injEq] at h2 ⊢
    exact ⟨trivial, trivial, trivial, h2.2.2.2⟩
  cases e : (P (P (P q))).bodd
  · exact h0 p q ⟨ha, lt N0 (by omega), by rw [hp, e], trivial⟩
  · exact h1 p q ⟨ha, lt N1 (by omega), by rw [hp, e], trivial⟩

lemma good_snoc {c : Bool} {w : List Bool} (h : Good c w) : ∃ b, Good c (w ++ [b]) := by
  by_contra hc
  simp only [not_exists, Good, not_forall] at hc
  obtain ⟨N0, h0⟩ := hc false
  obtain ⟨N1, h1⟩ := hc true
  obtain ⟨p, q, ha, hN, hp, hw⟩ := h (N0 + N1)
  have lt : ∀ m : ℕ, m ≤ N0 + N1 → (m : ℕ∞) < min (wait kz p) (KR.far 4 q p) := fun m hm =>
    lt_of_le_of_lt (by exact_mod_cast hm) hN
  cases e : k (q + w.length)
  · exact h0 p q ⟨ha, lt N0 (by omega), hp, at_append.mpr ⟨hw, e, trivial⟩⟩
  · exact h1 p q ⟨ha, lt N1 (by omega), hp, at_append.mpr ⟨hw, e, trivial⟩⟩

/-- What one pair with large distances says about the word `t` and its image. -/
lemma pair_facts {c : Bool} {t : ℕ → Bool} (h : ∀ n, Good c (pf t n)) (n : ℕ) : ∃ p q : ℕ,
    At q (pf t n) ∧ KR.ph 4 q = [false, false, false, c] ∧ k q = true ∧
      p = P (P (P (P q))) + 3 ∧ (∀ i, 0 < i → i ≤ n → bal kz q i ≠ 0) ∧
        ∀ i, 0 < i → i ≤ n → bal kz p i ≠ 0 := by
  obtain ⟨p, q, ha, hN, hp, hw⟩ := h n (9 * n + 54)
  have hf := forced KR ha (lt_of_le_of_lt (by exact_mod_cast (by omega : 54 ≤ 9 * n + 54)) hN)
  have h0 : (p : ℤ) = (P (P (P (P q))) : ℕ) + 3 := by rw [← KR_R4]; exact hf.2.2.2.2
  obtain ⟨hN1, hN2⟩ := lt_min_iff.mp hN
  refine ⟨p, q, hw, hp, by rw [← kz_nat]; exact hf.1, by omega, ?_, ?_⟩
  · intro i hi hn e
    have h1 := wait_le hi e
    rcases wait_spec kz q with e1 | ⟨m, e1, -, -, -⟩
    · rw [e1] at h1; simp at h1
    · rw [e1] at h1
      have h1' : m ≤ i := by exact_mod_cast h1
      rw [Row.far_eq (S := KR) (k := 4) e1] at hN2
      have h2 : 9 * n + 54 < (KR.R 4 (q + m) - p).toNat := by exact_mod_cast hN2
      have h3 := R_nine ha.1 m
      have := ha.2.1
      omega
  · intro i hi hn e
    have h1 := hN1.trans_le (wait_le hi e)
    have : 9 * n + 54 < i := by exact_mod_cast h1
    omega

theorem marked_of_conjecture (h : ConjectureB) : ∃ t, Marked t := by
  obtain ⟨c, hc⟩ := good_nil h
  obtain ⟨t, ht⟩ := konig hc fun _ => good_snoc
  have hpos : ∀ r, 1 ≤ r → 0 < hh (pf t r) := by
    intro r hr
    obtain ⟨p, q, hw, -, hk, -, h1, -⟩ := pair_facts ht r
    have := side h1 r hr le_rfl
    rw [kz_nat, hk] at this
    have e := hw.bal
    rw [length_pf] at e
    rw [← e]; simpa [sg] using this
  have t0 : t 0 = true := by
    have := hpos 1 le_rfl
    cases e : t 0
    · simp [pf, hh, sg, e] at this
    · rfl
  -- the image below, up to exchange
  have below : ∀ {q : ℕ} {n : ℕ}, At q (pf t n) → KR.ph 4 q = [false, false, false, c] →
      At (P (P (P (P q)))) ((pf (v4 t) (exs [false, false, false, false] (pf t n)).length).map
        (c ^^ ·)) := by
    intro q n hw hp
    have h1 := KR.wd_R 4 n (q := q) (fun _ => by omega)
    rw [show KR.x 4 = kz from rfl, show KR.x 0 = kz from rfl, KR_R4, hp, exs4] at h1
    have h2 := at_iff.mp hw
    rw [length_pf] at h2
    rw [← h2] at h1
    rw [v4, ← exs_pf, at_iff, h1, length_wd]
  have hl : ∀ n, n ≤ (exs [false, false, false, false] (pf t n)).length := fun n => by
    simpa using le_length_exs [false, false, false, false] (pf t n)
  have v3 : ∀ r, 4 ≤ r → [false, true, true, false] <+: pf (v4 t) r := by
    intro r hr
    have h1 : [false, true, true, false, false] <+: pf (v4 t)
        (exs [false, false, false, false] (pf t r)).length := by
      rw [v4, ← exs_pf]
      refine IsPrefix.trans ?_ (exs_prefix (pf_prefix t (show 1 ≤ r by omega)) _)
      simp only [pf, range_one, map_cons, map_nil, t0]; exact prefix_rfl
    exact prefix_of_prefix_length_le ((prefix_append [false, true, true, false] [false]).trans h1)
      (pf_prefix _ (hl r)) (by simpa using hr)
  refine ⟨t, hpos, ?_, ?_⟩
  · intro r hr
    obtain ⟨p, q, hw, hp, hk, e, -, h2⟩ := pair_facts ht r
    have hb := (below hw hp).pre ((pf_prefix (v4 t) (hl r)).map (c ^^ ·))
    have h3 := hb.bal
    rw [length_map, length_pf, hh_map] at h3
    have h4 := (hb.pre ((v3 r hr).map (c ^^ ·)))
    have h5 := (h4.pre (show [c, !c, !c] <+: _ from ⟨[c], by cases c <;> rfl⟩)).bal
    have h6 : k p = c := by
      have := h4.2.2.2.1
      rw [e]; simpa [add_assoc] using this
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ r by omega)
    rw [bal_add, show ((P (P (P (P q))) : ℕ) : ℤ) + (3 : ℕ) = (p : ℕ) by rw [e]; push_cast; rfl] at h3
    have h7 := side h2 m (by omega) (by omega)
    rw [kz_nat, h6] at h7
    change bal kz _ 3 = _ at h5
    rw [h5] at h3
    generalize hh (pf (v4 t) (3 + m)) = z at h3 ⊢
    generalize bal kz p m = y at h3 h7
    cases c <;> simp [hh, sg] at h3 h7 <;> omega
  · have key : ∀ n, Occ (([false, false, true, true] ++ pf (v4 t) n).map (c ^^ ·)) := by
      intro n
      obtain ⟨p, q, hw, hp, hk, -, h1, -⟩ := pair_facts ht (n + 2)
      have hk1 : k (q + 1) = true := by
        have := h1 2 two_pos (by omega)
        rw [bal_succ, bal_succ, bal_zero] at this
        push_cast at this
        rw [add_zero, kz_nat, hk, show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) by push_cast; rfl,
          kz_nat] at this
        cases e : k (q + 1)
        · rw [e] at this; simp [sg] at this
        · rfl
      obtain ⟨u, rfl⟩ : ∃ u, q = u + 1 := ⟨q - 1, by
        rcases Nat.eq_zero_or_pos q with rfl | h
        · rw [k_zero] at hk; simp at hk
        · omega⟩
      have hu : k u = false := by
        rcases FC.no_222 u with h | h | h
        · exact h
        · rw [hk] at h; simp at h
        · rw [show u + 2 = u + 1 + 1 by omega, hk1] at h; simp at h
      rw [KR_ph4] at hp
      simp only [cons.injEq, and_true] at hp
      obtain ⟨p1, p2, p3, p4⟩ := hp
      have b1 : u.bodd = true := by simpa [Nat.bodd_succ] using p1
      have e1 : P (u + 1) = P u + 1 := by rw [P_succ, hu]; rfl
      rw [e1] at p2 p3 p4
      have b2 : (P u).bodd = true := by simpa [Nat.bodd_succ] using p2
      have k1 : k (P u) = true := by rw [k_P, b1]
      have e2 : P (P u + 1) = P (P u) + 2 := by rw [P_succ, k1]; rfl
      rw [e2] at p3 p4
      have b3 : (P (P u)).bodd = false := by simpa [Nat.bodd_succ] using p3
      have k2 : k (P (P u)) = true := by rw [k_P, b2]
      have k3 : k (P (P u) + 1) = true := by rw [k_P_succ k1, b2]
      have e3 : P (P (P u) + 2) = P (P (P u)) + 4 := by
        rw [show P (P u) + 2 = P (P u) + 1 + 1 from rfl, P_succ, P_succ, k2, k3]; rfl
      rw [e3] at p4
      have b4 : (P (P (P u))).bodd = c := by simpa [Nat.bodd_succ] using p4
      have h2 := KR.wd_R 4 (n + 3) (q := u) (fun _ => by omega)
      rw [show KR.x 4 = kz from rfl, show KR.x 0 = kz from rfl, KR_R4, KR_ph4, b1, b2, b3, b4] at h2
      have h3 : At u (false :: pf t (n + 2)) := ⟨hu, hw⟩
      have h4 := at_iff.mp h3
      rw [length_cons, length_pf] at h4
      rw [← h4] at h2
      have h5 : exs [true, true, false, c] (false :: pf t (n + 2)) =
          [c, !c] ++ (([false, false, true, true].map (c ^^ ·)) ++
            exs [false, false, false, c] (pf t (n + 2))) := by cases c <;> rfl
      rw [h5, exs4, exs_pf, ← map_append] at h2
      have h6 : ([false, false, true, true] ++ pf (v4 t) n).map (c ^^ ·) <:+: wd kz
          (P (P (P (P u))) : ℕ) (KR.R 4 (u + (n + 3 : ℕ)) - (P (P (P (P u))) : ℕ)).toNat := by
        rw [← h2]
        refine IsInfix.trans (IsPrefix.isInfix (IsPrefix.map _ ?_)) (suffix_append _ _).isInfix
        exact (prefix_append_right_inj _).mpr (pf_prefix _ ((Nat.le_add_right n 2).trans (hl (n + 2))))
      obtain ⟨m, hm⟩ := wd_infix h6
      exact ⟨P (P (P (P u))) + m, by push_cast; exact hm⟩
    cases c
    · left; simpa using key
    · right; intro n; have := key n
      rwa [show (fun x => true ^^ x) = not from funext fun x => by cases x <;> rfl] at this

/-! ### From a marked word to the conjecture -/

theorem conjecture_of_marked {t : ℕ → Bool} (h : Marked t) : ConjectureB := by
  obtain ⟨hpos, hneg, hocc⟩ := h
  obtain ⟨b, hocc⟩ : ∃ b : Bool, ∀ n, Occ (([false, false, true, true] ++ pf (v4 t) n).map
      (b ^^ ·)) := by
    rcases hocc with h | h
    · exact ⟨false, by simpa using h⟩
    · exact ⟨true, fun n => by
        rw [show (fun x => true ^^ x) = not from funext fun x => by cases x <;> rfl]; exact h n⟩
  have t0 : t 0 = true := by
    have := hpos 1 le_rfl
    cases e : t 0
    · simp [pf, hh, sg, e] at this
    · rfl
  intro N
  set n := N + 4 with hn
  obtain ⟨c, hc⟩ := hocc (exs [false, false, false, false] (pf t (n + 4))).length
  rw [v4, ← exs_pf, map_append, ← exs4, ← at_iff, at_append] at hc
  obtain ⟨⟨m0, m1, m2, m3, -⟩, hX⟩ := hc
  simp only [length_map, length_cons, length_nil, Nat.reduceAdd] at hX
  simp only [Bool.xor_false, Bool.xor_true] at m0 m1 m2 m3
  -- the first letters of the images of prefixes
  have hd : ∀ m, 1 ≤ m → ∃ r, pf t m = true :: r := by
    intro m hm
    obtain ⟨r, hr⟩ := pf_prefix t hm
    exact ⟨r, by rw [← hr]; simp [pf, t0]⟩
  -- row 1
  have q4 : k (c + 4) = b := by
    obtain ⟨r, hr⟩ := hd (n + 4) (by omega)
    rw [hr] at hX; exact hX.1
  obtain ⟨x1, hx1⟩ := (RO.bd_iff (show 1 ≤ c + 4 by omega)).mpr (by
    rw [q4, show c + 4 - 1 = c + 1 + 1 + 1 by omega, m3]; cases b <;> simp)
  have b1 : x1.bodd = b := by rw [← k_P, hx1, q4]
  obtain ⟨y1, rfl, ky1, py1⟩ := back (by omega) hx1 (by
    rw [show c + 4 - 1 = c + 1 + 1 + 1 by omega, show c + 4 - 2 = c + 1 + 1 by omega, m3, m2])
  obtain ⟨y2, rfl, ky2, -⟩ := back (by omega) py1 (by
    rw [show c + 4 - 2 - 1 = c + 1 by omega, show c + 4 - 2 - 2 = c by omega, m1, m0])
  have a1 : At (y2 + 1 + 1) (exs [false, false, false] (pf t (n + 3))) := by
    obtain ⟨z, hz⟩ := exs_snoc [false, false, false] (pf t (n + 3)) (t (n + 3))
    rw [← pf_succ] at hz
    refine desub (z := z) b1 ?_
    rw [hx1]
    exact hX.pre (exs_prefix hz [b])
  -- row 2
  have k1 : k (y2 + 1 + 1) = false := by
    obtain ⟨r, hr⟩ := hd (n + 3) (by omega)
    rw [hr] at a1; exact a1.1
  obtain ⟨x2, hx2⟩ := (RO.bd_iff (show 1 ≤ y2 + 1 + 1 by omega)).mpr (by
    rw [k1, show y2 + 1 + 1 - 1 = y2 + 1 by omega, ky1]; simp)
  have b2 : x2.bodd = false := by rw [← k_P, hx2, k1]
  obtain ⟨y3, rfl, ky3, -⟩ := back (by omega) hx2 (by
    rw [show y2 + 1 + 1 - 1 = y2 + 1 by omega, show y2 + 1 + 1 - 2 = y2 by omega, ky1, ky2])
  have a2 : At (y3 + 1) (exs [false, false] (pf t (n + 2))) := by
    obtain ⟨z, hz⟩ := exs_snoc [false, false] (pf t (n + 2)) (t (n + 2))
    rw [← pf_succ] at hz
    refine desub (z := z) b2 ?_
    rw [hx2]
    exact a1.pre (exs_prefix hz [false])
  -- row 3
  have k2 : k (y3 + 1) = false := by
    obtain ⟨r, hr⟩ := hd (n + 2) (by omega)
    rw [hr] at a2; exact a2.1
  obtain ⟨x3, hx3⟩ := (RO.bd_iff (show 1 ≤ y3 + 1 by omega)).mpr (by
    rw [k2, show y3 + 1 - 1 = y3 by omega, ky3]; simp)
  have b3 : x3.bodd = false := by rw [← k_P, hx3, k2]
  have a3 : At x3 (exs [false] (pf t (n + 1))) := by
    obtain ⟨z, hz⟩ := exs_snoc [false] (pf t (n + 1)) (t (n + 1))
    rw [← pf_succ] at hz
    refine desub (z := z) b3 ?_
    rw [hx3]
    exact a2.pre (exs_prefix hz [false])
  -- row 4
  obtain ⟨k3, k4⟩ : k x3 = false ∧ k (x3 + 1) = false := by
    obtain ⟨r, hr⟩ := hd (n + 1) (by omega)
    rw [hr] at a3; exact ⟨a3.1, a3.2.1⟩
  obtain ⟨q, hq⟩ : ∃ q, P q = x3 := by
    rcases Nat.eq_zero_or_pos x3 with h | h
    · exact ⟨0, by rw [P_zero, h]⟩
    · refine (RO.bd_iff h).mpr ?_
      rw [k3]
      rcases no_111 (x3 - 1) with h' | h' | h'
      · rw [h']; simp
      · rw [show x3 - 1 + 1 = x3 by omega, k3] at h'; simp at h'
      · rw [show x3 - 1 + 2 = x3 + 1 by omega, k4] at h'; simp at h'
  have b4 : q.bodd = false := by rw [← k_P, hq, k3]
  have a4 : At q (pf t n) := by
    refine desub (z := t n) b4 ?_
    rw [hq, ← pf_succ]; exact a3
  -- the two waits
  have hq0 : k q = true := by
    obtain ⟨r, hr⟩ := hd n (by omega)
    rw [hr] at a4; exact a4.1
  have hR : P (P (P (P q))) = c + 4 := by rw [hq, hx3, hx2, hx1]
  have hA : KR.Anc 4 q ((c + 4 + 3 : ℕ) : ℤ) := by
    have h1 := congrArg length (KR.wd_R 4 1 (q := q) (fun _ => by omega))
    rw [KR_ph4, hq, hx3, hx2, b1, b2, b3, b4, length_wd, show KR.x 4 = kz from rfl,
      show wd kz q 1 = [true] by simp [wd, kz_nat, hq0], KR_R4, hR] at h1
    have h2 : (exs [false, false, false, b] [true]).length = 5 := by cases b <;> rfl
    rw [h2] at h1
    refine ⟨fun _ => by omega, ?_, ?_⟩
    · rw [KR_R4, hR]; push_cast; omega
    · push_cast at h1 ⊢; omega
  refine ⟨c + 4 + 3, q, hA, ?_⟩
  have w1 : ((N + 1 : ℕ) : ℕ∞) ≤ wait kz q := le_wait fun m hm e => by
    by_contra hc
    have hc : m < N + 1 := by exact_mod_cast not_le.mp hc
    have h1 := (a4.pre (pf_prefix t (show m ≤ n by omega))).bal
    rw [length_pf, e] at h1
    have := hpos m hm; omega
  have w2 : ((N + 1 : ℕ) : ℕ∞) ≤ wait kz ((c + 4 + 3 : ℕ) : ℤ) := le_wait fun m hm e => by
    by_contra hc
    have hc : m < N + 1 := by exact_mod_cast not_le.mp hc
    have hl := le_length_exs [false, false, false, false] (pf t (n + 4))
    rw [length_pf] at hl
    rw [exs4, exs_pf] at hX
    have h1 := (hX.pre ((pf_prefix _ (show 3 + m ≤ _ by omega)).map (b ^^ ·))).bal
    rw [length_map, length_pf, hh_map, bal_add] at h1
    have h2 : [false, true, true] <+: pf (img [false, false, false, false] t)
        (exs [false, false, false, false] (pf t (n + 4))).length := by
      rw [← exs_pf]
      refine IsPrefix.trans ?_ (exs_prefix (pf_prefix t (show 1 ≤ n + 4 by omega)) _)
      simp only [pf, range_one, map_cons, map_nil, t0]; exact ⟨[false, false], rfl⟩
    have h3 := (hX.pre (h2.map (b ^^ ·))).bal
    rw [hh_map] at h3
    change bal kz _ 3 = _ at h3
    rw [h3, show ((c + 4 : ℕ) : ℤ) + (3 : ℕ) = ((c + 4 + 3 : ℕ) : ℤ) by push_cast; rfl, e] at h1
    have h4 := hneg (3 + m) (by omega)
    rw [v4] at h4
    generalize hh (pf (img [false, false, false, false] t) (3 + m)) = z at h1 h4
    cases b <;> simp [hh, sg] at h1 <;> omega
  have hN : (N : ℕ∞) < ((N + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self N
  exact lt_min (hN.trans_le w2)
    (hN.trans_le (w1.trans (Row.wait_le_far (S := KR) one_pos two_pos hA)))

/-- **Proposition 2.** The open conjecture is equivalent to the existence of a single marked
infinite word. -/
theorem single_marked_word : ConjectureB ↔ ∃ t, Marked t :=
  ⟨marked_of_conjecture, fun ⟨_, h⟩ => conjecture_of_marked h⟩

end Kol.Ret

#print axioms Kol.Ret.single_marked_word
#print axioms Kol.Ret.exs_pf
