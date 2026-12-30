import RetMark

/-!
# The conjecture for all smooth rows, and smooth rays

* `ConjectureA`: over all cuts of all smooth rows over `{1,2}`, the minimum of `d(p)` and `e₄(p)`
  is unbounded. **This is an open statement**; nothing here proves it.
* `conjectureA_of_B`: `ConjectureB`, the same for the Kolakoski sequence, implies it.
* `Row.down`: every smooth row can be expanded, with either letter at a chosen run.
* `smooth_version`: `ConjectureA` holds if and only if there is a smooth ray `t` for which the
  partial sums of `t` are positive and those of `v = E₁⁴(t)` are at most `0` from the fourth letter
  on.
* `full_language`: if every finite word of every smooth row occurs in `K`, the two conjectures are
  equivalent.
-/

namespace Kol.Ret
open List

/-- **Conjecture A (open).** The minimum of the two distances four levels apart is unbounded over
all smooth rows. -/
def ConjectureA : Prop :=
  ∀ N : ℕ, ∃ (S : Row 1 2) (p q : ℤ), S.Anc 4 q p ∧
    (N : ℕ∞) < min (wait (S.x 0) p) (S.far 4 q p)

/-- Conjecture B implies Conjecture A. -/
theorem conjectureA_of_B (h : ConjectureB) : ConjectureA := fun N => by
  obtain ⟨p, q, h1, h2⟩ := h N
  exact ⟨KR, p, q, h1, h2⟩

/-- An infinite word each of whose prefixes occurs in some smooth row, which may depend on the
prefix. -/
def SmoothRay (t : ℕ → Bool) : Prop :=
  ∀ n, ∃ (S : Row 1 2) (q : ℤ), S.In q ∧ wd (S.x 0) q n = pf t n

/-- The two inequalities on `t`. -/
def Balanced (t : ℕ → Bool) : Prop :=
  (∀ r, 1 ≤ r → 0 < hh (pf t r)) ∧ ∀ r, 4 ≤ r → hh (pf (v4 t) r) ≤ 0

/-- Every finite word of every smooth row occurs in the Kolakoski sequence (an open question). -/
def FullLanguage : Prop := ∀ (S : Row 1 2) (q : ℤ) (n : ℕ), S.In q → Occ (wd (S.x 0) q n)

/-! ### Expanding a row -/

/-- Partial sums over the integers. -/
def csum (L : ℤ → ℤ) : ℤ → ℤ
  | Int.ofNat n => ∑ j ∈ Finset.range n, L j
  | Int.negSucc n => -∑ j ∈ Finset.range (n + 1), L (-((j : ℤ) + 1))

lemma csum_zero (L : ℤ → ℤ) : csum L 0 = 0 := rfl

lemma csum_succ (L : ℤ → ℤ) (i : ℤ) : csum L (i + 1) = csum L i + L i := by
  rcases i with n | n
  · exact Finset.sum_range_succ (fun j : ℕ => L j) n
  · cases n with
    | zero =>
      change (0 : ℤ) = -∑ j ∈ Finset.range 1, L (-((j : ℤ) + 1)) + L (-1)
      simp
    | succ m =>
      change -∑ j ∈ Finset.range (m + 1), L (-((j : ℤ) + 1)) =
        -∑ j ∈ Finset.range (m + 1 + 1), L (-((j : ℤ) + 1)) + L (Int.negSucc (m + 1))
      rw [Finset.sum_range_succ _ (m + 1), show Int.negSucc (m + 1) = -(((m + 1 : ℕ) : ℤ) + 1) from rfl]
      ring

lemma csum_le {L : ℤ → ℤ} (hL : ∀ i, 1 ≤ L i) {i j : ℤ} (h : i ≤ j) :
    csum L i + (j - i) ≤ csum L j := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := csum_succ L (i + n)
    have h2 := hL (i + n)
    have h3 := ih (by omega)
    push_cast; rw [← add_assoc]; omega

lemma csum_cover {L : ℤ → ℤ} (hL : ∀ i, 1 ≤ L i) (s : ℤ) :
    ∃ i, csum L i ≤ s ∧ s < csum L (i + 1) := by
  have h0 := csum_zero L
  obtain ⟨i, h1, h2⟩ := Int.exists_greatest_of_bdd (P := fun i => csum L i ≤ s)
    ⟨max 0 s, fun z hz => by
      by_contra hc
      have := csum_le hL (show 0 ≤ z by omega)
      omega⟩
    ⟨min 0 s, by have := csum_le hL (min_le_left 0 s); omega⟩
  refine ⟨i, h1, ?_⟩
  by_contra hc
  have := h2 (i + 1) (by omega)
  omega

namespace Row

/-- The lengths of the runs counted by the letters of a row. -/
def lens (S : Row 1 2) (i : ℤ) : ℤ := len 1 2 (S.x 0 i)

lemma one_le_lens (S : Row 1 2) (i : ℤ) : 1 ≤ S.lens i := by
  unfold lens; have := len_pos one_pos two_pos (S.x 0 i); omega

/-- The index of the run that contains site `s` of the expanded row. -/
noncomputable def idx (S : Row 1 2) (s : ℤ) : ℤ := (csum_cover S.one_le_lens s).choose

lemma idx_eq (S : Row 1 2) {s i : ℤ} (h1 : csum S.lens i ≤ s) (h2 : s < csum S.lens (i + 1)) :
    S.idx s = i := by
  obtain ⟨h3, h4⟩ := (csum_cover S.one_le_lens s).choose_spec
  change csum S.lens (S.idx s) ≤ s at h3
  change s < csum S.lens (S.idx s + 1) at h4
  rcases lt_trichotomy (S.idx s) i with h | h | h
  · have := csum_le S.one_le_lens (show S.idx s + 1 ≤ i by omega); omega
  · exact h
  · have := csum_le S.one_le_lens (show i + 1 ≤ S.idx s by omega); omega

/-- The row whose run lengths are the given row; `c` is the letter of the run counted by site
`0`. -/
noncomputable def down (S : Row 1 2) (c : Bool) : Row 1 2 where
  one := S.one
  x k := match k with
    | 0 => fun s => c ^^ (S.idx s).bodd
    | k + 1 => S.x k
  r k := match k with
    | 0 => csum S.lens
    | k + 1 => S.r k
  zero h k := match k with
    | 0 => csum_zero _
    | k + 1 => S.zero h k
  step k i h := match k with
    | 0 => csum_succ _ i
    | k + 1 => S.step k i h
  same k i h s h1 h2 := match k with
    | 0 => by
      have := csum_le S.one_le_lens (show i ≤ i + 1 by omega)
      change (c ^^ (S.idx s).bodd) = (c ^^ (S.idx (csum S.lens i)).bodd)
      rw [S.idx_eq h1 h2, S.idx_eq le_rfl (by omega)]
    | k + 1 => S.same k i h s h1 h2
  alt k i h := match k with
    | 0 => by
      have h1 := csum_le S.one_le_lens (show i ≤ i + 1 by omega)
      have h2 := csum_le S.one_le_lens (show i + 1 ≤ i + 1 + 1 by omega)
      change (c ^^ (S.idx (csum S.lens (i + 1))).bodd) = !(c ^^ (S.idx (csum S.lens i)).bodd)
      rw [S.idx_eq le_rfl (by omega), S.idx_eq le_rfl (by omega), Int.bodd_add]
      cases c <;> cases i.bodd <;> rfl
    | k + 1 => S.alt k i h

lemma down_first (S : Row 1 2) (c : Bool) (i : ℤ) :
    (S.down c).x 0 ((S.down c).r 0 i) = (c ^^ i.bodd) := by
  have h1 := csum_le S.one_le_lens (show i ≤ i + 1 by omega)
  change (c ^^ (S.idx (csum S.lens i)).bodd) = _
  rw [S.idx_eq le_rfl (by omega)]

/-- A row expanded several times, with prescribed first letters over a given cut. -/
lemma tower (α : List Bool) : ∀ (S : Row 1 2) {q : ℤ}, S.In q → ∃ S' : Row 1 2, S'.one = S.one ∧
    (∀ k, S'.x (α.length + k) = S.x k) ∧ (∀ k, S'.r (α.length + k) = S.r k) ∧
      S'.ph α.length q = α := by
  induction α with
  | nil => exact fun S q _ => ⟨S, rfl, fun k => by simp, fun k => by simp, rfl⟩
  | cons c α ih =>
    intro S q hq
    set S1 := S.down (c ^^ q.bodd) with hS1
    have h1 : S1.In (S1.r 0 q) := r_in one_pos two_pos 0 (S := S1) hq
    obtain ⟨S', h2, h3, h4, h5⟩ := ih S1 h1
    have e : ∀ k, (c :: α).length + k = α.length + (k + 1) := fun k => by
      rw [length_cons]; omega
    refine ⟨S', h2, fun k => by rw [e, h3]; rfl, fun k => by rw [e, h4]; rfl, ?_⟩
    have h6 := h3 0
    have h7 := h4 0
    rw [add_zero] at h6 h7
    rw [length_cons, ph, h6, h7, h5, hS1, down_first]
    cases c <;> cases q.bodd <;> rfl

end Row

/-! ### Words at a cut -/

lemma wd_pre {T : ℤ → Bool} {q : ℤ} {u v : List Bool} (h : wd T q v.length = v) (hu : u <+: v) :
    wd T q u.length = u := by
  rw [← take_wd T q hu.length_le, h]; exact (prefix_iff_eq_take.mp hu).symm

lemma wd_bal {T : ℤ → Bool} {q : ℤ} {u : List Bool} (h : wd T q u.length = u) :
    bal T q u.length = hh u := by rw [← hh_wd, h]

lemma v4_pre (t : ℕ → Bool) (n : ℕ) :
    pf (v4 t) n <+: exs [false, false, false, false] (pf t n) := by
  rw [exs_pf]
  refine pf_prefix _ ?_
  simpa using le_length_exs [false, false, false, false] (pf t n)

lemma v4_four {t : ℕ → Bool} (t0 : t 0 = true) {r : ℕ} (hr : 4 ≤ r) :
    [false, true, true, false] <+: pf (v4 t) r := by
  refine IsPrefix.trans ?_ (pf_prefix (v4 t) hr)
  have h1 := v4_pre t 4
  have h2 : [false, true, true, false, false] <+: exs [false, false, false, false] (pf t 4) := by
    refine IsPrefix.trans ?_ (exs_prefix (pf_prefix t (show 1 ≤ 4 by omega)) _)
    simp only [pf, range_one, map_cons, map_nil, t0]; exact prefix_rfl
  exact prefix_of_prefix_length_le ((prefix_append [false, true, true, false] [false]).trans h2)
    h1 (by simp)

lemma first_true {t : ℕ → Bool} (h : ∀ r, 1 ≤ r → 0 < hh (pf t r)) : t 0 = true := by
  have := h 1 le_rfl
  cases e : t 0
  · simp [pf, hh, sg, e] at this
  · rfl

/-! ### From the conjecture to a smooth ray -/

/-- Pairs with arbitrarily large distances and top word `w`; `c` is the last phase. -/
def GoodA (c : Bool) (w : List Bool) : Prop := ∀ N : ℕ, ∃ (S : Row 1 2) (p q : ℤ), S.Anc 4 q p ∧
  (N : ℕ∞) < min (wait (S.x 0) p) (S.far 4 q p) ∧ S.ph 4 q = [false, false, false, c] ∧
    wd (S.x 4) q w.length = w

lemma goodA_nil (h : ConjectureA) : ∃ c, GoodA c [] := by
  by_contra hc
  simp only [not_exists, GoodA, not_forall] at hc
  obtain ⟨N0, h0⟩ := hc false
  obtain ⟨N1, h1⟩ := hc true
  obtain ⟨S, p, q, ha, hN⟩ := h (N0 + N1 + 54)
  have lt : ∀ m : ℕ, m ≤ N0 + N1 + 54 → (m : ℕ∞) < min (wait (S.x 0) p) (S.far 4 q p) :=
    fun m hm => lt_of_le_of_lt (by exact_mod_cast hm) hN
  obtain ⟨-, e1, e2, e3, -⟩ := forced S ha (lt 54 (by omega))
  have hp : S.ph 4 q = [false, false, false, S.x 0 (S.r 0 (S.r 1 (S.r 2 (S.r 3 q))))] := by
    change [S.x 3 (S.r 3 q), S.x 2 (S.r 2 (S.r 3 q)), S.x 1 (S.r 1 (S.r 2 (S.r 3 q))),
      S.x 0 (S.r 0 (S.r 1 (S.r 2 (S.r 3 q))))] = _
    rw [e1, e2, e3]
  cases e : S.x 0 (S.r 0 (S.r 1 (S.r 2 (S.r 3 q))))
  · exact h0 S p q ⟨ha, lt N0 (by omega), by rw [hp, e], rfl⟩
  · exact h1 S p q ⟨ha, lt N1 (by omega), by rw [hp, e], rfl⟩

lemma goodA_snoc {c : Bool} {w : List Bool} (h : GoodA c w) : ∃ b, GoodA c (w ++ [b]) := by
  by_contra hc
  simp only [not_exists, GoodA, not_forall] at hc
  obtain ⟨N0, h0⟩ := hc false
  obtain ⟨N1, h1⟩ := hc true
  obtain ⟨S, p, q, ha, hN, hp, hw⟩ := h (N0 + N1)
  have lt : ∀ m : ℕ, m ≤ N0 + N1 → (m : ℕ∞) < min (wait (S.x 0) p) (S.far 4 q p) :=
    fun m hm => lt_of_le_of_lt (by exact_mod_cast hm) hN
  have hs : wd (S.x 4) q (w ++ [S.x 4 (q + w.length)]).length = w ++ [S.x 4 (q + w.length)] := by
    rw [length_append, length_singleton, wd_succ, hw]
  cases e : S.x 4 (q + w.length)
  · exact h0 S p q ⟨ha, lt N0 (by omega), hp, by rwa [e] at hs⟩
  · exact h1 S p q ⟨ha, lt N1 (by omega), hp, by rwa [e] at hs⟩

/-- What one pair with large distances says about the word `t` and its image. -/
lemma pair_factsA {c : Bool} {t : ℕ → Bool} (h : ∀ n, GoodA c (pf t n)) (n : ℕ) :
    ∃ (S : Row 1 2) (q : ℤ), S.In q ∧ wd (S.x 4) q n = pf t n ∧
      S.ph 4 q = [false, false, false, c] ∧ S.x 4 q = true ∧
      (∀ i, 0 < i → i ≤ n → bal (S.x 4) q i ≠ 0) ∧
        ∀ i, 0 < i → i ≤ n → bal (S.x 0) (S.R 4 q + 3) i ≠ 0 := by
  obtain ⟨S, p, q, ha, hN, hp, hw⟩ := h n (9 * n + 54)
  have hf := forced S ha (lt_of_le_of_lt (by exact_mod_cast (by omega : 54 ≤ 9 * n + 54)) hN)
  obtain ⟨hN1, hN2⟩ := lt_min_iff.mp hN
  rw [length_pf] at hw
  refine ⟨S, q, ha.1, hw, hp, hf.1, ?_, ?_⟩
  · intro i hi hn e
    have h1 := wait_le hi e
    rcases wait_spec (S.x 4) q with e1 | ⟨m, e1, -, -, -⟩
    · rw [e1] at h1; simp at h1
    · rw [e1] at h1
      have h1' : m ≤ i := by exact_mod_cast h1
      rw [Row.far_eq (S := S) (k := 4) e1] at hN2
      have h2 : 9 * n + 54 < (S.R 4 (q + m) - p).toNat := by exact_mod_cast hN2
      have h3 := R_nine ha.1 m
      have := ha.2.1
      omega
  · intro i hi hn e
    rw [← hf.2.2.2.2] at e
    have h1 := hN1.trans_le (wait_le hi e)
    have : 9 * n + 54 < i := by exact_mod_cast h1
    omega

theorem ray_of_conjectureA (h : ConjectureA) : ∃ t, SmoothRay t ∧ Balanced t := by
  obtain ⟨c, hc⟩ := goodA_nil h
  obtain ⟨t, ht⟩ := konig hc fun _ => goodA_snoc
  have hpos : ∀ r, 1 ≤ r → 0 < hh (pf t r) := by
    intro r hr
    obtain ⟨S, q, -, hw, -, hk, h1, -⟩ := pair_factsA ht r
    have := side h1 r hr le_rfl
    rw [hk, ← hh_wd, hw] at this
    simpa [sg] using this
  refine ⟨t, fun n => ?_, hpos, fun r hr => ?_⟩
  · obtain ⟨S, q, hI, hw, -⟩ := pair_factsA ht n
    exact ⟨S.up 4, q, hI, hw⟩
  · obtain ⟨S, q, hI, hw, hp, -, -, h2⟩ := pair_factsA ht r
    have hb : wd (S.x 0) (S.R 4 q) ((pf (v4 t) r).map (c ^^ ·)).length =
        (pf (v4 t) r).map (c ^^ ·) := by
      refine wd_pre (v := exs [false, false, false, c] (pf t r)) ?_ ?_
      · have h1 := S.wd_R 4 r hI
        rw [hp, hw] at h1
        rw [h1, length_wd]
      · rw [exs4]; exact (v4_pre t r).map _
    have h3 := wd_bal hb
    rw [length_map, length_pf, hh_map] at h3
    have h4 := (v4_four (first_true hpos) hr).map (c ^^ ·)
    have h5 := wd_bal (wd_pre hb (IsPrefix.trans
      (show [c, !c, !c] <+: _ from ⟨[c], by cases c <;> rfl⟩) h4))
    have h6 : S.x 0 (S.R 4 q + 3) = c := by
      have h7 := wd_pre hb h4
      simp only [wd, map_cons, map_nil, length_cons, length_nil, Nat.reduceAdd, range_succ, range_zero,
        nil_append, cons_append, cons.injEq] at h7
      simpa using h7.2.2.2.1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ r by omega)
    rw [bal_add] at h3
    have h7 := side h2 m (by omega) (by omega)
    rw [h6] at h7
    change bal _ _ 3 = _ at h5
    rw [h5, Nat.cast_ofNat] at h3
    generalize hh (pf (v4 t) (3 + m)) = z at h3 ⊢
    generalize bal (S.x 0) (S.R 4 q + 3) m = y at h3 h7
    cases c <;> simp [hh, sg] at h3 h7 <;> omega

/-! ### From a smooth ray to the conjecture -/

theorem conjectureA_of_ray {t : ℕ → Bool} (hs : SmoothRay t) (h : Balanced t) : ConjectureA := by
  obtain ⟨hpos, hneg⟩ := h
  have t0 := first_true hpos
  intro N
  obtain ⟨S0, q, hI0, hw0⟩ := hs (N + 9)
  obtain ⟨S, h1, h2, -, hp⟩ := Row.tower [false, false, false, false] S0 hI0
  have hI : S.In q := fun e => hI0 (h1 ▸ e)
  have hw : ∀ m ≤ N + 9, wd (S.x 4) q m = pf t m := fun m hm => by
    have e : S.x 4 = S0.x 0 := h2 0
    have := wd_pre (T := S.x 4) (q := q) (v := pf t (N + 9)) (by rw [e, length_pf, hw0])
      (pf_prefix t hm)
    rwa [length_pf] at this
  change S.ph 4 q = _ at hp
  have hv : ∀ m ≤ N + 9, wd (S.x 0) (S.R 4 q) m = pf (v4 t) m := fun m hm => by
    have h3 := S.wd_R 4 m hI
    rw [hp, hw m hm] at h3
    have := wd_pre (T := S.x 0) (q := S.R 4 q) (v := exs [false, false, false, false] (pf t m))
      (by rw [h3, length_wd]) (v4_pre t m)
    rwa [length_pf] at this
  have hA : S.Anc 4 q (S.R 4 q + 3) := by
    have h3 := congrArg length (S.wd_R 4 1 hI)
    rw [hp, hw 1 (by omega), length_wd, show pf t 1 = [true] by simp [pf, t0]] at h3
    change 5 = _ at h3
    refine ⟨hI, by omega, ?_⟩
    push_cast at h3; omega
  have w1 : ((N + 1 : ℕ) : ℕ∞) ≤ wait (S.x 4) q := le_wait fun m hm e => by
    by_contra hc
    have hc : m < N + 1 := by exact_mod_cast not_le.mp hc
    rw [← hh_wd, hw m (by omega)] at e
    have := hpos m hm; omega
  have w2 : ((N + 1 : ℕ) : ℕ∞) ≤ wait (S.x 0) (S.R 4 q + 3) := le_wait fun m hm e => by
    by_contra hc
    have hc : m < N + 1 := by exact_mod_cast not_le.mp hc
    have h3 := bal_add (S.x 0) (S.R 4 q) 3 m
    rw [Nat.cast_ofNat, e, ← hh_wd, ← hh_wd, hv _ (by omega), hv 3 (by omega)] at h3
    have h4 : pf (v4 t) 3 = [false, true, true] := by
      have h5 := (pf_prefix (v4 t) (show 3 ≤ 4 by omega))
      exact (prefix_of_prefix_length_le h5
        ((show [false, true, true] <+: [false, true, true, false] from ⟨[false], rfl⟩).trans
          (v4_four t0 le_rfl)) (by simp)).eq_of_length (by simp)
    rw [h4] at h3
    have h5 := hneg (3 + m) (by omega)
    rw [h3] at h5
    simp [hh, sg] at h5
  have hN : (N : ℕ∞) < ((N + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self N
  exact ⟨S, _, q, hA, lt_min (hN.trans_le w2)
    (hN.trans_le (w1.trans (Row.wait_le_far one_pos two_pos hA)))⟩

/-- **The smooth version of Proposition 2.** Conjecture A holds if and only if a smooth ray
satisfies the two inequalities. -/
theorem smooth_version : ConjectureA ↔ ∃ t, SmoothRay t ∧ Balanced t :=
  ⟨ray_of_conjectureA, fun ⟨_, h1, h2⟩ => conjectureA_of_ray h1 h2⟩

/-! ### Under the full-language hypothesis -/

theorem conjectureB_of_A (hF : FullLanguage) (h : ConjectureA) : ConjectureB := by
  obtain ⟨t, hs, hpos, hneg⟩ := ray_of_conjectureA h
  have t0 := first_true hpos
  have t1 : t 1 = true := by
    have := hpos 2 (by omega)
    cases e : t 1
    · simp [pf, range_succ, hh, sg, e, t0] at this
    · rfl
  refine conjecture_of_marked (t := t) ⟨hpos, hneg, Or.inl fun n => ?_⟩
  obtain ⟨S0, z, hz, hw⟩ := hs (n + 2)
  obtain ⟨c, hc⟩ := hF S0 z (n + 2) hz
  rw [hw, length_pf] at hc
  have c0 : k c = true := by
    have := congrArg (·.head?) hc
    rw [show n + 2 = (n + 1) + 1 by omega, wd_cons] at this
    simpa [pf, range_succ_eq_map, t0, kz_nat] using this.symm
  have c1 : k (c + 1) = true := by
    have := congrArg (·[1]?) hc
    simpa [pf, wd, t1, ← kz_nat] using this.symm
  obtain ⟨u, rfl⟩ : ∃ u, c = u + 1 := ⟨c - 1, by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · rw [k_zero] at c0; simp at c0
    · omega⟩
  have hu : k u = false := by
    rcases FC.no_222 u with h | h | h
    · exact h
    · rw [c0] at h; simp at h
    · rw [show u + 2 = u + 1 + 1 by omega, c1] at h; simp at h
  have hI : KR.In u := fun _ => by omega
  obtain ⟨S, h1, h2, -, hp⟩ := Row.tower [true, true, false, false] KR hI
  have h3 := S.wd_R 4 (n + 3) (q := u) (fun e => hI (h1 ▸ e))
  change S.ph 4 u = _ at hp
  have e : S.x 4 = kz := h2 0
  rw [hp, e, show n + 3 = (n + 2) + 1 by omega, wd_cons, kz_nat, hu] at h3
  rw [show (u : ℤ) + 1 = ((u + 1 : ℕ) : ℤ) by push_cast; rfl, ← hc] at h3
  have h5 : exs [true, true, false, false] (false :: pf t (n + 2)) =
      [false, true] ++ ([false, false, true, true] ++
        exs [false, false, false, false] (pf t (n + 2))) := rfl
  rw [h5] at h3
  have h6 : [false, false, true, true] ++ pf (v4 t) n <:+: [false, true] ++ ([false, false, true, true] ++
      exs [false, false, false, false] (pf t (n + 2))) := by
    have : [false, false, true, true] ++ pf (v4 t) n <+: [false, false, true, true] ++
        exs [false, false, false, false] (pf t (n + 2)) :=
      (prefix_append_right_inj _).mpr ((pf_prefix _ (Nat.le_add_right n 2)).trans (v4_pre t _))
    exact this.isInfix.trans (suffix_append [false, true] _).isInfix
  rw [h3] at h6
  obtain ⟨m, hm⟩ := wd_infix h6
  have hI' : S.In (S.R 4 u + m) :=
    (Row.R_in one_pos two_pos 4 (fun e => hI (h1 ▸ e))).add m
  have := hF S _ ([false, false, true, true] ++ pf (v4 t) n).length hI'
  rwa [← hm] at this

/-- If every finite word of every smooth row occurs in `K`, the two conjectures are equivalent. -/
theorem full_language (hF : FullLanguage) : ConjectureA ↔ ConjectureB :=
  ⟨conjectureB_of_A hF, conjectureA_of_B⟩

end Kol.Ret

#print axioms Kol.Ret.smooth_version
#print axioms Kol.Ret.full_language
#print axioms Kol.Ret.conjectureA_of_B
