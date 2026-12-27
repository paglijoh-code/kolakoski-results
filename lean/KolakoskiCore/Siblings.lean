import Mathlib

/-!
# Published note `relatives/sibling-sequences`: Lemmas 1–2 and Theorem S

A rule is `w : Bool → Bool → List Bool` (phase `q`, letter `a`; `false` = 1, `true` = 2) with
phase-blind lengths `L`; `IsFixed w L x` says `x` is the concatenation of the blocks
`w (ph n) (x n)`.

* **Lemma 1** (exact recursion, every APC rule): `lemma1`.
* **Lemma 2** (window), given IFS inclusions for a window `W`: `lemma2`; the base case
  (a closed invariant set of a contraction contains its fixed point `0`): `zero_mem_of_invariant`.
* **Theorem S** in general, all four cases (lower/upper, `δ = ±1`): `thmS`; Step 5 (a fixed point
  is determined by a prefix of length `r` with `P r ≥ r + 1`): `fixed_unique`.
* **The 42 open PCO-1 rules**: for each rule `T…`, `fixed_T…` (the Beatty word is a fixed point,
  all hypotheses checked in exact arithmetic in `ℚ(√d)`), `first_T…` (its first two letters are the
  generator's, and `P 2 ≥ 3`) and `unique_T…` (every fixed point starting with the generator's two
  letters is that Beatty word).

No `native_decide`.
-/

namespace Kol.Sib

open Finset

variable (w : Bool → Bool → List Bool) (L : Bool → ℕ) (x : ℕ → Bool) (b : Bool)

/-- `P(n) = L_{x_1} + … + L_{x_n}` (0-indexed reads). -/
def P (n : ℕ) : ℕ := ∑ i ∈ range n, L (x i)

/-- `D(n) = #{i < n : x_i = b}`, as a sum of indicators. -/
def D (n : ℕ) : ℕ := ∑ i ∈ range n, if x i = b then 1 else 0

/-- The phase of read `n` (0-indexed): `q = n mod 2`. -/
def ph (n : ℕ) : Bool := n % 2 == 1

/-- `x` is a fixed point of the rule: block `n` of the output is `w(q_n, x_n)`. -/
def IsFixed : Prop :=
  (∀ q a, (w q a).length = L a) ∧ ∀ n r, r < L (x n) → x (P L x n + r) = (w (ph n) (x n)).getD r false

lemma P_succ (n : ℕ) : P L x (n + 1) = P L x n + L (x n) := by simp [P, sum_range_succ]

lemma D_succ (n : ℕ) : D x b (n + 1) = D x b n + if x n = b then 1 else 0 := by
  rw [D, D, sum_range_succ]

lemma D_block (hx : IsFixed w L x) (n : ℕ) : ∀ r ≤ L (x n),
    D x b (P L x n + r) = D x b (P L x n) + ((w (ph n) (x n)).take r).count b := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    rw [← add_assoc, D_succ, ih (by omega), hx.2 n r (by omega)]
    have hl : r < (w (ph n) (x n)).length := by rw [hx.1]; omega
    rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem hl, List.getD_eq_getElem _ _ hl]
    by_cases h : (w (ph n) (x n))[r] = b <;> simp [h, add_assoc]

/-- `[q]` as a real number. -/
def ind (p : Bool) : ℝ := if p then 1 else 0

lemma half_floor (n : ℕ) : ((n / 2 : ℕ) : ℝ) = (n - ind (ph n)) / 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : 2 * k / 2 = k := by omega
    have h2 : 2 * k % 2 = 0 := by omega
    simp only [h1, ind, ph, h2]; push_cast; simp
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    simp only [h1, ind, ph, h2]; push_cast; simp

variable {w L x b}

/-- The APC hypothesis: `N_b(w(q,a)) = α₀ + α₁[a=b] + α₂ q`. -/
def APC (w : Bool → Bool → List Bool) (b : Bool) (α₀ α₁ α₂ : ℝ) : Prop := ∀ q a, ((w q a).count b : ℝ) = α₀ + α₁ * ind (a == b) + α₂ * ind q

/-- Phase-blind lengths `L_{b'} = ℓ`, `L_b = ℓ + δ`. -/
def Lens (L : Bool → ℕ) (b : Bool) (ℓ δ : ℝ) : Prop := ∀ a, (L a : ℝ) = ℓ + δ * ind (a == b)

lemma D_P (α₀ α₁ α₂ : ℝ) (hx : IsFixed w L x) (hA : APC w b α₀ α₁ α₂) :
    ∀ n, (D x b (P L x n) : ℝ) = α₀ * n + α₁ * D x b n + α₂ * ((n / 2 : ℕ) : ℝ) := by
  intro n
  induction n with
  | zero => simp [P, D]
  | succ n ih =>
    have hb := D_block w L x b hx n (L (x n)) le_rfl
    rw [List.take_of_length_le (by rw [hx.1])] at hb
    rw [P_succ, hb, D_succ]
    push_cast
    rw [ih, hA, half_floor, half_floor]
    simp only [ind, ph]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n + 1) % 2 = 1 := by omega
      by_cases hxb : x n = b <;> simp [h, h', hxb] <;> ring
    · have h' : (n + 1) % 2 = 0 := by omega
      by_cases hxb : x n = b <;> simp [h, h', hxb] <;> ring

lemma P_eq (ℓ δ : ℝ) (hl : Lens L b ℓ δ) : ∀ n, (P L x n : ℝ) = ℓ * n + δ * D x b n := by
  intro n
  induction n with
  | zero => simp [P, D]
  | succ n ih =>
    rw [P_succ, D_succ]; push_cast; rw [ih, hl]
    by_cases hxb : x n = b <;> simp [ind, hxb] <;> ring

/-- The discrepancy `g(m) = D(m) − ρ m`. -/
noncomputable def gd (x : ℕ → Bool) (b : Bool) (ρ : ℝ) (m : ℕ) : ℝ := D x b m - ρ * m

/-- **Lemma 1 (exact recursion).** For an APC rule with phase-blind lengths and `ρ` a root of
`δρ² + (ℓ − α₁)ρ − (α₀ + α₂/2) = 0`, with `κ = α₁ − δρ`: for `r ≤ L_{x_n}`,
`g(P(n) + r) = κ g(n) + t(q, a, r)`, `t(q, a, r) = −α₂ q/2 + N_b(w(q,a)[1..r]) − ρ r`. -/
theorem lemma1 (α₀ α₁ α₂ ℓ δ ρ : ℝ) (hx : IsFixed w L x) (hA : APC w b α₀ α₁ α₂) (hl : Lens L b ℓ δ)
    (hρ : δ * ρ ^ 2 + (ℓ - α₁) * ρ - (α₀ + α₂ / 2) = 0) (n r : ℕ) (hr : r ≤ L (x n)) :
    gd x b ρ (P L x n + r) = (α₁ - δ * ρ) * gd x b ρ n +
      (-α₂ * ind (ph n) / 2 + ((w (ph n) (x n)).take r).count b - ρ * r) := by
  simp only [gd]
  rw [D_block w L x b hx n r hr]
  push_cast
  rw [D_P α₀ α₁ α₂ hx hA, P_eq ℓ δ hl, half_floor]
  linear_combination (-(n : ℝ)) * hρ


lemma P_strict (hL : ∀ a, 2 ≤ L a) (n : ℕ) : 2 * n ≤ P L x n := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P_succ]; have := hL (x n); omega

/-- Every `m` lies in a block: `m = P(n) + r` with `r < L_{x_n}`. -/
lemma block_of (hL : ∀ a, 1 ≤ L a) (m : ℕ) : ∃ n r, r < L (x n) ∧ m = P L x n + r := by
  induction m with
  | zero => exact ⟨0, 0, by have := hL (x 0); omega, by simp [P]⟩
  | succ m ih =>
    obtain ⟨n, r, hr, rfl⟩ := ih
    by_cases h : r + 1 < L (x n)
    · exact ⟨n, r + 1, h, by ring⟩
    · refine ⟨n + 1, 0, by have := hL (x (n + 1)); omega, ?_⟩
      rw [P_succ]; omega

/-- **Lemma 2 (window).** Let `W : Bool → Set ℝ` satisfy the inclusions of the graph-directed
system, `f_{q,a,r}(W_a) ⊆ W_{w(q,a)_{r+1}}` with `f_{q,a,r}(s) = κ s + t(q,a,r)`, and suppose
`0 ∈ W_{x_1}`. If all lengths are `≥ 2` then `g(m) ∈ W_{x_{m+1}}` for every `m`. -/
theorem lemma2 (α₀ α₁ α₂ ℓ δ ρ : ℝ) (hx : IsFixed w L x) (hA : APC w b α₀ α₁ α₂)
    (hl : Lens L b ℓ δ) (hρ : δ * ρ ^ 2 + (ℓ - α₁) * ρ - (α₀ + α₂ / 2) = 0)
    (hL : ∀ a, 2 ≤ L a) (W : Bool → Set ℝ)
    (hW : ∀ q a r (_hr : r < L a) s, s ∈ W a →
      (α₁ - δ * ρ) * s + (-α₂ * ind q / 2 + ((w q a).take r).count b - ρ * r) ∈
        W ((w q a).getD r false))
    (h0 : (0 : ℝ) ∈ W (x 0)) : ∀ m, gd x b ρ m ∈ W (x m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [gd, D] using h0
    obtain ⟨n, r, hr, rfl⟩ := block_of (x := x) (fun a => le_trans (by norm_num) (hL a)) m
    have hn : n < P L x n + r := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa [P] using hm
      · have := P_strict (x := x) hL n; omega
    rw [lemma1 α₀ α₁ α₂ ℓ δ ρ hx hA hl hρ n r hr.le, hx.2 n r hr]
    exact hW _ _ r hr _ (ih n hn)

/-- The base case of Lemma 2: a nonempty closed set invariant under `s ↦ κ s` with `|κ| < 1`
contains `0`. -/
lemma zero_mem_of_invariant (κ : ℝ) (hκ : |κ| < 1) (S : Set ℝ) (hS : IsClosed S) (s : ℝ)
    (hs : s ∈ S) (hinv : ∀ y ∈ S, κ * y ∈ S) : (0 : ℝ) ∈ S := by
  have hmem : ∀ n : ℕ, κ ^ n * s ∈ S := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih => rw [pow_succ, mul_comm (κ ^ n) κ, mul_assoc]; exact hinv _ ih
  have hlim : Filter.Tendsto (fun n : ℕ => κ ^ n * s) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hκ).mul_const s
  exact hS.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)


/-! ### Theorem S, combinatorial part (steps 2 and 4) -/

lemma P_mono (n m : ℕ) (h : n ≤ m) : P L x n ≤ P L x m := by
  induction h with
  | refl => rfl
  | step _ ih => rw [P_succ]; omega

/-- Positions in distinct blocks are distinct. -/
lemma block_inj {n n' r r' : ℕ} (hr : r < L (x n)) (hr' : r' < L (x n'))
    (h : P L x n + r = P L x n' + r') : n = n' ∧ r = r' := by
  rcases lt_trichotomy n n' with hn | rfl | hn
  · have := P_mono (L := L) (x := x) (n + 1) n' hn; rw [P_succ] at this; omega
  · omega
  · have := P_mono (L := L) (x := x) (n' + 1) n hn; rw [P_succ] at this; omega

/-- PCO-1 with phase `s` and offset `off a` (`off a = o − 1` in start mode,
`L_a − 1 − o′` in end mode): the only letter `b` of the blocks sits in the phase-`s` blocks, at
`off a`. -/
def PCO1 (w : Bool → Bool → List Bool) (L : Bool → ℕ) (b s : Bool) (off : Bool → ℕ) : Prop :=
  ∀ q a r, r < L a → ((w q a).getD r false = b ↔ q = s ∧ r = off a)

/-- **Steps 2 and 4 of Theorem S.** If the letters `b` of `y` sit exactly at the positions that
the rule applied to `y` puts them (`P(n) + off(y_n)` for phase-`s` reads `n`), then `y` is a
fixed point. -/
theorem fixed_of_positions (s : Bool) (off : Bool → ℕ) (hw : ∀ q a, (w q a).length = L a)
    (hP : PCO1 w L b s off) (hoff : ∀ a, off a < L a)
    (hy : ∀ p, x p = b ↔ ∃ n, ph n = s ∧ p = P L x n + off (x n)) : IsFixed w L x := by
  refine ⟨hw, fun n r hr => ?_⟩
  have key : x (P L x n + r) = b ↔ (w (ph n) (x n)).getD r false = b := by
    rw [hP _ _ _ hr, hy]
    constructor
    · rintro ⟨n', hn', he⟩
      obtain ⟨rfl, rfl⟩ := block_inj hr (hoff _) he
      exact ⟨hn', rfl⟩
    · rintro ⟨hn, rfl⟩; exact ⟨n, hn, rfl⟩
  cases h1 : x (P L x n + r) <;> cases h2 : (w (ph n) (x n)).getD r false <;> cases b <;>
    simp_all


/-! ### Theorem S, Beatty part (steps 1 and 3) -/

/-- `⌊v⌋` (lower case) or `⌈v⌉ − 1` (upper case). -/
noncomputable def Fb (up : Bool) (v : ℝ) : ℤ := if up then ⌈v⌉ - 1 else ⌊v⌋

lemma le_Fb (up : Bool) (k : ℤ) (v : ℝ) : k ≤ Fb up v ↔ (if up then (k : ℝ) < v else (k : ℝ) ≤ v) := by
  cases up
  · simp [Fb, Int.le_floor]
  · simp only [Fb, ite_true]
    rw [show k ≤ ⌈v⌉ - 1 ↔ k + 1 ≤ ⌈v⌉ by omega, Int.add_one_le_iff, Int.lt_ceil]

lemma Fb_step (up : Bool) (v c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    Fb up (v + c) = Fb up v ∨ Fb up (v + c) = Fb up v + 1 := by
  have h1 : Fb up v ≤ Fb up (v + c) := by
    rw [le_Fb]; have := (le_Fb up (Fb up v) v).1 le_rfl
    split_ifs at this ⊢ <;> linarith
  have h2 : Fb up (v + c) < Fb up v + 2 := by
    by_contra hcon; push Not at hcon
    have a := (le_Fb up _ _).1 hcon
    have b := (le_Fb up (Fb up v + 1) v)
    have hb : ¬ Fb up v + 1 ≤ Fb up v := by omega
    rw [b] at hb; push_cast at a hb
    split_ifs at a hb <;> linarith
  omega

/-- The (lower or upper) Beatty word with `D_b(m) = Fb(c(m + h))`: position `p` (0-based) carries
`b` iff `Fb` jumps between `p` and `p + 1`. -/
noncomputable def beatty (up : Bool) (c h : ℝ) (b : Bool) (p : ℕ) : Bool :=
  if Fb up (c * (p + 1 + h)) = Fb up (c * (p + h)) + 1 then b else !b

/-- Step 1: the Beatty word has `D_b(m) = Fb(c(m + h))`. -/
lemma D_beatty (up : Bool) (c h : ℝ) (b : Bool) (hc0 : 0 < c) (hc1 : c < 1)
    (h0 : Fb up (c * h) = 0) (m : ℕ) : (D (beatty up c h b) b m : ℤ) = Fb up (c * (m + h)) := by
  induction m with
  | zero => simpa [D] using h0.symm
  | succ m ih =>
    rw [D_succ]; push_cast; rw [ih]
    have hv' : c * ((m : ℝ) + 1 + h) = c * (m + h) + c := by ring
    rw [hv']
    rcases Fb_step up (c * (m + h)) c hc0 hc1 with h1 | h1
    · simp [beatty, hv', h1]
    · simp [beatty, hv', h1]

/-- A word over `{1,2}` has a letter `b` at `p` iff `D_b` reaches a level `k ≥ 1` exactly at
`p + 1`; with `M k` the first position at level `k`, `x_p = b ↔ ∃ k ≥ 1, p + 1 = M k`. -/
lemma jump_iff (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k ∧ k ≤ D x b (M k) ∧ D x b (M k - 1) < k)
    (p : ℕ) : x p = b ↔ ∃ k, 1 ≤ k ∧ p + 1 = M k := by
  have mono : ∀ i j, i ≤ j → D x b i ≤ D x b j := by
    intro i j hij
    induction hij with
    | refl => rfl
    | step _ ih => rw [D_succ]; omega
  constructor
  · intro hp
    refine ⟨D x b (p + 1), by rw [D_succ]; simp [hp], ?_⟩
    obtain ⟨h1, h2, h3⟩ := hM (D x b (p + 1)) (by rw [D_succ]; simp [hp])
    have a : M (D x b (p + 1)) ≤ p + 1 := by
      by_contra hc; have := mono (p + 1) (M (D x b (p + 1)) - 1) (by omega); omega
    have b' : p + 1 ≤ M (D x b (p + 1)) := by
      by_contra hc; have := mono (M (D x b (p + 1))) p (by omega)
      rw [D_succ] at h2 this; simp [hp] at h2 this; omega
    omega
  · rintro ⟨k, hk, he⟩
    obtain ⟨h1, h2, h3⟩ := hM k hk
    rw [← he, D_succ] at h2; rw [← he, Nat.add_sub_cancel] at h3
    by_contra hp; simp [hp] at h2; omega


/-- **Step 3 of Theorem S** (the identity `P_y(2k+e) + f = n_k`), stated as: the position
`M = ℓ(2k+e) + δ φ + f`, `φ = D_b(2k+e) = Fb(c(2k+e+h))`, is the first position at level `k`,
i.e. `k ≤ Fb(c(M+h))` and `Fb(c(M−1+h)) < k`. The choice of `h` enters through `hrel`; for
`δ = +1` the non-integrality `2ck − h ∉ ℤ` (equivalently `c(2k+e+h) ∉ ℤ`) is needed. -/
lemma step3 (up : Bool) (ℓ : ℕ) (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (c h : ℝ) (e f : ℤ) (k : ℕ)
    (hc : 0 < c) (hq : 2 * δ * c ^ 2 + 2 * ℓ * c - 1 = 0)
    (hrel : c * (e + h) = if δ = 1 then 1 - h - ℓ * e - f else h + ℓ * e + f)
    (hnint : δ = 1 → ∀ z : ℤ, c * (2 * k + e + h) ≠ z) :
    let M : ℝ := ℓ * (2 * k + e) + δ * Fb up (c * (2 * k + e + h)) + f
    (k : ℤ) ≤ Fb up (c * (M + h)) ∧ Fb up (c * (M - 1 + h)) < k := by
  intro M
  suffices key : (if up then ((k : ℤ) : ℝ) < c * (M + h) else ((k : ℤ) : ℝ) ≤ c * (M + h)) ∧
      ¬ (if up then ((k : ℤ) : ℝ) < c * (M - 1 + h) else ((k : ℤ) : ℝ) ≤ c * (M - 1 + h)) from
    ⟨(le_Fb _ _ _).2 key.1, lt_of_not_ge fun hcon => key.2 ((le_Fb _ _ _).1 hcon)⟩
  set v := c * (2 * k + e + h) with hv
  have hk : (k : ℝ) = c * (2 * ℓ * k + 2 * δ * c * k) := by linear_combination (-(k : ℝ)) * hq
  push_cast
  rcases hδ with rfl | rfl
  · simp only [ite_true] at hrel
    have hv' : v = 2 * c * k - h + 1 - ℓ * e - f := by rw [hv]; linear_combination hrel
    have hni := hnint rfl
    have hM : M = ℓ * (2 * k + e) + Fb up v + f := by simp [M, hv]
    rw [hM]; push_cast at hk
    cases up
    · have h1 := Int.floor_le v; have h2 := Int.lt_floor_add_one v
      have h3 : (⌊v⌋ : ℝ) ≠ v := fun h => hni ⌊v⌋ h.symm
      have h4 : (⌊v⌋ : ℝ) < v := lt_of_le_of_ne h1 h3
      simp only [Fb, Bool.false_eq_true, ite_false]
      constructor
      · nlinarith
      · push Not; nlinarith
    · have h1 := Int.le_ceil v; have h2 := Int.ceil_lt_add_one v
      have h3 : (⌈v⌉ : ℝ) ≠ v := fun h => hni ⌈v⌉ h.symm
      have h4 : v < (⌈v⌉ : ℝ) := lt_of_le_of_ne h1 (Ne.symm h3)
      simp only [Fb, ite_true]; push_cast
      constructor
      · nlinarith
      · push Not; nlinarith
  · have hne : ((-1 : ℤ) = 1) = False := by simp
    simp only [hne, ite_false] at hrel
    have hv' : v = 2 * c * k + h + ℓ * e + f := by rw [hv]; linear_combination hrel
    have hM : M = ℓ * (2 * k + e) - Fb up v + f := by simp [M, hv]; ring
    rw [hM]; push_cast at hk
    cases up
    · have h1 := Int.floor_le v; have h2 := Int.lt_floor_add_one v
      simp only [Fb, Bool.false_eq_true, ite_false]
      constructor
      · nlinarith
      · push Not; nlinarith
    · have h1 := Int.le_ceil v; have h2 := Int.ceil_lt_add_one v
      simp only [Fb, ite_true]; push_cast
      constructor
      · nlinarith
      · push Not; nlinarith


/-! ### Theorem S, assembly -/

/-- The PCO-1 offset: `o − 1` in start mode, `L_a − 1 − o′` in end mode. -/
def offOf (L : Bool → ℕ) (endm : Bool) (o : ℕ) (a : Bool) : ℕ := if endm then L a - 1 - o else o - 1

/-- `e = s* − 2` (start mode) or `s* − 1` (end mode). -/
def eS (s endm : Bool) : ℤ := (if s then 1 else 0) - 2 + (if endm then 1 else 0)

/-- `f = o` (start mode) or `−o′` (end mode). -/
def fS (endm : Bool) (o : ℕ) : ℤ := if endm then -(o : ℤ) else o

lemma ph_iff (s : Bool) (n : ℕ) :
    ph n = s ↔ ∃ k, 1 ≤ k ∧ n = 2 * k + (if s then 1 else 0) - 2 := by
  simp only [ph]
  cases s <;> simp <;> constructor
  · intro h; exact ⟨n / 2 + 1, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨n / 2 + 1, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩; omega

/-- **Theorem S** (Beatty fixed point). Take a rule `w` with phase-blind lengths `L_{b'} = ℓ`,
`L_b = ℓ + δ`, `δ = ±1`, with PCO-1 for the letter `b` at phase `s*`, in start mode with offset
`o` (`endm = false`) or end mode with offset `o′` (`endm = true`). Let `0 < c < 1` be a root of
`2δc² + 2ℓc − 1 = 0`, `(e, f)` as in the note and
`h = (1 − eℓ − f − ce)/(1 + c)` (`δ = +1`) or `(eℓ + f − ce)/(c − 1)` (`δ = −1`).
If `0 ≤ ch < 1` (lower case) or `0 < ch ≤ 1` (upper case), and, for `δ = +1`, `2ck − h ∉ ℤ` for
all `k ≥ 1`, then the Beatty word `D_b(m) = ⌊c(m+h)⌋` (resp. `⌈c(m+h)⌉ − 1`) is a fixed point. -/
theorem thmS (ℓ : ℕ) (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (hw : ∀ q a, (w q a).length = L a)
    (hl : Lens L b ℓ δ) (s endm : Bool) (o : ℕ)
    (ho : if endm then ∀ a, o < L a else 1 ≤ o ∧ ∀ a, o ≤ L a)
    (hP : PCO1 w L b s (offOf L endm o)) (up : Bool) (c h : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (hq : 2 * δ * c ^ 2 + 2 * ℓ * c - 1 = 0)
    (hh : h = if δ = 1 then (1 - eS s endm * ℓ - fS endm o - c * eS s endm) / (1 + c)
      else (eS s endm * ℓ + fS endm o - c * eS s endm) / (c - 1))
    (hch : if up then 0 < c * h ∧ c * h ≤ 1 else 0 ≤ c * h ∧ c * h < 1)
    (hnint : δ = 1 → ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * c * k - h ≠ z) :
    IsFixed w L (beatty up c h b) := by
  set y := beatty up c h b with hy
  set e := eS s endm with he
  set f := fS endm o with hf
  have hL1 : ∀ a, 1 ≤ L a := by
    intro a; cases endm
    · simp only [Bool.false_eq_true, ite_false] at ho; have := ho.2 a; omega
    · simp only [ite_true] at ho; have := ho a; omega
  have hoff : ∀ a, offOf L endm o a < L a := by
    intro a; have := hL1 a
    cases endm
    · simp only [Bool.false_eq_true, ite_false] at ho; have := ho.2 a; simp [offOf]; omega
    · simp [offOf]; omega
  have h0 : Fb up (c * h) = 0 := by
    cases up
    · simp only [Bool.false_eq_true, ite_false] at hch
      simp only [Fb, Bool.false_eq_true, ite_false, Int.floor_eq_iff]; push_cast
      constructor <;> linarith
    · simp only [ite_true] at hch
      simp only [Fb, ite_true]; rw [sub_eq_zero, Int.ceil_eq_iff]; push_cast
      constructor <;> linarith
  have hD : ∀ m, (D y b m : ℝ) = Fb up (c * (m + h)) := by
    intro m; exact_mod_cast D_beatty up c h b hc0 hc1 h0 m
  have hPm : ∀ m, (P L y m : ℝ) = ℓ * m + δ * Fb up (c * (m + h)) := by
    intro m; rw [P_eq (ℓ : ℝ) (δ : ℝ) hl, hD]
  have hrel : c * (e + h) = if δ = 1 then 1 - h - ℓ * e - f else h + ℓ * e + f := by
    rcases hδ with rfl | rfl
    · simp only [ite_true] at hh ⊢
      rw [hh]; field_simp; ring
    · have hne : ((-1 : ℤ) = 1) = False := by simp
      simp only [hne, ite_false] at hh ⊢
      have : c - 1 ≠ 0 := by linarith
      rw [hh]; field_simp; ring
  -- the read index of level k and the first position at level k
  let nk : ℕ → ℕ := fun k => 2 * k + (if s then 1 else 0) - 2
  let M : ℕ → ℕ := fun k => P L y (nk k) + offOf L endm o (y (nk k)) + 1
  have hMk : ∀ k, 1 ≤ k →
      (M k : ℝ) = ℓ * (2 * k + e) + δ * Fb up (c * (2 * k + e + h)) + f := by
    intro k hk
    have hz : ((nk k : ℕ) : ℤ) + (if endm then 1 else 0) = 2 * k + e := by
      simp only [nk, he, eS]; cases s <;> cases endm <;> simp <;> omega
    have hnk : ((nk k : ℕ) : ℝ) + (if endm then 1 else 0) = 2 * k + e := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hz
      cases endm <;> simpa using this
    cases endm
    · simp only [Bool.false_eq_true, ite_false] at ho hnk
      simp only [M, offOf, Bool.false_eq_true, ite_false]
      push_cast [show 1 ≤ o from ho.1]
      have hn0 : ((nk k : ℕ) : ℝ) = 2 * k + e := by simpa using hnk
      rw [hPm, hn0]; simp [hf, fS]; ring
    · simp only [ite_true] at ho hnk
      simp only [M, offOf, ite_true]
      have hl1 := ho (y (nk k))
      have : P L y (nk k) + (L (y (nk k)) - 1 - o) + 1 = P L y (nk k + 1) - o := by
        rw [P_succ]; omega
      rw [this]
      have h2 : o ≤ P L y (nk k + 1) := by rw [P_succ]; omega
      push_cast [h2]
      rw [hPm]; push_cast; rw [hnk]; simp [hf, fS]; ring
  have hM : ∀ k, 1 ≤ k → 1 ≤ M k ∧ k ≤ D y b (M k) ∧ D y b (M k - 1) < k := by
    intro k hk
    have hni : δ = 1 → ∀ z : ℤ, c * (2 * k + e + h) ≠ z := by
      intro h1 z hz
      rcases hδ with rfl | rfl
      · simp only [ite_true] at hrel
        apply hnint rfl k hk (z - 1 + ℓ * e + f); push_cast; linear_combination hz - hrel
      · simp at h1
    obtain ⟨s1, s2⟩ := step3 up ℓ δ hδ c h e f k hc0 hq hrel hni
    refine ⟨by simp [M], ?_, ?_⟩
    · have := hD (M k); rw [hMk k hk] at this
      exact_mod_cast (show ((k : ℤ) : ℝ) ≤ (D y b (M k) : ℝ) by rw [this]; exact_mod_cast s1)
    · have := hD (M k - 1)
      have hm1 : ((M k - 1 : ℕ) : ℝ) = M k - 1 := by
        have : 1 ≤ M k := by simp [M]
        push_cast [this]; ring
      rw [hm1, hMk k hk] at this
      exact_mod_cast (show (D y b (M k - 1) : ℝ) < ((k : ℤ) : ℝ) by rw [this]; exact_mod_cast s2)
  refine fixed_of_positions s (offOf L endm o) hw hP hoff (fun p => ?_)
  rw [jump_iff M hM]
  constructor
  · rintro ⟨k, hk, hp⟩; exact ⟨nk k, (ph_iff s _).2 ⟨k, hk, rfl⟩, by simp [M] at hp; omega⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨k, hk, rfl⟩ := (ph_iff s n).1 hn
    exact ⟨k, hk, rfl⟩

/-- **Step 5 of Theorem S (uniqueness).** Two fixed points of a rule with all lengths `≥ 1` that
agree on positions `< r`, where `P(r) ≥ r + 1`, are equal. -/
theorem fixed_unique (x y : ℕ → Bool) (hx : IsFixed w L x) (hy : IsFixed w L y)
    (hL : ∀ a, 1 ≤ L a) (r : ℕ) (hr : r + 1 ≤ P L x r) (hxy : ∀ i < r, x i = y i) : x = y := by
  have hP : ∀ n, (∀ i < n, x i = y i) → P L x n = P L y n := by
    intro n hn
    simp only [P]; exact Finset.sum_congr rfl fun i hi => by rw [hn i (Finset.mem_range.1 hi)]
  have hgap : ∀ n, r ≤ n → n + 1 ≤ P L x n := by
    intro n hn
    induction hn with
    | refl => exact hr
    | @step m _ ih => rw [P_succ]; have := hL (x m); omega
  have step : ∀ n, r ≤ n → (∀ i < n, x i = y i) → x n = y n := by
    intro n hn hall
    have hlt : n < P L x n := by have := hgap n hn; omega
    obtain ⟨m, t, ht, hmt⟩ := block_of (x := x) hL n
    have hm : m < n := by
      by_contra hc; push Not at hc
      have := P_mono (L := L) (x := x) n m hc; omega
    have hxm := hall m hm
    have hPm := hP m (fun i hi => hall i (by omega))
    rw [hmt, hx.2 m t ht, hPm, hxm, hy.2 m t (by rw [← hxm]; exact ht)]
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n r with h | h
    · exact hxy n h
    · exact step n h ih



/-! ### The 42 open PCO-1 rules (Theorem S, step 6) -/

/-- `c`: the root in `(0, 1)` of `2δc² + 2ℓc − 1 = 0`. -/
noncomputable def cOf (ℓ : ℕ) (δ : ℤ) : ℝ :=
  if δ = 1 then (√((ℓ : ℝ) ^ 2 + 2) - ℓ) / 2 else (ℓ - √((ℓ : ℝ) ^ 2 - 2)) / 2

/-- `h` as in the note, from `(ℓ, δ, e, f)`. -/
noncomputable def hOf (ℓ : ℕ) (δ : ℤ) (e f : ℤ) : ℝ :=
  if δ = 1 then (1 - e * ℓ - f - cOf ℓ δ * e) / (1 + cOf ℓ δ)
  else (e * ℓ + f - cOf ℓ δ * e) / (cOf ℓ δ - 1)

lemma Fb_low (v : ℝ) (n : ℤ) (h1 : (n : ℝ) ≤ v) (h2 : v < n + 1) : Fb false v = n := by
  simp only [Fb, Bool.false_eq_true, ite_false, Int.floor_eq_iff]; exact ⟨h1, h2⟩

lemma Fb_up (v : ℝ) (n : ℤ) (h1 : (n : ℝ) < v) (h2 : v ≤ n + 1) : Fb true v = n := by
  simp only [Fb, ite_true]
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff]; push_cast; exact ⟨by linarith, h2⟩

lemma nint_gen (s : ℝ) (hs : Irrational s) (c0 c1 h0 h1 : ℚ) (c h : ℝ) (hc : c = c0 + c1 * s)
    (hh : h = h0 + h1 * s) (hcoef : ∀ k : ℕ, 1 ≤ k → 2 * k * c1 - h1 ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * c * k - h ≠ z := by
  intro k hk z hz
  have hne : ((2 * k * c1 - h1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hcoef k hk
  apply hs.ne_rat ((z - 2 * k * c0 + h0) / (2 * k * c1 - h1))
  push_cast at hne ⊢
  rw [eq_div_iff hne]; rw [hc, hh] at hz; linear_combination hz

/-- The generator's start convention: in phase `q`, take `1` if `w(q,1)` begins with `1`, else
`2` if `w(q,2)` begins with `2`. -/
def pref (w : Bool → Bool → List Bool) (q : Bool) : Option Bool :=
  if (w q false).head? = some false then some false
  else if (w q true).head? = some true then some true else none

/-- The first two letters written by the generator (the second is read off the first block when
that block has length `≥ 2`, otherwise chosen by the convention in phase 1). -/
def genFirst2 (w : Bool → Bool → List Bool) : Option (Bool × Bool) :=
  match pref w false with
  | none => none
  | some a =>
    match w false a with
    | _ :: y :: _ => some (a, y)
    | _ => (pref w true).map fun a2 => (a, a2)

/-- Lengths read off the phase-0 words. -/
def Lw (w : Bool → Bool → List Bool) (a : Bool) : ℕ := (w false a).length


lemma c1p_def : cOf 1 (1) = ((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * √3 := by
  have : (((1 : ℕ) : ℝ) ^ 2 + 2 : ℝ) = 3 := by norm_num
  simp only [cOf, this]; norm_num; ring

lemma s3_sq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s3_lo : (1732050 : ℝ) / 1000000 < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s3_hi : √(3 : ℝ) < 1732051 / 1000000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma c1p_q : 2 * ((1 : ℤ) : ℝ) * cOf 1 (1) ^ 2 + 2 * ((1 : ℕ) : ℝ) * cOf 1 (1) - 1 = 0 := by
  rw [c1p_def]; push_cast; linear_combination (((1 : ℝ) / 2)) * s3_sq

lemma c1p_pos : 0 < cOf 1 (1) := by rw [c1p_def]; linarith [s3_lo, s3_hi]
lemma c1p_lt : cOf 1 (1) < 1 := by rw [c1p_def]; linarith [s3_lo, s3_hi]

lemma s3_irr : Irrational √(3 : ℝ) := by
  have h : ¬ IsSquare 3 := by
    rintro ⟨r, hr⟩; have : r ≤ 3 := by nlinarith
    interval_cases r <;> omega
  have := (irrational_sqrt_natCast_iff (n := 3)).2 h; simpa using this


lemma c2p_def : cOf 2 (1) = (-1 : ℝ) + ((1 : ℝ) / 2) * √6 := by
  have : (((2 : ℕ) : ℝ) ^ 2 + 2 : ℝ) = 6 := by norm_num
  simp only [cOf, this]; norm_num; ring

lemma s6_sq : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
lemma s6_lo : (2449489 : ℝ) / 1000000 < √6 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s6_hi : √(6 : ℝ) < 2449490 / 1000000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma c2p_q : 2 * ((1 : ℤ) : ℝ) * cOf 2 (1) ^ 2 + 2 * ((2 : ℕ) : ℝ) * cOf 2 (1) - 1 = 0 := by
  rw [c2p_def]; push_cast; linear_combination (((1 : ℝ) / 2)) * s6_sq

lemma c2p_pos : 0 < cOf 2 (1) := by rw [c2p_def]; linarith [s6_lo, s6_hi]
lemma c2p_lt : cOf 2 (1) < 1 := by rw [c2p_def]; linarith [s6_lo, s6_hi]

lemma s6_irr : Irrational √(6 : ℝ) := by
  have h : ¬ IsSquare 6 := by
    rintro ⟨r, hr⟩; have : r ≤ 3 := by nlinarith
    interval_cases r <;> omega
  have := (irrational_sqrt_natCast_iff (n := 6)).2 h; simpa using this


lemma c2m_def : cOf 2 (-1) = (1 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
  have : (((2 : ℕ) : ℝ) ^ 2 - 2 : ℝ) = 2 := by norm_num
  simp only [cOf, this]; norm_num; ring

lemma s2_sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s2_lo : (1414213 : ℝ) / 1000000 < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s2_hi : √(2 : ℝ) < 1414214 / 1000000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma c2m_q : 2 * ((-1 : ℤ) : ℝ) * cOf 2 (-1) ^ 2 + 2 * ((2 : ℕ) : ℝ) * cOf 2 (-1) - 1 = 0 := by
  rw [c2m_def]; push_cast; linear_combination (((-1 : ℝ) / 2)) * s2_sq

lemma c2m_pos : 0 < cOf 2 (-1) := by rw [c2m_def]; linarith [s2_lo, s2_hi]
lemma c2m_lt : cOf 2 (-1) < 1 := by rw [c2m_def]; linarith [s2_lo, s2_hi]


lemma c3m_def : cOf 3 (-1) = ((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
  have : (((3 : ℕ) : ℝ) ^ 2 - 2 : ℝ) = 7 := by norm_num
  simp only [cOf, this]; norm_num; ring

lemma s7_sq : √(7 : ℝ) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
lemma s7_lo : (2645751 : ℝ) / 1000000 < √7 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s7_hi : √(7 : ℝ) < 2645752 / 1000000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma c3m_q : 2 * ((-1 : ℤ) : ℝ) * cOf 3 (-1) ^ 2 + 2 * ((3 : ℕ) : ℝ) * cOf 3 (-1) - 1 = 0 := by
  rw [c3m_def]; push_cast; linear_combination (((-1 : ℝ) / 2)) * s7_sq

lemma c3m_pos : 0 < cOf 3 (-1) := by rw [c3m_def]; linarith [s7_lo, s7_hi]
lemma c3m_lt : cOf 3 (-1) < 1 := by rw [c3m_def]; linarith [s7_lo, s7_hi]


lemma h1p_m1_1_def : hOf 1 (1) (-1) (1) = (1 : ℝ) + (0 : ℝ) * √3 := by
  have hden : cOf 1 (1) + 1 ≠ 0 := by
    linarith [c1p_pos]
  have hden' : 1 + cOf 1 (1) ≠ 0 := by
    linarith [c1p_pos]
  simp only [hOf, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c1p_def]; linear_combination ((0 : ℝ)) * s3_sq

lemma ch1p_m1_1 : cOf 1 (1) * hOf 1 (1) (-1) (1) = ((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * √3 := by
  rw [c1p_def, h1p_m1_1_def]; linear_combination ((0 : ℝ)) * s3_sq


lemma nint1p_m1_1 : ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * cOf 1 (1) * k - hOf 1 (1) (-1) (1) ≠ z :=
  nint_gen _ s3_irr ((-1 : ℚ) / 2) ((1 : ℚ) / 2) (1 : ℚ) (0 : ℚ) _ _ (by rw [c1p_def]; push_cast; ring)
    (by rw [h1p_m1_1_def]; push_cast; ring) (by
      intro k hk h0
      have : ((k : ℚ)) = (0 : ℚ) := by linarith
      have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num at this; linarith)


lemma h2m_m2_1_def : hOf 2 (-1) (-2) (1) = (2 : ℝ) + (1 : ℝ) * √2 := by
  have hden : cOf 2 (-1) - 1 ≠ 0 := by
    linarith [c2m_lt]
  have hden' : cOf 2 (-1) - 1 ≠ 0 := by
    linarith [c2m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2m_def]; linear_combination (((1 : ℝ) / 2)) * s2_sq

lemma ch2m_m2_1 : cOf 2 (-1) * hOf 2 (-1) (-2) (1) = (1 : ℝ) + (0 : ℝ) * √2 := by
  rw [c2m_def, h2m_m2_1_def]; linear_combination (((-1 : ℝ) / 2)) * s2_sq


lemma h2m_m1_0_def : hOf 2 (-1) (-1) (0) = (1 : ℝ) + (1 : ℝ) * √2 := by
  have hden : cOf 2 (-1) - 1 ≠ 0 := by
    linarith [c2m_lt]
  have hden' : cOf 2 (-1) - 1 ≠ 0 := by
    linarith [c2m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2m_def]; linear_combination (((1 : ℝ) / 2)) * s2_sq

lemma ch2m_m1_0 : cOf 2 (-1) * hOf 2 (-1) (-1) (0) = (0 : ℝ) + ((1 : ℝ) / 2) * √2 := by
  rw [c2m_def, h2m_m1_0_def]; linear_combination (((-1 : ℝ) / 2)) * s2_sq


lemma h1p_m2_1_def : hOf 1 (1) (-2) (1) = (2 : ℝ) + (0 : ℝ) * √3 := by
  have hden : cOf 1 (1) + 1 ≠ 0 := by
    linarith [c1p_pos]
  have hden' : 1 + cOf 1 (1) ≠ 0 := by
    linarith [c1p_pos]
  simp only [hOf, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c1p_def]; linear_combination ((0 : ℝ)) * s3_sq

lemma ch1p_m2_1 : cOf 1 (1) * hOf 1 (1) (-2) (1) = (-1 : ℝ) + (1 : ℝ) * √3 := by
  rw [c1p_def, h1p_m2_1_def]; linear_combination ((0 : ℝ)) * s3_sq


lemma nint1p_m2_1 : ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * cOf 1 (1) * k - hOf 1 (1) (-2) (1) ≠ z :=
  nint_gen _ s3_irr ((-1 : ℚ) / 2) ((1 : ℚ) / 2) (2 : ℚ) (0 : ℚ) _ _ (by rw [c1p_def]; push_cast; ring)
    (by rw [h1p_m2_1_def]; push_cast; ring) (by
      intro k hk h0
      have : ((k : ℚ)) = (0 : ℚ) := by linarith
      have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num at this; linarith)


lemma h2m_m1_1_def : hOf 2 (-1) (-1) (1) = (1 : ℝ) + (0 : ℝ) * √2 := by
  have hden : cOf 2 (-1) - 1 ≠ 0 := by
    linarith [c2m_lt]
  have hden' : cOf 2 (-1) - 1 ≠ 0 := by
    linarith [c2m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2m_def]; linear_combination ((0 : ℝ)) * s2_sq

lemma ch2m_m1_1 : cOf 2 (-1) * hOf 2 (-1) (-1) (1) = (1 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
  rw [c2m_def, h2m_m1_1_def]; linear_combination ((0 : ℝ)) * s2_sq


lemma h2m_0_0_def : hOf 2 (-1) (0) (0) = (0 : ℝ) + (0 : ℝ) * √2 := by
  have hden : cOf 2 (-1) - 1 ≠ 0 := by
    linarith [c2m_lt]
  have hden' : cOf 2 (-1) - 1 ≠ 0 := by
    linarith [c2m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2m_def]; linear_combination ((0 : ℝ)) * s2_sq

lemma ch2m_0_0 : cOf 2 (-1) * hOf 2 (-1) (0) (0) = (0 : ℝ) + (0 : ℝ) * √2 := by
  rw [c2m_def, h2m_0_0_def]; linear_combination ((0 : ℝ)) * s2_sq


lemma h2p_0_0_def : hOf 2 (1) (0) (0) = (0 : ℝ) + ((1 : ℝ) / 3) * √6 := by
  have hden : cOf 2 (1) + 1 ≠ 0 := by
    linarith [c2p_pos]
  have hden' : 1 + cOf 2 (1) ≠ 0 := by
    linarith [c2p_pos]
  simp only [hOf, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2p_def]; linear_combination (((-1 : ℝ) / 6)) * s6_sq

lemma ch2p_0_0 : cOf 2 (1) * hOf 2 (1) (0) (0) = (1 : ℝ) + ((-1 : ℝ) / 3) * √6 := by
  rw [c2p_def, h2p_0_0_def]; linear_combination (((1 : ℝ) / 6)) * s6_sq


lemma nint2p_0_0 : ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * cOf 2 (1) * k - hOf 2 (1) (0) (0) ≠ z :=
  nint_gen _ s6_irr (-1 : ℚ) ((1 : ℚ) / 2) (0 : ℚ) ((1 : ℚ) / 3) _ _ (by rw [c2p_def]; push_cast; ring)
    (by rw [h2p_0_0_def]; push_cast; ring) (by
      intro k hk h0
      have : ((k : ℚ)) = ((1 : ℚ) / 3) := by linarith
      have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num at this; linarith)


lemma h2p_m1_2_def : hOf 2 (1) (-1) (2) = (1 : ℝ) + (0 : ℝ) * √6 := by
  have hden : cOf 2 (1) + 1 ≠ 0 := by
    linarith [c2p_pos]
  have hden' : 1 + cOf 2 (1) ≠ 0 := by
    linarith [c2p_pos]
  simp only [hOf, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2p_def]; linear_combination ((0 : ℝ)) * s6_sq

lemma ch2p_m1_2 : cOf 2 (1) * hOf 2 (1) (-1) (2) = (-1 : ℝ) + ((1 : ℝ) / 2) * √6 := by
  rw [c2p_def, h2p_m1_2_def]; linear_combination ((0 : ℝ)) * s6_sq


lemma nint2p_m1_2 : ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * cOf 2 (1) * k - hOf 2 (1) (-1) (2) ≠ z :=
  nint_gen _ s6_irr (-1 : ℚ) ((1 : ℚ) / 2) (1 : ℚ) (0 : ℚ) _ _ (by rw [c2p_def]; push_cast; ring)
    (by rw [h2p_m1_2_def]; push_cast; ring) (by
      intro k hk h0
      have : ((k : ℚ)) = (0 : ℚ) := by linarith
      have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num at this; linarith)


lemma h2p_0_m1_def : hOf 2 (1) (0) (-1) = (0 : ℝ) + ((2 : ℝ) / 3) * √6 := by
  have hden : cOf 2 (1) + 1 ≠ 0 := by
    linarith [c2p_pos]
  have hden' : 1 + cOf 2 (1) ≠ 0 := by
    linarith [c2p_pos]
  simp only [hOf, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2p_def]; linear_combination (((-1 : ℝ) / 3)) * s6_sq

lemma ch2p_0_m1 : cOf 2 (1) * hOf 2 (1) (0) (-1) = (2 : ℝ) + ((-2 : ℝ) / 3) * √6 := by
  rw [c2p_def, h2p_0_m1_def]; linear_combination (((1 : ℝ) / 3)) * s6_sq


lemma nint2p_0_m1 : ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * cOf 2 (1) * k - hOf 2 (1) (0) (-1) ≠ z :=
  nint_gen _ s6_irr (-1 : ℚ) ((1 : ℚ) / 2) (0 : ℚ) ((2 : ℚ) / 3) _ _ (by rw [c2p_def]; push_cast; ring)
    (by rw [h2p_0_m1_def]; push_cast; ring) (by
      intro k hk h0
      have : ((k : ℚ)) = ((2 : ℚ) / 3) := by linarith
      have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num at this; linarith)


lemma h2p_m1_1_def : hOf 2 (1) (-1) (1) = (1 : ℝ) + ((1 : ℝ) / 3) * √6 := by
  have hden : cOf 2 (1) + 1 ≠ 0 := by
    linarith [c2p_pos]
  have hden' : 1 + cOf 2 (1) ≠ 0 := by
    linarith [c2p_pos]
  simp only [hOf, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2p_def]; linear_combination (((-1 : ℝ) / 6)) * s6_sq

lemma ch2p_m1_1 : cOf 2 (1) * hOf 2 (1) (-1) (1) = (0 : ℝ) + ((1 : ℝ) / 6) * √6 := by
  rw [c2p_def, h2p_m1_1_def]; linear_combination (((1 : ℝ) / 6)) * s6_sq


lemma nint2p_m1_1 : ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * cOf 2 (1) * k - hOf 2 (1) (-1) (1) ≠ z :=
  nint_gen _ s6_irr (-1 : ℚ) ((1 : ℚ) / 2) (1 : ℚ) ((1 : ℚ) / 3) _ _ (by rw [c2p_def]; push_cast; ring)
    (by rw [h2p_m1_1_def]; push_cast; ring) (by
      intro k hk h0
      have : ((k : ℚ)) = ((1 : ℚ) / 3) := by linarith
      have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num at this; linarith)


lemma h2p_m1_0_def : hOf 2 (1) (-1) (0) = (1 : ℝ) + ((2 : ℝ) / 3) * √6 := by
  have hden : cOf 2 (1) + 1 ≠ 0 := by
    linarith [c2p_pos]
  have hden' : 1 + cOf 2 (1) ≠ 0 := by
    linarith [c2p_pos]
  simp only [hOf, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2p_def]; linear_combination (((-1 : ℝ) / 3)) * s6_sq

lemma ch2p_m1_0 : cOf 2 (1) * hOf 2 (1) (-1) (0) = (1 : ℝ) + ((-1 : ℝ) / 6) * √6 := by
  rw [c2p_def, h2p_m1_0_def]; linear_combination (((1 : ℝ) / 3)) * s6_sq


lemma nint2p_m1_0 : ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * cOf 2 (1) * k - hOf 2 (1) (-1) (0) ≠ z :=
  nint_gen _ s6_irr (-1 : ℚ) ((1 : ℚ) / 2) (1 : ℚ) ((2 : ℚ) / 3) _ _ (by rw [c2p_def]; push_cast; ring)
    (by rw [h2p_m1_0_def]; push_cast; ring) (by
      intro k hk h0
      have : ((k : ℚ)) = ((2 : ℚ) / 3) := by linarith
      have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num at this; linarith)


lemma h2p_m2_2_def : hOf 2 (1) (-2) (2) = (2 : ℝ) + ((1 : ℝ) / 3) * √6 := by
  have hden : cOf 2 (1) + 1 ≠ 0 := by
    linarith [c2p_pos]
  have hden' : 1 + cOf 2 (1) ≠ 0 := by
    linarith [c2p_pos]
  simp only [hOf, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2p_def]; linear_combination (((-1 : ℝ) / 6)) * s6_sq

lemma ch2p_m2_2 : cOf 2 (1) * hOf 2 (1) (-2) (2) = (-1 : ℝ) + ((2 : ℝ) / 3) * √6 := by
  rw [c2p_def, h2p_m2_2_def]; linear_combination (((1 : ℝ) / 6)) * s6_sq


lemma nint2p_m2_2 : ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * cOf 2 (1) * k - hOf 2 (1) (-2) (2) ≠ z :=
  nint_gen _ s6_irr (-1 : ℚ) ((1 : ℚ) / 2) (2 : ℚ) ((1 : ℚ) / 3) _ _ (by rw [c2p_def]; push_cast; ring)
    (by rw [h2p_m2_2_def]; push_cast; ring) (by
      intro k hk h0
      have : ((k : ℚ)) = ((1 : ℚ) / 3) := by linarith
      have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num at this; linarith)


lemma h3m_m2_1_def : hOf 3 (-1) (-2) (1) = (3 : ℝ) + (1 : ℝ) * √7 := by
  have hden : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  have hden' : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c3m_def]; linear_combination (((1 : ℝ) / 2)) * s7_sq

lemma ch3m_m2_1 : cOf 3 (-1) * hOf 3 (-1) (-2) (1) = (1 : ℝ) + (0 : ℝ) * √7 := by
  rw [c3m_def, h3m_m2_1_def]; linear_combination (((-1 : ℝ) / 2)) * s7_sq


lemma h3m_m1_m1_def : hOf 3 (-1) (-1) (-1) = (2 : ℝ) + (1 : ℝ) * √7 := by
  have hden : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  have hden' : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c3m_def]; linear_combination (((1 : ℝ) / 2)) * s7_sq

lemma ch3m_m1_m1 : cOf 3 (-1) * hOf 3 (-1) (-1) (-1) = ((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * √7 := by
  rw [c3m_def, h3m_m1_m1_def]; linear_combination (((-1 : ℝ) / 2)) * s7_sq


lemma h2p_m2_1_def : hOf 2 (1) (-2) (1) = (2 : ℝ) + ((2 : ℝ) / 3) * √6 := by
  have hden : cOf 2 (1) + 1 ≠ 0 := by
    linarith [c2p_pos]
  have hden' : 1 + cOf 2 (1) ≠ 0 := by
    linarith [c2p_pos]
  simp only [hOf, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c2p_def]; linear_combination (((-1 : ℝ) / 3)) * s6_sq

lemma ch2p_m2_1 : cOf 2 (1) * hOf 2 (1) (-2) (1) = (0 : ℝ) + ((1 : ℝ) / 3) * √6 := by
  rw [c2p_def, h2p_m2_1_def]; linear_combination (((1 : ℝ) / 3)) * s6_sq


lemma nint2p_m2_1 : ∀ k : ℕ, 1 ≤ k → ∀ z : ℤ, 2 * cOf 2 (1) * k - hOf 2 (1) (-2) (1) ≠ z :=
  nint_gen _ s6_irr (-1 : ℚ) ((1 : ℚ) / 2) (2 : ℚ) ((2 : ℚ) / 3) _ _ (by rw [c2p_def]; push_cast; ring)
    (by rw [h2p_m2_1_def]; push_cast; ring) (by
      intro k hk h0
      have : ((k : ℚ)) = ((2 : ℚ) / 3) := by linarith
      have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num at this; linarith)


lemma h3m_m2_2_def : hOf 3 (-1) (-2) (2) = ((8 : ℝ) / 3) + ((2 : ℝ) / 3) * √7 := by
  have hden : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  have hden' : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c3m_def]; linear_combination (((1 : ℝ) / 3)) * s7_sq

lemma ch3m_m2_2 : cOf 3 (-1) * hOf 3 (-1) (-2) (2) = ((5 : ℝ) / 3) + ((-1 : ℝ) / 3) * √7 := by
  rw [c3m_def, h3m_m2_2_def]; linear_combination (((-1 : ℝ) / 3)) * s7_sq


lemma h3m_m1_0_def : hOf 3 (-1) (-1) (0) = ((5 : ℝ) / 3) + ((2 : ℝ) / 3) * √7 := by
  have hden : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  have hden' : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c3m_def]; linear_combination (((1 : ℝ) / 3)) * s7_sq

lemma ch3m_m1_0 : cOf 3 (-1) * hOf 3 (-1) (-1) (0) = ((1 : ℝ) / 6) + ((1 : ℝ) / 6) * √7 := by
  rw [c3m_def, h3m_m1_0_def]; linear_combination (((-1 : ℝ) / 3)) * s7_sq


lemma h3m_m1_1_def : hOf 3 (-1) (-1) (1) = ((4 : ℝ) / 3) + ((1 : ℝ) / 3) * √7 := by
  have hden : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  have hden' : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c3m_def]; linear_combination (((1 : ℝ) / 6)) * s7_sq

lemma ch3m_m1_1 : cOf 3 (-1) * hOf 3 (-1) (-1) (1) = ((5 : ℝ) / 6) + ((-1 : ℝ) / 6) * √7 := by
  rw [c3m_def, h3m_m1_1_def]; linear_combination (((-1 : ℝ) / 6)) * s7_sq


lemma h3m_0_m1_def : hOf 3 (-1) (0) (-1) = ((1 : ℝ) / 3) + ((1 : ℝ) / 3) * √7 := by
  have hden : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  have hden' : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c3m_def]; linear_combination (((1 : ℝ) / 6)) * s7_sq

lemma ch3m_0_m1 : cOf 3 (-1) * hOf 3 (-1) (0) (-1) = ((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * √7 := by
  rw [c3m_def, h3m_0_m1_def]; linear_combination (((-1 : ℝ) / 6)) * s7_sq


lemma h3m_m1_2_def : hOf 3 (-1) (-1) (2) = (1 : ℝ) + (0 : ℝ) * √7 := by
  have hden : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  have hden' : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c3m_def]; linear_combination ((0 : ℝ)) * s7_sq

lemma ch3m_m1_2 : cOf 3 (-1) * hOf 3 (-1) (-1) (2) = ((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
  rw [c3m_def, h3m_m1_2_def]; linear_combination ((0 : ℝ)) * s7_sq


lemma h3m_0_0_def : hOf 3 (-1) (0) (0) = (0 : ℝ) + (0 : ℝ) * √7 := by
  have hden : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  have hden' : cOf 3 (-1) - 1 ≠ 0 := by
    linarith [c3m_lt]
  simp only [hOf, Int.reduceNeg, Int.reduceEq, ↓reduceIte]; push_cast
  rw [div_eq_iff hden', c3m_def]; linear_combination ((0 : ℝ)) * s7_sq

lemma ch3m_0_0 : cOf 3 (-1) * hOf 3 (-1) (0) (0) = (0 : ℝ) + (0 : ℝ) * √7 := by
  rw [c3m_def, h3m_0_0_def]; linear_combination ((0 : ℝ)) * s7_sq


/-- Rule `T1230` = `1,11/2,21`. -/
def wT1230 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false] | false, true => [false, false]
  | true, false => [true] | true, true => [true, false]

/-- **Theorem S for `T1230`**: the lower Beatty word is a fixed point. -/
theorem fixed_T1230 : IsFixed wT1230 (Lw wT1230)
    (beatty false (cOf 1 (1)) (hOf 1 (1) (eS true false) (fS false 1)) true) :=
  thmS 1 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT1230, ind])
    true false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c1p_pos c1p_lt c1p_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch1p_m1_1]; constructor <;> nlinarith [s3_lo, s3_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun _ => nint1p_m1_1)


/-- The first two letters of the Beatty word for `T1230` are the generator's. -/
theorem first_T1230 :
    genFirst2 wT1230 = some (beatty false (cOf 1 (1)) (hOf 1 (1) (eS true false) (fS false 1)) true 0,
      beatty false (cOf 1 (1)) (hOf 1 (1) (eS true false) (fS false 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT1230) (beatty false (cOf 1 (1)) (hOf 1 (1) (eS true false) (fS false 1)) true) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 1 (1) * (((0 : ℕ) : ℝ) + hOf 1 (1) (-1) (1)) = ((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * √3 := by
    rw [mul_add, ch1p_m1_1, c1p_def]; push_cast; ring
  have hF0 : Fb false (cOf 1 (1) * (((0 : ℕ) : ℝ) + hOf 1 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv0]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv0p : cOf 1 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 1 (1) (-1) (1)) = (-1 : ℝ) + (1 : ℝ) * √3 := by
    rw [mul_add, mul_add, ch1p_m1_1, c1p_def]; push_cast; ring
  have hF0p : Fb false (cOf 1 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 1 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv0p]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv1 : cOf 1 (1) * (((1 : ℕ) : ℝ) + hOf 1 (1) (-1) (1)) = (-1 : ℝ) + (1 : ℝ) * √3 := by
    rw [mul_add, ch1p_m1_1, c1p_def]; push_cast; ring
  have hF1 : Fb false (cOf 1 (1) * (((1 : ℕ) : ℝ) + hOf 1 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv1]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv1p : cOf 1 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 1 (1) (-1) (1)) = ((-3 : ℝ) / 2) + ((3 : ℝ) / 2) * √3 := by
    rw [mul_add, mul_add, ch1p_m1_1, c1p_def]; push_cast; ring
  have hF1p : Fb false (cOf 1 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 1 (1) (-1) (1))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv1p]; push_cast; nlinarith [s3_lo, s3_hi])
  have hb0 : beatty false (cOf 1 (1)) (hOf 1 (1) (-1) (1)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 1 (1)) (hOf 1 (1) (-1) (1)) true 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT1230]

/-- **`T1230`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T1230 (y : ℕ → Bool) (hy : IsFixed wT1230 (Lw wT1230) y)
    (h01 : genFirst2 wT1230 = some (y 0, y 1)) :
    y = beatty false (cOf 1 (1)) (hOf 1 (1) (eS true false) (fS false 1)) true := by
  obtain ⟨hg, hP⟩ := first_T1230
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T1230 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T1821` = `1,12/2,22`. -/
def wT1821 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false] | false, true => [false, true]
  | true, false => [true] | true, true => [true, true]

/-- **Theorem S for `T1821`**: the upper Beatty word is a fixed point. -/
theorem fixed_T1821 : IsFixed wT1821 (Lw wT1821)
    (beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) false) :=
  thmS 2 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT1821, ind])
    false false 1 (by decide) (by unfold PCO1 offOf Lw; decide) true _ _ c2m_pos c2m_lt c2m_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [↓reduceIte]; rw [ch2m_m2_1]; norm_num)
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T1821` are the generator's. -/
theorem first_T1821 :
    genFirst2 wT1821 = some (beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) false 0,
      beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT1821) (beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) false) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-2) (1)) = (1 : ℝ) + (0 : ℝ) * √2 := by
    rw [mul_add, ch2m_m2_1, c2m_def]; push_cast; ring
  have hF0 : Fb true (cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-2) (1))) = 0 :=
    Fb_up _ _ (by rw [hv0]; push_cast; norm_num) (by rw [hv0]; push_cast; norm_num)
  have hv0p : cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-2) (1)) = (2 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, mul_add, ch2m_m2_1, c2m_def]; push_cast; ring
  have hF0p : Fb true (cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1 : cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-2) (1)) = (2 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, ch2m_m2_1, c2m_def]; push_cast; ring
  have hF1 : Fb true (cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1p : cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-2) (1)) = (3 : ℝ) + (-1 : ℝ) * √2 := by
    rw [mul_add, mul_add, ch2m_m2_1, c2m_def]; push_cast; ring
  have hF1p : Fb true (cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hb0 : beatty true (cOf 2 (-1)) (hOf 2 (-1) (-2) (1)) false 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty true (cOf 2 (-1)) (hOf 2 (-1) (-2) (1)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT1821]

/-- **`T1821`**: every fixed point of the rule that starts with the generator's two letters is the
upper Beatty word. -/
theorem unique_T1821 (y : ℕ → Bool) (hy : IsFixed wT1821 (Lw wT1821) y)
    (h01 : genFirst2 wT1821 = some (y 0, y 1)) :
    y = beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) false := by
  obtain ⟨hg, hP⟩ := first_T1821
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T1821 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T2409` = `1,21/2,22`. -/
def wT2409 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false] | false, true => [true, false]
  | true, false => [true] | true, true => [true, true]

/-- **Theorem S for `T2409`**: the lower Beatty word is a fixed point. -/
theorem fixed_T2409 : IsFixed wT2409 (Lw wT2409)
    (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS false true) (fS true 0)) false) :=
  thmS 2 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT2409, ind])
    false true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2m_pos c2m_lt c2m_q rfl
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2m_m1_0]; constructor <;> nlinarith [s2_lo, s2_hi])
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T2409` are the generator's. -/
theorem first_T2409 :
    genFirst2 wT2409 = some (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS false true) (fS true 0)) false 0,
      beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS false true) (fS true 0)) false 1) ∧
    2 + 1 ≤ P (Lw wT2409) (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS false true) (fS true 0)) false) 2 := by
  have he : eS false true = -1 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-1) (0)) = (0 : ℝ) + ((1 : ℝ) / 2) * √2 := by
    rw [mul_add, ch2m_m1_0, c2m_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv0]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv0p : cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (0)) = (1 : ℝ) + (0 : ℝ) * √2 := by
    rw [mul_add, mul_add, ch2m_m1_0, c2m_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (0))) = 1 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; norm_num) (by rw [hv0p]; push_cast; norm_num)
  have hv1 : cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-1) (0)) = (1 : ℝ) + (0 : ℝ) * √2 := by
    rw [mul_add, ch2m_m1_0, c2m_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-1) (0))) = 1 :=
    Fb_low _ _ (by rw [hv1]; push_cast; norm_num) (by rw [hv1]; push_cast; norm_num)
  have hv1p : cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (0)) = (2 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, mul_add, ch2m_m1_0, c2m_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (0))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hb0 : beatty false (cOf 2 (-1)) (hOf 2 (-1) (-1) (0)) false 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (-1)) (hOf 2 (-1) (-1) (0)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT2409]

/-- **`T2409`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T2409 (y : ℕ → Bool) (hy : IsFixed wT2409 (Lw wT2409) y)
    (h01 : genFirst2 wT2409 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS false true) (fS true 0)) false := by
  obtain ⟨hg, hP⟩ := first_T2409
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T2409 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T10590` = `2,21/1,11`. -/
def wT10590 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true] | false, true => [true, false]
  | true, false => [false] | true, true => [false, false]

/-- **Theorem S for `T10590`**: the lower Beatty word is a fixed point. -/
theorem fixed_T10590 : IsFixed wT10590 (Lw wT10590)
    (beatty false (cOf 1 (1)) (hOf 1 (1) (eS false false) (fS false 1)) true) :=
  thmS 1 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT10590, ind])
    false false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c1p_pos c1p_lt c1p_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch1p_m2_1]; constructor <;> nlinarith [s3_lo, s3_hi])
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun _ => nint1p_m2_1)


/-- The first two letters of the Beatty word for `T10590` are the generator's. -/
theorem first_T10590 :
    genFirst2 wT10590 = some (beatty false (cOf 1 (1)) (hOf 1 (1) (eS false false) (fS false 1)) true 0,
      beatty false (cOf 1 (1)) (hOf 1 (1) (eS false false) (fS false 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT10590) (beatty false (cOf 1 (1)) (hOf 1 (1) (eS false false) (fS false 1)) true) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 1 (1) * (((0 : ℕ) : ℝ) + hOf 1 (1) (-2) (1)) = (-1 : ℝ) + (1 : ℝ) * √3 := by
    rw [mul_add, ch1p_m2_1, c1p_def]; push_cast; ring
  have hF0 : Fb false (cOf 1 (1) * (((0 : ℕ) : ℝ) + hOf 1 (1) (-2) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv0]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv0p : cOf 1 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 1 (1) (-2) (1)) = ((-3 : ℝ) / 2) + ((3 : ℝ) / 2) * √3 := by
    rw [mul_add, mul_add, ch1p_m2_1, c1p_def]; push_cast; ring
  have hF0p : Fb false (cOf 1 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 1 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv0p]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv1 : cOf 1 (1) * (((1 : ℕ) : ℝ) + hOf 1 (1) (-2) (1)) = ((-3 : ℝ) / 2) + ((3 : ℝ) / 2) * √3 := by
    rw [mul_add, ch1p_m2_1, c1p_def]; push_cast; ring
  have hF1 : Fb false (cOf 1 (1) * (((1 : ℕ) : ℝ) + hOf 1 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv1]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv1p : cOf 1 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 1 (1) (-2) (1)) = (-2 : ℝ) + (2 : ℝ) * √3 := by
    rw [mul_add, mul_add, ch1p_m2_1, c1p_def]; push_cast; ring
  have hF1p : Fb false (cOf 1 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 1 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv1p]; push_cast; nlinarith [s3_lo, s3_hi])
  have hb0 : beatty false (cOf 1 (1)) (hOf 1 (1) (-2) (1)) true 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 1 (1)) (hOf 1 (1) (-2) (1)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT10590]

/-- **`T10590`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T10590 (y : ℕ → Bool) (hy : IsFixed wT10590 (Lw wT10590) y)
    (h01 : genFirst2 wT10590 = some (y 0, y 1)) :
    y = beatty false (cOf 1 (1)) (hOf 1 (1) (eS false false) (fS false 1)) true := by
  obtain ⟨hg, hP⟩ := first_T10590
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T10590 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T11181` = `2,22/1,12`. -/
def wT11181 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true] | false, true => [true, true]
  | true, false => [false] | true, true => [false, true]

/-- **Theorem S for `T11181`**: the lower Beatty word is a fixed point. -/
theorem fixed_T11181 : IsFixed wT11181 (Lw wT11181)
    (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true false) (fS false 1)) false) :=
  thmS 2 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT11181, ind])
    true false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2m_pos c2m_lt c2m_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2m_m1_1]; constructor <;> nlinarith [s2_lo, s2_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T11181` are the generator's. -/
theorem first_T11181 :
    genFirst2 wT11181 = some (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true false) (fS false 1)) false 0,
      beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true false) (fS false 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT11181) (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true false) (fS false 1)) false) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-1) (1)) = (1 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, ch2m_m1_1, c2m_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv0]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv0p : cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (1)) = (2 : ℝ) + (-1 : ℝ) * √2 := by
    rw [mul_add, mul_add, ch2m_m1_1, c2m_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1 : cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-1) (1)) = (2 : ℝ) + (-1 : ℝ) * √2 := by
    rw [mul_add, ch2m_m1_1, c2m_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1p : cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (1)) = (3 : ℝ) + ((-3 : ℝ) / 2) * √2 := by
    rw [mul_add, mul_add, ch2m_m1_1, c2m_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hb0 : beatty false (cOf 2 (-1)) (hOf 2 (-1) (-1) (1)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (-1)) (hOf 2 (-1) (-1) (1)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT11181]

/-- **`T11181`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T11181 (y : ℕ → Bool) (hy : IsFixed wT11181 (Lw wT11181) y)
    (h01 : genFirst2 wT11181 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true false) (fS false 1)) false := by
  obtain ⟨hg, hP⟩ := first_T11181
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T11181 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T11184` = `2,22/1,21`. -/
def wT11184 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true] | false, true => [true, true]
  | true, false => [false] | true, true => [true, false]

/-- **Theorem S for `T11184`**: the lower Beatty word is a fixed point. -/
theorem fixed_T11184 : IsFixed wT11184 (Lw wT11184)
    (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true true) (fS true 0)) false) :=
  thmS 2 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT11184, ind])
    true true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2m_pos c2m_lt c2m_q rfl
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2m_0_0]; norm_num)
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T11184` are the generator's. -/
theorem first_T11184 :
    genFirst2 wT11184 = some (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true true) (fS true 0)) false 0,
      beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true true) (fS true 0)) false 1) ∧
    2 + 1 ≤ P (Lw wT11184) (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true true) (fS true 0)) false) 2 := by
  have he : eS true true = 0 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (0) (0)) = (0 : ℝ) + (0 : ℝ) * √2 := by
    rw [mul_add, ch2m_0_0, c2m_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; norm_num) (by rw [hv0]; push_cast; norm_num)
  have hv0p : cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (0) (0)) = (1 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, mul_add, ch2m_0_0, c2m_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1 : cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (0) (0)) = (1 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, ch2m_0_0, c2m_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1p : cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (0) (0)) = (2 : ℝ) + (-1 : ℝ) * √2 := by
    rw [mul_add, mul_add, ch2m_0_0, c2m_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hb0 : beatty false (cOf 2 (-1)) (hOf 2 (-1) (0) (0)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (-1)) (hOf 2 (-1) (0) (0)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT11184]

/-- **`T11184`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T11184 (y : ℕ → Bool) (hy : IsFixed wT11184 (Lw wT11184) y)
    (h01 : genFirst2 wT11184 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true true) (fS true 0)) false := by
  obtain ⟨hg, hP⟩ := first_T11184
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T11184 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T16593` = `11,1/12,2`. -/
def wT16593 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false] | false, true => [false]
  | true, false => [false, true] | true, true => [true]

/-- **Theorem S for `T16593`**: the lower Beatty word is a fixed point. -/
theorem fixed_T16593 : IsFixed wT16593 (Lw wT16593)
    (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true true) (fS true 0)) true) :=
  thmS 2 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT16593, ind])
    true true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2m_pos c2m_lt c2m_q rfl
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2m_0_0]; norm_num)
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T16593` are the generator's. -/
theorem first_T16593 :
    genFirst2 wT16593 = some (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true true) (fS true 0)) true 0,
      beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true true) (fS true 0)) true 1) ∧
    2 + 1 ≤ P (Lw wT16593) (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true true) (fS true 0)) true) 2 := by
  have he : eS true true = 0 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (0) (0)) = (0 : ℝ) + (0 : ℝ) * √2 := by
    rw [mul_add, ch2m_0_0, c2m_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; norm_num) (by rw [hv0]; push_cast; norm_num)
  have hv0p : cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (0) (0)) = (1 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, mul_add, ch2m_0_0, c2m_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1 : cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (0) (0)) = (1 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, ch2m_0_0, c2m_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1p : cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (0) (0)) = (2 : ℝ) + (-1 : ℝ) * √2 := by
    rw [mul_add, mul_add, ch2m_0_0, c2m_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hb0 : beatty false (cOf 2 (-1)) (hOf 2 (-1) (0) (0)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (-1)) (hOf 2 (-1) (0) (0)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT16593]

/-- **`T16593`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T16593 (y : ℕ → Bool) (hy : IsFixed wT16593 (Lw wT16593) y)
    (h01 : genFirst2 wT16593 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true true) (fS true 0)) true := by
  obtain ⟨hg, hP⟩ := first_T16593
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T16593 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T16635` = `11,1/21,2`. -/
def wT16635 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false] | false, true => [false]
  | true, false => [true, false] | true, true => [true]

/-- **Theorem S for `T16635`**: the lower Beatty word is a fixed point. -/
theorem fixed_T16635 : IsFixed wT16635 (Lw wT16635)
    (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true false) (fS false 1)) true) :=
  thmS 2 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT16635, ind])
    true false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2m_pos c2m_lt c2m_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2m_m1_1]; constructor <;> nlinarith [s2_lo, s2_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T16635` are the generator's. -/
theorem first_T16635 :
    genFirst2 wT16635 = some (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true false) (fS false 1)) true 0,
      beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true false) (fS false 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT16635) (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true false) (fS false 1)) true) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-1) (1)) = (1 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, ch2m_m1_1, c2m_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv0]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv0p : cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (1)) = (2 : ℝ) + (-1 : ℝ) * √2 := by
    rw [mul_add, mul_add, ch2m_m1_1, c2m_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1 : cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-1) (1)) = (2 : ℝ) + (-1 : ℝ) * √2 := by
    rw [mul_add, ch2m_m1_1, c2m_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1p : cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (1)) = (3 : ℝ) + ((-3 : ℝ) / 2) * √2 := by
    rw [mul_add, mul_add, ch2m_m1_1, c2m_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hb0 : beatty false (cOf 2 (-1)) (hOf 2 (-1) (-1) (1)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (-1)) (hOf 2 (-1) (-1) (1)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT16635]

/-- **`T16635`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T16635 (y : ℕ → Bool) (hy : IsFixed wT16635 (Lw wT16635) y)
    (h01 : genFirst2 wT16635 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS true false) (fS false 1)) true := by
  obtain ⟨hg, hP⟩ := first_T16635
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T16635 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T20139` = `11,111/12,112`. -/
def wT20139 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false] | false, true => [false, false, false]
  | true, false => [false, true] | true, true => [false, false, true]

/-- **Theorem S for `T20139`**: the lower Beatty word is a fixed point. -/
theorem fixed_T20139 : IsFixed wT20139 (Lw wT20139)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 0)) true) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT20139, ind])
    true true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_0_0]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun _ => nint2p_0_0)


/-- The first two letters of the Beatty word for `T20139` are the generator's. -/
theorem first_T20139 :
    genFirst2 wT20139 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 0)) true 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 0)) true 1) ∧
    2 + 1 ≤ P (Lw wT20139) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 0)) true) 2 := by
  have he : eS true true = 0 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (0) (0)) = (1 : ℝ) + ((-1 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_0_0, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (0)) = (0 : ℝ) + ((1 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_0_0, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (0) (0)) = (0 : ℝ) + ((1 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_0_0, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (0)) = (-1 : ℝ) + ((2 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_0_0, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (0) (0)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (0) (0)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT20139]

/-- **`T20139`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T20139 (y : ℕ → Bool) (hy : IsFixed wT20139 (Lw wT20139) y)
    (h01 : genFirst2 wT20139 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 0)) true := by
  obtain ⟨hg, hP⟩ := first_T20139
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T20139 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T20142` = `11,111/12,121`. -/
def wT20142 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false] | false, true => [false, false, false]
  | true, false => [false, true] | true, true => [false, true, false]

/-- **Theorem S for `T20142`**: the lower Beatty word is a fixed point. -/
theorem fixed_T20142 : IsFixed wT20142 (Lw wT20142)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 2)) true) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT20142, ind])
    true false 2 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_m1_2]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; exact fun _ => nint2p_m1_2)


/-- The first two letters of the Beatty word for `T20142` are the generator's. -/
theorem first_T20142 :
    genFirst2 wT20142 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 2)) true 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 2)) true 1) ∧
    2 + 1 ≤ P (Lw wT20142) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 2)) true) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 2 = 2 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (2)) = (-1 : ℝ) + ((1 : ℝ) / 2) * √6 := by
    rw [mul_add, ch2p_m1_2, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (2)) = (-2 : ℝ) + (1 : ℝ) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_2, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (2)) = (-2 : ℝ) + (1 : ℝ) * √6 := by
    rw [mul_add, ch2p_m1_2, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (2)) = (-3 : ℝ) + ((3 : ℝ) / 2) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_2, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (2)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (2)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT20142]

/-- **`T20142`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T20142 (y : ℕ → Bool) (hy : IsFixed wT20142 (Lw wT20142) y)
    (h01 : genFirst2 wT20142 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 2)) true := by
  obtain ⟨hg, hP⟩ := first_T20142
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T20142 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T20184` = `11,111/21,121`. -/
def wT20184 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false] | false, true => [false, false, false]
  | true, false => [true, false] | true, true => [false, true, false]

/-- **Theorem S for `T20184`**: the lower Beatty word is a fixed point. -/
theorem fixed_T20184 : IsFixed wT20184 (Lw wT20184)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 1)) true) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT20184, ind])
    true true 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS true true = 0 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_0_m1]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS true true = 0 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; exact fun _ => nint2p_0_m1)


/-- The first two letters of the Beatty word for `T20184` are the generator's. -/
theorem first_T20184 :
    genFirst2 wT20184 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 1)) true 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT20184) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 1)) true) 2 := by
  have he : eS true true = 0 := by decide
  have hf : fS true 1 = -1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (0) (-1)) = (2 : ℝ) + ((-2 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_0_m1, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (-1)) = (1 : ℝ) + ((-1 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_0_m1, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (0) (-1)) = (1 : ℝ) + ((-1 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_0_m1, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (-1)) = (0 : ℝ) + ((1 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_0_m1, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (0) (-1)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (0) (-1)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT20184]

/-- **`T20184`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T20184 (y : ℕ → Bool) (hy : IsFixed wT20184 (Lw wT20184) y)
    (h01 : genFirst2 wT20184 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 1)) true := by
  obtain ⟨hg, hP⟩ := first_T20184
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T20184 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T20190` = `11,111/21,211`. -/
def wT20190 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false] | false, true => [false, false, false]
  | true, false => [true, false] | true, true => [true, false, false]

/-- **Theorem S for `T20190`**: the lower Beatty word is a fixed point. -/
theorem fixed_T20190 : IsFixed wT20190 (Lw wT20190)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 1)) true) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT20190, ind])
    true false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_m1_1]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun _ => nint2p_m1_1)


/-- The first two letters of the Beatty word for `T20190` are the generator's. -/
theorem first_T20190 :
    genFirst2 wT20190 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 1)) true 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT20190) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 1)) true) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (1)) = (0 : ℝ) + ((1 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_m1_1, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (1)) = (-1 : ℝ) + ((2 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_1, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (1)) = (-1 : ℝ) + ((2 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_m1_1, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (1)) = (-2 : ℝ) + ((7 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_1, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (1)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (1)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT20190]

/-- **`T20190`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T20190 (y : ℕ → Bool) (hy : IsFixed wT20190 (Lw wT20190) y)
    (h01 : genFirst2 wT20190 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 1)) true := by
  obtain ⟨hg, hP⟩ := first_T20190
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T20190 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T24909` = `12,1/22,2`. -/
def wT24909 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, true] | false, true => [false]
  | true, false => [true, true] | true, true => [true]

/-- **Theorem S for `T24909`**: the lower Beatty word is a fixed point. -/
theorem fixed_T24909 : IsFixed wT24909 (Lw wT24909)
    (beatty false (cOf 1 (1)) (hOf 1 (1) (eS false false) (fS false 1)) false) :=
  thmS 1 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT24909, ind])
    false false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c1p_pos c1p_lt c1p_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch1p_m2_1]; constructor <;> nlinarith [s3_lo, s3_hi])
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun _ => nint1p_m2_1)


/-- The first two letters of the Beatty word for `T24909` are the generator's. -/
theorem first_T24909 :
    genFirst2 wT24909 = some (beatty false (cOf 1 (1)) (hOf 1 (1) (eS false false) (fS false 1)) false 0,
      beatty false (cOf 1 (1)) (hOf 1 (1) (eS false false) (fS false 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT24909) (beatty false (cOf 1 (1)) (hOf 1 (1) (eS false false) (fS false 1)) false) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 1 (1) * (((0 : ℕ) : ℝ) + hOf 1 (1) (-2) (1)) = (-1 : ℝ) + (1 : ℝ) * √3 := by
    rw [mul_add, ch1p_m2_1, c1p_def]; push_cast; ring
  have hF0 : Fb false (cOf 1 (1) * (((0 : ℕ) : ℝ) + hOf 1 (1) (-2) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv0]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv0p : cOf 1 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 1 (1) (-2) (1)) = ((-3 : ℝ) / 2) + ((3 : ℝ) / 2) * √3 := by
    rw [mul_add, mul_add, ch1p_m2_1, c1p_def]; push_cast; ring
  have hF0p : Fb false (cOf 1 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 1 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv0p]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv1 : cOf 1 (1) * (((1 : ℕ) : ℝ) + hOf 1 (1) (-2) (1)) = ((-3 : ℝ) / 2) + ((3 : ℝ) / 2) * √3 := by
    rw [mul_add, ch1p_m2_1, c1p_def]; push_cast; ring
  have hF1 : Fb false (cOf 1 (1) * (((1 : ℕ) : ℝ) + hOf 1 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv1]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv1p : cOf 1 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 1 (1) (-2) (1)) = (-2 : ℝ) + (2 : ℝ) * √3 := by
    rw [mul_add, mul_add, ch1p_m2_1, c1p_def]; push_cast; ring
  have hF1p : Fb false (cOf 1 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 1 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv1p]; push_cast; nlinarith [s3_lo, s3_hi])
  have hb0 : beatty false (cOf 1 (1)) (hOf 1 (1) (-2) (1)) false 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 1 (1)) (hOf 1 (1) (-2) (1)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT24909]

/-- **`T24909`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T24909 (y : ℕ → Bool) (hy : IsFixed wT24909 (Lw wT24909) y)
    (h01 : genFirst2 wT24909 = some (y 0, y 1)) :
    y = beatty false (cOf 1 (1)) (hOf 1 (1) (eS false false) (fS false 1)) false := by
  obtain ⟨hg, hP⟩ := first_T24909
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T24909 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T25368` = `12,2/11,1`. -/
def wT25368 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, true] | false, true => [true]
  | true, false => [false, false] | true, true => [false]

/-- **Theorem S for `T25368`**: the upper Beatty word is a fixed point. -/
theorem fixed_T25368 : IsFixed wT25368 (Lw wT25368)
    (beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false true) (fS true 0)) true) :=
  thmS 2 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT25368, ind])
    false true 0 (by decide) (by unfold PCO1 offOf Lw; decide) true _ _ c2m_pos c2m_lt c2m_q rfl
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [↓reduceIte]; rw [ch2m_m1_0]; constructor <;> nlinarith [s2_lo, s2_hi])
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T25368` are the generator's. -/
theorem first_T25368 :
    genFirst2 wT25368 = some (beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false true) (fS true 0)) true 0,
      beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false true) (fS true 0)) true 1) ∧
    2 + 1 ≤ P (Lw wT25368) (beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false true) (fS true 0)) true) 2 := by
  have he : eS false true = -1 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-1) (0)) = (0 : ℝ) + ((1 : ℝ) / 2) * √2 := by
    rw [mul_add, ch2m_m1_0, c2m_def]; push_cast; ring
  have hF0 : Fb true (cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-1) (0))) = 0 :=
    Fb_up _ _ (by rw [hv0]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv0]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv0p : cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (0)) = (1 : ℝ) + (0 : ℝ) * √2 := by
    rw [mul_add, mul_add, ch2m_m1_0, c2m_def]; push_cast; ring
  have hF0p : Fb true (cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (0))) = 0 :=
    Fb_up _ _ (by rw [hv0p]; push_cast; norm_num) (by rw [hv0p]; push_cast; norm_num)
  have hv1 : cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-1) (0)) = (1 : ℝ) + (0 : ℝ) * √2 := by
    rw [mul_add, ch2m_m1_0, c2m_def]; push_cast; ring
  have hF1 : Fb true (cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-1) (0))) = 0 :=
    Fb_up _ _ (by rw [hv1]; push_cast; norm_num) (by rw [hv1]; push_cast; norm_num)
  have hv1p : cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (0)) = (2 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, mul_add, ch2m_m1_0, c2m_def]; push_cast; ring
  have hF1p : Fb true (cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-1) (0))) = 1 :=
    Fb_up _ _ (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hb0 : beatty true (cOf 2 (-1)) (hOf 2 (-1) (-1) (0)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty true (cOf 2 (-1)) (hOf 2 (-1) (-1) (0)) true 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT25368]

/-- **`T25368`**: every fixed point of the rule that starts with the generator's two letters is the
upper Beatty word. -/
theorem unique_T25368 (y : ℕ → Bool) (hy : IsFixed wT25368 (Lw wT25368) y)
    (h01 : genFirst2 wT25368 = some (y 0, y 1)) :
    y = beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false true) (fS true 0)) true := by
  obtain ⟨hg, hP⟩ := first_T25368
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T25368 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T28914` = `12,112/11,111`. -/
def wT28914 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, true] | false, true => [false, false, true]
  | true, false => [false, false] | true, true => [false, false, false]

/-- **Theorem S for `T28914`**: the lower Beatty word is a fixed point. -/
theorem fixed_T28914 : IsFixed wT28914 (Lw wT28914)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false true) (fS true 0)) true) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT28914, ind])
    false true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_m1_0]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun _ => nint2p_m1_0)


/-- The first two letters of the Beatty word for `T28914` are the generator's. -/
theorem first_T28914 :
    genFirst2 wT28914 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false true) (fS true 0)) true 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS false true) (fS true 0)) true 1) ∧
    2 + 1 ≤ P (Lw wT28914) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false true) (fS true 0)) true) 2 := by
  have he : eS false true = -1 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (0)) = (1 : ℝ) + ((-1 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_m1_0, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (0)) = (0 : ℝ) + ((1 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_0, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (0)) = (0 : ℝ) + ((1 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_m1_0, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (0)) = (-1 : ℝ) + ((5 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_0, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (0))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (0)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (0)) true 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT28914]

/-- **`T28914`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T28914 (y : ℕ → Bool) (hy : IsFixed wT28914 (Lw wT28914) y)
    (h01 : genFirst2 wT28914 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS false true) (fS true 0)) true := by
  obtain ⟨hg, hP⟩ := first_T28914
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T28914 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T29502` = `12,121/11,111`. -/
def wT29502 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, true] | false, true => [false, true, false]
  | true, false => [false, false] | true, true => [false, false, false]

/-- **Theorem S for `T29502`**: the lower Beatty word is a fixed point. -/
theorem fixed_T29502 : IsFixed wT29502 (Lw wT29502)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 2)) true) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT29502, ind])
    false false 2 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_m2_2]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS false false = -2 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; exact fun _ => nint2p_m2_2)


/-- The first two letters of the Beatty word for `T29502` are the generator's. -/
theorem first_T29502 :
    genFirst2 wT29502 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 2)) true 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 2)) true 1) ∧
    2 + 1 ≤ P (Lw wT29502) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 2)) true) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 2 = 2 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-2) (2)) = (-1 : ℝ) + ((2 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_m2_2, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (2)) = (-2 : ℝ) + ((7 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_m2_2, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-2) (2)) = (-2 : ℝ) + ((7 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_m2_2, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (2)) = (-3 : ℝ) + ((5 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_m2_2, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (2))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (-2) (2)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (-2) (2)) true 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT29502]

/-- **`T29502`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T29502 (y : ℕ → Bool) (hy : IsFixed wT29502 (Lw wT29502) y)
    (h01 : genFirst2 wT29502 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 2)) true := by
  obtain ⟨hg, hP⟩ := first_T29502
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T29502 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T30237` = `12,122/22,222`. -/
def wT30237 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, true] | false, true => [false, true, true]
  | true, false => [true, true] | true, true => [true, true, true]

/-- **Theorem S for `T30237`**: the upper Beatty word is a fixed point. -/
theorem fixed_T30237 : IsFixed wT30237 (Lw wT30237)
    (beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 1)) false) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT30237, ind])
    false false 1 (by decide) (by unfold PCO1 offOf Lw; decide) true _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [↓reduceIte]; rw [ch3m_m2_1]; norm_num)
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T30237` are the generator's. -/
theorem first_T30237 :
    genFirst2 wT30237 = some (beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 1)) false 0,
      beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT30237) (beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 1)) false) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-2) (1)) = (1 : ℝ) + (0 : ℝ) * √7 := by
    rw [mul_add, ch3m_m2_1, c3m_def]; push_cast; ring
  have hF0 : Fb true (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-2) (1))) = 0 :=
    Fb_up _ _ (by rw [hv0]; push_cast; norm_num) (by rw [hv0]; push_cast; norm_num)
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (1)) = ((5 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, mul_add, ch3m_m2_1, c3m_def]; push_cast; ring
  have hF0p : Fb true (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-2) (1)) = ((5 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, ch3m_m2_1, c3m_def]; push_cast; ring
  have hF1 : Fb true (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (1)) = (4 : ℝ) + (-1 : ℝ) * √7 := by
    rw [mul_add, mul_add, ch3m_m2_1, c3m_def]; push_cast; ring
  have hF1p : Fb true (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty true (cOf 3 (-1)) (hOf 3 (-1) (-2) (1)) false 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty true (cOf 3 (-1)) (hOf 3 (-1) (-2) (1)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT30237]

/-- **`T30237`**: every fixed point of the rule that starts with the generator's two letters is the
upper Beatty word. -/
theorem unique_T30237 (y : ℕ → Bool) (hy : IsFixed wT30237 (Lw wT30237) y)
    (h01 : genFirst2 wT30237 = some (y 0, y 1)) :
    y = beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 1)) false := by
  obtain ⟨hg, hP⟩ := first_T30237
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T30237 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T31413` = `12,212/22,222`. -/
def wT31413 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, true] | false, true => [true, false, true]
  | true, false => [true, true] | true, true => [true, true, true]

/-- **Theorem S for `T31413`**: the lower Beatty word is a fixed point. -/
theorem fixed_T31413 : IsFixed wT31413 (Lw wT31413)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 1)) false) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT31413, ind])
    false true 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS false true = -1 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_m1_m1]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS false true = -1 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T31413` are the generator's. -/
theorem first_T31413 :
    genFirst2 wT31413 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 1)) false 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT31413) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 1)) false) 2 := by
  have he : eS false true = -1 := by decide
  have hf : fS true 1 = -1 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (-1)) = ((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * √7 := by
    rw [mul_add, ch3m_m1_m1, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (-1)) = (1 : ℝ) + (0 : ℝ) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_m1, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (-1))) = 1 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; norm_num) (by rw [hv0p]; push_cast; norm_num)
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (-1)) = (1 : ℝ) + (0 : ℝ) * √7 := by
    rw [mul_add, ch3m_m1_m1, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (-1))) = 1 :=
    Fb_low _ _ (by rw [hv1]; push_cast; norm_num) (by rw [hv1]; push_cast; norm_num)
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (-1)) = ((5 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_m1, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (-1))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (-1)) false 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (-1)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT31413]

/-- **`T31413`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T31413 (y : ℕ → Bool) (hy : IsFixed wT31413 (Lw wT31413) y)
    (h01 : genFirst2 wT31413 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 1)) false := by
  obtain ⟨hg, hP⟩ := first_T31413
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T31413 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T33600` = `21,2/11,1`. -/
def wT33600 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, false] | false, true => [true]
  | true, false => [false, false] | true, true => [false]

/-- **Theorem S for `T33600`**: the upper Beatty word is a fixed point. -/
theorem fixed_T33600 : IsFixed wT33600 (Lw wT33600)
    (beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) true) :=
  thmS 2 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT33600, ind])
    false false 1 (by decide) (by unfold PCO1 offOf Lw; decide) true _ _ c2m_pos c2m_lt c2m_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [↓reduceIte]; rw [ch2m_m2_1]; norm_num)
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T33600` are the generator's. -/
theorem first_T33600 :
    genFirst2 wT33600 = some (beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) true 0,
      beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT33600) (beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) true) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-2) (1)) = (1 : ℝ) + (0 : ℝ) * √2 := by
    rw [mul_add, ch2m_m2_1, c2m_def]; push_cast; ring
  have hF0 : Fb true (cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-2) (1))) = 0 :=
    Fb_up _ _ (by rw [hv0]; push_cast; norm_num) (by rw [hv0]; push_cast; norm_num)
  have hv0p : cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-2) (1)) = (2 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, mul_add, ch2m_m2_1, c2m_def]; push_cast; ring
  have hF0p : Fb true (cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1 : cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-2) (1)) = (2 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, ch2m_m2_1, c2m_def]; push_cast; ring
  have hF1 : Fb true (cOf 2 (-1) * (((1 : ℕ) : ℝ) + hOf 2 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1]; push_cast; nlinarith [s2_lo, s2_hi])
  have hv1p : cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-2) (1)) = (3 : ℝ) + (-1 : ℝ) * √2 := by
    rw [mul_add, mul_add, ch2m_m2_1, c2m_def]; push_cast; ring
  have hF1p : Fb true (cOf 2 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi]) (by rw [hv1p]; push_cast; nlinarith [s2_lo, s2_hi])
  have hb0 : beatty true (cOf 2 (-1)) (hOf 2 (-1) (-2) (1)) true 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty true (cOf 2 (-1)) (hOf 2 (-1) (-2) (1)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT33600]

/-- **`T33600`**: every fixed point of the rule that starts with the generator's two letters is the
upper Beatty word. -/
theorem unique_T33600 (y : ℕ → Bool) (hy : IsFixed wT33600 (Lw wT33600) y)
    (h01 : genFirst2 wT33600 = some (y 0, y 1)) :
    y = beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) true := by
  obtain ⟨hg, hP⟩ := first_T33600
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T33600 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T38910` = `21,211/11,111`. -/
def wT38910 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, false] | false, true => [true, false, false]
  | true, false => [false, false] | true, true => [false, false, false]

/-- **Theorem S for `T38910`**: the lower Beatty word is a fixed point. -/
theorem fixed_T38910 : IsFixed wT38910 (Lw wT38910)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 1)) true) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT38910, ind])
    false false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_m2_1]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun _ => nint2p_m2_1)


/-- The first two letters of the Beatty word for `T38910` are the generator's. -/
theorem first_T38910 :
    genFirst2 wT38910 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 1)) true 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT38910) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 1)) true) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-2) (1)) = (0 : ℝ) + ((1 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_m2_1, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-2) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (1)) = (-1 : ℝ) + ((5 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_m2_1, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-2) (1)) = (-1 : ℝ) + ((5 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_m2_1, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (1)) = (-2 : ℝ) + ((4 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_m2_1, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (-2) (1)) true 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (-2) (1)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT38910]

/-- **`T38910`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T38910 (y : ℕ → Bool) (hy : IsFixed wT38910 (Lw wT38910) y)
    (h01 : genFirst2 wT38910 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 1)) true := by
  obtain ⟨hg, hP⟩ := first_T38910
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T38910 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T39645` = `21,212/22,222`. -/
def wT39645 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, false] | false, true => [true, false, true]
  | true, false => [true, true] | true, true => [true, true, true]

/-- **Theorem S for `T39645`**: the lower Beatty word is a fixed point. -/
theorem fixed_T39645 : IsFixed wT39645 (Lw wT39645)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 2)) false) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT39645, ind])
    false false 2 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_m2_2]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS false false = -2 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T39645` are the generator's. -/
theorem first_T39645 :
    genFirst2 wT39645 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 2)) false 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 2)) false 1) ∧
    2 + 1 ≤ P (Lw wT39645) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 2)) false) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 2 = 2 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-2) (2)) = ((5 : ℝ) / 3) + ((-1 : ℝ) / 3) * √7 := by
    rw [mul_add, ch3m_m2_2, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (2)) = ((19 : ℝ) / 6) + ((-5 : ℝ) / 6) * √7 := by
    rw [mul_add, mul_add, ch3m_m2_2, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-2) (2)) = ((19 : ℝ) / 6) + ((-5 : ℝ) / 6) * √7 := by
    rw [mul_add, ch3m_m2_2, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (2)) = ((14 : ℝ) / 3) + ((-4 : ℝ) / 3) * √7 := by
    rw [mul_add, mul_add, ch3m_m2_2, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (2))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-2) (2)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-2) (2)) false 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT39645]

/-- **`T39645`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T39645 (y : ℕ → Bool) (hy : IsFixed wT39645 (Lw wT39645) y)
    (h01 : genFirst2 wT39645 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 2)) false := by
  obtain ⟨hg, hP⟩ := first_T39645
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T39645 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T40233` = `21,221/22,222`. -/
def wT40233 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, false] | false, true => [true, true, false]
  | true, false => [true, true] | true, true => [true, true, true]

/-- **Theorem S for `T40233`**: the lower Beatty word is a fixed point. -/
theorem fixed_T40233 : IsFixed wT40233 (Lw wT40233)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 0)) false) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT40233, ind])
    false true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_m1_0]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T40233` are the generator's. -/
theorem first_T40233 :
    genFirst2 wT40233 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 0)) false 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 0)) false 1) ∧
    2 + 1 ≤ P (Lw wT40233) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 0)) false) 2 := by
  have he : eS false true = -1 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (0)) = ((1 : ℝ) / 6) + ((1 : ℝ) / 6) * √7 := by
    rw [mul_add, ch3m_m1_0, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (0)) = ((5 : ℝ) / 3) + ((-1 : ℝ) / 3) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_0, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (0)) = ((5 : ℝ) / 3) + ((-1 : ℝ) / 3) * √7 := by
    rw [mul_add, ch3m_m1_0, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (0)) = ((19 : ℝ) / 6) + ((-5 : ℝ) / 6) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_0, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (0)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (0)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT40233]

/-- **`T40233`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T40233 (y : ℕ → Bool) (hy : IsFixed wT40233 (Lw wT40233) y)
    (h01 : genFirst2 wT40233 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 0)) false := by
  obtain ⟨hg, hP⟩ := first_T40233
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T40233 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T41874` = `22,2/12,1`. -/
def wT41874 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, true] | false, true => [true]
  | true, false => [false, true] | true, true => [false]

/-- **Theorem S for `T41874`**: the lower Beatty word is a fixed point. -/
theorem fixed_T41874 : IsFixed wT41874 (Lw wT41874)
    (beatty false (cOf 1 (1)) (hOf 1 (1) (eS true false) (fS false 1)) false) :=
  thmS 1 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT41874, ind])
    true false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c1p_pos c1p_lt c1p_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch1p_m1_1]; constructor <;> nlinarith [s3_lo, s3_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun _ => nint1p_m1_1)


/-- The first two letters of the Beatty word for `T41874` are the generator's. -/
theorem first_T41874 :
    genFirst2 wT41874 = some (beatty false (cOf 1 (1)) (hOf 1 (1) (eS true false) (fS false 1)) false 0,
      beatty false (cOf 1 (1)) (hOf 1 (1) (eS true false) (fS false 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT41874) (beatty false (cOf 1 (1)) (hOf 1 (1) (eS true false) (fS false 1)) false) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 1 (1) * (((0 : ℕ) : ℝ) + hOf 1 (1) (-1) (1)) = ((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * √3 := by
    rw [mul_add, ch1p_m1_1, c1p_def]; push_cast; ring
  have hF0 : Fb false (cOf 1 (1) * (((0 : ℕ) : ℝ) + hOf 1 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv0]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv0p : cOf 1 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 1 (1) (-1) (1)) = (-1 : ℝ) + (1 : ℝ) * √3 := by
    rw [mul_add, mul_add, ch1p_m1_1, c1p_def]; push_cast; ring
  have hF0p : Fb false (cOf 1 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 1 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv0p]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv1 : cOf 1 (1) * (((1 : ℕ) : ℝ) + hOf 1 (1) (-1) (1)) = (-1 : ℝ) + (1 : ℝ) * √3 := by
    rw [mul_add, ch1p_m1_1, c1p_def]; push_cast; ring
  have hF1 : Fb false (cOf 1 (1) * (((1 : ℕ) : ℝ) + hOf 1 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv1]; push_cast; nlinarith [s3_lo, s3_hi])
  have hv1p : cOf 1 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 1 (1) (-1) (1)) = ((-3 : ℝ) / 2) + ((3 : ℝ) / 2) * √3 := by
    rw [mul_add, mul_add, ch1p_m1_1, c1p_def]; push_cast; ring
  have hF1p : Fb false (cOf 1 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 1 (1) (-1) (1))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s3_lo, s3_hi]) (by rw [hv1p]; push_cast; nlinarith [s3_lo, s3_hi])
  have hb0 : beatty false (cOf 1 (1)) (hOf 1 (1) (-1) (1)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 1 (1)) (hOf 1 (1) (-1) (1)) false 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT41874]

/-- **`T41874`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T41874 (y : ℕ → Bool) (hy : IsFixed wT41874 (Lw wT41874) y)
    (h01 : genFirst2 wT41874 = some (y 0, y 1)) :
    y = beatty false (cOf 1 (1)) (hOf 1 (1) (eS true false) (fS false 1)) false := by
  obtain ⟨hg, hP⟩ := first_T41874
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T41874 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T48957` = `22,222/12,122`. -/
def wT48957 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, true] | false, true => [true, true, true]
  | true, false => [false, true] | true, true => [false, true, true]

/-- **Theorem S for `T48957`**: the lower Beatty word is a fixed point. -/
theorem fixed_T48957 : IsFixed wT48957 (Lw wT48957)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 1)) false) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT48957, ind])
    true false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_m1_1]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T48957` are the generator's. -/
theorem first_T48957 :
    genFirst2 wT48957 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 1)) false 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT48957) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 1)) false) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (1)) = ((5 : ℝ) / 6) + ((-1 : ℝ) / 6) * √7 := by
    rw [mul_add, ch3m_m1_1, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (1)) = ((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_1, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (1)) = ((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * √7 := by
    rw [mul_add, ch3m_m1_1, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (1)) = ((23 : ℝ) / 6) + ((-7 : ℝ) / 6) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_1, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (1)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (1)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT48957]

/-- **`T48957`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T48957 (y : ℕ → Bool) (hy : IsFixed wT48957 (Lw wT48957) y)
    (h01 : genFirst2 wT48957 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 1)) false := by
  obtain ⟨hg, hP⟩ := first_T48957
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T48957 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T48963` = `22,222/12,212`. -/
def wT48963 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, true] | false, true => [true, true, true]
  | true, false => [false, true] | true, true => [true, false, true]

/-- **Theorem S for `T48963`**: the lower Beatty word is a fixed point. -/
theorem fixed_T48963 : IsFixed wT48963 (Lw wT48963)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 1)) false) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT48963, ind])
    true true 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS true true = 0 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_0_m1]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS true true = 0 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T48963` are the generator's. -/
theorem first_T48963 :
    genFirst2 wT48963 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 1)) false 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT48963) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 1)) false) 2 := by
  have he : eS true true = 0 := by decide
  have hf : fS true 1 = -1 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (0) (-1)) = ((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * √7 := by
    rw [mul_add, ch3m_0_m1, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (-1)) = ((5 : ℝ) / 6) + ((-1 : ℝ) / 6) * √7 := by
    rw [mul_add, mul_add, ch3m_0_m1, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (0) (-1)) = ((5 : ℝ) / 6) + ((-1 : ℝ) / 6) * √7 := by
    rw [mul_add, ch3m_0_m1, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (-1)) = ((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * √7 := by
    rw [mul_add, mul_add, ch3m_0_m1, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (0) (-1)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (0) (-1)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT48963]

/-- **`T48963`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T48963 (y : ℕ → Bool) (hy : IsFixed wT48963 (Lw wT48963) y)
    (h01 : genFirst2 wT48963 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 1)) false := by
  obtain ⟨hg, hP⟩ := first_T48963
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T48963 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T49005` = `22,222/21,212`. -/
def wT49005 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, true] | false, true => [true, true, true]
  | true, false => [true, false] | true, true => [true, false, true]

/-- **Theorem S for `T49005`**: the lower Beatty word is a fixed point. -/
theorem fixed_T49005 : IsFixed wT49005 (Lw wT49005)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 2)) false) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT49005, ind])
    true false 2 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_m1_2]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T49005` are the generator's. -/
theorem first_T49005 :
    genFirst2 wT49005 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 2)) false 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 2)) false 1) ∧
    2 + 1 ≤ P (Lw wT49005) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 2)) false) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 2 = 2 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (2)) = ((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, ch3m_m1_2, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (2)) = (3 : ℝ) + (-1 : ℝ) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_2, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (2)) = (3 : ℝ) + (-1 : ℝ) * √7 := by
    rw [mul_add, ch3m_m1_2, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (2)) = ((9 : ℝ) / 2) + ((-3 : ℝ) / 2) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_2, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (2)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (2)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT49005]

/-- **`T49005`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T49005 (y : ℕ → Bool) (hy : IsFixed wT49005 (Lw wT49005) y)
    (h01 : genFirst2 wT49005 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 2)) false := by
  obtain ⟨hg, hP⟩ := first_T49005
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T49005 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T49008` = `22,222/21,221`. -/
def wT49008 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, true] | false, true => [true, true, true]
  | true, false => [true, false] | true, true => [true, true, false]

/-- **Theorem S for `T49008`**: the lower Beatty word is a fixed point. -/
theorem fixed_T49008 : IsFixed wT49008 (Lw wT49008)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 0)) false) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT49008, ind])
    true true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_0_0]; norm_num)
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T49008` are the generator's. -/
theorem first_T49008 :
    genFirst2 wT49008 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 0)) false 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 0)) false 1) ∧
    2 + 1 ≤ P (Lw wT49008) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 0)) false) 2 := by
  have he : eS true true = 0 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (0) (0)) = (0 : ℝ) + (0 : ℝ) * √7 := by
    rw [mul_add, ch3m_0_0, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; norm_num) (by rw [hv0]; push_cast; norm_num)
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (0)) = ((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, mul_add, ch3m_0_0, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (0) (0)) = ((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, ch3m_0_0, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (0)) = (3 : ℝ) + (-1 : ℝ) * √7 := by
    rw [mul_add, mul_add, ch3m_0_0, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (0) (0)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (0) (0)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT49008]

/-- **`T49008`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T49008 (y : ℕ → Bool) (hy : IsFixed wT49008 (Lw wT49008) y)
    (h01 : genFirst2 wT49008 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 0)) false := by
  obtain ⟨hg, hP⟩ := first_T49008
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T49008 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T50871` = `111,11/112,12`. -/
def wT50871 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false, false] | false, true => [false, false]
  | true, false => [false, false, true] | true, true => [false, true]

/-- **Theorem S for `T50871`**: the lower Beatty word is a fixed point. -/
theorem fixed_T50871 : IsFixed wT50871 (Lw wT50871)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 0)) true) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT50871, ind])
    true true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_0_0]; norm_num)
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T50871` are the generator's. -/
theorem first_T50871 :
    genFirst2 wT50871 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 0)) true 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 0)) true 1) ∧
    2 + 1 ≤ P (Lw wT50871) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 0)) true) 2 := by
  have he : eS true true = 0 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (0) (0)) = (0 : ℝ) + (0 : ℝ) * √7 := by
    rw [mul_add, ch3m_0_0, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; norm_num) (by rw [hv0]; push_cast; norm_num)
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (0)) = ((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, mul_add, ch3m_0_0, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (0) (0)) = ((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, ch3m_0_0, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (0)) = (3 : ℝ) + (-1 : ℝ) * √7 := by
    rw [mul_add, mul_add, ch3m_0_0, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (0) (0)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (0) (0)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT50871]

/-- **`T50871`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T50871 (y : ℕ → Bool) (hy : IsFixed wT50871 (Lw wT50871) y)
    (h01 : genFirst2 wT50871 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 0)) true := by
  obtain ⟨hg, hP⟩ := first_T50871
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T50871 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T50913` = `111,11/121,12`. -/
def wT50913 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false, false] | false, true => [false, false]
  | true, false => [false, true, false] | true, true => [false, true]

/-- **Theorem S for `T50913`**: the lower Beatty word is a fixed point. -/
theorem fixed_T50913 : IsFixed wT50913 (Lw wT50913)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 2)) true) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT50913, ind])
    true false 2 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_m1_2]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T50913` are the generator's. -/
theorem first_T50913 :
    genFirst2 wT50913 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 2)) true 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 2)) true 1) ∧
    2 + 1 ≤ P (Lw wT50913) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 2)) true) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 2 = 2 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (2)) = ((3 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, ch3m_m1_2, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (2)) = (3 : ℝ) + (-1 : ℝ) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_2, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (2)) = (3 : ℝ) + (-1 : ℝ) * √7 := by
    rw [mul_add, ch3m_m1_2, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (2)) = ((9 : ℝ) / 2) + ((-3 : ℝ) / 2) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_2, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (2)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (2)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT50913]

/-- **`T50913`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T50913 (y : ℕ → Bool) (hy : IsFixed wT50913 (Lw wT50913) y)
    (h01 : genFirst2 wT50913 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 2)) true := by
  obtain ⟨hg, hP⟩ := first_T50913
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T50913 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T50916` = `111,11/121,21`. -/
def wT50916 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false, false] | false, true => [false, false]
  | true, false => [false, true, false] | true, true => [true, false]

/-- **Theorem S for `T50916`**: the lower Beatty word is a fixed point. -/
theorem fixed_T50916 : IsFixed wT50916 (Lw wT50916)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 1)) true) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT50916, ind])
    true true 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS true true = 0 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_0_m1]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS true true = 0 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T50916` are the generator's. -/
theorem first_T50916 :
    genFirst2 wT50916 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 1)) true 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT50916) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 1)) true) 2 := by
  have he : eS true true = 0 := by decide
  have hf : fS true 1 = -1 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (0) (-1)) = ((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * √7 := by
    rw [mul_add, ch3m_0_m1, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (-1)) = ((5 : ℝ) / 6) + ((-1 : ℝ) / 6) * √7 := by
    rw [mul_add, mul_add, ch3m_0_m1, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (0) (-1)) = ((5 : ℝ) / 6) + ((-1 : ℝ) / 6) * √7 := by
    rw [mul_add, ch3m_0_m1, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (-1)) = ((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * √7 := by
    rw [mul_add, mul_add, ch3m_0_m1, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (0) (-1)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (0) (-1)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT50916]

/-- **`T50916`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T50916 (y : ℕ → Bool) (hy : IsFixed wT50916 (Lw wT50916) y)
    (h01 : genFirst2 wT50916 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true true) (fS true 1)) true := by
  obtain ⟨hg, hP⟩ := first_T50916
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T50916 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T51000` = `111,11/211,21`. -/
def wT51000 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false, false] | false, true => [false, false]
  | true, false => [true, false, false] | true, true => [true, false]

/-- **Theorem S for `T51000`**: the lower Beatty word is a fixed point. -/
theorem fixed_T51000 : IsFixed wT51000 (Lw wT51000)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 1)) true) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT51000, ind])
    true false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_m1_1]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T51000` are the generator's. -/
theorem first_T51000 :
    genFirst2 wT51000 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 1)) true 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT51000) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 1)) true) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (1)) = ((5 : ℝ) / 6) + ((-1 : ℝ) / 6) * √7 := by
    rw [mul_add, ch3m_m1_1, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (1)) = ((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_1, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (1)) = ((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * √7 := by
    rw [mul_add, ch3m_m1_1, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (1)) = ((23 : ℝ) / 6) + ((-7 : ℝ) / 6) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_1, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (1)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (1)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT51000]

/-- **`T51000`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T51000 (y : ℕ → Bool) (hy : IsFixed wT51000 (Lw wT51000) y)
    (h01 : genFirst2 wT51000 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS true false) (fS false 1)) true := by
  obtain ⟨hg, hP⟩ := first_T51000
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T51000 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T59646` = `112,12/111,11`. -/
def wT59646 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, false, true] | false, true => [false, true]
  | true, false => [false, false, false] | true, true => [false, false]

/-- **Theorem S for `T59646`**: the lower Beatty word is a fixed point. -/
theorem fixed_T59646 : IsFixed wT59646 (Lw wT59646)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 0)) true) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT59646, ind])
    false true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_m1_0]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T59646` are the generator's. -/
theorem first_T59646 :
    genFirst2 wT59646 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 0)) true 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 0)) true 1) ∧
    2 + 1 ≤ P (Lw wT59646) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 0)) true) 2 := by
  have he : eS false true = -1 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (0)) = ((1 : ℝ) / 6) + ((1 : ℝ) / 6) * √7 := by
    rw [mul_add, ch3m_m1_0, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (0)) = ((5 : ℝ) / 3) + ((-1 : ℝ) / 3) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_0, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (0)) = ((5 : ℝ) / 3) + ((-1 : ℝ) / 3) * √7 := by
    rw [mul_add, ch3m_m1_0, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (0)) = ((19 : ℝ) / 6) + ((-5 : ℝ) / 6) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_0, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (0)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-1) (0)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT59646]

/-- **`T59646`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T59646 (y : ℕ → Bool) (hy : IsFixed wT59646 (Lw wT59646) y)
    (h01 : genFirst2 wT59646 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 0)) true := by
  obtain ⟨hg, hP⟩ := first_T59646
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T59646 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T67878` = `121,12/111,11`. -/
def wT67878 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, true, false] | false, true => [false, true]
  | true, false => [false, false, false] | true, true => [false, false]

/-- **Theorem S for `T67878`**: the lower Beatty word is a fixed point. -/
theorem fixed_T67878 : IsFixed wT67878 (Lw wT67878)
    (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 2)) true) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT67878, ind])
    false false 2 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch3m_m2_2]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS false false = -2 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T67878` are the generator's. -/
theorem first_T67878 :
    genFirst2 wT67878 = some (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 2)) true 0,
      beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 2)) true 1) ∧
    2 + 1 ≤ P (Lw wT67878) (beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 2)) true) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 2 = 2 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-2) (2)) = ((5 : ℝ) / 3) + ((-1 : ℝ) / 3) * √7 := by
    rw [mul_add, ch3m_m2_2, c3m_def]; push_cast; ring
  have hF0 : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (2)) = ((19 : ℝ) / 6) + ((-5 : ℝ) / 6) * √7 := by
    rw [mul_add, mul_add, ch3m_m2_2, c3m_def]; push_cast; ring
  have hF0p : Fb false (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-2) (2)) = ((19 : ℝ) / 6) + ((-5 : ℝ) / 6) * √7 := by
    rw [mul_add, ch3m_m2_2, c3m_def]; push_cast; ring
  have hF1 : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (2)) = ((14 : ℝ) / 3) + ((-4 : ℝ) / 3) * √7 := by
    rw [mul_add, mul_add, ch3m_m2_2, c3m_def]; push_cast; ring
  have hF1p : Fb false (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (2))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-2) (2)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 3 (-1)) (hOf 3 (-1) (-2) (2)) true 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT67878]

/-- **`T67878`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T67878 (y : ℕ → Bool) (hy : IsFixed wT67878 (Lw wT67878) y)
    (h01 : genFirst2 wT67878 = some (y 0, y 1)) :
    y = beatty false (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 2)) true := by
  obtain ⟨hg, hP⟩ := first_T67878
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T67878 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T68466` = `121,21/111,11`. -/
def wT68466 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, true, false] | false, true => [true, false]
  | true, false => [false, false, false] | true, true => [false, false]

/-- **Theorem S for `T68466`**: the upper Beatty word is a fixed point. -/
theorem fixed_T68466 : IsFixed wT68466 (Lw wT68466)
    (beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 1)) true) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT68466, ind])
    false true 1 (by decide) (by unfold PCO1 offOf Lw; decide) true _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS false true = -1 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; simp only [↓reduceIte]; rw [ch3m_m1_m1]; constructor <;> nlinarith [s7_lo, s7_hi])
    (by have : eS false true = -1 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T68466` are the generator's. -/
theorem first_T68466 :
    genFirst2 wT68466 = some (beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 1)) true 0,
      beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT68466) (beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 1)) true) 2 := by
  have he : eS false true = -1 := by decide
  have hf : fS true 1 = -1 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (-1)) = ((-1 : ℝ) / 2) + ((1 : ℝ) / 2) * √7 := by
    rw [mul_add, ch3m_m1_m1, c3m_def]; push_cast; ring
  have hF0 : Fb true (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-1) (-1))) = 0 :=
    Fb_up _ _ (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (-1)) = (1 : ℝ) + (0 : ℝ) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_m1, c3m_def]; push_cast; ring
  have hF0p : Fb true (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (-1))) = 0 :=
    Fb_up _ _ (by rw [hv0p]; push_cast; norm_num) (by rw [hv0p]; push_cast; norm_num)
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (-1)) = (1 : ℝ) + (0 : ℝ) * √7 := by
    rw [mul_add, ch3m_m1_m1, c3m_def]; push_cast; ring
  have hF1 : Fb true (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-1) (-1))) = 0 :=
    Fb_up _ _ (by rw [hv1]; push_cast; norm_num) (by rw [hv1]; push_cast; norm_num)
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (-1)) = ((5 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, mul_add, ch3m_m1_m1, c3m_def]; push_cast; ring
  have hF1p : Fb true (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-1) (-1))) = 1 :=
    Fb_up _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty true (cOf 3 (-1)) (hOf 3 (-1) (-1) (-1)) true 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty true (cOf 3 (-1)) (hOf 3 (-1) (-1) (-1)) true 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT68466]

/-- **`T68466`**: every fixed point of the rule that starts with the generator's two letters is the
upper Beatty word. -/
theorem unique_T68466 (y : ℕ → Bool) (hy : IsFixed wT68466 (Lw wT68466) y)
    (h01 : genFirst2 wT68466 = some (y 0, y 1)) :
    y = beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false true) (fS true 1)) true := by
  obtain ⟨hg, hP⟩ := first_T68466
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T68466 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T76413` = `122,12/222,22`. -/
def wT76413 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [false, true, true] | false, true => [false, true]
  | true, false => [true, true, true] | true, true => [true, true]

/-- **Theorem S for `T76413`**: the lower Beatty word is a fixed point. -/
theorem fixed_T76413 : IsFixed wT76413 (Lw wT76413)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 1)) false) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT76413, ind])
    false false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_m2_1]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun _ => nint2p_m2_1)


/-- The first two letters of the Beatty word for `T76413` are the generator's. -/
theorem first_T76413 :
    genFirst2 wT76413 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 1)) false 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT76413) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 1)) false) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-2) (1)) = (0 : ℝ) + ((1 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_m2_1, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-2) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (1)) = (-1 : ℝ) + ((5 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_m2_1, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-2) (1)) = (-1 : ℝ) + ((5 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_m2_1, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (1)) = (-2 : ℝ) + ((4 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_m2_1, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (-2) (1)) false 0 = false := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (-2) (1)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT76413]

/-- **`T76413`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T76413 (y : ℕ → Bool) (hy : IsFixed wT76413 (Lw wT76413) y)
    (h01 : genFirst2 wT76413 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 1)) false := by
  obtain ⟨hg, hP⟩ := first_T76413
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T76413 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T84930` = `211,21/111,11`. -/
def wT84930 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, false, false] | false, true => [true, false]
  | true, false => [false, false, false] | true, true => [false, false]

/-- **Theorem S for `T84930`**: the upper Beatty word is a fixed point. -/
theorem fixed_T84930 : IsFixed wT84930 (Lw wT84930)
    (beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 1)) true) :=
  thmS 3 (-1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT84930, ind])
    false false 1 (by decide) (by unfold PCO1 offOf Lw; decide) true _ _ c3m_pos c3m_lt c3m_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [↓reduceIte]; rw [ch3m_m2_1]; norm_num)
    (by have : eS false false = -2 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun h => by norm_num at h)


/-- The first two letters of the Beatty word for `T84930` are the generator's. -/
theorem first_T84930 :
    genFirst2 wT84930 = some (beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 1)) true 0,
      beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 1)) true 1) ∧
    2 + 1 ≤ P (Lw wT84930) (beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 1)) true) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-2) (1)) = (1 : ℝ) + (0 : ℝ) * √7 := by
    rw [mul_add, ch3m_m2_1, c3m_def]; push_cast; ring
  have hF0 : Fb true (cOf 3 (-1) * (((0 : ℕ) : ℝ) + hOf 3 (-1) (-2) (1))) = 0 :=
    Fb_up _ _ (by rw [hv0]; push_cast; norm_num) (by rw [hv0]; push_cast; norm_num)
  have hv0p : cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (1)) = ((5 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, mul_add, ch3m_m2_1, c3m_def]; push_cast; ring
  have hF0p : Fb true (cOf 3 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv0p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1 : cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-2) (1)) = ((5 : ℝ) / 2) + ((-1 : ℝ) / 2) * √7 := by
    rw [mul_add, ch3m_m2_1, c3m_def]; push_cast; ring
  have hF1 : Fb true (cOf 3 (-1) * (((1 : ℕ) : ℝ) + hOf 3 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1]; push_cast; nlinarith [s7_lo, s7_hi])
  have hv1p : cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (1)) = (4 : ℝ) + (-1 : ℝ) * √7 := by
    rw [mul_add, mul_add, ch3m_m2_1, c3m_def]; push_cast; ring
  have hF1p : Fb true (cOf 3 (-1) * (((1 : ℕ) : ℝ) + 1 + hOf 3 (-1) (-2) (1))) = 1 :=
    Fb_up _ _ (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi]) (by rw [hv1p]; push_cast; nlinarith [s7_lo, s7_hi])
  have hb0 : beatty true (cOf 3 (-1)) (hOf 3 (-1) (-2) (1)) true 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty true (cOf 3 (-1)) (hOf 3 (-1) (-2) (1)) true 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT84930]

/-- **`T84930`**: every fixed point of the rule that starts with the generator's two letters is the
upper Beatty word. -/
theorem unique_T84930 (y : ℕ → Bool) (hy : IsFixed wT84930 (Lw wT84930) y)
    (h01 : genFirst2 wT84930 = some (y 0, y 1)) :
    y = beatty true (cOf 3 (-1)) (hOf 3 (-1) (eS false false) (fS false 1)) true := by
  obtain ⟨hg, hP⟩ := first_T84930
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T84930 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T93465` = `212,21/222,22`. -/
def wT93465 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, false, true] | false, true => [true, false]
  | true, false => [true, true, true] | true, true => [true, true]

/-- **Theorem S for `T93465`**: the lower Beatty word is a fixed point. -/
theorem fixed_T93465 : IsFixed wT93465 (Lw wT93465)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 2)) false) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT93465, ind])
    false false 2 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS false false = -2 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_m2_2]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS false false = -2 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; exact fun _ => nint2p_m2_2)


/-- The first two letters of the Beatty word for `T93465` are the generator's. -/
theorem first_T93465 :
    genFirst2 wT93465 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 2)) false 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 2)) false 1) ∧
    2 + 1 ≤ P (Lw wT93465) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 2)) false) 2 := by
  have he : eS false false = -2 := by decide
  have hf : fS false 2 = 2 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-2) (2)) = (-1 : ℝ) + ((2 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_m2_2, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (2)) = (-2 : ℝ) + ((7 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_m2_2, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-2) (2)) = (-2 : ℝ) + ((7 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_m2_2, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-2) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (2)) = (-3 : ℝ) + ((5 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_m2_2, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-2) (2))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (-2) (2)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (-2) (2)) false 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT93465]

/-- **`T93465`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T93465 (y : ℕ → Bool) (hy : IsFixed wT93465 (Lw wT93465) y)
    (h01 : genFirst2 wT93465 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS false false) (fS false 2)) false := by
  obtain ⟨hg, hP⟩ := first_T93465
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T93465 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T101697` = `221,21/222,22`. -/
def wT101697 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, true, false] | false, true => [true, false]
  | true, false => [true, true, true] | true, true => [true, true]

/-- **Theorem S for `T101697`**: the lower Beatty word is a fixed point. -/
theorem fixed_T101697 : IsFixed wT101697 (Lw wT101697)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false true) (fS true 0)) false) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT101697, ind])
    false true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_m1_0]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS false true = -1 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun _ => nint2p_m1_0)


/-- The first two letters of the Beatty word for `T101697` are the generator's. -/
theorem first_T101697 :
    genFirst2 wT101697 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false true) (fS true 0)) false 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS false true) (fS true 0)) false 1) ∧
    2 + 1 ≤ P (Lw wT101697) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS false true) (fS true 0)) false) 2 := by
  have he : eS false true = -1 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (0)) = (1 : ℝ) + ((-1 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_m1_0, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (0)) = (0 : ℝ) + ((1 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_0, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (0)) = (0 : ℝ) + ((1 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_m1_0, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (0)) = (-1 : ℝ) + ((5 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_0, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (0))) = 1 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (0)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (0)) false 1 = false := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT101697]

/-- **`T101697`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T101697 (y : ℕ → Bool) (hy : IsFixed wT101697 (Lw wT101697) y)
    (h01 : genFirst2 wT101697 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS false true) (fS true 0)) false := by
  obtain ⟨hg, hP⟩ := first_T101697
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T101697 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T110343` = `222,22/122,12`. -/
def wT110343 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, true, true] | false, true => [true, true]
  | true, false => [false, true, true] | true, true => [false, true]

/-- **Theorem S for `T110343`**: the lower Beatty word is a fixed point. -/
theorem fixed_T110343 : IsFixed wT110343 (Lw wT110343)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 1)) false) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT110343, ind])
    true false 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_m1_1]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 1 = 1 := by decide
        simp only [*]; exact fun _ => nint2p_m1_1)


/-- The first two letters of the Beatty word for `T110343` are the generator's. -/
theorem first_T110343 :
    genFirst2 wT110343 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 1)) false 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT110343) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 1)) false) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (1)) = (0 : ℝ) + ((1 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_m1_1, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (1)) = (-1 : ℝ) + ((2 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_1, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (1)) = (-1 : ℝ) + ((2 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_m1_1, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (1)) = (-2 : ℝ) + ((7 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_1, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (1))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (1)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (1)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT110343]

/-- **`T110343`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T110343 (y : ℕ → Bool) (hy : IsFixed wT110343 (Lw wT110343) y)
    (h01 : genFirst2 wT110343 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 1)) false := by
  obtain ⟨hg, hP⟩ := first_T110343
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T110343 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T110427` = `222,22/212,12`. -/
def wT110427 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, true, true] | false, true => [true, true]
  | true, false => [true, false, true] | true, true => [false, true]

/-- **Theorem S for `T110427`**: the lower Beatty word is a fixed point. -/
theorem fixed_T110427 : IsFixed wT110427 (Lw wT110427)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 1)) false) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT110427, ind])
    true true 1 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS true true = 0 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_0_m1]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS true true = 0 := by decide
        have : fS true 1 = -1 := by decide
        simp only [*]; exact fun _ => nint2p_0_m1)


/-- The first two letters of the Beatty word for `T110427` are the generator's. -/
theorem first_T110427 :
    genFirst2 wT110427 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 1)) false 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 1)) false 1) ∧
    2 + 1 ≤ P (Lw wT110427) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 1)) false) 2 := by
  have he : eS true true = 0 := by decide
  have hf : fS true 1 = -1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (0) (-1)) = (2 : ℝ) + ((-2 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_0_m1, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (-1)) = (1 : ℝ) + ((-1 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_0_m1, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (0) (-1)) = (1 : ℝ) + ((-1 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_0_m1, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (-1)) = (0 : ℝ) + ((1 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_0_m1, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (-1))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (0) (-1)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (0) (-1)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT110427]

/-- **`T110427`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T110427 (y : ℕ → Bool) (hy : IsFixed wT110427 (Lw wT110427) y)
    (h01 : genFirst2 wT110427 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 1)) false := by
  obtain ⟨hg, hP⟩ := first_T110427
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T110427 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T110430` = `222,22/212,21`. -/
def wT110430 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, true, true] | false, true => [true, true]
  | true, false => [true, false, true] | true, true => [true, false]

/-- **Theorem S for `T110430`**: the lower Beatty word is a fixed point. -/
theorem fixed_T110430 : IsFixed wT110430 (Lw wT110430)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 2)) false) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT110430, ind])
    true false 2 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS true false = -1 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_m1_2]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS true false = -1 := by decide
        have : fS false 2 = 2 := by decide
        simp only [*]; exact fun _ => nint2p_m1_2)


/-- The first two letters of the Beatty word for `T110430` are the generator's. -/
theorem first_T110430 :
    genFirst2 wT110430 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 2)) false 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 2)) false 1) ∧
    2 + 1 ≤ P (Lw wT110430) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 2)) false) 2 := by
  have he : eS true false = -1 := by decide
  have hf : fS false 2 = 2 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (2)) = (-1 : ℝ) + ((1 : ℝ) / 2) * √6 := by
    rw [mul_add, ch2p_m1_2, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (2)) = (-2 : ℝ) + (1 : ℝ) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_2, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (2)) = (-2 : ℝ) + (1 : ℝ) * √6 := by
    rw [mul_add, ch2p_m1_2, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (2)) = (-3 : ℝ) + ((3 : ℝ) / 2) * √6 := by
    rw [mul_add, mul_add, ch2p_m1_2, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (-1) (2))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (2)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (-1) (2)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT110430]

/-- **`T110430`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T110430 (y : ℕ → Bool) (hy : IsFixed wT110430 (Lw wT110430) y)
    (h01 : genFirst2 wT110430 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS true false) (fS false 2)) false := by
  obtain ⟨hg, hP⟩ := first_T110430
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T110430 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2


/-- Rule `T110472` = `222,22/221,21`. -/
def wT110472 : Bool → Bool → List Bool := fun q a => match q, a with
  | false, false => [true, true, true] | false, true => [true, true]
  | true, false => [true, true, false] | true, true => [true, false]

/-- **Theorem S for `T110472`**: the lower Beatty word is a fixed point. -/
theorem fixed_T110472 : IsFixed wT110472 (Lw wT110472)
    (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 0)) false) :=
  thmS 2 (1) (by norm_num) (by decide) (by intro a; cases a <;> norm_num [Lw, wT110472, ind])
    true true 0 (by decide) (by unfold PCO1 offOf Lw; decide) false _ _ c2p_pos c2p_lt c2p_q rfl
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ch2p_0_0]; constructor <;> nlinarith [s6_lo, s6_hi])
    (by have : eS true true = 0 := by decide
        have : fS true 0 = 0 := by decide
        simp only [*]; exact fun _ => nint2p_0_0)


/-- The first two letters of the Beatty word for `T110472` are the generator's. -/
theorem first_T110472 :
    genFirst2 wT110472 = some (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 0)) false 0,
      beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 0)) false 1) ∧
    2 + 1 ≤ P (Lw wT110472) (beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 0)) false) 2 := by
  have he : eS true true = 0 := by decide
  have hf : fS true 0 = 0 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (0) (0)) = (1 : ℝ) + ((-1 : ℝ) / 3) * √6 := by
    rw [mul_add, ch2p_0_0, c2p_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + hOf 2 (1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv0p : cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (0)) = (0 : ℝ) + ((1 : ℝ) / 6) * √6 := by
    rw [mul_add, mul_add, ch2p_0_0, c2p_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv0p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1 : cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (0) (0)) = (0 : ℝ) + ((1 : ℝ) / 6) * √6 := by
    rw [mul_add, ch2p_0_0, c2p_def]; push_cast; ring
  have hF1 : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + hOf 2 (1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1]; push_cast; nlinarith [s6_lo, s6_hi])
  have hv1p : cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (0)) = (-1 : ℝ) + ((2 : ℝ) / 3) * √6 := by
    rw [mul_add, mul_add, ch2p_0_0, c2p_def]; push_cast; ring
  have hF1p : Fb false (cOf 2 (1) * (((1 : ℕ) : ℝ) + 1 + hOf 2 (1) (0) (0))) = 0 :=
    Fb_low _ _ (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi]) (by rw [hv1p]; push_cast; nlinarith [s6_lo, s6_hi])
  have hb0 : beatty false (cOf 2 (1)) (hOf 2 (1) (0) (0)) false 0 = true := by
    rw [beatty, hF0p, hF0]; decide
  have hb1 : beatty false (cOf 2 (1)) (hOf 2 (1) (0) (0)) false 1 = true := by
    rw [beatty, hF1p, hF1]; decide
  rw [hb0, hb1]
  refine ⟨by decide, ?_⟩
  simp [P, Finset.sum_range_succ, hb0, hb1, Lw, wT110472]

/-- **`T110472`**: every fixed point of the rule that starts with the generator's two letters is the
lower Beatty word. -/
theorem unique_T110472 (y : ℕ → Bool) (hy : IsFixed wT110472 (Lw wT110472) y)
    (h01 : genFirst2 wT110472 = some (y 0, y 1)) :
    y = beatty false (cOf 2 (1)) (hOf 2 (1) (eS true true) (fS true 0)) false := by
  obtain ⟨hg, hP⟩ := first_T110472
  rw [hg, Option.some.injEq, Prod.mk.injEq] at h01
  refine (fixed_unique _ _ fixed_T110472 hy (by intro a; cases a <;> decide) 2 hP ?_).symm
  intro i hi; interval_cases i
  · exact h01.1
  · exact h01.2

end Kol.Sib
