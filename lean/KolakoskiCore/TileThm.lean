import KolakoskiCore.Theorems
import KolakoskiCore.Records

/-!
# Published note `density/tile-theorem`: the finite part

The tile of type `t = (a, γ)` of depth `n` is `W a γ` (`u₀ = a`, `u_{j+1} = E_{γ_j}(u_j)`).

* `F_j` (the largest `δ(u_t)` over depth-`j` types) is computed for `j ≤ 13` by kernel evaluation (`F_table`),
  and the largest tile length at depth 13 (`C₁₃ = 396/1.5¹³ = 2.0347…`).
* Flipping the last phase negates `δ` and keeps the length (`flip_last`), so `F_j = max |δ(u_t)|` for `j ≥ 1`.
* The length recursion `C_{n+1} = max_t [f_n(t) + |δ(u_t)|/(3·1.5ⁿ)]` (`two_len_succ`, `lmax_succ`), the prefix
  formula `f_n(t) = 1 + (1/3) Σ_{j<n} δ(u_j)/1.5ʲ` (`f_formula`), and `C_n` non-decreasing (`lmax_mono`).
* The Corollary of §3 from Theorem T and the imported bound (N), as a statement about reals (`corollary`).

Theorem T itself (Kac's lemma for the induced measures, Kakutani towers) is not proved here.
-/

namespace Kol.TT

open Kol List

/-! ### Types, `F_j` and maximal lengths -/

/-- `m` is `F_j`: the largest `δ(u_t)` over types of depth `j`. -/
def IsF (j : ℕ) (m : ℤ) : Prop :=
  (∀ c ts, ts.length = j → d (W c ts) ≤ m) ∧ ∃ c ts, ts.length = j ∧ d (W c ts) = m

/-- `m` is the largest tile length `max_t L_t` at depth `n` (so `C_n = m / 1.5ⁿ`). -/
def IsLmax (n m : ℕ) : Prop :=
  (∀ c ts, ts.length = n → (W c ts).length ≤ m) ∧ ∃ c ts, ts.length = n ∧ (W c ts).length = m

lemma snoc_of_length {k : ℕ} {ts : List Bool} (h : ts.length = k + 1) :
    ∃ ts0 t, ts = ts0 ++ [t] ∧ ts0.length = k := by
  have hne : ts ≠ [] := by rintro rfl; simp at h
  refine ⟨ts.dropLast, ts.getLast hne, (List.dropLast_append_getLast hne).symm, ?_⟩
  simp [h]

/-- **Last-phase flip.** Complementing the last phase negates `δ` and keeps the length. -/
theorem flip_last (c t : Bool) (ts : List Bool) :
    d (W c (ts ++ [!t])) = - d (W c (ts ++ [t])) ∧
      (W c (ts ++ [!t])).length = (W c (ts ++ [t])).length := by
  simp only [W, Wf_snoc]
  exact ⟨by rw [d_E, d_E, eps_not]; ring, by rw [length_E, length_E]⟩

/-- Hence `F_j = max_t |δ(u_t)|` for `j ≥ 1`. -/
theorem F_abs {j : ℕ} {m : ℤ} (h : IsF (j + 1) m) (c : Bool) (ts : List Bool) (hl : ts.length = j + 1) :
    |d (W c ts)| ≤ m := by
  obtain ⟨ts0, t, rfl, -⟩ := snoc_of_length hl
  have h1 := h.1 c (ts0 ++ [t]) hl
  have h2 := h.1 c (ts0 ++ [!t]) (by simpa using hl)
  rw [(flip_last c t ts0).1] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-! ### Kernel-friendly evaluators -/

/-- `E` by structural recursion (kernel evaluation). -/
def Ek (w : List Bool) : Bool → List Bool :=
  List.rec (fun _ => []) (fun x _ ih b => if x then b :: b :: ih (!b) else b :: ih (!b)) w

/-- `alt` by structural recursion. -/
def altk (w : List Bool) : ℤ := List.rec 0 (fun x _ ih => (if x then 2 else 1) - ih) w

/-- `valsum` by structural recursion. -/
def vsk (w : List Bool) : ℕ := List.rec 0 (fun x _ ih => (if x then 2 else 1) + ih) w

/-- The largest `d (Wf w ts)` over phase lists of length `k + 1`. -/
def mx (k : ℕ) : List Bool → ℤ :=
  Nat.rec (motive := fun _ => List Bool → ℤ) (fun w => |altk w|)
    (fun _ ih w => max (ih (Ek w false)) (ih (Ek w true))) k

/-- The largest `(Wf w ts).length` over phase lists of length `k + 1`. -/
def ml (k : ℕ) : List Bool → ℕ :=
  Nat.rec (motive := fun _ => List Bool → ℕ) (fun w => vsk w)
    (fun _ ih w => max (ih (Ek w false)) (ih (Ek w true))) k

lemma Ek_eq (w : List Bool) (b : Bool) : Ek w b = E b w := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    show (if x then b :: b :: Ek w (!b) else b :: Ek w (!b)) = _
    rw [ih]; cases x <;> rfl

lemma altk_eq (w : List Bool) : altk w = alt w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    show (if x then 2 else 1) - altk w = _
    rw [ih, alt]; cases x <;> simp [val]

lemma vsk_eq (w : List Bool) : vsk w = valsum w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    show (if x then 2 else 1) + vsk w = _
    rw [ih]; cases x <;> simp [val, valsum]

lemma mx_succ (k : ℕ) (w : List Bool) :
    mx (k + 1) w = max (mx k (E false w)) (mx k (E true w)) := by
  show max (mx k (Ek w false)) (mx k (Ek w true)) = _
  rw [Ek_eq, Ek_eq]

lemma ml_succ (k : ℕ) (w : List Bool) :
    ml (k + 1) w = max (ml k (E false w)) (ml k (E true w)) := by
  show max (ml k (Ek w false)) (ml k (Ek w true)) = _
  rw [Ek_eq, Ek_eq]

lemma length_eq_succ {k : ℕ} {ts : List Bool} (h : ts.length = k + 1) :
    ∃ t ts', ts = t :: ts' ∧ ts'.length = k := by
  cases ts with
  | nil => simp at h
  | cons t ts' => exact ⟨t, ts', rfl, by simpa using h⟩

theorem mx_spec (k : ℕ) (w : List Bool) :
    (∀ ts : List Bool, ts.length = k + 1 → d (Wf w ts) ≤ mx k w) ∧
      ∃ ts : List Bool, ts.length = k + 1 ∧ d (Wf w ts) = mx k w := by
  induction k generalizing w with
  | zero =>
    have hm : mx 0 w = |alt w| := by show |altk w| = _; rw [altk_eq]
    refine ⟨fun ts hl => ?_, ?_⟩
    · obtain ⟨t, ts', rfl, h'⟩ := length_eq_succ hl
      rw [length_eq_zero_iff] at h'; subst h'
      simp only [Wf, d_E, hm]
      cases t <;> simp [eps] <;> [exact neg_le_abs _; exact le_abs_self _]
    · refine ⟨[decide (0 ≤ alt w)], rfl, ?_⟩
      simp only [Wf, d_E, hm]
      by_cases h : 0 ≤ alt w
      · simp [h, eps, abs_of_nonneg h]
      · simp [h, eps, abs_of_neg (not_le.mp h)]
  | succ k ih =>
    rw [mx_succ]
    refine ⟨fun ts hl => ?_, ?_⟩
    · obtain ⟨t, ts', rfl, h'⟩ := length_eq_succ hl
      simp only [Wf]
      cases t
      · exact le_max_of_le_left ((ih _).1 ts' h')
      · exact le_max_of_le_right ((ih _).1 ts' h')
    · rcases le_total (mx k (E false w)) (mx k (E true w)) with h | h
      · obtain ⟨ts, hl, he⟩ := (ih (E true w)).2
        exact ⟨true :: ts, by simp [hl], by simp only [Wf]; rw [he, max_eq_right h]⟩
      · obtain ⟨ts, hl, he⟩ := (ih (E false w)).2
        exact ⟨false :: ts, by simp [hl], by simp only [Wf]; rw [he, max_eq_left h]⟩

theorem ml_spec (k : ℕ) (w : List Bool) :
    (∀ ts : List Bool, ts.length = k + 1 → (Wf w ts).length ≤ ml k w) ∧
      ∃ ts : List Bool, ts.length = k + 1 ∧ (Wf w ts).length = ml k w := by
  induction k generalizing w with
  | zero =>
    have hm : ml 0 w = valsum w := vsk_eq w
    refine ⟨fun ts hl => ?_, ⟨[false], rfl, by simp [Wf, length_E, hm]⟩⟩
    obtain ⟨t, ts', rfl, h'⟩ := length_eq_succ hl
    rw [length_eq_zero_iff] at h'; subst h'
    simp [Wf, length_E, hm]
  | succ k ih =>
    rw [ml_succ]
    refine ⟨fun ts hl => ?_, ?_⟩
    · obtain ⟨t, ts', rfl, h'⟩ := length_eq_succ hl
      simp only [Wf]
      cases t
      · exact le_max_of_le_left ((ih _).1 ts' h')
      · exact le_max_of_le_right ((ih _).1 ts' h')
    · rcases le_total (ml k (E false w)) (ml k (E true w)) with h | h
      · obtain ⟨ts, hl, he⟩ := (ih (E true w)).2
        exact ⟨true :: ts, by simp [hl], by simp only [Wf]; rw [he, max_eq_right h]⟩
      · obtain ⟨ts, hl, he⟩ := (ih (E false w)).2
        exact ⟨false :: ts, by simp [hl], by simp only [Wf]; rw [he, max_eq_left h]⟩

/-- `F_{k+1} = max (mx k [1]) (mx k [2])`. -/
theorem isF_mx (k : ℕ) : IsF (k + 1) (max (mx k [false]) (mx k [true])) := by
  refine ⟨fun c ts hl => ?_, ?_⟩
  · cases c
    · exact le_max_of_le_left ((mx_spec k _).1 ts hl)
    · exact le_max_of_le_right ((mx_spec k _).1 ts hl)
  · rcases le_total (mx k [false]) (mx k [true]) with h | h
    · obtain ⟨ts, hl, he⟩ := (mx_spec k [true]).2
      exact ⟨true, ts, hl, by rw [W, he, max_eq_right h]⟩
    · obtain ⟨ts, hl, he⟩ := (mx_spec k [false]).2
      exact ⟨false, ts, hl, by rw [W, he, max_eq_left h]⟩

theorem isLmax_ml (k : ℕ) : IsLmax (k + 1) (max (ml k [false]) (ml k [true])) := by
  refine ⟨fun c ts hl => ?_, ?_⟩
  · cases c
    · exact le_max_of_le_left ((ml_spec k _).1 ts hl)
    · exact le_max_of_le_right ((ml_spec k _).1 ts hl)
  · rcases le_total (ml k [false]) (ml k [true]) with h | h
    · obtain ⟨ts, hl, he⟩ := (ml_spec k [true]).2
      exact ⟨true, ts, hl, by rw [W, he, max_eq_right h]⟩
    · obtain ⟨ts, hl, he⟩ := (ml_spec k [false]).2
      exact ⟨false, ts, hl, by rw [W, he, max_eq_left h]⟩

theorem isF_zero : IsF 0 1 := by
  refine ⟨fun c ts hl => ?_, ⟨true, [], rfl, rfl⟩⟩
  rw [length_eq_zero_iff] at hl; subst hl
  cases c <;> decide

/-! ### The computed values -/

set_option maxRecDepth 100000 in
/-- The kernel evaluation behind `F_table`. -/
theorem F_eval :
    (List.range 13).map (fun k => max (mx k [false]) (mx k [true])) =
      [2, 2, 2, 2, 3, 3, 3, 4, 4, 6, 8, 8, 9] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L13_eval : max (ml 12 [false]) (ml 12 [true]) = 396 := by decide +kernel

/-- **§4, the computed `F_j` for `j ≤ 13`:** `1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 6, 8, 8, 9`. -/
theorem F_table :
    ∀ j < 14, IsF j ([1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 6, 8, 8, 9].getD j 0) := by
  intro j hj
  rcases j with _ | k
  · exact isF_zero
  · have h := isF_mx k
    have e := congrArg (fun l => l.getD k 0) F_eval
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : k < 13), Option.map_some, Option.getD_some] at e
    have : ([1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 6, 8, 8, 9] : List ℤ).getD (k + 1) 0 =
        ([2, 2, 2, 2, 3, 3, 3, 4, 4, 6, 8, 8, 9] : List ℤ).getD k 0 := rfl
    rw [this, List.getD_eq_getElem?_getD, ← e]; exact h

/-- **§4, `C₁₃`:** the largest tile length at depth 13 is 396, so `C₁₃ = 396/1.5¹³ = 2.0347…`. -/
theorem C13 : IsLmax 13 396 ∧ (20347 : ℚ) / 10000 ≤ 396 / (3 / 2) ^ 13 ∧
    (396 : ℚ) / (3 / 2) ^ 13 < 20348 / 10000 := by
  refine ⟨L13_eval ▸ isLmax_ml 12, by norm_num, by norm_num⟩

/-! ### Length identities -/

/-- `2 L_{t'} = 3 L_t + δ(u_t)` for any one-phase extension `t'` of `t`. -/
theorem two_len_succ (c t : Bool) (ts : List Bool) :
    2 * ((W c (ts ++ [t])).length : ℤ) = 3 * (W c ts).length + d (W c ts) :=
  length_recursion c ts t

/-- **The prefix formula.** `L_t / 1.5ⁿ = 1 + (1/3) Σ_{j<n} δ(u_j) / 1.5ʲ`, `u_j` the prefixes of the tile. -/
theorem f_formula (c : Bool) (ts : List Bool) :
    ((W c ts).length : ℝ) / (3 / 2) ^ ts.length =
      1 + (1 / 3) * ∑ j ∈ Finset.range ts.length, (d (W c (ts.take j)) : ℝ) / (3 / 2) ^ j := by
  induction ts using List.reverseRecOn with
  | nil => simp [W, Wf]
  | append_singleton ts t ih =>
    have h := two_len_succ c t ts
    have hr : ((W c (ts ++ [t])).length : ℝ) = (3 * (W c ts).length + d (W c ts)) / 2 := by
      have : (2 : ℝ) * (W c (ts ++ [t])).length = 3 * (W c ts).length + d (W c ts) := by
        exact_mod_cast h
      linarith
    have htake : ∀ j ∈ Finset.range ts.length, (ts ++ [t]).take j = ts.take j := by
      intro j hj; rw [List.take_append_of_le_length (by simpa using (Finset.mem_range.mp hj).le)]
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ,
      Finset.sum_congr rfl (fun j hj => by rw [htake j hj]), List.take_append_of_le_length le_rfl,
      List.take_length, mul_add, ← add_assoc, ← ih, hr, pow_succ]
    field_simp

/-- **`C_n` non-decreasing**: `2 · max L_{n+1} ≥ 3 · max L_n`. -/
theorem lmax_mono {n a b : ℕ} (ha : IsLmax n a) (hb : IsLmax (n + 1) b) : 3 * a ≤ 2 * b := by
  obtain ⟨c, ts, hl, he⟩ := ha.2
  rcases n with _ | n
  · rw [length_eq_zero_iff] at hl; subst hl
    have := hb.1 true [false] (by simp)
    cases c <;> simp [W, Wf, E, val] at he this <;> omega
  · obtain ⟨ts0, t, rfl, -⟩ := snoc_of_length hl
    -- choose the last phase so that δ ≥ 0, then extend by one phase
    have key : ∃ t', 0 ≤ d (W c (ts0 ++ [t'])) ∧
        (W c (ts0 ++ [t'])).length = (W c (ts0 ++ [t])).length := by
      rcases le_total 0 (d (W c (ts0 ++ [t]))) with h | h
      · exact ⟨t, h, rfl⟩
      · refine ⟨!t, ?_, (flip_last c t ts0).2⟩
        rw [(flip_last c t ts0).1]; linarith
    obtain ⟨t', hd, hlen⟩ := key
    have h2 := two_len_succ c false (ts0 ++ [t'])
    have hb' := hb.1 c (ts0 ++ [t'] ++ [false]) (by simp at hl ⊢; omega)
    rw [hlen, he] at h2
    have : (3 * a : ℤ) ≤ 2 * b := by
      have : ((W c (ts0 ++ [t'] ++ [false])).length : ℤ) ≤ b := by exact_mod_cast hb'
      linarith
    exact_mod_cast this

/-- **The recursion for `C_{n+1}`** (`n ≥ 1`): `max L_{n+1} = max_t (3 L_t + |δ(u_t)|)/2` over depth-`n` types. -/
theorem lmax_succ (n : ℕ) (b : ℕ) :
    IsLmax (n + 2) b ↔
      (∀ c ts, ts.length = n + 1 → 3 * ((W c ts).length : ℤ) + |d (W c ts)| ≤ 2 * b) ∧
        ∃ c ts, ts.length = n + 1 ∧ 3 * ((W c ts).length : ℤ) + |d (W c ts)| = 2 * b := by
  -- for a depth-(n+1) type, flipping its last phase realizes `|δ|` without changing `L`
  have flip : ∀ c (ts : List Bool), ts.length = n + 1 → ∃ ts', ts'.length = n + 1 ∧
      (W c ts').length = (W c ts).length ∧ d (W c ts') = |d (W c ts)| := by
    intro c ts hl
    obtain ⟨ts0, t, rfl, -⟩ := snoc_of_length hl
    · rcases le_total 0 (d (W c (ts0 ++ [t]))) with h | h
      · exact ⟨ts0 ++ [t], hl, rfl, (abs_of_nonneg h).symm⟩
      · refine ⟨ts0 ++ [!t], by simpa using hl, (flip_last c t ts0).2, ?_⟩
        rw [(flip_last c t ts0).1, abs_of_nonpos h]
  constructor
  · rintro ⟨h1, c, ts, hl, he⟩
    refine ⟨fun c' ts' hl' => ?_, ?_⟩
    · obtain ⟨ts'', hl'', hL, hd⟩ := flip c' ts' hl'
      have := h1 c' (ts'' ++ [false]) (by simp [hl''])
      have h2 := two_len_succ c' false ts''
      rw [hL, hd] at h2
      have : ((W c' (ts'' ++ [false])).length : ℤ) ≤ b := by exact_mod_cast this
      linarith
    · obtain ⟨ts0, t, rfl, hl0⟩ := snoc_of_length hl
      obtain ⟨ts'', hl'', hL, hd⟩ := flip c ts0 hl0
      refine ⟨c, ts'', hl'', ?_⟩
      have h2 := two_len_succ c t ts0
      have h3 := two_len_succ c false ts''
      have hmax := h1 c (ts'' ++ [false]) (by simp [hl''])
      rw [he] at h2
      rw [hL, hd] at h3
      have : ((W c (ts'' ++ [false])).length : ℤ) ≤ b := by exact_mod_cast hmax
      have := le_abs_self (d (W c ts0))
      rw [hL, hd, abs_abs]
      linarith
  · rintro ⟨h1, c, ts, hl, he⟩
    refine ⟨fun c' ts' hl' => ?_, ?_⟩
    · obtain ⟨ts0, t, rfl, hl0⟩ := snoc_of_length hl'
      have h0 := h1 c' ts0 hl0
      have h2 := two_len_succ c' t ts0
      have := le_abs_self (d (W c' ts0))
      have : (2 * ((W c' (ts0 ++ [t])).length : ℤ)) ≤ 2 * b := by linarith
      omega
    · obtain ⟨ts'', hl'', hL, hd⟩ := flip c ts hl
      refine ⟨c, ts'' ++ [false], by simp [hl''], ?_⟩
      have h2 := two_len_succ c false ts''
      rw [hL, hd, he] at h2
      omega

/-! ### §3, the Corollary -/

/-- **Corollary (§3).** Let `0 ≤ ĝ ≤ 0.00008` (the imported bound (N)) and suppose Theorem T,
`2ĝ ≤ F_j/(1.5 − ĝ)ʲ` for every `j`. If `F_j = o(1.49992ʲ)` along some sequence of `j`, then `ĝ = 0`. -/
theorem corollary (F : ℕ → ℝ) (g : ℝ) (hg0 : 0 ≤ g) (hN : g ≤ 8 / 100000)
    (hT : ∀ j, 2 * g ≤ F j / (3 / 2 - g) ^ j)
    (hlim : ∀ ε > 0, ∀ J, ∃ j ≥ J, F j < ε * (149992 / 100000) ^ j) : g = 0 := by
  by_contra hne
  have hg : 0 < g := lt_of_le_of_ne hg0 (Ne.symm hne)
  obtain ⟨j, -, hj⟩ := hlim (2 * g) (by linarith) 0
  have hpos : (0 : ℝ) < (3 / 2 - g) ^ j := pow_pos (by linarith) j
  have h1 := hT j
  rw [le_div_iff₀ hpos] at h1
  have h2 : ((149992 : ℝ) / 100000) ^ j ≤ (3 / 2 - g) ^ j :=
    pow_le_pow_left₀ (by norm_num) (by linarith) j
  nlinarith

/-- **Theorem T, last step.** If the Palm mean of the block length is at least `(1.5 − ĝ)ʲ` and
`μ[2] − μ[1] = E δ / E L` with `|δ| ≤ F_j` pointwise, then `2ĝ ≤ F_j/(1.5 − ĝ)ʲ`. -/
theorem thmT_algebra (g Eδ EL Fj : ℝ) (j : ℕ) (hg : g < 3 / 2) (hEL : (3 / 2 - g) ^ j ≤ EL)
    (hδ : |Eδ| ≤ Fj) (h2g : 2 * g = |Eδ| / EL) : 2 * g ≤ Fj / (3 / 2 - g) ^ j := by
  have hpos : (0 : ℝ) < (3 / 2 - g) ^ j := pow_pos (by linarith) j
  rw [h2g]
  calc |Eδ| / EL ≤ |Eδ| / (3 / 2 - g) ^ j := div_le_div_of_nonneg_left (abs_nonneg _) hpos hEL
    _ ≤ Fj / (3 / 2 - g) ^ j := div_le_div_of_nonneg_right hδ hpos.le

end Kol.TT
