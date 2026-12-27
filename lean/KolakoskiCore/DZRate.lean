import KolakoskiCore.DZColour
import KolakoskiCore.AddressTile
import Mathlib.Analysis.Subadditive

/-!
# dekking-zero-one §10.6: the two growth rates (Theorem 11), first part

* `lp n`, `lm n`: the extreme lengths `ℓ₊(n)`, `ℓ₋(n)` of the `n`-fold expansions of a `2`.
* `lp_mul`, `lm_mul`: `ℓ₊(n+m) ≤ ℓ₊(n)ℓ₊(m)` and `ℓ₋(n)ℓ₋(m) ≤ 5ℓ₋(n+m)`.
* `lamP`, `lamM`: the rates `λ₊`, `λ₋`, with `tendsto_lp`, `tendsto_lm`.
* `rate_bounds`: Theorem 11(b).
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- The lengths of the `n`-fold expansions of a `2`. -/
def Lset (n : ℕ) : Set ℕ := {l | ∃ ts : List Bool, ts.length = n ∧ (W true ts).length = l}

/-- `ℓ₊(n)`. -/
noncomputable def lp (n : ℕ) : ℕ := sSup (Lset n)

/-- `ℓ₋(n)`. -/
noncomputable def lm (n : ℕ) : ℕ := sInf (Lset n)

lemma Lset_ne (n : ℕ) : (Lset n).Nonempty := ⟨_, replicate n true, by simp, rfl⟩

lemma length_E_le (b : Bool) (w : List Bool) : w.length ≤ (E b w).length ∧
    (E b w).length ≤ 2 * w.length := by
  rw [length_E']; have := List.count_le_length (a := true) (l := w); omega

lemma Lset_le {n l : ℕ} (h : l ∈ Lset n) : l ≤ 2 ^ n := by
  obtain ⟨ts, rfl, rfl⟩ := h
  induction ts using reverseRecOn with
  | nil => simp [W]
  | append_singleton ts t ih =>
    rw [W, Wf_snoc, length_append, length_singleton, pow_succ]
    have := (length_E_le t (Wf [true] ts)).2
    rw [W] at ih; omega

lemma Lset_bdd (n : ℕ) : BddAbove (Lset n) := ⟨_, fun _ h => Lset_le h⟩

lemma lp_mem (n : ℕ) : lp n ∈ Lset n := Nat.sSup_mem (Lset_ne n) (Lset_bdd n)
lemma lm_mem (n : ℕ) : lm n ∈ Lset n := Nat.sInf_mem (Lset_ne n)
lemma le_lp (ts : List Bool) : (W true ts).length ≤ lp ts.length := le_csSup (Lset_bdd _) ⟨ts, rfl, rfl⟩
lemma lm_le (ts : List Bool) : lm ts.length ≤ (W true ts).length := Nat.sInf_le ⟨ts, rfl, rfl⟩
lemma lm_le_lp (n : ℕ) : lm n ≤ lp n := Nat.sInf_le (lp_mem n)

lemma lp_zero : lp 0 = 1 := by
  obtain ⟨ts, h1, h2⟩ := lp_mem 0
  rw [← h2, List.length_eq_zero_iff.1 h1]; rfl
lemma lm_zero : lm 0 = 1 := by
  obtain ⟨ts, h1, h2⟩ := lm_mem 0
  rw [← h2, List.length_eq_zero_iff.1 h1]; rfl
lemma len_one {ts : List Bool} (h : ts.length = 1) : (W true ts).length = 2 := by
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 h; cases t <;> rfl
lemma lp_one : lp 1 = 2 := by
  obtain ⟨ts, h1, h2⟩ := lp_mem 1; rw [← h2, len_one h1]
lemma lm_one : lm 1 = 2 := by
  obtain ⟨ts, h1, h2⟩ := lm_mem 1; rw [← h2, len_one h1]

/-- The two expansions with complementary last colours: `|E(W)| + |E(CW)| = 3|W|`. -/
lemma E_pair (a b c : Bool) (w : List Bool) :
    (E a (E b w)).length + (E c (E (!b) w)).length = 3 * (E b w).length := by
  have h : ∀ u : List Bool, (u.map (!·)).count true = u.count false := by
    intro u; induction u with
    | nil => rfl
    | cons x u ih => cases x <;> simp [ih]
  have h2 : ∀ u : List Bool, u.count true + u.count false = u.length := by
    intro u; induction u with
    | nil => rfl
    | cons x u ih => cases x <;> simp <;> omega
  have e : (E (!b) w) = (E b w).map (!·) := by
    induction w generalizing b with
    | nil => rfl
    | cons x w ih => simp only [E, map_append, map_replicate, ih]
  rw [length_E' c, length_E' a, e, length_map, h]
  have := h2 (E b w); omega

lemma three_lp {n : ℕ} (hn : 1 ≤ n) : 3 * lp n ≤ 2 * lp (n + 1) := by
  obtain ⟨ts, h1, h2⟩ := lp_mem n
  obtain ⟨ts, b, rfl⟩ := (List.eq_nil_or_concat' ts).resolve_left (by rintro rfl; simp at h1; omega)
  have e : ∀ b' : Bool, (W true (ts ++ [b'] ++ [true])).length ≤ lp (n + 1) := fun b' => by
    have := le_lp (ts ++ [b'] ++ [true])
    rwa [show (ts ++ [b'] ++ [true]).length = n + 1 by simp at h1 ⊢; omega] at this
  have h3 := e b
  have h4 := e (!b)
  rw [W, Wf_snoc, Wf_snoc] at h3 h4 
  have := E_pair true b true (Wf [true] ts)
  rw [W, Wf_snoc] at h2
  omega

lemma three_lm {n : ℕ} (hn : 1 ≤ n) : 2 * lm (n + 1) ≤ 3 * lm n := by
  obtain ⟨ts, h1, h2⟩ := lm_mem n
  obtain ⟨ts, b, rfl⟩ := (List.eq_nil_or_concat' ts).resolve_left (by rintro rfl; simp at h1; omega)
  have e : ∀ b' : Bool, lm (n + 1) ≤ (W true (ts ++ [b'] ++ [true])).length := fun b' => by
    have := lm_le (ts ++ [b'] ++ [true])
    rwa [show (ts ++ [b'] ++ [true]).length = n + 1 by simp at h1 ⊢; omega] at this
  have h3 := e b
  have h4 := e (!b)
  rw [W, Wf_snoc, Wf_snoc] at h3 h4
  have := E_pair true b true (Wf [true] ts)
  rw [W, Wf_snoc] at h2
  omega

lemma lp_mono : Monotone lp := monotone_nat_of_le_succ fun n => by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [lp_zero, lp_one]; norm_num
  · have := three_lp h; omega

lemma lm_mono : Monotone lm := monotone_nat_of_le_succ fun n => by
  obtain ⟨ts, h1, h2⟩ := lm_mem (n + 1)
  obtain ⟨ts, b, rfl⟩ := (List.eq_nil_or_concat' ts).resolve_left (by rintro rfl; simp at h1)
  rw [W, Wf_snoc] at h2
  have := lm_le ts
  rw [show ts.length = n by simpa using h1, W] at this
  rw [← h2]; exact this.trans (length_E_le _ _).1

lemma one_le_lm (n : ℕ) : 1 ≤ lm n := by rw [← lm_zero]; exact lm_mono (Nat.zero_le n)
lemma one_le_lp (n : ℕ) : 1 ≤ lp n := (one_le_lm n).trans (lm_le_lp n)

/-- An expansion of any letter has length at most `ℓ₊`. -/
lemma W_le (c : Bool) (ts : List Bool) : (W c ts).length ≤ lp ts.length := by
  cases c with
  | true => exact le_lp ts
  | false =>
    rcases W_false ts with ⟨j, -, h⟩ | ⟨j, ts', h1, h2⟩
    · rw [h]; exact one_le_lp _
    · rw [h2]; exact (le_lp ts').trans (lp_mono (by rw [h1]; simp; omega))

lemma Wf_bounds (w : List Bool) (ts : List Bool) :
    w.count true * lm ts.length ≤ (Wf w ts).length ∧
      (Wf w ts).length ≤ w.length * lp ts.length := by
  induction w generalizing ts with
  | nil => rw [Wf_e]; simp
  | cons a w ih =>
    rw [← singleton_append, Wf_append, length_append]
    have h1 := ih (Bf [a] ts)
    rw [show (Bf [a] ts).length = ts.length by simp] at h1
    have h2 := W_le a ts
    have h3 : (if a = true then 1 else 0) * lm ts.length ≤ (W a ts).length := by
      cases a
      · simp
      · simpa using lm_le ts
    rw [W] at h2 h3
    rw [singleton_append, length_cons, count_cons, add_mul, add_mul]
    constructor
    · cases a <;> simp at h3 ⊢ <;> omega
    · omega

lemma Wf_app (w s t : List Bool) : Wf w (s ++ t) = Wf (Wf w s) t := by
  induction s generalizing w with
  | nil => rfl
  | cons a s ih => simp [ih]

lemma lp_mul (n m : ℕ) : lp (n + m) ≤ lp n * lp m := by
  obtain ⟨ts, h1, h2⟩ := lp_mem (n + m)
  have e : W true ts = Wf (W true (ts.take n)) (ts.drop n) := by
    rw [W, W, ← Wf_app, take_append_drop]
  have h3 := (Wf_bounds (W true (ts.take n)) (ts.drop n)).2
  have h4 := le_lp (ts.take n)
  rw [length_drop, h1, show n + m - n = m by omega, ← e, h2] at h3
  rw [length_take, h1, show min n (n + m) = n by omega] at h4
  exact h3.trans (Nat.mul_le_mul_right _ h4)

lemma count_ge {w : List Bool} (h : DB.Smooth w) : w.length ≤ 3 * w.count true + 2 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · omega
    · have h1 := ih (n - 3) (by omega) (DB.smooth_infix ((drop_suffix 3 w).isInfix) h)
        (by rw [length_drop, hn])
      have h2 := two_mem (DB.smooth_infix ((take_prefix 3 w).isInfix) h) (by rw [length_take]; omega)
      have : w.count true = (w.take 3).count true + (w.drop 3).count true := by
        rw [← count_append, take_append_drop]
      omega

lemma lm_mul (n m : ℕ) : lm n * lm m ≤ 5 * lm (n + m) := by
  rcases Nat.lt_or_ge (lm n) 3 with h | h
  · have := lm_mono (show m ≤ n + m by omega)
    calc lm n * lm m ≤ 5 * lm m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · obtain ⟨ts, h1, h2⟩ := lm_mem (n + m)
    have e : W true ts = Wf (W true (ts.take n)) (ts.drop n) := by
      rw [W, W, ← Wf_app, take_append_drop]
    have h3 := (Wf_bounds (W true (ts.take n)) (ts.drop n)).1
    have h4 := lm_le (ts.take n)
    rw [length_drop, h1, show n + m - n = m by omega, ← e, h2] at h3
    rw [length_take, h1, show min n (n + m) = n by omega] at h4
    have h5 := count_ge (smooth_W true (ts.take n))
    have h6 : lm n ≤ 5 * (W true (ts.take n)).count true := by omega
    calc lm n * lm m ≤ 5 * (W true (ts.take n)).count true * lm m := Nat.mul_le_mul_right _ h6
      _ = 5 * ((W true (ts.take n)).count true * lm m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3

/-! ### The rates -/

lemma subP : Submultiplicative fun n => (lp n : ℝ) := fun n m => by
  dsimp only; exact_mod_cast lp_mul n m

lemma subM : Submultiplicative fun n => 5 / (lm n : ℝ) := fun n m => by
  have h1 : (0 : ℝ) < lm n := by exact_mod_cast one_le_lm n
  have h2 : (0 : ℝ) < lm m := by exact_mod_cast one_le_lm m
  have h3 : (0 : ℝ) < lm (n + m) := by exact_mod_cast one_le_lm (n + m)
  have h4 : (lm n * lm m : ℝ) ≤ 5 * lm (n + m) := by exact_mod_cast lm_mul n m
  dsimp only
  rw [div_mul_div_comm, div_le_div_iff₀ h3 (by positivity)]; nlinarith

/-- `λ₊`. -/
noncomputable def lamP : ℝ := subP.lim
/-- `λ₋`. -/
noncomputable def lamM : ℝ := subM.lim⁻¹

theorem tendsto_lp : Tendsto (fun n : ℕ => (lp n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 lamP) :=
  subP.tendsto_lim fun _ => Nat.cast_nonneg _

lemma root_const {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ => a ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have := ((Real.continuous_const_rpow ha.ne').tendsto 0).comp
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa [Function.comp_def] using this

/-- `(71/50)^n ≲ ℓ₋(n)`, `ℓ₊(n) ≲ (79/50)^n`, with any bound `Bnd r` in place of `29/50`. -/
lemma bnd_lims {r : ℝ} (h : Bnd r) (h0 : 0 < r) (h1 : r < 1) :
    (∃ c : ℝ, 0 < c ∧ ∀ n, c * (2 - r) ^ n ≤ lm n) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n, (lp n : ℝ) ≤ C * (1 + r) ^ n := by
  obtain ⟨c, hc, H⟩ := h.tile_ge h1
  obtain ⟨C, hC, H'⟩ := h.tile_le h0
  refine ⟨⟨c, hc, fun n => ?_⟩, C, hC, fun n => ?_⟩
  · obtain ⟨ts, e1, e2⟩ := lm_mem n
    rw [← e2, ← e1]; exact H ts
  · obtain ⟨ts, e1, e2⟩ := lp_mem n
    rw [← e2, ← e1]; exact H' true ts

lemma root_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (a * b ^ n) ^ (n : ℝ)⁻¹) atTop (𝓝 b) := by
  have := (root_const ha).mul_const b
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.mul_rpow ha.le (by positivity), Real.pow_rpow_inv_natCast hb.le (by omega)]

lemma subM_lim : 1 / (79 / 50 : ℝ) ≤ subM.lim ∧ Tendsto (fun n : ℕ => (lm n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 lamM) := by
  have h := subM.tendsto_lim fun n => by positivity
  have hpos : ∀ n, (0 : ℝ) < lm n := fun n => by exact_mod_cast one_le_lm n
  obtain ⟨-, C, hC, H⟩ := bnd_lims fr_29 (by norm_num) (by norm_num)
  norm_num at H
  have h1 : 1 / (79 / 50 : ℝ) ≤ subM.lim := by
    refine le_of_tendsto_of_tendsto (root_pow (a := 5 / C) (b := 1 / (79 / 50)) (by positivity)
      (by norm_num)) h (Eventually.of_forall fun n => ?_)
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (hpos n)
      ((Nat.cast_le.2 (lm_le_lp n)).trans (H n))
  refine ⟨h1, ?_⟩
  have h2 := (root_const (show (0 : ℝ) < 5 by norm_num)).mul (h.inv₀ (by
    have : (0 : ℝ) < 1 / (79 / 50) := by norm_num
    linarith))
  rw [one_mul] at h2
  refine h2.congr fun n => ?_
  rw [Real.div_rpow (by norm_num) (hpos n).le, inv_div, mul_div_cancel₀]
  positivity

theorem tendsto_lm : Tendsto (fun n : ℕ => (lm n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 lamM) := subM_lim.2

/-- **Theorem 11(b)**, with any balance input `Bnd r` (Input (9.0) is `r = 0.50008`). -/
theorem rate_bounds_of {r : ℝ} (h : Bnd r) (h0 : 0 < r) (h1 : r < 1) :
    2 - r ≤ lamM ∧ lamM ≤ 3 / 2 ∧ 3 / 2 ≤ lamP ∧ lamP ≤ 1 + r := by
  obtain ⟨⟨c, hc, H⟩, C, hC, H'⟩ := bnd_lims h h0 h1
  have hpos : ∀ n, (0 : ℝ) < lm n := fun n => by exact_mod_cast one_le_lm n
  have h3 : ∀ n, (lm (n + 1) : ℝ) ≤ 2 * (3 / 2) ^ n ∧ 2 * (3 / 2) ^ n ≤ (lp (n + 1) : ℝ) := by
    intro n
    induction n with
    | zero => rw [zero_add, lp_one, lm_one]; norm_num
    | succ n ih =>
      have a1 : (2 * lm (n + 1 + 1) : ℝ) ≤ 3 * lm (n + 1) := by exact_mod_cast three_lm (n := n + 1) (by omega)
      have a2 : (3 * lp (n + 1) : ℝ) ≤ 2 * lp (n + 1 + 1) := by exact_mod_cast three_lp (n := n + 1) (by omega)
      rw [pow_succ]; constructor <;> linarith [ih.1, ih.2]
  have h4 : ∀ n, 1 ≤ n → (lm n : ℝ) ≤ 4 / 3 * (3 / 2) ^ n ∧ 4 / 3 * (3 / 2) ^ n ≤ (lp n : ℝ) := by
    intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := h3 n
    rw [pow_succ]; constructor <;> linarith [this.1, this.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto (root_pow hc (by linarith)) tendsto_lm (Eventually.of_forall
      fun n => Real.rpow_le_rpow (by have : 0 < 2 - r := by linarith
                                     positivity) (H n) (by positivity))
  · refine le_of_tendsto_of_tendsto tendsto_lm (root_pow (a := 4 / 3) (by norm_num) (by norm_num)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_le_rpow (hpos n).le (h4 n hn).1 (by positivity)
  · refine le_of_tendsto_of_tendsto (root_pow (a := 4 / 3) (by norm_num) (by norm_num)) tendsto_lp ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_le_rpow (by positivity) (h4 n hn).2 (by positivity)
  · exact le_of_tendsto_of_tendsto tendsto_lp (root_pow hC (by linarith)) (Eventually.of_forall
      fun n => Real.rpow_le_rpow (by positivity) (H' n) (by positivity))

/-- **Theorem 11(b).** -/
theorem rate_bounds : 71 / 50 ≤ lamM ∧ lamM ≤ 3 / 2 ∧ 3 / 2 ≤ lamP ∧ lamP ≤ 79 / 50 := by
  have := rate_bounds_of fr_29 (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- `λ₊ⁿ ≤ ℓ₊(n)`. -/
lemma lamP_pow_le (n : ℕ) : lamP ^ n ≤ lp n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lp_zero]; simp
  have h := subP.lim_le_rpow (fun _ => Nat.cast_nonneg _) hn.ne'
  have h0 : 0 ≤ lamP := by have := rate_bounds.2.2.1; linarith
  have := pow_le_pow_left₀ h0 h n
  rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne'] at this

/-- `ℓ₋(n) ≤ 5 λ₋ⁿ`. -/
lemma le_lamM_pow (n : ℕ) : (lm n : ℝ) ≤ 5 * lamM ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lm_zero]; norm_num
  have hpos : (0 : ℝ) < lm n := by exact_mod_cast one_le_lm n
  have h := subM.lim_le_rpow (fun _ => by positivity) hn.ne'
  have h0 : 0 < subM.lim := lt_of_lt_of_le (by norm_num) subM_lim.1
  have := pow_le_pow_left₀ h0.le h n
  rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne', le_div_iff₀ hpos] at this
  rw [lamM, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith

lemma ev_lp {l : ℝ} (hl : lamP < l) : ∀ᶠ n : ℕ in atTop, (lp n : ℝ) ≤ l ^ n := by
  filter_upwards [tendsto_lp.eventually_lt_const hl, eventually_ge_atTop 1] with n h hn
  have := pow_le_pow_left₀ (by positivity) h.le n
  rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at this

lemma ev_lm {l : ℝ} (h0 : 0 ≤ l) (hl : l < lamM) : ∀ᶠ n : ℕ in atTop, l ^ n ≤ (lm n : ℝ) := by
  filter_upwards [tendsto_lm.eventually_const_lt hl, eventually_ge_atTop 1] with n h hn
  have := pow_le_pow_left₀ h0 h.le n
  rwa [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at this

end Ray
end DZ
end Kol
