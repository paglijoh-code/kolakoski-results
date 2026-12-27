import Mathlib

/-!
# Entropy bound for ancestor histories (published note `entropy/entropy-bound`)

Theorem 1 combines a computer-assisted finite lemma (4a)/(4b), a Hölder step, a backward induction,
two imported inputs (A: density, B: tile growth) and the conversion to the sample from `K`.
This file verifies:

* the **Hölder step** (5) `holder_step` and its refinement `sum_cube_le`;
* the **backward induction** of §4.2 for arbitrary adaptive predictions, on an abstract tree whose
  children carry labels: `G_le` (`G_m ≤ R^{m/3} V^{1/3}` from (4b) taken as a hypothesis) and
  `path_sum_le` (5');
* the **conversions** of §4.3: `moment_identity` (proof of (1)), `mass_le` (2), `markov` and
  `prod_ge_of_log` (3), `subpop`, `subpop_entropy` (subpopulations);
* the **Input A consequence** `iter_J_le`, `input_A_uniform`, and the **exponent identity**
  `exponent_identity` used in (6);
* the **constants**: `E_main_bounds` (`9.873 < E < 9.874`), `E_unweighted_bounds`,
  `ceiling_bounds`, `crude_bounds`, `replace_3280`, `witness_arith`.

The kernel decides the large natural-number comparisons by `decide +kernel` (no `native_decide`).
-/

open Real Finset

namespace Kol.EB

set_option maxRecDepth 100000


/-- The exponent `E(a,b,R) = 27 log₂(a²/b) − ½ log₂ R` of Theorem 1. -/
noncomputable def E (a b R : ℝ) : ℝ := 27 * logb 2 (a ^ 2 / b) - logb 2 R / 2

/-- `p/(2q) < E` from `2^p R^q < y^{54q}`, `y ≤ a²/b`. -/
lemma lt_E {a b R y : ℝ} {p q : ℕ} (hq : 0 < q) (hy : 0 < y) (hya : y ≤ a ^ 2 / b) (hR : 0 < R)
    (h : (2 : ℝ) ^ p * R ^ q < y ^ (54 * q)) : (p : ℝ) / (2 * q) < E a b R := by
  have hx : 0 < a ^ 2 / b := lt_of_lt_of_le hy hya
  have h2 : (2 : ℝ) ^ p < (a ^ 2 / b) ^ (54 * q) / R ^ q := by
    rw [lt_div_iff₀ (pow_pos hR q)]
    exact lt_of_lt_of_le h (pow_le_pow_left₀ hy.le hya _)
  have h3 : (p : ℝ) < logb 2 ((a ^ 2 / b) ^ (54 * q) / R ^ q) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]; exact h2
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow] at h3
  rw [div_lt_iff₀ (by positivity), E]
  push_cast at h3; nlinarith

/-- `E < p/(2q)` from `z^{54q} < 2^p R^q`, `a²/b ≤ z`. -/
lemma E_lt {a b R z : ℝ} {p q : ℕ} (hq : 0 < q) (hx : 0 < a ^ 2 / b) (hxz : a ^ 2 / b ≤ z)
    (hR : 0 < R) (h : z ^ (54 * q) < (2 : ℝ) ^ p * R ^ q) : E a b R < (p : ℝ) / (2 * q) := by
  have h2 : (a ^ 2 / b) ^ (54 * q) / R ^ q < 2 ^ p := by
    rw [div_lt_iff₀ (pow_pos hR q)]
    exact lt_of_le_of_lt (pow_le_pow_left₀ hx.le hxz _) h
  have h3 : logb 2 ((a ^ 2 / b) ^ (54 * q) / R ^ q) < p := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast]; exact h2
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow] at h3
  rw [lt_div_iff₀ (by positivity), E]
  push_cast at h3; nlinarith

/-- `p/q < c·log₂ z` from `2^p < z^(c q)`. -/
lemma lt_mul_logb {z : ℝ} {c p q : ℕ} (hq : 0 < q) (hz : 0 < z) (h : (2 : ℝ) ^ p < z ^ (c * q)) :
    (p : ℝ) / q < c * logb 2 z := by
  have h3 : (p : ℝ) < logb 2 (z ^ (c * q)) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]; exact h
  rw [Real.logb_pow] at h3; push_cast at h3
  rw [div_lt_iff₀ (by positivity)]; linarith

lemma mul_logb_lt {z : ℝ} {c p q : ℕ} (hq : 0 < q) (hz : 0 < z) (h : z ^ (c * q) < (2 : ℝ) ^ p) :
    c * logb 2 z < (p : ℝ) / q := by
  have h3 : logb 2 (z ^ (c * q)) < p := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast]; exact h
  rw [Real.logb_pow] at h3; push_cast at h3
  rw [lt_div_iff₀ (by positivity)]; linarith

/-- Natural-number forms of the four comparison lemmas (the kernel decides the `ℕ` inequality). -/
lemma lt_E_nat {a b : ℝ} {R yn yd p q : ℕ} (hq : 0 < q) (hyn : 0 < yn) (hyd : 0 < yd)
    (hya : (yn : ℝ) / yd ≤ a ^ 2 / b) (hR : 0 < R) (h : 2 ^ p * R ^ q * yd ^ (54 * q) < yn ^ (54 * q)) :
    (p : ℝ) / (2 * q) < E a b R := by
  refine lt_E hq (by positivity) hya (by exact_mod_cast hR) ?_
  rw [div_pow, lt_div_iff₀ (by positivity)]; exact_mod_cast h

lemma E_lt_nat {a b : ℝ} {R zn zd p q : ℕ} (hq : 0 < q) (hzd : 0 < zd) (hx : 0 < a ^ 2 / b)
    (hxz : a ^ 2 / b ≤ (zn : ℝ) / zd) (hR : 0 < R) (h : zn ^ (54 * q) < 2 ^ p * R ^ q * zd ^ (54 * q)) :
    E a b R < (p : ℝ) / (2 * q) := by
  refine E_lt hq hx hxz (by exact_mod_cast hR) ?_
  rw [div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast h

lemma lt_mul_logb_nat {zn zd c p q : ℕ} (hq : 0 < q) (hzn : 0 < zn) (hzd : 0 < zd)
    (h : 2 ^ p * zd ^ (c * q) < zn ^ (c * q)) : (p : ℝ) / q < c * logb 2 ((zn : ℝ) / zd) := by
  refine lt_mul_logb hq (by positivity) ?_
  rw [div_pow, lt_div_iff₀ (by positivity)]; exact_mod_cast h

lemma mul_logb_lt_nat {zn zd c p q : ℕ} (hq : 0 < q) (hzn : 0 < zn) (hzd : 0 < zd)
    (h : zn ^ (c * q) < 2 ^ p * zd ^ (c * q)) : c * logb 2 ((zn : ℝ) / zd) < (p : ℝ) / q := by
  refine mul_logb_lt hq (by positivity) ?_
  rw [div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast h

/-- `E(1.49997, 1.50008, 3650) ∈ (9.873, 9.874)` (the note: `9.87351…`, used as `> 9.87`). -/
theorem E_main_bounds : (9873 : ℝ) / 1000 < E 1.49997 1.50008 3650 ∧
    E 1.49997 1.50008 3650 < 9874 / 1000 := by
  constructor
  · have := lt_E_nat (a := 1.49997) (b := 1.50008) (R := 3650) (yn := 29997) (yd := 20000)
      (p := 9873) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    norm_num at this ⊢; exact this
  · have := E_lt_nat (a := 1.49997) (b := 1.50008) (R := 3650) (zn := 1499861) (zd := 1000000)
      (p := 9874) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    norm_num at this ⊢; exact this

/-- The unweighted exponent `E(1.49997, 1.50008, 5926) ∈ (9.523, 9.524)` (the note: `9.5239…`). -/
theorem E_unweighted_bounds : (9523 : ℝ) / 1000 < E 1.49997 1.50008 5926 ∧
    E 1.49997 1.50008 5926 < 9524 / 1000 := by
  constructor
  · have := lt_E_nat (a := 1.49997) (b := 1.50008) (R := 5926) (yn := 29997) (yd := 20000)
      (p := 9523) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    norm_num at this ⊢; exact this
  · have := E_lt_nat (a := 1.49997) (b := 1.50008) (R := 5926) (zn := 1499861) (zd := 1000000)
      (p := 9524) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
    norm_num at this ⊢; exact this

/-- **Remark 1, the ceiling.** `18 log₂(3/2) ∈ (10.529, 10.53)`. -/
theorem ceiling_bounds : (10529 : ℝ) / 1000 < 18 * logb 2 (3 / 2) ∧
    18 * logb 2 (3 / 2) < 1053 / 100 := by
  constructor
  · have := lt_mul_logb_nat (zn := 3) (zd := 2) (c := 18) (p := 10529) (q := 1000) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
    norm_num at this ⊢; exact this
  · have := mul_logb_lt_nat (zn := 3) (zd := 2) (c := 18) (p := 1053) (q := 100) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
    norm_num at this ⊢; exact this

/-- **Remark 3.** The cruder threshold `18 log₂(1.499975) − 2 ∈ (8.5288, 8.529)` (the note: `8.5289`). -/
theorem crude_bounds : (85288 : ℝ) / 10000 < 18 * logb 2 1.499975 - 2 ∧
    18 * logb 2 1.499975 - 2 < 8529 / 1000 := by
  have e : (1.499975 : ℝ) = ((59999 : ℕ) : ℝ) / ((40000 : ℕ) : ℝ) := by norm_num
  rw [e]
  constructor
  · have := lt_mul_logb_nat (zn := 59999) (zd := 40000) (c := 18) (p := 52644) (q := 5000)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at this ⊢; linarith
  · have := mul_logb_lt_nat (zn := 59999) (zd := 40000) (c := 18) (p := 10529) (q := 1000)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at this ⊢; linarith

/-- **Remark (selection effect).** Replacing 3650 by 3280 changes `E` by less than 0.08 bit. -/
theorem replace_3280 : E 1.49997 1.50008 3280 - E 1.49997 1.50008 3650 < 8 / 100 := by
  have h : logb 2 (3650 / 3280) < 16 / 100 := by
    have := mul_logb_lt_nat (zn := 3650) (zd := 3280) (c := 1) (p := 4) (q := 25) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
    norm_num at this ⊢; linarith
  rw [Real.logb_div (by norm_num) (by norm_num)] at h
  simp only [E]; linarith

/-- **Lemma 1, the witness arithmetic.** 1718 single and 526 double labels: 2770 positions and
`Σ m³ = 5926`; and the lower value `16403/5 ≥ 3280`. -/
theorem witness_arith : 1718 + 2 * 526 = 2770 ∧ 1718 * 1 ^ 3 + 526 * 2 ^ 3 = 5926 ∧
    (3280 : ℚ) ≤ 16403 / 5 := by norm_num


/-- **Hölder step (5).** For nonnegative `m, V, q` with `Σ q ≤ 1`:
`Σ_f m(f) q(f)^{2/3} V(f)^{1/3} ≤ (Σ_f m(f)³ V(f))^{1/3}`. -/
theorem holder_step {β : Type*} (s : Finset β) (m V q : β → ℝ) (hm : ∀ f, 0 ≤ m f)
    (hV : ∀ f, 0 ≤ V f) (hq : ∀ f, 0 ≤ q f) (hq1 : ∑ f ∈ s, q f ≤ 1) :
    ∑ f ∈ s, m f * q f ^ (2 / 3 : ℝ) * V f ^ (1 / 3 : ℝ) ≤
      (∑ f ∈ s, m f ^ 3 * V f) ^ (1 / 3 : ℝ) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := by
    rw [Real.holderConjugate_iff]; norm_num
  have h := inner_le_Lp_mul_Lq_of_nonneg s (f := fun f => m f * V f ^ (1 / 3 : ℝ))
    (g := fun f => q f ^ (2 / 3 : ℝ)) hpq (fun f _ => by have := hm f; have := hV f; positivity)
    (fun f _ => by have := hq f; positivity)
  have e1 : ∀ f, (m f * V f ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = m f ^ 3 * V f := fun f => by
    rw [Real.mul_rpow (hm f) (by have := hV f; positivity), ← Real.rpow_mul (hV f)]
    norm_num
  have e2 : ∀ f, (q f ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = q f := fun f => by
    rw [← Real.rpow_mul (hq f)]; norm_num
  simp only [e1, e2] at h
  calc ∑ f ∈ s, m f * q f ^ (2 / 3 : ℝ) * V f ^ (1 / 3 : ℝ)
      = ∑ f ∈ s, m f * V f ^ (1 / 3 : ℝ) * q f ^ (2 / 3 : ℝ) := by
        refine sum_congr rfl fun f _ => by ring
    _ ≤ _ := h
    _ ≤ (∑ f ∈ s, m f ^ 3 * V f) ^ (1 / 3 : ℝ) * 1 := by
        gcongr
        · exact Real.rpow_nonneg (sum_nonneg fun f _ => by have := hm f; have := hV f; positivity) _
        · exact Real.rpow_le_one (sum_nonneg fun f _ => hq f) hq1 (by norm_num)
    _ = _ := mul_one _

/-- **Refinement (convexity).** Splitting a label class lowers the sum of cubes:
`Σ m(f')³ ≤ (Σ m(f'))³` for nonnegative `m`. -/
theorem sum_cube_le {ι : Type*} (s : Finset ι) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∑ i ∈ s, m i ^ 3 ≤ (∑ i ∈ s, m i) ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have h0 : 0 ≤ ∑ i ∈ s, m i := sum_nonneg fun i _ => hm i
    have := hm a
    nlinarith [mul_nonneg this h0, mul_nonneg (mul_nonneg this h0) h0,
      mul_nonneg (mul_nonneg this this) h0]

/-- Regrouping a list sum by labels. -/
lemma list_sum_by_label {α β : Type*} [Fintype β] [DecidableEq β] (lab : α → β) (g : β → ℝ)
    (l : List α) : (l.map fun c => g (lab c)).sum = ∑ f, (l.countP (fun c => lab c = f) : ℝ) * g f := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, decide_eq_true_eq]
    push_cast
    simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    ring

section Tree

variable {α β : Type*} [Fintype β] [DecidableEq β]
  (ch : α → List α) (lab : α → β) (V : β → ℝ) (q : List α → β → ℝ)

/-- The multiplicity `m_e(f)`: the number of (18-step) children of `e` with label `f`. -/
def mult (e : α) (f : β) : ℕ := (ch e).countP fun c => lab c = f

/-- The weighted path sum `G_m`: over paths of `m` segments from `e`, the product of
`q_j(Y_j)^{2/3}` times `V(end)^{1/3}`; the predictions `q hist` may depend on the whole
history `hist` (the exact cuts visited so far). -/
noncomputable def G : ℕ → List α → α → ℝ
  | 0, _, e => V (lab e) ^ (1 / 3 : ℝ)
  | m + 1, hist, e => ((ch e).map fun c => q hist (lab c) ^ (2 / 3 : ℝ) * G m (hist ++ [c]) c).sum

/-- The unweighted path sum of (5'). -/
noncomputable def F : ℕ → List α → α → ℝ
  | 0, _, _ => 1
  | m + 1, hist, e => ((ch e).map fun c => q hist (lab c) ^ (2 / 3 : ℝ) * F m (hist ++ [c]) c).sum

/-- **Backward induction (§4.2).** If the finite lemma (4b) `Σ_f m_e(f)³ V(f) ≤ R·V(e)` holds at
every type, then for any adaptive predictions `G_m(e) ≤ (R^{1/3})^m V(e)^{1/3}`. -/
theorem G_le {R : ℝ} (hR : 0 ≤ R) (hV : ∀ f, 0 ≤ V f) (hq : ∀ h f, 0 ≤ q h f)
    (hq1 : ∀ h, ∑ f, q h f ≤ 1)
    (h4b : ∀ e, ∑ f, (mult ch lab e f : ℝ) ^ 3 * V f ≤ R * V (lab e)) :
    ∀ m hist e, G ch lab V q m hist e ≤ (R ^ (1 / 3 : ℝ)) ^ m * V (lab e) ^ (1 / 3 : ℝ) := by
  intro m
  induction m with
  | zero => intro hist e; simp [G]
  | succ m ih =>
    intro hist e
    have hR3 : 0 ≤ R ^ (1 / 3 : ℝ) := Real.rpow_nonneg hR _
    calc G ch lab V q (m + 1) hist e
        ≤ ((ch e).map fun c => q hist (lab c) ^ (2 / 3 : ℝ) *
            ((R ^ (1 / 3 : ℝ)) ^ m * V (lab c) ^ (1 / 3 : ℝ))).sum := by
          simp only [G]
          apply List.sum_le_sum
          intro c _
          exact mul_le_mul_of_nonneg_left (ih _ c) (Real.rpow_nonneg (hq _ _) _)
      _ = (R ^ (1 / 3 : ℝ)) ^ m * ∑ f, (mult ch lab e f : ℝ) * q hist f ^ (2 / 3 : ℝ) *
            V f ^ (1 / 3 : ℝ) := by
          rw [list_sum_by_label lab (fun f => q hist f ^ (2 / 3 : ℝ) *
            ((R ^ (1 / 3 : ℝ)) ^ m * V f ^ (1 / 3 : ℝ))), mul_sum]
          refine sum_congr rfl fun f _ => ?_
          simp only [mult]; ring
      _ ≤ (R ^ (1 / 3 : ℝ)) ^ m * (∑ f, (mult ch lab e f : ℝ) ^ 3 * V f) ^ (1 / 3 : ℝ) := by
          gcongr
          exact holder_step _ _ _ _ (fun f => Nat.cast_nonneg _) hV (hq hist) (hq1 hist)
      _ ≤ (R ^ (1 / 3 : ℝ)) ^ m * (R * V (lab e)) ^ (1 / 3 : ℝ) := by
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sum_nonneg fun f _ =>
            mul_nonneg (by positivity) (hV f)) (h4b e) (by norm_num)) (pow_nonneg hR3 _)
      _ = (R ^ (1 / 3 : ℝ)) ^ (m + 1) * V (lab e) ^ (1 / 3 : ℝ) := by
          rw [Real.mul_rpow hR (hV _), pow_succ]; ring

omit [Fintype β] [DecidableEq β] in
/-- `F ≤ G` when `V ≥ 1`, so (5'): the path sum is at most `(R^{1/3})^m V(e)^{1/3}`. -/
theorem F_le_G (hV : ∀ f, 1 ≤ V f) (hq : ∀ h f, 0 ≤ q h f) :
    ∀ m hist e, F ch lab q m hist e ≤ G ch lab V q m hist e := by
  intro m
  induction m with
  | zero => intro hist e; simp only [F, G]; exact Real.one_le_rpow (hV _) (by norm_num)
  | succ m ih =>
    intro hist e; simp only [F, G]
    apply List.sum_le_sum; intro c _
    exact mul_le_mul_of_nonneg_left (ih _ c) (Real.rpow_nonneg (hq _ _) _)

theorem path_sum_le {R : ℝ} (hR : 0 ≤ R) (hV : ∀ f, 1 ≤ V f) (hq : ∀ h f, 0 ≤ q h f)
    (hq1 : ∀ h, ∑ f, q h f ≤ 1)
    (h4b : ∀ e, ∑ f, (mult ch lab e f : ℝ) ^ 3 * V f ≤ R * V (lab e)) (m : ℕ) (hist : List α)
    (e : α) : F ch lab q m hist e ≤ (R ^ (1 / 3 : ℝ)) ^ m * V (lab e) ^ (1 / 3 : ℝ) :=
  (F_le_G ch lab V q hV hq m hist e).trans
    (G_le ch lab V q hR (fun f => zero_le_one.trans (hV f)) hq hq1 h4b m hist e)

end Tree



/-- **Proof of (1), the moment identity.** With `q = Q³/Z`, `Z = Σ Q³`:
`Σ_y Q(y) q(y)^{2/3} = Z^{1/3}`. -/
theorem moment_identity {Y : Type*} (s : Finset Y) (Q : Y → ℝ) (hQ : ∀ y, 0 ≤ Q y)
    (hZ : 0 < ∑ y ∈ s, Q y ^ 3) :
    ∑ y ∈ s, Q y * (Q y ^ 3 / ∑ z ∈ s, Q z ^ 3) ^ (2 / 3 : ℝ) =
      (∑ y ∈ s, Q y ^ 3) ^ (1 / 3 : ℝ) := by
  set Z := ∑ z ∈ s, Q z ^ 3
  have e : ∀ y, Q y * (Q y ^ 3 / Z) ^ (2 / 3 : ℝ) = Q y ^ 3 * Z ^ (-(2 / 3 : ℝ)) := fun y => by
    rw [Real.div_rpow (by have := hQ y; positivity) hZ.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (hQ y), Real.rpow_neg hZ.le]
    rcases (hQ y).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [show ((3 : ℕ) : ℝ) * (2 / 3) = 2 by norm_num, show ((3 : ℕ) : ℝ) = 1 + 2 by norm_num,
        Real.rpow_add h, Real.rpow_one]; ring
  simp only [e, ← sum_mul]
  rw [← Real.rpow_one_add' hZ.le (by norm_num)]; norm_num

/-- **(2).** `Q(F) ≤ |F|^{2/3} (Σ Q³)^{1/3}`. -/
theorem mass_le {Y : Type*} (s F : Finset Y) (hF : F ⊆ s) (Q : Y → ℝ) (hQ : ∀ y, 0 ≤ Q y) :
    ∑ y ∈ F, Q y ≤ (F.card : ℝ) ^ (2 / 3 : ℝ) * (∑ y ∈ s, Q y ^ 3) ^ (1 / 3 : ℝ) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by rw [Real.holderConjugate_iff]; norm_num
  have h := inner_le_Lp_mul_Lq_of_nonneg F (f := fun _ => (1 : ℝ)) (g := Q) hpq
    (fun _ _ => zero_le_one) (fun y _ => hQ y)
  simp only [one_mul, Real.one_rpow, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans ?_
  rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sum_nonneg fun y _ => by
    have := hQ y; positivity) ?_ (by norm_num)) (by positivity)
  calc ∑ y ∈ F, Q y ^ (3 : ℝ) = ∑ y ∈ F, Q y ^ 3 := by simp
    _ ≤ ∑ y ∈ s, Q y ^ 3 := sum_le_sum_of_subset_of_nonneg hF fun y _ _ => pow_nonneg (hQ y) 3

/-- **Markov step for (3).** `Q{w ≥ t} ≤ E_Q[w]/t` for `w ≥ 0`, `t > 0`. -/
theorem markov {Y : Type*} (s : Finset Y) (Q w : Y → ℝ) (hQ : ∀ y, 0 ≤ Q y) (hw : ∀ y, 0 ≤ w y)
    {t : ℝ} (ht : 0 < t) [DecidablePred fun y => t ≤ w y] :
    ∑ y ∈ s.filter (fun y => t ≤ w y), Q y ≤ (∑ y ∈ s, Q y * w y) / t := by
  rw [le_div_iff₀ ht, sum_mul]
  calc ∑ y ∈ s.filter (fun y => t ≤ w y), Q y * t
      ≤ ∑ y ∈ s.filter (fun y => t ≤ w y), Q y * w y :=
        sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (mem_filter.mp hy).2 (hQ y)
    _ ≤ ∑ y ∈ s, Q y * w y :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => mul_nonneg (hQ y) (hw y)

/-- **The log step of (3).** If `Σ_j −log₂ q_j ≤ u n` (all `q_j > 0`), then
`∏ q_j^{2/3} ≥ 2^{−(2/3) u n}`. -/
theorem prod_ge_of_log {n : ℕ} (q : Fin n → ℝ) (hq : ∀ j, 0 < q j) {u : ℝ}
    (h : ∑ j, -logb 2 (q j) ≤ u * n) :
    (2 : ℝ) ^ (-(2 / 3) * (u * n)) ≤ (∏ j, q j) ^ (2 / 3 : ℝ) := by
  have hp : 0 < ∏ j, q j := prod_pos fun j _ => hq j
  have hl : logb 2 (∏ j, q j) = ∑ j, logb 2 (q j) :=
    Real.logb_prod _ _ (fun j _ => (hq j).ne')
  have h1 : -(u * n) ≤ logb 2 (∏ j, q j) := by
    simp only [sum_neg_distrib] at h; rw [hl]; linarith
  have h2 : (2 : ℝ) ^ (-(u * n)) ≤ ∏ j, q j := by
    rwa [Real.le_logb_iff_rpow_le (by norm_num) hp] at h1
  calc (2 : ℝ) ^ (-(2 / 3) * (u * n)) = ((2 : ℝ) ^ (-(u * n))) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; ring_nf
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

/-- **Subpopulations.** If `Q' ≤ Q/p` pointwise (`p > 0`), then `Σ Q'³ ≤ p⁻³ Σ Q³`, so the
order-3 entropy `−½ log₂ Σ Q³` drops by at most `(3/2) log₂(1/p)`. -/
theorem subpop {Y : Type*} (s : Finset Y) (Q Q' : Y → ℝ) (hQ' : ∀ y, 0 ≤ Q' y) {p : ℝ}
    (_hp : 0 < p) (hle : ∀ y, Q' y ≤ Q y / p) :
    ∑ y ∈ s, Q' y ^ 3 ≤ (p ^ 3)⁻¹ * ∑ y ∈ s, Q y ^ 3 := by
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  calc Q' y ^ 3 ≤ (Q y / p) ^ 3 := pow_le_pow_left₀ (hQ' y) (hle y) 3
    _ = _ := by rw [div_pow]; ring

theorem subpop_entropy {Y : Type*} (s : Finset Y) (Q Q' : Y → ℝ) (hQ' : ∀ y, 0 ≤ Q' y) {p : ℝ}
    (hp : 0 < p) (hle : ∀ y, Q' y ≤ Q y / p) (hpos : 0 < ∑ y ∈ s, Q' y ^ 3) :
    -logb 2 (∑ y ∈ s, Q y ^ 3) / 2 - 3 / 2 * logb 2 (1 / p) ≤ -logb 2 (∑ y ∈ s, Q' y ^ 3) / 2 := by
  have h := subpop s Q Q' hQ' hp hle
  have hQpos : 0 < ∑ y ∈ s, Q y ^ 3 := by
    have : 0 < (p ^ 3)⁻¹ * ∑ y ∈ s, Q y ^ 3 := lt_of_lt_of_le hpos h
    exact pos_of_mul_pos_right this (by positivity)
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos h
  rw [Real.logb_mul (by positivity) hQpos.ne', Real.logb_inv, Real.logb_pow] at this
  rw [one_div, Real.logb_inv]; push_cast at this; linarith

/-- **Input A, consequence.** If `P(m) ≥ a m − C` for all `m` (`a > 1`, `C ≥ 0`) and `J` is any
parent map with `P(J n) ≤ n`, then `Jʲ(N) ≤ a^{−j} N + C/(a−1)` uniformly in `j`. -/
theorem iter_J_le {P J : ℕ → ℕ} {a C : ℝ} (ha : 1 < a) (hC : 0 ≤ C)
    (hP : ∀ m, a * m - C ≤ P m) (hJ : ∀ n, P (J n) ≤ n) (N : ℕ) :
    ∀ j, (J^[j] N : ℝ) ≤ (a ^ j)⁻¹ * N + C / (a - 1) := by
  have ha0 : 0 < a := by linarith
  have hstep : ∀ n, (J n : ℝ) ≤ (n + C) / a := fun n => by
    rw [le_div_iff₀ ha0]; have := hP (J n); have := hJ n
    have : (P (J n) : ℝ) ≤ n := by exact_mod_cast this
    linarith
  intro j
  induction j with
  | zero => simp; positivity
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine (hstep _).trans ?_
    rw [div_le_iff₀ ha0, pow_succ, mul_inv, add_mul]
    have e1 : (a ^ j)⁻¹ * a⁻¹ * N * a = (a ^ j)⁻¹ * N := by field_simp
    have e2 : C / (a - 1) * a = C / (a - 1) + C := by field_simp; ring
    rw [show (a ^ j)⁻¹ * a⁻¹ * (N : ℝ) * a = (a ^ j)⁻¹ * N from e1, e2]
    linarith

/-- Input A as stated (`P(m)/m ≥ a` eventually) gives `P(m) ≥ a m − C` for all `m`. -/
theorem input_A_uniform {P : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (h : ∀ m ≥ M, a * m ≤ P m) :
    ∃ C, 0 ≤ C ∧ ∀ m, a * m - C ≤ P m := by
  refine ⟨a * M, by positivity, fun m => ?_⟩
  rcases le_or_gt M m with hm | hm
  · have := h m hm; have : (0 : ℝ) ≤ a * M := by positivity
    linarith
  · have : (m : ℝ) ≤ M := by exact_mod_cast hm.le
    have : a * m ≤ a * M := mul_le_mul_of_nonneg_left this ha
    have : (0 : ℝ) ≤ P m := Nat.cast_nonneg _
    linarith

/-- **(6), the exponent.** `(b/a)^{18} · R^{1/3} / a^{18} = 2^{−(2/3) E(a,b,R)}`. -/
theorem exponent_identity {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    (b / a) ^ 18 * R ^ (1 / 3 : ℝ) / a ^ 18 = (2 : ℝ) ^ (-(2 / 3) * E a b R) := by
  have hl : logb 2 ((b / a) ^ 18 * R ^ (1 / 3 : ℝ) / a ^ 18) = -(2 / 3) * E a b R := by
    rw [E, Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity)
      (by positivity), Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hR, Real.logb_pow,
      Real.logb_div hb.ne' ha.ne', Real.logb_div (by positivity) hb.ne', Real.logb_pow]
    push_cast; ring
  rw [← hl, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]


end Kol.EB
