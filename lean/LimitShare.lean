import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic

/-!
# Two conditions on prefix means

`P` is any map with steps between 1 and `b`, and `M P n = P n / n`. If the mean does not fall by a fixed amount from `n`
to `P n` at arbitrarily late `n`, then `M` converges if and only if the ratios along one orbit of `P` converge.
If they do not, every value between their lower and upper limit is nearly the mean on arbitrarily long ranges.
-/

namespace Kol.Ls

open Filter Topology

/-- `P` is a sum of letters between 1 and `b`. -/
structure Steps (P : ℕ → ℕ) (b : ℕ) : Prop where
  zero : P 0 = 0
  lo : ∀ n, P n + 1 ≤ P (n + 1)
  hi : ∀ n, P (n + 1) ≤ P n + b

/-- The mean of the first `n` letters. -/
noncomputable def M (P : ℕ → ℕ) (n : ℕ) : ℝ := (P n : ℝ) / n

/-- The mean does not fall by a fixed amount from `n` to `P n` at arbitrarily late `n`. -/
def ND (P : ℕ → ℕ) : Prop := limsup (fun n => M P n - M P (P n)) atTop ≤ 0

/-- The mean does not rise by a fixed amount from `n` to `P n` at arbitrarily late `n`. -/
def NR (P : ℕ → ℕ) : Prop := limsup (fun n => M P (P n) - M P n) atTop ≤ 0

variable {P : ℕ → ℕ} {b s : ℕ}

namespace Steps

lemma strictMono (S : Steps P b) : StrictMono P := strictMono_nat_of_lt_succ S.lo

lemma le_self (S : Steps P b) (n : ℕ) : n ≤ P n := S.strictMono.le_apply

lemma add_le (S : Steps P b) (m d : ℕ) : P (m + d) ≤ P m + b * d := by
  induction d with
  | zero => simp
  | succ d ih => have := S.hi (m + d); rw [← add_assoc, Nat.mul_succ]; omega

lemma le_mul (S : Steps P b) (n : ℕ) : P n ≤ b * n := by
  have := S.add_le 0 n; rwa [zero_add, S.zero, zero_add] at this

lemma iter_succ (S : Steps P b) (h x : ℕ) : P^[h] (x + 1) ≤ P^[h] x + b ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc P (P^[h] (x + 1)) ≤ P (P^[h] x + b ^ h) := S.strictMono.monotone ih
      _ ≤ P (P^[h] x) + b * b ^ h := S.add_le _ _
      _ = _ := by rw [pow_succ']

lemma iter_zero (S : Steps P b) (h : ℕ) : P^[h] 0 = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, S.zero]

lemma one_le_M (S : Steps P b) {n : ℕ} (hn : 0 < n) : 1 ≤ M P n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [M, le_div_iff₀ this, one_mul]
  exact_mod_cast S.le_self n

lemma M_le (S : Steps P b) (n : ℕ) : M P n ≤ b :=
  div_le_of_le_mul₀ (by positivity) (by positivity) (by exact_mod_cast S.le_mul n)

lemma M_nonneg (n : ℕ) : 0 ≤ M P n := by unfold M; positivity

lemma M_mul {n : ℕ} (hn : 0 < n) : (P n : ℝ) = M P n * n := by
  rw [M, div_mul_cancel₀]; exact_mod_cast hn.ne'

/-- The mean at two near places. -/
lemma M_near (S : Steps P b) {y N c : ℕ} (hy : 0 < y) (h1 : y ≤ N) (h2 : N ≤ y + c) :
    |M P N - M P y| ≤ (b * c : ℕ) / (y : ℝ) := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hN' : (0 : ℝ) < N := by exact_mod_cast hy.trans_le h1
  have a1 : (P y : ℝ) ≤ P N := by exact_mod_cast S.strictMono.monotone h1
  have a2 : (P N : ℝ) ≤ P y + (b * c : ℕ) := by
    have := (S.strictMono.monotone h2).trans (S.add_le y c)
    exact_mod_cast this
  have a3 : (y : ℝ) ≤ N := by exact_mod_cast h1
  have a4 : (N : ℝ) ≤ y + c := by exact_mod_cast h2
  have a5 : (P y : ℝ) ≤ b * y := by exact_mod_cast S.le_mul y
  have a6 : (0 : ℝ) ≤ P y := by positivity
  push_cast at a2 ⊢
  rw [abs_le, M, M]
  constructor
  · rw [← sub_nonneg]
    have : (P N : ℝ) / N - P y / y - -(b * c / y) = ((P N - P y) * y + (b * c * N - P y * (N - y))) / (N * y) := by
      field_simp; ring
    rw [this]
    have h3 : (P y : ℝ) * (N - y) ≤ b * y * c := mul_le_mul a5 (by linarith) (by linarith) (by positivity)
    have h4 : (b : ℝ) * c * y ≤ b * c * N := mul_le_mul_of_nonneg_left a3 (by positivity)
    have h5 : (0 : ℝ) ≤ (P N - P y) * y := mul_nonneg (by linarith) hy'.le
    exact div_nonneg (by linarith) (by positivity)
  · have h3 : (P N : ℝ) / N ≤ P N / y := div_le_div_of_nonneg_left (by positivity) hy' a3
    have h4 : (P N : ℝ) / y ≤ (P y + b * c) / y := div_le_div_of_nonneg_right a2 hy'.le
    rw [add_div] at h4
    linarith

lemma iter_pos (S : Steps P b) {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < P^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans_le (S.le_self _)

lemma grow_ge (S : Steps P b) {x h : ℕ} {c : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (H : ∀ i < h, c ≤ M P (P^[i] x)) :
    c ^ h * x ≤ (P^[h] x : ℕ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', M_mul (S.iter_pos hx h), pow_succ', mul_assoc]
    exact mul_le_mul (H h (by omega)) (ih fun i hi => H i (by omega)) (by positivity) (M_nonneg _)

lemma grow_le (S : Steps P b) {x h : ℕ} {c : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (H : ∀ i < h, M P (P^[i] x) ≤ c) :
    ((P^[h] x : ℕ) : ℝ) ≤ c ^ h * x := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', M_mul (S.iter_pos hx h), pow_succ', mul_assoc]
    exact mul_le_mul (H h (by omega)) (ih fun i hi => H i (by omega)) (by positivity) hc

lemma orb_strictMono (S : Steps P b) (hs : s < P s) : StrictMono fun j => P^[j] s := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [Function.iterate_succ_apply]
  exact S.strictMono.iterate j hs

lemma locate (S : Steps P b) (hs : s < P s) {z : ℕ} (hz : s ≤ z) : ∃ j, P^[j] s ≤ z ∧ z < P^[j + 1] s := by
  have hex : ∃ j, z < P^[j] s := ⟨z + 1, Nat.lt_of_succ_le (S.orb_strictMono hs).le_apply⟩
  have h0 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex; rw [h] at this; exact absurd this (not_lt.2 hz)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact ⟨j, not_lt.1 (Nat.find_min hex (by omega)), by have := Nat.find_spec hex; rwa [hj] at this⟩

end Steps

open Steps

lemma pow_beats {a c : ℝ} (ha : 0 < a) (hac : a < c) (C : ℝ) : ∀ᶠ h : ℕ in atTop, C * a ^ h < c ^ h := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha).2 hac)).eventually_gt_atTop C] with h hh
  rwa [div_pow, lt_div_iff₀ (pow_pos ha h)] at hh

lemma chain {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (H : ∀ t < n, a t - a (t + 1) ≤ δ) {i m : ℕ} (him : i ≤ m)
    (hm : m ≤ n) : a i - a m ≤ n * δ := by
  have key : ∀ d, i + d ≤ n → a i - a (i + d) ≤ d * δ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := H (i + d) (by omega)
      push_cast
      rw [← add_assoc]; linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le him
  refine (key d hm).trans (mul_le_mul_of_nonneg_right ?_ hδ)
  exact_mod_cast (show d ≤ n by omega)

/-- If the ratios along a stretch of the orbit are near `β`, so are the means at all places well inside the stretch. -/
theorem window (S : Steps P b) (hs : s < P s) {β ε : ℝ} (hε : 0 < ε) (hβ : ε < β) :
    ∃ (h : ℕ) (δ : ℝ) (N₀ : ℕ), 0 < δ ∧ δ ≤ ε ∧ ∀ i L, N₀ ≤ P^[i] s →
      ((∀ n ≥ P^[i] s, M P n - M P (P n) ≤ δ) ∨ (∀ n ≥ P^[i] s, M P (P n) - M P n ≤ δ)) →
      (∀ j, i ≤ j → j ≤ i + L → |M P (P^[j] s) - β| ≤ δ) →
      ∀ N, P^[i + h] s ≤ N → N < P^[i + L - h] s → |M P N - β| ≤ ε := by
  obtain ⟨h, h1, h2, h3⟩ := ((pow_beats (a := β + ε / 4) (c := β + ε / 2) (by linarith) (by linarith) (β + ε / 4)).and
    ((pow_beats (a := β - ε / 2) (c := β - ε / 4) (by linarith) (by linarith) (β - ε / 4)).and
      (eventually_ge_atTop 1))).exists
  have hh : (0 : ℝ) < h := by exact_mod_cast h3
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast h3
  obtain ⟨N₀, hN⟩ := exists_nat_gt ((b * b ^ h : ℕ) / (ε / 4))
  have hδ4 : ε / (4 * h) ≤ ε / 4 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have hδh : (h : ℝ) * (ε / (4 * h)) = ε / 4 := by field_simp
  refine ⟨h, ε / (4 * h), N₀ + 1, by positivity, by linarith, ?_⟩
  generalize ε / (4 * h) = δ at hδ4 hδh
  intro i L hi hmono hL N hN1 hN2
  have hδ : 0 ≤ δ := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg hh (not_le.1 hneg)
    linarith
  have om := S.orb_strictMono hs
  have orb_add : ∀ j t, P^[t] (P^[j] s) = P^[j + t] s := fun j t => by
    rw [add_comm, Function.iterate_add_apply]
  have hspos : ∀ j, i ≤ j → 0 < P^[j] s := fun j hj => by
    have := om.monotone hj; omega
  -- all means of an orbit cannot be high
  have up : ∀ z j, i ≤ j → j + h ≤ i + L → P^[j] s ≤ z → z < P^[j + 1] s →
      ¬ ∀ t < h, β + ε / 2 ≤ M P (P^[t] z) := by
    intro z j hj1 hj2 hz1 hz2 H
    have hp := hspos j hj1
    have a1 := S.grow_ge (by linarith) (hp.trans_le hz1) H
    have a2 : P^[h] z ≤ P^[h + 1] (P^[j] s) := by
      rw [orb_add, show j + (h + 1) = j + 1 + h by ring, ← orb_add]
      exact (S.strictMono.iterate h).monotone hz2.le
    have a3 := S.grow_le (x := P^[j] s) (h := h + 1) (c := β + ε / 4) (by linarith) hp fun t ht => by
      rw [orb_add]
      have := (abs_le.1 (hL (j + t) (by omega) (by omega))).2
      linarith
    have a4 : ((P^[h] z : ℕ) : ℝ) ≤ (P^[h + 1] (P^[j] s) : ℕ) := by exact_mod_cast a2
    have a5 : (β + ε / 2) ^ h * (P^[j] s : ℕ) ≤ (β + ε / 2) ^ h * z :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hz1) (pow_nonneg (by linarith) h)
    have hp' : (0 : ℝ) < (P^[j] s : ℕ) := by exact_mod_cast hp
    have a6 := mul_lt_mul_of_pos_right h1 hp'
    rw [pow_succ'] at a3
    linarith
  have down : ∀ z j, i ≤ j → j + h ≤ i + L → P^[j] s ≤ z → z < P^[j + 1] s →
      ¬ ∀ t < h, M P (P^[t] z) ≤ β - ε / 2 := by
    intro z j hj1 hj2 hz1 hz2 H
    have hp := hspos j hj1
    have hp1 := hspos (j + 1) (by omega)
    have a1 := S.grow_le (by linarith) (hp.trans_le hz1) H
    obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
    have a2 : P^[g] (P^[j + 1] s) ≤ P^[g + 1] z := by
      rw [orb_add, show j + 1 + g = j + (g + 1) by ring, ← orb_add]
      exact (S.strictMono.iterate _).monotone hz1
    have a3 := S.grow_ge (x := P^[j + 1] s) (h := g) (c := β - ε / 4) (by linarith) hp1 fun t ht => by
      rw [orb_add]
      have := (abs_le.1 (hL (j + 1 + t) (by omega) (by omega))).1
      linarith
    have a4 : ((P^[g] (P^[j + 1] s) : ℕ) : ℝ) ≤ (P^[g + 1] z : ℕ) := by exact_mod_cast a2
    have a5 : (β - ε / 2) ^ (g + 1) * (z : ℝ) ≤ (β - ε / 2) ^ (g + 1) * (P^[j + 1] s : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hz2.le) (pow_nonneg (by linarith) _)
    have hp' : (0 : ℝ) < (P^[j + 1] s : ℕ) := by exact_mod_cast hp1
    rw [pow_succ' (β - ε / 4)] at h2
    have h2' := lt_of_mul_lt_mul_left h2 (by linarith)
    have a6 := mul_lt_mul_of_pos_right h2' hp'
    linarith
  -- the place itself
  have hiN : P^[i] s ≤ N := (om.monotone (Nat.le_add_right i h)).trans hN1
  obtain ⟨j, hj1, hj2⟩ := S.locate hs ((om.monotone (Nat.zero_le i)).trans hiN)
  have hji : i ≤ j := by
    by_contra hlt
    have := om.monotone (show j + 1 ≤ i by omega)
    omega
  have hjL : j < i + L - h := om.lt_iff_lt.1 (hj1.trans_lt hN2)
  -- a place `h` levels below
  obtain ⟨x, hx1, hx2⟩ : ∃ x, P^[h] x ≤ N ∧ N < P^[h] (x + 1) := by
    have hex : ∃ x, N < P^[h] x := ⟨N + 1, Nat.lt_of_succ_le (S.strictMono.iterate h).le_apply⟩
    have h0 : Nat.find hex ≠ 0 := fun h' => by
      have := Nat.find_spec hex; rw [h', S.iter_zero] at this; omega
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact ⟨x, not_lt.1 (Nat.find_min hex (by omega)), by have := Nat.find_spec hex; rwa [hx] at this⟩
  have hix : P^[i] s ≤ x := by
    rw [← orb_add] at hN1
    exact Nat.lt_succ_iff.1 ((S.strictMono.iterate h).lt_iff_lt.1 (hN1.trans_lt hx2))
  obtain ⟨j', hj1', hj2'⟩ := S.locate hs ((om.monotone (Nat.zero_le i)).trans hix)
  have hji' : i ≤ j' := by
    by_contra hlt
    have := om.monotone (show j' + 1 ≤ i by omega)
    omega
  have hjL' : j' + h < i + L - h := by
    refine om.lt_iff_lt.1 (lt_of_le_of_lt ?_ hN2)
    rw [← orb_add]
    exact ((S.strictMono.iterate h).monotone hj1').trans hx1
  have hxy : x ≤ P^[h] x := (S.strictMono.iterate h).le_apply
  have near : |M P N - M P (P^[h] x)| ≤ ε / 4 := by
    refine (S.M_near (by omega) hx1 (hx2.le.trans (S.iter_succ h x))).trans ?_
    have hy0 : (N₀ : ℝ) ≤ (P^[h] x : ℕ) := by exact_mod_cast (show N₀ ≤ P^[h] x by omega)
    have hyp : (0 : ℝ) < (P^[h] x : ℕ) := by exact_mod_cast (show 0 < P^[h] x by omega)
    rw [div_lt_iff₀ (by positivity)] at hN
    rw [div_le_iff₀ hyp]
    nlinarith
  have near' := abs_le.1 near
  have big : ∀ z, P^[i] s ≤ z → ∀ t, P^[i] s ≤ P^[t] z := fun z hz t => hz.trans (S.strictMono.iterate t).le_apply
  rw [abs_le]
  rcases hmono with H | H
  · have c := fun z (hz : P^[i] s ≤ z) => fun t m (htm : t ≤ m) (hm : m ≤ h) =>
      chain (a := fun t => M P (P^[t] z)) hδ (n := h) (fun t _ => by
        simp only [Function.iterate_succ_apply']; exact H _ (big z hz t)) htm hm
    constructor
    · by_contra hlt
      refine down x j' hji' (by omega) hj1' hj2' fun t ht => ?_
      have := c x hix t h ht.le le_rfl
      linarith
    · by_contra hlt
      refine up N j hji (by omega) hj1 hj2 fun t ht => ?_
      have := c N hiN 0 t (Nat.zero_le _) ht.le
      simp only [Function.iterate_zero, id] at this; linarith
  · have c := fun z (hz : P^[i] s ≤ z) => fun t m (htm : t ≤ m) (hm : m ≤ h) =>
      chain (a := fun t => - M P (P^[t] z)) hδ (n := h) (fun t _ => by
        have := H _ (big z hz t)
        simp only [Function.iterate_succ_apply']; linarith) htm hm
    constructor
    · by_contra hlt
      refine down N j hji (by omega) hj1 hj2 fun t ht => ?_
      have := c N hiN 0 t (Nat.zero_le _) ht.le
      simp only [Function.iterate_zero, id] at this; linarith
    · by_contra hlt
      refine up x j' hji' (by omega) hj1' hj2' fun t ht => ?_
      have := c x hix t h ht.le le_rfl
      linarith

end Kol.Ls

#print axioms Kol.Ls.window
