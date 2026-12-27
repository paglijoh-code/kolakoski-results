import KolakoskiCore.EntropyK

/-!
# `entropy/entropy-bound`, Theorem 1

Hypotheses: `DB.ThmA (±1)` (the density-bound search, giving Inputs A and B on `K`), a finite lemma
`FL t V R` (Lemma 1: (4b) with `R = 3650` or (4a) with `R = 5926`) and `x ≤ E(1.49997, 1.50008, R)`,
so `x = 9.87` for (4b) and `x = 9.523` for (4a). `EntropyRun.Main` discharges them.

The sample: `n` observed depths `dep r n j = r + 18 (n − 1 − j)`, `j < n` (deepest first), which are
the depths in `[k, 2k)` of a residue class mod 18 (`depths_eq`). The `j`-th observation of the site
`i` is `ob j (J^[dep r n j] i)`, where `ob j` is any function of the cut that determines its `t`-bit
label: the label itself, more bits, or the whole key.

* `theorem1` : (1), (2), (3) with one constant.
* `entropy_ge` : the order-3 Rényi entropy and the Shannon entropy are `≥ x n − O(1)`.
* `subpopulation`, `histogram` : the two corollaries.
-/

namespace Kol.EK
open Kol Finset Filter Topology SequentialConditional

local notation "J" => BDK.J

/-- The `j`-th observed depth. -/
def dep (r n j : ℕ) : ℕ := r + 18 * (n - 1 - j)

/-- `r` is the smallest depth `≥ k` of the residue class and `n` the number of its depths in
`[k, 2k)`. -/
structure Sample (k r n : ℕ) : Prop where
  h1 : k ≤ r
  h2 : r < k + 18
  h3 : 2 * k ≤ r + 18 * n
  h4 : r + 18 * n < 2 * k + 18

/-- The observed depths are exactly the depths in `[k, 2k)` congruent to `r` mod 18. -/
lemma depths_eq {k r n : ℕ} (h : Sample k r n) :
    (Ico k (2 * k)).filter (fun s => s % 18 = r % 18) = (range n).image (dep r n) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  ext s
  simp only [mem_filter, mem_Ico, mem_image, mem_range, dep]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨n - 1 - (s - r) / 18, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩; omega

/-- Every residue class has such a sample. -/
lemma exists_sample (k a : ℕ) : ∃ r n, Sample k r n ∧ r % 18 = a % 18 := by
  refine ⟨k + (a % 18 + 18 - k % 18) % 18, (2 * k + 17 - (k + (a % 18 + 18 - k % 18) % 18)) / 18, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals omega

section
variable {t : ℕ} {V : ℕ → ℕ} {R : ℕ}
variable {β : Type} [Fintype β] [DecidableEq β]

/-- The observation string of the site `i`. -/
def Y (ob : ℕ → ℕ → β) (r n i : ℕ) : Fin n → β := fun j => ob j (J^[dep r n j] i)

/-- The law of the observation string under a uniform site of the finite set `A`. -/
noncomputable def law (ob : ℕ → ℕ → β) (r n : ℕ) (A : Finset ℕ) (y : Fin n → β) : ℝ :=
  ((A.filter fun i => Y ob r n i = y).card : ℝ) / A.card

lemma law_nonneg (ob : ℕ → ℕ → β) (r n : ℕ) (A : Finset ℕ) (y) : 0 ≤ law ob r n A y := by
  unfold law; positivity

lemma sum_law_mul (ob : ℕ → ℕ → β) (r n : ℕ) (A : Finset ℕ) (g : (Fin n → β) → ℝ) :
    ∑ y, law ob r n A y * g y = (∑ i ∈ A, g (Y ob r n i)) / A.card := by
  rw [← sum_fiberwise A (Y ob r n), sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl (g := fun _ => g y) fun i hi => by rw [(mem_filter.1 hi).2], sum_const,
    nsmul_eq_mul, law]; ring

lemma sum_law (ob : ℕ → ℕ → β) (r n : ℕ) {A : Finset ℕ} (hA : A.Nonempty) :
    ∑ y, law ob r n A y = 1 := by
  have := sum_law_mul ob r n A fun _ => 1
  simp only [mul_one, sum_const, nsmul_eq_mul] at this
  rw [this, div_self (by exact_mod_cast hA.card_pos.ne')]

lemma arith1 {x n E : ℝ} (hE : x ≤ E) (h : 0 ≤ n) :
    -(2 / 3 : ℝ) * E * n ≤ -(2 / 3 : ℝ) * x * n := by nlinarith

lemma arith2 (x n : ℝ) : -(2 / 3 : ℝ) * x * n * ((3 : ℕ) : ℝ) = -(2 * x * n) := by
  push_cast; ring

lemma arith3 (x u n : ℝ) :
    u * n * (2 / 3) + -(2 * x * n) * (1 / 3) = -(2 / 3) * (x - u) * n := by ring

lemma arith4 (x u n : ℝ) :
    -(2 / 3) * (x - u) * n = -(2 / 3 : ℝ) * x * n - -(2 / 3) * (u * n) := by ring

/-- (6) in the order of the note: `q j e f` is the `j`-th prediction, depending on the exact cut `e`
from which the `j`-th segment starts (hence on all earlier cuts and observations). -/
theorem main6' {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂)
    (F : FL t V R) {x : ℝ} (hx : x ≤ EB.E 1.49997 1.50008 R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k N r n : ℕ), 4 ^ k ≤ N → Sample k r n →
      ∀ {β : Type} [Fintype β] [DecidableEq β] (ob : ℕ → ℕ → β),
      (∀ j < n, ∀ c c', ob j c = ob j c' → keyK t c = keyK t c') →
      ∀ q : ℕ → ℕ → β → ℝ, (∀ j < n, ∀ e f, 0 ≤ q j e f) → (∀ j < n, ∀ e, ∑ f, q j e f ≤ 1) →
      (∑ i ∈ range N, ∏ j ∈ range n,
        q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i)) ^ (2 / 3 : ℝ)) / N ≤
        C * (2 : ℝ) ^ (-(2 / 3 : ℝ) * x * n) := by
  obtain ⟨C, hC, Hm⟩ := main6 h₁ h₂ F
  refine ⟨C, hC, ?_⟩
  intro k N r n hN hS β _ _ ob hob q hq hq1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 4 ^ k) hN
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [div_self hN0.ne']; exact hC
  have h := Hm k N r n hN hS.h2 hS.h3 hS.h4 (fun l => ob (n - 1 - l)) (fun l => hob _ (by omega))
    (fun l => q (n - 1 - l)) (fun l => hq _ (by omega)) (fun l => hq1 _ (by omega))
  have e : ∀ i, pathW (fun l => ob (n - 1 - l)) (fun l => q (n - 1 - l)) n (J^[r] i) =
      ∏ j ∈ range n, q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i)) ^ (2 / 3 : ℝ) := by
    intro i
    rw [← prod_range_reflect, pathW, pathG]
    refine prod_congr rfl fun l hl => ?_
    have hl' := mem_range.1 hl
    have e1 : dep r n (n - 1 - l) = 18 * l + r := by unfold dep; omega
    rw [e1, add_comm (18 * l + r) 18, Function.iterate_add_apply (m := 18),
      Function.iterate_add_apply (m := 18 * l)]
  rw [sum_congr rfl fun i _ => (e i).symm]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [← Real.rpow_mul_natCast (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact arith1 hx this

lemma seqCond_congr (R : (Fin n → β) → ℝ) {j : ℕ} {y y' : Fin n → β}
    (h : ∀ i : Fin n, (i : ℕ) < j + 1 → y i = y' i) : seqCond R j y = seqCond R j y' := by
  have key : ∀ m ≤ j + 1, prefixMass R m y = prefixMass R m y' := by
    intro m hm
    refine sum_congr ?_ fun _ _ => rfl
    ext z
    simp only [mem_filter, mem_univ, true_and]
    exact forall_congr' fun i => imp_congr_right fun hi => by rw [h i (by omega)]
  rw [seqCond, seqCond, key _ le_rfl, key _ (Nat.le_succ j)]

/-- The third moment from the adaptive bound: the proof of (1). -/
lemma cube_le (ob : ℕ → ℕ → β) {N r n : ℕ} (hN : 0 < N) {X : ℝ}
    (h : ∀ q : ℕ → ℕ → β → ℝ, (∀ j < n, ∀ e f, 0 ≤ q j e f) → (∀ j < n, ∀ e, ∑ f, q j e f ≤ 1) →
      (∑ i ∈ range N, ∏ j ∈ range n,
        q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i)) ^ (2 / 3 : ℝ)) / N ≤ X) :
    ∑ y, law ob r n (range N) y ^ 3 ≤ X ^ 3 := by
  set Q := law ob r n (range N) with hQ
  have hQ0 : ∀ y, 0 ≤ Q y := law_nonneg _ _ _ _
  have hZ : 0 < ∑ y, Q y ^ 3 := by
    have h1 := sum_law ob r n (A := range N) (nonempty_range_iff.2 hN.ne')
    rw [← hQ] at h1
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ y, Q y ≠ 0)
    exact sum_pos' (fun y _ => pow_nonneg (hQ0 y) 3)
      ⟨y, mem_univ y, pow_pos (lt_of_le_of_ne (hQ0 y) (Ne.symm hy)) 3⟩
  set R : (Fin n → β) → ℝ := fun z => Q z ^ 3 / ∑ w, Q w ^ 3 with hR
  have hR0 : ∀ z, 0 ≤ R z := fun z => div_nonneg (pow_nonneg (hQ0 z) 3) hZ.le
  obtain ⟨m1, m2⟩ := EB.seq_moment_identity Q hQ0 hZ
  -- the history read off the starting cut
  let base : ℕ → ℕ → Fin n → β := fun j e j' => ob j' (J^[dep r n j' - (dep r n j + 18)] e)
  let q : ℕ → ℕ → β → ℝ := fun j e f =>
    if hj : j < n then seqCond R j (Function.update (base j e) ⟨j, hj⟩ f) else 0
  have hq := h q (fun j hj e f => by simp only [q, dite_eq_left hj]; exact seqCond_nonneg hR0 _ _)
    (fun j hj e => by simp only [q, dite_eq_left hj]; exact m2 _ j hj)
  have e1 : ∀ i, ∏ j ∈ range n, q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i)) ^ (2 / 3 : ℝ) =
      ∏ j ∈ range n, seqCond R j (Y ob r n i) ^ (2 / 3 : ℝ) := by
    intro i
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp only [q, dite_eq_left hj']
    congr 1
    refine seqCond_congr R fun i' hi' => ?_
    by_cases hij : i' = ⟨j, hj'⟩
    · subst hij; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne hij]
      have hlt : (i' : ℕ) < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi') fun h => hij (Fin.ext h)
      simp only [base, Y]
      rw [← Function.iterate_add_apply]
      congr 2
      unfold dep; omega
  rw [sum_congr rfl fun i _ => e1 i] at hq
  have e2 := sum_law_mul ob r n (range N) fun y => ∏ j ∈ range n, seqCond R j y ^ (2 / 3 : ℝ)
  rw [card_range] at e2
  rw [← e2, ← hQ, m1] at hq
  calc ∑ y, Q y ^ 3 = ((∑ y, Q y ^ 3) ^ (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.rpow_mul_natCast hZ.le]; norm_num
    _ ≤ X ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg hZ.le _) hq 3

/-- **Theorem 1**, (1), (2) and (3), with one constant `C` for all `k`, all `N ≥ 4^k`, every residue
class and every observation. In (3), `q j e f` is the `j`-th prediction; it may depend on the exact
starting cut `e` of the segment, which determines all earlier observations; a zero prediction on the
realized outcome costs `+∞`, i.e. such sites are not counted. -/
theorem theorem1 {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂)
    (F : FL t V R) {x : ℝ} (hx : x ≤ EB.E 1.49997 1.50008 R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k N r n : ℕ), 4 ^ k ≤ N → Sample k r n →
      ∀ {β : Type} [Fintype β] [DecidableEq β] (ob : ℕ → ℕ → β),
      (∀ j < n, ∀ c c', ob j c = ob j c' → keyK t c = keyK t c') →
      (∑ y, law ob r n (range N) y ^ 3 ≤ C * (2 : ℝ) ^ (-(2 * x * n) : ℝ)) ∧
      (∀ (u : ℝ) (F : Finset (Fin n → β)), (F.card : ℝ) ≤ 2 ^ (u * n) →
        ∑ y ∈ F, law ob r n (range N) y ≤
          C ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3) * (x - u) * n)) ∧
      (∀ (u : ℝ) (q : ℕ → ℕ → β → ℝ), (∀ j < n, ∀ e f, 0 ≤ q j e f) →
        (∀ j < n, ∀ e, ∑ f, q j e f ≤ 1) →
        (((range N).filter fun i =>
          (∀ j < n, 0 < q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i))) ∧
          ∑ j ∈ range n, -Real.logb 2 (q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i))) ≤
            u * n).card : ℝ) / N ≤ C ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(2 / 3) * (x - u) * n)) := by
  obtain ⟨C, hC, Hm⟩ := main6' h₁ h₂ F hx
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C ^ 3, one_le_pow₀ hC, ?_⟩
  intro k N r n hN hS β _ _ ob hob
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 4 ^ k) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hcr : (C ^ 3) ^ (1 / 3 : ℝ) = C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC0]; norm_num
  have p1 : ∑ y, law ob r n (range N) y ^ 3 ≤ C ^ 3 * (2 : ℝ) ^ (-(2 * x * n) : ℝ) := by
    refine (cube_le ob hN0 (Hm k N r n hN hS ob hob)).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num)]
    rw [arith2]
  refine ⟨p1, fun u F hF => ?_, fun u q hq hq1 => ?_⟩
  · refine (EB.mass_le univ F (subset_univ _) _ (law_nonneg ob r n (range N))).trans ?_
    have hS0 : 0 ≤ ∑ y, law ob r n (range N) y ^ 3 :=
      sum_nonneg fun y _ => pow_nonneg (law_nonneg _ _ _ _ _) 3
    calc _ ≤ ((2 : ℝ) ^ (u * n)) ^ (2 / 3 : ℝ) *
          (C ^ 3 * (2 : ℝ) ^ (-(2 * x * n) : ℝ)) ^ (1 / 3 : ℝ) := by gcongr
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_left_comm, ← Real.rpow_add (by norm_num)]
          rw [arith3]
  · rw [hcr]
    have h6 := Hm k N r n hN hS ob hob q hq hq1
    rw [div_le_iff₀ hNr] at h6 ⊢
    set w : ℕ → ℝ := fun i => ∏ j ∈ range n,
      q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i)) ^ (2 / 3 : ℝ) with hw
    have hw0 : ∀ i, 0 ≤ w i := fun i => prod_nonneg fun j hj =>
      Real.rpow_nonneg (hq j (mem_range.1 hj) _ _) _
    set t : ℝ := (2 : ℝ) ^ (-(2 / 3) * (u * n)) with ht
    have ht0 : 0 < t := by positivity
    have h7 : ∀ S ⊆ range N, (∀ i ∈ S,
        (∀ j < n, 0 < q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i))) ∧
        ∑ j ∈ range n, -Real.logb 2 (q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i))) ≤
          u * n) → (S.card : ℝ) * t ≤ ∑ i ∈ range N, w i := by
      intro S hSN hSS
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun i hi => ?_).trans
        (sum_le_sum_of_subset_of_nonneg hSN fun i _ _ => hw0 i)
      obtain ⟨hpos, hlog⟩ := hSS i hi
      have := EB.prod_ge_of_log (n := n)
        (fun j => q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i))) (fun j => hpos j j.2) (u := u)
        (by rw [← Finset.sum_range (fun j => -Real.logb 2
              (q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i))))]; exact hlog)
      rw [ht, hw]
      refine this.trans (le_of_eq ?_)
      rw [← Finset.prod_range (fun j => q j (J^[dep r n j + 18] i) (ob j (J^[dep r n j] i)))]
      exact (Real.finsetProd_rpow _ _ (fun j hj => hq j (mem_range.1 hj) _ _) _).symm
    have e : (2 : ℝ) ^ (-(2 / 3) * (x - u) * n) = (2 : ℝ) ^ (-(2 / 3 : ℝ) * x * n) / t := by
      rw [ht, ← Real.rpow_sub (by norm_num)]; rw [arith4]
    rw [e, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ ht0]
    exact (h7 _ (filter_subset _ _) fun i hi => (mem_filter.1 hi).2).trans h6

/-! ### Entropies -/

/-- The order-3 Rényi entropy, in bits. -/
noncomputable def renyi3 {Ω : Type*} [Fintype Ω] (Q : Ω → ℝ) : ℝ := -(1 / 2) * Real.logb 2 (∑ y, Q y ^ 3)

/-- The Shannon entropy, in bits. -/
noncomputable def shannon {Ω : Type*} [Fintype Ω] (Q : Ω → ℝ) : ℝ := -∑ y, Q y * Real.logb 2 (Q y)

/-- `H₃ ≤ H`. -/
theorem renyi3_le_shannon {Ω : Type*} [Fintype Ω] (Q : Ω → ℝ) (hQ : ∀ y, 0 ≤ Q y)
    (h1 : ∑ y, Q y = 1) : renyi3 Q ≤ shannon Q := by
  have hZ : 0 < ∑ y, Q y ^ 3 := by
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ y, Q y ≠ 0)
    exact sum_pos' (fun y _ => pow_nonneg (hQ y) 3)
      ⟨y, mem_univ y, pow_pos (lt_of_le_of_ne (hQ y) (Ne.symm hy)) 3⟩
  set Z := ∑ y, Q y ^ 3 with hZd
  have key : ∑ y, Q y * (2 * Real.log (Q y)) ≤ Real.log Z := by
    calc ∑ y, Q y * (2 * Real.log (Q y)) ≤ ∑ y, (Q y ^ 3 / Z - Q y + Q y * Real.log Z) := by
          refine sum_le_sum fun y _ => ?_
          rcases (hQ y).eq_or_lt with h | h
          · rw [← h]; simp
          have h2 := Real.log_le_sub_one_of_pos (show 0 < Q y ^ 2 / Z by positivity)
          rw [Real.log_div (by positivity) hZ.ne', Real.log_pow] at h2
          have h3 := mul_le_mul_of_nonneg_left h2 h.le
          have : Q y * (Q y ^ 2 / Z) = Q y ^ 3 / Z := by ring
          push_cast at h3; nlinarith
      _ = Real.log Z := by
          rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, h1, ← hZd, div_self hZ.ne']; ring
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : ∑ y, Q y * Real.logb 2 (Q y) = (∑ y, Q y * (2 * Real.log (Q y))) / (2 * Real.log 2) := by
    rw [sum_div]; refine sum_congr rfl fun y _ => ?_
    rw [Real.logb]; field_simp
  rw [renyi3, shannon, e, Real.logb, ← hZd]
  have : (∑ y, Q y * (2 * Real.log (Q y))) / (2 * Real.log 2) ≤ Real.log Z / (2 * Real.log 2) := by
    gcongr
  have e2 : Real.log Z / (2 * Real.log 2) = 1 / 2 * (Real.log Z / Real.log 2) := by field_simp
  linarith

lemma cube_pos {Ω : Type*} [Fintype Ω] (Q : Ω → ℝ) (hQ : ∀ y, 0 ≤ Q y)
    (h1 : ∑ y, Q y = 1) : 0 < ∑ y, Q y ^ 3 := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ y, Q y ≠ 0)
  exact sum_pos' (fun y _ => pow_nonneg (hQ y) 3)
    ⟨y, mem_univ y, pow_pos (lt_of_le_of_ne (hQ y) (Ne.symm hy)) 3⟩

/-- **The entropy bound**, for the whole population and for every selected subpopulation `A` of
mass `p = |A|/N` (`A = [0, N)` gives `p = 1`): `H ≥ H₃ ≥ x n − (3/2) log₂(1/p) − O(1)`. -/
theorem entropy_ge {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂)
    (F : FL t V R) {x : ℝ} (hx : x ≤ EB.E 1.49997 1.50008 R) :
    ∃ C : ℝ, ∀ (k N r n : ℕ), 4 ^ k ≤ N → Sample k r n →
      ∀ {β : Type} [Fintype β] [DecidableEq β] (ob : ℕ → ℕ → β),
      (∀ j < n, ∀ c c', ob j c = ob j c' → keyK t c = keyK t c') →
      ∀ A ⊆ range N, A.Nonempty →
      x * n - 3 / 2 * Real.logb 2 (1 / ((A.card : ℝ) / N)) - C ≤ renyi3 (law ob r n A) ∧
      renyi3 (law ob r n A) ≤ shannon (law ob r n A) := by
  obtain ⟨C, hC, Hm⟩ := theorem1 h₁ h₂ F hx
  refine ⟨1 / 2 * Real.logb 2 C, ?_⟩
  intro k N r n hN hS β _ _ ob hob A hA hne
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 4 ^ k) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  refine ⟨?_, renyi3_le_shannon _ (law_nonneg _ _ _ _) (sum_law ob r n hne)⟩
  have h1 := (Hm k N r n hN hS ob hob).1
  have hle : ∀ y, law ob r n A y ≤ law ob r n (range N) y / ((A.card : ℝ) / N) := by
    intro y
    rw [law, law, card_range, div_div_div_cancel_right₀ hNr.ne']
    gcongr
  have h2 := EB.subpop_entropy univ (law ob r n (range N)) (law ob r n A) (law_nonneg _ _ _ _)
    (div_pos hAc hNr) hle (cube_pos _ (law_nonneg _ _ _ _) (sum_law ob r n hne))
  have hpos := cube_pos _ (law_nonneg ob r n (range N))
    (sum_law ob r n (A := range N) (nonempty_range_iff.2 hN0.ne'))
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos h1
  rw [Real.logb_mul (by linarith) (by positivity), Real.logb_rpow (by norm_num) (by norm_num)] at h3
  rw [renyi3]; linarith

/-- **The empirical-histogram corollary**: the sites whose observation string has empirical entropy
at most `u` have frequency at most `C^{1/3} (n+1)^{|β|} (2^{−(2/3)(x−u)})^n`. For the `t`-bit
labels `β` is a fixed finite set, so this is exponentially small for every `u < x`. -/
theorem histogram {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂)
    (F : FL t V R) {x : ℝ} (hx : x ≤ EB.E 1.49997 1.50008 R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k N r n : ℕ), 4 ^ k ≤ N → Sample k r n →
      ∀ {β : Type} [Fintype β] [DecidableEq β] (ob : ℕ → ℕ → β),
      (∀ j < n, ∀ c c', ob j c = ob j c' → keyK t c = keyK t c') → ∀ u : ℝ,
      (((range N).filter fun i => TypeClass.empEntropy (Y ob r n i) ≤ u).card : ℝ) / N ≤
        C * ((n : ℝ) + 1) ^ Fintype.card β * ((2 : ℝ) ^ ((2 / 3) * (u - x))) ^ n := by
  obtain ⟨C, hC, Hm⟩ := theorem1 h₁ h₂ F hx
  refine ⟨C ^ (1 / 3 : ℝ), by positivity, ?_⟩
  intro k N r n hN hS β _ _ ob hob u
  have h := EB.histogram_bound (law ob r n (range N)) (law_nonneg _ _ _ _) (by linarith)
    (Hm k N r n hN hS ob hob).1 u
  refine le_of_eq_of_le ?_ h
  have := sum_law_mul ob r n (range N) fun y => if TypeClass.empEntropy y ≤ u then 1 else 0
  rw [card_range] at this
  rw [sum_filter, card_filter]
  push_cast
  rw [← this]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

end

/-! ### The observations of the note -/

/-- Labels and keys: words of at most `M + 1` letters. -/
abbrev Key (M : ℕ) : Type := {l : List Bool // l.length ≤ M + 1}

noncomputable instance (M : ℕ) : Fintype (Key M) :=
  (List.finite_length_le Bool (M + 1)).fintype

/-- The `t`-bit label of a cut (`t ≤ M`); the key of an `s`-step ancestor is its `s`-bit label. -/
def label (M : ℕ) (t c : ℕ) : Key M := ⟨keyK (min t M) c, by simp [keyK, length_phs]⟩

lemma label_refines {t₀ M t : ℕ} (h : t₀ ≤ t) (hM : t₀ ≤ M) (c c' : ℕ) (e : label M t c = label M t c') :
    keyK t₀ c = keyK t₀ c' := by
  have e' : keyK (min t M) c = keyK (min t M) c' := congrArg Subtype.val e
  have hm : t₀ ≤ min t M := le_min h hM
  have := congrArg (List.take (t₀ + 1)) e'
  simpa only [keyK, List.take_succ_cons, take_phs hm] using this

/-- `t`-bit labels at every depth are admissible observations. -/
lemma label_ok (t n : ℕ) : ∀ j < n, ∀ c c', label t t c = label t t c' → keyK t c = keyK t c' :=
  fun _ _ => label_refines le_rfl le_rfl

/-- Whole keys are admissible observations for `k ≥ t`; no key is truncated. -/
lemma key_ok {t k r n : ℕ} (hk : t ≤ k) (hS : Sample k r n) :
    (∀ j < n, ∀ c, (label (2 * k) (dep r n j) c).1 = keyK (dep r n j) c) ∧
    ∀ j < n, ∀ c c', label (2 * k) (dep r n j) c = label (2 * k) (dep r n j) c' →
      keyK t c = keyK t c' := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  refine ⟨fun j hj c => ?_, fun j hj => label_refines (show t ≤ dep r n j by unfold dep; omega) (by omega)⟩
  show keyK (min (dep r n j) (2 * k)) c = _
  rw [min_eq_left (by unfold dep; omega)]

end Kol.EK
