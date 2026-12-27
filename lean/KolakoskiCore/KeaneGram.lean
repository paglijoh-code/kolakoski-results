/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.KeaneG

/-!
# The Gram bound for keane-criteria (3.6)

Public note `results/measures/keane-criteria`, Theorem 13 (the Gram/Schur bound for the boundary
term). The note normalizes `ψ = √m (1_A/|A| − 1_B/|B|)` and bounds Gram row sums by
`2√2·2^{−|s−t|/2}`. We avoid square roots: with `Φ = m (1_A/|A| − 1_B/|B|)` (`|Φ| ≤ 1`,
`‖Φ‖₁ = 2m`), a weighted Schur test (`schur`) with rational weights `(3/4)^s` gives constant `456`.
-/

namespace Kol
namespace Gram

open Finset

/-! ### Executable check (run before the proofs) -/

-- the Gram bound `Σ_d Gram_d ≤ 456 N_r` proved below (`gramBound`), `r < 12`, `k ≤ 2`
#guard (List.range 12).all fun r => (List.range 3).all fun k =>
  decide (∑ d ∈ Icc 1 (r / 4 - k), Tgt.gramD r d k ≤ 456 * N r)

/-! ### A weighted Schur test on finite sums -/

/-- **Schur test.** With `a_i = ⟨f, Φ_i⟩` and `M_ij = ⟨Φ_i, Φ_j⟩` over `X`: if
`Σ_j |M_ij| ρ_j q_j ≤ R m_i q_i` for `ρ ≥ 0`, `m, q > 0`, then `Σ_i ρ_i a_i²/m_i ≤ R ‖f‖²`. -/
theorem schur {ι : Type*} (I : Finset ι) (X : Finset ℕ) (Φ : ι → ℕ → ℚ) (f : ℕ → ℚ)
    (ρ m q : ι → ℚ) (hρ : ∀ i ∈ I, 0 ≤ ρ i) (hm : ∀ i ∈ I, 0 < m i) (hq : ∀ i ∈ I, 0 < q i)
    (R : ℚ) (hR : 0 ≤ R)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, |∑ x ∈ X, Φ i x * Φ j x| * (ρ j * q j) ≤ R * m i * q i) :
    ∑ i ∈ I, ρ i * (∑ x ∈ X, f x * Φ i x) ^ 2 / m i ≤ R * ∑ x ∈ X, f x ^ 2 := by
  have hy0 : ∀ i ∈ I, ρ i * q i = 0 → ρ i * (∑ x ∈ X, f x * Φ i x) / m i = 0 := by
    intro i hi h
    have : ρ i = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (hq i hi).ne'
    simp [this]
  set a : ι → ℚ := fun i => ∑ x ∈ X, f x * Φ i x with ha
  set M : ι → ι → ℚ := fun i j => ∑ x ∈ X, Φ i x * Φ j x with hM
  set y : ι → ℚ := fun i => ρ i * a i / m i with hy
  set w : ι → ℚ := fun i => ρ i * q i with hw
  have hw0 : ∀ i ∈ I, 0 ≤ w i := fun i hi => mul_nonneg (hρ i hi) (hq i hi).le
  set S := ∑ i ∈ I, ρ i * a i ^ 2 / m i with hS
  have hS0 : 0 ≤ S :=
    sum_nonneg fun i hi => div_nonneg (mul_nonneg (hρ i hi) (sq_nonneg _)) (hm i hi).le
  have hSfg : S = ∑ x ∈ X, f x * ∑ i ∈ I, y i * Φ i x := by
    simp only [hS, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have e : ρ i * a i ^ 2 / m i = y i * a i := by simp only [hy]; ring
    rw [e]; simp only [ha, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hg2 : ∑ x ∈ X, (∑ i ∈ I, y i * Φ i x) ^ 2 = ∑ i ∈ I, ∑ j ∈ I, y i * y j * M i j := by
    simp only [hM, sq, sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    exact sum_congr rfl fun x _ => by ring
  have amgm : ∀ i ∈ I, ∀ j ∈ I, y i * y j * M i j ≤
      |M i j| * (y i ^ 2 * w j / w i) / 2 + |M j i| * (y j ^ 2 * w i / w j) / 2 := by
    intro i hi j hj
    have hMs : M j i = M i j := by simp only [hM]; exact sum_congr rfl fun x _ => by ring
    rw [hMs]
    have hA := abs_nonneg (M i j)
    have h1 : y i * y j * M i j ≤ |y i| * |y j| * |M i j| := by
      rw [← abs_mul, ← abs_mul]; exact le_abs_self _
    rcases (hw0 i hi).eq_or_lt with h | h
    · have : y i = 0 := hy0 i hi h.symm
      simp [this, ← h]
    rcases (hw0 j hj).eq_or_lt with h' | h'
    · have : y j = 0 := hy0 j hj h'.symm
      simp only [this, mul_zero, zero_mul, ← h', div_zero, zero_div, add_zero]
      positivity
    refine h1.trans ?_
    have key : |y i| * |y j| ≤ (y i ^ 2 * w j / w i + y j ^ 2 * w i / w j) / 2 := by
      rw [div_add_div _ _ h.ne' h'.ne', div_div, le_div_iff₀ (by positivity)]
      rw [← sq_abs (y i), ← sq_abs (y j)]
      nlinarith [sq_nonneg (|y i| * w j - |y j| * w i)]
    nlinarith [mul_le_mul_of_nonneg_left key hA]
  have hgR : ∑ x ∈ X, (∑ i ∈ I, y i * Φ i x) ^ 2 ≤ R * S := by
    rw [hg2]
    calc ∑ i ∈ I, ∑ j ∈ I, y i * y j * M i j
        ≤ ∑ i ∈ I, ∑ j ∈ I, (|M i j| * (y i ^ 2 * w j / w i) / 2 +
            |M j i| * (y j ^ 2 * w i / w j) / 2) :=
          sum_le_sum fun i hi => sum_le_sum fun j hj => amgm i hi j hj
      _ = ∑ i ∈ I, ∑ j ∈ I, |M i j| * (y i ^ 2 * w j / w i) := by
          simp only [sum_add_distrib]
          rw [sum_comm (f := fun i j => |M j i| * (y j ^ 2 * w i / w j) / 2)]
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ i ∈ I, y i ^ 2 / w i * ∑ j ∈ I, |M i j| * w j := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i ∈ I, y i ^ 2 / w i * (R * m i * q i) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow i hi)
            (div_nonneg (sq_nonneg _) (hw0 i hi))
      _ = R * S := by
          rw [hS, mul_sum]
          refine sum_congr rfl fun i hi => ?_
          rcases (hρ i hi).eq_or_lt with h | h
          · simp [hy, hw, ← h]
          have := (hm i hi).ne'; have := (hq i hi).ne'
          simp only [hy, hw]; field_simp
  have hCS := sum_mul_sq_le_sq_mul_sq X f (fun x => ∑ i ∈ I, y i * Φ i x)
  rw [← hSfg] at hCS
  have hf0 : 0 ≤ ∑ x ∈ X, f x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; positivity
  have : S ^ 2 ≤ (∑ x ∈ X, f x ^ 2) * (R * S) :=
    hCS.trans (mul_le_mul_of_nonneg_left hgR hf0)
  nlinarith

/-! ### Scalar sums -/

lemma sum_inv_sq (M : ℕ) : ∑ k ∈ Icc 1 M, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 2 - 1 / (M : ℚ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega)]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · norm_num
    have hM' : (0 : ℚ) < M := by exact_mod_cast hM
    have key : (1 : ℚ) / ((M + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / M - 1 / ((M + 1 : ℕ) : ℚ) := by
      push_cast
      rw [div_sub_div _ _ hM'.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

/-- Points spaced `≥ D` and all `≥ D`: `Σ D²/e² ≤ 2`. -/
lemma spaced_sum (E : Finset ℕ) (D : ℕ) (hD : 0 < D) (hE : ∀ e ∈ E, D ≤ e)
    (hsp : ∀ e ∈ E, ∀ e' ∈ E, e < e' → e + D ≤ e') :
    ∑ e ∈ E, (D : ℚ) ^ 2 / (e : ℚ) ^ 2 ≤ 2 := by
  have hinj : Set.InjOn (fun e => e / D) E := by
    intro e he e' he' h
    simp only at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := hsp e he e' he' hl
      have : (e + D) / D ≤ e' / D := Nat.div_le_div_right this
      rw [Nat.add_div_right _ hD] at this; omega
    · have := hsp e' he' e he hl
      have : (e' + D) / D ≤ e / D := Nat.div_le_div_right this
      rw [Nat.add_div_right _ hD] at this; omega
  calc ∑ e ∈ E, (D : ℚ) ^ 2 / (e : ℚ) ^ 2
      ≤ ∑ e ∈ E, (1 : ℚ) / ((e / D : ℕ) : ℚ) ^ 2 := by
        refine sum_le_sum fun e he => ?_
        have h1 : 1 ≤ e / D := (Nat.one_le_div_iff hD).2 (hE e he)
        have h2 : D * (e / D) ≤ e := Nat.mul_div_le e D
        have h1' : (1 : ℚ) ≤ (e / D : ℕ) := by exact_mod_cast h1
        have h2' : (D : ℚ) * (e / D : ℕ) ≤ e := by exact_mod_cast h2
        have hD' : (0 : ℚ) < D := by exact_mod_cast hD
        have he' : (0 : ℚ) < e := by exact_mod_cast hD.trans_le (hE e he)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_self_le_mul_self (by positivity) h2'
        nlinarith
    _ = ∑ k ∈ E.image (fun e => e / D), (1 : ℚ) / (k : ℚ) ^ 2 := (sum_image (f := fun k : ℕ => (1 : ℚ) / (k : ℚ) ^ 2) hinj).symm
    _ ≤ ∑ k ∈ Icc 1 (E.sup fun e => e / D), (1 : ℚ) / (k : ℚ) ^ 2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro k hk
        obtain ⟨e, he, rfl⟩ := mem_image.1 hk
        exact mem_Icc.2 ⟨(Nat.one_le_div_iff hD).2 (hE e he), le_sup (f := fun e => e / D) he⟩
    _ ≤ 2 - 1 / ((E.sup fun e => e / D : ℕ) : ℚ) := sum_inv_sq _
    _ ≤ 2 := by have : (0 : ℚ) ≤ 1 / ((E.sup fun e => e / D : ℕ) : ℚ) := by positivity
                linarith

/-- `Σ_t min(2^s, 2^t) (3/4)^t ≤ 6 (3/2)^s`. -/
lemma geom_min (s B : ℕ) :
    ∑ t ∈ range B, ((min (2 ^ s) (2 ^ t) : ℕ) : ℚ) * (3 / 4) ^ t ≤ 6 * (3 / 2) ^ s := by
  have hnn : ∀ t, (0 : ℚ) ≤ ((min (2 ^ s) (2 ^ t) : ℕ) : ℚ) * (3 / 4) ^ t := fun t => by positivity
  calc ∑ t ∈ range B, ((min (2 ^ s) (2 ^ t) : ℕ) : ℚ) * (3 / 4) ^ t
      ≤ ∑ t ∈ range (s + 1 + B), ((min (2 ^ s) (2 ^ t) : ℕ) : ℚ) * (3 / 4) ^ t :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun t _ _ => hnn t
    _ = ∑ t ∈ range (s + 1), ((min (2 ^ s) (2 ^ t) : ℕ) : ℚ) * (3 / 4) ^ t +
        ∑ a ∈ range B, ((min (2 ^ s) (2 ^ (s + 1 + a)) : ℕ) : ℚ) * (3 / 4) ^ (s + 1 + a) :=
        sum_range_add _ _ _
    _ = ∑ t ∈ range (s + 1), ((3 : ℚ) / 2) ^ t +
        ∑ a ∈ range B, ((3 : ℚ) / 2) ^ s * (3 / 4) * (3 / 4) ^ a := by
        congr 1
        · refine sum_congr rfl fun t ht => ?_
          have : t ≤ s := by simp at ht; omega
          rw [min_eq_right (Nat.pow_le_pow_right (by norm_num) this)]
          push_cast; rw [← mul_pow]; norm_num
        · refine sum_congr rfl fun a _ => ?_
          rw [min_eq_left (Nat.pow_le_pow_right (by norm_num) (by omega))]
          push_cast
          rw [pow_add, pow_add, pow_one,
            show ((3 : ℚ) / 2) ^ s = 2 ^ s * (3 / 4) ^ s by rw [← mul_pow]; norm_num]
          ring
    _ ≤ 3 * (3 / 2) ^ s + 3 * (3 / 2) ^ s := by
        gcongr
        · rw [geom_sum_eq (by norm_num)]
          rw [pow_succ, div_le_iff₀ (by norm_num)]; have : (0 : ℚ) ≤ (3 / 2) ^ s := by positivity
          nlinarith
        · rw [← mul_sum, geom_sum_eq (by norm_num)]
          have h1 : (0 : ℚ) ≤ (3 / 4) ^ B := by positivity
          have h2 : (0 : ℚ) ≤ (3 / 2) ^ s := by positivity
          have : ((3 : ℚ) / 4) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have e : (((3 : ℚ) / 4) ^ B - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4) ^ B) := by ring
          rw [e]; nlinarith
    _ = 6 * (3 / 2) ^ s := by ring

/-! ### The pair functions `Φ = m (1_A/|A| − 1_B/|B|)` -/

/-- The pair `A = [b−α, b)`, `B = [b, b+β)`, `m = min(α, β)`: `Φ = m/α` on `A`, `−m/β` on `B`. -/
def phi (b α β x : ℕ) : ℚ :=
  if b - α ≤ x ∧ x < b then ((min α β : ℕ) : ℚ) / α
  else if b ≤ x ∧ x < b + β then -(((min α β : ℕ) : ℚ) / β) else 0

/-- The bucket `s = ⌊log₂ m⌋`. -/
def sc (α β : ℕ) : ℕ := Nat.log 2 (min α β)

/-- The imbalance `u = ⌊log₂ max⌋ − ⌊log₂ min⌋`. -/
def ub (α β : ℕ) : ℕ := Nat.log 2 (max α β) - Nat.log 2 (min α β)

lemma phi_left {b α β x : ℕ} (h1 : b - α ≤ x) (h2 : x < b) :
    phi b α β x = ((min α β : ℕ) : ℚ) / α := by simp [phi, h1, h2]

lemma phi_right {b α β x : ℕ} (h1 : b ≤ x) (h2 : x < b + β) :
    phi b α β x = -(((min α β : ℕ) : ℚ) / β) := by
  simp [phi, h1, h2, not_lt.2 h1]

lemma phi_out {b α β x : ℕ} (h : x < b - α ∨ b + β ≤ x) : phi b α β x = 0 := by
  unfold phi; split_ifs <;> first | rfl | (exfalso; omega)

lemma phi_abs_le {b α β : ℕ} (hα : 0 < α) (hβ : 0 < β) (x : ℕ) : |phi b α β x| ≤ 1 := by
  have hα' : (0 : ℚ) < α := by exact_mod_cast hα
  have hβ' : (0 : ℚ) < β := by exact_mod_cast hβ
  have h1 : ((min α β : ℕ) : ℚ) ≤ α := by exact_mod_cast min_le_left α β
  have h2 : ((min α β : ℕ) : ℚ) ≤ β := by exact_mod_cast min_le_right α β
  unfold phi; split_ifs
  · rw [abs_of_nonneg (by positivity)]; exact (div_le_one hα').2 h1
  · rw [abs_neg, abs_of_nonneg (by positivity)]; exact (div_le_one hβ').2 h2
  · simp

lemma sum_phi_Ico {b α β : ℕ} (hα : 0 < α) (hβ : 0 < β) (hαb : α ≤ b) (g : ℚ → ℚ) :
    ∑ x ∈ Ico (b - α) (b + β), g (phi b α β x) =
      α * g (((min α β : ℕ) : ℚ) / α) + β * g (-(((min α β : ℕ) : ℚ) / β)) := by
  rw [← sum_Ico_consecutive _ (show b - α ≤ b by omega) (show b ≤ b + β by omega)]
  have h1 : ∑ x ∈ Ico (b - α) b, g (phi b α β x) =
      ∑ x ∈ Ico (b - α) b, g (((min α β : ℕ) : ℚ) / α) :=
    sum_congr rfl fun x hx => by
      rw [phi_left (b := b) (α := α) (β := β) (mem_Ico.1 hx).1 (mem_Ico.1 hx).2]
  have h2 : ∑ x ∈ Ico b (b + β), g (phi b α β x) =
      ∑ x ∈ Ico b (b + β), g (-(((min α β : ℕ) : ℚ) / β)) :=
    sum_congr rfl fun x hx => by
      rw [phi_right (b := b) (α := α) (β := β) (mem_Ico.1 hx).1 (mem_Ico.1 hx).2]
  rw [h1, h2, sum_const, sum_const, Nat.card_Ico, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul]
  have e1 : b - (b - α) = α := by omega
  have e2 : b + β - b = β := by omega
  rw [e1, e2]

lemma out_of_not_mem {b α β x : ℕ} (hx : x ∉ Ico (b - α) (b + β)) : x < b - α ∨ b + β ≤ x := by
  simp only [mem_Ico, not_and, not_lt] at hx
  by_cases h : b - α ≤ x
  · exact Or.inr (hx h)
  · exact Or.inl (by omega)

lemma sum_phi_sub {X : Finset ℕ} {b α β : ℕ} (hX : Ico (b - α) (b + β) ⊆ X) (g : ℕ → ℚ) :
    ∑ x ∈ X, g x * phi b α β x = ∑ x ∈ Ico (b - α) (b + β), g x * phi b α β x := by
  refine (sum_subset hX fun x _ hx => ?_).symm
  rw [phi_out (out_of_not_mem hx), mul_zero]

lemma sum_phi {X : Finset ℕ} {b α β : ℕ} (hα : 0 < α) (hβ : 0 < β) (hαb : α ≤ b)
    (hX : Ico (b - α) (b + β) ⊆ X) (c : ℚ) : ∑ x ∈ X, c * phi b α β x = 0 := by
  rw [sum_phi_sub hX, sum_phi_Ico hα hβ hαb (fun y => c * y)]
  have hα' : (α : ℚ) ≠ 0 := by exact_mod_cast hα.ne'
  have hβ' : (β : ℚ) ≠ 0 := by exact_mod_cast hβ.ne'
  field_simp; ring

lemma sum_abs_phi {X : Finset ℕ} {b α β : ℕ} (hα : 0 < α) (hβ : 0 < β) (hαb : α ≤ b)
    (hX : Ico (b - α) (b + β) ⊆ X) :
    ∑ x ∈ X, |phi b α β x| = 2 * ((min α β : ℕ) : ℚ) := by
  have h2 : ∑ x ∈ X, |phi b α β x| = ∑ x ∈ Ico (b - α) (b + β), |phi b α β x| := by
    refine (sum_subset hX fun x _ hx => ?_).symm
    rw [phi_out (out_of_not_mem hx), abs_zero]
  rw [h2, sum_phi_Ico hα hβ hαb (fun y => |y|)]
  have hα' : (0 : ℚ) < α := by exact_mod_cast hα
  have hβ' : (0 : ℚ) < β := by exact_mod_cast hβ
  rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  field_simp; ring

/-- `|⟨Φ_i, Φ_j⟩| ≤ 2 m_j`. -/
lemma gram_le {X : Finset ℕ} {b α β b' α' β' : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hα' : 0 < α') (hβ' : 0 < β') (hαb' : α' ≤ b') (hX' : Ico (b' - α') (b' + β') ⊆ X) :
    |∑ x ∈ X, phi b α β x * phi b' α' β' x| ≤ 2 * ((min α' β' : ℕ) : ℚ) := by
  rw [← sum_abs_phi hα' hβ' hαb' hX']
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (phi_abs_le hα hβ x)

/-- `Φ` is constant on an interval with no breakpoint inside. -/
lemma phi_const {b α β lo hi x : ℕ} (h1 : b - α ≤ lo ∨ hi ≤ b - α) (h2 : b ≤ lo ∨ hi ≤ b)
    (h3 : b + β ≤ lo ∨ hi ≤ b + β) (hx1 : lo ≤ x) (hx2 : x < hi) :
    phi b α β x = phi b α β lo := by
  have e1 : (b - α ≤ x ∧ x < b) ↔ (b - α ≤ lo ∧ lo < b) := by omega
  have e2 : (b ≤ x ∧ x < b + β) ↔ (b ≤ lo ∧ lo < b + β) := by omega
  simp only [phi, e1, e2]

/-- **Laminar orthogonality.** If the breakpoints of `Φ'` avoid the inside of `Φ`'s support
except at `b`, and `b` is not a breakpoint of `Φ'`, then `⟨Φ, Φ'⟩ = 0`. -/
lemma gram_zero {X : Finset ℕ} {b α β b' α' β' : ℕ} (hα : 0 < α) (hβ : 0 < β) (hαb : α ≤ b)
    (hX : Ico (b - α) (b + β) ⊆ X)
    (hL : ∀ c, (c = b' - α' ∨ c = b' ∨ c = b' + β') → b - α < c → c < b + β → c = b)
    (hb : ¬ (b = b' - α' ∨ b = b' ∨ b = b' + β')) :
    ∑ x ∈ X, phi b α β x * phi b' α' β' x = 0 := by
  have hc : ∀ c, (c = b' - α' ∨ c = b' ∨ c = b' + β') → c ≤ b - α ∨ b + β ≤ c := by
    intro c hc
    by_contra h
    simp only [not_or, not_le] at h
    have := hL c hc h.1 h.2
    subst this; exact hb hc
  have hconst : ∀ x ∈ Ico (b - α) (b + β), phi b' α' β' x = phi b' α' β' (b - α) := by
    intro x hx
    rw [mem_Ico] at hx
    exact phi_const (hc _ (Or.inl rfl)) (hc _ (Or.inr (Or.inl rfl)))
      (hc _ (Or.inr (Or.inr rfl))) hx.1 hx.2
  have : ∑ x ∈ X, phi b α β x * phi b' α' β' x =
      ∑ x ∈ X, phi b' α' β' (b - α) * phi b α β x := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Ico (b - α) (b + β)
    · rw [hconst x hx, mul_comm]
    · rw [phi_out (out_of_not_mem hx)]; ring
  rw [this, sum_phi hα hβ hαb hX]

/-! ### Buckets -/

lemma two_pow_sc_le {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) : 2 ^ sc α β ≤ min α β :=
  Nat.pow_log_le_self 2 (by omega)

lemma lt_two_pow_sc (α β : ℕ) : min α β < 2 ^ (sc α β + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

lemma max_lt_two_pow (α β : ℕ) : max α β < 2 ^ (sc α β + ub α β + 1) := by
  have h1 : Nat.log 2 (min α β) ≤ Nat.log 2 (max α β) := Nat.log_mono_right min_le_max
  have : sc α β + ub α β = Nat.log 2 (max α β) := by unfold sc ub; omega
  rw [this]; exact Nat.lt_pow_succ_log_self (by norm_num) _

/-- `δ ≤ max(α, β)` in bucket `t` gives `δ² ≤ 4^{t+1} 4^u`. -/
lemma sq_le_four_pow {α β δ t : ℕ} (ht : sc α β = t) (hδ : δ ≤ max α β) :
    ((δ : ℕ) : ℚ) ^ 2 ≤ 4 ^ (t + 1) * 4 ^ ub α β := by
  have h2 := max_lt_two_pow α β
  rw [ht] at h2
  have h4 : ((δ : ℕ) : ℚ) ≤ 2 ^ (t + ub α β + 1) := by exact_mod_cast (hδ.trans_lt h2).le
  have e : (4 : ℚ) ^ (t + 1) * 4 ^ ub α β = (2 ^ (t + ub α β + 1)) ^ 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
    congr 1; ring
  rw [e]; exact pow_le_pow_left₀ (by positivity) h4 2

section Abstract

variable {ι : Type*}

/-- **Spacing.** Laminar pairs in one bucket `s` have boundaries `≥ 2^s` apart. -/
lemma spacing (I : Finset ι) (b α β n : ι → ℕ) (hα : ∀ i ∈ I, 0 < α i ∧ α i ≤ b i)
    (hβ : ∀ i ∈ I, 0 < β i)
    (hL : ∀ i ∈ I, ∀ j ∈ I, n i ≤ n j → ∀ c, (c = b j - α j ∨ c = b j ∨ c = b j + β j) →
      b i - α i < c → c < b i + β i → c = b i)
    {j j' : ι} (hj : j ∈ I) (hj' : j' ∈ I) (hs : sc (α j) (β j) = sc (α j') (β j'))
    (hlt : b j < b j') : b j + 2 ^ sc (α j) (β j) ≤ b j' := by
  have p1 := two_pow_sc_le (hα j hj).1 (hβ j hj)
  have p2 := two_pow_sc_le (hα j' hj').1 (hβ j' hj')
  rw [← hs] at p2
  have m1 : min (α j) (β j) ≤ β j := min_le_right _ _
  have m2 : min (α j') (β j') ≤ α j' := min_le_left _ _
  have a2 := (hα j' hj').2
  rcases le_total (n j) (n j') with h | h
  · have := hL j hj j' hj' h (b j') (Or.inr (Or.inl rfl))
    by_contra hc
    have := this (by omega) (by omega)
    omega
  · have := hL j' hj' j hj h (b j) (Or.inr (Or.inl rfl))
    by_contra hc
    have := this (by omega) (by omega)
    omega

/-- Bucket sums: per-bucket weight `≤ K` gives `Σ_j 2 min(m, m_j) ρ_j (3/4)^{s_j} ≤ 24 K (3/2)^s`. -/
lemma bucket_sum (J : Finset ι) (α β : ι → ℕ) (ρ : ι → ℚ) (m s : ℕ) (hm : m < 2 ^ (s + 1))
    (hρ : ∀ j ∈ J, 0 ≤ ρ j) (K : ℚ) (hK0 : 0 ≤ K)
    (hK : ∀ t, ∑ j ∈ J with sc (α j) (β j) = t, ρ j ≤ K) :
    ∑ j ∈ J, 2 * ((min m (min (α j) (β j)) : ℕ) : ℚ) * ρ j * (3 / 4) ^ sc (α j) (β j) ≤
      24 * K * (3 / 2) ^ s := by
  set B := J.sup (fun j => sc (α j) (β j)) + 1
  rw [← sum_fiberwise_of_maps_to (g := fun j => sc (α j) (β j)) (t := range B)
    (fun j hj => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := fun j => sc (α j) (β j)) hj)))]
  calc ∑ t ∈ range B, ∑ j ∈ J with sc (α j) (β j) = t,
        2 * ((min m (min (α j) (β j)) : ℕ) : ℚ) * ρ j * (3 / 4) ^ sc (α j) (β j)
      ≤ ∑ t ∈ range B, 4 * ((min (2 ^ s) (2 ^ t) : ℕ) : ℚ) * (3 / 4) ^ t * K := by
        refine sum_le_sum fun t _ => ?_
        calc _ ≤ ∑ j ∈ J with sc (α j) (β j) = t,
                4 * ((min (2 ^ s) (2 ^ t) : ℕ) : ℚ) * (3 / 4) ^ t * ρ j := by
              refine sum_le_sum fun j hj => ?_
              obtain ⟨hjJ, hjt⟩ := mem_filter.1 hj
              have hmj := lt_two_pow_sc (α j) (β j)
              rw [hjt] at hmj
              have hle : min m (min (α j) (β j)) ≤ 2 * min (2 ^ s) (2 ^ t) := by
                rw [pow_succ] at hm hmj; omega
              have hle' : ((min m (min (α j) (β j)) : ℕ) : ℚ) ≤
                  2 * ((min (2 ^ s) (2 ^ t) : ℕ) : ℚ) := by exact_mod_cast hle
              rw [hjt]
              have hq : 0 ≤ ρ j * (3 / 4 : ℚ) ^ t := mul_nonneg (hρ j hjJ) (by positivity)
              nlinarith [mul_le_mul_of_nonneg_right hle' hq]
          _ = 4 * ((min (2 ^ s) (2 ^ t) : ℕ) : ℚ) * (3 / 4) ^ t *
                ∑ j ∈ J with sc (α j) (β j) = t, ρ j := by rw [mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (hK t) (by positivity)
    _ = 4 * K * ∑ t ∈ range B, ((min (2 ^ s) (2 ^ t) : ℕ) : ℚ) * (3 / 4) ^ t := by
        rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    _ ≤ 4 * K * (6 * (3 / 2) ^ s) := mul_le_mul_of_nonneg_left (geom_min s B) (by positivity)
    _ = 24 * K * (3 / 2) ^ s := by ring

/-- **Shifted pairs.** Pairs `j` in bucket `t` whose boundary sits at offset `δ_j ∈ [2^t, max]`
from a fixed point, with offsets `≥ 2^t` apart: total weight `≤ 8`. -/
lemma shift_sum (I J : Finset ι) (hJ : J ⊆ I) (b α β : ι → ℕ) (ρ : ι → ℚ) (t : ℕ)
    (δ : ι → ℕ) (pos : ℕ → ℕ) (hρ : ∀ j ∈ I, 0 ≤ ρ j)
    (hH : ∀ c t, ∑ j ∈ I with b j = c ∧ sc (α j) (β j) = t, ρ j * 4 ^ ub (α j) (β j) ≤ 1)
    (hδ : ∀ j ∈ J, sc (α j) (β j) = t →
      2 ^ t ≤ δ j ∧ δ j ≤ max (α j) (β j) ∧ b j = pos (δ j))
    (hsp : ∀ j ∈ J, ∀ j' ∈ J, sc (α j) (β j) = t → sc (α j') (β j') = t → δ j < δ j' →
      δ j + 2 ^ t ≤ δ j') :
    ∑ j ∈ J with sc (α j) (β j) = t, ρ j ≤ 8 := by
  set Jt := J.filter fun j => sc (α j) (β j) = t
  set E := Jt.image δ
  rw [← sum_fiberwise_of_maps_to (g := δ) (t := E) (fun j hj => mem_image_of_mem δ hj)]
  have hE : ∀ e ∈ E, 2 ^ t ≤ e := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := mem_image.1 he
    obtain ⟨hjJ, hjt⟩ := mem_filter.1 hj
    exact (hδ j hjJ hjt).1
  have hfib : ∀ e ∈ E, ∑ j ∈ Jt with δ j = e, ρ j ≤ 4 * ((2 ^ t : ℕ) : ℚ) ^ 2 / (e : ℚ) ^ 2 := by
    intro e he
    have he0 : (0 : ℚ) < e := by exact_mod_cast (Nat.two_pow_pos t).trans_le (hE e he)
    have h4 : 4 * ((2 ^ t : ℕ) : ℚ) ^ 2 = 4 ^ (t + 1) := by
      push_cast; rw [← pow_mul, pow_succ, show (2 : ℚ) ^ (t * 2) = 4 ^ t by
        rw [mul_comm, pow_mul]; norm_num]; ring
    rw [h4]
    calc ∑ j ∈ Jt with δ j = e, ρ j
        ≤ ∑ j ∈ Jt with δ j = e, (4 : ℚ) ^ (t + 1) / (e : ℚ) ^ 2 * (ρ j * 4 ^ ub (α j) (β j)) := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hj1, hje⟩ := mem_filter.1 hj
          obtain ⟨hjJ, hjt⟩ := mem_filter.1 hj1
          have hsq := sq_le_four_pow hjt (hδ j hjJ hjt).2.1
          rw [hje] at hsq
          have hr := hρ j (hJ hjJ)
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hsq hr]
      _ = (4 : ℚ) ^ (t + 1) / (e : ℚ) ^ 2 * ∑ j ∈ Jt with δ j = e, ρ j * 4 ^ ub (α j) (β j) := by
          rw [mul_sum]
      _ ≤ (4 : ℚ) ^ (t + 1) / (e : ℚ) ^ 2 *
            ∑ j ∈ I with b j = pos e ∧ sc (α j) (β j) = t, ρ j * 4 ^ ub (α j) (β j) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
            fun j hj _ => mul_nonneg (hρ j (mem_filter.1 hj).1) (by positivity)) (by positivity)
          intro j hj
          obtain ⟨hj1, hje⟩ := mem_filter.1 hj
          obtain ⟨hjJ, hjt⟩ := mem_filter.1 hj1
          refine mem_filter.2 ⟨hJ hjJ, ?_, hjt⟩
          rw [(hδ j hjJ hjt).2.2, hje]
      _ ≤ (4 : ℚ) ^ (t + 1) / (e : ℚ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (hH _ _) (by positivity)
      _ = _ := mul_one _
  calc ∑ e ∈ E, ∑ j ∈ Jt with δ j = e, ρ j
      ≤ ∑ e ∈ E, 4 * ((2 ^ t : ℕ) : ℚ) ^ 2 / (e : ℚ) ^ 2 := sum_le_sum hfib
    _ = 4 * ∑ e ∈ E, ((2 ^ t : ℕ) : ℚ) ^ 2 / (e : ℚ) ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
    _ ≤ 4 * 2 := by
        refine mul_le_mul_of_nonneg_left (spaced_sum E (2 ^ t) (by positivity) hE ?_)
          (by norm_num)
        intro e he e' he' hlt
        obtain ⟨j, hj, rfl⟩ := mem_image.1 he
        obtain ⟨j', hj', rfl⟩ := mem_image.1 he'
        obtain ⟨hjJ, hjt⟩ := mem_filter.1 hj
        obtain ⟨hjJ', hjt'⟩ := mem_filter.1 hj'
        exact hsp j hjJ j' hjJ' hjt hjt' hlt
    _ = 8 := by norm_num

/-- **The abstract Gram bound.** Laminar pairs (`hL`: a pair's breakpoints never fall strictly
inside a finer pair's support except at its boundary) with weights `ρ ≥ 0` whose total
`Σ ρ·4^u` per boundary and bucket is `≤ 1` (`hH`) satisfy
`Σ_i ρ_i ⟨f, Φ_i⟩² / m_i ≤ 456 ‖f‖²`. -/
theorem gram_bound (I : Finset ι) (X : Finset ℕ) (f : ℕ → ℚ) (b α β n : ι → ℕ) (ρ : ι → ℚ)
    (hα : ∀ i ∈ I, 0 < α i ∧ α i ≤ b i) (hβ : ∀ i ∈ I, 0 < β i)
    (hX : ∀ i ∈ I, Ico (b i - α i) (b i + β i) ⊆ X)
    (hL : ∀ i ∈ I, ∀ j ∈ I, n i ≤ n j → ∀ c, (c = b j - α j ∨ c = b j ∨ c = b j + β j) →
      b i - α i < c → c < b i + β i → c = b i)
    (hρ : ∀ i ∈ I, 0 ≤ ρ i)
    (hH : ∀ c t, ∑ j ∈ I with b j = c ∧ sc (α j) (β j) = t, ρ j * 4 ^ ub (α j) (β j) ≤ 1) :
    ∑ i ∈ I, ρ i * (∑ x ∈ X, f x * phi (b i) (α i) (β i) x) ^ 2 / ((min (α i) (β i) : ℕ) : ℚ) ≤
      456 * ∑ x ∈ X, f x ^ 2 := by
  have hmpos : ∀ i ∈ I, (0 : ℚ) < ((min (α i) (β i) : ℕ) : ℚ) := fun i hi => by
    have := (hα i hi).1; have := hβ i hi
    exact_mod_cast (lt_min (hα i hi).1 (hβ i hi))
  refine schur I X (fun i => phi (b i) (α i) (β i)) f ρ (fun i => ((min (α i) (β i) : ℕ) : ℚ))
    (fun i => (3 / 4) ^ sc (α i) (β i)) hρ hmpos (fun i _ => by positivity) 456 (by norm_num) ?_
  intro i hi
  set mi := min (α i) (β i) with hmi
  set s := sc (α i) (β i) with hs
  set G : ι → ℚ := fun j =>
    2 * ((min mi (min (α j) (β j)) : ℕ) : ℚ) * ρ j * (3 / 4) ^ sc (α j) (β j) with hG
  have hG0 : ∀ j ∈ I, 0 ≤ G j := fun j hj => by
    have := hρ j hj; simp only [hG]; positivity
  -- Gram entries and their vanishing
  set M : ι → ℚ := fun j => ∑ x ∈ X, phi (b i) (α i) (β i) x * phi (b j) (α j) (β j) x with hM
  have hMle : ∀ j ∈ I, |M j| * (ρ j * (3 / 4) ^ sc (α j) (β j)) ≤ G j := by
    intro j hj
    have h1 := gram_le (X := X) (b := b i) (hα i hi).1 (hβ i hi) (hα j hj).1 (hβ j hj) (hα j hj).2 (hX j hj)
    have h2 := gram_le (X := X) (b := b j) (hα j hj).1 (hβ j hj) (hα i hi).1 (hβ i hi) (hα i hi).2 (hX i hi)
    have e : ∑ x ∈ X, phi (b j) (α j) (β j) x * phi (b i) (α i) (β i) x = M j :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [e] at h2
    have hmin : |M j| ≤ 2 * ((min mi (min (α j) (β j)) : ℕ) : ℚ) := by
      rw [Nat.cast_min, mul_min_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 2)]
      exact le_min h2 h1
    have hq : 0 ≤ ρ j * (3 / 4 : ℚ) ^ sc (α j) (β j) := mul_nonneg (hρ j hj) (by positivity)
    simp only [hG]
    nlinarith [mul_le_mul_of_nonneg_right hmin hq]
  have hzero : ∀ j ∈ I, ¬ b j = b i - α i → ¬ b j = b i → ¬ b j = b i + β i →
      ¬ b j - α j = b i → ¬ b j + β j = b i → M j = 0 := by
    intro j hj c1 c2 c3 c4 c5
    rcases le_total (n i) (n j) with h | h
    · exact gram_zero (hα i hi).1 (hβ i hi) (hα i hi).2 (hX i hi) (hL i hi j hj h)
        (by omega)
    · have := gram_zero (X := X) (hα j hj).1 (hβ j hj) (hα j hj).2 (hX j hj) (hL j hj i hi h)
        (by omega)
      rw [← this]; exact sum_congr rfl fun x _ => mul_comm _ _
  have hpt : ∀ j ∈ I, |M j| * (ρ j * (3 / 4) ^ sc (α j) (β j)) ≤
      ((if b j = b i - α i then G j else 0) + (if b j = b i then G j else 0) +
        (if b j = b i + β i then G j else 0)) +
      ((if b j - α j = b i then G j else 0) + (if b j + β j = b i then G j else 0)) := by
    intro j hj
    have h0 := hG0 j hj
    have hle := hMle j hj
    by_cases hz : M j = 0
    · rw [hz, abs_zero, zero_mul]
      split_ifs <;> linarith
    · split_ifs <;>
        first
        | linarith
        | exact absurd (hzero j hj ‹_› ‹_› ‹_› ‹_› ‹_›) hz
  -- the five families
  have hm := lt_two_pow_sc (α i) (β i)
  have hpoint : ∀ c, ∑ j ∈ I with b j = c, G j ≤ 24 * 1 * (3 / 2) ^ s := by
    intro c
    refine bucket_sum _ α β ρ mi s hm (fun j hj => hρ j (mem_filter.1 hj).1) 1 (by norm_num)
      fun t => ?_
    rw [filter_filter]
    refine (sum_le_sum fun j hj => ?_).trans (hH c t)
    have := hρ j (mem_filter.1 hj).1
    have : (1 : ℚ) ≤ 4 ^ ub (α j) (β j) := one_le_pow₀ (by norm_num)
    nlinarith
  have hright : ∑ j ∈ I with b j - α j = b i, G j ≤ 24 * 8 * (3 / 2) ^ s := by
    refine bucket_sum _ α β ρ mi s hm (fun j hj => hρ j (mem_filter.1 hj).1) 8 (by norm_num)
      fun t => ?_
    refine shift_sum I _ (filter_subset _ I) b α β ρ t α (fun e => b i + e) hρ hH ?_ ?_
    · intro j hj hjt
      obtain ⟨hjI, hjb⟩ := mem_filter.1 hj
      have := two_pow_sc_le (hα j hjI).1 (hβ j hjI)
      rw [hjt] at this
      have := (hα j hjI).2
      exact ⟨(by assumption : 2 ^ t ≤ min (α j) (β j)).trans (min_le_left _ _),
        le_max_left _ _, by omega⟩
    · intro j hj j' hj' hjt hjt' hlt
      obtain ⟨hjI, hjb⟩ := mem_filter.1 hj
      obtain ⟨hjI', hjb'⟩ := mem_filter.1 hj'
      have a1 := (hα j hjI).2; have a2 := (hα j' hjI').2
      have := spacing I b α β n hα hβ hL hjI hjI' (hjt.trans hjt'.symm) (by omega)
      rw [hjt] at this; omega
  have hleft : ∑ j ∈ I with b j + β j = b i, G j ≤ 24 * 8 * (3 / 2) ^ s := by
    refine bucket_sum _ α β ρ mi s hm (fun j hj => hρ j (mem_filter.1 hj).1) 8 (by norm_num)
      fun t => ?_
    refine shift_sum I _ (filter_subset _ I) b α β ρ t β (fun e => b i - e) hρ hH ?_ ?_
    · intro j hj hjt
      obtain ⟨hjI, hjb⟩ := mem_filter.1 hj
      have := two_pow_sc_le (hα j hjI).1 (hβ j hjI)
      rw [hjt] at this
      exact ⟨this.trans (min_le_right _ _), le_max_right _ _, by omega⟩
    · intro j hj j' hj' hjt hjt' hlt
      obtain ⟨hjI, hjb⟩ := mem_filter.1 hj
      obtain ⟨hjI', hjb'⟩ := mem_filter.1 hj'
      have := spacing I b α β n hα hβ hL hjI' hjI (hjt'.trans hjt.symm) (by omega)
      rw [hjt'] at this; omega
  -- assemble
  have hsum : ∑ j ∈ I, |M j| * (ρ j * (3 / 4) ^ sc (α j) (β j)) ≤
      (∑ j ∈ I with b j = b i - α i, G j + ∑ j ∈ I with b j = b i, G j +
        ∑ j ∈ I with b j = b i + β i, G j) +
      (∑ j ∈ I with b j - α j = b i, G j + ∑ j ∈ I with b j + β j = b i, G j) := by
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    simp only [sum_add_distrib, sum_filter]
  have hfin : ((3 : ℚ) / 2) ^ s ≤ ((mi : ℕ) : ℚ) * (3 / 4) ^ s := by
    have h2 : ((2 ^ s : ℕ) : ℚ) ≤ ((mi : ℕ) : ℚ) := by
      exact_mod_cast two_pow_sc_le (hα i hi).1 (hβ i hi)
    have e : ((3 : ℚ) / 2) ^ s = ((2 ^ s : ℕ) : ℚ) * (3 / 4) ^ s := by
      push_cast; rw [← mul_pow]; norm_num
    rw [e]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have := hpoint (b i - α i); have := hpoint (b i); have := hpoint (b i + β i)
  calc ∑ j ∈ I, |M j| * (ρ j * (3 / 4) ^ sc (α j) (β j))
      ≤ 456 * (3 / 2) ^ s := by linarith
    _ ≤ 456 * (((mi : ℕ) : ℚ) * (3 / 4) ^ s) := by linarith
    _ = _ := by ring

end Abstract

/-! ### Counting for the `h(h+1)` weights -/

/-- With `h_d = #{d' ∈ S : d' ≤ d}`, `Σ_{d ∈ S} 1/(h_d(h_d+1)) = 1 − 1/(|S|+1) ≤ 1`. -/
lemma harmonic_count (S : Finset ℕ) :
    ∑ d ∈ S, (1 : ℚ) / (((S.filter (· ≤ d)).card : ℚ) * ((S.filter (· ≤ d)).card + 1)) ≤
      1 - 1 / (S.card + 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [sum_insert hna]
    have e1 : ∀ d ∈ s, (insert a s).filter (· ≤ d) = s.filter (· ≤ d) := by
      intro d hd
      have : ¬ a ≤ d := by have := ha d hd; omega
      simp only [filter_insert, this, ↓reduceIte]
    have e2 : (insert a s).filter (· ≤ a) = insert a s :=
      filter_true_of_mem fun x hx => by
        rcases mem_insert.1 hx with rfl | h
        · exact le_rfl
        · exact (ha x h).le
    rw [sum_congr rfl fun d hd => by rw [e1 d hd], e2, card_insert_of_notMem hna]
    have hm : (0 : ℚ) < s.card + 1 := by positivity
    have : (1 : ℚ) / ((((s.card + 1 : ℕ)) : ℚ) * ((s.card + 1 : ℕ) + 1)) =
        1 / (s.card + 1) - 1 / (s.card + 1 + 1) := by
      push_cast; field_simp; ring
    rw [this]; push_cast; linarith

/-! ### The Kolakoski instance -/

open Tgt

/-- The adjacent pairs of age `d` as a `Finset`. -/
def adjF (r d k : ℕ) : Finset ℕ := Ico (u (r - d - k)) (u (r - d - k) + (N (r - d - k) - 1))

lemma mem_adj_iff {r d k z : ℕ} : z ∈ adj r d k ↔ z ∈ adjF r d k := by
  rw [adj, adjF, List.mem_range'_1, mem_Ico]

lemma gramD_eq (r d k : ℕ) : gramD r d k = ∑ z ∈ adjF r d k, gramPair r d k z := by
  rw [gramD, adj, sum_range'_eq, adjF, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

lemma TL_le_P (n z : ℕ) : TL n z ≤ P^[n] (z + 1) := by rw [TL_eq]; omega

lemma P_sub_TL (n z : ℕ) : P^[n] (z + 1) - TL n z = P^[n] z := by
  rw [TL_eq]; have := Piter_strictMono_sr n (show z < z + 1 by omega); omega

lemma P_add_TL (n z : ℕ) : P^[n] (z + 1) + TL n (z + 1) = P^[n] (z + 2) := by
  rw [TL_eq, show z + 1 + 1 = z + 2 by rfl]; have := Piter_strictMono_sr n (show z + 1 < z + 2 by omega); omega

lemma sum_TD0 (n a : ℕ) : ∑ x ∈ Ico (P^[n] a) (P^[n] (a + 1)), (TD 0 x : ℚ) = TD n a := by
  have h := d_seg_split 0 (Piter_strictMono_sr n (show a < a + 1 by omega)).le
  simp only [Function.iterate_zero, id] at h
  rw [TD_eq]; exact_mod_cast h.symm

/-- The pair's inner product with the terminal tile discrepancies. -/
lemma pair_inner {X : Finset ℕ} (n z : ℕ) (hX : Ico (P^[n] z) (P^[n] (z + 2)) ⊆ X) :
    ∑ x ∈ X, (TD 0 x : ℚ) * phi (P^[n] (z + 1)) (TL n z) (TL n (z + 1)) x =
      ((min (TL n z) (TL n (z + 1)) : ℕ) : ℚ) * (bm n z - bm n (z + 1)) := by
  set b := P^[n] (z + 1)
  have e1 := P_sub_TL n z
  have e2 := P_add_TL n z
  rw [← e1, ← e2] at hX
  rw [sum_phi_sub hX, ← sum_Ico_consecutive _ (Nat.sub_le b _) (Nat.le_add_right b _)]
  have h1 : ∑ x ∈ Ico (b - TL n z) b, (TD 0 x : ℚ) * phi b (TL n z) (TL n (z + 1)) x =
      ∑ x ∈ Ico (b - TL n z) b, (TD 0 x : ℚ) * (((min (TL n z) (TL n (z + 1)) : ℕ) : ℚ) / TL n z) :=
    sum_congr rfl fun x hx => by rw [phi_left (mem_Ico.1 hx).1 (mem_Ico.1 hx).2]
  have h2 : ∑ x ∈ Ico b (b + TL n (z + 1)), (TD 0 x : ℚ) * phi b (TL n z) (TL n (z + 1)) x =
      ∑ x ∈ Ico b (b + TL n (z + 1)), (TD 0 x : ℚ) *
        -(((min (TL n z) (TL n (z + 1)) : ℕ) : ℚ) / TL n (z + 1)) :=
    sum_congr rfl fun x hx => by rw [phi_right (mem_Ico.1 hx).1 (mem_Ico.1 hx).2]
  rw [h1, h2, ← sum_mul, ← sum_mul, e1, e2, sum_TD0, show z + 2 = z + 1 + 1 by rfl, sum_TD0]
  unfold bm; ring

lemma gramPair_eq (r d k z : ℕ) {X : Finset ℕ}
    (hX : Ico (P^[d + k] z) (P^[d + k] (z + 2)) ⊆ X) :
    gramPair r d k z = rho r d k z *
      (∑ x ∈ X, (TD 0 x : ℚ) * phi (P^[d + k] (z + 1)) (TL (d + k) z) (TL (d + k) (z + 1)) x) ^ 2 /
        ((min (TL (d + k) z) (TL (d + k) (z + 1)) : ℕ) : ℚ) := by
  rw [pair_inner _ _ hX, gramPair, Nat.cast_min]
  have : (0 : ℚ) < min (TL (d + k) z : ℚ) (TL (d + k) (z + 1)) :=
    lt_min (TL_pos_q _ _) (TL_pos_q _ _)
  field_simp

lemma u_lt_succ (q : ℕ) : u q < u (q + 1) := by have := N_pos q; unfold N at this; omega

lemma supp_sub {r d k z : ℕ} (hd : d + k ≤ r) (hz : z ∈ adjF r d k) :
    Ico (P^[d + k] z) (P^[d + k] (z + 2)) ⊆ row r := by
  have hr := row_eq_Ico (d + k) (r - d - k)
  rw [show r - d - k + (d + k) = r by omega] at hr
  rw [hr]
  obtain ⟨h1, h2⟩ := mem_Ico.1 hz
  have hN : N (r - d - k) = u (r - d - k + 1) - u (r - d - k) := rfl
  have := u_lt_succ (r - d - k)
  have m := (Piter_strictMono_sr (d + k)).monotone
  exact Ico_subset_Ico (m h1) (m (by omega))

/-- Laminarity of the pair family at different ages. -/
lemma laminar {n n' z z' c : ℕ} (hn : n ≤ n')
    (hc : c = P^[n'] (z' + 1) - TL n' z' ∨ c = P^[n'] (z' + 1) ∨
      c = P^[n'] (z' + 1) + TL n' (z' + 1))
    (h1 : P^[n] (z + 1) - TL n z < c) (h2 : c < P^[n] (z + 1) + TL n (z + 1)) :
    c = P^[n] (z + 1) := by
  rw [P_sub_TL] at h1 hc; rw [P_add_TL] at h2 hc
  obtain ⟨w, rfl⟩ : ∃ w, c = P^[n] w := by
    refine ⟨P^[n' - n] (if c = P^[n'] z' then z' else if c = P^[n'] (z' + 1) then z' + 1
      else z' + 2), ?_⟩
    rw [← Function.iterate_add_apply, show n + (n' - n) = n' by omega]
    split_ifs with a b
    · exact a
    · exact b
    · rcases hc with h | h | h
      · exact absurd h a
      · exact absurd h b
      · exact h
  have sm := Piter_strictMono_sr n
  rw [sm.lt_iff_lt] at h1 h2
  rw [show w = z + 1 by omega]

/-- `ρ · 4^u = 1/(h(h+1))`. -/
lemma rho_mul (r d k z : ℕ) :
    rho r d k z * 4 ^ ub (TL (d + k) z) (TL (d + k) (z + 1)) =
      1 / ((appear r k d (bdryOf d k z) : ℚ) * (appear r k d (bdryOf d k z) + 1)) := by
  unfold rho ub
  simp only [bucket]
  rw [one_div, one_div, mul_comm, ← div_eq_mul_inv, div_mul_cancel_left₀ (by positivity)]

lemma appear_eq (r k : ℕ) (bs : ℕ × ℕ) (d : ℕ) :
    appear r k d bs = ((Icc 1 d).filter fun d' =>
      (adj r d' k).any (fun z => bdryOf d' k z == bs) = true).card := by
  unfold appear
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range'_concat, List.filter_append, List.length_append, ih,
      ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ d + 1), filter_insert]
    rw [show 1 + 1 * d = d + 1 by omega]
    have hn : d + 1 ∉ Icc 1 d := by simp
    by_cases h : (adj r (d + 1) k).any (fun z => bdryOf (d + 1) k z == bs) = true
    · simp only [h, ↓reduceIte]
      rw [card_insert_of_notMem (fun hm => hn (mem_filter.1 hm).1)]
      simp [h]
    · simp only [h]
      simp only [Bool.not_eq_true] at h
      simp [h]

/-- **`hH` for the Kolakoski pairs.** -/
lemma hH_kol (r k c t : ℕ) :
    ∑ j ∈ ((Icc 1 (r / 4 - k)).sigma fun d => adjF r d k) with
        P^[j.1 + k] (j.2 + 1) = c ∧ sc (TL (j.1 + k) j.2) (TL (j.1 + k) (j.2 + 1)) = t,
      rho r j.1 k j.2 * 4 ^ ub (TL (j.1 + k) j.2) (TL (j.1 + k) (j.2 + 1)) ≤ 1 := by
  set D := r / 4 - k
  set Q : ℕ → Prop := fun d => (adj r d k).any (fun z => bdryOf d k z == (c, t)) = true
  set S := (Icc 1 D).filter Q
  set g : ℕ → ℚ := fun d =>
    1 / ((appear r k d (c, t) : ℚ) * (appear r k d (c, t) + 1))
  have hg0 : ∀ d, 0 ≤ g d := fun d => by simp only [g]; positivity
  have hbd : ∀ d z, (P^[d + k] (z + 1) = c ∧ sc (TL (d + k) z) (TL (d + k) (z + 1)) = t) ↔
      bdryOf d k z = (c, t) := by
    intro d z; simp [bdryOf, sc, bucket, Prod.ext_iff]
  rw [sum_filter, sum_sigma]
  have hper : ∀ d ∈ Icc 1 D, ∑ z ∈ adjF r d k,
      (if P^[d + k] (z + 1) = c ∧ sc (TL (d + k) z) (TL (d + k) (z + 1)) = t then
        rho r d k z * 4 ^ ub (TL (d + k) z) (TL (d + k) (z + 1)) else 0) ≤
      if Q d then g d else 0 := by
    intro d _
    rw [← sum_filter]
    set F := (adjF r d k).filter fun z =>
      P^[d + k] (z + 1) = c ∧ sc (TL (d + k) z) (TL (d + k) (z + 1)) = t
    have hval : ∀ z ∈ F, rho r d k z * 4 ^ ub (TL (d + k) z) (TL (d + k) (z + 1)) = g d := by
      intro z hz
      rw [rho_mul, (hbd d z).1 (mem_filter.1 hz).2]
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
    have hcard : F.card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      have := ((mem_filter.1 ha).2.1).trans (mem_filter.1 hb).2.1.symm
      have := (Piter_strictMono_sr (d + k)).injective this
      omega
    rcases Nat.eq_zero_or_pos F.card with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; split_ifs <;> simp [hg0 d]
    · obtain ⟨z, hz⟩ := card_pos.1 hpos
      have hQ : Q d := by
        simp only [Q, List.any_eq_true, beq_iff_eq]
        exact ⟨z, mem_adj_iff.2 (mem_filter.1 hz).1, (hbd d z).1 (mem_filter.1 hz).2⟩
      simp only [hQ, ↓reduceIte]
      have : (F.card : ℚ) ≤ 1 := by exact_mod_cast hcard
      nlinarith [hg0 d]
  calc _ ≤ ∑ d ∈ Icc 1 D, (if Q d then g d else 0) := sum_le_sum hper
    _ = ∑ d ∈ S, g d := by rw [sum_filter]
    _ = ∑ d ∈ S, (1 : ℚ) / (((S.filter (· ≤ d)).card : ℚ) * ((S.filter (· ≤ d)).card + 1)) := by
        refine sum_congr rfl fun d hd => ?_
        have hdD := (mem_Icc.1 (mem_filter.1 hd).1).2
        have : (Icc 1 d).filter Q = S.filter (· ≤ d) := by
          ext x
          simp only [S, mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨a, b⟩, q⟩; exact ⟨⟨⟨a, b.trans hdD⟩, q⟩, b⟩
          · rintro ⟨⟨⟨a, -⟩, q⟩, b⟩; exact ⟨⟨a, b⟩, q⟩
        simp only [g, appear_eq, Q] at this ⊢
        rw [this]
    _ ≤ 1 - 1 / (S.card + 1) := harmonic_count S
    _ ≤ 1 := by have : (0 : ℚ) ≤ 1 / (S.card + 1) := by positivity
                linarith

lemma sum_TD0_sq_le (r : ℕ) : ∑ x ∈ row r, (TD 0 x : ℚ) ^ 2 ≤ N r := by
  calc ∑ x ∈ row r, (TD 0 x : ℚ) ^ 2 ≤ ∑ x ∈ row r, (1 : ℚ) := by
        refine sum_le_sum fun x _ => ?_
        have h := abs_TD_le 0 x
        rw [TL_eq] at h
        simp only [Function.iterate_zero, id] at h
        have h' : |(TD 0 x : ℚ)| ≤ 1 := by
          rw [show x + 1 - x = 1 by omega] at h; exact_mod_cast h
        exact (sq_le_one_iff_abs_le_one _).2 h'
    _ = N r := by rw [sum_const, card_row, nsmul_eq_mul, mul_one]

/-- **The Gram bound**: `Σ_{d ≤ H−k} Gram_d ≤ 456 N_r ≤ 500 N_r`. -/
theorem gramBound (k : ℕ) : GramBound k := by
  intro r
  set D := r / 4 - k
  set I := (Icc 1 D).sigma fun d => adjF r d k
  have hdk : ∀ i ∈ I, i.1 + k ≤ r := fun i hi => by
    have := mem_Icc.1 (mem_sigma.1 hi).1; omega
  have hsupp : ∀ i ∈ I, Ico (P^[i.1 + k] i.2) (P^[i.1 + k] (i.2 + 2)) ⊆ row r :=
    fun i hi => supp_sub (hdk i hi) (mem_sigma.1 hi).2
  have e : ∑ d ∈ Icc 1 D, gramD r d k = ∑ i ∈ I, rho r i.1 k i.2 *
      (∑ x ∈ row r, (TD 0 x : ℚ) *
        phi (P^[i.1 + k] (i.2 + 1)) (TL (i.1 + k) i.2) (TL (i.1 + k) (i.2 + 1)) x) ^ 2 /
        ((min (TL (i.1 + k) i.2) (TL (i.1 + k) (i.2 + 1)) : ℕ) : ℚ) := by
    rw [sum_sigma]
    refine sum_congr rfl fun d hd => ?_
    rw [gramD_eq]
    exact sum_congr rfl fun z hz => gramPair_eq r d k z (hsupp ⟨d, z⟩ (mem_sigma.2 ⟨hd, hz⟩))
  rw [e]
  have hG := gram_bound I (row r) (fun x => (TD 0 x : ℚ))
    (fun i => P^[i.1 + k] (i.2 + 1)) (fun i => TL (i.1 + k) i.2)
    (fun i => TL (i.1 + k) (i.2 + 1)) (fun i => i.1 + k) (fun i => rho r i.1 k i.2)
    (fun i _ => ⟨TL_pos _ _, TL_le_P _ _⟩) (fun i _ => TL_pos _ _)
    (fun i hi => by
      have := hsupp i hi
      rwa [← P_sub_TL, ← P_add_TL] at this)
    (fun i _ j _ hn c hc h1 h2 => laminar hn hc h1 h2)
    (fun i _ => rho_nonneg _ _ _ _) (hH_kol r k)
  refine hG.trans ?_
  have := sum_TD0_sq_le r
  have : (0 : ℚ) ≤ N r := by positivity
  linarith

/-- **keane-criteria, Theorem 13, last statement**:
`Z_r → ∞` implies Keane's conjecture. -/
theorem keane_of_Z' (h : ZDiverges) : Keane :=
  keane_of_Z_of_gram (fun k _ => gramBound k) h

end Gram
end Kol
