/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MqBand

/-!
# One band: the choice of starts and the transfer to sites

For `results/discrepancy/mean-square`, Section 3 (Steps 3 and 4) in the form of Section 7.2.
The result is `band`, the inequality (2) of the note.
-/

namespace Kol
namespace Mq

open Finset

variable (T : Tow)

/-! ### Step 4 -/

lemma sum_steps {F : ℕ → ℕ} (hF : StrictMono F) (φ : ℕ → ℝ) (x L : ℕ) :
    ∑ y ∈ Ico (F x) (F (x+L)), φ y = ∑ i ∈ range L, ∑ y ∈ Ico (F (x+i)) (F (x+i+1)), φ y := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ← ih, ← add_assoc,
      sum_Ico_consecutive _ (hF.monotone (by omega)) (hF.monotone (by omega))]

/-- Every site is covered at most `L` times by the images of `[x, x+L)`. -/
lemma sum_cover {F : ℕ → ℕ} (hF : StrictMono F) (h0 : F 0 = 0) {φ : ℕ → ℝ} (hφ : ∀ y, 0 ≤ φ y)
    {L M : ℕ} {X : Finset ℕ} (hX : ∀ x ∈ X, x+L ≤ M) :
    ∑ x ∈ X, ∑ y ∈ Ico (F x) (F (x+L)), φ y ≤ L*∑ y ∈ range (F M), φ y := by
  have e := sum_steps hF φ 0 M
  rw [zero_add, h0, Nat.Ico_zero_eq_range] at e
  simp only [zero_add] at e
  rw [sum_congr rfl fun x _ => sum_steps hF φ x L, sum_comm, e]
  calc _ ≤ ∑ _i ∈ range L, ∑ v ∈ range M, ∑ y ∈ Ico (F v) (F (v+1)), φ y := by
        refine sum_le_sum fun i hi => ?_
        have hi := mem_range.1 hi
        exact sum_comp_le (F := fun x => x+i) (φ := fun v => ∑ y ∈ Ico (F v) (F (v+1)), φ y)
          (fun _ _ _ _ h => Nat.add_right_cancel h) (fun x hx => by have := hX x hx; omega)
          fun _ => sum_nonneg fun _ _ => hφ _
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The sum of `φ` over the block number `q`. -/
noncomputable def sb (b Y : ℕ) (φ : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ y ∈ (range Y).filter (fun n => n/b = q), φ y

lemma block_card {b : ℕ} (hb : 0 < b) (s : Finset ℕ) (q : ℕ) :
    (s.filter fun n => n/b = q).card ≤ b := by
  calc _ ≤ (Ico (b*q) (b*q+b)).card := card_le_card fun n hn => by
        have h := (mem_filter.1 hn).2
        subst h
        have := Nat.div_add_mod n b; have := Nat.mod_lt n hb
        rw [mem_Ico]; omega
    _ = b := by simp

lemma sum_sb {b : ℕ} (hb : 0 < b) (Y : ℕ) {φ : ℕ → ℝ} (hφ : ∀ y, 0 ≤ φ y) :
    ∑ z ∈ range Y, sb b Y φ (z/b) ≤ b*∑ y ∈ range Y, φ y := by
  simp only [sb, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hφ y)
  have := block_card hb (range Y) (y/b)
  rw [filter_congr (q := fun n => n/b = y/b) fun n _ => eq_comm]
  exact_mod_cast this

/-- Only the two end blocks contribute to a sum of `h - f`. -/
lemma sum_ends {b Y A B : ℕ} (hb : 0 < b) (f : ℕ → ℝ) (hB : B ≤ Y) :
    (∑ y ∈ Ico A B, (f y - bm b Y f y))^2 ≤ 2*b*(sb b Y (fun y => (f y - bm b Y f y)^2) (A/b)
      + sb b Y (fun y => (f y - bm b Y f y)^2) ((B-1)/b)) := by
  set e := fun y => f y - bm b Y f y with he
  set s := (Ico A B).filter fun y => y/b = A/b ∨ y/b = (B-1)/b with hs
  have h1 : ∑ y ∈ Ico A B, e y = ∑ y ∈ s, e y := by
    rw [← sum_filter_add_sum_filter_not (Ico A B) (fun y => y/b = A/b ∨ y/b = (B-1)/b), ← hs]
    rw [add_eq_left]
    rw [← sum_fiberwise_of_maps_to (t := ((Ico A B).filter fun y =>
      ¬(y/b = A/b ∨ y/b = (B-1)/b)).image fun n => n/b) (g := fun n => n/b)
      fun n hn => mem_image_of_mem _ hn]
    refine sum_eq_zero fun q hq => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hq
    rw [mem_filter, mem_Ico] at hz
    obtain ⟨⟨z1, z2⟩, z3⟩ := hz
    push Not at z3
    have l1 : A/b < z/b := lt_of_le_of_ne (Nat.div_le_div_right z1) (Ne.symm z3.1)
    have l2 : z/b < (B-1)/b := lt_of_le_of_ne (Nat.div_le_div_right (by omega)) z3.2
    rw [← sum_block b Y f (z/b)]
    refine sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [mem_filter, mem_Ico, mem_range]
    constructor
    · rintro ⟨⟨⟨_, _⟩, _⟩, h⟩; exact ⟨by omega, h⟩
    · rintro ⟨_, h⟩
      refine ⟨⟨⟨?_, ?_⟩, by omega⟩, h⟩
      · by_contra hc; push Not at hc
        have := Nat.div_le_div_right (c := b) hc.le; omega
      · by_contra hc; push Not at hc
        have := Nat.div_le_div_right (c := b) (show B-1 ≤ n by omega); omega
  have hsub : s ⊆ (range Y).filter (fun n => n/b = A/b) ∪ (range Y).filter fun n => n/b = (B-1)/b := by
    intro y hy
    rw [hs, mem_filter, mem_Ico] at hy
    simp only [mem_union, mem_filter, mem_range]
    rcases hy.2 with h | h
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, h⟩
  have h2 : (s.card:ℝ) ≤ 2*b := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := block_card hb (range Y) (A/b)
    have := block_card hb (range Y) ((B-1)/b)
    exact_mod_cast (show s.card ≤ 2*b by omega)
  have h3 : ∑ y ∈ s, (e y)^2 ≤ sb b Y (fun y => e y^2) (A/b) + sb b Y (fun y => e y^2) ((B-1)/b) := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans ?_
    rw [sb, sb, ← sum_union_inter]
    have : 0 ≤ ∑ y ∈ (range Y).filter (fun n => n/b = A/b) ∩
      (range Y).filter (fun n => n/b = (B-1)/b), (e y)^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  rw [h1]
  have h4 := sq_sum_le_card_mul_sum_sq (s := s) (f := e)
  have h5 : 0 ≤ ∑ y ∈ s, (e y)^2 := sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ _ := h4
    _ ≤ 2*b*∑ y ∈ s, (e y)^2 := mul_le_mul_of_nonneg_right h2 h5
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma natAbs_le (α : ℝ) : ((⌈α-1/2⌉.natAbs:ℕ):ℝ) ≤ 4*α^2 := by
  set q := ⌈α-1/2⌉ with hq
  have h1 := Int.le_ceil (α-1/2)
  have h2 := Int.ceil_lt_add_one (α-1/2)
  rw [← hq] at h1 h2
  rw [Nat.cast_natAbs, Int.cast_abs]
  rcases lt_trichotomy q 0 with h | h | h
  · have h' : (q:ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · rw [h]; simp; positivity
  · have h' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-- The block means of the heights of row `j` on `[0, F_j(M))`. -/
noncomputable def Tow.f (M b j : ℕ) : ℕ → ℝ := bm b (T.F j M) (T.h j)

/-- `E(f - f⁺)²` for the row `j`. -/
noncomputable def Tow.g (M b b' j : ℕ) : ℝ :=
  mn (T.F j M) fun y => (T.f M b j y - T.f M b' j y)^2

lemma Tow.g_nonneg (M b b' j : ℕ) : 0 ≤ T.g M b b' j :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma start_arith {q E D W b s G : ℝ} (h1 : q ≤ 4*(E+D)^2) (h2 : E^2 ≤ (2*W)^2*(2*b*s))
    (h3 : D^2 ≤ 2*W*G) : q ≤ 64*b*W^2*s + 16*W*G := by
  nlinarith [sq_nonneg (E-D)]

/-- One start and one row. -/
lemma code_le {w : ℝ} {L M b b' j x : ℕ} {ρ : ℕ → ℝ} (hL : 0 < L) (hb : 0 < b)
    (hx : x+L ≤ M) (hlen : (L:ℝ)/2 ≤ w^(4*j)*((T.F j (x+L):ℝ)-T.F j x))
    (hρ : ∀ y ∈ Ico (T.F j x) (T.F j (x+L)), T.f M b' j y = ρ j) :
    ((qc T L ρ j x).natAbs:ℝ) ≤
      64*b*(w^(4*j)/L)^2*(sb b (T.F j M) (fun y => (T.h j y - T.f M b j y)^2) (T.F j x/b)
        + sb b (T.F j M) (fun y => (T.h j y - T.f M b j y)^2) ((T.F j (x+L)-1)/b))
      + 16*(w^(4*j)/L)*∑ y ∈ Ico (T.F j x) (T.F j (x+L)), (T.f M b j y - T.f M b' j y)^2 := by
  have hm := T.F_strictMono j
  have hAB := hm (show x < x+L by omega)
  have hBY := hm.monotone hx
  set A := T.F j x with hA
  set B := T.F j (x+L) with hB
  set ℓ : ℝ := (B:ℝ)-A with hℓ
  have hℓ0 : 0 < ℓ := by rw [hℓ, sub_pos]; exact_mod_cast hAB
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hc : ((Ico A B).card:ℝ) = ℓ := by rw [Nat.card_Ico, Nat.cast_sub hAB.le]
  have hinv : 1/ℓ ≤ 2*(w^(4*j)/L) := by
    rw [div_le_iff₀ hℓ0]
    have : 2*(w^(4*j)/L)*ℓ = 2*(w^(4*j)*ℓ)/L := by ring
    rw [this, le_div_iff₀ hL']; linarith
  set e := fun y => T.h j y - T.f M b j y with he
  set d := fun y => T.f M b j y - T.f M b' j y with hd
  have hα : om T L j x - ρ j = (∑ y ∈ Ico A B, e y)/ℓ + (∑ y ∈ Ico A B, d y)/ℓ := by
    rw [om, ← hA, ← hB, ← hℓ, ← add_div, ← sum_add_distrib, eq_div_iff hℓ0.ne', sub_mul,
      div_mul_cancel₀ _ hℓ0.ne', ← hc, mul_comm (ρ j), ← nsmul_eq_mul, ← sum_const,
      ← sum_sub_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [he, hd]; simp only; rw [hρ y hy]; ring
  have h1 : ((qc T L ρ j x).natAbs:ℝ) ≤ 4*(om T L j x - ρ j)^2 := natAbs_le (om T L j x - ρ j)
  rw [hα] at h1
  have h2 : (∑ y ∈ Ico A B, e y)^2 ≤ 2*b*(sb b (T.F j M) (fun y => (T.h j y - T.f M b j y)^2) (A/b)
      + sb b (T.F j M) (fun y => (T.h j y - T.f M b j y)^2) ((B-1)/b)) := sum_ends hb (T.h j) hBY
  have h3 : ((∑ y ∈ Ico A B, d y)/ℓ)^2 ≤ (1/ℓ)*∑ y ∈ Ico A B, (d y)^2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Ico A B) (f := d)
    rw [hc] at this
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := this
      _ = _ := by field_simp
  have h4 : 0 ≤ ∑ y ∈ Ico A B, (d y)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h5 := mul_le_mul_of_nonneg_right hinv h4
  have h6 : ((∑ y ∈ Ico A B, e y)/ℓ)^2 ≤ (2*(w^(4*j)/L))^2*(∑ y ∈ Ico A B, e y)^2 := by
    rw [div_eq_mul_one_div, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv 2) (sq_nonneg _)
  have h7 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (2*(w^(4*j)/L)))
  exact start_arith h1 (h6.trans h7) (h3.trans h5)

/-- One row, summed over the starts. -/
lemma row_le {w : ℝ} (hw : Root w) {u M b' j : ℕ} {ρ : ℕ → ℕ → ℝ} {X : Finset ℕ}
    (hz : w^(4*j)*T.F j M ≤ 2*M) (hX : ∀ x ∈ X, x+4^u ≤ M)
    (hlen : ∀ x ∈ X, ((4^u:ℕ):ℝ)/2 ≤ w^(4*j)*((T.F j (x+4^u):ℝ)-T.F j x))
    (hρ : ∀ x ∈ X, ∀ y ∈ Ico (T.F j x) (T.F j (x+4^u)), T.f M b' j y = ρ x j) :
    ∑ x ∈ X, ((qc T (4^u) (ρ x) j x).natAbs:ℝ) ≤
      256*M/4^u*(w^(2*j)*V (T.x j) (T.F j M)) + 32*M*T.g M (2^u) b' j := by
  have hm := T.F_strictMono j
  have hL : 0 < 4^u := by positivity
  have hb : 0 < 2^u := by positivity
  set Y := T.F j M with hY
  set φ := fun y => (T.h j y - T.f M (2^u) j y)^2 with hφ
  set E := ∑ y ∈ range Y, φ y with hE
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hEV : E ≤ Y*V (T.x j) Y := bm_le_Vr (2^u) Y (T.h j)
  have s0 : ∀ q, 0 ≤ sb (2^u) Y φ q := fun q => sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ x ∈ X, sb (2^u) Y φ (T.F j x/2^u) ≤ ((2^u:ℕ):ℝ)*E :=
    (sum_comp_le (φ := fun z => sb (2^u) Y φ (z/2^u)) hm.injective.injOn
      (fun x hx => hm (by have := hX x hx; omega)) fun _ => s0 _).trans
      (sum_sb hb Y fun _ => sq_nonneg _)
  have h2 : ∑ x ∈ X, sb (2^u) Y φ ((T.F j (x+4^u)-1)/2^u) ≤ ((2^u:ℕ):ℝ)*E := by
    refine (sum_comp_le (F := fun x => T.F j (x+4^u)-1) (φ := fun z => sb (2^u) Y φ (z/2^u))
      (fun x _ x' _ h => ?_) (fun x hx => ?_) fun _ => s0 _).trans
      (sum_sb hb Y fun _ => sq_nonneg _)
    · have p1 := hm (show 0 < x+4^u by omega)
      have p2 := hm (show 0 < x'+4^u by omega)
      have := hm.injective (a₁ := x+4^u) (a₂ := x'+4^u) (by simp only at h; omega)
      omega
    · have p1 := hm (show 0 < x+4^u by omega)
      have p2 := hm.monotone (hX x hx)
      omega
  have h3 := sum_cover hm (T.F_zero j)
    (φ := fun y => (T.f M (2^u) j y - T.f M b' j y)^2) (fun _ => sq_nonneg _) hX
  have h4 := sum_le_sum fun x hx => code_le T hL hb (hX x hx) (hlen x hx) (hρ x hx)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at h4
  have h5 : ∑ y ∈ range Y, (T.f M (2^u) j y - T.f M b' j y)^2 = Y*T.g M (2^u) b' j := by
    rw [Tow.g, mul_mn']
  rw [← hY, h5] at h3
  have hg := T.g_nonneg M (2^u) b' j
  have hw4 : 0 < w^(4*j) := pow_pos hw.pos _
  have hLr : (0:ℝ) < 4^u := by positivity
  have hbb : ((2:ℝ)^u)*2^u = 4^u := by rw [← mul_pow]; norm_num
  have v0 := V_nonneg (T.x j) Y
  have hw2 := (pow_pos hw.pos (2*j)).le
  have hw42 : w^(4*j) ≤ w^(2*j) :=
    pow_le_pow_of_le_one hw.pos.le (hw.le.trans (by norm_num)) (by omega)
  refine h4.trans (add_le_add ?_ ?_)
  · calc _ ≤ 64*((2^u:ℕ):ℝ)*(w^(4*j)/((4^u:ℕ):ℝ))^2*(((2^u:ℕ):ℝ)*E+((2^u:ℕ):ℝ)*E) := by
          gcongr
      _ = 128*(w^(4*j)*w^(4*j)*E)/4^u := by
          push_cast
          rw [show 64*(2:ℝ)^u*(w^(4*j)/4^u)^2*(2^u*E+2^u*E)
            = 128*(w^(4*j)*w^(4*j)*E)*((2^u*2^u)/(4^u*4^u)) by ring, hbb]
          field_simp
      _ ≤ 128*(w^(2*j)*(2*M*V (T.x j) Y))/4^u := by
          gcongr ?_/_
          have a1 : w^(4*j)*E ≤ 2*M*V (T.x j) Y := by
            calc w^(4*j)*E ≤ w^(4*j)*(Y*V (T.x j) Y) := by gcongr
              _ = w^(4*j)*Y*V (T.x j) Y := by ring
              _ ≤ _ := by gcongr
          have : w^(4*j)*w^(4*j)*E = w^(4*j)*(w^(4*j)*E) := by ring
          rw [this]; gcongr
      _ = _ := by ring
  · calc _ ≤ 16*(w^(4*j)/((4^u:ℕ):ℝ))*(((4^u:ℕ):ℝ)*(Y*T.g M (2^u) b' j)) := by gcongr
      _ = 16*(w^(4*j)*Y)*T.g M (2^u) b' j := by push_cast; field_simp
      _ ≤ 16*(2*M)*T.g M (2^u) b' j := by gcongr
      _ = _ := by ring

/-- **Step 4.** -/
theorem transfer {w : ℝ} (hw : Root w) {u M b' : ℕ} {a : ℝ} {ρ : ℕ → ℕ → ℝ} {X : Finset ℕ}
    (hu : 1 ≤ u) (hM : 0 < M) (ha : 256*a ≤ 4^u)
    (hV : ∑ j ∈ range (64*u), w^(2*j)*V (T.x j) (T.F j M) ≤ a)
    (hz : ∀ j < 64*u, w^(4*j)*T.F j M ≤ 2*M) (hX : ∀ x ∈ X, x+4^u ≤ M)
    (hlen : ∀ x ∈ X, ∀ j < 64*u, ((4^u:ℕ):ℝ)/2 ≤ w^(4*j)*((T.F j (x+4^u):ℝ)-T.F j x))
    (hρ : ∀ x ∈ X, ∀ j < 64*u, ∀ y ∈ Ico (T.F j x) (T.F j (x+4^u)), T.f M b' j y = ρ x j)
    (hq : ∀ x ∈ X, 4*u ≤ ∑ j ∈ range (64*u), (qc T (4^u) (ρ x) j x).natAbs)
    (hc : (M:ℝ)/2 ≤ X.card) :
    ((64*u:ℕ):ℝ)/2048 ≤ ∑ j ∈ range (64*u), T.g M (2^u) b' j := by
  have h1 : (4*u:ℝ)*X.card ≤ ∑ x ∈ X, ∑ j ∈ range (64*u), ((qc T (4^u) (ρ x) j x).natAbs:ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => by exact_mod_cast hq x hx
  rw [sum_comm] at h1
  have h2 := h1.trans (sum_le_sum fun j hj => row_le T hw (hz j (mem_range.1 hj)) hX
    (fun x hx => hlen x hx j (mem_range.1 hj)) fun x hx => hρ x hx j (mem_range.1 hj))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have h3 : 256*(M:ℝ)/4^u*∑ j ∈ range (64*u), w^(2*j)*V (T.x j) (T.F j M) ≤ M := by
    calc _ ≤ 256*(M:ℝ)/4^u*a := by gcongr
      _ = M*(256*a)/4^u := by ring
      _ ≤ M := by rw [div_le_iff₀ (by positivity)]; gcongr
  have h4 : 2*u*(M:ℝ) ≤ (4*u:ℝ)*X.card := by nlinarith
  have h5 : (M:ℝ)*(2*u) ≤ M*(1+32*∑ j ∈ range (64*u), T.g M (2^u) b' j) := by linarith
  have h6 := le_of_mul_le_mul_left h5 hM'
  push_cast; linarith

/-! ### Step 3 -/

/-- Chunks that some row cuts by a block end: at most two for each block end. -/
lemma cut_card {F : ℕ → ℕ} (hF : StrictMono F) {t L N M b' : ℕ} (ht : 0 < t) (hL : L ≤ t)
    (hN : ∀ m < N, m*t+2*t ≤ M) :
    ((range N).filter fun m => F (m*t)/b' ≠ (F (m*t+t+L)-1)/b').card ≤ 2*(F M/b') := by
  set D := (range N).filter fun m => F (m*t)/b' ≠ (F (m*t+t+L)-1)/b' with hD
  set e := fun m => (F (m*t+t+L)-1)/b' with he
  have hlt : ∀ m ∈ D, F (m*t)/b' < e m := fun m hm => by
    have h := (mem_filter.1 hm).2
    have := hF (show m*t < m*t+t+L by omega)
    exact lt_of_le_of_ne (Nat.div_le_div_right (by omega)) h
  have h1 : D.card ≤ 2*(D.image e).card := by
    refine card_le_mul_card_image D 2 fun q hq => ?_
    rcases (D.filter fun m => e m = q).eq_empty_or_nonempty with h | h
    · rw [h]; simp
    · set m0 := (D.filter fun m => e m = q).min' h with hm0
      have g0 := mem_filter.1 (min'_mem _ h)
      rw [← hm0] at g0
      calc _ ≤ (({m0, m0+1} : Finset ℕ)).card := card_le_card fun m hm => by
            have g := mem_filter.1 hm
            have hle : m0 ≤ m := min'_le _ _ hm
            by_contra hc
            simp only [mem_insert, mem_singleton, not_or] at hc
            have h2 : m0+2 ≤ m := by omega
            have h3 : m0*t+t+L ≤ m*t := by nlinarith
            have h4 := Nat.div_le_div_right (c := b') (show F (m0*t+t+L)-1 ≤ F (m*t) by
              have := hF.monotone h3; omega)
            have h5 := hlt m g.1
            have h6 : e m0 ≤ F (m*t)/b' := h4
            omega
        _ ≤ 2 := card_le_two
  have h2 : (D.image e).card ≤ F M/b' := by
    calc _ ≤ (Icc 1 (F M/b')).card := card_le_card fun q hq => by
          obtain ⟨m, hm, rfl⟩ := mem_image.1 hq
          have := hlt m hm
          have h3 := hN m (mem_range.1 (mem_filter.1 hm).1)
          have h4 := hF.monotone (show m*t+t+L ≤ M by omega)
          have h5 : e m ≤ F M/b' := Nat.div_le_div_right (by omega)
          exact mem_Icc.2 ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) this), h5⟩
      _ = _ := by simp
  omega

lemma filter_shift_card (s o : Finset ℕ) (L : ℕ) :
    (s.filter fun x => x+L ∈ o).card ≤ o.card :=
  card_le_card_of_injOn (fun x => x+L) (fun _ hx => (mem_filter.1 hx).2)
    fun _ _ _ _ h => Nat.add_right_cancel h

lemma filter_ex_card (s : Finset ℕ) (I : ℕ) (P : ℕ → ℕ → Prop) [∀ j x, Decidable (P j x)] :
    (s.filter fun x => ∃ j < I, P j x).card ≤ ∑ j ∈ range I, (s.filter (P j)).card := by
  refine (card_le_card fun x hx => ?_).trans card_biUnion_le
  obtain ⟨h1, j, h2, h3⟩ := mem_filter.1 hx
  exact mem_biUnion.2 ⟨j, mem_range.2 h2, mem_filter.2 ⟨h1, h3⟩⟩

lemma fiber_card {N t : ℕ} (ht : 0 < t) (P : ℕ → Prop) [DecidablePred P] (D : Finset ℕ) {K : ℕ}
    (hD : ∀ x < N*t, P x → x/t ∈ D)
    (h : ∀ m ∈ D, ((Ico (m*t) (m*t+t)).filter P).card ≤ K) :
    ((range (N*t)).filter P).card ≤ D.card*K := by
  rw [card_eq_sum_card_fiberwise (t := D) (f := fun x => x/t) fun x hx =>
    hD x (mem_range.1 (mem_filter.1 hx).1) (mem_filter.1 hx).2]
  refine (sum_le_sum (g := fun _ => K) fun m hm => (card_le_card fun x hx => ?_).trans
    (h m hm)).trans (by rw [sum_const, smul_eq_mul])
  simp only [mem_filter] at hx ⊢
  obtain ⟨⟨_, h2⟩, h3⟩ := hx
  have h4 := Nat.mod_lt x ht
  have := Nat.div_add_mod x t
  rw [h3, mul_comm] at this
  exact ⟨mem_Ico.2 (by omega), h2⟩

/-- **Inequality (2)**, one band of one tower. -/
theorem band {w : ℝ} (hw : Root w) {u M : ℕ} {a : ℝ} (hu : 5 ≤ u) (hM : 16*4^(64*u) ≤ M)
    (ha : 256*a ≤ 4^u) (hV : ∑ j ∈ range (64*u), w^(2*j)*V (T.x j) (T.F j M) ≤ a) :
    ((64*u:ℕ):ℝ)/2048 ≤ ∑ j ∈ range (64*u), T.g M (2^u) (4^(64*u)) j := by
  classical
  set I := 64*u with hI
  set t := 2^I with ht
  set L := 4^u with hL
  set b' := 4^I with hb'
  have t0 : 0 < t := by positivity
  have L0 : 0 < L := by positivity
  have htt : b' = t*t := by rw [hb', ht, ← mul_pow]; norm_num
  have hLt : L ≤ t := by
    rw [hL, ht, show 4 = 2^2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL5 : 1024 ≤ L := by
    calc 1024 = 4^5 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hu
  have htM : 16*t ≤ M := by nlinarith
  have hLM : L ≤ M := by omega
  have hM0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hLr : (1024:ℝ) ≤ L := by exact_mod_cast hL5
  have hLc : ((4:ℝ)^u) = L := by rw [hL]; push_cast; rfl
  rw [hLc] at ha
  have hv0 : ∀ j, 0 ≤ w^(2*j)*V (T.x j) (T.F j M) := fun j =>
    mul_nonneg (pow_pos hw.pos _).le (V_nonneg _ _)
  have hVj : ∀ j < I, w^(2*j)*V (T.x j) (T.F j M) ≤ a := fun j hj =>
    (single_le_sum (f := fun j => w^(2*j)*V (T.x j) (T.F j M)) (fun j _ => hv0 j)
      (mem_range.2 hj)).trans hV
  have hLMr : (L:ℝ) ≤ M := by exact_mod_cast hLM
  have hz := horizon T hw (a := a) (show 4 ≤ M by omega) (by nlinarith) hVj
  set N := M/t-1 with hN
  have hMt := Nat.div_add_mod M t
  have hMt' := Nat.mod_lt M t0
  have hdiv : 16 ≤ M/t := (Nat.le_div_iff_mul_le t0).2 htM
  have hNt : N*t + t + M%t = M := by
    have : (N+1)*t = M/t*t := by rw [hN]; congr 1; omega
    nlinarith
  have hNm : ∀ m < N, m*t+2*t ≤ M := fun m hm => by
    have := Nat.mul_le_mul_right t (show m+1 ≤ N from hm)
    rw [add_mul, one_mul] at this
    omega
  let ρ : ℕ → ℕ → ℝ := fun m j => T.f M b' j (T.F j (m*t))
  let D := (range N).filter fun m => ∃ j < I, T.F j (m*t)/b' ≠ (T.F j (m*t+t+L)-1)/b'
  let P1 : ℕ → Prop := fun x => x/t ∈ D
  let P2 : ℕ → Prop := fun x => ∑ j ∈ range I, (qc T L (ρ (x/t)) j x).natAbs ≤ 4*u
  let P3 : ℕ → Prop := fun x => ∃ j < I, x ∈ off T w L M j
  let P4 : ℕ → Prop := fun x => ∃ j < I, x+L ∈ off T w L M j
  let X := (range (N*t)).filter fun x => ¬(P1 x ∨ P2 x ∨ P3 x ∨ P4 x)
  have dm : ∀ x, x/t*t ≤ x ∧ x < x/t*t+t := fun x => by
    have h1 := Nat.mod_lt x t0
    have h2 := Nat.div_add_mod x t
    rw [mul_comm] at h2; omega
  -- the four sets of starts that are removed
  have c1 : ((((range (N*t)).filter P1).card:ℕ):ℝ) ≤ M/8 := by
    have h1 : ((range (N*t)).filter P1).card ≤ D.card*t :=
      fiber_card t0 P1 D (fun _ _ h => h) fun m _ => by
        refine (card_filter_le _ _).trans ?_
        simp
    have h2 : D.card ≤ ∑ j ∈ range I, 2*(T.F j M/b') :=
      (filter_ex_card (range N) I fun j m => T.F j (m*t)/b' ≠ (T.F j (m*t+t+L)-1)/b').trans
        (sum_le_sum fun j _ => cut_card (T.F_strictMono j) t0 hLt hNm)
    have b0 : (0:ℝ) < b' := by positivity
    have h3 : ∀ j ∈ range I, ((2*(T.F j M/b'):ℕ):ℝ) ≤ 4*M/b'*(3/2)^j := fun j hj => by
      have := hz j (mem_range.1 hj).le
      rw [pow_mul, hw.four] at this
      have e : (T.F j M:ℝ) ≤ 2*M*(3/2)^j := by
        have g : (T.F j M:ℝ) = (3/2)^j*((2/3)^j*T.F j M) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
        rw [g, mul_comm (2*(M:ℝ))]; gcongr
      push_cast
      calc 2*((T.F j M/b':ℕ):ℝ) ≤ 2*((T.F j M:ℝ)/b') := by gcongr; exact Nat.cast_div_le
        _ ≤ 2*(2*M*(3/2)^j/b') := by gcongr
        _ = _ := by ring
    have h4 : ∀ n, ∑ j ∈ range n, ((3:ℝ)/2)^j ≤ 2*(3/2)^n := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih => rw [sum_range_succ, pow_succ]; linarith
    have h5 : (D.card:ℝ) ≤ 4*M/b'*(2*(3/2)^I) := by
      calc (D.card:ℝ) ≤ ((∑ j ∈ range I, 2*(T.F j M/b') : ℕ):ℝ) := by exact_mod_cast h2
        _ = ∑ j ∈ range I, ((2*(T.F j M/b'):ℕ):ℝ) := by push_cast; rfl
        _ ≤ ∑ j ∈ range I, 4*(M:ℝ)/b'*(3/2)^j := sum_le_sum h3
        _ ≤ _ := by rw [← mul_sum]; gcongr; exact h4 I
    have h6 : ((3:ℝ)/4)^I ≤ 1/64 := by
      calc ((3:ℝ)/4)^I ≤ (3/4)^16 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ _ := by norm_num
    have h7 : (t:ℝ)*(3/2)^I/b' = (3/4)^I := by
      rw [ht, hb']; push_cast
      rw [← mul_pow, ← div_pow]; norm_num
    calc _ ≤ (D.card:ℝ)*t := by exact_mod_cast h1
      _ ≤ 4*M/b'*(2*(3/2)^I)*t := by gcongr
      _ = 8*M*((t:ℝ)*(3/2)^I/b') := by ring
      _ ≤ 8*M*(1/64) := by rw [h7]; gcongr
      _ = _ := by ring
  have c2 : ((((range (N*t)).filter P2).card:ℕ):ℝ) ≤ M/8 := by
    have h1 : 8*((range (N*t)).filter P2).card ≤ N*t := by
      have := fiber_card t0 P2 (range N) (K := t/8) (fun x hx _ => mem_range.2
        ((Nat.div_lt_iff_lt_mul t0).2 hx)) fun m _ => by
          have h := code_count T (c := m*t) (show 1 ≤ u by omega) (ρ m)
          rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
          refine le_trans (Nat.mul_le_mul_left 8 (card_le_card fun x hx => ?_)) h
          rw [mem_filter] at hx ⊢
          refine ⟨hx.1, ?_⟩
          have h2 := mem_Ico.1 hx.1
          have : x/t = m := by
            rw [Nat.div_eq_iff t0]; omega
          have h3 := hx.2
          simp only [P2] at h3
          rwa [this] at h3
      rw [card_range] at this
      have h8 : N*(t/8)*8 ≤ N*t := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self t 8)
      omega
    have h2 : 8*((range (N*t)).filter P2).card ≤ M := by omega
    have : 8*((((range (N*t)).filter P2).card:ℕ):ℝ) ≤ M := by exact_mod_cast h2
    linarith
  have co : (∑ j ∈ range I, ((off T w L M j).card:ℝ)) ≤ M/16 := by
    have h1 := sum_le_sum fun j hj => off_card T hw L M j (hz j (mem_range.1 hj).le)
    rw [← sum_mul, ← mul_sum] at h1
    have h2 : 512*(M:ℝ)*∑ j ∈ range I, w^(2*j)*V (T.x j) (T.F j M) ≤ 512*M*a := by gcongr
    have L2 : (0:ℝ) < (L:ℝ)^2 := by positivity
    have h3 : 512*(M:ℝ)*a ≤ M/16*(L:ℝ)^2 := by
      have : 8192*a ≤ (L:ℝ)^2 := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right (h1.trans (h2.trans h3)) L2
  have c3 : ((((range (N*t)).filter P3).card:ℕ):ℝ) ≤ M/16 := by
    refine le_trans ?_ co
    have := (filter_ex_card (range (N*t)) I fun j x => x ∈ off T w L M j).trans
      (sum_le_sum fun j _ => filter_shift_card (range (N*t)) (off T w L M j) 0)
    exact_mod_cast this
  have c4 : ((((range (N*t)).filter P4).card:ℕ):ℝ) ≤ M/16 := by
    refine le_trans ?_ co
    have := (filter_ex_card (range (N*t)) I fun j x => x+L ∈ off T w L M j).trans
      (sum_le_sum fun j _ => filter_shift_card (range (N*t)) (off T w L M j) L)
    exact_mod_cast this
  have cX : (M:ℝ)/2 ≤ X.card := by
    have h1 := card_filter_add_card_filter_not (s := range (N*t))
      (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x)
    rw [card_range] at h1
    have h2 : ((range (N*t)).filter fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x).card ≤
        ((range (N*t)).filter P1).card + (((range (N*t)).filter P2).card +
          (((range (N*t)).filter P3).card + ((range (N*t)).filter P4).card)) := by
      rw [filter_or, filter_or, filter_or]
      refine (card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _)) _)
    have h3 : (N*t:ℕ) ≤ ((range (N*t)).filter P1).card + (((range (N*t)).filter P2).card +
          (((range (N*t)).filter P3).card + ((range (N*t)).filter P4).card)) + X.card := by
      have : X.card = ((range (N*t)).filter fun x => ¬(P1 x ∨ P2 x ∨ P3 x ∨ P4 x)).card := rfl
      omega
    have h4 : ((N*t:ℕ):ℝ) ≤ (((range (N*t)).filter P1).card:ℝ) + ((((range (N*t)).filter P2).card:ℝ) +
          ((((range (N*t)).filter P3).card:ℝ) + (((range (N*t)).filter P4).card:ℝ))) + X.card := by
      exact_mod_cast h3
    have h5 : (7:ℝ)*M/8 ≤ ((N*t:ℕ):ℝ) := by
      have : 7*M ≤ 8*(N*t) := by omega
      have : (7:ℝ)*M ≤ 8*((N*t:ℕ):ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hXm : ∀ x ∈ X, x/t < N ∧ x+L < M ∧ ¬P1 x ∧ ¬P2 x ∧ ¬P3 x ∧ ¬P4 x := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    push Not at h2
    have h1 := mem_range.1 h1
    exact ⟨(Nat.div_lt_iff_lt_mul t0).2 h1, by omega, h2⟩
  refine transfer T hw (a := a) (ρ := fun x => ρ (x/t)) (X := X) (by omega) (by omega)
    (by rw [hLc]; exact ha) hV
    (fun j hj => hz j hj.le) (fun x hx => (hXm x hx).2.1.le) (fun x hx j hj => ?_)
    (fun x hx j hj y hy => ?_) (fun x hx => ?_) cX
  · obtain ⟨-, h2, -, -, h3, h4⟩ := hXm x hx
    exact good_length T hw h2 (fun j hj h => h3 ⟨j, hj, h⟩) (fun j hj h => h4 ⟨j, hj, h⟩) j hj.le
  · obtain ⟨h1, -, h2, -⟩ := hXm x hx
    have h3 : T.F j (x/t*t)/b' = (T.F j (x/t*t+t+L)-1)/b' := by
      by_contra hc
      exact h2 (mem_filter.2 ⟨mem_range.2 h1, j, hj, hc⟩)
    have hm := (T.F_strictMono j).monotone
    have hy : T.F j x ≤ y ∧ y < T.F j (x+L) := mem_Ico.1 hy
    have d := dm x
    refine bm_congr (le_antisymm ?_ ?_)
    · rw [h3]
      have := hm (show x+L ≤ x/t*t+t+L by omega)
      exact Nat.div_le_div_right (by omega)
    · have := hm d.1
      exact Nat.div_le_div_right (by omega)
  · have h2 : ¬P2 x := (hXm x hx).2.2.2.1
    exact (not_le.1 h2).le

end Mq
end Kol
