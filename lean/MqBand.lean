/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MqMean

/-!
# One band: horizons, lengths and the code

For `results/discrepancy/mean-square`, Section 3 (Steps 0 to 2) in the form of Section 7.2, for
an arbitrary aligned tower. The number `w` is `(2/3)^{1/4}`, so `r^{-j} = w^{4j}`.
-/

namespace Kol
namespace Mq

open Finset

lemma geo {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) : ∑ i ∈ range n, ρ^i ≤ 1/(1-ρ) := by
  have e : ∀ n, (∑ i ∈ range n, ρ^i)*(1-ρ) = 1-ρ^n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_mul, ih]; ring
  rw [le_div_iff₀ (by linarith), e]
  have := pow_nonneg h0 n
  linarith

/-- The number `(2/3)^{1/4}`. -/
structure Root (w : ℝ) : Prop where
  pos : 0 < w
  four : w^4 = 2/3

lemma Root.le {w : ℝ} (h : Root w) : w ≤ 0.9037 := by
  by_contra hc; push Not at hc
  have := pow_lt_pow_left₀ hc (by norm_num) (show 4 ≠ 0 by norm_num)
  rw [h.four] at this; norm_num at this

lemma Root.sq_le {w : ℝ} (h : Root w) : w^2 ≤ 0.8166 := by
  by_contra hc; push Not at hc
  have := pow_lt_pow_left₀ hc (by norm_num) (show 2 ≠ 0 by norm_num)
  rw [← pow_mul, h.four] at this; norm_num at this

lemma Root.ge {w : ℝ} (h : Root w) : 0.9 ≤ w := by
  by_contra hc; push Not at hc
  have := pow_lt_pow_left₀ hc h.pos.le (show 4 ≠ 0 by norm_num)
  rw [h.four] at this; norm_num at this

lemma Root.pow_le_one {w : ℝ} (h : Root w) (n : ℕ) : w^n ≤ 1 :=
  pow_le_one₀ h.pos.le (h.le.trans (by norm_num))

lemma Root.sum_one {w : ℝ} (h : Root w) (n : ℕ) : ∑ i ∈ range n, w^i ≤ 10.4 := by
  have h1 := h.le
  refine (geo h.pos.le (by linarith) n).trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

lemma Root.sum_two {w : ℝ} (h : Root w) (n : ℕ) : ∑ i ∈ range n, w^(2*i) ≤ 5.46 := by
  have h1 := h.sq_le
  simp_rw [pow_mul]
  refine (geo (by positivity) (by linarith) n).trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

lemma two_sm_real (w : ℕ → Bool) (m : ℕ) : 2*(sm w m:ℝ) = 3*m + hr w m := by
  rw [hr]; exact_mod_cast two_sm w m

variable (T : Tow)

/-- The height function of row `j`. -/
noncomputable def Tow.h (j : ℕ) : ℕ → ℝ := hr (T.x j)

lemma F_step {w : ℝ} (hw : Root w) (j m : ℕ) :
    w^(4*(j+1))*T.F (j+1) m = w^(4*j)*T.F j m + T.h j (T.F j m)*w^(4*j)/3 := by
  have := two_sm_real (T.x j) (T.F j m)
  rw [show 4*(j+1) = 4*j+4 by ring, pow_add, hw.four]
  simp only [Tow.F, Tow.h]
  linear_combination (w^(4*j)/3)*this

/-! ### Step 0 -/

/-- **Step 0**: the horizons satisfy `Y_j ≤ 2 r^j M`. -/
theorem horizon {w : ℝ} (hw : Root w) {M I : ℕ} {a : ℝ} (hM : 4 ≤ M) (ha : 1536*a ≤ (M:ℝ)^2)
    (hV : ∀ j < I, w^(2*j)*V (T.x j) (T.F j M) ≤ a) :
    ∀ j ≤ I, w^(4*j)*T.F j M ≤ 2*M := by
  have hM' : (4:ℝ) ≤ M := by exact_mod_cast hM
  have key : ∀ j ≤ I, w^(4*j)*T.F j M ≤ M + (1+(M:ℝ)/4)/3*∑ i ∈ range j, w^(2*i) := by
    intro j
    induction j with
    | zero => intro _; simp [Tow.F]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hw.sum_two j
      have hz : w^(4*j)*T.F j M ≤ 2*M := by nlinarith
      have hF := V_height (T.x j) (T.F j M)
      set H := |hr (T.x j) (T.F j M)| with hH
      have hH0 : 0 ≤ H := abs_nonneg _
      set G := H*w^(2*j) with hG
      have hw2 : 0 < w^(2*j) := pow_pos hw.pos _
      have hG0 : 0 ≤ G := by positivity
      have e4 : w^(4*j) = w^(2*j)*w^(2*j) := by rw [← pow_add]; congr 1; ring
      have hle : w^(2*j)*w^(2*j) ≤ 1 := by rw [← e4]; exact hw.pow_le_one _
      have hG3 : G^3 - G ≤ (M/4:ℝ)^3 := by
        have m1 : G^3 - H*(w^(2*j))^3 ≤ 12*((w^(4*j)*T.F j M)*(w^(2*j)*V (T.x j) (T.F j M))) := by
          rw [hG, e4]
          have := mul_le_mul_of_nonneg_left hF (pow_pos hw2 3).le
          nlinarith
        have m2 : H*(w^(2*j))^3 ≤ G := by
          rw [hG]
          have : H*(w^(2*j))^3 = (H*w^(2*j))*(w^(2*j)*w^(2*j)) := by ring
          rw [this]; exact mul_le_of_le_one_right (by positivity) hle
        have v0 : 0 ≤ w^(2*j)*V (T.x j) (T.F j M) := mul_nonneg hw2.le (V_nonneg _ _)
        have m3 : (w^(4*j)*T.F j M)*(w^(2*j)*V (T.x j) (T.F j M)) ≤ 2*M*a :=
          mul_le_mul hz (hV j (by omega)) v0 (by positivity)
        nlinarith
      have hG1 : G ≤ 1+M/4 := by
        by_contra hc; push Not at hc
        have c0 : (0:ℝ) < M/4 := by linarith
        have : (M/4:ℝ)*(M/4)*(M/4) < (G-1)*G*(G+1) := by
          have := mul_lt_mul'' (show (M/4:ℝ) < G-1 by linarith) (show (M/4:ℝ) < G by linarith)
            c0.le c0.le
          exact mul_lt_mul'' this (by linarith) (mul_pos c0 c0).le c0.le
        nlinarith
      rw [F_step T hw, sum_range_succ]
      have : T.h j (T.F j M)*w^(4*j) ≤ (1+(M:ℝ)/4)*w^(2*j) := by
        calc T.h j (T.F j M)*w^(4*j) ≤ H*w^(4*j) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos hw.pos _).le
          _ = G*w^(2*j) := by rw [hG, e4]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hG1 hw2.le
      linarith
  intro j hj
  have h1 := key j hj
  have h2 := hw.sum_two j
  nlinarith

/-! ### Step 1 -/

/-- A start or end `x < M` is *off* at row `j` if the height there is far from the mean. -/
noncomputable def off (w : ℝ) (L M j : ℕ) : Finset ℕ :=
  (range M).filter fun x => (L:ℝ)/16 < w^(3*j)*|T.h j (T.F j x) - mn (T.F j M) (T.h j)|

lemma sum_comp_le {F : ℕ → ℕ} {s : Finset ℕ} {Y : ℕ} (hF : Set.InjOn F s) (hs : ∀ x ∈ s, F x < Y)
    {φ : ℕ → ℝ} (h0 : ∀ y, 0 ≤ φ y) : ∑ x ∈ s, φ (F x) ≤ ∑ y ∈ range Y, φ y := by
  rw [← sum_image (f := φ) (g := F) hF]
  refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => h0 _
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  exact mem_range.2 (hs x hx)

lemma off_card {w : ℝ} (hw : Root w) (L M j : ℕ) (hz : w^(4*j)*T.F j M ≤ 2*M) :
    ((off T w L M j).card:ℝ)*(L:ℝ)^2 ≤ 512*M*(w^(2*j)*V (T.x j) (T.F j M)) := by
  set v := mn (T.F j M) (T.h j) with hv
  have h1 : ∑ x ∈ off T w L M j, (T.h j (T.F j x) - v)^2 ≤ T.F j M*V (T.x j) (T.F j M) := by
    rw [V, mul_Vr]
    exact sum_comp_le (φ := fun y => (T.h j y - v)^2) (T.F_strictMono j).injective.injOn
      (fun x hx => T.F_strictMono j (mem_range.1 (mem_filter.1 hx).1)) fun _ => sq_nonneg _
  have h2 : ∀ x ∈ off T w L M j, (L:ℝ)^2/256 ≤ w^(6*j)*(T.h j (T.F j x) - v)^2 := by
    intro x hx
    have := (mem_filter.1 hx).2
    have := pow_le_pow_left₀ (by positivity) this.le 2
    rw [mul_pow, sq_abs, ← pow_mul, show 3*j*2 = 6*j by ring] at this
    linarith
  have h3 := sum_le_sum h2
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (pow_pos hw.pos (6*j)).le
  have e : w^(6*j)*(T.F j M*V (T.x j) (T.F j M)) =
      (w^(4*j)*T.F j M)*(w^(2*j)*V (T.x j) (T.F j M)) := by
    rw [show 6*j = 4*j+2*j by ring, pow_add]; ring
  have h5 := mul_le_mul_of_nonneg_right hz
    (mul_nonneg (pow_pos hw.pos (2*j)).le (V_nonneg (T.x j) (T.F j M)))
  rw [e] at h4
  nlinarith

/-- **(3)**: for a good start the images of `[x, x+L)` have length at least `r^j L/2`. -/
lemma good_length {w : ℝ} (hw : Root w) {L M I x : ℕ} (hx : x+L < M)
    (h1 : ∀ j < I, x ∉ off T w L M j) (h2 : ∀ j < I, x+L ∉ off T w L M j) :
    ∀ j ≤ I, (L:ℝ)/2 ≤ w^(4*j)*((T.F j (x+L):ℝ)-T.F j x) := by
  have key : ∀ j ≤ I, (L:ℝ) - L/24*∑ i ∈ range j, w^i ≤ w^(4*j)*((T.F j (x+L):ℝ)-T.F j x) := by
    intro j
    induction j with
    | zero => intro _; simp [Tow.F]
    | succ j ih =>
      intro hj
      have g := ih (by omega)
      have a1 := h1 j (by omega)
      have a2 := h2 j (by omega)
      simp only [off, mem_filter, mem_range, not_and, not_lt] at a1 a2
      have a1 := a1 (by omega)
      have a2 := a2 hx
      rw [mul_sub, F_step T hw, F_step T hw, sum_range_succ]
      set v := mn (T.F j M) (T.h j)
      have b1 := neg_abs_le (T.h j (T.F j (x+L)) - v)
      have b2 := le_abs_self (T.h j (T.F j x) - v)
      have p3 : 0 < w^(3*j) := pow_pos hw.pos _
      have p1 : 0 < w^j := pow_pos hw.pos _
      have c : -((L:ℝ)/8) ≤ w^(3*j)*(T.h j (T.F j (x+L)) - T.h j (T.F j x)) := by nlinarith
      have e : w^(4*j) = w^(3*j)*w^j := by rw [← pow_add]; congr 1; ring
      have d := mul_le_mul_of_nonneg_right c p1.le
      have f : (T.h j (T.F j (x+L)) - T.h j (T.F j x))*w^(4*j)
          = w^(3*j)*(T.h j (T.F j (x+L)) - T.h j (T.F j x))*w^j := by rw [e]; ring
      nlinarith
  intro j hj
  have g1 := key j hj
  have g2 := hw.sum_one j
  have : (0:ℝ) ≤ L := by positivity
  nlinarith

/-! ### Step 2 -/

/-- The mean of the height of row `j` over the image of `[x, x+L)`. -/
noncomputable def om (L j x : ℕ) : ℝ :=
  (∑ y ∈ Ico (T.F j x) (T.F j (x+L)), T.h j y)/((T.F j (x+L):ℝ)-T.F j x)

/-- The code number `q_j(x)` for the reference value `ρ`. -/
noncomputable def qc (L : ℕ) (ρ : ℕ → ℝ) (j x : ℕ) : ℤ := ⌈om T L j x - ρ j - 1/2⌉

lemma ht_agree {w : ℕ → Bool} {a a' n : ℕ} (h : RG.Agree w a a' n) :
    ∀ i ≤ n, RG.ht w (a'+i) - RG.ht w a' = RG.ht w (a+i) - RG.ht w a := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have := ih (by omega)
    rw [← add_assoc, ← add_assoc, RG.ht_succ, RG.ht_succ, h i (by omega)]
    linarith

lemma om_diff {L j x x' n : ℕ} (hn : 0 < n) (h1 : T.F j (x+L) = T.F j x + n)
    (h2 : T.F j (x'+L) = T.F j x' + n) (hg : RG.Agree (T.x j) (T.F j x) (T.F j x') n) :
    om T L j x' - om T L j x
      = ((RG.ht (T.x j) (T.F j x') - RG.ht (T.x j) (T.F j x) : ℤ):ℝ) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [om, om, h1, h2]
  push_cast
  rw [add_sub_cancel_left, add_sub_cancel_left, ← sub_div, div_eq_iff hn', sum_Ico_eq_sum_range,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, ← sum_sub_distrib]
  rw [sum_congr rfl (g := fun _ => (RG.ht (T.x j) (T.F j x'):ℝ) - RG.ht (T.x j) (T.F j x)),
    sum_const, card_range, nsmul_eq_mul, mul_comm]
  intro i hi
  have := ht_agree hg i (mem_range.1 hi).le
  simp only [Tow.h, hr]
  have : (RG.ht (T.x j) (T.F j x' + i):ℝ) - RG.ht (T.x j) (T.F j x')
    = RG.ht (T.x j) (T.F j x + i) - RG.ht (T.x j) (T.F j x) := by exact_mod_cast this
  linarith

/-- **Step 2**: the word and the code numbers determine the start inside a chunk. -/
theorem code_inj {L I x x' : ℕ} {ρ : ℕ → ℝ} (hL : 0 < L) (hw : wd (T.x 0) L x = wd (T.x 0) L x')
    (hq : ∀ j < I, qc T L ρ j x = qc T L ρ j x') (hd : |(x':ℤ)-x| < 2^I) : x = x' := by
  have key : ∀ j ≤ I, ∃ n, 0 < n ∧ T.F j (x+L) = T.F j x + n ∧ T.F j (x'+L) = T.F j x' + n ∧
      RG.Agree (T.x j) (T.F j x) (T.F j x') n ∧
      2^j*((T.F j x':ℤ)-T.F j x) = 3^j*((x':ℤ)-x) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨L, hL, rfl, rfl, fun i hi => congrFun hw ⟨i, hi⟩, by simp [Tow.F]⟩
    | succ j ih =>
      intro hj
      obtain ⟨n, hn, e1, e2, hg, h3⟩ := ih (by omega)
      have hh : RG.ht (T.x j) (T.F j x) = RG.ht (T.x j) (T.F j x') := by
        have d := om_diff T hn e1 e2 hg
        have q := hq j (by omega)
        unfold qc at q
        have a1 := Int.le_ceil (om T L j x - ρ j - 1/2)
        have a2 := Int.ceil_lt_add_one (om T L j x - ρ j - 1/2)
        have a3 := Int.le_ceil (om T L j x' - ρ j - 1/2)
        have a4 := Int.ceil_lt_add_one (om T L j x' - ρ j - 1/2)
        rw [q] at a1 a2
        have b1 : ((RG.ht (T.x j) (T.F j x') - RG.ht (T.x j) (T.F j x) : ℤ):ℝ) < (1:ℤ) := by
          rw [← d]; push_cast; linarith
        have b2 : ((-1:ℤ):ℝ) < ((RG.ht (T.x j) (T.F j x') - RG.ht (T.x j) (T.F j x) : ℤ):ℝ) := by
          rw [← d]; push_cast; linarith
        have b1 := Int.cast_lt.1 b1
        have b2 := Int.cast_lt.1 b2
        omega
      obtain ⟨g1, g2⟩ := (T.runs j).agree hg hh
      have m := sm_strictMono (T.x j)
      have m1 := m (show T.F j x < T.F j x + n by omega)
      have m2 := m (show T.F j x' < T.F j x' + n by omega)
      refine ⟨sm (T.x j) (T.F j x + n) - sm (T.x j) (T.F j x), by omega, ?_, ?_, g2, ?_⟩
      · simp only [Tow.F]; rw [e1]; omega
      · simp only [Tow.F]; rw [e2]; omega
      · have s1 := two_sm (T.x j) (T.F j x)
        have s2 := two_sm (T.x j) (T.F j x')
        simp only [Tow.F]
        rw [pow_succ, pow_succ]
        linear_combination (2^j)*(s2-s1) + 3*h3 - 2^j*hh
  obtain ⟨-, -, -, -, -, h⟩ := key I le_rfl
  have hc : IsCoprime ((2:ℤ)^I) (3^I) := IsCoprime.pow (by norm_num)
  have hdv : (2:ℤ)^I ∣ (x':ℤ)-x := hc.dvd_of_dvd_mul_left ⟨_, h.symm⟩
  have := Int.eq_zero_of_abs_lt_dvd hdv hd
  omega

/-- The weights `16^{-|a|}` have sum at most `17/15`. -/
lemma weight_sum (S : ℕ) :
    ∑ a ∈ Icc (-(S:ℤ)) S, ((1:ℝ)/16)^a.natAbs = 17/15 - 2/15*(1/16)^S := by
  induction S with
  | zero => norm_num
  | succ S ih =>
    have e : Icc (-((S+1:ℕ):ℤ)) ((S+1:ℕ):ℤ) =
        insert (((S+1:ℕ):ℤ)) (insert (-((S+1:ℕ):ℤ)) (Icc (-(S:ℤ)) S)) := by
      ext a; simp only [mem_Icc, mem_insert]; omega
    rw [e, sum_insert, sum_insert, ih, Int.natAbs_neg, Int.natAbs_natCast, pow_succ]
    · ring
    · simp only [mem_Icc]; omega
    · simp only [mem_Icc, mem_insert]; omega

/-- The integer vectors of length `I` with `Σ|q_j| ≤ S`. -/
def vecs (I S : ℕ) : Finset (Fin I → ℤ) :=
  (Fintype.piFinset fun _ => Icc (-(S:ℤ)) S).filter fun q => ∑ j, (q j).natAbs ≤ S

lemma mem_vecs {I S : ℕ} {q : Fin I → ℤ} (h : ∑ j, (q j).natAbs ≤ S) : q ∈ vecs I S := by
  rw [vecs, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun j => ?_, h⟩
  have := single_le_sum (f := fun j => (q j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [mem_Icc]; omega

lemma vecs_card (I S : ℕ) : ((vecs I S).card:ℝ) ≤ 16^S*(17/15)^I := by
  have h1 : ∑ q ∈ vecs I S, ((1:ℝ)/16)^S ≤
      ∑ q ∈ Fintype.piFinset (fun _ : Fin I => Icc (-(S:ℤ)) S), ∏ j, ((1:ℝ)/16)^(q j).natAbs := by
    refine (sum_le_sum fun q hq => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.1 hq).2
  rw [← prod_univ_sum (fun _ : Fin I => Icc (-(S:ℤ)) S) (fun _ a => ((1:ℝ)/16)^a.natAbs), prod_const, card_univ, Fintype.card_fin, weight_sum, sum_const,
    nsmul_eq_mul] at h1
  have h2 : ((17:ℝ)/15 - 2/15*(1/16)^S)^I ≤ (17/15)^I := by
    have : ((1:ℝ)/16)^S ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0:ℝ) < (1/16)^S := by positivity
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 := h1.trans h2
  have e : ((vecs I S).card:ℝ) = 16^S*((vecs I S).card*(1/16)^S) := by
    rw [mul_left_comm, ← mul_pow]; norm_num
  rw [e]; gcongr

/-- **Counting**: with `L = 4^u`, `I = 64u` and `T = 2^I`, at most `T/8` starts of a chunk have
`Σ|q_j| ≤ I/16`. -/
theorem code_count {u c : ℕ} (hu : 1 ≤ u) (ρ : ℕ → ℝ) :
    8*((Ico c (c+2^(64*u))).filter fun x =>
      ∑ j ∈ range (64*u), (qc T (4^u) ρ j x).natAbs ≤ 4*u).card ≤ 2^(64*u) := by
  set I := 64*u with hI
  set A := (Ico c (c+2^I)).filter fun x => ∑ j ∈ range I, (qc T (4^u) ρ j x).natAbs ≤ 4*u with hA
  have hL : 0 < 4^u := by positivity
  have h1 : A.card ≤ ((A.image (wd (T.x 0) (4^u))) ×ˢ vecs I (4*u)).card := by
    refine card_le_card_of_injOn (fun x => (wd (T.x 0) (4^u) x, fun j : Fin I => qc T (4^u) ρ j x))
      (fun x hx => ?_) fun x hx x' hx' g => ?_
    · refine mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ hx, mem_vecs ?_⟩)
      have := (mem_filter.1 hx).2
      rwa [Fin.sum_univ_eq_sum_range (fun j => (qc T (4^u) ρ j x).natAbs) I]
    · simp only [Prod.mk.injEq] at g
      have a1 := mem_Ico.1 (mem_filter.1 hx).1
      have a2 := mem_Ico.1 (mem_filter.1 hx').1
      refine code_inj T hL g.1 (fun j hj => congrFun g.2 ⟨j, hj⟩) (abs_lt.2 ?_)
      have : ((2^I:ℕ):ℤ) = 2^I := by push_cast; rfl
      constructor <;> omega
  rw [card_product] at h1
  have h2 := T.half.count (Nat.one_le_iff_ne_zero.2 hL.ne') A
  have h3 := vecs_card I (4*u)
  have h4 : (A.card:ℝ) ≤ (64*(4^u)^5)*(16^(4*u)*(17/15)^I) := by
    calc (A.card:ℝ) ≤ ((A.image (wd (T.x 0) (4^u))).card:ℝ)*(vecs I (4*u)).card := by
          exact_mod_cast h1
      _ ≤ _ := by
          refine mul_le_mul ?_ h3 (by positivity) (by positivity)
          exact_mod_cast h2
  have h5 : ((17:ℝ)/15)^I ≤ 2^(12*u) := by
    rw [hI, pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have e1 : ((4:ℝ)^u)^5 = 2^(10*u) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
  have e2 : (16:ℝ)^(4*u) = 2^(16*u) := by
    rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul]; congr 1; ring
  have h6 : 8*(A.card:ℝ) ≤ 2^I := by
    calc 8*(A.card:ℝ) ≤ 8*((64*2^(10*u))*(2^(16*u)*2^(12*u))) := by
          rw [e1, e2] at h4
          have : (64*(2:ℝ)^(10*u))*(2^(16*u)*(17/15)^I) ≤ (64*2^(10*u))*(2^(16*u)*2^(12*u)) := by
            gcongr
          linarith
      _ = 2^(9+(10*u+(16*u+12*u))) := by rw [pow_add, pow_add, pow_add]; ring
      _ ≤ 2^I := pow_le_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast h6

end Mq
end Kol
