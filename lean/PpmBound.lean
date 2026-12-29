import KolakoskiCore.DensityBound

/-!
# Density search with a finite past: what it gives for `K`

* `cx a ts w`: total cost `a·(#2 − #1) − length` of all rows emitted when `ts` reads `w`.
* `Past a n m`: the statement checked by the search. After a smooth history of 6 letters none of
  whose suffixes has positive cost, every smooth continuation all of whose nonempty prefixes have
  positive cost is shorter than `m`.
* `Adm a n x`: the position `x` of `K` is an admissible cut.
* `next_cut`, `cuts`: admissible cuts recur within `m` letters and their potential never increases.
* `log_bound`, `freq`: the bounds `0.49998` and `0.50002` for the frequency of 2s in `K`.
-/

namespace Kol.Ppm
open Kol List Kol.DB

/-- Cost of the input `w`: every row counted, a letter 2 costs `a − 1`, a letter 1 costs `−a − 1`. -/
def cx (a : ℤ) : List Bool → List Bool → ℤ
  | [], _ => 0
  | t :: ts, w => (a * d (E t w) - ((E t w).length : ℤ)) + cx a ts (E t w)

lemma cx_append (a : ℤ) (ts u v : List Bool) :
    cx a ts (u ++ v) = cx a ts u + cx a (Bf u ts) v := by
  induction ts generalizing u v with
  | nil => simp [cx]
  | cons t ts ih =>
    simp only [cx, Bf_cons, E_append, ih, d_append, length_append]
    push_cast; ring

/-- The checked statement. -/
def Past (a : ℤ) (n m : ℕ) : Prop :=
  ∀ ts : List Bool, ts.length = n → ∀ u v : List Bool, u.length = 6 → Smooth (u ++ v) →
    (∀ y z, u = y ++ z → cx a (Bf y ts) z ≤ 0) →
    (∀ y z, v = y ++ z → y ≠ [] → 0 < cx a (Bf u ts) y) → v.length < m

/-- `f(n) = a·(#2 − #1) − n` on the first `n` letters of `K`. -/
def f (a : ℤ) (n : ℕ) : ℤ := a * d (pre n) - n

/-- The potential `Σ_{j=1}^{n} f(P^j(x))`. -/
def G (a : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, x => f a (P x) + G a n (P x)

lemma cx_seg (a : ℤ) (n : ℕ) {x y : ℕ} (h : x ≤ y) :
    cx a (phs n x) (seg x y) = G a n y - G a n x := by
  induction n generalizing x y with
  | zero => simp [phs, cx, G]
  | succ n ih =>
    have hP := P_mono h
    rw [phs_succ, cx, E_seg h, ih hP, d_seg hP, length_seg, Nat.cast_sub hP, G, G, f, f]
    ring

lemma G_P (a : ℤ) (n x : ℕ) : G a n (P x) - G a n x = f a (P^[n + 1] x) - f a (P x) := by
  induction n generalizing x with
  | zero => simp [G]
  | succ n ih =>
    have := ih (P x)
    rw [Function.iterate_succ_apply P (n + 1) x, G, G]; linarith

lemma abs_d_single (b : Bool) : |d [b]| = 1 := by cases b <;> simp [d]

lemma f_lip (a : ℤ) {x y : ℕ} (h : x ≤ y) : |f a y - f a x| ≤ (|a| + 1) * ((y : ℤ) - x) := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y hxy ih =>
    have h1 : |f a (y + 1) - f a y| ≤ |a| + 1 := by
      have e : f a (y + 1) - f a y = a * d [k y] - 1 := by
        rw [f, f, pre_succ, d_append]; push_cast; ring
      rw [e]
      calc |a * d [k y] - 1| ≤ |a * d [k y]| + |(1 : ℤ)| := abs_sub _ _
        _ = |a| + 1 := by rw [abs_mul, abs_d_single]; simp
    have h2 := abs_add_le (f a (y + 1) - f a y) (f a y - f a x)
    rw [sub_add_sub_cancel] at h2
    push_cast
    linarith

lemma G_lip (a : ℤ) (n : ℕ) {x y : ℕ} (h : x ≤ y) :
    |G a n y - G a n x| ≤ (|a| + 1) * (2 ^ (n + 1) - 2) * ((y : ℤ) - x) := by
  induction n generalizing x y with
  | zero => simp [G]
  | succ n ih =>
    have hP := P_mono h
    have h1 := f_lip a hP
    have h2 := ih hP
    have h3 : (P y : ℤ) - P x ≤ 2 * ((y : ℤ) - x) := by have := P_sub_le h; omega
    have h4 : (0 : ℤ) ≤ |a| + 1 := by positivity
    have h5 : (0 : ℤ) ≤ 2 ^ (n + 1) - 2 := by
      have : (2 : ℤ) ^ 1 ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h6 := abs_add_le (f a (P y) - f a (P x)) (G a n (P y) - G a n (P x))
    have e : G a (n + 1) y - G a (n + 1) x
        = f a (P y) - f a (P x) + (G a n (P y) - G a n (P x)) := by rw [G, G]; ring
    rw [e]
    have h7 := mul_le_mul_of_nonneg_left h3 h4
    have h8 := mul_le_mul_of_nonneg_left h3 (mul_nonneg h4 h5)
    calc _ ≤ _ := h6
      _ ≤ (|a| + 1) * (2 * ((y : ℤ) - x)) + (|a| + 1) * (2 ^ (n + 1) - 2) * (2 * ((y : ℤ) - x)) := by
        linarith
      _ = _ := by ring

/-- Admissible cuts. -/
def Adm (a : ℤ) (n x : ℕ) : Prop := 6 ≤ x ∧ ∀ j ≤ 6, G a n x ≤ G a n (x - j)

lemma seg_split {x y : ℕ} (h : x ≤ y) {u v : List Bool} (e : seg x y = u ++ v) :
    x + u.length ≤ y ∧ u = seg x (x + u.length) ∧ v = seg (x + u.length) y := by
  have hl := congrArg length e
  rw [length_seg, length_append] at hl
  have h1 : x + u.length ≤ y := by omega
  have h2 := seg_append (show x ≤ x + u.length by omega) h1
  rw [e] at h2
  have := append_inj h2 (by rw [length_seg]; omega)
  exact ⟨h1, this.1.symm, this.2.symm⟩

/-- A direct check of the six letters before `x` shows that `x` is admissible. -/
lemma adm_of {a : ℤ} {n x : ℕ} (hx : 6 ≤ x)
    (h : ∀ y z, seg (x - 6) x = y ++ z → cx a (Bf y (phs n (x - 6))) z ≤ 0) : Adm a n x := by
  refine ⟨hx, fun j hj => ?_⟩
  have := h _ _ (seg_append (show x - 6 ≤ x - j by omega) (show x - j ≤ x by omega)).symm
  rw [Bf_seg n (by omega), cx_seg a n (by omega)] at this
  linarith

lemma next_cut {a : ℤ} {n m x : ℕ} (hp : Past a n m) (hx : Adm a n x) :
    ∃ b, x < b ∧ b ≤ x + m ∧ Adm a n b ∧ G a n b ≤ G a n x := by
  obtain ⟨hx6, hxj⟩ := hx
  have ex : ∃ b, x < b ∧ b ≤ x + m ∧ G a n b ≤ G a n x := by
    by_contra hno
    push Not at hno
    have := hp (phs n (x - 6)) (length_phs _ _) (seg (x - 6) x) (seg x (x + m))
      (by rw [length_seg]; omega)
      (by rw [seg_append (by omega) (by omega)]; exact smooth_seg _ _)
      (fun y z e => by
        obtain ⟨h1, h2, h3⟩ := seg_split (by omega) e
        rw [h2, h3, Bf_seg n (by omega), cx_seg a n h1]
        have := hxj (6 - y.length) (by omega)
        rw [show x - (6 - y.length) = x - 6 + y.length by omega] at this
        linarith)
      (fun y z e hy => by
        obtain ⟨h1, h2, -⟩ := seg_split (by omega) e
        have hl := length_pos_iff.mpr hy
        rw [Bf_seg n (by omega), h2, cx_seg a n (by omega)]
        have := hno (x + y.length) (by omega) h1
        linarith)
    rw [length_seg] at this
    omega
  classical
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, h1, h2, ⟨by omega, fun j hj => ?_⟩, h3⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  rcases Nat.lt_or_ge x (Nat.find ex - j) with hlt | hge
  · have := Nat.find_min ex (show Nat.find ex - j < Nat.find ex by omega)
    push Not at this
    have := this hlt (by omega)
    linarith
  · have := hxj (x - (Nat.find ex - j)) (by omega)
    rw [show x - (x - (Nat.find ex - j)) = Nat.find ex - j by omega] at this
    linarith

lemma cuts {a : ℤ} {n m x : ℕ} (hp : Past a n m) (hx : Adm a n x) {y : ℕ} (hy : x ≤ y) :
    ∃ c, Adm a n c ∧ c ≤ y ∧ y ≤ c + m ∧ G a n c ≤ G a n x := by
  induction y, hy using Nat.le_induction with
  | base => exact ⟨x, hx, le_rfl, by omega, le_rfl⟩
  | succ y _ ih =>
    obtain ⟨c, h1, h2, h3, h4⟩ := ih
    by_cases h : y + 1 ≤ c + m
    · exact ⟨c, h1, by omega, h, h4⟩
    · obtain ⟨b, g1, g2, g3, g4⟩ := next_cut hp h1
      exact ⟨b, g3, by omega, by omega, g4.trans h4⟩

/-- `2^(n+1)·(|a|+1)` bounds the change of the potential per letter. -/
lemma G_near (a : ℤ) (n m : ℕ) {c y : ℕ} (h1 : c ≤ y) (h2 : y ≤ c + m) :
    |G a n y - G a n c| ≤ (|a| + 1) * 2 ^ (n + 1) * m := by
  refine (G_lip a n h1).trans ?_
  have h4 : (0 : ℤ) ≤ |a| + 1 := by positivity
  have h5 : (0 : ℤ) ≤ (y : ℤ) - c := by omega
  have h6 : (y : ℤ) - c ≤ m := by omega
  calc (|a| + 1) * (2 ^ (n + 1) - 2) * ((y : ℤ) - c)
      ≤ (|a| + 1) * 2 ^ (n + 1) * ((y : ℤ) - c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h4) h5
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

theorem G_le {a : ℤ} {n m x₀ : ℕ} (hp : Past a n m) (h₀ : Adm a n x₀) {x y : ℕ} (hx : x₀ ≤ x)
    (hy : x ≤ y) : G a n y ≤ G a n x + 2 * ((|a| + 1) * 2 ^ (n + 1) * m) := by
  obtain ⟨c, h1, h2, h3, -⟩ := cuts hp h₀ hx
  obtain ⟨c', -, g2, g3, g4⟩ := cuts hp h1 (h2.trans hy)
  have e1 := (abs_le.mp (G_near a n m h2 h3)).1
  have e2 := (abs_le.mp (G_near a n m g2 g3)).2
  linarith

theorem f_iter_le {a : ℤ} {n m x₀ : ℕ} (hp : Past a n m) (h₀ : Adm a n x₀) {x : ℕ} (hx : x₀ ≤ x) :
    f a (P^[n + 1] x) ≤ f a (P x) + 2 * ((|a| + 1) * 2 ^ (n + 1) * m) := by
  have := G_le hp h₀ hx (le_P x)
  have := G_P a n x
  linarith

lemma f_le (a : ℤ) (n : ℕ) : f a n ≤ (|a| + 1) * n := by
  have := (abs_le.mp (f_lip a (Nat.zero_le n))).2
  have h0 : f a 0 = 0 := by simp [f, d, pre, kpUntil]
  simpa [h0] using this

/-- `f(N) = O(log N)` with explicit constants. -/
theorem log_bound {a : ℤ} {m x₀ : ℕ} (hp : Past a 29 m) (h₀ : Adm a 29 x₀) (h8 : x₀ ≤ 8) :
    ∀ N : ℕ, f a N ≤ (|a| + 1) * 2 ^ 33 +
      (2 * ((|a| + 1) * 2 ^ 30 * m) + (|a| + 1) * 2 ^ 30) * (Nat.log 2 N : ℤ) := by
  have hK : (0 : ℤ) ≤ |a| + 1 := by positivity
  generalize hC : 2 * ((|a| + 1) * 2 ^ 30 * (m : ℤ)) + (|a| + 1) * 2 ^ 30 = C
  have hC0 : 0 ≤ C := by rw [← hC]; positivity
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N (2 ^ 33) with hN | hN
    · have h1 := f_le a N
      have h2 : (N : ℤ) ≤ 2 ^ 33 := by exact_mod_cast hN.le
      have h3 := mul_le_mul_of_nonneg_left h2 hK
      have h4 : 0 ≤ C * (Nat.log 2 N : ℤ) := by positivity
      linarith
    obtain ⟨x, h1, h2, hx8⟩ : ∃ x, P^[30] x ≤ N ∧ N < P^[30] (x + 1) ∧ 8 ≤ x := by
      have h80 : P^[30] 8 ≤ N := by
        have := iter_sub_le 30 (Nat.zero_le 8)
        rw [P_iter_zero] at this; omega
      refine ⟨Nat.findGreatest (fun x => P^[30] x ≤ N) N, ?_, ?_, ?_⟩
      · exact Nat.findGreatest_spec (P := fun x => P^[30] x ≤ N) (Nat.zero_le N)
          (by simp [P_iter_zero])
      · by_contra hc
        push Not at hc
        have := le_P_iter 30 (Nat.findGreatest (fun x => P^[30] x ≤ N) N + 1)
        exact Nat.findGreatest_is_greatest (P := fun x => P^[30] x ≤ N) (Nat.lt_succ_self _)
          (by omega) hc
      · exact Nat.le_findGreatest (by omega) h80
    have hgap := iter_sub_le 30 (show x ≤ x + 1 by omega)
    have hgap' : N - P^[30] x ≤ 2 ^ 30 := by
      rw [show x + 1 - x = 1 by omega, mul_one] at hgap; omega
    have hT : f a (P^[30] x) ≤ f a (P x) + 2 * ((|a| + 1) * 2 ^ 30 * m) :=
      f_iter_le hp h₀ (show x₀ ≤ x by omega)
    have hs := (abs_le.mp (f_lip a h1)).2
    have hgZ : (N : ℤ) - (P^[30] x : ℕ) ≤ 2 ^ 30 := by
      have : ((N - P^[30] x : ℕ) : ℤ) ≤ 2 ^ 30 := by exact_mod_cast hgap'
      rwa [Nat.cast_sub h1] at this
    have hs' := mul_le_mul_of_nonneg_left hgZ hK
    have hbase : f a N ≤ f a (P x) + C := by rw [← hC]; linarith
    have hxP := le_P x
    have h2M := two_le_P15 (show 3 ≤ P x by omega)
    have hMN : 2 * P x ≤ N := by
      have e : P^[30] x = P^[14] (P^[15] (P x)) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply]
      have := le_P_iter 14 (P^[15] (P x))
      omega
    have ihM := ih (P x) (by omega)
    have hlog : Nat.log 2 (P x) + 1 ≤ Nat.log 2 N := by
      rw [← Nat.log_mul_base (by norm_num) (by omega)]
      exact Nat.log_mono_right (by omega)
    have hlZ : ((Nat.log 2 (P x) : ℕ) : ℤ) + 1 ≤ Nat.log 2 N := by exact_mod_cast hlog
    have := mul_le_mul_of_nonneg_left hlZ hC0
    linarith

open Filter in
/-- **The 20 ppm bound from the two searches and the two starting cuts.** -/
theorem freq {m x₁ x₂ : ℕ} (h₁ : Past 25000 29 m) (h₂ : Past (-25000) 29 m)
    (s₁ : Adm 25000 29 x₁) (s₂ : Adm (-25000) 29 x₂) (l₁ : x₁ ≤ 8) (l₂ : x₂ ≤ 8)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (49998 / 100000 : ℝ) - ε ≤ q N ∧ q N ≤ 50002 / 100000 + ε := by
  have t1 := log_bound h₁ s₁ l₁
  have t2 := log_bound h₂ s₂ l₂
  have e1 : |(25000 : ℤ)| + 1 = 25001 := by norm_num
  have e2 : |(-25000 : ℤ)| + 1 = 25001 := by norm_num
  rw [e1] at t1
  rw [e2] at t2
  generalize hC : 2 * ((25001 : ℤ) * 2 ^ 30 * (m : ℤ)) + 25001 * 2 ^ 30 = C at t1 t2
  have hC0 : 0 ≤ C := by rw [← hC]; positivity
  have hδ : (0 : ℝ) < 50000 * ε := by positivity
  filter_upwards [eventually_log_le (25001 * 2 ^ 33) (C : ℝ) (by exact_mod_cast hC0) hδ,
    eventually_ge_atTop 1] with N g hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have a1 : (f 25000 N : ℝ) ≤ 25001 * 2 ^ 33 + (C : ℝ) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast t1 N
  have a2 : (f (-25000) N : ℝ) ≤ 25001 * 2 ^ 33 + (C : ℝ) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast t2 N
  simp only [f] at a1 a2
  push_cast at a1 a2
  unfold q
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

end Kol.Ppm

#print axioms Kol.Ppm.freq
