import KolakoskiCore.DZTable

/-!
# dekking-zero-one, Theorem 12(a): the closed-path test

* `ef f = log (𝒜f / f)`, `avg f l`: the average of `e_f` over the closed path with labels `l`,
  `ThF f = Θ(f)`, `Th = Θ`.
* `Rgl f`: positive bounded functions on states with a geometric modulus of continuity.
* `rates_of_avg`: if all closed averages of `f` are at most `D`, then
  `(3/2) e^{-D} ≤ λ₋` and `λ₊ ≤ (3/2) e^D`.
* `theorem12a`: `max {log (2λ₊/3), log (3/(2λ₋))} ≤ Θ ≤ 2 log (λ₊/λ₋)`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- `𝒜 = 𝒜_{3/2}`. -/
noncomputable abbrev A1 (f : R → ℝ) : R → ℝ := Ac (3 / 2) f

/-- `e_f = log (𝒜f / f)`. -/
noncomputable def ef (f : R → ℝ) (v : R) : ℝ := Real.log (A1 f v / f v)

/-- The absolute average of `e_f` over the closed path with labels `l`. -/
noncomputable def avg (f : R → ℝ) (l : List (ℕ × Bool)) : ℝ := |SL (ef f) l (fx l) / l.length|

/-- `Θ(f)`. -/
noncomputable def ThF (f : R → ℝ) : ℝ := sSup {s | ∃ l, l ≠ [] ∧ avg f l = s}

/-- `Θ`. -/
noncomputable def Th : ℝ := sInf {s | ∃ d f, IsTab d f ∧ ThF f = s}

/-- Bounded away from zero and infinity, with a geometric modulus of continuity. -/
structure Rgl (f : R → ℝ) : Prop where
  st : IsSt f
  bdd : ∃ c C : ℝ, 0 < c ∧ ∀ v, c ≤ f v ∧ f v ≤ C
  mod : ∃ K : ℝ, 0 ≤ K ∧ ∀ n x x', Agr n (can x) (can x') → |f x - f x'| ≤ K * (2 / 3) ^ n

lemma Rgl.pos {f : R → ℝ} (h : Rgl f) (v : R) : 0 < f v := by
  obtain ⟨c, C, hc, H⟩ := h.bdd; exact hc.trans_le (H v).1

lemma IsTab.rg {d : ℕ} {f : R → ℝ} (h : IsTab d f) : Rgl f := by
  obtain ⟨c, C, hc, H⟩ := h.bdd
  have hC : 0 < C := hc.trans_le ((H fun _ => true).1.trans (H _).2)
  refine ⟨h.st, ⟨c, C, hc, H⟩, C * (3 / 2) ^ d, by positivity, fun n x x' hx => ?_⟩
  rcases le_or_gt d n with hn | hn
  · rw [h.2 x x' (hx.mono hn), sub_self, abs_zero]; positivity
  · have h1 : |f x - f x'| ≤ C := abs_sub_le_of_nonneg_of_le (h.1 x).le (H x).2 (h.1 x').le (H x').2
    refine h1.trans ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have : C * (3 / 2 : ℝ) ^ (n + m + 1) * (2 / 3) ^ n = C * (3 / 2) ^ (m + 1) := by
      rw [show n + m + 1 = n + (m + 1) by ring, pow_add]
      have : (3 / 2 : ℝ) ^ n * (2 / 3) ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination C * (3 / 2 : ℝ) ^ (m + 1) * this
    rw [this]
    exact le_mul_of_one_le_right hC.le (one_le_pow₀ (by norm_num))

/-! ### Bounds and continuity of `𝒜f` -/

lemma Tm_le {t C : ℝ} (ht : 0 < t) {f : R → ℝ} (hC : 0 ≤ C) (hf : ∀ v, f v ≤ C) {n : ℕ} {w : R}
    (ht1 : 1 ≤ t) (h : ∀ i < n, w i = false) : Tm t f w ≤ C / t ^ (n + 1) := by
  rcases beg_cases w with ⟨j, hj⟩ | hj
  · rw [Tm_beg hj]
    have : n ≤ j := by
      by_contra hlt
      have := h j (by omega); rw [hj.2] at this; cases this
    gcongr
    exact hf _
  · rw [Tm_none hj]; positivity

/-- Every state has an edge of cost at most `2`. -/
lemma le_Ac {t c : ℝ} (ht : 1 ≤ t) (hc : 0 ≤ c) {f : R → ℝ} (hf : ∀ v, c ≤ f v) (v : R) :
    c / t ^ 2 ≤ Ac t f v := by
  have ht0 : 0 < t := by linarith
  have h0 := Tm_nonneg ht0.le fun v => hc.trans (hf v)
  have key : ∀ w : R, (w 0 = true ∨ w 1 = true) → c / t ^ 2 ≤ Tm t f w := fun w hw => by
    cases e : w 0
    · have hb : Beg 1 w := ⟨fun i hi => by obtain rfl : i = 0 := by omega
                                           exact e, by simpa [e] using hw⟩
      rw [Tm_beg hb]; gcongr; exact hf _
    · have hb : Beg 0 w := ⟨fun i hi => absurd hi (by omega), e⟩
      rw [Tm_beg hb]
      have := hf (tl^[0 + 1] w)
      have h2 : t ^ (0 + 1) ≤ t ^ 2 := pow_le_pow_right₀ ht (by norm_num)
      exact div_le_div₀ (hc.trans this) this (by positivity) h2
  rw [Ac]
  cases e : v 1
  · exact (key (rho v) (.inr (by simp [e]))).trans (le_add_of_nonneg_left (h0 v))
  · exact (key v (.inr e)).trans (le_add_of_nonneg_right (h0 _))

lemma Ac_le {t C : ℝ} (ht : 1 ≤ t) (hC : 0 ≤ C) {f : R → ℝ} (hf : ∀ v, f v ≤ C) (v : R) :
    Ac t f v ≤ 2 * C := by
  have ht0 : 0 < t := by linarith
  have h : ∀ w, Tm t f w ≤ C := fun w =>
    (Tm_le ht0 hC hf ht (n := 0) fun i hi => absurd hi (by omega)).trans
      (div_le_self hC (one_le_pow₀ ht))
  rw [Ac]; linarith [h v, h (rho v)]

lemma Rgl.mod' {f : R → ℝ} (h : Rgl f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n x x', Agr n x x' → |f x - f x'| ≤ K * (2 / 3) ^ n := by
  obtain ⟨K, hK, H⟩ := h.mod
  refine ⟨K * (3 / 2) ^ 2, by positivity, fun n x x' hx => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · refine (H 0 x x' fun k hk => absurd hk (by omega)).trans ?_
    have : (2 / 3 : ℝ) ^ 2 ≤ (2 / 3) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.le
    rw [pow_zero, mul_one, mul_assoc]
    exact le_mul_of_one_le_right hK (by nlinarith)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine (H _ x x' (can_congr hx)).trans ?_
    have : 0 ≤ K * (2 / 3 : ℝ) ^ (m + 2) := by positivity
    nlinarith

lemma Rgl.Tm_mod {f : R → ℝ} (h : Rgl f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n x x', Agr n x x' → |Tm (3 / 2) f x - Tm (3 / 2) f x'| ≤ K * (2 / 3) ^ n := by
  obtain ⟨K, hK, H⟩ := h.mod'
  obtain ⟨c, C, hc, hb⟩ := h.bdd
  have hC : 0 ≤ C := hc.le.trans ((hb fun _ => true).1.trans (hb _).2)
  refine ⟨K + C, by positivity, fun n x x' hx => ?_⟩
  have e23 : ∀ n : ℕ, (2 / 3 : ℝ) ^ n = 1 / (3 / 2) ^ n := fun n => by
    rw [one_div, ← inv_pow]; norm_num
  by_cases hz : ∀ i < n, x i = false
  · have hz' : ∀ i < n, x' i = false := fun i hi => (hx i hi).symm.trans (hz i hi)
    have a := Tm_le (t := 3 / 2) (by norm_num) hC (fun v => (hb v).2) (by norm_num) hz
    have a' := Tm_le (t := 3 / 2) (by norm_num) hC (fun v => (hb v).2) (by norm_num) hz'
    have b := Tm_nonneg (t := 3 / 2) (by norm_num) (fun v => (h.pos v).le) x
    have b' := Tm_nonneg (t := 3 / 2) (by norm_num) (fun v => (h.pos v).le) x'
    have h1 : C / (3 / 2 : ℝ) ^ (n + 1) ≤ C * (2 / 3) ^ n := by
      rw [e23, mul_one_div]; gcongr <;> norm_num
    refine (abs_sub_le_of_nonneg_of_le b a b' a').trans (h1.trans ?_)
    gcongr; linarith
  · push Not at hz
    obtain ⟨i, hi, hxi⟩ := hz
    rcases beg_cases x with ⟨j, hj⟩ | hj
    · have hji : j ≤ i := by
        by_contra hlt; exact hxi (hj.1 i (by omega))
      have hj' : Beg j x' := ⟨fun k hk => (hx k (by omega)).symm.trans (hj.1 k hk),
        (hx j (by omega)).symm.trans hj.2⟩
      rw [Tm_beg hj, Tm_beg hj', ← sub_div, abs_div, abs_of_pos (a := (3 / 2 : ℝ) ^ (j + 1))
        (by positivity)]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + (j + 1) := ⟨n - (j + 1), by omega⟩
      have hag : ∀ (s : ℕ) (y y' : R), Agr (m + s) y y' → Agr m (tl^[s] y) (tl^[s] y') := by
        intro s
        induction s with
        | zero => exact fun _ _ h => h
        | succ s ih => exact fun y y' h => ih _ _ (Agr.tl h)
      have := H m _ _ (hag (j + 1) x x' hx)
      rw [div_le_iff₀ (by positivity)]
      refine this.trans (le_of_le_of_eq (show _ ≤ (K + C) * (2 / 3) ^ m by gcongr; linarith) ?_)
      rw [pow_add, mul_assoc, mul_assoc, ← mul_pow]; norm_num
    · exact absurd (hj i) hxi

lemma Rgl.A1 {f : R → ℝ} (h : Rgl f) : Rgl (A1 f) := by
  obtain ⟨c, C, hc, hb⟩ := h.bdd
  have hC : 0 ≤ C := hc.le.trans ((hb fun _ => true).1.trans (hb _).2)
  obtain ⟨K, hK, H⟩ := h.Tm_mod
  refine ⟨Ac_rho _ f, ⟨c / (3 / 2) ^ 2, 2 * C, by positivity, fun v =>
    ⟨le_Ac (by norm_num) hc.le (fun v => (hb v).1) v, Ac_le (by norm_num) hC (fun v => (hb v).2) v⟩⟩,
    2 * K, by positivity, fun n x x' hx => ?_⟩
  have hi : IsSt (Ac (3 / 2) f) := Ac_rho _ f
  change |Ac (3 / 2) f x - Ac (3 / 2) f x'| ≤ _
  rw [← hi.can x, ← hi.can x', Ac, Ac]
  have h1 := H n _ _ hx
  have h2 := H n _ _ (rho_congr hx)
  rw [show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- `e_f` has a geometric modulus of continuity. -/
lemma Rgl.ef_mod {f : R → ℝ} (h : Rgl f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n x x', Agr n (can x) (can x') → |ef f x - ef f x'| ≤ K * (2 / 3) ^ n := by
  have key : ∀ g : R → ℝ, Rgl g → ∃ K : ℝ, 0 ≤ K ∧ ∀ n x x', Agr n (can x) (can x') →
      |Real.log (g x) - Real.log (g x')| ≤ K * (2 / 3) ^ n := by
    intro g hg
    obtain ⟨c, C, hc, hb⟩ := hg.bdd
    obtain ⟨K, hK, H⟩ := hg.mod
    have one : ∀ a b : ℝ, c ≤ a → c ≤ b → Real.log a - Real.log b ≤ |a - b| / c := by
      intro a b ha hb
      have ha0 := hc.trans_le ha
      have hb0 := hc.trans_le hb
      rw [← Real.log_div ha0.ne' hb0.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hb0.ne']
      exact (div_le_div_of_nonneg_right (le_abs_self _) hb0.le).trans (by gcongr)
    refine ⟨K / c, by positivity, fun n x x' hx => ?_⟩
    have h1 := H n x x' hx
    have h2 : |g x - g x'| / c ≤ K / c * (2 / 3) ^ n := by
      rw [div_mul_eq_mul_div]; gcongr
    refine abs_le.2 ⟨?_, (one _ _ (hb x).1 (hb x').1).trans h2⟩
    have := one _ _ (hb x').1 (hb x).1
    rw [abs_sub_comm] at this; linarith
  obtain ⟨K1, h1, H1⟩ := key _ h
  obtain ⟨K2, h2, H2⟩ := key _ h.A1
  refine ⟨K2 + K1, by positivity, fun n x x' hx => ?_⟩
  rw [ef, ef, Real.log_div (h.A1.pos x).ne' (h.pos x).ne',
    Real.log_div (h.A1.pos x').ne' (h.pos x').ne',
    show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) by intros; ring]
  refine (abs_sub _ _).trans ?_
  have := H1 n x x' hx; have := H2 n x x' hx
  linarith

lemma Rgl.ef_bdd {f : R → ℝ} (h : Rgl f) : ∃ M : ℝ, ∀ v, |ef f v| ≤ M := by
  obtain ⟨K, _, H⟩ := h.ef_mod
  refine ⟨K + |ef f fun _ => true|, fun v => ?_⟩
  have := H 0 v (fun _ => true) fun k hk => absurd hk (by omega)
  have h2 := abs_add_le (ef f v - ef f fun _ => true) (ef f fun _ => true)
  rw [sub_add_cancel] at h2
  rw [pow_zero, mul_one] at this; linarith

lemma ef_st {f : R → ℝ} (h : IsSt f) : IsSt (ef f) := fun v => by
  rw [ef, ef, h v]; congr 2; exact Ac_rho _ f v

lemma exp_ef {f : R → ℝ} (h : Rgl f) (v : R) : A1 f v = Real.exp (ef f v) * f v := by
  rw [ef, Real.exp_log (div_pos (h.A1.pos v) (h.pos v)), div_mul_cancel₀ _ (h.pos v).ne']

lemma avg_le_iff {f : R → ℝ} {l : List (ℕ × Bool)} (hl : l ≠ []) {D : ℝ} :
    avg f l ≤ D ↔ |SL (ef f) l (fx l)| ≤ l.length * D := by
  have : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  rw [avg, abs_div, abs_of_pos this, div_le_iff₀ this, mul_comm]

lemma avg_nonneg (f : R → ℝ) (l : List (ℕ × Bool)) : 0 ≤ avg f l := abs_nonneg _

lemma avg_le_of {f : R → ℝ} {M : ℝ} (h : ∀ v, |ef f v| ≤ M) {l : List (ℕ × Bool)} (hl : l ≠ []) :
    avg f l ≤ M := (avg_le_iff hl).2 (SL_abs_le h l _)

lemma ThF_bdd {f : R → ℝ} (h : Rgl f) : BddAbove {s | ∃ l, l ≠ [] ∧ avg f l = s} := by
  obtain ⟨M, hM⟩ := h.ef_bdd
  exact ⟨M, by rintro _ ⟨l, hl, rfl⟩; exact avg_le_of hM hl⟩

lemma ThF_ne (f : R → ℝ) : {s | ∃ l, l ≠ [] ∧ avg f l = s}.Nonempty := ⟨_, [(0, false)], by simp, rfl⟩

lemma avg_le_ThF {f : R → ℝ} (h : Rgl f) {l : List (ℕ × Bool)} (hl : l ≠ []) : avg f l ≤ ThF f :=
  le_csSup (ThF_bdd h) ⟨l, hl, rfl⟩

lemma ThF_le {f : R → ℝ} {M : ℝ} (h : ∀ v, |ef f v| ≤ M) : ThF f ≤ M :=
  csSup_le (ThF_ne f) (by rintro _ ⟨l, hl, rfl⟩; exact avg_le_of h hl)

lemma ThF_nonneg {f : R → ℝ} (h : Rgl f) : 0 ≤ ThF f :=
  (avg_nonneg f [(0, false)]).trans (avg_le_ThF h (by simp))

/-! ### Lower bound -/

/-- **Theorem 12(a), the test.** If all closed averages of `e_f` are at most `D` in absolute value,
the rates are within `e^{±D}` of `3/2`. -/
theorem rates_of_avg {f : R → ℝ} (hf : Rgl f) {D : ℝ} (hD : ∀ l, l ≠ [] → avg f l ≤ D) :
    3 / 2 * Real.exp (-D) ≤ lamM ∧ lamP ≤ 3 / 2 * Real.exp D := by
  have hD0 : 0 ≤ D := (avg_nonneg f [(0, false)]).trans (hD _ (by simp))
  obtain ⟨K, hK, H⟩ := hf.ef_mod
  obtain ⟨c, C, hc, hb⟩ := hf.bdd
  have hC : 0 < C := hc.trans_le ((hb fun _ => true).1.trans (hb _).2)
  have hS := SL_le hK H fun l hl => (avg_le_iff hl).1 (hD l hl)
  constructor
  · rcases lt_or_ge (3 / 2 * Real.exp (-D)) 1 with h1 | h1
    · linarith [rate_bounds.1]
    obtain ⟨u, hu, hub, hue⟩ := mane (φ := fun v => (- ef f v) - D) (C := 2 * K)
      (fun v => by simp only [ef_st hf.st v]) (fun l y => by
        rw [SL_sub, SL_neg]; have := (abs_le.1 (hS l y)).1; linarith)
    refine le_lamM_of (c := c * Real.exp (-(2 * K))) (C := C) h1 (by positivity)
      (f := fun v => f v * Real.exp (- u v)) (fun v => ?_) (fun v => ?_) fun v => ?_
    · have := (hb v).1; have := (hub v).2; have := (hf.pos v).le
      gcongr
    · have h2 : Real.exp (- u v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [(hub v).1])
      exact (mul_le_of_le_one_right (hf.pos v).le h2).trans (hb v).2
    · have key : ∀ w, ef f w = ef f v → u w = u v →
          Tm (3 / 2) f w * Real.exp (- ef f v - u v) ≤
            Tm (3 / 2 * Real.exp (-D)) (fun v => f v * Real.exp (- u v)) w := fun w e1 e2 => by
        rcases beg_cases w with ⟨j, h⟩ | h
        · rw [Tm_beg h, Tm_beg h, mul_pow, div_mul_eq_mul_div, mul_comm ((3 / 2 : ℝ) ^ (j + 1)),
            ← div_div, ← Real.exp_nat_mul, mul_div_assoc (f _) (Real.exp (- u _)), ← Real.exp_sub]
          have h3 := hue j w h
          rw [e1, e2] at h3
          have := hf.pos (tl^[j + 1] w)
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
            this.le) (by positivity)
          have : 0 ≤ (j : ℝ) * D := by positivity
          push_cast; linarith
        · rw [Tm_none h, Tm_none h, zero_mul]
      have k1 := key v rfl rfl
      have k2 := key (rho v) (ef_st hf.st v) (hu v)
      have e : f v * Real.exp (- u v) = A1 f v * Real.exp (- ef f v - u v) := by
        rw [exp_ef hf, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
      change f v * Real.exp (- u v) ≤ _
      rw [e, A1, Ac, Ac, add_mul]; exact add_le_add k1 k2
  · obtain ⟨u, hu, hub, hue⟩ := mane (φ := fun v => ef f v - D) (C := 2 * K)
      (fun v => by simp only [ef_st hf.st v]) (fun l y => by
        rw [SL_sub]; have := (abs_le.1 (hS l y)).2; linarith)
    have h1 : 1 ≤ Real.exp D := Real.one_le_exp hD0
    refine lamP_le_of (c := c) (C := C * Real.exp (2 * K)) (by linarith) hc
      (f := fun v => f v * Real.exp (u v)) (fun v => ?_) (fun v => ?_) fun v => ?_
    · exact (hb v).1.trans (le_mul_of_one_le_right (hf.pos v).le (Real.one_le_exp (hub v).1))
    · have := (hb v).2; have := (hub v).2
      gcongr
    · have key : ∀ w, ef f w = ef f v → u w = u v →
          Tm (3 / 2 * Real.exp D) (fun v => f v * Real.exp (u v)) w ≤
            Tm (3 / 2) f w * Real.exp (- ef f v + u v) := fun w e1 e2 => by
        rcases beg_cases w with ⟨j, h⟩ | h
        · rw [Tm_beg h, Tm_beg h, mul_pow, div_mul_eq_mul_div, mul_comm ((3 / 2 : ℝ) ^ (j + 1)),
            ← div_div, ← Real.exp_nat_mul, mul_div_assoc (f _), ← Real.exp_sub]
          have h3 := hue j w h
          rw [e1, e2] at h3
          have := hf.pos (tl^[j + 1] w)
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
            this.le) (by positivity)
          have : 0 ≤ (j : ℝ) * D := by positivity
          push_cast; linarith
        · rw [Tm_none h, Tm_none h, zero_mul]
      have k1 := key v rfl rfl
      have k2 := key (rho v) (ef_st hf.st v) (hu v)
      have e : f v * Real.exp (u v) = A1 f v * Real.exp (- ef f v + u v) := by
        rw [exp_ef hf, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
      change _ ≤ f v * Real.exp (u v)
      rw [e, A1, Ac, Ac, add_mul]; exact add_le_add k1 k2

theorem le_of_avg {f : R → ℝ} (hf : Rgl f) {D : ℝ} (hD : ∀ l, l ≠ [] → avg f l ≤ D) :
    max (Real.log (2 * lamP / 3)) (Real.log (3 / (2 * lamM))) ≤ D := by
  have hb := rate_bounds
  obtain ⟨h1, h2⟩ := rates_of_avg hf hD
  have hM : 0 < lamM := by linarith [hb.1]
  refine max_le ?_ ?_
  · rw [Real.log_le_iff_le_exp (by linarith [hb.2.2.1])]; linarith
  · rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos D).le
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at this; linarith

theorem le_ThF {d : ℕ} {f : R → ℝ} (hf : IsTab d f) :
    max (Real.log (2 * lamP / 3)) (Real.log (3 / (2 * lamM))) ≤ ThF f :=
  le_of_avg hf.rg fun _ hl => avg_le_ThF hf.rg hl

lemma isTab_one : IsTab 0 (fun _ => (1 : ℝ)) := ⟨fun _ => one_pos, fun _ _ _ => rfl⟩

lemma Th_bdd : BddBelow {s | ∃ d f, IsTab d f ∧ ThF f = s} :=
  ⟨0, by rintro _ ⟨d, f, hf, rfl⟩; exact ThF_nonneg hf.rg⟩

theorem le_Th : max (Real.log (2 * lamP / 3)) (Real.log (3 / (2 * lamM))) ≤ Th :=
  le_csInf ⟨_, 0, _, isTab_one, rfl⟩ (by rintro _ ⟨d, f, hf, rfl⟩; exact le_ThF hf)

end Ray
end DZ
end Kol
