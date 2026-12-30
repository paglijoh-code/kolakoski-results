import LimitShareThm
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Limits of the rescaled prefix sum

The set of limit maps, and the two lemmas on them.
-/

namespace Kol.Ls

open Filter Topology Steps

variable {P : ℕ → ℕ} {b : ℕ}

/-- `F` is the limit of `P ⌊t N_k⌋ / N_k`, uniformly on bounded intervals, for some `N_k → ∞`. -/
def LimitMap (P : ℕ → ℕ) (F : ℝ → ℝ) : Prop := ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
  ∀ T : ℝ, TendstoUniformlyOn (fun k (t : ℝ) => (P ⌊t * N k⌋₊ : ℝ) / N k) F atTop (Set.Icc 0 T)

/-- What is used of a limit map. -/
structure Regular (F : ℝ → ℝ) (a b : ℝ) : Prop where
  zero : F 0 = 0
  lo : ∀ t t', 0 ≤ t → t ≤ t' → t' - t ≤ F t' - F t
  hi : ∀ t t', 0 ≤ t → t ≤ t' → F t' - F t ≤ b * (t' - t)
  grow : ∀ t, 0 ≤ t → a * t ≤ F t

/-- An orbit of `F` in both directions, `o h = F^h t` with `t = o 0`. -/
def Orbit (F : ℝ → ℝ) (o : ℤ → ℝ) : Prop := (∀ h, 0 < o h) ∧ ∀ h, o (h + 1) = F (o h)

lemma floor_ratio {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => (⌊t * N k⌋₊ : ℝ) / N k) atTop (𝓝 t) := by
  exact (tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_natCast_atTop_atTop.comp hN)

lemma Steps.lip (S : Steps P b) (m n : ℕ) : |(P m : ℝ) - P n| ≤ b * |(m : ℝ) - n| := by
  rcases le_total n m with h | h
  · have h1 := S.strictMono.monotone h
    have h2 := S.add_le n (m - n)
    rw [Nat.add_sub_cancel' h] at h2
    have h3 : (P m : ℝ) ≤ P n + b * (m - n) := by
      have : (P m : ℝ) ≤ P n + b * ((m - n : ℕ) : ℝ) := by exact_mod_cast h2
      rwa [Nat.cast_sub h] at this
    have h4 : (P n : ℝ) ≤ P m := by exact_mod_cast h1
    have h5 : (n : ℝ) ≤ m := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have h1 := S.strictMono.monotone h
    have h2 := S.add_le m (n - m)
    rw [Nat.add_sub_cancel' h] at h2
    have h3 : (P n : ℝ) ≤ P m + b * (n - m) := by
      have : (P n : ℝ) ≤ P m + b * ((n - m : ℕ) : ℝ) := by exact_mod_cast h2
      rwa [Nat.cast_sub h] at this
    have h4 : (P m : ℝ) ≤ P n := by exact_mod_cast h1
    have h5 : (m : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- Fact 3 for one step: if `a_k / N_k → t` then `P a_k / N_k → F t`. -/
lemma Steps.along (S : Steps P b) {F : ℝ → ℝ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hF : ∀ T : ℝ, TendstoUniformlyOn (fun k (t : ℝ) => (P ⌊t * N k⌋₊ : ℝ) / N k) F atTop (Set.Icc 0 T))
    {a : ℕ → ℕ} {t : ℝ} (ht : 0 ≤ t) (ha : Tendsto (fun k => (a k : ℝ) / N k) atTop (𝓝 t)) :
    Tendsto (fun k => (P (a k) : ℝ) / N k) atTop (𝓝 (F t)) := by
  have h1 : Tendsto (fun k => (P ⌊t * N k⌋₊ : ℝ) / N k) atTop (𝓝 (F t)) :=
    (hF t).tendsto_at (Set.mem_Icc.2 ⟨ht, le_rfl⟩)
  have h2 := (ha.sub (floor_ratio hN ht)).abs.const_mul (b : ℝ)
  rw [sub_self, abs_zero, mul_zero] at h2
  have h3 : Tendsto (fun k => (P (a k) : ℝ) / N k - (P ⌊t * N k⌋₊ : ℝ) / N k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) h2
    rw [← sub_div, ← sub_div, Real.norm_eq_abs, abs_div, abs_div, Nat.abs_cast, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (S.lip _ _) (Nat.cast_nonneg _)
  simpa using h3.add h1

/-- Fact 3 for `h` steps. -/
theorem Steps.along_iter (S : Steps P b) {F : ℝ → ℝ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hF : ∀ T : ℝ, TendstoUniformlyOn (fun k (t : ℝ) => (P ⌊t * N k⌋₊ : ℝ) / N k) F atTop (Set.Icc 0 T))
    {a : ℕ → ℕ} {t : ℝ} (ha : Tendsto (fun k => (a k : ℝ) / N k) atTop (𝓝 t)) (h : ℕ) :
    Tendsto (fun k => (P^[h] (a k) : ℝ) / N k) atTop (𝓝 (F^[h] t)) := by
  induction h with
  | zero => exact ha
  | succ h ih =>
    simp only [Function.iterate_succ_apply']
    exact S.along hN hF (ge_of_tendsto' ih fun k => by positivity) ih

/-- `N_k → ∞` and `F` is the limit along it. -/
def Along (P : ℕ → ℕ) (F : ℝ → ℝ) (N : ℕ → ℕ) : Prop := Tendsto N atTop atTop ∧
  ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => (P ⌊t * N k⌋₊ : ℝ) / N k) atTop (𝓝 (F t))

lemma LimitMap.along {F : ℝ → ℝ} (hF : LimitMap P F) : ∃ N, Along P F N := by
  obtain ⟨N, hN, hF⟩ := hF
  exact ⟨N, hN, fun t ht => (hF t).tendsto_at (Set.mem_Icc.2 ⟨ht, le_rfl⟩)⟩

lemma floor_le (N : ℕ → ℕ) {t t' : ℝ} (h : t ≤ t') (k : ℕ) : ⌊t * N k⌋₊ ≤ ⌊t' * N k⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

lemma Steps.more (S : Steps P b) (m d : ℕ) : P m + d ≤ P (m + d) := by
  induction d with
  | zero => simp
  | succ d ih => have := S.lo (m + d); rw [← add_assoc, ← add_assoc]; omega

lemma Steps.map_zero (S : Steps P b) {F : ℝ → ℝ} {N : ℕ → ℕ} (h : Along P F N) : F 0 = 0 := by
  refine tendsto_nhds_unique (h.2 0 le_rfl) ?_
  simp only [zero_mul, Nat.floor_zero, S.zero, Nat.cast_zero, zero_div]
  exact tendsto_const_nhds

lemma Steps.map_lo (S : Steps P b) {F : ℝ → ℝ} {N : ℕ → ℕ} (H : Along P F N) {t t' : ℝ} (h0 : 0 ≤ t) (h : t ≤ t') :
    t' - t ≤ F t' - F t := by
  have l1 := (floor_ratio H.1 (h0.trans h)).sub (floor_ratio H.1 h0)
  have l2 := (H.2 t' (h0.trans h)).sub (H.2 t h0)
  refine le_of_tendsto_of_tendsto' l1 l2 fun k => ?_
  rw [← sub_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (floor_le N h k)
  have h1 : (P ⌊t * N k⌋₊ : ℝ) + d ≤ P (⌊t * N k⌋₊ + d) := by exact_mod_cast S.more _ d
  rw [hd, Nat.cast_add]; linarith

lemma Steps.map_hi (S : Steps P b) {F : ℝ → ℝ} {N : ℕ → ℕ} (H : Along P F N) {t t' : ℝ} (h0 : 0 ≤ t) (h : t ≤ t') :
    F t' - F t ≤ b * (t' - t) := by
  have l1 := ((floor_ratio H.1 (h0.trans h)).sub (floor_ratio H.1 h0)).const_mul (b : ℝ)
  have l2 := (H.2 t' (h0.trans h)).sub (H.2 t h0)
  refine le_of_tendsto_of_tendsto' l2 l1 fun k => ?_
  rw [← sub_div, ← sub_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 := (le_abs_self _).trans (S.lip ⌊t' * N k⌋₊ ⌊t * N k⌋₊)
  have h2 : (⌊t * N k⌋₊ : ℝ) ≤ ⌊t' * N k⌋₊ := by exact_mod_cast floor_le N h k
  rwa [abs_of_nonneg (sub_nonneg.2 h2)] at h1

lemma map_grow {a C : ℝ} (hG : ∀ N : ℕ, a * N - C ≤ P N) {F : ℝ → ℝ} {N : ℕ → ℕ} (H : Along P F N) {t : ℝ}
    (ht : 0 ≤ t) : a * t ≤ F t := by
  have h1 : Tendsto (fun k => C / (N k : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp H.1).const_div_atTop C
  have h2 := ((floor_ratio H.1 ht).const_mul a).sub h1
  rw [sub_zero] at h2
  refine le_of_tendsto_of_tendsto' h2 (H.2 t ht) fun k => ?_
  rw [← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right (hG _) (Nat.cast_nonneg _)

/-- A limit map is increasing, with slopes between 1 and `b`, and grows as `P` does. -/
theorem Steps.regular (S : Steps P b) {a C : ℝ} (hG : ∀ N : ℕ, a * N - C ≤ P N) {F : ℝ → ℝ} (hF : LimitMap P F) :
    Regular F a b := by
  obtain ⟨N, H⟩ := hF.along
  exact ⟨S.map_zero H, fun _ _ => S.map_lo H, fun _ _ => S.map_hi H, fun _ => map_grow hG H⟩

namespace Regular

variable {F : ℝ → ℝ} {a b : ℝ}

lemma mono (R : Regular F a b) {t t' : ℝ} (h0 : 0 ≤ t) (h : t ≤ t') : F t ≤ F t' := by
  have := R.lo t t' h0 h; linarith

lemma le_mul (R : Regular F a b) {t : ℝ} (h0 : 0 ≤ t) : F t ≤ b * t := by
  have := R.hi 0 t le_rfl h0; rwa [R.zero, sub_zero, sub_zero] at this

lemma surj (R : Regular F a b) {y : ℝ} (hy : 0 < y) : ∃ t, 0 < t ∧ F t = y := by
  have hc : ContinuousOn F (Set.Icc 0 y) := by
    have : LipschitzOnWith (Real.toNNReal |b|) F (Set.Icc 0 y) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg b)]
      have key : ∀ t t', 0 ≤ t → t ≤ t' → |F t' - F t| ≤ |b| * |t' - t| := fun t t' h0 h => by
        rw [abs_of_nonneg (by linarith [R.lo t t' h0 h]), abs_of_nonneg (sub_nonneg.2 h)]
        exact (R.hi t t' h0 h).trans (mul_le_mul_of_nonneg_right (le_abs_self b) (sub_nonneg.2 h))
      rcases le_total t t' with h | h
      · rw [abs_sub_comm (F t), abs_sub_comm t]; exact key t t' ht.1 h
      · exact key t' t ht'.1 h
    exact this.continuousOn
  have h1 : y ∈ Set.Icc (F 0) (F y) := by
    have := R.lo 0 y le_rfl hy.le
    rw [R.zero] at this ⊢
    exact ⟨hy.le, by linarith⟩
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hy.le hc h1
  refine ⟨t, lt_of_le_of_ne ht.1 fun h => ?_, e⟩
  rw [← h, R.zero] at e
  exact hy.ne e

/-- Every positive number has an orbit in both directions. -/
theorem exists_orbit (R : Regular F a b) (ha : 0 < a) {t : ℝ} (ht : 0 < t) : ∃ o, Orbit F o ∧ o 0 = t := by
  choose G hG1 hG2 using fun y : {y : ℝ // 0 < y} => R.surj y.2
  have pos : ∀ y, 0 < y → 0 < F y := fun y hy => (mul_pos ha hy).trans_le (R.grow y hy.le)
  let f : {y : ℝ // 0 < y} → {y : ℝ // 0 < y} := fun y => ⟨F y, pos y y.2⟩
  let g : {y : ℝ // 0 < y} → {y : ℝ // 0 < y} := fun y => ⟨G y, hG1 y⟩
  have hfg : ∀ y, f (g y) = y := fun y => Subtype.ext (hG2 y)
  let o : ℤ → {y : ℝ // 0 < y} := fun h => match h with
    | .ofNat n => f^[n] ⟨t, ht⟩
    | .negSucc n => g^[n + 1] ⟨t, ht⟩
  refine ⟨fun h => (o h : ℝ), ⟨fun h => (o h).2, fun h => ?_⟩, rfl⟩
  change ((o (h + 1)) : ℝ) = (f (o h) : ℝ)
  congr 1
  match h with
  | .ofNat n => exact Function.iterate_succ_apply' f n _
  | .negSucc 0 => exact (hfg _).symm
  | .negSucc (n + 1) =>
    change g^[n + 1] _ = f (g^[n + 1 + 1] _)
    rw [Function.iterate_succ_apply' g (n + 1), hfg]

/-- Orbits do not cross. -/
lemma compare (R : Regular F a b) {o p : ℤ → ℝ} (ho : Orbit F o) (hp : Orbit F p) (h0 : o 0 ≤ p 0) (h : ℤ) :
    o h ≤ p h := by
  induction h using Int.induction_on with
  | zero => exact h0
  | succ i ih => rw [ho.2, hp.2]; exact R.mono (ho.1 _).le ih
  | pred i ih =>
    by_contra hlt
    have h1 := R.lo _ _ (hp.1 (-(i : ℤ) - 1)).le (not_le.1 hlt).le
    rw [← ho.2, ← hp.2, sub_add_cancel] at h1
    linarith [not_le.1 hlt]

end Regular

/-- A bounded sequence whose differences converge has differences that tend to 0. -/
lemma diff_zero {e : ℕ → ℝ} {B L : ℝ} (hB : ∀ n, |e n| ≤ B) (h : Tendsto (fun n => e (n + 1) - e n) atTop (𝓝 L)) :
    L = 0 := by
  have h1 := h.cesaro
  refine tendsto_nhds_unique h1 (squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat (2 * B)))
  rw [Finset.sum_range_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact (abs_sub _ _).trans (by linarith [hB n, hB 0])

lemma orbit_shift {F : ℝ → ℝ} {o : ℤ → ℝ} (ho : Orbit F o) (k : ℤ) : Orbit F fun h => o (h + k) :=
  ⟨fun h => ho.1 _, fun h => by
    change o (h + 1 + k) = F (o (h + k))
    rw [add_right_comm]; exact ho.2 _⟩

/-- **Lemma 3 (squeeze).** The limits of the ratios of an orbit, upwards and downwards, do not depend on the orbit. -/
theorem squeeze {F : ℝ → ℝ} {a b : ℝ} (R : Regular F a b) (ha : 1 < a) {o p : ℤ → ℝ} (ho : Orbit F o)
    (hp : Orbit F p) :
    (∀ m m', Tendsto (fun n : ℕ => o (n + 1) / o n) atTop (𝓝 m) →
      Tendsto (fun n : ℕ => p (n + 1) / p n) atTop (𝓝 m') → m = m') ∧
    ∀ m m', Tendsto (fun n : ℕ => o (-n + 1) / o (-n)) atTop (𝓝 m) →
      Tendsto (fun n : ℕ => p (-n + 1) / p (-n)) atTop (𝓝 m') → m = m' := by
  wlog h0 : o 0 ≤ p 0 generalizing o p
  · obtain ⟨h1, h2⟩ := this hp ho (not_le.1 h0).le
    exact ⟨fun m m' a1 a2 => (h1 m' m a2 a1).symm, fun m m' a1 a2 => (h2 m' m a2 a1).symm⟩
  have ha0 : 0 < a := by linarith
  have ratio1 : ∀ {q : ℤ → ℝ}, Orbit F q → ∀ h, a ≤ q (h + 1) / q h := fun hq h => by
    rw [le_div_iff₀ (hq.1 h), hq.2]; exact R.grow _ (hq.1 h).le
  have hb : 0 < b := by
    have h1 := R.grow _ (ho.1 0).le
    have h2 := R.le_mul (ho.1 0).le
    by_contra hneg
    have h3 := mul_pos ha0 (ho.1 0)
    have h4 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (ho.1 0).le
    linarith
  -- the second orbit is at most `k` steps ahead
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p 0 ≤ o k := by
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually_ge_atTop (p 0 / o 0)).exists
    refine ⟨k, ?_⟩
    rw [div_le_iff₀ (ho.1 0)] at hk
    refine hk.trans ?_
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [ho.2, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih ha0.le).trans (R.grow _ (ho.1 _).le)
  have up : ∀ (k : ℕ) h, o (h + k) ≤ b ^ k * o h := by
    intro k h
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [← add_assoc, ho.2, pow_succ', mul_assoc]
      exact (R.le_mul (ho.1 _).le).trans (mul_le_mul_of_nonneg_left ih hb.le)
  have c1 : ∀ h, o h ≤ p h := R.compare ho hp h0
  have c2 : ∀ h, p h ≤ b ^ k * o h := fun h =>
    (R.compare hp (orbit_shift ho k) (by rwa [zero_add]) h).trans (up k h)
  have dB : ∀ h, |Real.log (p h) - Real.log (o h)| ≤ Real.log (b ^ k) := fun h => by
    have h1 := Real.log_le_log (ho.1 h) (c1 h)
    have h2 := Real.log_le_log (hp.1 h) (c2 h)
    rw [Real.log_mul (pow_pos hb k).ne' (ho.1 h).ne'] at h2
    rw [abs_of_nonneg (by linarith)]; linarith
  have lr : ∀ {q : ℤ → ℝ}, Orbit F q → ∀ h, Real.log (q (h + 1) / q h) = Real.log (q (h + 1)) - Real.log (q h) :=
    fun hq h => Real.log_div (hq.1 _).ne' (hq.1 _).ne'
  constructor
  · intro m m' h1 h2
    have m1 : 0 < m := ha0.trans_le (ge_of_tendsto' h1 fun n => ratio1 ho n)
    have m2 : 0 < m' := ha0.trans_le (ge_of_tendsto' h2 fun n => ratio1 hp n)
    have h3 := (h2.log m2.ne').sub (h1.log m1.ne')
    have h4 := diff_zero (e := fun n : ℕ => Real.log (p n) - Real.log (o n)) (fun n => dB n) (h3.congr fun n => by
      rw [lr ho, lr hp]; push_cast; ring)
    exact (Real.log_injOn_pos m2 m1 (sub_eq_zero.1 h4)).symm
  · intro m m' h1 h2
    have m1 : 0 < m := ha0.trans_le (ge_of_tendsto' h1 fun n => ratio1 ho _)
    have m2 : 0 < m' := ha0.trans_le (ge_of_tendsto' h2 fun n => ratio1 hp _)
    have h3 := ((h1.log m1.ne').sub (h2.log m2.ne')).comp (tendsto_add_atTop_nat 1)
    have h4 := diff_zero (e := fun n : ℕ => Real.log (p (-n)) - Real.log (o (-n))) (fun n => dB _) (h3.congr fun n => by
      simp only [Function.comp_apply]
      rw [lr ho, lr hp, show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring]; ring)
    exact Real.log_injOn_pos m1 m2 (sub_eq_zero.1 h4)

/-- **Lemma 4**, the first part: without fixed falls the ratios of every orbit of a limit map do not decrease. -/
theorem Steps.ratios_mono (S : Steps P b) (H : ND P) {F : ℝ → ℝ} (hF : LimitMap P F) {a C : ℝ} (ha : 0 < a)
    (hG : ∀ N : ℕ, a * N - C ≤ P N) {t : ℝ} (ht : 0 < t) : F t / t ≤ F (F t) / F t := by
  have R := S.regular hG hF
  obtain ⟨N, hN, hF⟩ := hF
  have Fpos : 0 < F t := (mul_pos ha ht).trans_le (R.grow t ht.le)
  have hNr : Tendsto (fun k => (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have n1 := floor_ratio hN ht.le
  have n2 := S.along hN hF ht.le n1
  have n3 := S.along hN hF Fpos.le n2
  have n4 : Tendsto (fun k => ⌊t * N k⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp (hNr.const_mul_atTop ht)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [← sub_le_iff_le_add']
  refine le_of_tendsto ((n2.div n1 ht.ne').sub (n3.div n2 Fpos.ne')) ?_
  filter_upwards [n4.eventually (S.nd_iff.1 H ε hε), hN.eventually_gt_atTop 0] with k hk hk0
  have : (N k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  simp only [Pi.div_apply]
  rwa [div_div_div_cancel_right₀ this, div_div_div_cancel_right₀ this]

/-- **Lemma 4**, the second part: if the ratios of one orbit tend to `β` in both directions, then `F t = β t`. -/
theorem Steps.linear (S : Steps P b) (H : ND P) {F : ℝ → ℝ} (hF : LimitMap P F) {a C : ℝ} (ha : 1 < a)
    (hG : ∀ N : ℕ, a * N - C ≤ P N) {o : ℤ → ℝ} (ho : Orbit F o) {β : ℝ}
    (h1 : Tendsto (fun n : ℕ => o (n + 1) / o n) atTop (𝓝 β))
    (h2 : Tendsto (fun n : ℕ => o (-n + 1) / o (-n)) atTop (𝓝 β)) : ∀ t, 0 ≤ t → F t = β * t := by
  have R := S.regular hG hF
  have ha0 : 0 < a := by linarith
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [R.zero, mul_zero]
  obtain ⟨p, hp, hp0⟩ := R.exists_orbit ha0 ht
  have hm : Monotone fun h : ℤ => p (h + 1) / p h := by
    refine monotone_int_of_le_succ fun h => ?_
    rw [hp.2 (h + 1), hp.2 h]
    exact S.ratios_mono H hF ha0 hG (hp.1 h)
  have hb : ∀ h, 0 ≤ p (h + 1) / p h ∧ p (h + 1) / p h ≤ b := fun h =>
    ⟨div_nonneg (hp.1 _).le (hp.1 _).le, by rw [div_le_iff₀ (hp.1 h), hp.2]; exact R.le_mul (hp.1 h).le⟩
  have t1 := tendsto_atTop_ciSup (f := fun n : ℕ => p (n + 1) / p n)
    (fun m n h => hm (by exact_mod_cast h)) ⟨b, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩
  have t2 := tendsto_atTop_ciInf (f := fun n : ℕ => p (-n + 1) / p (-n))
    (fun m n h => hm (by have : (m : ℤ) ≤ n := by exact_mod_cast h
                         linarith)) ⟨0, by rintro _ ⟨n, rfl⟩; exact (hb _).1⟩
  have q := squeeze R ha ho hp
  rw [← q.1 _ _ h1 t1] at t1
  rw [← q.2 _ _ h2 t2] at t2
  have u1 : p (0 + 1) / p 0 ≤ β := ge_of_tendsto' t1 fun n => hm (by positivity)
  have u2 : β ≤ p (0 + 1) / p 0 := le_of_tendsto' t2 fun n => hm (by simp)
  have e := le_antisymm u1 u2
  rw [hp.2, hp0, div_eq_iff ht.ne'] at e
  exact e

end Kol.Ls

#print axioms Kol.Ls.squeeze
#print axioms Kol.Ls.Steps.linear
#print axioms Kol.Ls.Steps.along_iter
