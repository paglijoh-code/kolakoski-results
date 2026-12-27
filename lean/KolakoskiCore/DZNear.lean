import KolakoskiCore.DZJensen

/-!
# dekking-zero-one, §10.10: Theorem 18 (laws near symmetry)

* `rhoL`, `UR`, `ok_all`: Tables 10.1 and 10.2, as a kernel check over the prefixes of length 9.
* `theorem18a`: `E_β min(k - 1, 4) ≥ 73/102 - √(2 · JS(β) · V(s))`.
* `theorem18b`: `JS(β) ≥ (1 - s)(log 2 - H₂(min{s/(1 - s), ½}))`.
* `theorem18c`, `theorem18c_opt`: the bounds (10.18) and (10.19).
* `theorem18_symm`, `theorem18_viol`: the consequences.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology InformationTheory
open scoped ENNReal

/-! ### The finite tables -/

/-- The reflection `ρ` on prefixes. -/
def rhoL : List Bool → List Bool
  | [] => []
  | c :: ts => c :: J (Bf [c] (Bf [c] ts))

/-- The member of the class with second letter `b`. -/
def repL (b : Bool) (l : List Bool) : List Bool := if l.getD 1 false = b then l else rhoL l

/-- The potential `U` of Table 10.2, on prefixes of representatives. -/
def UR : List Bool → ℕ
  | true :: true :: _ :: _ :: false :: _ => 36
  | true :: true :: true :: true :: true :: _ => 3
  | true :: true :: false :: false :: true :: _ => 3
  | true :: true :: false :: true :: true :: _ => 1
  | true :: true :: true :: false :: true :: _ => 0
  | false :: true :: false :: true :: _ => 291
  | false :: true :: false :: false :: _ => 422
  | false :: true :: true :: false :: _ => 364
  | false :: true :: true :: true :: true :: _ => 262
  | false :: true :: true :: true :: false :: _ => 393
  | _ => 0

/-- `U([w])` from a prefix of `w`. -/
def UL (l : List Bool) : ℕ := UR (repL true l)

/-- `min(k - 1, 4)` from a prefix. -/
def costL (l : List Bool) : ℕ :=
  if l.getD 0 false then 0 else if l.getD 1 false then 1 else if l.getD 2 false then 2
    else if l.getD 3 false then 3 else 4

/-- A lower bound for `Z`. -/
def ZL (l : List Bool) : ℤ :=
  204 * costL l + (if costL l < 4 then (UL ((l.drop (costL l + 1)).take 5) : ℤ) else 0)
    - UL (l.take 5)

/-- The amplitude: `182` at type 2, `335` at type 1. -/
def aL (l : List Bool) : ℤ := if l.getD 0 false then 182 else 335

/-- The three inequalities of Table 10.2 used in the proof. -/
def okL (l : List Bool) : Bool :=
  decide (146 - aL l ≤ ZL (repL true l)) && decide (146 - aL l ≤ ZL (repL false l))
   && decide (292 ≤ ZL (repL true l) + ZL (repL false l))

/-- Table 10.1: the costs and the target types at type-1 states. -/
def ok1 (l : List Bool) : Bool :=
  l.getD 0 false || (decide (costL (repL true l) = 1) &&
   (((!(repL true l).getD 2 false) && decide (costL (repL false l) = 2)) ||
    ((repL true l).getD 2 false && decide (3 ≤ costL (repL false l)))))

lemma ok_all : ∀ f : Fin 9 → Bool, okL (List.ofFn f) = true ∧ ok1 (List.ofFn f) = true := by
  decide +kernel

lemma UL_le_all : ∀ f : Fin 5 → Bool, UL (List.ofFn f) ≤ 422 := by decide +kernel

/-! ### From prefixes to rays -/

lemma pre_rho (n : ℕ) (v : R) : pre n (rho v) = rhoL (pre n v) := by
  cases n with
  | zero => rfl
  | succ n => rw [pre_cons, pre_cons, rhoL, rho_zero, rho, tl_cons, pre_cp, pre_g, pre_g]

lemma getD_pre {n i : ℕ} (h : i < n) (v : R) : (pre n v).getD i false = v i := by
  simp [pre, List.getD, h]

lemma pre_ci {n : ℕ} (h : 1 < n) (b : Bool) (w : R) : pre n (ci b w) = repL b (pre n w) := by
  rw [repL, getD_pre h]
  cases hw : w 1 <;> cases b <;> simp [ci, can, hw, rho_rho, ← pre_rho]

lemma take_pre {m n : ℕ} (h : m ≤ n) (v : R) : (pre n v).take m = pre m v := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp [pre]

lemma drop_pre (m n : ℕ) (v : R) : (pre (m + n) v).drop m = pre n (tl^[m] v) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [pre, tl_iter_apply, Nat.add_comm]

/-- The prefix formulas (10.14), on words of length 6. -/
def okP (l : List Bool) : Bool :=
  let r := rhoL l
  let x := fun i => l.getD i false
  let y := fun i => r.getD i false
  if x 0 then y 4 == x 4 && (!x 1 || (!y 1 && y 2 == !x 2 && y 3 == !x 3 &&
      y 5 == (x 5 ^^ (x 2 == x 3))))
  else y 1 == !x 1 && y 2 == !x 2 && y 3 == x 3 && y 4 == (x 4 ^^ !(x 1 == x 2))

lemma okP_all : ∀ f : Fin 6 → Bool, okP (List.ofFn f) = true := by decide +kernel

/-- **(10.14)**, first letter `1`: `ρ(1 a b d e …) = 1 ā b̄ d e′ …`. -/
theorem eq1014_one {v : R} (h : v 0 = false) : rho v 1 = !v 1 ∧ rho v 2 = !v 2 ∧ rho v 3 = v 3 ∧
    rho v 4 = (v 4 ^^ !(v 1 == v 2)) := by
  have := okP_all fun i => v i
  rw [show List.ofFn (fun i : Fin 6 => v i) = pre 6 v from rfl, okP] at this
  simp only [← pre_rho, getD_pre (show 0 < 6 by omega), getD_pre (show 1 < 6 by omega),
    getD_pre (show 2 < 6 by omega), getD_pre (show 3 < 6 by omega), getD_pre (show 4 < 6 by omega),
    getD_pre (show 5 < 6 by omega), h] at this
  simpa [and_assoc] using this

/-- **(10.14)**, first letter `2`: the fifth letter never changes, and
`ρ(2 2 i j a f …) = 2 1 ī j̄ a f′ …`. -/
theorem eq1014_two {v : R} (h : v 0 = true) : rho v 4 = v 4 ∧
    (v 1 = true → rho v 1 = false ∧ rho v 2 = !v 2 ∧ rho v 3 = !v 3 ∧
      rho v 5 = (v 5 ^^ (v 2 == v 3))) := by
  have := okP_all fun i => v i
  rw [show List.ofFn (fun i : Fin 6 => v i) = pre 6 v from rfl, okP] at this
  simp only [← pre_rho, getD_pre (show 0 < 6 by omega), getD_pre (show 1 < 6 by omega),
    getD_pre (show 2 < 6 by omega), getD_pre (show 3 < 6 by omega), getD_pre (show 4 < 6 by omega),
    getD_pre (show 5 < 6 by omega), h] at this
  cases h1 : v 1 <;> simp_all [and_assoc]

/-- `min(k - 1, 4)`. -/
def cst (v : R) : ℕ :=
  if v 0 then 0 else if v 1 then 1 else if v 2 then 2 else if v 3 then 3 else 4

lemma costL_pre (v : R) : costL (pre 9 v) = cst v := by
  rw [costL, getD_pre (by omega), getD_pre (by omega), getD_pre (by omega), getD_pre (by omega),
    cst]

lemma cst_le (v : R) : cst v ≤ 4 := by rw [cst]; split_ifs <;> omega

lemma cst_beg {j : ℕ} {v : R} (h : Beg j v) : cst v = min j 4 := by
  obtain ⟨h1, h2⟩ := h
  rcases j with _ | _ | _ | _ | j
  · simp [cst, h2]
  · simp [cst, h2, h1 0]
  · simp [cst, h2, h1 0, h1 1]
  · simp [cst, h2, h1 0, h1 1, h1 2]
  · simp [cst, h1 0, h1 1, h1 2, h1 3]

lemma beg_cst {v : R} (h : cst v < 4) : Beg (cst v) v := by
  rcases beg_cases v with ⟨j, hj⟩ | hn
  · have := cst_beg hj
    rwa [show cst v = j by omega]
  · simp [cst, hn] at h

lemma nx_cst {v : R} (h : cst v < 4) : nx v = tl^[cst v + 1] v := nx_beg (beg_cst h)

lemma nx_zero {v : R} (h : cst v < 4) : nx v 0 = v (cst v + 1) := by
  rw [nx_cst h, tl_iter_apply, Nat.zero_add]

/-- The potential on rays. -/
def Up5 (w : R) : ℝ := UL (pre 5 w)

lemma Up5_nonneg (w : R) : 0 ≤ Up5 w := Nat.cast_nonneg _

lemma Up5_le (w : R) : Up5 w ≤ 422 := by
  rw [Up5]; exact_mod_cast UL_le_all fun i => w i

lemma Up5_st : IsSt Up5 := fun w => by
  rw [Up5, Up5, UL, UL, ← pre_ci (by omega), ← pre_ci (by omega), ci_st]

lemma pre_agr {n : ℕ} {v w : R} (h : Agr n v w) : pre n v = pre n w :=
  congrArg List.ofFn (funext fun i => h i i.2)

lemma Up5_meas : Measurable Up5 :=
  (DepN.measurable (n := 5) (X := Up5) fun v w h => by
    simp only [Up5, pre_agr h]).mono (Fil.le 5) le_rfl

lemma cst_agr {v w : R} (h : Agr 4 v w) : cst v = cst w := by
  rw [cst, cst, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

lemma cst_meas : Measurable fun w => (cst w : ℝ) :=
  (DepN.measurable (n := 4) (X := fun w => (cst w : ℝ)) fun v w h => by
    simp only [cst_agr h]).mono (Fil.le 4) le_rfl

/-- The potential at the target (`0` if there is no `2`). -/
noncomputable def Ut (w : R) : ℝ := if kk w = 0 then 0 else Up5 (nx w)

lemma Ut_bd (w : R) : 0 ≤ Ut w ∧ Ut w ≤ 422 := by
  rw [Ut]; split_ifs
  exacts [by norm_num, ⟨Up5_nonneg _, Up5_le _⟩]

lemma Ut_meas : Measurable Ut :=
  Measurable.ite (measurable_kk (measurableSet_singleton 0)) measurable_const
    (Up5_meas.comp measurable_nx)

/-- `Z = 204 min(k - 1, 4) + U(y(w)) - U([w])`. -/
noncomputable def Zr (w : R) : ℝ := 204 * cst w + (Ut w - Up5 w)

lemma Zr_meas : Measurable Zr := (cst_meas.const_mul _).add (Ut_meas.sub Up5_meas)

lemma Zr_bd (w : R) : |Zr w| ≤ 2000 := by
  have h1 : (cst w : ℝ) ≤ 4 := by exact_mod_cast cst_le w
  have h2 : (0:ℝ) ≤ cst w := Nat.cast_nonneg _
  have := Ut_bd w; have := Up5_nonneg w; have := Up5_le w
  rw [Zr, abs_le]; constructor <;> linarith

lemma ZL_le (w : R) : (ZL (pre 9 w) : ℝ) ≤ Zr w := by
  have e5 : UL ((pre 9 w).take 5) = Up5 w := by rw [take_pre (by omega), Up5]
  rw [ZL, Zr, costL_pre]
  by_cases h : cst w < 4
  · have e : ((pre 9 w).drop (cst w + 1)).take 5 = pre 5 (nx w) := by
      have : 9 = (cst w + 1) + (8 - cst w) := by omega
      rw [this, drop_pre, take_pre (by omega), nx_cst h]
    have hk : kk w ≠ 0 := by rw [kk_beg (beg_cst h)]; omega
    rw [ite_eq_left h, e, Ut, ite_eq_right hk]
    push_cast; rw [e5]; simp only [Up5]; linarith
  · rw [ite_eq_right h]
    push_cast; rw [e5]; linarith [(Ut_bd w).1]

/-- The amplitude on rays. -/
def amp (w : R) : ℝ := if w 0 then 182 else 335

lemma tab2 (w : R) : 146 - amp w ≤ Zr (ci true w) ∧ 146 - amp w ≤ Zr (ci false w) ∧
    292 ≤ Zr (ci true w) + Zr (ci false w) := by
  have h : okL (pre 9 w) = true := (ok_all fun i => w i).1
  rw [okL, ← pre_ci (by omega), ← pre_ci (by omega)] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ha : ((aL (pre 9 w) : ℤ) : ℝ) = amp w := by
    rw [aL, getD_pre (by omega), amp]; split_ifs <;> norm_num
  have h1' : ((146 - aL (pre 9 w) : ℤ) : ℝ) ≤ ZL (pre 9 (ci true w)) := by exact_mod_cast h1
  have h2' : ((146 - aL (pre 9 w) : ℤ) : ℝ) ≤ ZL (pre 9 (ci false w)) := by exact_mod_cast h2
  have h3' : (292 : ℝ) ≤ ZL (pre 9 (ci true w)) + ZL (pre 9 (ci false w)) := by exact_mod_cast h3
  push_cast at h1' h2'
  rw [ha] at h1' h2'
  have := ZL_le (ci true w); have := ZL_le (ci false w)
  exact ⟨by linarith, by linarith, by linarith⟩

lemma tab1 {w : R} (h0 : w 0 = false) : cst (ci true w) = 1 ∧
    ((ci true w 2 = false ∧ cst (ci false w) = 2) ∨ (ci true w 2 = true ∧ 3 ≤ cst (ci false w))) := by
  have h : ok1 (pre 9 w) = true := (ok_all fun i => w i).2
  rw [ok1, ← pre_ci (by omega), ← pre_ci (by omega), costL_pre, costL_pre, getD_pre (by omega),
    getD_pre (by omega), h0] at h
  simpa using h

lemma ci_zero (b : Bool) (w : R) : ci b w 0 = w 0 := by
  cases b <;> simp [ci, can_zero]

/-! ### Integrals under an admissible law -/

/-- `s = β{w₀ = 1}`. -/
noncomputable def s1 (β : Measure R) : ℝ := β.real {w | w 0 = false}

/-- `E_β min(k - 1, 4)`. -/
noncomputable def Em4 (β : Measure R) : ℝ := ∫ w, min ((kk w : ℝ) - 1) 4 ∂β

section
variable {β : Measure R}

lemma Adm.int_nx (hβ : Adm β) {f : R → ℝ} (hf : Measurable f) (hs : IsSt f) :
    ∫ w, f (nx w) ∂β = ∫ w, f w ∂β := by
  calc _ = ∫ w, f ((can ∘ nx) w) ∂β := integral_congr_ae (ae_of_all _ fun w => (hs.can _).symm)
    _ = ∫ x, f x ∂(β.map (can ∘ nx)) :=
        (integral_map (measurable_can.comp measurable_nx).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂(β.map can) := by rw [hβ.stat]
    _ = ∫ w, f (can w) ∂β := integral_map measurable_can.aemeasurable hf.aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ fun w => hs.can _)

lemma int_type [IsProbabilityMeasure β] (x y : ℝ) :
    ∫ w, (if w 0 then x else y) ∂β = (1 - s1 β) * x + s1 β * y := by
  have hS : MeasurableSet {w : R | w 0 = false} := by
    have : {w : R | w 0 = false} = {w | w 0 = true}ᶜ := by ext w; simp
    rw [this]; exact (measurableSet_one 0).compl
  have e : ∀ w : R, (if w 0 then x else y)
      = x + (y - x) * ({w : R | w 0 = false}.indicator (1 : R → ℝ)) w := fun w => by
    cases h : w 0 <;> simp [Set.indicator, h]
  have hI : Integrable ({w : R | w 0 = false}.indicator (1 : R → ℝ)) β :=
    (integrable_const (1:ℝ)).indicator hS
  rw [integral_congr_ae (ae_of_all _ e), integral_add (integrable_const _)
    (hI.const_mul _), integral_const_mul,
    integral_indicator_one hS]
  simp [s1]; ring

lemma s1_nonneg : 0 ≤ s1 β := measureReal_nonneg

lemma s1_le [IsProbabilityMeasure β] : s1 β ≤ 1 := measureReal_le_one

lemma Adm.cst_ae (hβ : Adm β) : ∀ᵐ w ∂β, min ((kk w : ℝ) - 1) 4 = cst w := by
  filter_upwards [hβ.fin] with w ⟨j, hj⟩
  rw [kk_beg hj, cst_beg hj]; push_cast; rw [add_sub_cancel_right]

lemma Adm.Em4_eq (hβ : Adm β) : Em4 β = ∫ w, (cst w : ℝ) ∂β := integral_congr_ae hβ.cst_ae

lemma cst_int [IsProbabilityMeasure β] : Integrable (fun w => (cst w : ℝ)) β :=
  integrable_of_bd cst_meas (C := 4) fun w => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast cst_le w

lemma Adm.km_int (hβ : Adm β) : Integrable (fun w => (kk w : ℝ) - 1) β := by
  have := hβ.prob; exact hβ.int.sub (integrable_const _)

lemma Adm.km_eq (hβ : Adm β) : ∫ w, ((kk w : ℝ) - 1) ∂β = Ek β - 1 := by
  have := hβ.prob
  rw [integral_sub hβ.int (integrable_const _)]; simp [Ek]

lemma Adm.Em4_le (hβ : Adm β) : Em4 β ≤ Ek β - 1 := by
  have := hβ.prob
  rw [← hβ.km_eq]
  exact integral_mono_ae (cst_int.congr (hβ.cst_ae.mono fun _ h => h.symm)) hβ.km_int
    (ae_of_all _ fun w => min_le_left _ _)

/-- `u ≥ s`. -/
lemma Adm.s1_le_u (hβ : Adm β) : s1 β ≤ Ek β - 1 := by
  have := hβ.prob
  have h := int_type (β := β) 0 1
  rw [mul_zero, zero_add, mul_one] at h
  rw [← h, ← hβ.km_eq]
  refine integral_mono_ae (integrable_of_bd (measurable_sel measurable_const measurable_const 0)
    (C := 1) fun w => by split_ifs <;> simp) hβ.km_int ?_
  filter_upwards [hβ.fin] with w ⟨j, hj⟩
  rw [kk_beg hj]; push_cast
  rcases j with _ | j
  · have : w 0 = true := hj.2
    simp [this]
  · split_ifs <;> push_cast <;> linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

/-! ### Pinsker's inequality for two points -/

lemma pinsker_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.binEntropy (1 / 2 + x) + 2 * x ^ 2 ≤ Real.log 2 := by
  have hc : ContinuousOn (fun x : ℝ => Real.binEntropy (1 / 2 + x) + 2 * x ^ 2) (Icc 0 (1 / 2)) :=
    ((Real.binEntropy_continuous.comp (continuous_const.add continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).continuousOn
  have hd : ∀ x ∈ Ioo (0:ℝ) (1 / 2), HasDerivAt
      (fun x : ℝ => Real.binEntropy (1 / 2 + x) + 2 * x ^ 2)
      ((Real.log (1 - (1 / 2 + x)) - Real.log (1 / 2 + x)) * 1 + 2 * (2 * x)) x := fun x hx => by
    have h1 : HasDerivAt (fun x : ℝ => 1 / 2 + x) 1 x := (hasDerivAt_id x).const_add _
    have h2 := (Real.hasDerivAt_binEntropy (p := 1 / 2 + x) (by linarith [hx.1])
      (by linarith [hx.2])).comp x h1
    have h3 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul 2
    exact h2.add h3
  have ha : AntitoneOn (fun x : ℝ => Real.binEntropy (1 / 2 + x) + 2 * x ^ 2) (Icc 0 (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x hx).deriv]
      have p1 : 0 < 1 / 2 - x := by linarith [hx.2]
      have p2 : 0 < 1 / 2 + x := by linarith [hx.1]
      have h := Real.le_log_one_add_of_nonneg (x := 2 * x / (1 / 2 - x))
        (div_nonneg (by linarith [hx.1]) p1.le)
      have e1 : 1 + 2 * x / (1 / 2 - x) = (1 / 2 + x) / (1 / 2 - x) := by
        rw [eq_div_iff p1.ne', add_mul, div_mul_cancel₀ _ p1.ne']; ring
      have e2 : 2 * (2 * x / (1 / 2 - x)) / (2 * x / (1 / 2 - x) + 2) = 4 * x := by
        rw [div_add' _ _ _ p1.ne', show 2 * x + 2 * (1 / 2 - x) = 1 by ring, ← mul_div_assoc,
          div_div_div_cancel_right₀ p1.ne']
        ring
      rw [e1, e2, Real.log_div p2.ne' p1.ne'] at h
      rw [show 1 - (1 / 2 + x) = 1 / 2 - x by ring]
      linarith
  have := ha (left_mem_Icc.2 (by norm_num)) ⟨h0, h1⟩ h0
  have e : Real.binEntropy (1 / 2) = Real.log 2 := by rw [one_div]; exact Real.binEntropy_two_inv
  simpa [e] using this

/-- **Pinsker's inequality** for two points. -/
lemma pinsker {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    2 * (p - 1 / 2) ^ 2 ≤ Real.log 2 - Real.binEntropy p := by
  rcases le_total (1 / 2) p with h | h
  · have := pinsker_half (x := p - 1 / 2) (by linarith) (by linarith)
    rw [add_sub_cancel] at this; linarith
  · have := pinsker_half (x := 1 / 2 - p) (by linarith) (by linarith)
    rw [show 1 / 2 + (1 / 2 - p) = 1 - p by ring, Real.binEntropy_one_sub] at this
    nlinarith

lemma JS_int [IsProbabilityMeasure β] :
    JS β (β.map rho) = ∫ w, (Real.log 2 - Real.binEntropy (pr β w)) ∂β := by
  rw [JS_rho, integral_sub (integrable_const _) binEntropy_int]; simp [Hc]

lemma JS_int_int [IsProbabilityMeasure β] :
    Integrable (fun w => Real.log 2 - Real.binEntropy (pr β w)) β :=
  (integrable_const _).sub binEntropy_int

/-! ### (10.16) -/

/-- `V(s)`. -/
noncomputable def V18 (s : ℝ) : ℝ := ((1 - s) * 182 ^ 2 + s * 335 ^ 2) / 204 ^ 2

/-- **Theorem 18(a)**, inequality (10.16). -/
theorem theorem18a (hβ : Adm β) :
    73 / 102 - √(2 * JS β (β.map rho) * V18 (s1 β)) ≤ Em4 β := by
  have := hβ.prob
  have hds : Measurable fun w => pr β w - 1 / 2 := pr_meas.sub_const _
  have hdb : ∀ᵐ w ∂β, |pr β w - 1 / 2| ≤ 1 / 2 := by
    filter_upwards [pr_bd (β := β)] with w hw
    rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
  have ham : Measurable amp := measurable_sel measurable_const measurable_const 0
  have hab : ∀ w, 0 ≤ amp w ∧ amp w ≤ 335 := fun w => by rw [amp]; split_ifs <;> norm_num
  -- the three integrals
  have iD : Integrable (fun w => (pr β w - 1 / 2) ^ 2) β := by
    refine Integrable.of_bound (hds.pow_const 2).aestronglyMeasurable (1 / 4) ?_
    filter_upwards [hdb] with w hw
    rw [Real.norm_eq_abs, abs_pow]; nlinarith [abs_nonneg (pr β w - 1 / 2)]
  have iB : Integrable (fun w => amp w * |pr β w - 1 / 2|) β := by
    refine Integrable.of_bound (ham.mul hds.abs).aestronglyMeasurable (335 / 2) ?_
    filter_upwards [hdb] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hab w).1]
    nlinarith [abs_nonneg (pr β w - 1 / 2), (hab w).1, (hab w).2]
  have iA : Integrable (fun w => amp w ^ 2) β :=
    integrable_of_bd (ham.pow_const 2) (C := 335 ^ 2) fun w => by
      rw [abs_pow, abs_of_nonneg (hab w).1]; exact pow_le_pow_left₀ (hab w).1 (hab w).2 2
  set A := ∫ w, amp w ^ 2 ∂β with hA
  set D := ∫ w, (pr β w - 1 / 2) ^ 2 ∂β with hD
  set B := ∫ w, amp w * |pr β w - 1 / 2| ∂β with hB
  have eA : A = (1 - s1 β) * 182 ^ 2 + s1 β * 335 ^ 2 := by
    rw [hA, ← int_type]
    exact integral_congr_ae (ae_of_all _ fun w => by dsimp only [amp]; split_ifs <;> rfl)
  have hA0 : 0 < A := by
    rw [eA]; nlinarith [s1_nonneg (β := β), s1_le (β := β)]
  have hD0 : 0 ≤ D := integral_nonneg fun w => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun w => mul_nonneg (hab w).1 (abs_nonneg _)
  have hCS : B ^ 2 ≤ A * D := by
    have h : 0 ≤ ∫ w, (A * |pr β w - 1 / 2| - B * amp w) ^ 2 ∂β :=
      integral_nonneg fun w => sq_nonneg _
    have e : ∀ w, (A * |pr β w - 1 / 2| - B * amp w) ^ 2
        = A ^ 2 * (pr β w - 1 / 2) ^ 2 - 2 * A * B * (amp w * |pr β w - 1 / 2|)
          + B ^ 2 * amp w ^ 2 := fun w => by
      rw [← sq_abs (pr β w - 1 / 2)]; ring
    rw [integral_congr_ae (ae_of_all _ e),
      integral_add (f := fun w => A ^ 2 * (pr β w - 1 / 2) ^ 2
        - 2 * A * B * (amp w * |pr β w - 1 / 2|)) ((iD.const_mul _).sub (iB.const_mul _))
        (iA.const_mul _), integral_sub (iD.const_mul _) (iB.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, ← hA, ← hD, ← hB] at h
    have : 0 ≤ A * (A * D - B ^ 2) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right this hA0]
  -- Pinsker
  have hP : 2 * D ≤ JS β (β.map rho) := by
    rw [JS_int, hD, ← integral_const_mul]
    refine integral_mono_ae (iD.const_mul _) JS_int_int ?_
    filter_upwards [pr_bd (β := β)] with w hw using pinsker hw.1 hw.2
  -- the potential
  have iU : Integrable Up5 β := integrable_of_bd Up5_meas (C := 422) fun w => by
    rw [abs_of_nonneg (Up5_nonneg w)]; exact Up5_le w
  have iUt : Integrable Ut β := integrable_of_bd Ut_meas (C := 422) fun w => by
    rw [abs_of_nonneg (Ut_bd w).1]; exact (Ut_bd w).2
  have eU : ∫ w, Ut w ∂β = ∫ w, Up5 w ∂β := by
    rw [← hβ.int_nx Up5_meas Up5_st]
    refine integral_congr_ae ?_
    filter_upwards [hβ.fin] with w ⟨j, hj⟩
    rw [Ut, ite_eq_right (by rw [kk_beg hj]; omega)]
  have eZ : ∫ w, Zr w ∂β = 204 * Em4 β := by
    rw [hβ.Em4_eq]
    have : ∫ w, Zr w ∂β = ∫ w, (204 * (cst w : ℝ) + (Ut w - Up5 w)) ∂β := rfl
    rw [this, integral_add (g := fun w => Ut w - Up5 w) (cst_int.const_mul _) (iUt.sub iU), integral_sub iUt iU, eU, sub_self,
      add_zero, integral_const_mul]
  have eZ' : ∫ w, Zr w ∂β = ∫ w, (if w 1 then Zr (ci true w) else Zr (ci false w)) ∂β := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have := ci_self w
    cases hw : w 1 <;> rw [hw] at this
    · simp only [hw, Bool.false_eq_true, ite_false, this]
    · simp only [hw, ite_true, this]
  rw [integral_sel (a := fun w => Zr (ci true w)) (b := fun w => Zr (ci false w))
    (Zr_meas.comp (measurable_ci true)) (Zr_meas.comp (measurable_ci false))
    (fun w => by simp only [ci_st]) (fun w => by simp only [ci_st]) (fun w => Zr_bd _)
    (fun w => Zr_bd _)] at eZ'
  have hlow : 146 - 2 * B ≤ ∫ w, Zr w ∂β := by
    have e : 146 - 2 * B = ∫ w, (146 - 2 * (amp w * |pr β w - 1 / 2|)) ∂β := by
      rw [integral_sub (integrable_const _) (iB.const_mul _), integral_const_mul]; simp [hB]
    rw [e, eZ']
    refine integral_mono_ae ((integrable_const _).sub (iB.const_mul _)) ?_ ?_
    · refine Integrable.of_bound ((pr_meas.mul (Zr_meas.comp (measurable_ci true))).add
        ((measurable_const.sub pr_meas).mul
          (Zr_meas.comp (measurable_ci false)))).aestronglyMeasurable 2000 ?_
      filter_upwards [pr_bd (β := β)] with w hw
      have a1 := abs_le.1 (Zr_bd (ci true w))
      have a2 := abs_le.1 (Zr_bd (ci false w))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hw.1, hw.2, a1.1, a1.2, a2.1, a2.2]
    · filter_upwards [pr_bd (β := β)] with w hw
      obtain ⟨t1, t2, t3⟩ := tab2 w
      rcases le_total (1 / 2) (pr β w) with h | h
      · rw [abs_of_nonneg (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 t1),
          mul_nonneg (sub_nonneg.2 hw.2) (sub_nonneg.2 t3)]
      · rw [abs_of_nonpos (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 t2),
          mul_nonneg hw.1 (sub_nonneg.2 t3)]
  rw [eZ] at hlow
  have hs : B / 102 ≤ √(2 * JS β (β.map rho) * V18 (s1 β)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [V18, ← eA]
    have := mul_le_mul_of_nonneg_left hP hA0.le
    have e : 2 * JS β (β.map rho) * (A / 204 ^ 2) = (2 * (A * JS β (β.map rho))) / 204 ^ 2 := by
      ring
    rw [e, le_div_iff₀ (by norm_num)]; nlinarith
  linarith

/-! ### (10.17) -/

lemma type2_mass (hβ : Adm β) : ∫ w, (1 - pr β w) * (if w 0 then (1:ℝ) else 0) ∂β ≤ s1 β := by
  have := hβ.prob
  have hm : Measurable fun w : R => if w 0 then (1:ℝ) else 0 :=
    measurable_sel measurable_const measurable_const 0
  have hb : ∀ w : R, |if w 0 then (1:ℝ) else 0| ≤ 1 := fun w => by split_ifs <;> simp
  have h := integral_sel (β := β) (a := fun _ => 0) (b := fun w => if w 0 then (1:ℝ) else 0)
    measurable_const hm (fun _ => rfl) (fun w => by dsimp only; rw [rho_zero]) (C := 1)
    (fun _ => by simp) hb
  have e : ∫ w, (1 - pr β w) * (if w 0 then (1:ℝ) else 0) ∂β
      = ∫ w, (if w 1 then 0 else if w 0 then (1:ℝ) else 0) ∂β := by
    rw [h]; exact integral_congr_ae (ae_of_all _ fun w => by dsimp only; ring)
  have hm' : Measurable fun w : R => if w 0 then (0:ℝ) else 1 :=
    measurable_sel measurable_const measurable_const 0
  have e2 : s1 β = ∫ w, (if nx w 0 then (0:ℝ) else 1) ∂β := by
    rw [hβ.int_nx (f := fun w => if w 0 then (0:ℝ) else 1) hm' (fun w => by dsimp only; rw [rho_zero]),
      int_type]; ring
  rw [e, e2]
  refine integral_mono (integrable_of_bd (measurable_sel measurable_const hm 1) (C := 1)
    fun w => by split_ifs <;> simp) (integrable_of_bd (hm'.comp measurable_nx) (C := 1)
    fun w => by split_ifs <;> simp) fun w => ?_
  cases h1 : w 1
  · cases h0 : w 0
    · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> norm_num
    · have : nx w 0 = false := by rw [nx_beg (j := 0) ⟨by simp, h0⟩, tl_iter_apply, ← h1]
      simp [this]
  · simp only [ite_true]; split_ifs <;> simp

lemma theorem18b_aux (hβ : Adm β) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (hs : s1 β ≤ p * (1 - s1 β)) :
    (1 - s1 β) * (Real.log 2 - Real.binEntropy p) ≤ JS β (β.map rho) := by
  have := hβ.prob
  have hm : Measurable fun w : R => if w 0 then (1:ℝ) else 0 :=
    measurable_sel measurable_const measurable_const 0
  have iT : Integrable (fun w : R => if w 0 then (1:ℝ) else 0) β :=
    integrable_of_bd hm (C := 1) fun w => by split_ifs <;> simp
  have iR : Integrable (fun w => (1 - pr β w) * (if w 0 then (1:ℝ) else 0)) β := by
    refine Integrable.of_bound ((measurable_const.sub pr_meas).mul hm).aestronglyMeasurable 1 ?_
    filter_upwards [pr_bd (β := β)] with w hw
    rw [Real.norm_eq_abs, abs_le]; split_ifs <;> constructor <;> linarith [hw.1, hw.2]
  have eT : ∫ w : R, (if w 0 then (1:ℝ) else 0) ∂β = 1 - s1 β := by rw [int_type]; ring
  have hle : ∫ w, ((Real.log 2 + Real.log (1 - p)) * (if w 0 then (1:ℝ) else 0)
      + (Real.log p - Real.log (1 - p)) * ((1 - pr β w) * (if w 0 then (1:ℝ) else 0))) ∂β
      ≤ JS β (β.map rho) := by
    rw [JS_int]
    refine integral_mono_ae ((iT.const_mul _).add (iR.const_mul _)) JS_int_int ?_
    filter_upwards [pr_bd (β := β)] with w hw
    have h1 := Real.binEntropy_le_log_two (p := pr β w)
    have h2 := binEntropy_le hw.1 hw.2 (a := 1 - p) (b := p) (by linarith) hp (by linarith)
    split_ifs
    · linarith
    · linarith
  rw [integral_add (iT.const_mul _) (iR.const_mul _), integral_const_mul, integral_const_mul,
    eT] at hle
  have hl : Real.log p - Real.log (1 - p) ≤ 0 := by
    linarith [Real.log_le_log hp (by linarith : p ≤ 1 - p)]
  have h3 := mul_le_mul_of_nonpos_left ((type2_mass hβ).trans hs) hl
  have e : Real.binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]; ring
  rw [e]; nlinarith

/-- **Theorem 18(b)**, inequality (10.17).  At `s = 1` the left side is `0`. -/
theorem theorem18b (hβ : Adm β) :
    (1 - s1 β) * (Real.log 2 - Real.binEntropy (min (s1 β / (1 - s1 β)) (1 / 2)))
      ≤ JS β (β.map rho) := by
  have := hβ.prob
  rcases (s1_le (β := β)).eq_or_lt with h1 | h1
  · rw [h1, sub_self, zero_mul]; exact JS_nonneg _ _
  have hs : 0 < 1 - s1 β := by linarith
  set m := min (s1 β / (1 - s1 β)) (1 / 2) with hm
  have hm0 : 0 ≤ m := le_min (div_nonneg s1_nonneg hs.le) (by norm_num)
  have hm2 : m ≤ 1 / 2 := min_le_right _ _
  rcases hm2.eq_or_lt with h2 | h2
  · rw [h2, one_div, Real.binEntropy_two_inv, sub_self, mul_zero]; exact JS_nonneg _ _
  have hms : m = s1 β / (1 - s1 β) := by
    rcases min_choice (s1 β / (1 - s1 β)) (1 / 2) with h | h
    · exact h
    · exact absurd (hm.trans h) h2.ne
  have hc : Tendsto (fun p => (1 - s1 β) * (Real.log 2 - Real.binEntropy p)) (𝓝[>] m)
      (𝓝 ((1 - s1 β) * (Real.log 2 - Real.binEntropy m))) :=
    ((continuous_const.mul (continuous_const.sub Real.binEntropy_continuous)).tendsto m).mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT h2] with p hp
  refine theorem18b_aux hβ (hm0.trans_lt hp.1) hp.2.le ?_
  rw [← div_le_iff₀ hs, ← hms]; exact hp.1.le

/-! ### (10.18) and (10.19) -/

/-- `M(t)`, with `q = 3/2`. -/
noncomputable def M18 (t : ℝ) : ℝ :=
  2 / 3 * max (1 + (2 / 3) ^ 2) (max (t + 2 / 3) (t * (1 + 2 / 3)))

/-- The right side of (10.18). -/
noncomputable def R18 (s t : ℝ) : ℝ :=
  Real.log 2 + s * Real.log t - (1 - s) * Real.log (1 + t) - s * Real.log (M18 t)

lemma M18_ge (t : ℝ) : 26 / 27 ≤ M18 t ∧ 2 / 3 * (t + 2 / 3) ≤ M18 t ∧ 10 / 9 * t ≤ M18 t := by
  have h1 := le_max_left (1 + (2 / 3 : ℝ) ^ 2) (max (t + 2 / 3) (t * (1 + 2 / 3)))
  have h2 := (le_max_left _ _).trans
    (le_max_right (1 + (2 / 3 : ℝ) ^ 2) (max (t + 2 / 3) (t * (1 + 2 / 3))))
  have h3 := (le_max_right _ _).trans
    (le_max_right (1 + (2 / 3 : ℝ) ^ 2) (max (t + 2 / 3) (t * (1 + 2 / 3))))
  rw [M18]; exact ⟨by linarith, by linarith, by linarith⟩

/-- The weight of an edge. -/
noncomputable def gw (t : ℝ) (v : R) : ℝ := (2 / 3) ^ cst v * (if nx v 0 then 1 else t)

/-- The bound for the sum of the two weights. -/
noncomputable def sw (t : ℝ) (v : R) : ℝ := if v 0 then 1 + t else M18 t

lemma gw_sum {t : ℝ} (ht : 0 < t) (w : R) : gw t (ci true w) + gw t (ci false w) ≤ sw t w := by
  have hM := M18_ge t
  cases h0 : w 0
  · obtain ⟨c1, h⟩ := tab1 h0
    have n1 : nx (ci true w) 0 = ci true w 2 := by rw [nx_zero (by omega), c1]
    rw [sw, h0, gw, gw, n1, c1]
    rcases h with ⟨h2, c0⟩ | ⟨h2, c0⟩
    · rw [h2, c0]
      simp only [Bool.false_eq_true, ite_false]
      split_ifs <;> linarith [hM.2.1, hM.2.2]
    · rw [h2]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have hp : ((2:ℝ) / 3) ^ cst (ci false w) ≤ (2 / 3) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) c0
      split_ifs
      · linarith [hM.1]
      · have := mul_le_mul_of_nonneg_right hp ht.le
        rcases le_total t 1 with h | h
        · linarith [hM.1]
        · linarith [hM.2.2]
  · have c : ∀ b, cst (ci b w) = 0 := fun b => by simp [cst, ci_zero, h0]
    have n : ∀ b, nx (ci b w) 0 = b := fun b => by
      rw [nx_zero (by rw [c]; omega), c]; exact ci_one b w
    rw [sw, h0, gw, gw, n, n, c, c]; simp

/-- **Theorem 18(c)**, inequality (10.18), already with `min(k - 1, 4)` in place of `k - 1`. -/
theorem theorem18c_min (hβ : Adm β) {t : ℝ} (ht : 0 < t) :
    R18 (s1 β) t ≤ JS β (β.map rho) + Em4 β * Real.log (3 / 2) := by
  have := hβ.prob
  have hM : 0 < M18 t := by linarith [(M18_ge t).1]
  have hsw : ∀ v, 0 < sw t v := fun v => by rw [sw]; split_ifs <;> linarith
  have hswle : ∀ v, sw t v ≤ max (1 + t) (M18 t) := fun v => by
    rw [sw]; split_ifs
    exacts [le_max_left _ _, le_max_right _ _]
  have hgw : ∀ v, (2 / 3) ^ 4 * min 1 t ≤ gw t v := fun v => by
    rw [gw]
    refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (cst_le v)) ?_
      (le_min zero_le_one ht.le) (by positivity)
    split_ifs
    exacts [min_le_left _ _, min_le_right _ _]
  have hmin : 0 < min 1 t := lt_min one_pos ht
  have hgw0 : ∀ v, 0 < gw t v := fun v => lt_of_lt_of_le (by positivity) (hgw v)
  have hmx : 0 < max (1 + t) (M18 t) := lt_max_of_lt_right hM
  have mT : Measurable fun v : R => if v 0 then (1:ℝ) else t :=
    measurable_sel measurable_const measurable_const 0
  have mc : Measurable fun v : R => ((2:ℝ) / 3) ^ cst v :=
    (DepN.measurable (n := 4) (X := fun v => ((2:ℝ) / 3) ^ cst v) fun v w h => by
      simp only [cst_agr h]).mono (Fil.le 4) le_rfl
  have mg : Measurable fun v => gw t v / sw t v :=
    (mc.mul (mT.comp measurable_nx)).div (measurable_sel measurable_const measurable_const 0)
  have hsr : ∀ v, sw t (rho v) = sw t v := fun v => by rw [sw, sw, rho_zero]
  have hH := Hc_le (β := β) mg (η := (2 / 3) ^ 4 * min 1 t / max (1 + t) (M18 t)) (by positivity)
    (fun v => div_le_div₀ (hgw0 v).le (hgw v) (hsw v) (hswle v)) (fun v => by
      rw [hsr, ← add_div, ← ci_add (gw t), div_le_one (hsw v)]; exact gw_sum ht v)
  have mL : Measurable fun v : R => if v 0 then (0:ℝ) else Real.log t :=
    measurable_sel measurable_const measurable_const 0
  have mS : Measurable fun v : R => if v 0 then Real.log (1 + t) else Real.log (M18 t) :=
    measurable_sel measurable_const measurable_const 0
  have e : ∀ v, -Real.log (gw t v / sw t v) = Real.log (3 / 2) * cst v
      + ((if v 0 then Real.log (1 + t) else Real.log (M18 t))
        - (if nx v 0 then 0 else Real.log t)) := fun v => by
    have h23 : Real.log (2 / 3) = -Real.log (3 / 2) := by rw [← Real.log_inv]; norm_num
    have hi : (if nx v 0 then (1:ℝ) else t) ≠ 0 := by split_ifs; exacts [one_ne_zero, ht.ne']
    rw [Real.log_div (hgw0 v).ne' (hsw v).ne', gw, Real.log_mul (by positivity) hi, Real.log_pow,
      h23, sw]
    split_ifs <;> simp <;> ring
  have iL : Integrable (fun v : R => if nx v 0 then (0:ℝ) else Real.log t) β :=
    integrable_of_bd (mL.comp measurable_nx) (C := |Real.log t|) fun v => by
      split_ifs <;> simp
  have iS : Integrable (fun v : R => if v 0 then Real.log (1 + t) else Real.log (M18 t)) β :=
    integrable_of_bd mS (C := max |Real.log (1 + t)| |Real.log (M18 t)|) fun v => by
      split_ifs; exacts [le_max_left _ _, le_max_right _ _]
  rw [integral_congr_ae (ae_of_all _ e), integral_add (g := fun v : R => (if v 0 then Real.log (1 + t) else Real.log (M18 t))
        - (if nx v 0 then 0 else Real.log t)) (cst_int.const_mul _) (iS.sub iL),
    integral_sub iS iL, integral_const_mul, ← hβ.Em4_eq, int_type,
    hβ.int_nx (f := fun v => if v 0 then (0:ℝ) else Real.log t) mL
      (fun v => by dsimp only; rw [rho_zero]), int_type] at hH
  rw [JS_rho, R18]; linarith

/-- **Theorem 18(c)**, inequality (10.18). -/
theorem theorem18c (hβ : Adm β) {t : ℝ} (ht : 0 < t) :
    R18 (s1 β) t ≤ JS β (β.map rho) + (Ek β - 1) * Real.log (3 / 2) :=
  (theorem18c_min hβ ht).trans (by
    have h0 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hβ.Em4_le h0.le])

/-- The right side of (10.19). -/
noncomputable def S18 (s : ℝ) : ℝ :=
  (1 - s) * (Real.log 2 - Real.binEntropy (s / (1 - s))) + s * Real.log (27 / 13)

/-- For `0 < s ≤ 7/23` the choice `t = s/(1 - 2s)` gives exactly (10.19). -/
theorem R18_opt {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 7 / 23) : R18 s (s / (1 - 2 * s)) = S18 s := by
  have a1 : 0 < 1 - 2 * s := by linarith
  have a2 : 0 < 1 - s := by linarith
  have ht : s / (1 - 2 * s) ≤ 7 / 9 := by rw [div_le_iff₀ a1]; linarith
  have hM : M18 (s / (1 - 2 * s)) = 26 / 27 := by
    rw [M18, max_eq_left (max_le (by linarith) (by linarith))]; norm_num
  have e1 : 1 + s / (1 - 2 * s) = (1 - s) / (1 - 2 * s) := by
    rw [eq_div_iff a1.ne', add_mul, div_mul_cancel₀ _ a1.ne']; ring
  have e2 : 1 - s / (1 - s) = (1 - 2 * s) / (1 - s) := by
    rw [eq_div_iff a2.ne', sub_mul, div_mul_cancel₀ _ a2.ne']; ring
  have e3 : Real.log (27 / 13) = Real.log 2 - Real.log (26 / 27) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [R18, S18, hM, e1, Real.binEntropy, e2, Real.log_inv, Real.log_inv,
    Real.log_div h0.ne' a1.ne', Real.log_div a2.ne' a1.ne', Real.log_div h0.ne' a2.ne',
    Real.log_div a1.ne' a2.ne', e3]
  field_simp; ring

/-- For `0 ≤ s ≤ 7/23` the supremum over `t` of the right side of (10.18) is at least (10.19). -/
theorem theorem18c_sup {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 7 / 23) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ S18 s - ε < R18 s t := by
  rcases h0.eq_or_lt with rfl | h0
  · refine ⟨ε / 2, by positivity, ?_⟩
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ε / 2 by positivity)
    simp only [S18, R18, sub_zero, zero_mul, zero_div, Real.binEntropy_zero, one_mul, add_zero]
    linarith
  · exact ⟨s / (1 - 2 * s), div_pos h0 (by linarith), by rw [R18_opt h0 h1]; linarith⟩

/-- **Theorem 18(c)**, inequality (10.19). -/
theorem theorem18c_opt (hβ : Adm β) (h1 : s1 β ≤ 7 / 23) :
    S18 (s1 β) ≤ JS β (β.map rho) + (Ek β - 1) * Real.log (3 / 2) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, h⟩ := theorem18c_sup s1_nonneg h1 hε
  linarith [theorem18c hβ ht]

/-! ### The consequences -/

/-- `β` is `ρ`-symmetric iff `JS(β) = 0`. -/
theorem JS_eq_zero_iff [IsProbabilityMeasure β] : JS β (β.map rho) = 0 ↔ β.map rho = β := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := β) measurable_rho.aemeasurable).2 inferInstance
  have := mix_prob (β := β) (γ := β.map rho)
  constructor
  · intro h
    have hk : (klDiv β (mix β (β.map rho))).toReal = 0 := by rw [kl_mix.2, ← JS_rho, h]
    have h1 : β = mix β (β.map rho) := by
      rw [← klDiv_eq_zero_iff]
      exact ((ENNReal.toReal_eq_zero_iff _).1 hk).resolve_right kl_mix.1
    calc β.map rho = (mix β (β.map rho)).map rho := by rw [← h1]
      _ = mix β (β.map rho) := mix_rho
      _ = β := h1.symm
  · intro h
    have e : mix β β = β := by
      rw [mix, ← two_smul ℝ≥0∞ β, smul_smul, ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]
    rw [h, JS, e, klDiv_self]; simp

lemma log_quot_lt {x y : ℝ} (hx : 0 < x) (hy : 1 < y) {p q : ℕ} (hq : 0 < q) (h : x ^ q < y ^ p) :
    Real.log x / Real.log y < p / q := by
  have h1 := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  rw [div_lt_div_iff₀ (Real.log_pos hy) (by exact_mod_cast hq)]; linarith

set_option exponentiation.threshold 2000 in
/-- `log(4/3)/log(3/2) < 276/389 < 73/102`. -/
lemma quot_lt : Real.log (4 / 3) / Real.log (3 / 2) < 276 / 389 := by
  exact_mod_cast log_quot_lt (x := 4 / 3) (y := 3 / 2) (p := 276) (q := 389) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `log(4/3)/log(3/2) < 5/7`, since `3¹² > 2¹⁹`. -/
lemma quot_lt' : Real.log (4 / 3) < 5 / 7 * Real.log (3 / 2) := by
  have := log_quot_lt (x := 4 / 3) (y := 3 / 2) (p := 5) (q := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [div_lt_iff₀ (Real.log_pos (by norm_num))] at this; exact_mod_cast this

lemma quot_s : Real.log (4 / 3) / Real.log (9 / 5) < 93 / 190 := by
  exact_mod_cast log_quot_lt (x := 4 / 3) (y := 9 / 5) (p := 93) (q := 190) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Theorem 18**, symmetric laws: `E_β(k - 1) ≥ 73/102 > log(4/3)/log(3/2)`, and (10.8) holds
strictly. -/
theorem theorem18_symm (hβ : Adm β) (h : β.map rho = β) :
    73 / 102 ≤ Ek β - 1 ∧ Real.log (4 / 3) / Real.log (3 / 2) < 73 / 102 ∧
    Real.log (4 / 3) < JS β (β.map rho) + Real.log (3 / 2) * (Ek β - 1) := by
  have := hβ.prob
  have hJ := JS_eq_zero_iff.2 h
  have h1 := theorem18a hβ
  rw [hJ, mul_zero, zero_mul, Real.sqrt_zero, sub_zero] at h1
  have h2 := h1.trans hβ.Em4_le
  have h0 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  refine ⟨h2, quot_lt.trans (by norm_num), ?_⟩
  rw [hJ]; nlinarith [quot_lt', mul_le_mul_of_nonneg_left h2 h0.le]

/-- **Theorem 18**, laws violating (10.8). -/
theorem theorem18_viol (hβ : Adm β) (h : ¬ JSineq β) :
    0 < s1 β ∧ s1 β < Real.log (4 / 3) / Real.log (9 / 5) ∧
    (73 / 102 - Real.log (4 / 3) / Real.log (3 / 2)) ^ 2 / (2 * V18 (s1 β)) < JS β (β.map rho) ∧
    JS β (β.map rho) < Real.log (4 / 3) - s1 β * Real.log (3 / 2) ∧
    1.1e-5 < (73 / 102 - Real.log (4 / 3) / Real.log (3 / 2)) ^ 2 / (2 * V18 (s1 β)) := by
  have := hβ.prob
  rw [JSineq, not_le] at h
  have h0 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h95 : 0 < Real.log (9 / 5) := Real.log_pos (by norm_num)
  have hJ0 := JS_nonneg β (β.map rho)
  have hs0 := s1_nonneg (β := β)
  have hu := hβ.s1_le_u
  have hsu := mul_le_mul_of_nonneg_left hu h0.le
  have hpos : 0 < s1 β := by
    refine hs0.lt_of_ne fun h' => ?_
    have h2 := theorem18b hβ
    rw [← h'] at h2
    simp only [sub_zero, zero_div, one_mul] at h2
    rw [min_eq_left (by norm_num), Real.binEntropy_zero, sub_zero] at h2
    have h3 : Real.log (4 / 3) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    nlinarith
  have hs : s1 β < Real.log (4 / 3) / Real.log (9 / 5) := by
    have h2 := theorem18c hβ one_pos
    have hM : M18 1 = 10 / 9 := by
      rw [M18, max_eq_right_of_lt (a := 1 + (2 / 3 : ℝ) ^ 2)
        (lt_max_of_lt_right (by norm_num)), max_eq_right (by norm_num)]; norm_num
    have e : Real.log (9 / 5) = Real.log 2 - Real.log (10 / 9) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [R18, hM, Real.log_one, show (1:ℝ) + 1 = 2 by norm_num] at h2
    rw [lt_div_iff₀ h95, e]; linarith
  have hs2 := hs.trans quot_s
  have hV : 0 < V18 (s1 β) := by rw [V18]; exact div_pos (by nlinarith) (by norm_num)
  have hd : 0 < 73 / 102 - Real.log (4 / 3) / Real.log (3 / 2) := by linarith [quot_lt]
  refine ⟨hpos, hs, ?_, by linarith, ?_⟩
  · have hE : Em4 β < Real.log (4 / 3) / Real.log (3 / 2) := by
      rw [lt_div_iff₀ h0]; nlinarith [mul_le_mul_of_nonneg_left hβ.Em4_le h0.le]
    have h1 := theorem18a hβ
    have h3 := (Real.lt_sqrt hd.le).1 (show _ < √(2 * JS β (β.map rho) * V18 (s1 β)) by linarith)
    rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [lt_div_iff₀ (by positivity)]
    have h1 : 73 / 102 - 276 / 389 < 73 / 102 - Real.log (4 / 3) / Real.log (3 / 2) := by
      linarith [quot_lt]
    have h2 := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
    refine lt_trans ?_ h2
    rw [V18]; norm_num; linarith

end

end Ray
end DZ
end Kol
