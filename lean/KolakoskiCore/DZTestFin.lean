import KolakoskiCore.DZTestUp

/-!
# dekking-zero-one, Theorem 12(b): the finite tests `Θ_d`

* `Ad d f`: `𝒜f` with only the terms of cost at most `3d`; `eft d f = log (Ad d f / f)`.
* `TabD d`: tables of memory `d` with values in `[1, (3/2)^d]`; `Lst d`: the lists of `d³` labels
  with costs at most `3d`; `mxD d f`: the largest average; `ThD d = Θ_d`.
* `exists_ThD`: the minimum is attained.
* `theorem12b_lower`: `Θ_d ≥ arsinh (((3/2)^{-d-3} - (3/2)^{-3d})/2) > 0`.
* `theorem12b`: `Θ_d → Θ`; `rates_eq_iff_liminf`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

open scoped Classical in
/-- `Tm` with only the terms of cost at most `D`. -/
noncomputable def Tt (D : ℕ) (f : R → ℝ) (w : R) : ℝ :=
  if ∃ j, Beg j w ∧ j + 1 ≤ D then Tm (3 / 2) f w else 0

/-- `𝒜f` with only the terms of cost at most `3d`. -/
noncomputable def Ad (d : ℕ) (f : R → ℝ) (v : R) : ℝ := Tt (3 * d) f v + Tt (3 * d) f (rho v)

/-- `e_f` computed with only the terms of cost at most `3d`. -/
noncomputable def eft (d : ℕ) (f : R → ℝ) (v : R) : ℝ := Real.log (Ad d f v / f v)

/-- Tables of memory `d` with values in `[1, (3/2)^d]`. -/
def TabD (d : ℕ) (f : R → ℝ) : Prop := IsTab d f ∧ ∀ v, 1 ≤ f v ∧ f v ≤ (3 / 2) ^ d

/-- Lists of length `d³` with `1 ≤ k ≤ 3d` (`k = a.1 + 1`). -/
def Lst (d : ℕ) : Set (List (ℕ × Bool)) := {l | l.length = d ^ 3 ∧ ∀ a ∈ l, a.1 + 1 ≤ 3 * d}

/-- The absolute truncated average over the closed path of `l`. -/
noncomputable def avT (d : ℕ) (f : R → ℝ) (l : List (ℕ × Bool)) : ℝ :=
  |SL (eft d f) l (fx l) / l.length|

/-- The largest truncated average. -/
noncomputable def mxD (d : ℕ) (f : R → ℝ) : ℝ := sSup (avT d f '' Lst d)

/-- `Θ_d`. -/
noncomputable def ThD (d : ℕ) : ℝ := sInf (mxD d '' {f | TabD d f})

lemma finite_Lst (d : ℕ) : (Lst d).Finite := by
  have : Lst d ⊆ (List.map fun p : Fin (3 * d) × Bool => ((p.1 : ℕ), p.2)) ''
      {l | l.length = d ^ 3} := by
    rintro l ⟨h1, h2⟩
    refine ⟨l.pmap (fun a h => ((⟨a.1, by omega⟩ : Fin (3 * d)), a.2)) h2, by simpa using h1, ?_⟩
    rw [List.map_pmap]; simp
  exact ((List.finite_length_eq _ _).image _).subset this

lemma const_mem_Lst {d j : ℕ} (hj : j + 1 ≤ 3 * d) (i : Bool) : replicate (d ^ 3) (j, i) ∈ Lst d :=
  ⟨by simp, fun a ha => by rw [(mem_replicate.1 ha).2]; exact hj⟩

lemma Lst_ne {d : ℕ} (hd : 1 ≤ d) {l : List (ℕ × Bool)} (hl : l ∈ Lst d) : l ≠ [] := by
  rintro rfl
  have h := hl.1
  have : 0 < d ^ 3 := by positivity
  simp at h; omega

lemma avT_le_mxD {d : ℕ} (f : R → ℝ) {l : List (ℕ × Bool)} (hl : l ∈ Lst d) :
    avT d f l ≤ mxD d f := le_csSup ((finite_Lst d).image _).bddAbove ⟨l, hl, rfl⟩

lemma mxD_le {d : ℕ} (hd : 1 ≤ d) {f : R → ℝ} {M : ℝ} (h : ∀ l ∈ Lst d, avT d f l ≤ M) :
    mxD d f ≤ M :=
  csSup_le ⟨_, _, const_mem_Lst (d := d) (j := 0) (by omega) false, rfl⟩
    (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)

lemma mxD_nonneg {d : ℕ} (hd : 1 ≤ d) (f : R → ℝ) : 0 ≤ mxD d f :=
  (abs_nonneg _).trans (avT_le_mxD f (const_mem_Lst (d := d) (j := 0) (by omega) false))

lemma tabD_one (d : ℕ) : TabD d fun _ => 1 :=
  ⟨isTab_one.mono (Nat.zero_le _), fun _ => ⟨le_rfl, one_le_pow₀ (by norm_num)⟩⟩

lemma ThD_bdd {d : ℕ} (hd : 1 ≤ d) : BddBelow (mxD d '' {f | TabD d f}) :=
  ⟨0, by rintro _ ⟨f, _, rfl⟩; exact mxD_nonneg hd f⟩

lemma ThD_le {d : ℕ} (hd : 1 ≤ d) {f : R → ℝ} (hf : TabD d f) : ThD d ≤ mxD d f :=
  csInf_le (ThD_bdd hd) ⟨f, hf, rfl⟩

lemma le_ThD {d : ℕ} {M : ℝ} (h : ∀ f, TabD d f → M ≤ mxD d f) : M ≤ ThD d :=
  le_csInf ⟨_, _, tabD_one d, rfl⟩ (by rintro _ ⟨f, hf, rfl⟩; exact h f hf)

/-! ### Truncation -/

lemma Tt_beg {D j : ℕ} {f : R → ℝ} {w : R} (h : Beg j w) (hj : j + 1 ≤ D) :
    Tt D f w = f (tl^[j + 1] w) / (3 / 2) ^ (j + 1) := by
  rw [Tt, ite_eq_left ⟨j, h, hj⟩, Tm_beg h]

lemma Tt_zero {D : ℕ} {f : R → ℝ} {w : R} (h : ¬ ∃ j, Beg j w ∧ j + 1 ≤ D) : Tt D f w = 0 := by
  rw [Tt, ite_eq_right h]

lemma Tt_nonneg (D : ℕ) {f : R → ℝ} (h : ∀ v, 0 ≤ f v) (w : R) : 0 ≤ Tt D f w := by
  rw [Tt]; split_ifs
  · exact Tm_nonneg (by norm_num) h w
  · exact le_rfl

lemma Tt_le (D : ℕ) {f : R → ℝ} (h : ∀ v, 0 ≤ f v) (w : R) : Tt D f w ≤ Tm (3 / 2) f w := by
  rw [Tt]; split_ifs
  · exact le_rfl
  · exact Tm_nonneg (by norm_num) h w

lemma Ad_le {d : ℕ} {f : R → ℝ} (h : ∀ v, 0 ≤ f v) (v : R) : Ad d f v ≤ A1 f v :=
  add_le_add (Tt_le _ h _) (Tt_le _ h _)

lemma Ad_rho (d : ℕ) (f : R → ℝ) (v : R) : Ad d f (rho v) = Ad d f v := by
  rw [Ad, Ad, rho_rho, add_comm]

lemma eft_st {d : ℕ} {f : R → ℝ} (h : IsSt f) : IsSt (eft d f) := fun v => by
  rw [eft, eft, h v, Ad_rho]

lemma le_Ad {d : ℕ} (hd : 1 ≤ d) {f : R → ℝ} (h : ∀ v, 1 ≤ f v) (v : R) : 4 / 9 ≤ Ad d f v := by
  have h0 := Tt_nonneg (3 * d) fun v => zero_le_one.trans (h v)
  have key : ∀ w : R, w 1 = true → 4 / 9 ≤ Tt (3 * d) f w := fun w hw => by
    cases e : w 0
    · have hb : Beg 1 w := ⟨fun i hi => by obtain rfl : i = 0 := by omega
                                           exact e, hw⟩
      rw [Tt_beg hb (by omega)]; rw [le_div_iff₀ (by positivity)]
      exact le_trans (by norm_num) (h _)
    · have hb : Beg 0 w := ⟨fun i hi => absurd hi (by omega), e⟩
      rw [Tt_beg hb (by omega)]; rw [le_div_iff₀ (by positivity)]
      exact le_trans (by norm_num) (h _)
  rw [Ad]
  cases e : v 1
  · exact (key (rho v) (by simp [e])).trans (le_add_of_nonneg_left (h0 v))
  · exact (key v e).trans (le_add_of_nonneg_right (h0 _))

lemma tl_agr (s : ℕ) : ∀ {m : ℕ} {y y' : R}, Agr (m + s) y y' → Agr m (tl^[s] y) (tl^[s] y') := by
  induction s with
  | zero => exact fun h => h
  | succ s ih => exact fun h => ih (Agr.tl h)

lemma IsTab.congr {d : ℕ} (hd : 2 ≤ d) {f : R → ℝ} (h : IsTab d f) {x y : R} (hx : Agr d x y) :
    f x = f y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact h.2 _ _ (can_congr hx)

/-- The error of one position. -/
noncomputable def er (d : ℕ) : ℝ := 9 / 2 * (2 / 3) ^ d

lemma Tm_Tt {d : ℕ} (hd : 2 ≤ d) {f : R → ℝ} (hf : TabD d f) {w w' : R}
    (h : Agr (3 * d - 1) w w') : |Tm (3 / 2) f w - Tt (3 * d) f w'| ≤ (2 / 3) ^ d := by
  have h0 : ∀ v, 0 ≤ f v := fun v => zero_le_one.trans (hf.2 v).1
  by_cases hz : ∀ i < 2 * d - 1, w i = false
  · have hz' : ∀ i < 2 * d - 1, w' i = false := fun i hi =>
      (h i (by omega)).symm.trans (hz i hi)
    have e : ((3 / 2 : ℝ) ^ d) / (3 / 2) ^ (2 * d - 1 + 1) = (2 / 3) ^ d := by
      rw [show 2 * d - 1 + 1 = d + d by omega, pow_add, div_mul_eq_div_div,
        div_self (by positivity), one_div, ← inv_pow]; norm_num
    have a := Tm_le (t := 3 / 2) (by norm_num) (by positivity) (fun v => (hf.2 v).2) (by norm_num) hz
    have a' := Tm_le (t := 3 / 2) (by norm_num) (by positivity) (fun v => (hf.2 v).2)
      (by norm_num) hz'
    rw [e] at a a'
    exact abs_sub_le_of_nonneg_of_le (Tm_nonneg (by norm_num) h0 _) a (Tt_nonneg _ h0 _)
      ((Tt_le _ h0 _).trans a')
  · push Not at hz
    obtain ⟨i, hi, hwi⟩ := hz
    rcases beg_cases w with ⟨j, hj⟩ | hj
    · have hji : j ≤ i := by by_contra hlt; exact hwi (hj.1 i (by omega))
      have hj' : Beg j w' := ⟨fun k hk => (h k (by omega)).symm.trans (hj.1 k hk),
        (h j (by omega)).symm.trans hj.2⟩
      rw [Tm_beg hj, Tt_beg hj' (by omega), hf.1.congr hd (tl_agr (j + 1) (h.mono (by omega))),
        sub_self, abs_zero]
      positivity
    · exact absurd (hj i) hwi

lemma log_sub_le {c a b : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have one : ∀ a b : ℝ, c ≤ a → c ≤ b → Real.log a - Real.log b ≤ |a - b| / c := by
    intro a b ha hb
    have ha0 := hc.trans_le ha
    have hb0 := hc.trans_le hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hb0.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hb0.le).trans (by gcongr)
  have := one b a hb ha
  rw [abs_sub_comm] at this
  exact abs_le.2 ⟨by linarith, one a b ha hb⟩

/-- Truncated and full local ratios at states that agree on `3d - 1` letters. -/
lemma ef_eft {d : ℕ} (hd : 2 ≤ d) {f : R → ℝ} (hf : TabD d f) {x x' : R}
    (h : Agr (3 * d - 1) (can x) (can x')) : |ef f x - eft d f x'| ≤ er d := by
  have h0 : ∀ v, 0 < f v := hf.1.1
  rw [← (ef_st hf.1.st).can x, ← (eft_st hf.1.st).can x']
  have e : f (can x) = f (can x') := hf.1.congr hd (h.mono (by omega))
  have a1 := le_Ad (d := d) (by omega) (fun v => (hf.2 v).1) (can x')
  have a2 := (le_Ad (d := d) (by omega) (fun v => (hf.2 v).1) (can x)).trans
    (Ad_le (fun v => (h0 v).le) _)
  rw [ef, eft, Real.log_div (by linarith) (h0 _).ne', Real.log_div (by linarith) (h0 _).ne', e,
    sub_sub_sub_cancel_right]
  refine (log_sub_le (by norm_num : (0 : ℝ) < 4 / 9) a2 a1).trans ?_
  have b1 := Tm_Tt hd hf h
  have b2 := Tm_Tt hd hf (rho_congr h)
  have b3 : |A1 f (can x) - Ad d f (can x')| ≤ 2 * (2 / 3) ^ d := by
    rw [A1, Ac, Ad, show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
    refine (abs_add_le _ _).trans ?_; linarith
  rw [er, div_le_iff₀ (by norm_num)]; linarith

lemma log32 : Real.log (3 / 2) ≤ 1 / 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num); linarith

/-- A crude bound for the local ratios. -/
lemma ratio_bd {d : ℕ} {f : R → ℝ} (hf : TabD d f) {A : ℝ} (v : R) (h1 : 4 / 9 ≤ A)
    (h2 : A ≤ 2 * (3 / 2) ^ d) : |Real.log (A / f v)| ≤ d + 3 := by
  have h0 := hf.1.1 v
  have hA : 0 < A := by linarith
  have a1 : Real.log (f v) ≤ d * (1 / 2) := by
    refine (Real.log_le_log h0 (hf.2 v).2).trans ?_
    rw [Real.log_pow]; gcongr; exact log32
  have a2 : 0 ≤ Real.log (f v) := Real.log_nonneg (hf.2 v).1
  have a3 : Real.log A ≤ 1 + d * (1 / 2) := by
    refine (Real.log_le_log hA h2).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have : (d : ℝ) * Real.log (3 / 2) ≤ d * (1 / 2) := by gcongr; exact log32
    linarith
  have a4 : -2 ≤ Real.log A := by
    have := Real.log_le_log (by norm_num) h1
    have e : Real.log (4 / 9 : ℝ) = - (2 * Real.log (3 / 2)) := by
      rw [show (4 / 9 : ℝ) = ((3 / 2) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; norm_num
    linarith [log32]
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Real.log_div hA.ne' h0.ne', abs_le]; constructor <;> linarith

lemma ef_eft_crude {d : ℕ} (hd : 2 ≤ d) {f : R → ℝ} (hf : TabD d f) (x x' : R) :
    |ef f x - eft d f x'| ≤ 2 * (d + 3) := by
  have h0 : ∀ v, 0 ≤ f v := fun v => (hf.1.1 v).le
  have u : ∀ v, A1 f v ≤ 2 * (3 / 2) ^ d :=
    Ac_le (by norm_num) (by positivity) fun v => (hf.2 v).2
  have l : ∀ v, 4 / 9 ≤ Ad d f v := le_Ad (by omega) fun v => (hf.2 v).1
  have h1 := ratio_bd hf x ((l x).trans (Ad_le h0 x)) (u x)
  have h2 := ratio_bd hf x' (l x') ((Ad_le h0 x').trans (u x'))
  exact (abs_sub _ _).trans (by rw [ef, eft]; linarith)

/-! ### `Θ_d` is at most `Θ(f)` plus an error -/

lemma avT_le {d : ℕ} (hd : 2 ≤ d) {f : R → ℝ} (hf : TabD d f) {l : List (ℕ × Bool)} (hl : l ≠ []) :
    avT d f l ≤ ThF f + er d := by
  have hlen : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  have h1 := (avg_le_iff hl).1 (avg_le_ThF hf.1.rg hl)
  have h2 : ∀ (l : List (ℕ × Bool)) (y : R), |SL (ef f) l y - SL (eft d f) l y| ≤ l.length * er d := by
    intro l y
    induction l with
    | nil => simp [SL]
    | cons a l ih =>
      rw [SL, SL, length_cons,
        show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
      refine (abs_add_le _ _).trans ?_
      have := ef_eft hd hf (x := cmpL (a :: l) y) Agr.rfl'
      push_cast; linarith
  rw [avT, abs_div, abs_of_pos hlen, div_le_iff₀ hlen]
  have h3 := abs_sub_abs_le_abs_sub (SL (eft d f) l (fx l)) (SL (ef f) l (fx l))
  rw [abs_sub_comm] at h3
  have := h2 l (fx l)
  linarith

/-! ### `Θ(f)` is at most `Θ_d` plus an error -/

/-- Replace costs above `3d` by `3d`. -/
def cap (d : ℕ) (a : ℕ × Bool) : ℕ × Bool := (min a.1 (3 * d - 1), a.2)

lemma put_false (j : ℕ) (y : R) {i : ℕ} (hi : i < j) : put j y i = false := (beg_put j y).1 i hi

lemma chi_cap {d : ℕ} (hd : 2 ≤ d) (a : ℕ × Bool) {n : ℕ} {y y' : R} (h : Agr n (can y) (can y')) :
    Agr (min (n + 1) (3 * d - 1)) (chi a y) (chi (cap d a) y') := by
  rcases le_or_gt a.1 (3 * d - 1) with ha | ha
  · have : cap d a = a := by rw [cap, min_eq_left ha]
    rw [this]
    exact (chi_congr' a h).mono (by omega)
  · have hc : cap d a = (3 * d - 1, a.2) := by rw [cap, min_eq_right ha.le]
    rw [hc]
    refine Agr.mono (n := 3 * d - 1) ?_ (by omega)
    obtain ⟨m, hm⟩ : ∃ m, 3 * d - 1 = m + 2 := ⟨3 * d - 3, by omega⟩
    have : Agr (3 * d - 1) (put a.1 (ci a.2 y)) (put (3 * d - 1) (ci a.2 y')) := fun k hk => by
      rw [put_false _ _ (by omega), put_false _ _ hk]
    rw [hm] at this
    change Agr _ (can (put a.1 (ci a.2 y))) (can (put (3 * d - 1) (ci a.2 y')))
    rw [hm]; exact can_congr this

lemma cmpL_cap {d : ℕ} (hd : 2 ≤ d) (l : List (ℕ × Bool)) (y y' : R) :
    Agr (min l.length (3 * d - 1)) (can (cmpL l y)) (can (cmpL (l.map (cap d)) y')) := by
  induction l with
  | nil => exact fun k hk => absurd hk (by simp)
  | cons a l ih =>
    rw [map_cons, cmpL, cmpL, can_chi, can_chi, length_cons]
    exact (chi_cap hd a ih).mono (by omega)

lemma SL_cap {d : ℕ} (hd : 2 ≤ d) {f : R → ℝ} (hf : TabD d f) (l : List (ℕ × Bool)) (y y' : R) :
    |SL (ef f) l y - SL (eft d f) (l.map (cap d)) y'| ≤
      l.length * er d + (min l.length (3 * d) : ℕ) * (2 * (d + 3)) := by
  have he : 0 ≤ er d := by unfold er; positivity
  induction l with
  | nil => simp [SL]
  | cons a l ih =>
    have hs := cmpL_cap hd (a :: l) y y'
    rw [map_cons, SL, SL, ← map_cons,
      show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring]
    refine (abs_add_le _ _).trans ?_
    rcases lt_or_ge l.length (3 * d) with h | h
    · have h1 := ef_eft_crude hd hf (cmpL (a :: l) y) (cmpL ((a :: l).map (cap d)) y')
      rw [length_cons, min_eq_left (by omega)]
      rw [min_eq_left h.le] at ih
      push_cast; linarith
    · have h1 := ef_eft hd hf (hs.mono (by rw [length_cons]; omega))
      rw [length_cons, min_eq_right (by omega)]
      rw [min_eq_right h] at ih
      push_cast at ih ⊢; linarith

/-- The total error. -/
noncomputable def Er (d : ℕ) : ℝ := er d + 6 * (d + 3) / d ^ 2

lemma block_le {d : ℕ} (hd : 2 ≤ d) {f : R → ℝ} (hf : TabD d f) {l : List (ℕ × Bool)}
    (hl : l.length = d ^ 3) (y : R) : |SL (ef f) l y| ≤ (d : ℝ) ^ 3 * (mxD d f + Er d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm : l.map (cap d) ∈ Lst d := by
    refine ⟨by simpa using hl, fun a ha => ?_⟩
    obtain ⟨b, _, rfl⟩ := mem_map.1 ha
    change min b.1 (3 * d - 1) + 1 ≤ 3 * d; omega
  have h1 := avT_le_mxD f hm
  have hlen : (((l.map (cap d)).length : ℕ) : ℝ) = (d : ℝ) ^ 3 := by rw [hm.1]; push_cast; rfl
  rw [avT, abs_div, hlen, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 3),
    div_le_iff₀ (by positivity)] at h1
  have h2 := SL_cap hd hf l y (fx (l.map (cap d)))
  have h3 : ((min l.length (3 * d) : ℕ) : ℝ) ≤ 3 * d := by exact_mod_cast min_le_right _ _
  have h4 : ((min l.length (3 * d) : ℕ) : ℝ) * (2 * (d + 3)) ≤ 3 * d * (2 * (d + 3)) := by gcongr
  have h5 := abs_sub_abs_le_abs_sub (SL (ef f) l y) (SL (eft d f) (l.map (cap d)) (fx (l.map (cap d))))
  have e : (d : ℝ) ^ 3 * Er d = (d : ℝ) ^ 3 * er d + 3 * d * (2 * (d + 3)) := by
    rw [Er]; field_simp; ring
  have h6 : (l.length : ℝ) = (d : ℝ) ^ 3 := by rw [hl]; push_cast; rfl
  rw [h6] at h2
  rw [mul_add, e]; linarith

lemma blocks_le {φ : R → ℝ} {n : ℕ} {M : ℝ} (h : ∀ l y, l.length = n → |SL φ l y| ≤ M) (r : ℕ) :
    ∀ (l : List (ℕ × Bool)) (y : R), l.length = r * n → |SL φ l y| ≤ r * M := by
  induction r with
  | zero => intro l y hl; rw [zero_mul, length_eq_zero_iff] at hl; subst hl; simp [SL]
  | succ r ih =>
    intro l y hl
    rw [← take_append_drop n l, SL_append]
    have a1 := h (l.take n) (cmpL (l.drop n) y) (by rw [length_take, hl]; exact min_eq_left (by nlinarith))
    have a2 := ih (l.drop n) y (by rw [length_drop, hl, add_mul, one_mul, Nat.add_sub_cancel])
    refine (abs_add_le _ _).trans ?_
    push_cast; linarith

lemma SL_rep (φ : R → ℝ) {l : List (ℕ × Bool)} {y : R} (hy : cmpL l y = y) (m : ℕ) :
    SL φ (replicate m l).flatten y = m * SL φ l y := by
  have hc : ∀ m, cmpL (replicate m l).flatten y = y := fun m => by
    rw [← iter_cmpL]; exact Function.iterate_fixed hy m
  induction m with
  | zero => simp [SL]
  | succ m ih => rw [replicate_succ, flatten_cons, SL_append, hc, ih]; push_cast; ring

theorem ThF_le_mxD {d : ℕ} (hd : 2 ≤ d) {f : R → ℝ} (hf : TabD d f) : ThF f ≤ mxD d f + Er d := by
  refine csSup_le (ThF_ne f) ?_
  rintro _ ⟨l, hl, rfl⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 := blocks_le (fun l y hl => block_le hd hf hl y) l.length
    (replicate (d ^ 3) l).flatten (fx l) (by simp [mul_comm])
  rw [SL_rep _ (fx_spec hl), abs_mul, Nat.abs_cast] at h1
  refine (avg_le_iff hl).2 (le_of_mul_le_mul_left (a := (d : ℝ) ^ 3) ?_ (by positivity))
  push_cast at h1; linarith

lemma Th_le_ThD {d : ℕ} (hd : 2 ≤ d) : Th ≤ ThD d + Er d := by
  rw [← sub_le_iff_le_add]
  refine le_ThD fun f hf => ?_
  rw [sub_le_iff_le_add]
  exact (csInf_le Th_bdd ⟨d, f, hf.1, rfl⟩).trans (ThF_le_mxD hd hf)

/-! ### Convergence -/

lemma ef_smul {a : ℝ} (ha : 0 < a) (f : R → ℝ) : ef (fun v => a * f v) = ef f := funext fun v => by
  rw [ef, ef, A1, Ac_smul, mul_div_mul_left _ _ ha.ne']

lemma ThF_smul {a : ℝ} (ha : 0 < a) (f : R → ℝ) : ThF (fun v => a * f v) = ThF f := by
  simp only [ThF, avg, ef_smul ha]

lemma tendsto_er : Tendsto er atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (9 / 2)
  rwa [mul_zero] at this

lemma tendsto_Er : Tendsto Er atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h2 : Tendsto (fun d : ℕ => er d + (6 * (d : ℝ)⁻¹ + 18 * ((d : ℝ)⁻¹ * (d : ℝ)⁻¹))) atTop
      (𝓝 (0 + (6 * 0 + 18 * (0 * 0)))) :=
    tendsto_er.add ((h1.const_mul 6).add ((h1.mul h1).const_mul 18))
  simp only [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [Er]; field_simp; ring

/-- **Theorem 12(b).** `Θ_d → Θ`. -/
theorem theorem12b : Tendsto ThD atTop (𝓝 Th) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [tendsto_Er.eventually_lt_const (sub_pos.2 ha), eventually_ge_atTop 2] with d h1 h2
    linarith [Th_le_ThD h2]
  · obtain ⟨_, ⟨e, f, hf, rfl⟩, h1⟩ := exists_lt_of_csInf_lt
      (s := {s | ∃ d f, IsTab d f ∧ ThF f = s}) ⟨_, 0, _, isTab_one, rfl⟩ ha
    obtain ⟨c, C, hc, hb⟩ := hf.bdd
    have h3 : Tendsto (fun d : ℕ => (3 / 2 : ℝ) ^ d) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [tendsto_er.eventually_lt_const (sub_pos.2 h1), eventually_ge_atTop 2,
      eventually_ge_atTop e, h3.eventually_ge_atTop (c⁻¹ * C)] with d k1 k2 k3 k4
    have hT : TabD d fun v => c⁻¹ * f v := by
      refine ⟨⟨fun v => mul_pos (by positivity) (hf.1 v), fun v w h => ?_⟩, fun v => ⟨?_, ?_⟩⟩
      · simp only [hf.2 v w (h.mono k3)]
      · change 1 ≤ c⁻¹ * f v
        rw [← div_eq_inv_mul, one_le_div hc]; exact (hb v).1
      · refine le_trans ?_ k4
        change c⁻¹ * f v ≤ _
        gcongr; exact (hb v).2
    have := (ThD_le (by omega) hT).trans (mxD_le (by omega) fun l hl =>
      avT_le k2 hT (Lst_ne (by omega) hl))
    rw [ThF_smul (by positivity)] at this
    linarith

/-- **Theorem 12(b), consequence.** -/
theorem rates_eq_iff_liminf : lamM = lamP ↔ liminf ThD atTop = 0 := by
  rw [theorem12b.liminf_eq, rates_eq_iff_Th]

/-! ### Exact vanishing is impossible -/

/-- The state `(1^j 2)^∞`. -/
lemma fx_const {j m : ℕ} (hj : 2 ≤ j) (hm : m ≠ 0) :
    ∃ p : R, fx (replicate m (j, false)) = p ∧ chi (j, false) p = p ∧ put j p = p ∧ can p = p := by
  have h1 : [(j, false)] ≠ [] := by simp
  have hs : chi (j, false) (fx [(j, false)]) = fx [(j, false)] := fx_spec h1
  refine ⟨fx [(j, false)], ?_, hs, ?_, can_fx h1⟩
  · refine (fx_unique (by simpa using hm) ?_).symm
    have : replicate m (j, false) = (replicate m [(j, false)]).flatten := by simp
    rw [this, ← iter_cmpL]
    exact Function.iterate_fixed hs m
  · conv_rhs => rw [← hs]
    change _ = can (put j (can (fx [(j, false)])))
    rw [can_fx h1]
    exact (can_of_one (put_false _ _ (by omega))).symm

lemma avT_const {d j : ℕ} (hd : 1 ≤ d) (hj : 2 ≤ j) (f : R → ℝ) :
    ∃ p : R, put j p = p ∧ can p = p ∧ avT d f (replicate (d ^ 3) (j, false)) = |eft d f p| := by
  have hd3 : d ^ 3 ≠ 0 := by positivity
  obtain ⟨p, h1, h2, h3, h4⟩ := fx_const hj hd3
  refine ⟨p, h3, h4, ?_⟩
  have : replicate (d ^ 3) (j, false) = (replicate (d ^ 3) [(j, false)]).flatten := by simp
  rw [avT, h1, length_replicate, this, SL_rep _ (show cmpL [(j, false)] p = p from h2)]
  have h5 : SL (eft d f) [(j, false)] p = eft d f p := by
    rw [SL, SL, add_zero, show cmpL [(j, false)] p = p from h2]
  have : ((d ^ 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd3
  rw [h5, mul_div_cancel_left₀ _ this]

theorem theorem12b_lower {d : ℕ} (hd : 2 ≤ d) :
    Real.arsinh (((3 / 2 : ℝ)⁻¹ ^ (d + 3) - (3 / 2 : ℝ)⁻¹ ^ (3 * d)) / 2) ≤ ThD d ∧
      0 < Real.arsinh (((3 / 2 : ℝ)⁻¹ ^ (d + 3) - (3 / 2 : ℝ)⁻¹ ^ (3 * d)) / 2) := by
  refine ⟨le_ThD fun f hf => ?_, ?_⟩
  · obtain ⟨p, hp, hpc, h1⟩ := avT_const (d := d) (j := d + 2) (by omega) (by omega) f
    obtain ⟨p', hp', hpc', h2⟩ := avT_const (d := d) (j := 3 * d - 1) (by omega) (by omega) f
    have m1 := avT_le_mxD f (const_mem_Lst (d := d) (j := d + 2) (by omega) false)
    have m2 := avT_le_mxD f (const_mem_Lst (d := d) (j := 3 * d - 1) (by omega) false)
    rw [h1] at m1; rw [h2] at m2
    set δ := mxD d f
    have hag : Agr (d + 2) p p' := fun k hk => by
      rw [← hp, ← hp', put_false _ _ hk, put_false _ _ (by omega)]
    have e1 : f p = f p' := hf.1.congr hd (hag.mono (by omega))
    have e2 : f (tl^[1 + 1] (rho p)) = f (tl^[1 + 1] (rho p')) :=
      hf.1.congr hd (tl_agr 2 (rho_congr hag))
    have key : ∀ (j : ℕ) (q : R), 2 ≤ j → j + 1 ≤ 3 * d → put j q = q →
        Ad d f q / f q = (3 / 2 : ℝ)⁻¹ ^ (j + 1) + f (tl^[1 + 1] (rho q)) / (3 / 2) ^ 2 / f q := by
      intro j q hj hj' hq
      have hb : Beg j q := by rw [← hq]; exact beg_put j q
      have ht : tl^[j + 1] q = q := by conv_lhs => rw [← hq]
                                       exact tl_put j q
      have hb' : Beg 1 (rho q) := ⟨fun i hi => by
        obtain rfl : i = 0 := by omega
        rw [rho_zero]; exact hb.1 0 (by omega), by rw [rho_one, hb.1 1 (by omega)]; rfl⟩
      have h0 := (hf.1.1 q).ne'
      rw [Ad, Tt_beg hb hj', Tt_beg hb' (by omega), ht, add_div, inv_pow]
      congr 1
      field_simp
    have k1 := key _ p (by omega) (by omega) hp
    have k2 := key _ p' (by omega) (by omega) hp'
    have hpos : ∀ q, 0 < Ad d f q / f q := fun q =>
      div_pos (by linarith [le_Ad (d := d) (by omega) (fun v => (hf.2 v).1) q]) (hf.1.1 q)
    have b1 : Ad d f p / f p ≤ Real.exp δ :=
      (Real.log_le_iff_le_exp (hpos p)).1 ((le_abs_self _).trans m1)
    have b2 : Real.exp (-δ) ≤ Ad d f p' / f p' :=
      (Real.le_log_iff_exp_le (hpos p')).1 (abs_le.1 m2).1
    rw [k1, show d + 2 + 1 = d + 3 by ring, e1, e2] at b1
    rw [k2, show 3 * d - 1 + 1 = 3 * d by omega] at b2
    rw [← Real.arsinh_sinh δ, Real.arsinh_le_arsinh, Real.sinh_eq]
    linarith
  · rw [Real.arsinh_pos_iff]
    have : (3 / 2 : ℝ)⁻¹ ^ (3 * d) < (3 / 2 : ℝ)⁻¹ ^ (d + 3) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith

/-! ### The minimum is attained -/

/-- The table with entries `p`. -/
def ofP {d : ℕ} (p : (Fin d → Bool) → ℝ) (v : R) : ℝ := p fun i => can v i

lemma exists_ofP {d : ℕ} {f : R → ℝ} (hf : IsTab d f) (hd : 2 ≤ d) : ∃ p : (Fin d → Bool) → ℝ,
    ofP p = f ∧ ∀ q, ∃ v, p q = f v := by
  refine ⟨fun q => f fun n => if h : n < d then q ⟨n, h⟩ else false, funext fun v => ?_,
    fun q => ⟨_, rfl⟩⟩
  rw [ofP, ← hf.st.can v]
  exact hf.congr hd fun k hk => by simp [hk]

lemma continuous_avT {d : ℕ} (hd : 1 ≤ d) (l : List (ℕ × Bool)) :
    ContinuousOn (fun p : (Fin d → Bool) → ℝ => avT d (ofP p) l) {p | ∀ q, 1 ≤ p q} := by
  have h1 : ∀ v, Continuous fun p : (Fin d → Bool) → ℝ => ofP p v := fun v => continuous_apply _
  have h2 : ∀ w, Continuous fun p : (Fin d → Bool) → ℝ => Tt (3 * d) (ofP p) w := fun w => by
    by_cases h : ∃ j, Beg j w ∧ j + 1 ≤ 3 * d
    · obtain ⟨j, hj, hj'⟩ := h
      simp only [Tt_beg hj hj']; exact (h1 _).div_const _
    · simp only [Tt_zero h]; exact continuous_const
  have h3 : ∀ v, ContinuousOn (fun p : (Fin d → Bool) → ℝ => eft d (ofP p) v) {p | ∀ q, 1 ≤ p q} :=
    fun v => by
      refine ContinuousOn.log (((h2 v).add (h2 (rho v))).continuousOn.div (h1 v).continuousOn
        fun p hp => ?_) fun p hp => ?_
      · exact (zero_lt_one.trans_le (hp _)).ne'
      · have := le_Ad hd (f := ofP p) (fun v => hp _) v
        exact (div_pos (by linarith) (zero_lt_one.trans_le (hp _) : 0 < ofP p v)).ne'
  have h4 : ∀ (l : List (ℕ × Bool)) y,
      ContinuousOn (fun p : (Fin d → Bool) → ℝ => SL (eft d (ofP p)) l y) {p | ∀ q, 1 ≤ p q} := by
    intro l y
    induction l with
    | nil => exact continuousOn_const
    | cons a l ih => exact (h3 _).add ih
  exact ((h4 l _).div_const _).abs

/-- `Θ_d` is a minimum. -/
theorem exists_ThD {d : ℕ} (hd : 2 ≤ d) : ∃ f, TabD d f ∧ mxD d f = ThD d := by
  set P : Set ((Fin d → Bool) → ℝ) := Set.pi univ fun _ => Icc 1 ((3 / 2) ^ d) with hP
  have hPc : IsCompact P := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ p ∈ P, ∀ q, 1 ≤ p q ∧ p q ≤ (3 / 2) ^ d := fun p hp q => hp q (mem_univ q)
  have hne : (finite_Lst d).toFinset.Nonempty :=
    ⟨_, (finite_Lst d).mem_toFinset.2 (const_mem_Lst (d := d) (j := 0) (by omega) false)⟩
  have hmx : ∀ f, mxD d f = (finite_Lst d).toFinset.sup' hne (avT d f) := fun f => by
    rw [Finset.sup'_eq_csSup_image, (finite_Lst d).coe_toFinset]; rfl
  have hc : ContinuousOn (fun p => mxD d (ofP p)) P := by
    simp only [hmx]
    exact ContinuousOn.finset_sup'_apply hne fun l _ =>
      (continuous_avT (by omega) l).mono fun p hp q => (hmem p hp q).1
  obtain ⟨p, hp, hmin⟩ := hPc.exists_isMinOn
    ⟨fun _ => 1, fun _ _ => ⟨le_rfl, one_le_pow₀ (by norm_num)⟩⟩ hc
  have hT : TabD d (ofP p) := ⟨⟨fun v => zero_lt_one.trans_le (hmem p hp _).1, fun v w h =>
    congrArg p (funext fun i => h i i.2)⟩, fun v => hmem p hp _⟩
  refine ⟨_, hT, le_antisymm (le_ThD fun f hf => ?_) (ThD_le (by omega) hT)⟩
  obtain ⟨p', rfl, h'⟩ := exists_ofP hf.1 hd
  refine hmin (a := p') fun q _ => ?_
  obtain ⟨v, hv⟩ := h' q
  rw [hv]; exact hf.2 v

end Ray
end DZ
end Kol
