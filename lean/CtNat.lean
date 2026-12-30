import CtDisc
import CtRun

/-!
# The contact set: the computations

Public note: `results/returns/contact-set`, Theorem 2.1, the letters of `u_f`, Proposition 6.5,
Remark 6.6 and the values at depth 40. The theorems that use a run of `CtRun.lean` trust the Lean
compiler; the lemmas that say what a run means use standard axioms only.
-/

namespace Kol
namespace Ct
open DZ DZ.Ray Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-- `N` is the integer `3^h l_h(s, v)`. -/
def VN (h : ℕ) (s : Bool) (v : R) (N : ℕ) : Prop := (3 : ℝ≥0∞)^h * lh qa h s v = N

lemma VN_zero (s : Bool) (v : R) : VN 0 s v s.toNat := by cases s <;> simp [VN, lh, Ib]

lemma three_step (h : ℕ) (x : ℝ≥0∞) : 3^(h+1) * (qa * x) = 2 * (3^h * x) := by
  rw [← qa_three]; ring

lemma VN_false {h : ℕ} {v : R} {a : ℕ} (ha : VN h (v 0) (tl v) a) : VN (h+1) false v (2*a) := by
  change _ * max (Ib false v) (Tc qa (lh qa h) false v) = _
  have : Tc qa (lh qa h) false v = qa * lh qa h (v 0) (tl v) := by simp [Tc]
  rw [VN] at ha
  rw [this, max_eq_right (by simp [Ib]), three_step, ha]; push_cast; rfl

lemma VN_true {h : ℕ} {v : R} {a b : ℕ} (ha : VN h (v 0) (tl v) a)
    (hb : VN h (v 0) (Ray.g (v 0) (tl v)) b) : VN (h+1) true v (max (3^(h+1)) (2*(a+b))) := by
  change _ * max (Ib true v) (Tc qa (lh qa h) true v) = _
  have : Tc qa (lh qa h) true v = qa * (lh qa h (v 0) (tl v) +
      lh qa h (v 0) (Ray.g (v 0) (tl v))) := by simp [Tc]
  rw [VN] at ha hb
  rw [this, mul_max, three_step, mul_add, ha, hb, (Nat.mono_cast (α := ℝ≥0∞)).map_max]; push_cast; simp [Ib]

lemma VN_le {h : ℕ} {s : Bool} {v : R} {N : ℕ} (H : VN h s v N) :
    lh qa h s v ≤ 1 ↔ N ≤ 3^h := by
  have h0 : (3 : ℝ≥0∞)^h ≠ 0 := by simp
  have h1 : (3 : ℝ≥0∞)^h ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  rw [← ENNReal.mul_le_mul_iff_right h0 h1, H, mul_one]
  exact_mod_cast Iff.rfl

lemma VN_eq {h : ℕ} {v : R} {N : ℕ} (H : VN h true v N) : lh qa h true v = 1 ↔ N = 3^h := by
  have h2 := one_le_lh qa h v
  constructor
  · intro e
    rw [VN, e, mul_one] at H
    exact_mod_cast H.symm
  · intro e
    exact le_antisymm ((VN_le H).2 e.le) h2

/-- `3^h l_h` is an integer. -/
theorem VN_ex (h : ℕ) : ∀ (s : Bool) (v : R), ∃ N, VN h s v N := by
  induction h with
  | zero => exact fun s v => ⟨_, VN_zero s v⟩
  | succ h ih =>
    intro s v
    obtain ⟨a, ha⟩ := ih (v 0) (tl v)
    obtain ⟨b, hb⟩ := ih (v 0) (Ray.g (v 0) (tl v))
    cases s
    · exact ⟨_, VN_false ha⟩
    · exact ⟨_, VN_true ha hb⟩

lemma pre_g_false (h : ℕ) (v : R) : Ray.pre (h+1) (Ray.g false v) =
    (!v 0) :: Ray.pre h (Ray.g (v 0) (tl v)) := by rw [pre_cons, g_zero, tl_g]; simp
lemma pre_g_true (h : ℕ) (v : R) : Ray.pre (h+1) (Ray.g true v) =
    (!v 0) :: Ray.pre h (Ray.g (v 0) (Ray.g (v 0) (tl v))) := by rw [pre_cons, g_zero, tl_g]; simp

lemma go_spec (h : ℕ) : ∀ (s : Bool) (v : R), VN h s v (CtP.go h s (Ray.pre h v)).1 ∧
    (CtP.go h s (Ray.pre h v)).2 = Ray.pre h (Ray.g s v) := by
  induction h with
  | zero => exact fun s v => ⟨VN_zero s v, rfl⟩
  | succ h ih =>
    intro s v
    obtain ⟨a1, a2⟩ := ih (v 0) (tl v)
    obtain ⟨b1, b2⟩ := ih (v 0) (Ray.g (v 0) (tl v))
    rw [pre_cons h v]
    cases s
    · simp only [CtP.go, Bool.false_eq_true, ite_false]
      exact ⟨VN_false a1, by rw [pre_g_false, a2]⟩
    · simp only [CtP.go, ite_true, a2]
      exact ⟨VN_true a1 b1, by rw [pre_g_true, b2]⟩

lemma ln_spec (h : ℕ) : ∀ (s : Bool) (v : R), (CtP.ln h s (Ray.pre h v)).1 = Ln h s v ∧
    (CtP.ln h s (Ray.pre h v)).2 = Ray.pre h (Ray.g s v) := by
  induction h with
  | zero => exact fun s v => ⟨(Ln_zero s v).symm, rfl⟩
  | succ h ih =>
    intro s v
    obtain ⟨a1, a2⟩ := ih (v 0) (tl v)
    obtain ⟨b1, b2⟩ := ih (v 0) (Ray.g (v 0) (tl v))
    rw [pre_cons h v, Ln_succ]
    cases s
    · simp only [CtP.ln, Bool.false_eq_true, ite_false]
      exact ⟨by rw [a1, add_zero], by rw [pre_g_false, a2]⟩
    · simp only [CtP.ln, ite_true, a2]
      exact ⟨by rw [a1, b1], by rw [pre_g_true, b2]⟩

/-! ### The tables -/

/-- The number of a word, first letter lowest. -/
def cd : ℕ → R → ℕ
  | 0, _ => 0
  | h+1, v => (v 0).toNat + 2 * cd h (tl v)

lemma cd_lt (h : ℕ) : ∀ v, cd h v < 2^h := by
  induction h with
  | zero => intro v; simp [cd]
  | succ h ih => intro v; have := ih (tl v); have := Bool.toNat_le (v 0); rw [cd, pow_succ]; omega

lemma cd_mod (h : ℕ) (v : R) : cd (h+1) v % 2 = (v 0).toNat := by
  rw [cd]; cases v 0 <;> simp
lemma cd_div (h : ℕ) (v : R) : cd (h+1) v / 2 = cd h (tl v) := by
  rw [cd]; cases v 0 <;> simp; omega

lemma get_ofFn {n : ℕ} {F : Fin n → ℕ} {j : ℕ} (h : j < n) : (Array.ofFn F)[j]! = F ⟨j, h⟩ := by
  rw [getElem!_pos _ _ (by simpa using h), Array.getElem_ofFn]

lemma tab_spec (h : ℕ) : ∀ v : R,
    VN h false v ((CtP.tab h).A1[cd h v]!) ∧ VN h true v ((CtP.tab h).A2[cd h v]!) ∧
    (CtP.tab h).G1[cd h v]! = cd h (Ray.g false v) ∧
    (CtP.tab h).G2[cd h v]! = cd h (Ray.g true v) := by
  induction h with
  | zero => exact fun v => ⟨VN_zero _ v, VN_zero _ v, rfl, rfl⟩
  | succ h ih =>
    intro v
    obtain ⟨a1, a2, a3, a4⟩ := ih (tl v)
    obtain ⟨b1, b2, b3, b4⟩ := ih (Ray.g (v 0) (tl v))
    have hl := cd_lt (h+1) v
    have e1 : cd (h+1) (Ray.g false v) = (!v 0).toNat + 2 * cd h (Ray.g (v 0) (tl v)) := by
      rw [cd, g_zero, tl_g]; simp
    have e2 : cd (h+1) (Ray.g true v) =
        (!v 0).toNat + 2 * cd h (Ray.g (v 0) (Ray.g (v 0) (tl v))) := by
      rw [cd, g_zero, tl_g]; simp
    simp only [CtP.tab, CtP.step]
    rw [get_ofFn hl, get_ofFn hl, get_ofFn hl, get_ofFn hl, e1, e2]
    simp only [cd_mod, cd_div]
    have f1 := fun a => VN_false (v := v) (h := h) (a := a)
    have f2 := fun a b => VN_true (v := v) (h := h) (a := a) (b := b)
    cases h0 : v 0
    · rw [h0] at b1 b3 f1 f2
      simp only [Bool.toNat_false, zero_ne_one, ite_false, Bool.not_false, Bool.toNat_true, a3, b3]
      exact ⟨f1 _ a1, f2 _ _ a1 b1, trivial, trivial⟩
    · rw [h0] at b2 b4 f1 f2
      simp only [Bool.toNat_true, ite_true, Bool.not_true, Bool.toNat_false, zero_add, a4, b4]
      exact ⟨f1 _ a2, f2 _ _ a2 b2, trivial, trivial⟩

lemma al_spec {f : ℕ → Bool} {n : ℕ} (h : CtP.al f n = true) : ∀ j < n, f j = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [CtP.al] at h
    split_ifs at h with h1
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | rfl
    · exact ih h j h2
    · exact h1

lemma ex_spec {f : ℕ → Bool} {n : ℕ} (h : CtP.ex f n = true) : ∃ j < n, f j = true := by
  induction n with
  | zero => simp [CtP.ex] at h
  | succ n ih =>
    rw [CtP.ex] at h
    split_ifs at h with h1
    · exact ⟨n, by omega, h1⟩
    · obtain ⟨j, h2, h3⟩ := ih h
      exact ⟨j, by omega, h3⟩

lemma ct_spec (f : ℕ → Bool) (n : ℕ) : ∀ a, CtP.ct f n a =
    a + ∑ j ∈ Finset.range n, (f j).toNat := by
  induction n with
  | zero => simp [CtP.ct]
  | succ n ih =>
    intro a
    rw [CtP.ct, ih, Finset.sum_range_succ]
    cases f n <;> simp; omega

/-- The table test for `l_h = 1`. -/
def tst (h j : ℕ) : Bool := (CtP.tab h).A2[j]! == 3^h

lemma tst_spec (h : ℕ) (v : R) : tst h (cd h v) = true ↔ lh qa h true v = 1 := by
  rw [VN_eq (tab_spec h v).2.1, tst, beq_iff_eq]

lemma res_spec {h N : ℕ} (H : CtP.res h = (N, true, true)) :
    (∑ j ∈ Finset.range (2^h), (tst h j).toNat = N) ∧
    (∀ j < 2^h, tst h j = true → CtP.st j = true) ∧
    ∀ i < 1024, CtP.st i = true → ∃ k < 2^(h-10), tst h (i + 1024*k) = true := by
  rw [CtP.res] at H
  simp only [Prod.mk.injEq] at H
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨?_, fun j hj ht => ?_, fun i hi hs => ?_⟩
  · rw [ct_spec, zero_add] at h1; exact h1
  · have := al_spec h2 j hj
    rw [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with e | e
    · exact absurd (ht.symm.trans e) (by decide)
    · exact e
  · have := al_spec h3 i hi
    rw [Bool.or_eq_true, Bool.not_eq_true', hs] at this
    rcases this with e | e
    · exact absurd e (by decide)
    · exact ex_spec e

lemma st_spec {h : ℕ} (hh : 4 ≤ h) (v : R) : CtP.st (cd h v) = true ↔
    v ∈ Cw [false, false, true, false] ∪ Cw [false, true, false, false] := by
  obtain ⟨h, rfl⟩ : ∃ k, h = k + 4 := ⟨h - 4, by omega⟩
  have e : cd (h+4) v % 16 = (v 0).toNat + 2*(v 1).toNat + 4*(v 2).toNat + 8*(v 3).toNat := by
    have : cd (h+4) v = (v 0).toNat + 2*((v 1).toNat + 2*((v 2).toNat + 2*((v 3).toNat +
      2 * cd h (tl (tl (tl (tl v))))))) := rfl
    rw [this]
    have := Bool.toNat_le (v 0); have := Bool.toNat_le (v 1)
    have := Bool.toNat_le (v 2); have := Bool.toNat_le (v 3)
    omega
  have e2 : ∀ p : List Bool, p.length = 4 → (v ∈ Cw p ↔ [v 0, v 1, v 2, v 3] = p) := by
    intro p hp
    change Ray.pre p.length v = p ↔ _
    rw [hp]; rfl
  rw [Set.mem_union, e2 _ rfl, e2 _ rfl, CtP.st, e]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> decide

/-- **Theorem 2.1** from a run at any depth `h ≥ 4`. -/
theorem two_one_of {h N : ℕ} (hh : 4 ≤ h) (H : CtP.res h = (N, true, true)) :
    Con ⊆ Cw [false, false, true, false] ∪ Cw [false, true, false, false] := fun v hv => by
  have h1 : lh qa h true v = 1 :=
    le_antisymm ((le_one_iff qa v).1 hv h) (one_le_lh qa h v)
  exact (st_spec hh v).1 ((res_spec H).2.1 _ (cd_lt h v) ((tst_spec h v).2 h1))

/-- **Theorem 2.1**: every contact begins with 1121 or 1211. -/
theorem two_one : Con ⊆ Cw [false, false, true, false] ∪ Cw [false, true, false, false] :=
  two_one_of (by norm_num) CtP.run_tab

/-! ### Remark 6.6 -/

lemma sum_two (F : ℕ → ℕ) (n : ℕ) : ∑ j ∈ Finset.range (2*n), F j =
    ∑ j ∈ Finset.range n, F (2*j) + ∑ j ∈ Finset.range n, F (1+2*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ, add_comm 1 (2*n)]
    omega

lemma meas_cd (h : ℕ) : ∀ p : ℕ → Bool, MeasurableSet {v : R | p (cd h v) = true} ∧
    2^h * fm {v : R | p (cd h v) = true} = (∑ j ∈ Finset.range (2^h), (p j).toNat : ℕ) := by
  induction h with
  | zero =>
    intro p
    cases h : p 0 <;> simp [cd, h]
  | succ h ih =>
    intro p
    obtain ⟨a1, a2⟩ := ih fun j => p (2*j)
    obtain ⟨b1, b2⟩ := ih fun j => p (1+2*j)
    have hm : MeasurableSet {v : R | p (cd (h+1) v) = true} := by
      have : {v : R | p (cd (h+1) v) = true} =
          ({v | v 0 = false} ∩ tl ⁻¹' {v | p (2 * cd h v) = true}) ∪
          ({v | v 0 = true} ∩ tl ⁻¹' {v | p (1 + 2 * cd h v) = true}) := by
        ext v
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, cd]
        cases v 0 <;> simp
      rw [this]
      have hz : ∀ b, MeasurableSet {v : R | v 0 = b} := fun b =>
        show MeasurableSet ((fun v : R => v 0) ⁻¹' {b}) from
          measurable_pi_apply 0 (measurableSet_singleton b)
      exact ((hz _).inter (measurable_tl' a1)).union ((hz _).inter (measurable_tl' b1))
    refine ⟨hm, ?_⟩
    have h1 := lint_half (measurable_one.indicator hm)
    rw [lintegral_indicator_one hm] at h1
    have f1 : ∀ u : R, {v : R | p (cd (h+1) v) = true}.indicator (1 : R → ℝ≥0∞) (cons false u) =
        {v : R | p (2 * cd h v) = true}.indicator 1 u := fun u => by
      simp only [Set.indicator, Set.mem_ofPred_eq, cd]; simp
    have f2 : ∀ u : R, {v : R | p (cd (h+1) v) = true}.indicator (1 : R → ℝ≥0∞) (cons true u) =
        {v : R | p (1 + 2 * cd h v) = true}.indicator 1 u := fun u => by
      have e : cons true u ∈ {v : R | p (cd (h+1) v) = true} ↔
          u ∈ {v : R | p (1 + 2 * cd h v) = true} := by simp [cd]
      by_cases hu : u ∈ {v : R | p (1 + 2 * cd h v) = true}
      · exact (Set.indicator_of_mem (e.2 hu) _).trans
          (Set.indicator_of_mem hu (1 : R → ℝ≥0∞)).symm
      · exact (Set.indicator_of_notMem (fun a => hu (e.1 a)) _).trans
          (Set.indicator_of_notMem hu _).symm
    simp only [f1, f2] at h1
    rw [lintegral_indicator_one a1, lintegral_indicator_one b1] at h1
    rw [h1, show (2:ℕ)^(h+1) = 2*2^h from pow_succ' 2 h, sum_two, Nat.cast_add, ← a2, ← b2,
      pow_succ]
    generalize fm {v : R | p (2 * cd h v) = true} = x
    generalize fm {v : R | p (1 + 2 * cd h v) = true} = y
    calc (2 : ℝ≥0∞)^h * 2 * (2⁻¹ * (x + y)) = 2^h * (2⁻¹ * 2) * (x + y) := by ring
      _ = _ := by rw [two_inv, mul_one, mul_add]

/-- **Remark 6.6**, first part: `P(𝒜_24) = 1987692 / 2^24` exactly, where
`𝒜_24 = {v : l_24(2, v) = 1}`. -/
theorem six_six_a : fm {v | lh qa 24 true v = 1} = 1987692 / 2^24 := by
  have h1 := (meas_cd 24 (tst 24)).2
  rw [(res_spec CtP.run_tab).1] at h1
  have : {v : R | tst 24 (cd 24 v) = true} = {v | lh qa 24 true v = 1} :=
    Set.ext fun v => tst_spec 24 v
  rw [this] at h1
  rw [ENNReal.eq_div_iff (by simp) (ENNReal.pow_ne_top (by norm_num)), h1]
  norm_cast

/-- The decimals of Remark 6.6: `0.118476`, and `94.8 %` of `1/8`. -/
theorem six_six_num : (0.1184755 : ℝ) < 1987692/2^24 ∧ (1987692/2^24 : ℝ) < 0.1184765 ∧
    (0.9475 : ℝ) < 1987692/2^24/(1/8) ∧ (1987692/2^24/(1/8) : ℝ) < 0.9485 := by norm_num

/-- The ray with the digits of `j`, then ones. -/
def dg (j : ℕ) : R := fun i => j.testBit i

lemma tl_dg (j : ℕ) : tl (dg j) = dg (j/2) := by
  funext i; simp [tl, dg, Nat.testBit_succ]

lemma cd_dg (h : ℕ) : ∀ j, cd h (dg j) = j % 2^h := by
  induction h with
  | zero => intro j; simp [cd, Nat.mod_one]
  | succ h ih =>
    intro j
    rw [cd, tl_dg, ih, pow_succ', Nat.mod_mul]
    congr 1
    change (j.testBit 0).toNat = _
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one j with e | e <;> simp [e]

lemma cd_agr (h : ℕ) : ∀ v w : R, cd h v = cd h w → Agr h v w := by
  induction h with
  | zero => intro v w _ k hk; omega
  | succ h ih =>
    intro v w e
    have e1 := congrArg (· % 2) e
    have e2 := congrArg (· / 2) e
    simp only [cd_mod, cd_div] at e1 e2
    exact agr_succ.2 ⟨by revert e1; cases v 0 <;> cases w 0 <;> decide, ih _ _ e2⟩

/-- **Remark 6.6**, second part: every cylinder of 10 letters inside `[1121] ∪ [1211]` meets
`𝒜_24`. -/
theorem six_six_b {v : R}
    (hv : v ∈ Cw [false, false, true, false] ∪ Cw [false, true, false, false]) :
    ∃ w, Agr 10 w v ∧ lh qa 24 true w = 1 := by
  have h1 := cd_lt 10 v
  obtain ⟨k, hk, ht⟩ := (res_spec CtP.run_tab).2.2 _ h1 ((st_spec (by norm_num) v).2 hv)
  refine ⟨dg (cd 10 v + 1024*k), cd_agr _ _ _ ?_, (tst_spec 24 _).1 ?_⟩
  · rw [cd_dg]; norm_num at h1 ⊢; omega
  · rw [cd_dg, Nat.mod_eq_of_lt]
    · exact ht
    · norm_num at h1 hk ⊢; omega

/-! ### Proposition 6.5 -/

/-- The ray that starts with a word and goes on with ones. -/
def ry (p : List Bool) : R := fun i => p.getD i false

lemma pre_ry (n : ℕ) (p : List Bool) (h : p.length = n) : Ray.pre n (ry p) = p := by
  subst h
  refine List.ext_getElem (Ray.length_pre _ _) fun i h1 h2 => ?_
  have h3 : (Ray.pre p.length (ry p))[i] = ry p i := by simp [Ray.pre]
  exact h3.trans (List.getD_eq_getElem _ _ h2)

/-- **Proposition 6.5**, the two lengths; both rays are contacts for their depth. -/
theorem six_five_len : Ln 45 true (ry CtP.P45) = 41884043 ∧ Ln 44 true (ry CtP.P44) = 27923048 ∧
    lh qa 45 true (ry CtP.P45) = 1 ∧ lh qa 44 true (ry CtP.P44) = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := CtP.run_records
  have e1 := pre_ry 45 CtP.P45 rfl
  have e2 := pre_ry 44 CtP.P44 rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← (ln_spec 45 true _).1, e1, h1]
  · rw [← (ln_spec 44 true _).1, e2, h2]
  · refine (VN_eq (go_spec 45 true _).1).2 ?_
    rw [e1, h3]
  · refine (VN_eq (go_spec 44 true _).1).2 ?_
    rw [e2, h4]

/-- **Proposition 6.5**: `c_* ≤ c_45 ≤ 41884043 · 2^45 / 3^45`. -/
theorem six_five_a : cs ≤ cn 45 ∧ cn 45 ≤ 2^45 / 3^45 * 41884043 := by
  refine ⟨iInf_le _ _, (cn_le 45 (ry CtP.P45)).trans (le_of_eq ?_)⟩
  rw [Zn, six_five_len.1]
  have : qa^45 = 2^45 / 3^45 := by
    rw [ENNReal.eq_div_iff (by simp) (ENNReal.pow_ne_top (by norm_num)), ← mul_pow, qa_three]
  rw [this]; norm_cast

lemma quot_real : (2:ℝ≥0∞)^45 / 3^45 * 41884043 =
    ENNReal.ofReal (2^45 / 3^45 * 41884043) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- **Proposition 6.5**: `c_* < 0.4988177962` and `b > 2.0047400`. -/
theorem six_five_b : cs < ENNReal.ofReal 0.4988177962 ∧ ENNReal.ofReal 2.0047400 < bb := by
  have h1 := six_five_a.1.trans six_five_a.2
  rw [quot_real] at h1
  constructor
  · refine h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_)
    norm_num
  · refine lt_of_lt_of_le ?_ one_three
    rw [ENNReal.lt_inv_iff_lt_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    refine h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_)
    norm_num

/-- The constant after Corollary 6.2: `2b ≥ 2/c_* > 4.0094`. -/
theorem six_five_c : ENNReal.ofReal 4.0094 < 2 * cs⁻¹ ∧ 2 * cs⁻¹ ≤ 2 * bb := by
  refine ⟨?_, mul_le_mul' le_rfl one_three⟩
  have h1 : ENNReal.ofReal 2.0047400 < cs⁻¹ := by
    rw [ENNReal.lt_inv_iff_lt_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    refine six_five_b.1.trans_le (ENNReal.ofReal_le_ofReal ?_)
    norm_num
  have h2 : ENNReal.ofReal 4.0094 ≤ 2 * ENNReal.ofReal 2.0047400 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact h2.trans_lt ((ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).2 h1)

/-- The scope remark after Corollary 6.3: a value above 1 at depth `h` is at least `1 + 3^(-h)`. -/
theorem margin {h : ℕ} {s : Bool} {v : R} (H : 1 < lh qa h s v) :
    3^h + 1 ≤ 3^h * lh qa h s v := by
  obtain ⟨N, hN⟩ := VN_ex h s v
  have h1 : 3^h < N := not_le.1 fun a => absurd ((VN_le hN).2 a) (not_le.2 H)
  rw [VN] at hN
  rw [hN]
  exact_mod_cast h1

/-! ### The fixed ray -/

/-- `g(u_f) = 2112 u_f`, for all letters. -/
theorem g_uf : Ray.g true uf = cons true (cons false (cons false (cons true uf))) := by
  have h1 : rho (cons false (Ray.g true uf)) = vf := Phi_vf
  have h2 : cons false (Ray.g true uf) = rho vf := by rw [← h1, rho_rho]
  have key : ∀ x : R, rho (cons false x) = cons false (cp (Ray.g false (Ray.g false x))) :=
    fun x => rfl
  have gf : ∀ (a : Bool) (x : R), Ray.g false (cons a x) = cons (!a) (Ray.g a x) := fun a x => by
    rw [← cons_tl (Ray.g false _), tl_g, g_zero]; simp
  have gt : ∀ (a : Bool) (x : R), Ray.g true (cons a x) = cons (!a) (Ray.g a (Ray.g a x)) :=
    fun a x => by rw [← cons_tl (Ray.g true _), tl_g, g_zero]; simp
  have cc : ∀ (a : Bool) (x : R), cp (cons a x) = cons (!a) (cp x) := fun a x => by
    rw [← cons_tl (cp _), tl_cp, cp_zero]; rfl
  have h3 : cp (Ray.g false (Ray.g false (Ray.g true uf))) = cons false (cons true uf) := by
    have := h1
    rw [key, vf_eq, pu] at this
    exact congrArg tl this
  have h4 : Ray.g false (Ray.g false (Ray.g true uf)) = cons true (cons false (cp uf)) := by
    rw [← cp_cp (Ray.g false _), h3, cc, cc]; rfl
  rw [vf_eq, pu, key, gf, gf, gf] at h2
  simp only [Bool.not_false, Bool.not_true] at h2
  rw [gt, h4, cc, cc, cc, cc, cp_cp] at h2
  exact congrArg tl h2

lemma uf_unique {n : ℕ} {U : R} (h : Agr n (Ray.g true U)
    (cons true (cons false (cons false (cons true U))))) : Agr n U uf := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h1 := ih (h.mono (by omega))
    have h2 : Agr (n+4) (cons true (cons false (cons false (cons true U))))
        (cons true (cons false (cons false (cons true uf)))) := by
      rw [cons_congr, cons_congr, cons_congr, cons_congr]; exact h1
    have h3 := h.trans (h2.mono (by omega))
    rw [← g_uf] at h3
    have := gi_congr (c := true) h3
    rwa [gi_g, gi_g] at this

/-- The 45 letters of `u_f` in the note. -/
theorem uf_digits : Ray.pre 45 uf = CtP.U := by
  have e := pre_ry 45 CtP.U rfl
  have h1 := (go_spec 45 true (ry CtP.U)).2
  rw [e, CtP.run_digits] at h1
  have h2 : Ray.pre 45 (cons true (cons false (cons false (cons true (ry CtP.U))))) =
      (CtP.wd [2,1,1,2] ++ CtP.U).take 45 := by decide
  rw [← h2] at h1
  rw [← e]
  exact (pre_eq_agr.2 (uf_unique (pre_eq_agr.1 h1.symm))).symm

/-- The values at depth 40: `l_40(u_f) = 1.4756` to four decimals, and `l_40(v_f) = 1`. -/
theorem forty : ENNReal.ofReal 1.47555 < lh qa 40 true uf ∧
    lh qa 40 true uf < ENNReal.ofReal 1.47565 ∧ lh qa 40 true vf = 1 := by
  obtain ⟨h1, h2, h3⟩ := CtP.run_forty
  have tk : ∀ (v : R) (w : List Bool) (m n : ℕ), n ≤ m → Ray.pre m v = w →
      Ray.pre n v = w.take n := by
    intro v w m n h e
    subst e
    refine List.ext_getElem (by simp [h]) fun i a b => ?_
    simp [Ray.pre]
  have e1 := tk uf _ 45 40 (by norm_num) uf_digits
  have e2 : Ray.pre 48 vf = CtP.wd [1,1,2] ++ CtP.U := by
    rw [vf_eq, pu, pre_cons, pre_cons, pre_cons]
    exact congrArg (fun x => false :: false :: true :: x) uf_digits
  have e3 := tk vf _ 48 40 (by norm_num) e2
  have s1 := (go_spec 40 true uf).1
  have s2 := (go_spec 40 true vf).1
  rw [e1] at s1
  rw [e3] at s2
  refine ⟨?_, ?_, (VN_eq s2).2 h3⟩
  all_goals
    generalize (CtP.go 40 true (CtP.U.take 40)).1 = N at h1 h2 s1
    have p0 : (3 : ℝ≥0∞)^40 ≠ 0 := by simp
    have p1 : (3 : ℝ≥0∞)^40 ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
    have p2 : (3 : ℝ≥0∞)^40 = ENNReal.ofReal (3^40) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [VN] at s1
    rw [← ENNReal.mul_lt_mul_iff_right p0 p1, s1, p2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast]
  · have h1' : (147555 * 3^40 : ℝ) < 100000 * N := by exact_mod_cast h1
    refine (ENNReal.ofReal_lt_ofReal_iff (by linarith [show (0:ℝ) < 3^40 by positivity])).2 ?_
    linarith
  · have h2' : (100000 * N : ℝ) < 147565 * 3^40 := by exact_mod_cast h2
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    linarith

end Ct
end Kol
#print axioms Kol.Ct.two_one_of
#print axioms Kol.Ct.six_five_b
