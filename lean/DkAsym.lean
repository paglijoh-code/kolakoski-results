import Mathlib

/-! Upper and lower limits of real sequences, and how they pass between two scales. Used for
dekking-law, Section 8. -/
namespace Kol.Dk
open Filter Topology

/-- c is the upper limit of u. -/
def LS (u : ℕ → ℝ) (c : ℝ) : Prop := (∀ e, 0 < e → ∀ᶠ n in atTop, u n < c+e) ∧ ∀ e, 0 < e → ∃ᶠ n in atTop, c-e < u n
/-- c is the lower limit of u. -/
def LI (u : ℕ → ℝ) (c : ℝ) : Prop := (∀ e, 0 < e → ∀ᶠ n in atTop, c-e < u n) ∧ ∀ e, 0 < e → ∃ᶠ n in atTop, u n < c+e

variable {u v a b : ℕ → ℝ} {c d A g : ℝ}

lemma LI_neg : LI u c ↔ LS (fun n => -u n) (-c) := by
  unfold LI LS
  refine and_congr (forall₂_congr fun e _ => ?_) (forall₂_congr fun e _ => ?_)
  · exact eventually_congr (.of_forall fun n => by constructor <;> intro h <;> linarith)
  · exact frequently_congr (.of_forall fun n => by constructor <;> intro h <;> linarith)

lemma LS.le_of (h : LS u c) (k : ∀ e, 0 < e → ∀ᶠ n in atTop, u n < d+e) : c ≤ d := by
  by_contra! n
  obtain ⟨m,p,q⟩ := ((h.2 ((c-d)/2) (by linarith)).and_eventually (k ((c-d)/2) (by linarith))).exists
  linarith
lemma LI.le_of (h : LI u c) (k : ∀ e, 0 < e → ∃ᶠ n in atTop, u n < d+e) : c ≤ d := by
  by_contra! n
  obtain ⟨m,p,q⟩ := ((k ((c-d)/2) (by linarith)).and_eventually (h.1 ((c-d)/2) (by linarith))).exists
  linarith
lemma LI.ge_of (h : LI u c) (k : ∀ e, 0 < e → ∀ᶠ n in atTop, d-e < u n) : d ≤ c := by
  by_contra! n
  obtain ⟨m,p,q⟩ := ((h.2 ((d-c)/2) (by linarith)).and_eventually (k ((d-c)/2) (by linarith))).exists
  linarith
lemma LS.ge_of (h : LS u c) (k : ∀ e, 0 < e → ∃ᶠ n in atTop, d-e < u n) : d ≤ c := by
  by_contra! n
  obtain ⟨m,p,q⟩ := ((k ((d-c)/2) (by linarith)).and_eventually (h.1 ((d-c)/2) (by linarith))).exists
  linarith
lemma LI.le_LS (h : LI u c) (k : LS u d) : c ≤ d := h.le_of fun e he => (k.1 e he).frequently

/-- The definition agrees with Mathlib's upper limit. -/
lemma LS.eq (h : LS u c) : limsup u atTop = c := by
  have b : IsBoundedUnder (· ≤ ·) atTop u := ⟨c+1,(eventually_map).2 ((h.1 1 one_pos).mono fun _ a => a.le)⟩
  have cb : IsCoboundedUnder (· ≤ ·) atTop u := .of_frequently_ge ((h.2 1 one_pos).mono fun _ a => a.le)
  refine le_antisymm (le_of_forall_pos_le_add fun e he => ?_) (le_of_forall_pos_le_add fun e he => ?_)
  · exact limsup_le_of_le cb ((h.1 e he).mono fun _ a => a.le)
  · have := le_limsup_of_frequently_le ((h.2 e he).mono fun _ a => a.le) b
    linarith
lemma LS.of (h1 : ∃ C, ∀ᶠ n in atTop, u n ≤ C) (h2 : ∃ C, ∃ᶠ n in atTop, C ≤ u n) : LS u (limsup u atTop) := by
  obtain ⟨C,h1⟩ := h1
  obtain ⟨D,h2⟩ := h2
  have b : IsBoundedUnder (· ≤ ·) atTop u := ⟨C,eventually_map.2 h1⟩
  have cb : IsCoboundedUnder (· ≤ ·) atTop u := .of_frequently_ge h2
  exact ⟨fun e he => eventually_lt_of_limsup_lt (by linarith) b,fun e he => frequently_lt_of_lt_limsup cb (by linarith)⟩
lemma LS.unique (h : LS u c) (k : LS u d) : c = d := h.eq.symm.trans k.eq

lemma LS_of_tendsto (h : Tendsto u atTop (𝓝 c)) : LS u c ∧ LI u c := by
  have a (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop, u n < c+e := h.eventually_lt_const (by linarith)
  have b (e : ℝ) (he : 0 < e) : ∀ᶠ n in atTop, c-e < u n := h.eventually_const_lt (by linarith)
  exact ⟨⟨a,fun e he => (b e he).frequently⟩,b,fun e he => (a e he).frequently⟩

/-- The two sequences are related through the scale h ≈ log n/g. -/
structure Scale (a b : ℕ → ℝ) (g : ℝ) : Prop where
  g0 : 0 < g
  mono : Monotone a
  nn : ∀ n, 0 ≤ b n
  rel : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n : ℕ in atTop,
    a ⌊(1-ε)*Real.log n/g⌋₊ ≤ b n ∧ b n ≤ a ⌈(1+ε)*Real.log n/g⌉₊

lemma tendsto_logn' : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma small_eps (hA : 0 ≤ A) {e : ℝ} (he : 0 < e) : ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ε*(4*A+8) < e := by
  refine ⟨min (1/4) (e/(4*A+9)),lt_min (by norm_num) (by positivity),(min_le_left _ _).trans_lt (by norm_num),?_⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) he

lemma ceil_scale (s : Scale a b g) {ε : ℝ} (e0 : 0 < ε) : Tendsto (fun n : ℕ => ⌈(1+ε)*Real.log n/g⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_logn'.const_mul_atTop (by linarith : 0 < 1+ε)).atTop_div_const s.g0)
lemma floor_scale (s : Scale a b g) {ε : ℝ} (e1 : ε < 1) : Tendsto (fun n : ℕ => ⌊(1-ε)*Real.log n/g⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_logn'.const_mul_atTop (by linarith : 0 < 1-ε)).atTop_div_const s.g0)

/-- An eventual upper bound passes from a to b. -/
lemma Scale.up (s : Scale a b g) (hA : 0 ≤ A) (h : ∀ e, 0 < e → ∀ᶠ n : ℕ in atTop, a n/n < A+e) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, b n/Real.log n < A/g+e := by
  have g0 := s.g0
  obtain ⟨ε,e0,e1,e2⟩ := small_eps hA (mul_pos g0 he)
  filter_upwards [s.rel ε e0 (by linarith),(ceil_scale s e0).eventually (h ε e0),(ceil_scale s e0).eventually_ge_atTop 1,
    tendsto_logn'.eventually_ge_atTop (g/ε),tendsto_logn'.eventually_gt_atTop 0] with n p q r l l0
  have c := (Nat.ceil_lt_add_one (show 0 ≤ (1+ε)*Real.log n/g by positivity)).le
  set H := ⌈(1+ε)*Real.log n/g⌉₊
  have H0 : (0:ℝ) < H := by exact_mod_cast r
  rw [div_lt_iff₀ H0] at q
  rw [div_le_iff₀ e0] at l
  have c' : (H:ℝ) ≤ (1+2*ε)*Real.log n/g := by
    refine c.trans ?_
    rw [← sub_nonneg,show (1+2*ε)*Real.log n/g-((1+ε)*Real.log n/g+1) = (Real.log n*ε-g)/g by field_simp; ring]
    exact div_nonneg (by linarith) g0.le
  rw [div_lt_iff₀ l0]
  calc b n ≤ a H := p.2
    _ < (A+ε)*H := q
    _ ≤ (A+ε)*((1+2*ε)*Real.log n/g) := mul_le_mul_of_nonneg_left c' (by linarith)
    _ = (A+ε)*(1+2*ε)/g*Real.log n := by ring
    _ ≤ (A/g+e)*Real.log n := by
      refine mul_le_mul_of_nonneg_right ?_ l0.le
      rw [div_le_iff₀ g0,add_mul (A/g),div_mul_cancel₀ _ g0.ne']
      nlinarith

/-- An eventual lower bound passes from a to b. -/
lemma Scale.low (s : Scale a b g) (hA : 0 ≤ A) (h : ∀ e, 0 < e → ∀ᶠ n : ℕ in atTop, A-e < a n/n) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, A/g-e < b n/Real.log n := by
  have g0 := s.g0
  obtain ⟨ε,e0,e1,e2⟩ := small_eps hA (mul_pos g0 he)
  filter_upwards [s.rel ε e0 (by linarith),(floor_scale s (by linarith)).eventually (h ε e0),
    (floor_scale s (by linarith : ε < 1)).eventually_ge_atTop 1,
    tendsto_logn'.eventually_ge_atTop (g/ε),tendsto_logn'.eventually_gt_atTop 0] with n p q r l l0
  have c := (Nat.sub_one_lt_floor ((1-ε)*Real.log n/g)).le
  set H := ⌊(1-ε)*Real.log n/g⌋₊
  have H0 : (0:ℝ) < H := by exact_mod_cast r
  rw [lt_div_iff₀ H0] at q
  rw [div_le_iff₀ e0] at l
  have c' : (1-2*ε)*Real.log n/g ≤ H := by
    refine le_trans ?_ c
    rw [← sub_nonneg,show (1-ε)*Real.log n/g-1-(1-2*ε)*Real.log n/g = (Real.log n*ε-g)/g by field_simp; ring]
    exact div_nonneg (by linarith) g0.le
  rw [lt_div_iff₀ l0]
  rcases lt_or_ge A ε with t | t
  · refine lt_of_lt_of_le (mul_neg_of_neg_of_pos ?_ l0) (s.nn n)
    rw [sub_neg,div_lt_iff₀ g0]; nlinarith
  calc (A/g-e)*Real.log n ≤ (A-ε)*(1-2*ε)/g*Real.log n := by
        refine mul_le_mul_of_nonneg_right ?_ l0.le
        rw [le_div_iff₀ g0,sub_mul,div_mul_cancel₀ _ g0.ne']
        nlinarith
    _ = (A-ε)*((1-2*ε)*Real.log n/g) := by ring
    _ ≤ (A-ε)*H := mul_le_mul_of_nonneg_left c' (by linarith)
    _ < a H := q
    _ ≤ b n := p.1

/-- A lower bound that holds infinitely often passes from a to b. -/
lemma Scale.low_often (s : Scale a b g) (hA : 0 ≤ A) (h : ∀ e, 0 < e → ∃ᶠ n : ℕ in atTop, A-e < a n/n) {e : ℝ} (he : 0 < e) :
    ∃ᶠ n : ℕ in atTop, A/g-e < b n/Real.log n := by
  have g0 := s.g0
  obtain ⟨ε,e0,e1,e2⟩ := small_eps hA (mul_pos g0 he)
  let N : ℕ → ℕ := fun h => ⌈Real.exp (g*h/(1-ε))⌉₊
  have hN : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop.const_mul_atTop g0).atTop_div_const (by linarith)))
  refine hN.frequently (((h ε e0).and_eventually ((hN.eventually (s.rel ε e0 (by linarith))).and
    ((eventually_ge_atTop 1).and ((tendsto_logn'.comp hN).eventually_ge_atTop (1/ε))))).mono ?_)
  rintro k ⟨q,p,k1,l⟩
  have l : 1/ε ≤ Real.log (N k) := l
  have k0 : (0:ℝ) < k := by exact_mod_cast k1
  have y0 : 0 ≤ g*k/(1-ε) := div_nonneg (by positivity) (by linarith)
  have E := Real.exp_pos (g*k/(1-ε))
  have n1 : Real.exp (g*k/(1-ε)) ≤ N k := Nat.le_ceil _
  have n2 : (N k:ℝ) ≤ Real.exp (g*k/(1-ε)+1) := by
    have a := (Nat.ceil_lt_add_one E.le).le
    have b := Real.add_one_le_exp (1:ℝ)
    have c := Real.one_le_exp y0
    rw [Real.exp_add]
    exact a.trans (by nlinarith)
  have m1 : g*k/(1-ε) ≤ Real.log (N k) := (Real.le_log_iff_exp_le (E.trans_le n1)).2 n1
  have m2 : Real.log (N k) ≤ g*k/(1-ε)+1 := (Real.log_le_iff_le_exp (E.trans_le n1)).2 n2
  have l0 : 0 < Real.log (N k) := lt_of_lt_of_le (by positivity) l
  rw [div_le_iff₀ (by linarith)] at m1
  rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith)] at m2
  rw [div_le_iff₀ e0] at l
  have f : k ≤ ⌊(1-ε)*Real.log (N k)/g⌋₊ := Nat.le_floor (by rw [le_div_iff₀ g0]; linarith)
  rw [lt_div_iff₀ k0] at q
  rw [lt_div_iff₀ l0]
  have B : a k ≤ b (N k) := (s.mono f).trans p.1
  rcases lt_or_ge A ε with t | t
  · refine lt_of_lt_of_le (mul_neg_of_neg_of_pos ?_ l0) (s.nn _)
    rw [sub_neg,div_lt_iff₀ g0]; nlinarith
  have c' : (1-2*ε)*Real.log (N k)/g ≤ k := by
    rw [div_le_iff₀ g0]; nlinarith
  calc (A/g-e)*Real.log (N k) ≤ (A-ε)*(1-2*ε)/g*Real.log (N k) := by
        refine mul_le_mul_of_nonneg_right ?_ l0.le
        rw [le_div_iff₀ g0,sub_mul,div_mul_cancel₀ _ g0.ne']
        nlinarith
    _ = (A-ε)*((1-2*ε)*Real.log (N k)/g) := by ring
    _ ≤ (A-ε)*k := mul_le_mul_of_nonneg_left c' (by linarith)
    _ < b (N k) := q.trans_le B

/-- An upper bound that holds infinitely often passes from a to b. -/
lemma Scale.up_often (s : Scale a b g) (hA : 0 ≤ A) (h : ∀ e, 0 < e → ∃ᶠ n : ℕ in atTop, a n/n < A+e) {e : ℝ} (he : 0 < e) :
    ∃ᶠ n : ℕ in atTop, b n/Real.log n < A/g+e := by
  have g0 := s.g0
  obtain ⟨ε,e0,e1,e2⟩ := small_eps hA (mul_pos g0 he)
  let N : ℕ → ℕ := fun h => ⌊Real.exp (g*h/(1+ε))⌋₊
  have hy : Tendsto (fun h : ℕ => g*h/(1+ε)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop g0).atTop_div_const (by linarith)
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp hy)
  refine hN.frequently (((h ε e0).and_eventually ((hN.eventually (s.rel ε e0 (by linarith))).and
    ((eventually_ge_atTop 1).and (((tendsto_logn'.comp hN).eventually_ge_atTop (2/ε)).and
      (hN.eventually_ge_atTop 1))))).mono ?_)
  rintro k ⟨q,p,k1,l,j⟩
  have l : 2/ε ≤ Real.log (N k) := l
  have k0 : (0:ℝ) < k := by exact_mod_cast k1
  have E := Real.exp_pos (g*k/(1+ε))
  have j : (1:ℝ) ≤ N k := by exact_mod_cast j
  have n1 : (N k:ℝ) ≤ Real.exp (g*k/(1+ε)) := Nat.floor_le E.le
  have n2 : Real.exp (g*k/(1+ε)-1) ≤ N k := by
    have a := (Nat.lt_floor_add_one (Real.exp (g*k/(1+ε)))).le
    have b := Real.add_one_le_exp (1:ℝ)
    have a : Real.exp (g*k/(1+ε)) ≤ N k+1 := a
    rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have m1 : Real.log (N k) ≤ g*k/(1+ε) := (Real.log_le_iff_le_exp (by linarith)).2 n1
  have m2 : g*k/(1+ε)-1 ≤ Real.log (N k) := (Real.le_log_iff_exp_le (by linarith)).2 n2
  have l0 : 0 < Real.log (N k) := lt_of_lt_of_le (by positivity) l
  rw [le_div_iff₀ (by linarith)] at m1
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith)] at m2
  rw [div_le_iff₀ e0] at l
  have f : ⌈(1+ε)*Real.log (N k)/g⌉₊ ≤ k := Nat.ceil_le.2 (by rw [div_le_iff₀ g0]; linarith)
  rw [div_lt_iff₀ k0] at q
  rw [div_lt_iff₀ l0]
  have B : b (N k) ≤ a k := p.2.trans (s.mono f)
  have c' : (k:ℝ) ≤ (1+2*ε)*Real.log (N k)/g := by
    rw [le_div_iff₀ g0]; nlinarith
  calc b (N k) < (A+ε)*k := B.trans_lt q
    _ ≤ (A+ε)*((1+2*ε)*Real.log (N k)/g) := mul_le_mul_of_nonneg_left c' (by linarith)
    _ = (A+ε)*(1+2*ε)/g*Real.log (N k) := by ring
    _ ≤ (A/g+e)*Real.log (N k) := by
      refine mul_le_mul_of_nonneg_right ?_ l0.le
      rw [div_le_iff₀ g0,add_mul (A/g),div_mul_cancel₀ _ g0.ne']
      nlinarith

theorem Scale.sup (s : Scale a b g) (hA : 0 ≤ A) (h : LS (fun n => a n/n) A) : LS (fun n => b n/Real.log n) (A/g) :=
  ⟨fun _ => s.up hA h.1,fun _ => s.low_often hA h.2⟩
theorem Scale.inf (s : Scale a b g) (hA : 0 ≤ A) (h : LI (fun n => a n/n) A) : LI (fun n => b n/Real.log n) (A/g) :=
  ⟨fun _ => s.low hA h.1,fun _ => s.up_often hA h.2⟩

end Kol.Dk
#print axioms Kol.Dk.Scale.sup
#print axioms Kol.Dk.Scale.inf
