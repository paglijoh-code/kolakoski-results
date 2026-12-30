import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-! Weighted square means and a discrete Hardy inequality, for structure/mean-square-gaps and
entropy/window-entropy, (4.2). -/
namespace Kol.Tr
open Finset
variable {ι κ : Type*}

/-- The root of the weighted sum of squares. -/
noncomputable def nm (s : Finset ι) (w f : ι → ℝ) : ℝ := √(∑ i ∈ s, w i*f i^2)

variable {s : Finset ι} {w f g : ι → ℝ}

lemma nm_nonneg : 0 ≤ nm s w f := Real.sqrt_nonneg _

lemma nm_sq (hw : ∀ i ∈ s, 0 ≤ w i) : nm s w f^2 = ∑ i ∈ s, w i*f i^2 :=
  Real.sq_sqrt (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))

lemma nm_cs (hw : ∀ i ∈ s, 0 ≤ w i) : ∑ i ∈ s, w i*(f i*g i) ≤ nm s w f*nm s w g := by
  have := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(w i)*f i) fun i => √(w i)*g i
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (this.trans (le_of_eq ?_))
  · rw [mul_mul_mul_comm,Real.mul_self_sqrt (hw i hi)]
  · unfold nm
    congr 2 <;> exact sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hw i hi)]

lemma nm_add (hw : ∀ i ∈ s, 0 ≤ w i) : nm s w (fun i => f i+g i) ≤ nm s w f+nm s w g := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg nm_nonneg nm_nonneg,?_⟩
  have := nm_cs (f := f) (g := g) hw
  rw [add_sq,nm_sq hw,nm_sq hw]
  have e : ∑ i ∈ s, w i*(f i+g i)^2 = ∑ i ∈ s, w i*f i^2+2*∑ i ∈ s, w i*(f i*g i)+
      ∑ i ∈ s, w i*g i^2 := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]; linarith

lemma nm_mono (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, |f i| ≤ |g i|) : nm s w f ≤ nm s w g :=
  Real.sqrt_le_sqrt (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (sq_le_sq.2 (h i hi)) (hw i hi))

lemma nm_const {c : ℝ} (hc : 0 ≤ c) : nm s w (fun i => c*f i) = c*nm s w f := by
  unfold nm
  rw [← Real.sqrt_sq hc,← Real.sqrt_mul (sq_nonneg _),mul_sum,Real.sqrt_sq hc]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)

lemma nm_sum (hw : ∀ i ∈ s, 0 ≤ w i) (t : Finset κ) (f : κ → ι → ℝ) :
    nm s w (fun i => ∑ j ∈ t, f j i) ≤ ∑ j ∈ t, nm s w (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [nm]
  | insert a t ha ih =>
    simp only [sum_insert ha]
    exact (nm_add hw).trans (by linarith)

/-- A square mean bounds the mean. -/
lemma mean_sqrt (hw : ∀ i ∈ s, 0 ≤ w i) (one : ∑ i ∈ s, w i = 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, w i*√(f i) ≤ √(∑ i ∈ s, w i*f i) := by
  have := nm_cs (f := fun i => √(f i)) (g := fun _ => 1) hw
  simp only [mul_one] at this
  refine this.trans (le_of_eq ?_)
  unfold nm
  rw [show ∑ i ∈ s, w i*(1:ℝ)^2 = 1 by simpa using one,Real.sqrt_one,mul_one]
  exact congrArg _ (sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hf i hi)])

/-- The two pairs of weights that are used: p r stands for (1+r)^(s−2) and e h for h^(2s−3). -/
structure Wts (p e : ℕ → ℝ) : Prop where
  pos : ∀ r, 0 < p r
  one : ∀ r, p r ≤ 1
  sum : ∀ a, ∑ r ∈ range (a+1), p r ≤ 2*((1+a)*p a)
  nn : ∀ h, 0 ≤ e h
  mix : ∀ r h, e h ≤ (1+(r+h:ℕ))*p (r+h)*p r

/-- The case s = 2. -/
lemma wts_two : Wts (fun _ => 1) fun h => h where
  pos _ := one_pos
  one _ := le_rfl
  sum a := by simp; linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]
  nn _ := Nat.cast_nonneg _
  mix r h := by push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]

/-- The case s = 3/2. -/
lemma wts_half : Wts (fun r => 1/√(1+r)) fun _ => 1 where
  pos r := by positivity
  one r := by
    rw [div_le_one (by positivity),Real.one_le_sqrt]
    linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  sum a := by
    have e (b : ℕ) : (1+(b:ℝ))*(1/√(1+b)) = √(1+b) := by
      rw [mul_one_div,Real.div_sqrt]
    rw [e]
    induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ]
      have x0 : (0:ℝ) ≤ 1+a := by positivity
      have y0 : (0:ℝ) < √(1+(a+1:ℕ)) := by positivity
      have hx := Real.sq_sqrt x0
      have hy := Real.sq_sqrt (show (0:ℝ) ≤ 1+(a+1:ℕ) by positivity)
      have : 1/√(1+(a+1:ℕ)) ≤ 2*√(1+(a+1:ℕ))-2*√(1+a) := by
        rw [div_le_iff₀ y0]
        push_cast at hy ⊢
        nlinarith [sq_nonneg (√(1+((a:ℝ)+1))-√(1+a))]
      linarith
  nn _ := zero_le_one
  mix r h := by
    have a0 : (0:ℝ) < √(1+(r+h:ℕ)) := by positivity
    rw [mul_one_div (1+((r+h:ℕ):ℝ)),Real.div_sqrt,mul_one_div,le_div_iff₀ (by positivity),one_mul]
    exact Real.sqrt_le_sqrt (by push_cast; linarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)])

variable {p e γ : ℕ → ℝ} {N D H : ℕ}

/-- **window-entropy, (4.2)**, for a finite sequence. -/
theorem hardy (W : Wts p e) (g0 : ∀ a, 0 ≤ γ a) (N : ℕ) :
    ∑ r ∈ range N, p r*(∑ a ∈ Ico r N, γ a)^2 ≤ 16*∑ a ∈ range N, (1+a)^2*p a*γ a^2 := by
  let T : ℕ → ℝ := fun r => ∑ a ∈ Ico r N, γ a
  have T0 (r : ℕ) : 0 ≤ T r := sum_nonneg fun a _ => g0 a
  have sq : ∀ m r, r+m = N → T r^2 ≤ 2*∑ a ∈ Ico r N, γ a*T a := by
    intro m
    induction m with
    | zero => intro r h; obtain rfl : r = N := by omega
              simp [T]
    | succ m ih =>
      intro r h
      have i := ih (r+1) (by omega)
      have t : T r = γ r+T (r+1) := sum_eq_sum_Ico_succ_bot (by omega) _
      rw [sum_eq_sum_Ico_succ_bot (by omega)]
      have := g0 r
      have := T0 (r+1)
      nlinarith [sq_nonneg (γ r)]
  have Y : ∑ r ∈ range N, p r*T r^2 ≤ 4*∑ a ∈ range N, p a*((1+a)*γ a*T a) := by
    calc _ ≤ ∑ r ∈ range N, p r*(2*∑ a ∈ Ico r N, γ a*T a) := sum_le_sum fun r hr =>
          mul_le_mul_of_nonneg_left (sq (N-r) r (by have := mem_range.1 hr; omega)) (W.pos r).le
      _ = ∑ r ∈ range N, ∑ a ∈ range N, if r ≤ a then p r*(2*(γ a*T a)) else 0 := by
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum,mul_sum,← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext a; simp only [mem_Ico,mem_filter,mem_range]; omega
      _ = ∑ a ∈ range N, (∑ r ∈ range (a+1), p r)*(2*(γ a*T a)) := by
          rw [sum_comm]
          refine sum_congr rfl fun a ha => ?_
          rw [← sum_filter,sum_mul]
          refine sum_congr ?_ fun _ _ => rfl
          have := mem_range.1 ha
          ext r; simp only [mem_filter,mem_range]; omega
      _ ≤ ∑ a ∈ range N, 2*((1+a)*p a)*(2*(γ a*T a)) := sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (W.sum a) (by have := mul_nonneg (g0 a) (T0 a); linarith)
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  have pn : ∀ i ∈ range N, 0 ≤ p i := fun i _ => (W.pos i).le
  have c := nm_cs (s := range N) (w := p) (f := fun a => (1+a)*γ a) (g := T) pn
  have x := nm_sq (s := range N) (w := p) (f := fun a => (1+a)*γ a) pn
  have y := nm_sq (s := range N) (w := p) (f := T) pn
  change ∑ r ∈ range N, p r*T r^2 ≤ _
  have e : ∑ a ∈ range N, (1+(a:ℝ))^2*p a*γ a^2 = nm (range N) p (fun a => (1+a)*γ a)^2 := by
    rw [x]; exact sum_congr rfl fun a _ => by ring
  rw [← y] at Y ⊢
  rw [e]
  have a0 : 0 ≤ nm (range N) p fun a => (1+a)*γ a := nm_nonneg
  have b0 : 0 ≤ nm (range N) p T := nm_nonneg
  generalize nm (range N) p (fun a => (1+a)*γ a) = u at *
  generalize nm (range N) p T = v at *
  have : v^2 ≤ 4*(u*v) := by linarith
  have : v ≤ 4*u := by
    rcases b0.eq_or_lt with z | z
    · rw [← z]; linarith
    · nlinarith
  nlinarith

/-- Sums over pairs with a fixed sum of the entries. -/
lemma diag {φ : ℕ → ℝ} (h0 : ∀ a, 0 ≤ φ a) (w D H : ℕ) :
    ∑ r ∈ range w, ∑ h ∈ Ico D H, φ (r+h) ≤ ∑ a ∈ Ico D (w+H), (1+a)*φ a := by
  rw [sum_comm]
  calc _ ≤ ∑ h ∈ Ico D H, ∑ a ∈ Ico D (w+H), if h ≤ a then φ a else 0 := by
        refine sum_le_sum fun h hh => ?_
        have hh := mem_Ico.1 hh
        rw [← sum_filter]
        have : ∑ r ∈ range w, φ (r+h) = ∑ a ∈ (range w).image (· + h), φ a :=
          (sum_image fun a _ b _ e => by omega).symm
        rw [this]
        refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => h0 a
        obtain ⟨r,hr,rfl⟩ := mem_image.1 ha
        have := mem_range.1 hr
        simp only [mem_filter,mem_Ico]; omega
    _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun a _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (h0 a)
        have : ((Ico D H).filter fun h => h ≤ a).card ≤ (range (a+1)).card := card_le_card fun h hh => by
          have := (mem_filter.1 hh).2
          exact mem_range.2 (by omega)
        rw [card_range] at this
        have : (((Ico D H).filter fun h => h ≤ a).card:ℝ) ≤ (a+1:ℕ) := by exact_mod_cast this
        push_cast at this; linarith

/-- The two double sums in the proof of window-entropy, Lemma 5. -/
theorem pairs (W : Wts p e) (g0 : ∀ a, 0 ≤ γ a) {G Q : ℝ} (w D H N : ℕ) (hN : w ≤ N)
    (hG : ∑ a ∈ range N, (1+a)^2*p a*γ a^2 ≤ G)
    (hQ : ∑ a ∈ Ico D (w+H), (1+a)^2*p a*γ a^2 ≤ Q) :
    ∑ r ∈ range w, ∑ h ∈ Ico D H, e h*γ (r+h)^2 ≤ Q ∧
    ∑ r ∈ range w, (∑ a ∈ Ico r N, γ a)*√(∑ h ∈ Ico D H, e h*γ (r+h)^2) ≤ 4*√G*√Q := by
  let φ : ℕ → ℝ := fun a => (1+a)*p a*γ a^2
  have h0 (a : ℕ) : 0 ≤ φ a := by have := (W.pos a).le; positivity
  have d := (diag h0 w D H).trans (le_of_eq_of_le (sum_congr rfl fun a _ => by simp only [φ]; ring) hQ)
  have t (r h : ℕ) : e h*γ (r+h)^2 ≤ p r*φ (r+h) := by
    refine (mul_le_mul_of_nonneg_right (W.mix r h) (sq_nonneg _)).trans (le_of_eq ?_)
    simp only [φ]; ring
  constructor
  · refine le_trans (sum_le_sum fun r _ => sum_le_sum fun h _ => ?_) d
    exact (t r h).trans (mul_le_of_le_one_left (h0 _) (W.one r))
  · let B : ℕ → ℝ := fun r => √(∑ h ∈ Ico D H, e h*γ (r+h)^2)
    have pn : ∀ i ∈ range w, 0 ≤ p i := fun i _ => (W.pos i).le
    have B2 (r : ℕ) : B r^2 ≤ p r*∑ h ∈ Ico D H, φ (r+h) := by
      rw [Real.sq_sqrt (sum_nonneg fun h _ => mul_nonneg (W.nn h) (sq_nonneg _)),mul_sum]
      exact sum_le_sum fun h _ => t r h
    have c := nm_cs (s := range w) (w := p) (f := fun r => ∑ a ∈ Ico r N, γ a) (g := fun r => B r/p r) pn
    have x : nm (range w) p (fun r => ∑ a ∈ Ico r N, γ a) ≤ 4*√G := by
      refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
      refine le_trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hN) fun r _ _ =>
        mul_nonneg (W.pos r).le (sq_nonneg _)) ((hardy W g0 N).trans ?_)
      have G0 : 0 ≤ G := le_trans (sum_nonneg fun a _ => by have := (W.pos a).le; positivity) hG
      rw [mul_pow,Real.sq_sqrt G0]; linarith
    have y : nm (range w) p (fun r => B r/p r) ≤ √Q := by
      refine Real.sqrt_le_sqrt (le_trans (sum_le_sum fun r _ => ?_) d)
      have := W.pos r
      rw [show p r*(B r/p r)^2 = B r^2/p r by field_simp,div_le_iff₀ this,mul_comm]
      exact B2 r
    refine le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) (c.trans (mul_le_mul x y nm_nonneg (by positivity)))
    have := (W.pos r).ne'
    change _*B r = _
    field_simp

end Kol.Tr
