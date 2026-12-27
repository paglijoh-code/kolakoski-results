import KolakoskiCore.DZDisc

/-!
# dekking-zero-one §10.6: Proposition 10.1(b), fair colours

* `Sg n F`: the sum of `F` over the `2^n` colour lists of length `n`.
* `EX n F`: the expectation of `F` at the `n`-fold expansion of a fair letter by fair colours.
* `al n = E(l_n δ_n)`, `al_anti`, `al_bound` (10.4), `al_tendsto`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- The sum over all colour lists of length `n`. -/
def Sg : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => Sg n (fun ts => F (true :: ts)) + Sg n (fun ts => F (false :: ts))

lemma Sg_congr {n : ℕ} {F G : List Bool → ℝ} (h : ∀ ts : List Bool, ts.length = n → F ts = G ts) :
    Sg n F = Sg n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [Sg]
    rw [ih fun ts e => h (true :: ts) (by simp [e]), ih fun ts e => h (false :: ts) (by simp [e])]

lemma Sg_mono {n : ℕ} {F G : List Bool → ℝ} (h : ∀ ts : List Bool, ts.length = n → F ts ≤ G ts) :
    Sg n F ≤ Sg n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    exact add_le_add (ih fun ts e => h (true :: ts) (by simp [e]))
      (ih fun ts e => h (false :: ts) (by simp [e]))

lemma Sg_add (n : ℕ) (F G : List Bool → ℝ) : Sg n (fun ts => F ts + G ts) = Sg n F + Sg n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [Sg, ih]; ring

lemma Sg_mul (n : ℕ) (c : ℝ) (F : List Bool → ℝ) : Sg n (fun ts => c * F ts) = c * Sg n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [Sg, ih]; ring

lemma Sg_const (n : ℕ) (c : ℝ) : Sg n (fun _ => c) = 2 ^ n * c := by
  induction n with
  | zero => simp [Sg]
  | succ n ih => simp only [Sg, ih]; ring

/-- The colours at the next cut are again fair. -/
lemma Sg_Bf (n : ℕ) (w : List Bool) (F : List Bool → ℝ) : Sg n (fun ts => F (Bf w ts)) = Sg n F := by
  induction n generalizing w F with
  | zero => rfl
  | succ n ih =>
    simp only [Sg, Bf]
    rw [ih _ (fun ts => F ((true ^^ w.length.bodd) :: ts)),
      ih _ (fun ts => F ((false ^^ w.length.bodd) :: ts))]
    cases w.length.bodd <;> simp [add_comm]

lemma Sg_snoc (n : ℕ) (F : List Bool → ℝ) :
    Sg (n + 1) F = Sg n (fun ts => F (ts ++ [true]) + F (ts ++ [false])) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [Sg, ih, ih]; rfl

/-- The sum over the letter and the colours. -/
def ES (n : ℕ) (F : List Bool → ℝ) : ℝ := Sg n (fun ts => F (W true ts)) + Sg n (fun ts => F (W false ts))

/-- The expectation of `F(W_n)` for a fair source letter and fair colours. -/
noncomputable def EX (n : ℕ) (F : List Bool → ℝ) : ℝ := ES n F / 2 ^ (n + 1)

lemma ES_congr {n : ℕ} {F G : List Bool → ℝ}
    (h : ∀ c (ts : List Bool), ts.length = n → F (W c ts) = G (W c ts)) : ES n F = ES n G := by
  rw [ES, ES, Sg_congr fun ts e => h true ts e, Sg_congr fun ts e => h false ts e]

lemma ES_mono {n : ℕ} {F G : List Bool → ℝ}
    (h : ∀ c (ts : List Bool), ts.length = n → F (W c ts) ≤ G (W c ts)) : ES n F ≤ ES n G :=
  add_le_add (Sg_mono fun ts e => h true ts e) (Sg_mono fun ts e => h false ts e)

lemma ES_add (n : ℕ) (F G : List Bool → ℝ) : ES n (fun w => F w + G w) = ES n F + ES n G := by
  simp only [ES, Sg_add]; ring

lemma ES_mul (n : ℕ) (c : ℝ) (F : List Bool → ℝ) : ES n (fun w => c * F w) = c * ES n F := by
  simp only [ES, Sg_mul]; ring

lemma ES_const (n : ℕ) (c : ℝ) : ES n (fun _ => c) = 2 ^ (n + 1) * c := by
  simp only [ES, Sg_const]; ring

lemma ES_succ (n : ℕ) (F : List Bool → ℝ) :
    ES (n + 1) F = ES n (fun w => F (E true w) + F (E false w)) := by
  simp only [ES, Sg_snoc, W_snoc]

/-- Complementing the newest colour. -/
lemma ES_not (n : ℕ) (F : List Bool → ℝ) : ES n (fun w => F (w.map (!·))) = ES n F := by
  cases n with
  | zero => simp only [ES, Sg, W, Wf]; exact add_comm _ _
  | succ n =>
    rw [ES_succ, ES_succ]
    refine ES_congr fun c ts _ => ?_
    have h1 := E_not' true (W c ts)
    have h2 := E_not' false (W c ts)
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    rw [← h1, ← h2, add_comm]

lemma W_pos (c : Bool) (ts : List Bool) : 1 ≤ (W c ts).length := by
  induction ts using reverseRecOn with
  | nil => simp [W]
  | append_singleton ts t ih => rw [W_snoc]; exact ih.trans (length_E_le _ _).1

lemma ES_d (n : ℕ) : ES n (fun w => (d w : ℝ)) = 0 := by
  have h1 := ES_not n (fun w => (d w : ℝ))
  have h2 : ES n (fun w => (d (w.map (!·)) : ℝ)) = -1 * ES n (fun w => (d w : ℝ)) := by
    rw [← ES_mul]; exact ES_congr fun c ts _ => by rw [d_not]; push_cast; ring
  linarith

lemma lenE_real (b : Bool) (w : List Bool) : ((E b w).length : ℝ) = (3 * w.length + d w) / 2 := by
  have := two_len_E b w
  have h : (2 * ((E b w).length : ℝ)) = 3 * w.length + d w := by exact_mod_cast this
  linarith

/-- The mean length is `(3/2)^n`. -/
lemma ES_len (n : ℕ) : ES n (fun w => (w.length : ℝ)) = 2 * 3 ^ n := by
  induction n with
  | zero => simp [ES, Sg, W]; norm_num
  | succ n ih =>
    rw [ES_succ, ES_congr (G := fun w => 3 * (w.length : ℝ) + (d w : ℝ)) fun c ts _ => by
      simp only [lenE_real]; ring, ES_add, ES_mul, ih, ES_d]; ring

/-- `E|ω_{n+1}| ≤ (3/2) E|ω_n|`, unnormalised. -/
lemma ES_abs_succ (n : ℕ) : ES (n + 1) (fun w => |(d w : ℝ)|) ≤ 3 * ES n (fun w => |(d w : ℝ)|) := by
  have hd : ∀ u v : List Bool, (d (u ++ v) : ℝ) = d u + d v := fun u v => by
    simp only [d, count_append]; push_cast; ring
  have h2 : ∀ t, Sg n (fun ts => |(d (W true (t :: ts)) : ℝ)|) ≤
      2 * Sg n (fun ts => |(d (W t ts) : ℝ)|) := fun t => by
    have e : ∀ ts : List Bool, W true (t :: ts) = W t ts ++ W t (Bf [t] ts) := fun ts => by
      rw [W, W, W, ← Wf_append]; rfl
    calc _ ≤ Sg n (fun ts => |(d (W t ts) : ℝ)| + |(d (W t (Bf [t] ts)) : ℝ)|) :=
          Sg_mono fun ts _ => by rw [e, hd]; exact abs_add_le _ _
      _ = _ := by rw [Sg_add, Sg_Bf n [t] (fun ts => |(d (W t ts) : ℝ)|)]; ring
  have h1 : ∀ t, Sg n (fun ts => |(d (W false (t :: ts)) : ℝ)|) =
      Sg n (fun ts => |(d (W t ts) : ℝ)|) := fun t => rfl
  have a1 := h2 true
  have a2 := h2 false
  have a3 := h1 true
  have a4 := h1 false
  simp only [ES, Sg] at *
  linarith

/-- `(1+s) log(1+s) + (1-s) log(1-s) ≥ s²`. -/
lemma entropy_ineq {s : ℝ} (hs : |s| < 1) :
    s ^ 2 ≤ (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s) := by
  wlog h0 : 0 ≤ s generalizing s
  · have := this (s := -s) (by rwa [abs_neg]) (by linarith)
    rw [neg_sq, sub_neg_eq_add, ← sub_eq_add_neg] at this; linarith
  have h1 : s < 1 := (abs_lt.1 hs).2
  set f : ℝ → ℝ := fun s => (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s) - s ^ 2
  have hder : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (Real.log (1 + x) - Real.log (1 - x) - 2 * x) x := by
    intro x hx
    have a : (1 + x) ≠ 0 := by linarith [hx.1]
    have b : (1 - x) ≠ 0 := by linarith [hx.2]
    have d1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have d2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
    have := ((d1.mul (d1.log a)).add (d2.mul (d2.log b))).sub ((hasDerivAt_id x).pow 2)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
    rw [mul_div_cancel₀ _ a, mul_div_cancel₀ _ b]
    simp only [id]; push_cast; ring
  have hm : MonotoneOn f (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx := interior_subset hx
    rw [(hder x hx).deriv]
    have b : 0 < 1 - x := by linarith [hx.2]
    have := Real.le_log_one_add_of_nonneg (x := 2 * x / (1 - x)) (div_nonneg (by linarith [hx.1]) b.le)
    rw [show 1 + 2 * x / (1 - x) = (1 + x) / (1 - x) by field_simp; ring,
      Real.log_div (by linarith [hx.1]) b.ne',
      show 2 * (2 * x / (1 - x)) / (2 * x / (1 - x) + 2) = 2 * x by field_simp; ring] at this
    linarith
  have := hm ⟨le_rfl, one_pos⟩ ⟨h0, h1⟩ h0
  simp only [f] at this
  norm_num at this
  linarith

/-- `l_n log l_n`, summed. -/
noncomputable def Ent (n : ℕ) : ℝ :=
  ES n (fun w => (w.length : ℝ) / (3 / 2) ^ n * Real.log ((w.length : ℝ) / (3 / 2) ^ n))

/-- `l_n δ_n²`, summed. -/
noncomputable def Dsq (n : ℕ) : ℝ :=
  ES n (fun w => (w.length : ℝ) / (3 / 2) ^ n * (|(d w : ℝ)| / w.length) ^ 2)

lemma Ent_succ (n : ℕ) : 2 * Ent n + Dsq n / 9 ≤ Ent (n + 1) := by
  set F : List Bool → ℝ := fun w =>
    ((3 * w.length + d w) / 2 : ℝ) / (3 / 2) ^ (n + 1) *
      Real.log (((3 * w.length + d w) / 2 : ℝ) / (3 / 2) ^ (n + 1)) with hF
  have e1 : Ent (n + 1) = 2 * ES n F := by
    rw [Ent, ES_succ, ← ES_mul]
    exact ES_congr fun c ts _ => by simp only [lenE_real, hF]; ring
  have e2 : Ent (n + 1) = ES n (fun w => F w + F (w.map (!·))) := by
    rw [ES_add, ES_not, e1]; ring
  have e3 : 2 * Ent n + Dsq n / 9 = ES n (fun w =>
      2 * ((w.length : ℝ) / (3 / 2) ^ n * Real.log ((w.length : ℝ) / (3 / 2) ^ n)) +
      1 / 9 * ((w.length : ℝ) / (3 / 2) ^ n * (|(d w : ℝ)| / w.length) ^ 2)) := by
    rw [ES_add, ES_mul, ES_mul, Ent, Dsq]; ring
  rw [e2, e3]
  refine ES_mono fun c ts _ => ?_
  have hL : (0 : ℝ) < (W c ts).length := by exact_mod_cast W_pos c ts
  have hd : |(d (W c ts) : ℝ)| ≤ (W c ts).length := by exact_mod_cast abs_d_le (W c ts)
  set L : ℝ := ((W c ts).length : ℝ)
  set s : ℝ := d (W c ts) / (3 * L) with hs
  set l : ℝ := L / (3 / 2) ^ n with hl
  have hl0 : 0 < l := by positivity
  have hds : (d (W c ts) : ℝ) = 3 * L * s := by rw [hs]; field_simp
  have hs1 : |s| < 1 := by
    rw [hs, abs_div, abs_of_pos (by positivity : 0 < 3 * L), div_lt_one (by positivity)]; linarith
  have hs2 := abs_lt.1 hs1
  have f1 : ((3 * L + d (W c ts)) / 2 : ℝ) / (3 / 2) ^ (n + 1) = l * (1 + s) := by
    rw [hds, hl, pow_succ]; field_simp
  have f2 : ((3 * L + -d (W c ts)) / 2 : ℝ) / (3 / 2) ^ (n + 1) = l * (1 - s) := by
    rw [hds, hl, pow_succ]; field_simp; ring
  have f3 : (|(d (W c ts) : ℝ)| / L) ^ 2 = 9 * s ^ 2 := by
    rw [div_pow, sq_abs, hds]; field_simp; ring
  simp only [hF, length_map, d_not, Int.cast_neg]
  rw [f1, f2, f3, Real.log_mul hl0.ne' (by linarith), Real.log_mul hl0.ne' (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (entropy_ineq hs1) hl0.le]

/-- `α_n = E(l_n δ_n)`. -/
noncomputable def al (n : ℕ) : ℝ :=
  EX n (fun w => (w.length : ℝ) / (3 / 2) ^ n * (|(d w : ℝ)| / w.length))

lemma al_eq (n : ℕ) : al n = ES n (fun w => |(d w : ℝ)|) / (2 * 3 ^ n) := by
  rw [al, EX, ES_congr (G := fun w => ((3 / 2 : ℝ) ^ n)⁻¹ * |(d w : ℝ)|) fun c ts _ => by
    have : ((W c ts).length : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 (W_pos c ts)
    field_simp, ES_mul, div_pow, pow_succ]
  field_simp

lemma al_nonneg (n : ℕ) : 0 ≤ al n := by
  rw [al_eq]
  refine div_nonneg ?_ (by positivity)
  have := ES_mono (n := n) (F := fun _ => 0) (G := fun w => |(d w : ℝ)|) fun _ _ _ => abs_nonneg _
  rwa [ES_const, mul_zero] at this

/-- **Proposition 10.1(b), monotonicity.** -/
theorem al_anti : Antitone al := antitone_nat_of_succ_le fun n => by
  rw [al_eq, al_eq, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  nlinarith [ES_abs_succ n, show (0 : ℝ) < 3 ^ n by positivity]

lemma sum_Dsq (n : ℕ) : ∑ k ∈ Finset.range n, Dsq k / 2 ^ (k + 1) ≤ 18 * (Ent n / 2 ^ (n + 1)) := by
  induction n with
  | zero => simp [Ent, ES, Sg, W]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := Ent_succ n
    have h2 : (2 * Ent n + Dsq n / 9) / 2 ^ (n + 1 + 1) ≤ Ent (n + 1) / 2 ^ (n + 1 + 1) := by gcongr
    have h3 : (2 * Ent n + Dsq n / 9) / 2 ^ (n + 1 + 1) =
        Ent n / 2 ^ (n + 1) + (Dsq n / 2 ^ (n + 1)) / 18 := by
      rw [pow_succ 2 (n + 1)]; field_simp; ring
    linarith

lemma ES_l (n : ℕ) : ES n (fun w => (w.length : ℝ) / (3 / 2) ^ n) = 2 ^ (n + 1) := by
  rw [ES_congr (G := fun w => ((3 / 2 : ℝ) ^ n)⁻¹ * (w.length : ℝ)) fun c ts _ => by ring, ES_mul,
    ES_len, div_pow, pow_succ]
  field_simp

lemma Ent_le (n : ℕ) : Ent n / 2 ^ (n + 1) ≤ Real.log (lp n / (3 / 2) ^ n) := by
  rw [div_le_iff₀ (by positivity), ← ES_l n, ← ES_mul]
  refine ES_mono fun c ts e => ?_
  have hL : (0 : ℝ) < (W c ts).length := by exact_mod_cast W_pos c ts
  have h1 : ((W c ts).length : ℝ) ≤ lp n := by exact_mod_cast e ▸ W_le c ts
  rw [mul_comm]
  gcongr

lemma al_sq (n : ℕ) : al n ^ 2 ≤ Dsq n / 2 ^ (n + 1) := by
  have h : 0 ≤ ES n (fun w => (w.length : ℝ) / (3 / 2) ^ n * (|(d w : ℝ)| / w.length - al n) ^ 2) := by
    have := ES_mono (n := n) (F := fun _ => 0) (G := fun w =>
      (w.length : ℝ) / (3 / 2) ^ n * (|(d w : ℝ)| / w.length - al n) ^ 2) fun _ _ _ => by positivity
    rwa [ES_const, mul_zero] at this
  have e : ES n (fun w => (w.length : ℝ) / (3 / 2) ^ n * (|(d w : ℝ)| / w.length - al n) ^ 2) =
      Dsq n + (-(2 * al n) * (2 ^ (n + 1) * al n) + al n ^ 2 * 2 ^ (n + 1)) := by
    have h1 : 2 ^ (n + 1) * al n =
        ES n (fun w => (w.length : ℝ) / (3 / 2) ^ n * (|(d w : ℝ)| / w.length)) := by
      rw [al, EX, mul_comm, div_mul_cancel₀ _ (by positivity)]
    rw [h1, ← ES_l n, Dsq, ← ES_mul, ← ES_mul, ← ES_add, ← ES_add]
    exact ES_congr fun c ts _ => by ring
  rw [e] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **(10.4).** -/
theorem al_bound {n : ℕ} (hn : 1 ≤ n) :
    n * al (n - 1) ^ 2 ≤ 18 * Real.log (lp n / (3 / 2) ^ n) := by
  calc (n : ℝ) * al (n - 1) ^ 2 = ∑ _k ∈ Finset.range n, al (n - 1) ^ 2 := by simp
    _ ≤ ∑ k ∈ Finset.range n, Dsq k / 2 ^ (k + 1) := Finset.sum_le_sum fun k hk => by
        have := Finset.mem_range.1 hk
        exact (pow_le_pow_left₀ (al_nonneg _) (al_anti (by omega : k ≤ n - 1)) 2).trans (al_sq k)
    _ ≤ _ := sum_Dsq n
    _ ≤ _ := by linarith [Ent_le n]

/-- `λ₊ = 3/2` forces `α_n → 0`. -/
theorem al_tendsto (h : lamP = 3 / 2) : Tendsto al atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 18 * (Real.log ((lp n : ℝ) ^ (n : ℝ)⁻¹) - Real.log (3 / 2)))
      atTop (𝓝 0) := by
    have := ((tendsto_lp.log (by rw [h]; norm_num)).sub_const (Real.log (3 / 2))).const_mul 18
    rwa [h, sub_self, mul_zero] at this
  have h2 : Tendsto (fun n : ℕ => al (n - 1) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h3 := al_bound hn
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.log_div (lp_pos n).ne' (by positivity), Real.log_pow] at h3
    rw [Real.log_rpow (lp_pos n)]
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) h0
    field_simp
  have h3 : Tendsto (fun n : ℕ => al (n - 1)) atTop (𝓝 0) := by
    have := h2.sqrt
    simpa only [Real.sqrt_sq (al_nonneg _), Real.sqrt_zero] using this
  exact by
    simpa using (tendsto_add_atTop_iff_nat (f := fun n => al (n - 1)) 1).2 h3

end Ray
end DZ
end Kol
