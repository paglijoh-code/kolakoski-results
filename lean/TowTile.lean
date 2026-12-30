import TowOne
import SrFlow
import EbPlace
import EbLaw
import KcShare
import MhThm

/-! # One ray of the Kolakoski recursion: the tiles around a site

`results/measures/one-ray`, Steps 1 and 4 of the proof of Theorem 2. `kz h x` is the type of the tile `T_h` around
site 0: its letter `a_h` and its phases. -/

namespace Kol.Tow
open Kol.TT Kol.TZ Kol.FG Kol.FL Filter Topology MeasureTheory
variable {x : ℤ → Bool} {ξ : Law}

/-- A letter 2 in the row `n` of the tile of height `m+d` is a tile of height `m` inside it, and its ray is the
column of that letter. -/
lemma sub_site (m d : ℕ) (hx : x ∈ Xs) {ts u v : List Bool} (hk : kz (m + d) x = true :: ts)
    (hw : W true (ts.take d) = u ++ true :: v) :
    ∃ z, (tl (m + d) x ≤ z ∧ z < th (m + d) x) ∧ kz m (zsh z x) = true :: Bf u (ts.drop d) := by
  obtain ⟨hy, k0, t0, q0⟩ := Eb.to_start (m + d) hx
  set a := tl (m + d) x with ha
  set y := zsh a x with hyd
  have s := Es.kz_split m d hy t0
  rw [k0, hk] at s
  have l1 : (kz d (DD^[m] y)).length = d + 1 := length_kz _ _
  have e1 : kz d (DD^[m] y) = true :: ts.take d := by
    have := congrArg (List.take (d + 1)) s
    rw [List.take_left' l1] at this; rw [← this]; rfl
  have e2 : ps m y = ts.drop d := by
    have := congrArg (List.drop (d + 1)) s
    rw [List.drop_left' l1] at this; rw [← this]; rfl
  have hY := Es.it_Xs' m hy
  have t1 := Es.tl_top m d hy t0
  have w := wd_tile d hY
  rw [t1, sub_zero, e1] at w
  set n := (th d (DD^[m] y)).toNat with hn
  have w' : wd (DD^[m] y) 0 n = u ++ true :: v := w.trans hw
  have hl : u.length < n := by
    have := congrArg List.length w'
    rw [length_wd, List.length_append, List.length_cons] at this; omega
  have g1 : DD^[m] y u.length = true := by
    rw [← Es.wd_get (DD^[m] y) hl, w', List.getD_append_right _ _ _ _ le_rfl]; simp
  have g2 : wd (DD^[m] y) 0 u.length = u := by
    rw [← Es.wd_take (DD^[m] y) hl.le, w']; exact List.take_left' rfl
  have mo := Dk.En_mono m hy
  have c := Eb.cell_kz (n := m) (i := u.length) hy (Eb.En_self hy _)
  set s := Dk.En m y (u.length : ℕ)
  refine ⟨s + a, ?_, ?_⟩
  · have b0 : (0 : ℤ) ≤ s := by
      have h0 : Dk.En m y 0 = 0 := by
        have := Sr.En_comp m d y 0
        rw [Dk.En_zero, Dk.En_zero, t0, t1] at this; exact this.symm
      rw [← h0]; exact mo.monotone (by omega)
    have b1 : s < th (m + d) y := by
      have h1 : Dk.En m y (n : ℤ) = th (m + d) y := by
        have := Sr.En_comp m d y 1
        rw [Dk.En_one, Dk.En_one] at this
        rw [this, show (n : ℤ) = th d (DD^[m] y) by omega]
      rw [← h1]; exact mo (by exact_mod_cast hl)
    have := (tile_zsh (m + d) hx q0).2
    rw [← hyd] at this
    omega
  · have : zsh (s + a) x = zsh s y := by rw [hyd, zsh_zsh]
    rw [this, c, g1, Eb.cl, g2, Kc.g_eq, e2]

lemma avg_scale {m : ℕ} {φ ψ : (ℤ → Bool) → ℝ} {c : ℝ}
    (h : ∀ z, tl m x ≤ z → z < th m x → φ (zsh z x) = c * ψ (zsh z x)) : tileAvg m φ x = c * tileAvg m ψ x := by
  rw [tileAvg, tileAvg, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun z hz => h z (Finset.mem_Ico.1 hz).1 (Finset.mem_Ico.1 hz).2

/-- k_h = #{1 ≤ j ≤ h : a_j = 2}. -/
def kk (h : ℕ) (x : ℤ → Bool) : ℕ := ((Finset.range h).filter fun j => DD^[j + 1] x 0 = true).card

lemma kk_succ (h : ℕ) (x : ℤ → Bool) : kk (h + 1) x = kk h x + if DD^[h + 1] x 0 = true then 1 else 0 := by
  rw [kk, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem fun h' => absurd (Finset.mem_range.1 (Finset.mem_filter.1 h').1) (lt_irrefl _)]; rfl
  · rfl

/-- The masses 2^{−k_h} of the sites of one tile sum to 1. -/
lemma avg_mass (h : ℕ) : ∀ x ∈ Xs, tileAvg h (fun y => (1 / 2 : ℝ) ^ kk h y) x = 1 / ln h x := by
  induction h with
  | zero =>
    intro x hx
    rw [Sr.avg_const 0 hx (c := 1) fun z _ _ => by rw [kk, Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero]]
    have : ln 0 x = 1 := by simp [ln, tl, th]
    rw [this, div_one]
  | succ m ih =>
    intro x hx
    have root : ∀ y ∈ Xs, ∀ z, tl (m + 1) y ≤ z → z < th (m + 1) y → DD^[m + 1] (zsh z y) 0 = DD^[m + 1] y 0 :=
      fun y hy z a b => (List.cons.inj (Sr.kz_const (m + 1) y hy z a b)).1
    have scale : ∀ y ∈ Xs, tileAvg m (fun y => (1 / 2 : ℝ) ^ kk (m + 1) y) y =
        (if DD^[m + 1] y 0 = true then 1 / 2 else 1) * tileAvg m (fun y => (1 / 2 : ℝ) ^ kk m y) y := fun y hy => by
      refine avg_scale fun z a b => ?_
      have := tile_mono m hy
      rw [kk_succ, root y hy z (by omega) (by omega), pow_add, mul_comm]
      split_ifs <;> simp
    obtain ⟨X0, X1, t0, p, q, r⟩ := Sr.places m hx
    have tx := tl_nonpos_th_pos (m + 1) hx
    have r0 : DD^[m + 1] (Sr.s0 m x) 0 = DD^[m + 1] x 0 := root x hx _ le_rfl (by omega)
    have l := ln_pos (m + 1) hx
    by_cases w : Sr.Two m x
    · have hr := (Sr.two_iff m hx).1 w
      have r1 : DD^[m + 1] (Sr.s1 m x) 0 = DD^[m + 1] (Sr.s0 m x) 0 := by
        have t := (tile_zsh (m + 1) hx (z := tl (m + 1) x) ⟨le_rfl, by omega⟩)
        have w' : th m (Sr.s0 m x) < th (m + 1) x - tl (m + 1) x := w
        exact root _ X0 _ (by unfold Sr.s0 at *; omega) (by unfold Sr.s0 at *; omega)
      obtain ⟨e, -, -, e2⟩ := Sr.split_two m hx w (fun y => (1 / 2 : ℝ) ^ kk (m + 1) y)
      have l0 := ln_pos m X0
      have l1 := ln_pos m X1
      rw [e, scale _ X0, scale _ X1, ih _ X0, ih _ X1, e2, r1, r0, hr, Sr.lam]
      field_simp; norm_num
    · have hr : ¬ DD^[m + 1] x 0 = true := fun h => w ((Sr.two_iff m hx).2 h)
      obtain ⟨a, b⟩ := Sr.split_one m hx w
      rw [Sr.tileAvg_one m hx w, scale x hx, ih x hx]
      unfold ln
      simp [hr, a, b]

lemma avg_start (h : ℕ) (hx : x ∈ Xs) :
    tileAvg h ({y | tl h y = 0}.indicator fun _ => (1 : ℝ)) x = 1 / ln h x := by
  have t := tl_nonpos_th_pos h hx
  rw [tileAvg]
  congr 1
  rw [Finset.sum_eq_single_of_mem (tl h x) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)]
  · rw [Set.indicator_of_mem]
    change tl h (zsh _ x) = 0
    rw [(tile_zsh h hx ⟨le_rfl, by omega⟩).1, sub_self]
  · intro z hz hn
    rw [Set.indicator_of_notMem]
    change ¬ tl h (zsh _ x) = 0
    rw [(tile_zsh h hx (Finset.mem_Ico.1 hz)).1]; omega

lemma measurable_kz (n : ℕ) {α : Type*} [MeasurableSpace α] (F : List Bool → α) : Measurable fun x => F (kz n x) := by
  intro S _
  exact measurableSet_kz n (F ⁻¹' S)

lemma measurable_kk (h : ℕ) : Measurable (kk h) := by
  induction h with
  | zero => exact measurable_const
  | succ h ih =>
    have : kk (h + 1) = fun x => kk h x + (fun y : List Bool => if y.headD false = true then 1 else 0) (kz (h + 1) x) := by
      funext x; exact kk_succ h x
    rw [this]; exact ih.add (measurable_kz (h + 1) fun y : List Bool => if y.headD false = true then 1 else 0)

/-- Sites with few letters 2 above them are rare. -/
lemma int_mass (hξ : ξ ∈ MX) (h : ℕ) : ∫ x, (1 / 2 : ℝ) ^ kk h x ∂ξ ≤ 2 * (3 / 4) ^ h := by
  have := MX.prob hξ
  have m0 : MeasurableSet {y : ℤ → Bool | tl h y = 0} := measurable_tl h (measurableSet_singleton 0)
  have a := Sr.avg_mean hξ h (φ := fun x => (1 / 2 : ℝ) ^ kk h x)
    ((measurable_of_countable fun n : ℕ => (1 / 2 : ℝ) ^ n).comp (measurable_kk h)) (C := 1) fun x _ => by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have b := Sr.avg_mean hξ h (φ := {y | tl h y = 0}.indicator fun _ => (1 : ℝ)) (measurable_const.indicator m0) (C := 1)
    fun x _ => by
      by_cases hx : x ∈ {y : ℤ → Bool | tl h y = 0}
      · rw [Set.indicator_of_mem hx, abs_one]
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact zero_le_one
  rw [← a, integral_congr_ae ((ae_Xs hξ).mono fun x hx => (avg_mass h x hx).trans (avg_start h hx).symm), b,
    integral_indicator_const _ m0, smul_eq_mul, mul_one]
  refine (measureReal_mono (h := fun x hx => ?_) (s₂ := Mh.Bad h 1)).trans ((Mh.bad_le hξ h 1).trans (by simp))
  left
  rw [show tl h x = 0 from hx]; norm_num

/-- **Step 4**, the letters 2 above a site have positive density. -/
theorem many_twos (hξ : ξ ∈ MX) : ∀ᵐ x ∂ξ, ∃ C : ℕ, ∀ h, h ≤ 4 * kk h x + C := by
  have := MX.prob hξ
  have mf (h : ℕ) : Measurable fun x => (6 / 5 : ℝ) ^ h * (1 / 2 : ℝ) ^ kk h x :=
    ((measurable_of_countable fun n : ℕ => (6 / 5 : ℝ) ^ h * (1 / 2 : ℝ) ^ n).comp (measurable_kk h))
  have fin : ∑' h, ∫⁻ x, ENNReal.ofReal ((6 / 5 : ℝ) ^ h * (1 / 2 : ℝ) ^ kk h x) ∂ξ ≠ ⊤ := by
    have s : Summable fun h : ℕ => 2 * (9 / 10 : ℝ) ^ h :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    refine ne_top_of_le_ne_top s.tsum_ofReal_ne_top (tsum_le_tsum fun h => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul]
      calc _ ≤ (6 / 5 : ℝ) ^ h * (2 * (3 / 4) ^ h) := mul_le_mul_of_nonneg_left (int_mass hξ h) (by positivity)
        _ = _ := by rw [mul_left_comm, ← mul_pow]; norm_num
    · refine Integrable.of_bound (mf h).aestronglyMeasurable ((6 / 5 : ℝ) ^ h) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    · exact Eventually.of_forall fun x => by positivity
  rw [← lintegral_tsum fun h => (mf h).ennreal_ofReal.aemeasurable] at fin
  filter_upwards [ae_lt_top (Measurable.tsum fun h => (mf h).ennreal_ofReal) fin] with x hx
  have t := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  obtain ⟨N, hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (show (0 : ENNReal) < 1 from one_pos)))
  refine ⟨N + 4, fun h => ?_⟩
  rcases le_total h N with g | g
  · omega
  have a := hN h g
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos, one_div, inv_pow, ← div_eq_mul_inv,
    div_lt_one (by positivity)] at a
  by_contra hc
  have b : (2 : ℝ) ^ kk h x ≤ (6 / 5) ^ h := calc
    _ ≤ ((6 / 5 : ℝ) ^ 4) ^ kk h x := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (6 / 5) ^ (4 * kk h x) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- Every site lies deep inside its tiles, in the end. -/
theorem ae_deep (hξ : ξ ∈ MX) : ∀ᵐ x ∂ξ, ∀ r : ℕ, ∀ᶠ h in atTop, tl h x ≤ -(r : ℤ) ∧ (r : ℤ) < th h x := by
  have := MX.prob hξ
  rw [ae_all_iff]; intro r
  have s : Summable fun h : ℕ => 2 * (r : ℝ) * (3 / 4) ^ h :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have f : ∑' h, ξ (Mh.Bad h r) ≠ ⊤ := by
    refine ne_top_of_le_ne_top s.tsum_ofReal_ne_top (tsum_le_tsum fun h => ?_)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (Mh.bad_le hξ h r)
  filter_upwards [ae_eventually_notMem f] with x hx
  filter_upwards [hx] with h hh
  have hh : ¬ (-(r : ℤ) < tl h x ∨ th h x ≤ r) := hh
  omega

/-- **Step 4**, summation by parts: a nonincreasing series that diverges still diverges over a set of positive lower
density. -/
theorem parts {r : ℕ → ℝ} (ha : Antitone r) (h0 : ∀ n, 0 ≤ r n) (hr : ¬ Summable r) {S : ℕ → Prop} [DecidablePred S]
    {C : ℕ} (hS : ∀ n, n ≤ 4 * ((Finset.range n).filter S).card + C) : ¬ Summable fun n => if S n then r n else 0 := by
  intro hs
  have key : ∀ n, ((4 : ℝ) * ((Finset.range n).filter S).card - n + C) * r n - C * r 0 ≤
      4 * ∑ i ∈ Finset.range n, (if S i then r i else 0) - ∑ i ∈ Finset.range n, r i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have c : (((Finset.range (n + 1)).filter S).card : ℝ) = ((Finset.range n).filter S).card + if S n then 1 else 0 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs
        · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; rfl
        · simp
      have p : (0 : ℝ) ≤ 4 * ((Finset.range (n + 1)).filter S).card - ((n + 1 : ℕ) : ℝ) + C := by
        have : ((n + 1 : ℕ) : ℝ) ≤ 4 * ((Finset.range (n + 1)).filter S).card + C := by exact_mod_cast hS (n + 1)
        linarith
      have q := mul_le_mul_of_nonneg_left (ha (Nat.le_succ n)) p
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [c] at q ⊢
      push_cast at q ⊢
      split_ifs at q ⊢ <;> nlinarith
  refine hr (summable_of_sum_range_le (c := 4 * (∑' n, if S n then r n else 0) + C * r 0) h0 fun n => ?_)
  have p : (0 : ℝ) ≤ ((4 : ℝ) * ((Finset.range n).filter S).card - n + C) * r n := by
    refine mul_nonneg ?_ (h0 n)
    have : (n : ℝ) ≤ 4 * ((Finset.range n).filter S).card + C := by exact_mod_cast hS n
    linarith
  have := hs.sum_le_tsum (Finset.range n) fun i _ => by split_ifs; exacts [h0 i, le_rfl]
  linarith [key n]

/-- (4): m_n/M_n is nonincreasing for n ≥ 1. -/
theorem four_ratio : Antitone fun n => (DZ.Ray.lm (n + 1) : ℝ) / DZ.Ray.lp (n + 1) := antitone_nat_of_succ_le fun n => by
  have a : (2 : ℝ) * DZ.Ray.lm (n + 1 + 1) ≤ 3 * DZ.Ray.lm (n + 1) := by exact_mod_cast DZ.Ray.three_lm (n := n + 1) (by omega)
  have b : (3 : ℝ) * DZ.Ray.lp (n + 1) ≤ 2 * DZ.Ray.lp (n + 1 + 1) := by exact_mod_cast DZ.Ray.three_lp (n := n + 1) (by omega)
  have p : (0 : ℝ) < DZ.Ray.lp (n + 1) := by exact_mod_cast DZ.Ray.one_le_lp (n + 1)
  have p' : (0 : ℝ) < DZ.Ray.lp (n + 1 + 1) := by exact_mod_cast DZ.Ray.one_le_lp (n + 1 + 1)
  have q : (0 : ℝ) ≤ DZ.Ray.lm (n + 1) := by positivity
  rw [div_le_div_iff₀ p' p]
  nlinarith [mul_le_mul_of_nonneg_right a p.le, mul_le_mul_of_nonneg_left b q]

end Kol.Tow
