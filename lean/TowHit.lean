import TowTile
import TowMart

/-! # One ray of the Kolakoski recursion: prescribed prefixes are hit

`results/measures/one-ray`, Step 3 of the proof of Theorem 2. -/

namespace Kol.Tow
open Kol.TT Kol.TZ Kol.FG Kol.FL Filter Topology MeasureTheory
open Kol.DZ (Wt Wt_congr Wt_eq_W)
open Kol.DZ.Ray (R exists_ray)
variable {x : ℤ → Bool} {ξ : Law} {p : List Bool}

/-- Row `n` of the triangle (2;v) contains a letter 2 whose ray begins with `p`. -/
def HasTwo (p : List Bool) (n : ℕ) (v : R) : Prop :=
  ∃ u w, Wt v n = u ++ true :: w ∧ Bf u (us n v p.length) = p

/-- **(Reach)**: for every ray and every finite string `p`, some row contains a letter 2 whose ray begins with `p`. -/
def Reach : Prop := ∀ (v : R) (p : List Bool), ∃ n, HasTwo p n v

lemma us_add (h : ℕ) (v : R) (a b : ℕ) : us h v (a + b) = us h v a ++ us (h + a) v b := by
  induction b with
  | zero => simp [us]
  | succ b ih => rw [← add_assoc, us, ih, us, List.append_assoc, add_assoc]

lemma pre_add (n r : ℕ) (v : R) : DZ.Ray.pre (n + r) v = DZ.Ray.pre n v ++ us n v r := by
  induction r with
  | zero => simp [us]
  | succ r ih => rw [← add_assoc, DZ.Ray.pre_succ, ih, us, List.append_assoc]

lemma HasTwo.congr {n : ℕ} {v w : R} (h : HasTwo p n v) (e : ∀ j < n + p.length, v j = w j) : HasTwo p n w := by
  obtain ⟨u, z, a, b⟩ := h
  exact ⟨u, z, (Wt_congr fun j hj => (e j (by omega)).symm).trans a, by rw [← us_congr e]; exact b⟩

lemma open_dep {n : ℕ} {A : Set R} (h : ∀ v w : R, (∀ j < n, v j = w j) → v ∈ A → w ∈ A) : IsOpen A := by
  rw [isOpen_iff_forall_mem_open]
  intro v hv
  refine ⟨⋂ j ∈ Finset.range n, (fun w : R => w j) ⁻¹' {v j}, fun w hw => h v w (fun j hj => ?_) hv, ?_, ?_⟩
  · exact (Set.mem_iInter₂.1 hw j (Finset.mem_range.2 hj)).symm
  · exact isOpen_biInter_finset fun j _ => (isOpen_discrete ({v j} : Set Bool)).preimage (continuous_apply j)
  · exact Set.mem_iInter₂.2 fun j _ => rfl

/-- Compactness: the row can be bounded for all rays at once. -/
lemma Reach.bound (hr : Reach) (p : List Bool) : ∃ D, ∀ v, ∃ n ≤ D, HasTwo p n v := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun n => {v : R | HasTwo p n v})
    (fun n => open_dep fun v w e h => HasTwo.congr h e) fun v _ => Set.mem_iUnion.2 (hr v p)
  refine ⟨t.sup id, fun v => ?_⟩
  obtain ⟨n, hn, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ v))
  exact ⟨n, Finset.le_sup (f := id) hn, h⟩

/-- Some tile around the site, at most `D` levels below `h`, has the root 2 and a ray that begins with `p`. -/
def Ah (p : List Bool) (D h : ℕ) : Set (ℤ → Bool) := {x | ∃ j ≤ D, true :: p <+: kz (h - j) x}

lemma meas_Ah (p : List Bool) (D h : ℕ) : MeasurableSet (Ah p D h) := by
  have : Ah p D h = ⋃ j ∈ Finset.range (D + 1), {x | kz (h - j) x ∈ {y | true :: p <+: y}} := by
    ext x; simp [Ah]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_kz _ _

lemma len_kz {h : ℕ} {v : R} (hx : x ∈ Xs) (hk : kz h x = true :: DZ.Ray.pre h v) : ln h x = DZ.Ray.LL h v := by
  rw [ln_eq h hx, hk, DZ.Ray.LL, Wt_eq_W]; rfl

lemma exists_kz {h : ℕ} (hr : DD^[h] x 0 = true) : ∃ v : R, kz h x = true :: DZ.Ray.pre h v := by
  obtain ⟨v, hv⟩ := exists_ray (FG.ps h x)
  rw [length_ps] at hv
  exact ⟨v, by rw [kz, hr, hv]⟩

/-- Every tile with root 2 contains many sites that see `p`. -/
lemma hit_avg {D h : ℕ} (hD : ∀ v, ∃ n ≤ D, HasTwo p n v) (hh : D + p.length ≤ h) (hx : x ∈ Xs)
    (hr : DD^[h] x 0 = true) :
    (DZ.Ray.lm (h - D) : ℝ) / ln h x ≤ tileAvg h ((Ah p D h).indicator fun _ => (1 : ℝ)) x := by
  obtain ⟨v, hv⟩ := exists_kz hr
  obtain ⟨n, hn, u, w, e1, e2⟩ := hD v
  obtain ⟨m, rfl⟩ : ∃ m, h = m + n := ⟨h - n, by omega⟩
  obtain ⟨r, hr'⟩ : ∃ r, m = p.length + r := ⟨m - p.length, by omega⟩
  have e3 : DZ.Ray.pre (m + n) v = DZ.Ray.pre n v ++ (us n v p.length ++ us (n + p.length) v r) := by
    rw [add_comm m n, pre_add, hr', us_add]
  have l : (DZ.Ray.pre n v).length = n := DZ.Ray.length_pre n v
  obtain ⟨z, hz, kzz⟩ := sub_site m n hx hv (u := u) (v := w) (by
    rw [e3, List.take_left' l]; exact (Wt_eq_W v n).symm.trans e1)
  rw [e3, List.drop_left' l, Kc.Bf_app', e2] at kzz
  set y := zsh z x with hy
  have Y : y ∈ Xs := zsh_mem_Xs hx z
  obtain ⟨v', hv'⟩ := exists_kz (h := m) (x := y) (List.cons.inj kzz).1
  have big : (DZ.Ray.lm (m + n - D) : ℝ) ≤ ln m y := by
    rw [len_kz Y hv']; exact_mod_cast (DZ.Ray.lm_mono (by omega)).trans (DZ.Ray.lm_le_LL m v')
  have pos := ln_pos (m + n) hx
  have sub := Dk.tile_le (Nat.le_add_right m n) Y
  rw [(tile_zsh (m + n) hx hz).1, (tile_zsh (m + n) hx hz).2] at sub
  have cnt : ln m y ≤ ∑ s ∈ Finset.Ico (tl (m + n) x) (th (m + n) x), (Ah p D (m + n)).indicator (fun _ => (1 : ℝ)) (zsh s x) := by
    have inc : Finset.Ico (tl m y + z) (th m y + z) ⊆ Finset.Ico (tl (m + n) x) (th (m + n) x) :=
      Finset.Ico_subset_Ico (by omega) (by omega)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg inc fun s _ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have tm := tl_nonpos_th_pos m Y
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun s hs => ?_]
    · rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one, ln]
      have : ((th m y + z - (tl m y + z)).toNat : ℤ) = th m y - tl m y := by omega
      exact_mod_cast this.symm
    · rw [Finset.mem_Ico] at hs
      refine Set.indicator_of_mem ?_ _
      refine ⟨n, hn, ?_⟩
      have : zsh s x = zsh (s - z) y := by rw [hy, zsh_zsh, sub_add_cancel]
      rw [Nat.add_sub_cancel, this, Sr.kz_const m y Y _ (by omega) (by omega), kzz]
      exact ⟨_, rfl⟩
  rw [tileAvg]
  exact div_le_div_of_nonneg_right (big.trans cnt) pos.le

/-- The guaranteed share of the sites that see `p`. -/
noncomputable def wh (D h : ℕ) (x : ℤ → Bool) : ℝ :=
  if DD^[h] x 0 = true then (DZ.Ray.lm (h - D) : ℝ) / Lty (kz h x) else 0

lemma wh_bd (D h : ℕ) (x : ℤ → Bool) : 0 ≤ wh D h x ∧ wh D h x ≤ 1 := by
  unfold wh; split_ifs with r
  · obtain ⟨v, hv⟩ := exists_kz r
    have e : Lty (kz h x) = DZ.Ray.LL h v := by rw [hv, DZ.Ray.LL, Wt_eq_W]; rfl
    have l := (DZ.Ray.lm_mono (Nat.sub_le h D)).trans (DZ.Ray.lm_le_LL h v)
    have p : (0 : ℝ) < DZ.Ray.LL h v := by exact_mod_cast (DZ.Ray.one_le_lm h).trans (DZ.Ray.lm_le_LL h v)
    rw [e]
    exact ⟨by positivity, (div_le_one p).2 (by exact_mod_cast l)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- One factor of the product. -/
noncomputable def Zh (p : List Bool) (D h : ℕ) (x : ℤ → Bool) : ℝ :=
  (Ah p D h)ᶜ.indicator (fun _ => (1 : ℝ)) x * Real.exp (wh D h x)

lemma meas_wh (D h : ℕ) : Measurable (wh D h) :=
  measurable_kz h fun y : List Bool => if y.headD false = true then (DZ.Ray.lm (h - D) : ℝ) / Lty y else 0

lemma ind_bd (A : Set (ℤ → Bool)) (x : ℤ → Bool) : 0 ≤ A.indicator (fun _ => (1 : ℝ)) x ∧ A.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
  · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩

lemma meas_Zh (p : List Bool) (D h : ℕ) : Measurable (Zh p D h) :=
  (measurable_const.indicator (meas_Ah p D h).compl).mul (Real.measurable_exp.comp (meas_wh D h))

lemma Zh_bd (p : List Bool) (D h : ℕ) (x : ℤ → Bool) : 0 ≤ Zh p D h x ∧ Zh p D h x ≤ Real.exp 1 := by
  have i := ind_bd (Ah p D h)ᶜ x
  have e := Real.exp_le_exp.2 (wh_bd D h x).2
  have q := Real.exp_pos (wh D h x)
  exact ⟨mul_nonneg i.1 q.le, (mul_le_of_le_one_left q.le i.2).trans e⟩

/-- The product of `I` factors, `D+1` levels apart. -/
noncomputable def Gp (p : List Bool) (D N I : ℕ) (x : ℤ → Bool) : ℝ := ∏ i ∈ Finset.range I, Zh p D (N + i * (D + 1)) x

lemma Gp_succ (p : List Bool) (D N I : ℕ) (x : ℤ → Bool) : Gp p D N (I + 1) x = Zh p D N x * Gp p D (N + D + 1) I x := by
  rw [Gp, Finset.prod_range_succ', mul_comm, zero_mul, add_zero, Gp]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by congr 1; ring

lemma meas_Gp (p : List Bool) (D N I : ℕ) : Measurable (Gp p D N I) :=
  Finset.measurable_fun_prod _ fun _ _ => meas_Zh p D _

lemma Gp_bd (p : List Bool) (D N I : ℕ) (x : ℤ → Bool) : 0 ≤ Gp p D N I x ∧ Gp p D N I x ≤ Real.exp 1 ^ I := by
  refine ⟨Finset.prod_nonneg fun i _ => (Zh_bd p D _ x).1, ?_⟩
  have := Finset.prod_le_prod₀ (s := Finset.range I) (fun i _ => (Zh_bd p D (N + i * (D + 1)) x).1) fun i _ => (Zh_bd p D _ x).2
  rwa [Finset.prod_const, Finset.card_range] at this

lemma wh_const (D : ℕ) {N h : ℕ} (hN : N ≤ h) (hx : x ∈ Xs) {z : ℤ} (a : tl N x ≤ z) (b : z < th N x) :
    wh D h (zsh z x) = wh D h x := by
  have t := Dk.tile_le hN hx
  have := Sr.kz_const h x hx z (by omega) (by omega)
  unfold wh; rw [(List.cons.inj this).1, this]

lemma Zh_const (p : List Bool) (D : ℕ) {N h : ℕ} (hN : N + D ≤ h) (hx : x ∈ Xs) {z : ℤ} (a : tl N x ≤ z) (b : z < th N x) :
    Zh p D h (zsh z x) = Zh p D h x := by
  have m : zsh z x ∈ (Ah p D h)ᶜ ↔ x ∈ (Ah p D h)ᶜ := by
    refine not_congr (exists_congr fun j => and_congr_right fun hj => ?_)
    have t := Dk.tile_le (show N ≤ h - j by omega) hx
    rw [Sr.kz_const (h - j) x hx z (by omega) (by omega)]
  unfold Zh
  rw [wh_const D (by omega) hx a b]
  congr 1
  by_cases q : x ∈ (Ah p D h)ᶜ
  · rw [Set.indicator_of_mem q, Set.indicator_of_mem (m.2 q)]
  · rw [Set.indicator_of_notMem q, Set.indicator_of_notMem fun h => q (m.1 h)]

lemma avg_compl (h : ℕ) (hx : x ∈ Xs) (A : Set (ℤ → Bool)) :
    tileAvg h (Aᶜ.indicator fun _ => (1 : ℝ)) x = 1 - tileAvg h (A.indicator fun _ => (1 : ℝ)) x := by
  have t := tl_nonpos_th_pos h hx
  have pos := ln_pos h hx
  have c : ∑ _z ∈ Finset.Ico (tl h x) (th h x), (1 : ℝ) = ln h x := by
    rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one, ln]
    have : ((th h x - tl h x).toNat : ℤ) = th h x - tl h x := by omega
    exact_mod_cast this
  rw [tileAvg, tileAvg, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib, div_eq_one_iff_eq pos.ne', ← c]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases q : zsh z x ∈ A
  · rw [Set.indicator_of_mem q, Set.indicator_of_notMem (show zsh z x ∉ Aᶜ from not_not.2 q), zero_add]
  · rw [Set.indicator_of_notMem q, Set.indicator_of_mem (show zsh z x ∈ Aᶜ from q), add_zero]

/-- The exponential bound. -/
theorem Gp_int {D : ℕ} (hD : ∀ v, ∃ n ≤ D, HasTwo p n v) (hξ : ξ ∈ MX) (I : ℕ) :
    ∀ N, D + p.length ≤ N → ∫ x, Gp p D N I x ∂ξ ≤ 1 := by
  have := MX.prob hξ
  have int (N J : ℕ) : Integrable (Gp p D N J) ξ :=
    Integrable.of_bound (meas_Gp p D N J).aestronglyMeasurable (Real.exp 1 ^ J) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Gp_bd p D N J x).1]; exact (Gp_bd p D N J x).2)
  induction I with
  | zero => intro N _; simp [Gp]
  | succ I ih =>
    intro N hN
    set g : (ℤ → Bool) → ℝ := fun x => Real.exp (wh D N x) * Gp p D (N + D + 1) I x with hg
    set φ : (ℤ → Bool) → ℝ := (Ah p D N)ᶜ.indicator fun _ => (1 : ℝ) with hφ
    have mφ : Measurable φ := measurable_const.indicator (meas_Ah p D N).compl
    have mg : Measurable g := (Real.measurable_exp.comp (meas_wh D N)).mul (meas_Gp p D _ I)
    have g0 (x) : 0 ≤ g x := mul_nonneg (Real.exp_pos _).le (Gp_bd p D _ I x).1
    have g1 (x) : g x ≤ Real.exp 1 * Real.exp 1 ^ I :=
      mul_le_mul (Real.exp_le_exp.2 (wh_bd D N x).2) (Gp_bd p D _ I x).2 (Gp_bd p D _ I x).1 (Real.exp_pos _).le
    have key := integral_tileAvg_mul hξ N mφ mg (M := 1) (N := Real.exp 1 * Real.exp 1 ^ I)
      (fun x => by rw [abs_of_nonneg (ind_bd _ x).1]; exact (ind_bd _ x).2)
      (fun x => by rw [abs_of_nonneg (g0 x)]; exact g1 x)
      fun x hx z a b => by
        rw [hg]; beta_reduce
        rw [wh_const D le_rfl hx a b, Gp, Gp, Finset.prod_congr rfl fun i _ =>
          Zh_const p D (N := N) (h := N + D + 1 + i * (D + 1)) (by omega) hx a b]
    have e : ∫ x, Gp p D N (I + 1) x ∂ξ = ∫ x, φ x * g x ∂ξ :=
      integral_congr_ae (Eventually.of_forall fun x => by
        change Gp p D N (I + 1) x = φ x * g x
        rw [Gp_succ, Zh, mul_assoc])
    rw [e, ← key]
    refine le_trans (integral_mono_ae ?_ (int (N + D + 1) I) ((ae_Xs hξ).mono fun x hx => ?_)) (ih _ (by omega))
    · refine Integrable.of_bound ((measurable_tileAvg N mφ).mul mg).aestronglyMeasurable (Real.exp 1 * Real.exp 1 ^ I) ?_
      filter_upwards [ae_Xs hξ] with x hx
      have a := avg_compl N hx (Ah p D N)
      have b : 0 ≤ tileAvg N ((Ah p D N).indicator fun _ => (1 : ℝ)) x :=
        div_nonneg (Finset.sum_nonneg fun z _ => (ind_bd _ _).1) (ln_pos N hx).le
      have c : 0 ≤ tileAvg N φ x := div_nonneg (Finset.sum_nonneg fun z _ => (ind_bd _ _).1) (ln_pos N hx).le
      rw [Real.norm_of_nonneg (mul_nonneg c (g0 x))]
      exact (mul_le_of_le_one_left (g0 x) (by rw [hφ, a]; linarith)).trans (g1 x)
    · change tileAvg N φ x * (Real.exp (wh D N x) * Gp p D (N + D + 1) I x) ≤ Gp p D (N + D + 1) I x
      rw [← mul_assoc]
      refine mul_le_of_le_one_left (Gp_bd p D _ I x).1 ?_
      have a : tileAvg N φ x ≤ 1 - wh D N x := by
        rw [hφ, avg_compl N hx]
        refine sub_le_sub_left ?_ 1
        unfold wh; split_ifs with h
        · rw [← ln_eq N hx]; exact hit_avg hD hN hx h
        · exact div_nonneg (Finset.sum_nonneg fun z _ => (ind_bd _ _).1) (ln_pos N hx).le
      have b := Real.add_one_le_exp (-wh D N x)
      calc _ ≤ Real.exp (-wh D N x) * Real.exp (wh D N x) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Along one residue class of levels: a hit, or the guaranteed shares have a finite sum. -/
theorem class_hit {D : ℕ} (hD : ∀ v, ∃ n ≤ D, HasTwo p n v) (hξ : ξ ∈ MX) {N : ℕ} (hN : D + p.length ≤ N) :
    ∀ᵐ x ∂ξ, (∀ i, x ∉ Ah p D (N + i * (D + 1))) → Summable fun i => wh D (N + i * (D + 1)) x := by
  have := MX.prob hξ
  have m (I) : Measurable fun x => ENNReal.ofReal (Gp p D N I x) := (meas_Gp p D N I).ennreal_ofReal
  have b (I) : ∫⁻ x, ENNReal.ofReal (Gp p D N I x) ∂ξ ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal, ← ENNReal.ofReal_one]
    · exact ENNReal.ofReal_le_ofReal (Gp_int hD hξ I N hN)
    · exact Integrable.of_bound (meas_Gp p D N I).aestronglyMeasurable (Real.exp 1 ^ I) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Gp_bd p D N I x).1]; exact (Gp_bd p D N I x).2)
    · exact Eventually.of_forall fun x => (Gp_bd p D N I x).1
  have f : ∫⁻ x, liminf (fun I => ENNReal.ofReal (Gp p D N I x)) atTop ∂ξ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_liminf_le m).trans
      ((liminf_le_liminf (Eventually.of_forall b)).trans_eq (liminf_const 1)))
  filter_upwards [ae_lt_top (Measurable.liminf m) f] with x hx no
  by_contra ns
  have t := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i => (wh_bd D (N + i * (D + 1)) x).1).1 ns
  have e (I) : Gp p D N I x = Real.exp (∑ i ∈ Finset.range I, wh D (N + i * (D + 1)) x) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Zh, Set.indicator_of_mem (show x ∈ (Ah p D _)ᶜ from no i), one_mul]
  have q : Tendsto (fun I => ENNReal.ofReal (Gp p D N I x)) atTop (𝓝 ⊤) := by
    simp only [e]
    exact ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp t)
  exact hx.ne q.liminf_eq

lemma summable_classes {f : ℕ → ℝ} {q : ℕ} (hq : 0 < q) (h : ∀ r < q, Summable fun i => f (r + i * q)) : Summable f := by
  have e : f = fun n => ∑ r ∈ Finset.range q, (Set.range fun i => r + i * q).indicator f n := by
    funext n
    rw [Finset.sum_eq_single_of_mem (n % q) (Finset.mem_range.2 (Nat.mod_lt n hq))]
    · exact (Set.indicator_of_mem (show n ∈ Set.range fun i => n % q + i * q from
        ⟨n / q, by beta_reduce; rw [mul_comm]; exact Nat.mod_add_div n q⟩) f).symm
    · rintro r hr hn
      refine Set.indicator_of_notMem ?_ f
      rintro ⟨i, hi⟩
      refine hn ?_
      rw [← hi]; change r = (r + i * q) % q
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
  rw [e]
  refine summable_sum fun r hr => ?_
  have inj : Function.Injective fun i => r + i * q := fun a b h =>
    Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel h)
  refine (inj.summable_iff fun n hn => Set.indicator_of_notMem hn f).1 ?_
  refine (h r (Finset.mem_range.1 hr)).congr fun i => ?_
  exact (Set.indicator_of_mem (show r + i * q ∈ Set.range fun i => r + i * q from ⟨i, rfl⟩) f).symm

lemma lm_double (m D : ℕ) (hm : 1 ≤ m) : DZ.Ray.lm (m + D) ≤ 2 ^ D * DZ.Ray.lm m := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := DZ.Ray.three_lm (n := m + D) (by omega)
    rw [← add_assoc, pow_succ]; linarith

/-- The levels above a site whose letter is 2, with weights m_h/l_h, have an infinite sum. -/
def Rich (x : ℤ → Bool) : Prop :=
  ¬ Summable fun h => if DD^[h] x 0 = true then (DZ.Ray.lm h : ℝ) / ln h x else 0

/-- **Step 3**: every prefix is seen by infinitely many tiles around almost every site. -/
theorem hits (hr : Reach) (hξ : ξ ∈ MX) (p : List Bool) :
    ∀ᵐ x ∂ξ, Rich x → ∃ᶠ n in atTop, true :: p <+: kz n x := by
  obtain ⟨D, hD⟩ := hr.bound p
  have a : ∀ᵐ x ∂ξ, ∀ N, D + p.length ≤ N → (∀ i, x ∉ Ah p D (N + i * (D + 1))) →
      Summable fun i => wh D (N + i * (D + 1)) x := by
    rw [ae_all_iff]; intro N
    by_cases hN : D + p.length ≤ N
    · filter_upwards [class_hit hD hξ hN] with x hx _ using hx
    · exact Eventually.of_forall fun x h => absurd h hN
  filter_upwards [a, ae_Xs hξ] with x hx X rich
  rw [frequently_atTop]
  intro N0
  by_contra! hc
  refine rich ?_
  set M := N0 + D + p.length + 1
  rw [← summable_nat_add_iff M]
  have s : Summable fun h => wh D (h + M) x := summable_classes (q := D + 1) (by omega) fun r _ => by
    refine (hx (M + r) (by omega) fun i => ?_).congr fun i => ?_
    · rintro ⟨j, hj, h⟩
      exact hc _ (by omega) h
    · congr 1; ring
  refine Summable.of_nonneg_of_le (fun h => by
    have := ln_pos (h + M) X
    split_ifs <;> positivity) (fun h => ?_) (s.mul_left (2 ^ D))
  unfold wh; split_ifs
  · rw [← mul_div_assoc, ← ln_eq _ X]
    refine div_le_div_of_nonneg_right ?_ (ln_pos _ X).le
    have := lm_double (h + M - D) D (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact_mod_cast this
  · simp

/-- **(Σ)**: the sum of m_h/M_h is infinite. -/
def Sig : Prop := ¬ Summable fun h => (DZ.Ray.lm h : ℝ) / DZ.Ray.lp h

/-- **Step 4**: under (Σ) the letters 2 above almost every site carry an infinite sum. -/
theorem ae_rich (hs : Sig) (hξ : ξ ∈ MX) : ∀ᵐ x ∂ξ, Rich x := by
  filter_upwards [many_twos hξ, ae_Xs hξ] with x ⟨C, hC⟩ X
  intro h
  rw [← summable_nat_add_iff 1] at h
  refine parts (S := fun n => DD^[n + 1] x 0 = true) four_ratio (fun n => by positivity)
    (fun h => hs ((summable_nat_add_iff 1).1 h)) hC (Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => ?_) h)
  split_ifs with r
  · obtain ⟨v, hv⟩ := exists_kz r
    refine div_le_div_of_nonneg_left (by positivity) (ln_pos _ X) ?_
    rw [len_kz X hv]; exact_mod_cast DZ.Ray.LL_le_lp (n + 1) v
  · exact le_rfl

end Kol.Tow
