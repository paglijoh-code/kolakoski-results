/-
dekking-zero-one, Theorem 2: one marker per scale, and the rank form.
-/
import KolakoskiCore.DZCount

/-!
* `mk τ j`: the marker `U_j` of §5.2 with its marked position; `tau` the explicit string.
* `markers`: Theorem 2 (a) for every string `τ` with more than `2^{βh}` `h`-blocks for infinitely
  many `h`, some `β > ½`; `theorem2a` for `tau`; `criterion12`: (1.2) for every fraction in `(0,1)`.
* `DR s = lim_n D_s(n)`, `theorem2b : Γ = lim_s DR s`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-! ### The markers -/

/-- The marker `U_j` and the position of its marked letter. -/
def mk (τ : ℕ → Bool) : ℕ → List Bool × ℕ
  | 0 => ([true], 0)
  | j + 1 => (Fr (τ j ^^ (mk τ j).2.bodd) (mk τ j).1, 1 + Ps (mk τ j).1 (mk τ j).2)

/-- The marker `U_j`. -/
def U (τ : ℕ → Bool) (j : ℕ) : List Bool := (mk τ j).1

lemma mk_lt (τ : ℕ → Bool) (j : ℕ) : (mk τ j).2 < (U τ j).length := by
  induction j with
  | zero => simp [mk, U]
  | succ j ih =>
    have h1 : Ps (mk τ j).1 (mk τ j).2 ≤ Ps (mk τ j).1 (mk τ j).1.length := Ps_mono _ (le_of_lt ih)
    simp only [mk, U, Fr, Fx, length_cons, length_append, len_E, length_nil]
    omega

lemma true_mem_Lg_Xs : [true] ∈ Lg Xs := mem_Lg_Xs.2 (by
  obtain ⟨x, hx⟩ := nonempty_Xs
  obtain ⟨a, ha⟩ : ∃ a : ℤ, x a = true := by
    by_contra hc; push Not at hc; simp only [ne_eq, Bool.not_eq_true] at hc
    have := noTri_of_mem_Xs hx 0
    simp [hc] at this
  exact mem_Lg_Xs.1 ⟨x, hx, a, by simp [wd_one, ha]⟩)

/-- The markers are smooth. -/
theorem U_mem (τ : ℕ → Bool) (j : ℕ) : U τ j ∈ Lg Xs := by
  induction j with
  | zero => exact true_mem_Lg_Xs
  | succ j ih => exact Fr_mem_of_sym (Y := full BX) sym_full (by rw [T_full]; exact ih) _

/-- The marker sits at the origin of `y`. -/
def At (τ : ℕ → Bool) (j : ℕ) (y : ℤ → Bool) : Prop :=
  wd y (-((mk τ j).2 : ℤ)) (U τ j).length = U τ j

/-- One step of decoding: the mark is a run start of colour `τ_j`, and the derivative there carries
the previous marker. -/
lemma At.step {τ : ℕ → Bool} {j : ℕ} {y : ℤ → Bool} (hy : y ∈ Xs) (h : At τ (j + 1) y) :
    y ∈ Q (τ j) ∧ At τ j (Dz y) := by
  have hN := noTri_of_mem_Xs hy
  set i := (mk τ j).2 with hi
  set V := (mk τ j).1 with hV
  have hiV : i < V.length := mk_lt τ j
  have h' : wd y (-((1 + Ps V i : ℕ) : ℤ)) (Fr (τ j ^^ i.bodd) V).length = Fr (τ j ^^ i.bodd) V := h
  rw [wd_Fr_iff hN] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  set a : ℤ := -((1 + Ps V i : ℕ) : ℤ) + 1 with ha
  set x := zsh a y with hx
  have hNx : NoTri x := hN.zsh _
  have hr : rs x i = Ps V i := by rw [rs_eq_Ps hNx h1 V.length hiV.le, h3]
  have e : y = zsh (rs x i) x := by
    rw [hx, zsh_zsh, hr, show ((Ps V i : ℤ) + a) = 0 by rw [ha]; push_cast; ring, zsh_zero]
  have hx0 : x 0 = (τ j ^^ i.bodd) := by rw [hx, zsh_apply, zero_add]; exact h2
  refine ⟨⟨hy, ?_, ?_⟩, ?_⟩
  · rw [e]; exact isRS_zsh.2 (by simpa using isRS_rs hNx h1 i)
  · rw [e, zsh_apply, zero_add, letter_rsZ hNx h1, hx0, Int.bodd_coe]
    cases τ j <;> cases i.bodd <;> rfl
  · rw [At, e, Dz_shift hNx h1, wd_zsh, ← hi, neg_add_cancel]; exact h3

lemma exists_at {τ : ℕ → Bool} {j : ℕ} {Y : Sh B} (h : U τ j ∈ Lg Y.1) :
    ∃ y ∈ Y.1, At τ j y := by
  obtain ⟨x, hx, a, ha⟩ := h
  refine ⟨zsh (a + (mk τ j).2) x, (inv_all Y.2.inv _ _).2 hx, ?_⟩
  rw [At, wd_zsh, show -((mk τ j).2 : ℤ) + (a + (mk τ j).2) = a by ring]; exact ha

/-- Decoding along a history. -/
lemma decode_path (τ : ℕ → Bool) (H : Hi B) (i : ℕ) (n : ℕ) : ∀ y ∈ (H.1 n).1, At τ (i + n) y →
    ∃ z, IsFC H n z (fun j => τ (i + j)) ∧ z n = y := by
  induction n with
  | zero =>
    intro y hy _
    exact ⟨fun _ => y, ⟨fun j hj => by obtain rfl : j = 0 := by omega
                                       exact hy, by simp, by simp⟩, rfl⟩
  | succ n ih =>
    intro y hy hA
    obtain ⟨h1, h2⟩ := At.step (B.sub ((H.1 (n + 1)).2.sub hy)) hA
    have h3 : Dz y ∈ (H.1 n).1 := by
      rw [← H.2 n]; exact ⟨y, hy, DD_of_mem_Q h1⟩
    obtain ⟨z, hz, hzn⟩ := ih _ h3 h2
    refine ⟨Function.update z (n + 1) y, ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩,
      Function.update_self ..⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj | rfl
      · rw [Function.update_of_ne (by omega)]; exact hz.mem j (by omega)
      · rw [Function.update_self]; exact hy
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega)]; exact hz.lift j hj
      · rw [Function.update_self]; exact h1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hz.der j hj
      · rw [Function.update_self, Function.update_of_ne (by omega), hzn]

/-- The block `τ[i, i+h)`. -/
def bk (τ : ℕ → Bool) (h i : ℕ) : List Bool := (List.range' 0 h).map fun j => τ (i + j)

/-- **Decoding**: an occurrence of `U_{i+h}` at level `h` puts `τ[i, i+h)` in `Φ_h`. -/
theorem decode (τ : ℕ → Bool) (H : Hi B) (i h : ℕ) (hU : U τ (i + h) ∈ Lg (H.1 h).1) :
    bk τ h i ∈ Phi H h := by
  obtain ⟨y, hy, hA⟩ := exists_at hU
  obtain ⟨z, hz, -⟩ := decode_path τ H i h y hy hA
  exact ⟨z, _, hz, rfl⟩

/-- `d(U_{j+1}) ≤ d(U_j)`. -/
theorem dU_succ_le (τ : ℕ → Bool) (j : ℕ) : dU (U τ (j + 1)) ≤ dU (U τ j) := by
  obtain ⟨ρ, hρ, h⟩ := exists_stat_le (U τ j)
  have := hρ.1
  refine (dU_le hρ).trans (le_trans ?_ h)
  have hm : MeasurableSet {Y : Sh BX | U τ j ∈ Lg Y.1} := (isClopen_occ _).isOpen.measurableSet
  rw [← hρ.2.measureReal_preimage hm.nullMeasurableSet]
  exact measureReal_mono fun Y (hY : U τ (j + 1) ∈ Lg Y.1) => mem_Lg_T.2 ⟨_, hY⟩

lemma dU_antitone (τ : ℕ → Bool) : Antitone fun j => dU (U τ j) :=
  antitone_nat_of_succ_le (dU_succ_le τ)

/-! ### Theorem 2 (a) -/

/-- Under II there is a minimising law with almost surely proper subshifts. -/
lemma altII_law (h : AltII) : ∃ μ : Measure (Hi BX), MinLaw μ ∧ ∀ᵐ h ∂μ, (h.1 0).1 ≠ Xs := by
  obtain ⟨ρ, hρ, h0⟩ := h
  have := hρ.1
  obtain ⟨μ, hμ⟩ := exists_minLaw BX
  have := hμ.prob
  refine ⟨μ, hμ, hμ.zero_one.resolve_right fun hX => ?_⟩
  have h1 := hμ.min ρ hρ
  have e : ∫ h, fS (ev 0 h) ∂μ = fS (full BX) := by
    refine (integral_congr_ae (g := fun _ => fS (full BX))
      (hX.mono fun h hh => congrArg fS (Subtype.ext hh : h.1 0 = full BX))).trans ?_
    simp
  rw [e] at h1
  have h2 : ∀ Y : Sh BX, 0 ≤ fS (full BX) - fS Y := fun Y => sub_nonneg.2 (fS_mono Y.2.sub)
  have h3 : ∫ Y, (fS (full BX) - fS Y) ∂ρ = 0 := by
    refine le_antisymm ?_ (integral_nonneg h2)
    rw [integral_sub (integrable_const _) (integrable_fS ρ)]
    simp; linarith
  rw [integral_eq_zero_iff_of_nonneg h2 ((integrable_const _).sub (integrable_fS ρ))] at h3
  refine h0 (measure_mono_null (fun Y hY => ?_) (ae_iff.1 h3))
  intro h'
  have : fS Y < fS (full BX) := fS_strict Y.2.sub fun h => hY (congrArg Subtype.val h)
  simp only [Pi.zero_apply] at h'; linarith

/-- `τ` has at least `2^{βh}` different `h`-blocks for infinitely many `h`. -/
def Rich (τ : ℕ → Bool) (β : ℝ) : Prop :=
  ∃ᶠ h : ℕ in atTop, (2 : ℝ) ^ (β * h) ≤ ((Set.range (bk τ h)).ncard : ℝ)

lemma length_bk (τ : ℕ → Bool) (h i : ℕ) : (bk τ h i).length = h := by simp [bk]

lemma finite_bk (τ : ℕ → Bool) (h : ℕ) : (Set.range (bk τ h)).Finite :=
  (List.finite_length_eq Bool h).subset (by rintro _ ⟨i, rfl⟩; exact length_bk τ h i)

/-- Under II the densities of the markers tend to `0`. -/
theorem altII_markers (h2 : AltII) {τ : ℕ → Bool} {β : ℝ} (hβ : 1 / 2 < β) (hτ : Rich τ β) :
    Tendsto (fun j => dU (U τ j)) atTop (𝓝 0) := by
  classical
  obtain ⟨μ, hμ, hX⟩ := altII_law h2
  have := hμ.prob
  have hq := (hμ.free_density (hμ.ae_rank_lt hX)).1
  -- a positive lower bound is impossible
  have key : ∀ L : ℝ, (∀ j, L ≤ dU (U τ j)) → L ≤ 0 := by
    intro L hL
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hτ
    choose pos hpos using fun (h : ℕ) (v : Set.range (bk τ h)) => v.2
    let D : ℕ → Finset (List Bool) := fun h => (finite_bk τ h).toFinset
    let ps : ℕ → List Bool → ℕ := fun h v => if hv : v ∈ Set.range (bk τ h) then hv.choose else 0
    have hps : ∀ h, ∀ v ∈ D h, bk τ h (ps h v) = v := by
      intro h v hv
      have hv : v ∈ Set.range (bk τ h) := (finite_bk τ h).mem_toFinset.1 hv
      simp only [ps, dite_eq_left hv]; exact hv.choose_spec
    let A : ℕ → List Bool → Set (Hi BX) := fun h v => {H | ev h H ∈ {Y | U τ (ps h v + h) ∈ Lg Y.1}}
    have hAm : ∀ h v, MeasurableSet (A h v) := fun h v =>
      measurable_ev h (isClopen_occ _).isOpen.measurableSet
    have hA : ∀ h v, L ≤ μ.real (A h v) := by
      intro h v
      refine (hL (ps h v + h)).trans ((dU_le hμ.stat).trans (le_of_eq ?_))
      have hm : MeasurableSet {Y : Sh BX | U τ (ps h v + h) ∈ Lg Y.1} :=
        (isClopen_occ _).isOpen.measurableSet
      rw [map_measureReal_apply (measurable_ev 0) hm, measureReal_def, measureReal_def]
      exact congrArg _ (hμ.preim hm h).symm
    have hcard : ∀ h, 0 < (D h).card := fun h => Finset.card_pos.2
      ⟨bk τ h 0, (finite_bk τ h).mem_toFinset.2 ⟨0, rfl⟩⟩
    let f : ℕ → Hi BX → ℝ := fun h H => (∑ v ∈ D h, (A h v).indicator (fun _ => (1 : ℝ)) H) / (D h).card
    have hfm : ∀ h, Measurable (f h) := fun h =>
      (Finset.measurable_sum _ fun v _ => measurable_const.indicator (hAm h v)).div_const _
    have hsum : ∀ h H, ∑ v ∈ D h, (A h v).indicator (fun _ => (1 : ℝ)) H =
        ((D h).filter fun v => H ∈ A h v).card := by
      intro h H
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun v _ => by simp only [Set.indicator_apply]
    have hf0 : ∀ h H, 0 ≤ f h H := fun h H => by simp only [f]; rw [hsum]; positivity
    have hf1 : ∀ h H, f h H ≤ 1 := fun h H => by
      simp only [f]; rw [hsum]
      exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    have hint : ∀ h, L ≤ ∫ H, f h H ∂μ := by
      intro h
      have hc : (0 : ℝ) < (D h).card := by exact_mod_cast hcard h
      simp only [f]
      rw [integral_div, integral_finsetSum _ fun v _ =>
        (integrable_const (1 : ℝ)).indicator (hAm h v), le_div_iff₀ hc]
      simp only [integral_indicator_const _ (hAm h _), smul_eq_mul, mul_one]
      calc L * (D h).card = ∑ v ∈ D h, L := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun v _ => hA h v
    have hlim : ∀ᵐ H ∂μ, Tendsto (fun n => f (φ n) H) atTop (𝓝 0) := by
      filter_upwards [hμ.card_Phi] with H hH
      obtain ⟨n₀, hn₀⟩ := hH.2 ((β - 1 / 2) / 2) (by linarith)
      have h3 : Tendsto (fun n => ((2 : ℝ) ^ (-((β - 1 / 2) / 2))) ^ (φ n)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).comp hφ.tendsto_atTop
      refine squeeze_zero' (.of_forall fun n => hf0 _ _) ?_ h3
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n₀] with n hn
      have hc : (0 : ℝ) < (D (φ n)).card := by exact_mod_cast hcard _
      simp only [f]
      rw [hsum, div_le_iff₀ hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h4 : ((D (φ n)).filter fun v => H ∈ A (φ n) v).card ≤ (Phi H (φ n)).ncard := by
        rw [Set.ncard_eq_toFinset_card _ (finite_Phi H (φ n))]
        refine Finset.card_le_card fun v hv => ?_
        obtain ⟨hv, hv'⟩ := Finset.mem_filter.1 hv
        rw [Set.Finite.mem_toFinset, ← hps _ v hv]
        exact decode τ H _ _ hv'
      have h5 := hφ' n
      rw [Set.ncard_eq_toFinset_card _ (finite_bk τ (φ n))] at h5
      calc (((D (φ n)).filter fun v => H ∈ A (φ n) v).card : ℝ)
          ≤ (Phi H (φ n)).ncard := by exact_mod_cast h4
        _ ≤ 2 ^ ((qf μ + (β - 1 / 2) / 2) * (φ n : ℕ)) := hn₀ _ hn
        _ ≤ 2 ^ (-((β - 1 / 2) / 2) * (φ n : ℕ) + β * (φ n : ℕ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : (0 : ℝ) ≤ (φ n : ℕ) := by positivity
            nlinarith
        _ = 2 ^ (-((β - 1 / 2) / 2) * (φ n : ℕ)) * 2 ^ (β * (φ n : ℕ)) :=
            Real.rpow_add (by norm_num) _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
    have h6 : Tendsto (fun n => ∫ H, f (φ n) H ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (hfm _).aestronglyMeasurable) (integrable_const _)
        (fun n => .of_forall fun H => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _ _)]; exact hf1 _ _) hlim
    rw [integral_zero] at h6
    exact ge_of_tendsto' h6 fun n => hint _
  have hb : BddBelow (Set.range fun j => dU (U τ j)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact dU_nonneg _⟩
  have h7 := tendsto_atTop_ciInf (dU_antitone τ) hb
  rwa [le_antisymm (key _ fun j => ciInf_le hb j) (le_ciInf fun j => dU_nonneg _)] at h7

/-- **Theorem 2 (a)** for every rich string. -/
theorem markers {τ : ℕ → Bool} {β : ℝ} (hβ : 1 / 2 < β) (hτ : Rich τ β) :
    Tendsto (fun j => dU (U τ j)) atTop (𝓝 Gam) := by
  by_cases h : AltI
  · simp only [altI_dU h (U_mem τ _), altI_iff_gam.1 h]; exact tendsto_const_nhds
  · rw [gam_zero_one.resolve_right fun h' => h (altI_iff_gam.2 h')]
    exact altII_markers (not_not.1 fun h' => h (altI_iff_not_altII.2 h')) hβ hτ

/-- **(1.2)**, with any fraction `θ ∈ (0,1)`. (`oc U t H` depends only on the first `H` bits.) -/
theorem criterion12_of {τ : ℕ → Bool} {β : ℝ} (hβ : 1 / 2 < β) (hτ : Rich τ β) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) :
    AltI ↔ ∀ h₀ : ℕ, ∃ h ≥ h₀, ∃ H : ℕ, 2 ≤ H ∧ ∀ t, θ * (H : ℝ) ≤ oc (U τ h) t H := by
  have : Nonempty {H : ℕ // 2 ≤ H} := ⟨⟨2, le_rfl⟩⟩
  constructor
  · intro h h₀
    refine ⟨h₀, le_rfl, ?_⟩
    have h2 := altI_dU h (U_mem τ h₀)
    rw [(tendsto_bU _).2] at h2
    obtain ⟨⟨H, hH⟩, h3⟩ := exists_lt_of_lt_ciSup (h2.symm ▸ h1 : θ < _)
    refine ⟨H, hH, fun t => ?_⟩
    have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have h3 : θ < (bU (U τ h₀) H : ℝ) / H := h3
    rw [lt_div_iff₀ hH0] at h3
    exact h3.le.trans (by exact_mod_cast bU_le_oc _ _ _)
  · intro h
    have h2 : ∀ j, θ ≤ dU (U τ j) := by
      intro j
      obtain ⟨i, hi, H, hH, h3⟩ := h j
      refine le_trans ?_ (dU_antitone τ hi)
      have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
      obtain ⟨t, ht⟩ := exists_bU (U τ i) H
      have h4 : θ ≤ (bU (U τ i) H : ℝ) / H := by rw [le_div_iff₀ hH0, ← ht]; exact h3 t
      show θ ≤ dU (U τ i)
      rw [(tendsto_bU _).2]
      refine h4.trans (le_ciSup (f := fun H : {H : ℕ // 2 ≤ H} => (bU (U τ i) H : ℝ) / H)
        ⟨1, ?_⟩ ⟨H, hH⟩)
      rintro _ ⟨H, rfl⟩
      exact div_le_one_of_le₀ (by exact_mod_cast bU_le_n _ _) (by positivity)
    have h5 := ge_of_tendsto' (markers hβ hτ) h2
    exact altI_iff_gam.2 (gam_zero_one.resolve_left fun h6 => by linarith)

/-! ### The explicit string -/

/-- All binary strings of length `n`, in lexicographic order. -/
def strs : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (strs n).map (false :: ·) ++ (strs n).map (true :: ·)

/-- The concatenation of all strings of lengths `1, …, k`. -/
def flat : ℕ → List Bool
  | 0 => []
  | k + 1 => flat k ++ (strs (k + 1)).flatten

/-- `τ = 0 1 00 01 10 11 000 …`. -/
def tau (j : ℕ) : Bool := (flat (j + 1))[j]?.getD false

#guard (List.range 13).map tau = [false, true, false, false, false, true, true, false, true, true,
  false, false, false]
#guard (List.range 9).map (fun j => (U tau j).length) = [1, 4, 8, 14, 23, 36, 55, 84, 129]

lemma mem_strs {n : ℕ} : ∀ {v : List Bool}, v.length = n → v ∈ strs n := by
  induction n with
  | zero => intro v h; simp [strs, length_eq_zero_iff.1 h]
  | succ n ih =>
    intro v h
    cases v with
    | nil => simp at h
    | cons b v =>
      have := ih (v := v) (by simpa using h)
      cases b <;> simp [strs, this]

lemma flat_prefix {k m : ℕ} (h : k ≤ m) : flat k <+: flat m := by
  induction h with
  | refl => exact prefix_rfl
  | step _ ih => exact ih.trans (prefix_append _ _)

lemma length_flat (k : ℕ) : k ≤ (flat k).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : replicate (k + 1) true ∈ strs (k + 1) := mem_strs (by simp)
    have h2 := (List.sublist_flatten_of_mem h1).length_le
    rw [flat, length_append]; simp only [length_replicate] at h2; omega

lemma getElem?_flat {k j : ℕ} (h : j < (flat k).length) : (flat k)[j]? = some (tau j) := by
  have h1 : j < (flat (j + 1)).length := length_flat (j + 1)
  rw [tau, List.getElem?_eq_getElem h1, Option.getD_some]
  rcases le_total k (j + 1) with hk | hk
  · obtain ⟨s, hs⟩ := flat_prefix hk
    rw [← List.getElem?_eq_getElem h1, ← hs, List.getElem?_append_left h]
  · obtain ⟨s, hs⟩ := flat_prefix hk
    rw [← hs, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]

/-- Every string is a block of `tau`. -/
lemma bk_tau (v : List Bool) (hv : v ≠ []) : ∃ i, bk tau v.length i = v := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (length_pos_iff.2 hv).ne'
  obtain ⟨A, C, hAC⟩ : v <:+: flat (k + 1) :=
    (List.infix_of_mem_flatten (mem_strs hk)).trans (suffix_append _ _).isInfix
  refine ⟨A.length, List.ext_getElem? fun j => ?_⟩
  rcases lt_or_ge j v.length with hj | hj
  · have h1 : (flat (k + 1))[A.length + j]? = v[j]? := by
      rw [← hAC, append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega)]; congr 1; omega
    rw [← h1, getElem?_flat (by rw [← hAC]; simp; omega)]
    simp [bk, hj]
  · rw [List.getElem?_eq_none (by rw [length_bk]; exact hj), List.getElem?_eq_none hj]

lemma rich_tau : Rich tau 1 := by
  refine (eventually_atTop.2 ⟨1, fun h hh => ?_⟩).frequently
  have e : Set.range (bk tau h) = {v | v.length = h} := by
    ext v; constructor
    · rintro ⟨i, rfl⟩; exact length_bk _ _ _
    · intro (hv : v.length = h)
      obtain ⟨i, hi⟩ := bk_tau v (by rintro rfl; simp at hv; omega)
      exact ⟨i, hv ▸ hi⟩
  have e2 : {v : List Bool | v.length = h} = Set.range fun f : Fin h → Bool => List.ofFn f := by
    ext v; constructor
    · rintro rfl; exact ⟨fun i => v[i], List.ofFn_getElem⟩
    · rintro ⟨f, rfl⟩; simp
  rw [e, e2, ← Set.image_univ, Set.ncard_image_of_injective _ List.ofFn_injective, Set.ncard_univ,
    one_mul, Real.rpow_natCast]
  simp

/-- **Theorem 2 (a).** `Γ = lim_h d(U_h)` for the explicit markers `U_h = U tau h`, which are smooth;
and alternative I (equivalently (F)) is (1.2), with any fraction in `(0,1)`. -/
theorem theorem2a : (∀ h, DB.Smooth (U tau h)) ∧ Tendsto (fun h => dU (U tau h)) atTop (𝓝 Gam) ∧
    ∀ θ : ℝ, 0 < θ → θ < 1 →
      (AltI ↔ ∀ h₀ : ℕ, ∃ h ≥ h₀, ∃ H : ℕ, 2 ≤ H ∧ ∀ t, θ * (H : ℝ) ≤ oc (U tau h) t H) :=
  ⟨fun h => mem_Lg_Xs.1 (U_mem _ h), markers (by norm_num) rich_tau,
    fun _ h0 h1 => criterion12_of (by norm_num) rich_tau h0 h1⟩

/-! ### Theorem 2 (b): the rank form -/

open Classical in
/-- The number of rows below `n` of rank at least `s`. -/
noncomputable def or (s : ℕ) (t : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => InB s (Wt t j)).card

/-- `n D_s(n)`. -/
noncomputable def bR (s n : ℕ) : ℕ := sInf (Set.range fun t => or s t n)

/-- `lim_n D_s(n)`. -/
noncomputable def DR (s : ℕ) : ℝ := limUnder atTop fun n : ℕ => (bR s n : ℝ) / n

lemma or_le (s : ℕ) (t : ℕ → Bool) (n : ℕ) : or s t n ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma bR_le_or (s : ℕ) (t : ℕ → Bool) (n : ℕ) : bR s n ≤ or s t n :=
  Nat.sInf_le (Set.mem_range_self t)

lemma exists_bR (s n : ℕ) : ∃ t, or s t n = bR s n :=
  Nat.sInf_mem (Set.range_nonempty fun t => or s t n)

lemma InB.infix {s : ℕ} {V W : List Bool} (h : InB s V) (h' : V <:+: W) : InB s W := by
  obtain ⟨A, C, rfl⟩ := h'; exact h.append A C

lemma bR_add (s : ℕ) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : bR s n + bR s m ≤ bR s (n + m) := by
  classical
  obtain ⟨t, ht⟩ := exists_bR s (n + m)
  obtain ⟨e, he⟩ := exists_two_row t hn
  obtain ⟨u, x, -, -, hW⟩ := restart t n he
  rw [← ht]
  refine (Nat.add_le_add (bR_le_or s t n) (bR_le_or s u m)).trans ?_
  simp only [or, Finset.card_filter]
  rw [Finset.sum_range_add]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ => ?_) _
  by_cases h' : InB s (Wt u j)
  · obtain ⟨y, hy⟩ := hW j
    rw [ite_eq_left h', ite_eq_left (InB.infix h' ⟨_, _, hy.symm⟩)]
  · rw [ite_eq_right h']; exact Nat.zero_le _

/-- `lim_n D_s(n)` exists. -/
theorem tendsto_bR (s : ℕ) : Tendsto (fun n => (bR s n : ℝ) / n) atTop (𝓝 (DR s)) := by
  have := fekete (fun n => (bR_le_or s (fun _ => true) n).trans (or_le _ _ _))
    fun _ m hn _ => bR_add s hn m
  have h : DR s = _ := this.limUnder_eq
  exact h ▸ this

/-- Subshifts of rank at least `s`. -/
def Rk (B : Base) (s : ℕ) : Set (Sh B) := {Y | ∃ V ∈ Lg Y.1, InB s V}

lemma measurableSet_Rk (s : ℕ) : MeasurableSet (Rk B s) := by
  have : Rk B s = ⋃ V, ⋃ _ : InB s V, {Y | V ∈ Lg Y.1} := by
    ext Y; simp only [Rk, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact exists_congr fun V => and_comm
  rw [this]
  exact .iUnion fun V => .iUnion fun _ => (isClopen_occ _).isOpen.measurableSet

lemma bR_le (s n : ℕ) {ρ : Measure (Sh B)} (hρ : Stat ρ) : (bR s n : ℝ) ≤ n * ρ.real (Rk B s) := by
  classical
  have := hρ.1
  have hm := measurableSet_Rk (B := B) s
  have hi : ∀ j, Measurable (T (B := B))^[j] := fun j => hρ.2.measurable.iterate j
  have h1 : ∀ Y : Sh B, (bR s n : ℝ) ≤
      ∑ j ∈ Finset.range n, ((T^[n - j]) ⁻¹' Rk B s).indicator (fun _ => (1 : ℝ)) Y := by
    intro Y
    obtain ⟨t, ht⟩ := rows_in n Y
    refine (Nat.cast_le.2 (bR_le_or s t n)).trans ?_
    rw [or, Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    by_cases h' : InB s (Wt t j)
    · rw [ite_eq_left h', Set.indicator_of_mem (show Y ∈ (T^[n - j]) ⁻¹' Rk B s from
        ⟨_, ht j hj.le, h'⟩)]
    · rw [ite_eq_right h']; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h2 : ∀ j, Integrable (((T^[n - j]) ⁻¹' Rk B s).indicator fun _ => (1 : ℝ)) ρ := fun j =>
    (integrable_const _).indicator (hi _ hm)
  have h3 := integral_mono (μ := ρ) (integrable_const (bR s n : ℝ))
    (integrable_finsetSum _ fun j _ => h2 j) h1
  rw [integral_finsetSum _ fun j _ => h2 j] at h3
  simp only [integral_indicator_const _ (hi _ hm), smul_eq_mul, mul_one,
    (hρ.2.iterate _).measureReal_preimage hm.nullMeasurableSet] at h3
  simpa using h3

lemma DR_le {s : ℕ} {ρ : Measure (Sh B)} (hρ : Stat ρ) : DR s ≤ ρ.real (Rk B s) := by
  refine le_of_tendsto (tendsto_bR s) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ this, mul_comm]; exact bR_le s n hρ

lemma DR_nonneg (s : ℕ) : 0 ≤ DR s := ge_of_tendsto' (tendsto_bR s) fun n => by positivity

lemma DR_le_one (s : ℕ) : DR s ≤ 1 := le_of_tendsto' (tendsto_bR s) fun n =>
  div_le_one_of_le₀ (by exact_mod_cast (bR_le_or s (fun _ => true) n).trans (or_le _ _ _))
    (by positivity)

/-- `d(V) ≤ lim_n D_s(n)` when `V` has rank at least `s`. -/
lemma dU_le_DR {s : ℕ} {V : List Bool} (hV : InB s V) : dU V ≤ DR s := by
  classical
  refine le_of_tendsto_of_tendsto' (tendsto_bU V).1 (tendsto_bR s) fun n => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  obtain ⟨t, ht⟩ := exists_bR s n
  have : bU V n ≤ bR s n := ht ▸ (bU_le_oc V t n).trans
    (Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj => InB.infix hV hj))
  exact_mod_cast this

/-- Under I the smooth words have unbounded rank. -/
lemma altI_rank (h : AltI) : ¬ FinRank Xs := by
  intro hr
  obtain ⟨x, hx⟩ := transitive_of_altI h
  refine no_two_free (Y := full BX) ?_ sym_full (by rw [T_full]; exact sym_full)
    (by rw [T_full, T_full]; exact hr)
  have := directed_Ob x
  rw [hx] at this; exact this

/-- **Theorem 2 (b).** `Γ = lim_{s→∞} lim_n D_s(n)`. -/
theorem theorem2b : (∀ s, Tendsto (fun n => (bR s n : ℝ) / n) atTop (𝓝 (DR s))) ∧
    Tendsto DR atTop (𝓝 Gam) := by
  refine ⟨tendsto_bR, ?_⟩
  by_cases h : AltI
  · have : ∀ s, DR s = 1 := by
      intro s
      have := altI_rank h
      simp only [FinRank, not_exists] at this
      have := this s
      push Not at this
      obtain ⟨V, hV, hVs⟩ := this
      exact le_antisymm (DR_le_one s) (altI_dU h hV ▸ dU_le_DR hVs)
    rw [altI_iff_gam.1 h, funext this]; exact tendsto_const_nhds
  · rw [gam_zero_one.resolve_right fun h' => h (altI_iff_gam.2 h')]
    obtain ⟨μ, hμ, hX⟩ := altII_law (not_not.1 fun h' => h (altI_iff_not_altII.2 h'))
    have := hμ.prob
    have hst := hμ.stat
    have := hst.1
    have hR : ∀ᵐ Y ∂(μ.map (ev 0)), FinRank Y.1 :=
      (ae_map_iff (measurable_ev 0).aemeasurable measurableSet_finRank).2
        ((hμ.ae_rank_lt hX).mono fun H hH => hH 0)
    have h1 : Tendsto (fun s => (μ.map (ev 0)) (Rk BX s)) atTop
        (𝓝 ((μ.map (ev 0)) (⋂ s, Rk BX s))) :=
      tendsto_measure_iInter_atTop (fun s => (measurableSet_Rk s).nullMeasurableSet)
        (fun s s' hs Y ⟨V, hV, hVs⟩ => ⟨V, hV, hVs.mono hs⟩) ⟨0, measure_ne_top _ _⟩
    have h2 : (μ.map (ev 0)) (⋂ s, Rk BX s) = 0 := by
      refine measure_mono_null (fun Y hY => ?_) (ae_iff.1 hR)
      rintro ⟨s, hs⟩
      obtain ⟨V, hV, hVs⟩ := Set.mem_iInter.1 hY s
      exact hs V hV hVs
    rw [h2] at h1
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    exact squeeze_zero DR_nonneg (fun s => DR_le hst) h3

end DZ
end Kol
