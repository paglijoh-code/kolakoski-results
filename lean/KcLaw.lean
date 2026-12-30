import KcTower
import FLMass

/-! `results/measures/keane-criteria`, Section 2.2: the maps on ergodic laws, Lemma 3(c). -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG Kol.DZ.Ray Kol.Aer Set MeasureTheory Filter Topology
open Kol.FL (Gd nuP)
open Kol.OM (cpl Dz_cpl cpl_cpl exists_rs_eq)
open scoped ENNReal
variable {x y z : ℤ → Bool} {μ ξ η m : Measure (ℤ → Bool)} {Φ Ψ : (ℤ → Bool) → ℤ → Bool}

/-! ### The law seen from the roots -/

/-- `ξ(· | B₂)`. -/
noncomputable def rb (ξ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) := (ξ B2)⁻¹ • ξ.restrict B2

lemma rb_apply (ξ : Measure (ℤ → Bool)) (E : Set (ℤ → Bool)) :
    rb ξ E = (ξ B2)⁻¹ * ξ (B2 ∩ E) := by
  rw [rb, smul_apply, Measure.restrict_apply' meas_B2, smul_eq_mul, inter_comm]

/-- Every law is the tower over its restriction to the roots. -/
theorem Tw_restrict (hξ : ξ ∈ MX) : Tw (ξ.restrict B2) = ξ := by
  refine Measure.ext fun E hE => ?_
  rw [Tw_apply hE]
  set G : ℕ → Set (ℤ → Bool) := fun j => zsh (-(j : ℤ)) ⁻¹' (B2 ∩ {z | j < tm z}) ∩ E with hG
  have mG j : MeasurableSet (G j) := (measurable_zsh _ (meas_B2.inter (meas_lt j))).inter hE
  have e j : ξ.restrict B2 ({z | j < tm z} ∩ zsh (j : ℤ) ⁻¹' E) = ξ (G j) := by
    rw [Measure.restrict_apply' meas_B2, ← mp_meas hξ.2.1 j (mG j)]
    congr 1; ext z
    simp only [hG, mem_inter_iff, Set.mem_preimage, zsh_zsh, neg_add_cancel, zsh_zero]
    tauto
  rw [Finset.sum_congr rfl fun j _ => e j, ← measure_biUnion_finset _ fun j _ => mG j]
  · refine measure_congr ?_
    filter_upwards [ae_Xs hξ] with x hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, -, h⟩ := mem_iUnion₂.1 h; exact h.2
    · obtain ⟨j, h1, h2⟩ := above hx
      have := (tm_le (zsh (-(j : ℤ)) x)).2
      exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), ⟨h1, h2⟩, h⟩
  · have key (i j : ℕ) (hij : i < j) (x) (h : x ∈ G i) (h' : x ∈ G j) : False := by
      refine no_return h'.1.1 (i := j - i) (by omega) ?_ ?_
      · have : j < tm (zsh (-(j : ℤ)) x) := h'.1.2
        omega
      · rw [zsh_zsh, show ((j - i : ℕ) : ℤ) + -(j : ℤ) = -(i : ℤ) by omega]; exact h.1.1
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun x h h' => ?_
    rcases Nat.lt_or_gt_of_ne hij with c | c
    · exact key i j c x h h'
    · exact key j i c x h' h

lemma Tw_univ_le : Tw m univ ≤ 4 * m univ := by
  rw [Tw_apply .univ]
  refine (Finset.sum_le_card_nsmul _ _ (m univ) fun j _ => measure_mono (subset_univ _)).trans ?_
  simp

lemma le_Tw_univ (h : m B2ᶜ = 0) : m univ ≤ Tw m univ := by
  rw [← Tw_root h .univ]; exact measure_mono (subset_univ _)

lemma B2_pos (hξ : ξ ∈ MX) : ξ B2 ≠ 0 := by
  intro h
  have := MX.prob hξ
  have a := Tw_univ_le (m := ξ.restrict B2)
  rw [Tw_restrict hξ, measure_univ, Measure.restrict_apply_univ, h] at a
  simp at a

lemma rb_prob (hξ : ξ ∈ MX) : IsProbabilityMeasure (rb ξ) := by
  have := MX.prob hξ
  exact ⟨by rw [rb_apply, inter_univ, ENNReal.inv_mul_cancel (B2_pos hξ) (measure_ne_top _ _)]⟩

lemma rb_null (ξ : Measure (ℤ → Bool)) : rb ξ B2ᶜ = 0 := by
  rw [rb_apply, inter_compl_self, measure_empty, mul_zero]

lemma Tw_smul (c : ℝ≥0∞) : Tw (c • m) = c • Tw m := by
  refine Measure.ext fun E hE => ?_
  rw [Tw_apply hE, smul_apply, Tw_apply hE, smul_eq_mul, Finset.mul_sum]
  rfl

/-- **A law is determined by its restriction to the roots.** -/
theorem rb_inj (hξ : ξ ∈ MX) (hη : η ∈ MX) (h : rb ξ = rb η) : ξ = η := by
  have p1 := MX.prob hξ
  have p2 := MX.prob hη
  have a := congrArg Tw h
  rw [rb, rb, Tw_smul, Tw_smul, Tw_restrict hξ, Tw_restrict hη] at a
  have b := congrArg (fun q : Measure (ℤ → Bool) => q univ) a
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one] at b
  rw [b] at a
  have c0 : (η B2)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have c1 : (η B2)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (B2_pos hη)
  refine Measure.ext fun E _ => ?_
  have := congrArg (fun q : Measure (ℤ → Bool) => q E) a
  simp only [smul_apply, smul_eq_mul] at this
  exact (ENNReal.mul_right_inj c0 c1).1 this

/-! ### Maps on laws -/

/-- A map on the roots which commutes with the block shift, respects orbits and preserves `ν`. -/
structure Good (Φ : (ℤ → Bool) → ℤ → Bool) : Prop where
  meas : Measurable Φ
  mem : ∀ z ∈ B2, Φ z ∈ B2
  comm : ∀ z ∈ B2, Φ (S2 z) = S2 (Φ z)
  orb : ∀ z ∈ B2, ∀ a : ℤ, zsh a z ∈ B2 → ∃ b, Φ (zsh a z) = zsh b (Φ z)
  law : ∀ E, MeasurableSet E → nu (B2 ∩ Φ ⁻¹' E) = nu (B2 ∩ E)

/-- The law `Φξ`, with `(Φξ)(· | B₂) = Φ_* (ξ(· | B₂))`. -/
noncomputable def La (Φ : (ℤ → Bool) → ℤ → Bool) (ξ : Measure (ℤ → Bool)) :
    Measure (ℤ → Bool) := (Tw ((rb ξ).map Φ) univ)⁻¹ • Tw ((rb ξ).map Φ)

lemma map_null (hΦ : Good Φ) (ξ : Measure (ℤ → Bool)) : (rb ξ).map Φ B2ᶜ = 0 := by
  rw [Measure.map_apply hΦ.meas meas_B2.compl]
  refine measure_mono_null (fun z hz => ?_) (rb_null ξ)
  exact fun h => hz (hΦ.mem z h)

lemma map_prob (hΦ : Good Φ) (hξ : ξ ∈ MX) : IsProbabilityMeasure ((rb ξ).map Φ) := by
  have := rb_prob hξ
  exact ⟨by rw [Measure.map_apply hΦ.meas .univ, Set.preimage_univ, measure_univ]⟩

lemma mass (hΦ : Good Φ) (hξ : ξ ∈ MX) :
    Tw ((rb ξ).map Φ) univ ≠ 0 ∧ Tw ((rb ξ).map Φ) univ ≠ ∞ := by
  have := map_prob hΦ hξ
  have a := le_Tw_univ (map_null hΦ ξ)
  have b := Tw_univ_le (m := (rb ξ).map Φ)
  rw [this.measure_univ] at a b
  exact ⟨fun h => by rw [h] at a; simp at a, ne_top_of_le_ne_top (by simp) b⟩

lemma map_S2 (hΦ : Good Φ) (hξ : ξ ∈ MX) {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    (rb ξ).map Φ (S2 ⁻¹' E) = (rb ξ).map Φ E := by
  have := MX.prob hξ
  rw [Measure.map_apply hΦ.meas (meas_S2 hE), Measure.map_apply hΦ.meas hE, rb_apply, rb_apply,
    ← root_inv hξ.2.1 (hΦ.meas hE)]
  congr 2; ext z
  refine and_congr_right fun h => ?_
  simp only [Set.mem_preimage]; rw [hΦ.comm z h]

theorem La_mem (hΦ : Good Φ) (hξ : ξ ∈ MX) : La Φ ξ ∈ MX := by
  have := map_prob hΦ hξ
  obtain ⟨a, b⟩ := mass hΦ hξ
  refine ⟨⟨by rw [La, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel a b]⟩, ?_, ?_⟩
  · exact (Tw_inv fun E hE => map_S2 hΦ hξ hE).smul_measure _
  · rw [La, smul_apply, Tw_Xs (map_null hΦ ξ), smul_zero]

/-- **The defining property of `Φξ`.** -/
theorem rb_La (hΦ : Good Φ) (hξ : ξ ∈ MX) : rb (La Φ ξ) = (rb ξ).map Φ := by
  have := map_prob hΦ hξ
  obtain ⟨a, b⟩ := mass hΦ hξ
  refine Measure.ext fun E hE => ?_
  have n := map_null hΦ ξ
  have w := Tw_root n .univ
  rw [inter_univ, this.measure_univ] at w
  rw [rb_apply, La, smul_apply, smul_apply, Tw_root n hE, w, smul_eq_mul, smul_eq_mul, mul_one,
    inv_inv, ← mul_assoc, ENNReal.mul_inv_cancel a b, one_mul]

lemma La_eq (hΦ : Good Φ) (hξ : ξ ∈ MX) (hη : η ∈ MX) (h : rb η = (rb ξ).map Φ) : η = La Φ ξ :=
  rb_inj hη (La_mem hΦ hξ) (h.trans (rb_La hΦ hξ).symm)

theorem La_ergodic (hΦ : Good Φ) (h : Gd ξ) : Ergodic (zsh 1) (La Φ ξ) := by
  have hM := La_mem hΦ h.1
  refine erg_mk hM.2.1 fun T hT hfT => ?_
  have iT : FG.Inv T := ⟨hT, hfT⟩
  set A : Set (ℤ → Bool) := {x | ∃ a : ℤ, zsh a x ∈ B2 ∩ Φ ⁻¹' T}
  have mA : MeasurableSet A := by
    have : A = ⋃ a : ℤ, zsh a ⁻¹' (B2 ∩ Φ ⁻¹' T) := by ext; simp [A]
    rw [this]
    exact .iUnion fun a => measurable_zsh a (meas_B2.inter (hΦ.meas hT))
  have iA : FG.Inv A := by
    refine ⟨mA, ?_⟩
    ext x
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a + 1, by rwa [zsh_zsh] at ha⟩
    · rintro ⟨a, ha⟩; exact ⟨a - 1, by rwa [zsh_zsh, sub_add_cancel]⟩
  have tw {U : Set (ℤ → Bool)} (hU : MeasurableSet U) (u : FG.Inv U)
      (h0 : ξ (B2 ∩ Φ ⁻¹' U) = 0) : La Φ ξ U = 0 := by
    rw [La, smul_apply, Tw_apply hU, Finset.sum_eq_zero, smul_zero]
    intro j _
    refine measure_mono_null (t := U) (fun z hz => (u.iff j z).1 hz.2) ?_
    rw [Measure.map_apply hΦ.meas hU, rb_apply, h0, mul_zero]
  rcases erg_or h.2 iA with e | e
  · exact .inl (tw hT iT (measure_mono_null
      (fun z (hz : z ∈ B2 ∩ Φ ⁻¹' T) => (⟨0, by rwa [zsh_zero]⟩ : z ∈ A)) e))
  · refine .inr (tw hT.compl ⟨hT.compl, by rw [preimage_compl, hfT]⟩ (measure_mono_null ?_ e))
    rintro z ⟨hz, hz'⟩ ⟨a, ha, ha'⟩
    obtain ⟨b, hb⟩ := hΦ.orb z hz a ha
    rw [Set.mem_preimage, hb, iT.iff] at ha'
    exact hz' ha'

theorem La_good (hΦ : Good Φ) (h : Gd ξ) : Gd (La Φ ξ) := ⟨La_mem hΦ h.1, La_ergodic hΦ h⟩

/-! ### Lemma 3(c) -/

lemma lint_pair (n : Bool → Bool → Set (ℤ → Bool)) (hn : ∀ d e, MeasurableSet (n d e)) :
    nu.real (B2 ∩ {z | Dz (Dz z) ∈ n (Dz z 0) (z 0)}) =
      1/9 * (nu.real (n false false) + nu.real (n false true) + nu.real (n true false) +
        nu.real (n true true)) := by
  have one (d e : Bool) : nu.real (B2 ∩ {z | Dz (Dz z) ∈ n (Dz z 0) (z 0)} ∩
      {z | Dz z 0 = d} ∩ {z | z 0 = e}) = 1/9 * nu.real (n d e) := by
    have a := Dk.start_letter (hn d e) d
    have b := Dk.start_letter ((measurableSet_Bs.inter (measurable_Dz (hn d e))).inter
      (Dk.meas_at0 d)) e
    rw [a] at b
    rw [show 1/9 * nu.real (n d e) = 1/3 * (1/3 * nu.real (n d e)) by ring, ← b]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs nu_mem] with z hz
    change ((((z ∈ Xs ∧ IsRS z 0 ∧ IsRS (Dz z) 0) ∧ Dz (Dz z) ∈ n (Dz z 0) (z 0)) ∧ Dz z 0 = d) ∧
      z 0 = e) ↔ ((IsRS z 0 ∧ ((IsRS (Dz z) 0 ∧ Dz (Dz z) ∈ n d e) ∧ Dz z 0 = d)) ∧ z 0 = e)
    constructor
    · rintro ⟨⟨⟨⟨-, h1, h2⟩, h3⟩, rfl⟩, rfl⟩; exact ⟨⟨h1, ⟨h2, h3⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨h1, ⟨h2, h3⟩, rfl⟩, rfl⟩; exact ⟨⟨⟨⟨hz, h1, h2⟩, h3⟩, rfl⟩, rfl⟩
  have m1 (d : Bool) : MeasurableSet {z : ℤ → Bool | Dz z 0 = d} :=
    measurable_Dz (measurableSet_letter d)
  have m2 (d : Bool) : MeasurableSet {z : ℤ → Bool | z 0 = d} := measurableSet_letter d
  have sp (U : Set (ℤ → Bool)) (f : (ℤ → Bool) → Bool)
      (hf : ∀ d, MeasurableSet {z | f z = d}) :
      nu.real U = nu.real (U ∩ {z | f z = false}) + nu.real (U ∩ {z | f z = true}) := by
    rw [← measureReal_inter_add_sdiff (s := U) (hf false)]
    congr 2; ext z
    simp only [Set.mem_sdiff, mem_inter_iff, Set.mem_ofPred_eq, Bool.not_eq_false]
  rw [sp _ (fun z => Dz z 0) m1, sp (_ ∩ {z | Dz z 0 = false}) (fun z => z 0) m2,
    sp (_ ∩ {z | Dz z 0 = true}) (fun z => z 0) m2, one, one, one, one]
  ring

/-- **Lemma 3(c)**: given a root, the second derivative has law `ν` and the two letters are
independent of it and of each other, and uniform. -/
theorem three_c {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (d e : Bool) :
    nu.real (B2 ∩ {z | Dz (Dz z) ∈ E ∧ Dz z 0 = d ∧ z 0 = e}) = 1/9 * nu.real E := by
  have h := lint_pair (fun d' e' => if d' = d ∧ e' = e then E else ∅) fun d' e' => by
    split_ifs; exacts [hE, .empty]
  have s : {z : ℤ → Bool | Dz (Dz z) ∈ E ∧ Dz z 0 = d ∧ z 0 = e} =
      {z | Dz (Dz z) ∈ if Dz z 0 = d ∧ z 0 = e then E else ∅} := by
    ext z; simp only [Set.mem_ofPred_eq]
    split_ifs with c <;> simp [c]
  rw [s, h]
  cases d <;> cases e <;> simp

theorem nu_B2 : nu.real B2 = 4/9 := by
  have h := lint_pair (fun _ _ => univ) fun _ _ => .univ
  simp only [mem_univ, probReal_univ, Set.ofPred_true, inter_univ] at h
  rw [h]; norm_num

/-- A map given by a `ν`-preserving map and a bijection of the letters preserves `ν` on the
roots. -/
lemma pres (θ : (ℤ → Bool) → ℤ → Bool) (hθ : Measurable θ) (hn : nu.map θ = nu)
    (σ : Bool × Bool ≃ Bool × Bool) (h : ∀ z ∈ B2, Φ z ∈ B2 ∧ (Dz (Φ z) 0, Φ z 0) = σ (Dz z 0, z 0) ∧
      Dz (Dz (Φ z)) = θ (Dz (Dz z))) {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    nu (B2 ∩ Φ ⁻¹' E) = nu (B2 ∩ E) := by
  set F : Bool × Bool → Set (ℤ → Bool) := fun p => {x | lf p.2 (lf p.1 x) ∈ E} with hF
  have mF p : MeasurableSet (F p) := ((measurable_lf p.2).comp (measurable_lf p.1)) hE
  have back {z} (hz : z ∈ B2) : lf (z 0) (lf (Dz z 0) (Dz (Dz z))) = z := by
    rw [lf_Dz (mem_Q hz).2.1, lf_Dz (mem_Q hz).1]
  have a : B2 ∩ E = B2 ∩ {z | Dz (Dz z) ∈ F (Dz z 0, z 0)} := by
    ext z; refine and_congr_right fun hz => ?_
    change z ∈ E ↔ lf (z 0) (lf (Dz z 0) (Dz (Dz z))) ∈ E
    rw [back hz]
  have b : B2 ∩ Φ ⁻¹' E = B2 ∩ {z | Dz (Dz z) ∈ θ ⁻¹' F (σ (Dz z 0, z 0))} := by
    ext z; refine and_congr_right fun hz => ?_
    obtain ⟨h1, h2, h3⟩ := h z hz
    change Φ z ∈ E ↔ θ (Dz (Dz z)) ∈ F (σ (Dz z 0, z 0))
    rw [← h2, ← h3]
    change _ ↔ lf (Φ z 0) (lf (Dz (Φ z) 0) (Dz (Dz (Φ z)))) ∈ E
    rw [back h1]
  have c p : nu.real (θ ⁻¹' F p) = nu.real (F p) := by
    rw [measureReal_def, ← Measure.map_apply hθ (mF p), hn, measureReal_def]
  have q (f : Bool × Bool → ℝ) : f (false, false) + f (false, true) + f (true, false) +
      f (true, true) = ∑ p, f p := by
    rw [Fintype.sum_prod_type]; simp; ring
  refine (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1 ?_
  rw [a, b, lint_pair (fun d e => θ ⁻¹' F (σ (d, e))) fun _ _ => hθ (mF _),
    lint_pair (fun d e => F (d, e)) fun _ _ => mF _]
  simp only [c]
  rw [q fun p => nu.real (F (σ p)), q fun p => nu.real (F p), Equiv.sum_comp σ fun p => nu.real (F p)]

end Kol.Kc
