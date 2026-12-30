import EbBase

/-! equal-types-phases, Lemma M: the share does not grow with n and does not fall when H grows. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {x y : ℤ → Bool} {η : Law} {q n m H K : ℕ}

/-- The share at the site z of an H-cell, computed inside a larger K-cell: the first site of the
H-cell is added to the data that are kept fixed. -/
lemma Dn_sub (q : ℕ) (n : ℕ) (h : H ≤ K) (hx : x ∈ Xs) {z : ℤ} (hz : tl K x ≤ z ∧ z < th K x) :
    Dn q n H (zsh z x) = rat (Finset.Ico (tl K x) (th K x))
      (fun w => (w+tl H (zsh w x),Sr.FF n (zsh w x))) (pz q (tl K x) x) z (pz q (tl K x) x z) := by
  classical
  have hy := zsh_mem_Xs hx z
  have T := tl_nonpos_th_pos H hy
  have a := Sr.tile_le h hy
  have b := tile_zsh K hx hz
  have inj : Function.Injective fun u : ℤ => u+z := add_left_injective _
  have st : ∀ w, tl K x ≤ w ∧ w < th K x → w+tl H (zsh w x) = z+tl H (zsh z x) →
      tl H (zsh z x) ≤ w-z ∧ w-z < th H (zsh z x) := fun w hw e => by
    have hw' := zsh_mem_Xs hx w
    have T' := tl_nonpos_th_pos H hw'
    have c := tile_zsh H hw' (z := tl H (zsh w x)) ⟨le_rfl,by omega⟩
    have d := tile_zsh H hy (z := tl H (zsh z x)) ⟨le_rfl,by omega⟩
    rw [zsh_zsh,add_comm] at c d
    rw [e] at c
    omega
  have key : ∀ (r : ℤ → Prop) [DecidablePred r],
      (Finset.Ico (tl K x) (th K x)).filter (fun w =>
        ((w+tl H (zsh w x),Sr.FF n (zsh w x)) : ℤ × List Bool × ℤ) = (z+tl H (zsh z x),Sr.FF n (zsh z x)) ∧ r w) =
      ((Finset.Ico (tl H (zsh z x)) (th H (zsh z x))).filter fun u =>
        Sr.FF n (zsh u (zsh z x)) = Sr.FF n (zsh 0 (zsh z x)) ∧ r (u+z)).image fun u => u+z := by
    intro r _
    ext w
    rw [Finset.mem_filter,Finset.mem_Ico,Finset.mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨hw,⟨e1,e2⟩,e3⟩
      refine ⟨w-z,?_,by ring⟩
      rw [Finset.mem_filter,Finset.mem_Ico,zsh_zsh,zsh_zero,sub_add_cancel]
      exact ⟨st w hw e1,e2,e3⟩
    · rintro ⟨u,hu,rfl⟩
      rw [Finset.mem_filter,Finset.mem_Ico,zsh_zsh,zsh_zero] at hu
      obtain ⟨h1,h2,h3⟩ := hu
      have c := tile_zsh H hy h1
      rw [zsh_zsh] at c
      exact ⟨by omega,⟨by omega,h2⟩,h3⟩
  have ph : ∀ u, tl H (zsh z x) ≤ u ∧ u < th H (zsh z x) →
      (pz q (tl H (zsh z x)) (zsh z x) u = pz q (tl H (zsh z x)) (zsh z x) 0 ↔
        pz q (tl K x) x (u+z) = pz q (tl K x) x z) := fun u hu => by
    unfold pz
    rw [rn_zsh,rn_zsh,zero_add,rn_add (a := tl K x) (b := tl H (zsh z x)+z) (c := u+z) (by omega) (by omega) x,
      rn_add (a := tl K x) (b := tl H (zsh z x)+z) (c := z) (by omega) (by omega) x,
      Nat.cast_add,Nat.cast_add,add_right_inj]
  unfold Dn rat
  have k1 := key fun w => pz q (tl K x) x w = pz q (tl K x) x z
  have k2 := key fun _ => True
  simp only [and_true] at k2
  rw [k1,k2,Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]
  congr 2
  congr 1
  refine Finset.filter_congr fun u hu => and_congr_right fun _ => ph u (Finset.mem_Ico.1 hu)

/-- Lemma M (1) on one tile. -/
lemma mono_n (h : n ≤ m) (hx : x ∈ Xs) : tileAvg H (Dn q n H) x ≤ tileAvg H (Dn q m H) x := by
  classical
  unfold tileAvg
  refine div_le_div_of_nonneg_right ?_ (ln_pos H hx).le
  rw [Finset.sum_congr rfl fun z hz => Dn_sub q n le_rfl hx (Finset.mem_Ico.1 hz),
    Finset.sum_congr rfl fun z hz => Dn_sub q m le_rfl hx (Finset.mem_Ico.1 hz)]
  refine refine_le fun z hz w hw e => ?_
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  obtain ⟨a,b⟩ := Sr.key_down h (zsh_mem_Xs hx w) (zsh_mem_Xs hx z) (congrArg Prod.fst e2) (congrArg Prod.snd e2)
  exact Prod.ext e1 (Prod.ext a b)

/-- Lemma M (2) on one tile. -/
lemma mono_H (h : H ≤ K) (hx : x ∈ Xs) : tileAvg K (Dn q n K) x ≤ tileAvg K (Dn q n H) x := by
  classical
  unfold tileAvg
  refine div_le_div_of_nonneg_right ?_ (ln_pos K hx).le
  rw [Finset.sum_congr rfl fun z hz => Dn_sub q n le_rfl hx (Finset.mem_Ico.1 hz),
    Finset.sum_congr rfl fun z hz => Dn_sub q n h hx (Finset.mem_Ico.1 hz)]
  refine refine_le fun z hz w hw e => ?_
  obtain ⟨-,e2⟩ := Prod.mk.inj e
  have a := (tile_zsh K hx (Finset.mem_Ico.1 hz)).1
  have b := (tile_zsh K hx (Finset.mem_Ico.1 hw)).1
  exact Prod.ext (by change w+_ = z+_; omega) e2

lemma measurable_FF (n : ℕ) : Measurable[_,⊤] (Sr.FF n) := by
  classical
  let : MeasurableSpace (List Bool × ℤ) := ⊤
  refine measurable_to_countable' fun ⟨v,t⟩ => ?_
  change MeasurableSet {x | Sr.FF n x = (v,t)}
  convert (measurableSet_kz_eq n v).inter (measurable_tl n (measurableSet_singleton t)) using 1
  ext x; exact Prod.mk_inj

lemma measurable_pz (q : ℕ) (a z : ℤ) : Measurable fun x => pz q a x z :=
  (Measurable.of_discrete (f := fun i : ℕ => (i : ZMod (2^q)))).comp (measurable_rn a z)

lemma measurable_Dn (q n H : ℕ) : Measurable (Dn q n H) := by
  classical
  have c : ∀ {r : ℤ → (ℤ → Bool) → Prop} [∀ z x, Decidable (r z x)] (_ : ∀ z, MeasurableSet {x | r z x}) (a b : ℤ),
      Measurable fun x => (((Finset.Ico a b).filter fun z => r z x).card : ℝ) := fun {r} _ hr a b => by
    have : (fun x => (((Finset.Ico a b).filter fun z => r z x).card : ℝ)) =
        fun x => ∑ z ∈ Finset.Ico a b, if r z x then (1:ℝ) else 0 := by
      funext x; rw [Finset.card_filter]; push_cast; rfl
    rw [this]
    exact Finset.measurable_fun_sum _ fun z _ => Measurable.ite (hr z) measurable_const measurable_const
  have f : ∀ z, MeasurableSet {x | Sr.FF n (zsh z x) = Sr.FF n (zsh 0 x)} := fun z => by
    let : MeasurableSpace (List Bool × ℤ) := ⊤
    exact Kol.Od.meas_eq ((measurable_FF n).comp (measurable_zsh z)) ((measurable_FF n).comp (measurable_zsh 0))
  refine Measurable.div ?_ ?_
  · refine measurable_at (F := fun a x => (((Finset.Ico a (th H x)).filter fun z =>
      Sr.FF n (zsh z x) = Sr.FF n (zsh 0 x) ∧ pz q a x z = pz q a x 0).card : ℝ)) (fun a => ?_) (measurable_tl H)
    refine measurable_at (F := fun b x => (((Finset.Ico a b).filter fun z =>
      Sr.FF n (zsh z x) = Sr.FF n (zsh 0 x) ∧ pz q a x z = pz q a x 0).card : ℝ)) (fun b => ?_) (measurable_th H)
    exact c (fun z => (f z).inter (Kol.Od.meas_eq (measurable_pz q a z) (measurable_pz q a 0))) a b
  · refine measurable_at (F := fun a x => (((Finset.Ico a (th H x)).filter fun z =>
      Sr.FF n (zsh z x) = Sr.FF n (zsh 0 x)).card : ℝ)) (fun a => ?_) (measurable_tl H)
    refine measurable_at (F := fun b x => (((Finset.Ico a b).filter fun z =>
      Sr.FF n (zsh z x) = Sr.FF n (zsh 0 x)).card : ℝ)) (fun b => ?_) (measurable_th H)
    exact c f a b

lemma Dn_int [IsFiniteMeasure η] (q n H : ℕ) : Integrable (Dn q n H) η :=
  .of_bound (measurable_Dn q n H).aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Dn_nonneg q n H x)]; exact Dn_le q n H x)

lemma Dn_abs (q n H : ℕ) (x : ℤ → Bool) : |Dn q n H x| ≤ 1 := by
  rw [abs_of_nonneg (Dn_nonneg q n H x)]; exact Dn_le q n H x

/-- A law gives a bounded function and its mean over the tile of site 0 the same mean. -/
lemma avg_int (h : η ∈ MX) (K : ℕ) {f : (ℤ → Bool) → ℝ} (m : Measurable f) (b : ∀ x, |f x| ≤ 1) :
    ∫ x, tileAvg K f x ∂η = ∫ x, f x ∂η := by
  have := integral_tileAvg_mul h K m measurable_const b (g := fun _ => 1) (N := 1) (fun _ => by norm_num)
    fun _ _ _ _ _ => rfl
  simpa only [mul_one] using this

lemma avg_integrable (h : η ∈ MX) (K : ℕ) {f : (ℤ → Bool) → ℝ} (m : Measurable f) (b : ∀ x, |f x| ≤ 1) :
    Integrable (tileAvg K f) η := by
  have := MX.prob h
  exact .of_bound (measurable_tileAvg K m).aestronglyMeasurable 1 (by
    filter_upwards [ae_Xs h] with x hx
    rw [Real.norm_eq_abs]; exact tileAvg_abs_le K b hx)

/-- (2.3): the share is 1 minus the mean of the complementary share. -/
theorem phi_eq (h : η ∈ MX) (q : ℕ) (k : n ≤ H) : phi q n H η = 1-∫ x, Dn q n H x ∂η := by
  have := MX.prob h
  rw [phi,integral_congr_ae (g := fun x => 1-Dn q n H x) (by
    filter_upwards [ae_Xs h] with x hx using Fi_eq q k hx),
    integral_sub (integrable_const _) (Dn_int q n H),integral_const,probReal_univ,one_smul]

/-- **Lemma M** (1). -/
theorem lemma_M_one (h : η ∈ MX) (q : ℕ) (k : n ≤ m) (l : m ≤ H) : phi q m H η ≤ phi q n H η := by
  rw [phi_eq h q l,phi_eq h q (k.trans l),← avg_int h H (measurable_Dn q m H) (Dn_abs q m H),
    ← avg_int h H (measurable_Dn q n H) (Dn_abs q n H)]
  refine sub_le_sub_left (integral_mono_ae (avg_integrable h H (measurable_Dn q n H) (Dn_abs q n H))
    (avg_integrable h H (measurable_Dn q m H) (Dn_abs q m H)) ?_) _
  filter_upwards [ae_Xs h] with x hx using mono_n k hx

/-- **Lemma M** (2). -/
theorem lemma_M_two (h : η ∈ MX) (q : ℕ) (k : n ≤ H) (l : H ≤ K) : phi q n H η ≤ phi q n K η := by
  rw [phi_eq h q k,phi_eq h q (k.trans l),← avg_int h K (measurable_Dn q n H) (Dn_abs q n H),
    ← avg_int h K (measurable_Dn q n K) (Dn_abs q n K)]
  refine sub_le_sub_left (integral_mono_ae (avg_integrable h K (measurable_Dn q n K) (Dn_abs q n K))
    (avg_integrable h K (measurable_Dn q n H) (Dn_abs q n H)) ?_) _
  filter_upwards [ae_Xs h] with x hx using mono_H l hx

#print axioms lemma_M_one
#print axioms lemma_M_two
end Kol.Eb
