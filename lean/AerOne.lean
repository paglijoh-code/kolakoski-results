import AerInv

/-! Theorem 1 of `results/measures/almost-every-row`: under Dekking's law almost every point
contains every smooth word, or almost none does; and the first case is decided by the mirror image
of the first `n` letters. -/
namespace Kol.Aer
open Kol.TT Kol.TZ Kol.FG Kol.DZ Kol.DZ.Ray Kol.Dk Set MeasureTheory Filter Topology List
open Kol.OM (cpl Dz_cpl cpl_cpl Lg Fr Fx)
variable {x y z : ℤ → Bool} {p : (ℤ → Bool) → Prop}

/-- The word `w` occurs in `x`. -/
def Oc (x : ℤ → Bool) (w : List Bool) : Prop := ∃ a : ℤ, wd x a w.length = w

/-- `x` contains every smooth word. -/
def Full (x : ℤ → Bool) : Prop := ∀ w, DB.Smooth w → Oc x w

/-- With every word `x` contains its complement. -/
def Clo (x : ℤ → Bool) : Prop := ∀ w, Oc x w → Oc x (cw w)

lemma oc_ob (hx : x ∈ Xs) {w : List Bool} : w ∈ Lg (Ob (B := BX) ⟨x, hx⟩).1 ↔ Oc x w := mem_Lg_Ob

lemma Oc.infix {u v : List Bool} (h : Oc x v) (hu : u <:+: v) : Oc x u := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨A, C, rfl⟩ := hu
  rw [length_append, length_append, wd_add, wd_add] at ha
  exact ⟨_, (append_inj (append_inj ha (by simp)).1 (by simp)).2⟩

lemma oc_zsh {j : ℤ} {w : List Bool} : Oc (zsh j x) w ↔ Oc x w := by
  constructor
  · rintro ⟨a, h⟩; exact ⟨a + j, by rwa [wd_zsh] at h⟩
  · rintro ⟨a, h⟩; exact ⟨a - j, by rwa [wd_zsh, sub_add_cancel]⟩

lemma oc_DD (hx : x ∈ Xs) {w : List Bool} : Oc (DD x) w ↔ ∃ c, Oc x (Fr c w) := by
  have h := Ob_DZ1 (B := BX) ⟨x, hx⟩
  have e : Oc (DD x) w ↔ w ∈ Lg (Ob (DZ1 (B := BX) ⟨x, hx⟩)).1 :=
    (mem_Lg_Ob (x := DZ1 (B := BX) ⟨x, hx⟩)).symm
  rw [e, h, mem_Lg_T]
  exact exists_congr fun c => oc_ob hx

lemma Fr_reverse (c : Bool) (v : List Bool) :
    (Fr c v).reverse = Fr (c ^^ !v.length.bodd) v.reverse := by
  rw [Fr, Fr, Fx, Fx, reverse_cons, reverse_append, E_reverse, length_reverse]
  cases c <;> cases v.length.bodd <;> simp

lemma mir_DD (hx : x ∈ Xs) (h : Mir x) : Mir (DD x) := by
  intro w hw
  obtain ⟨c, hc⟩ := (oc_DD hx).1 hw
  have := h _ hc
  rw [Fr_reverse] at this
  exact (oc_DD hx).2 ⟨_, this⟩

lemma full_DD (hx : x ∈ Xs) (h : Full x) : Full (DD x) := by
  intro w hw
  have h1 : w ∈ Lg (T (full BX)).1 := by rw [T_full]; exact mem_Lg_Xs.2 hw
  obtain ⟨c, hc⟩ := mem_Lg_T.1 h1
  exact (oc_DD hx).2 ⟨c, h _ (mem_Lg_Xs.1 hc)⟩

/-! ### Measurability -/

lemma meas_oc (w : List Bool) : MeasurableSet {x | Oc x w} := by
  have : {x | Oc x w} = ⋃ a : ℤ, {x | wd x a w.length = w} := by ext; simp [Oc]
  rw [this]
  exact .iUnion fun a => measurableSet_wd a _ (· = w)

lemma meas_imp (f : List Bool → List Bool) : MeasurableSet {x | ∀ w, Oc x w → Oc x (f w)} := by
  have : {x | ∀ w, Oc x w → Oc x (f w)} = ⋂ w, ({x | Oc x w}ᶜ ∪ {x | Oc x (f w)}) := by
    ext; simp [imp_iff_not_or]
  rw [this]
  exact .iInter fun w => (meas_oc w).compl.union (meas_oc _)

lemma meas_mir : MeasurableSet {x | Mir x} := meas_imp List.reverse
lemma meas_clo : MeasurableSet {x | Clo x} := meas_imp cw
lemma meas_full : MeasurableSet {x | Full x} := by
  have : {x | Full x} = ⋂ w, ⋂ _ : DB.Smooth w, {x | Oc x w} := by ext; simp [Full]
  rw [this]
  exact .iInter fun w => .iInter fun _ => meas_oc w

/-! ### The zero–one law -/

/-- An event that passes to the derivative has probability 0 or 1. -/
theorem zero_one (hp : MeasurableSet {x | p x}) (h : ∀ x ∈ Xs, p x → p (DD x)) :
    (∀ᵐ x ∂nu, ¬ p x) ∨ ∀ᵐ x ∂nu, p x := by
  have hX : ∀ᵐ x ∂np, x ∈ Xs := (np_ae (p := (· ∈ Xs)) measurableSet_Xs).2 (ae_Xs nu_mem)
  rcases np_ergodic.ae_empty_or_univ_of_ae_le_preimage hp.nullMeasurableSet
    (by filter_upwards [hX] with x hx; exact h x hx) with e | e
  · left
    refine (np_ae hp.compl).1 ?_
    filter_upwards [e] with x hx hpx
    exact (hx.mp hpx : x ∈ (∅ : Set _))
  · right
    refine (np_ae hp).1 ?_
    filter_upwards [e] with x hx
    exact hx.mpr trivial

lemma not_both (h : ∀ᵐ x ∂nu, p x) (h' : ∀ᵐ x ∂nu, ¬ p x) : False := by
  obtain ⟨x, a, b⟩ := (h.and h').exists
  exact b a

/-! ### Null sets under the lifts and the involution -/

lemma lf_ae (h : ∀ᵐ x ∂nu, p x) (c : Bool) : ∀ᵐ y ∂nu, p (lf c y) := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null h
  have hE : MeasurableSet (lf c ⁻¹' N) := measurable_lf c h2
  have k := start_letter hE c
  have z : nu.real (Bs ∩ Dz ⁻¹' (lf c ⁻¹' N) ∩ at0 c) = 0 := by
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null_ae ?_ h3
    filter_upwards [ae_Xs nu_mem] with x hx hh
    obtain ⟨⟨a1, a2⟩, a3⟩ := hh
    have : lf c (Dz x) = x := lf_Dz ⟨hx, mem_Bs_iff.1 a1, a3⟩
    rw [Set.mem_preimage, Set.mem_preimage, this] at a2
    exact a2
  rw [z] at k
  have k' : nu.real (lf c ⁻¹' N) = 0 := by linarith
  rw [measureReal_eq_zero_iff] at k'
  refine measure_mono_null (fun y hy => ?_) k'
  exact h1 hy

lemma Dz_ae (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ x ∂nu, x ∈ Bs → p (Dz x) := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null h
  have k := start_mass h2
  rw [show nu.real N = 0 from (measureReal_eq_zero_iff (by finiteness)).2 h3, mul_zero, measureReal_eq_zero_iff] at k
  refine measure_mono_null (fun y hy => ?_) k
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hy
  obtain ⟨a, b⟩ := hy
  exact ⟨a, h1 b⟩

lemma cpl_ae (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ x ∂nu, p (cpl x) :=
  (⟨measurable_cpl', nu_cpl⟩ : MeasurePreserving cpl nu nu).quasiMeasurePreserving.ae h

theorem Iv_ae (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ x ∂nu, x ∈ B2 → p (Iv x) := by
  have q : ∀ d e, ∀ᵐ x ∂nu, x ∈ Bs → Dz x ∈ Bs → p (lf e (lf d (cpl (Dz (Dz x))))) :=
    fun d e => Dz_ae (Dz_ae (cpl_ae (lf_ae (lf_ae h e) d)))
  filter_upwards [ae_all_iff.2 fun d => ae_all_iff.2 (q d)] with x hx hB
  exact hx _ _ (mem_Bs_iff.2 hB.2.1) (mem_Bs_iff.2 hB.2.2)

/-! ### From mirror images to all words -/

lemma exists_B2 (hx : x ∈ Xs) : ∃ j, zsh j x ∈ B2 := by
  have hN := noTri_of_mem_Xs hx
  have hNy := noTri_hd hN
  have h0 := isRS_hd hN
  have h1 : DD x ∈ Xs := DD_mem_Xs hx
  refine ⟨rs (hd x) (st (DD x)) + st x, ?_⟩
  rw [← zsh_zsh]
  change zsh _ (hd x) ∈ B2
  refine ⟨zsh_mem_Xs (zsh_mem_Xs hx _) _, isRS_zsh.2 (by simpa using isRS_rs hNy h0 _), ?_⟩
  rw [Dz_shift hNy h0]
  exact isRS_hd (noTri_of_mem_Xs h1)

lemma clo_of_mir (h : ∀ᵐ x ∂nu, Mir x) : ∀ᵐ x ∂nu, Clo x := by
  have h1 : ∀ᵐ x ∂nu, x ∈ B2 → Clo x := by
    filter_upwards [h, Iv_ae h] with x a b hx w hw
    obtain ⟨t, ht⟩ := hw
    obtain ⟨s, hs⟩ := a.cpl_mem hx (b hx) t w.length
    refine ⟨s, ?_⟩
    rw [cw, length_map, hs, wd_cpl', ht]; rfl
  have h2 : ∀ᵐ x ∂nu, ∀ j : ℤ, zsh j x ∈ B2 → Clo (zsh j x) :=
    ae_all_iff.2 fun j => (mp_zsh nu_mem j).quasiMeasurePreserving.ae h1
  filter_upwards [h2, ae_Xs nu_mem] with x a hx w hw
  obtain ⟨j, hj⟩ := exists_B2 hx
  exact oc_zsh.1 (a j hj w (oc_zsh.2 hw))

/-- If a row and the rows above it are closed under complement, all tiles occur. -/
theorem tiles_of_sym {B : Base} (n : ℕ) : ∀ Y : Sh B, (∀ j < n, Sym (T^[j] Y).1) → Y ∈ Tl B n := by
  induction n with
  | zero =>
    intro Y _ c s hs
    obtain rfl := length_eq_zero_iff.1 hs
    obtain ⟨V, hV, h1, h2⟩ := exists_inB_zero Y
    have : c ∈ V := by cases c <;> assumption
    obtain ⟨a, b, rfl⟩ := append_of_mem this
    exact Lg_infix ⟨a, b, by simp [W, Wf]⟩ hV
  | succ n ih =>
    intro Y hY c s hs
    obtain ⟨u, b, rfl⟩ : ∃ u b, s = u ++ [b] := by
      rcases eq_nil_or_concat s with rfl | ⟨u, b, rfl⟩
      · simp at hs
      · exact ⟨u, b, concat_eq_append⟩
    have h := ih (T Y) (fun j hj => by
      rw [← Function.iterate_succ_apply]; exact hY _ (by omega)) c u (by simpa using hs)
    rw [W_snoc]
    refine Lg_infix ⟨[!b], [b ^^ (W c u).length.bodd], ?_⟩
      (Fr_mem_of_sym (by simpa using hY 0 (by omega)) h b)
    simp [Fr, Fx]

lemma full_of_clo (h : ∀ᵐ x ∂nu, Clo x) : ∀ᵐ x ∂nu, Full x := by
  have h1 : ∀ᵐ x ∂nu, ∀ n, Clo (DD^[n] x) := by
    refine ae_all_iff.2 fun n => ?_
    have m : MeasurableSet {x | Clo (DD^[n] x)} := measurable_DD.iterate n meas_clo
    exact (np_ae m).1 ((np_mp.iterate n).quasiMeasurePreserving.ae ((np_ae meas_clo).2 h))
  filter_upwards [h1, ae_Xs nu_mem] with x hc hx w hw
  have it (n : ℕ) : T^[n] (Ob (B := BX) ⟨x, hx⟩) = Ob (DZ1^[n] (⟨x, hx⟩ : BX.Z)) ∧
      (DZ1^[n] (⟨x, hx⟩ : BX.Z)).1 = DD^[n] x := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih.1, ← Ob_DZ1, ← ih.2]
      exact ⟨rfl, rfl⟩
  have hs (n : ℕ) : Sym (T^[n] (Ob (B := BX) ⟨x, hx⟩)).1 := by
    rw [(it n).1]
    refine sym_iff.2 fun w hw => ?_
    have := hc n w
    rw [← (it n).2] at this
    exact mem_Lg_Ob.2 (this (mem_Lg_Ob.1 hw))
  have e := eq_Xs_of_tiles (Y := Ob (B := BX) ⟨x, hx⟩) fun n =>
    ⟨n, le_rfl, tiles_of_sym n _ fun j _ => hs j⟩
  exact (oc_ob hx).1 (by rw [e]; exact mem_Lg_Xs.2 hw)

/-! ### Recurrence and Theorem 1 -/

/-- Almost every point is a row: every word that occurs occurs again arbitrarily far to the
right. -/
theorem ae_row : ∀ᵐ x ∂nu, ∀ w, Oc x w → ∀ N : ℤ, ∃ b ≥ N, wd x b w.length = w := by
  refine ae_all_iff.2 fun w => ?_
  have h := (mp_zsh nu_mem 1).conservative.ae_mem_imp_frequently_image_mem
    (measurableSet_wd 0 w.length (· = w)).nullMeasurableSet
  have h2 := ae_all_iff.2 fun j : ℤ => (mp_zsh nu_mem j).quasiMeasurePreserving.ae h
  filter_upwards [h2] with x hx
  rintro ⟨a, ha⟩ N
  have := hx a (by rwa [wd_zsh, zero_add])
  obtain ⟨n, hn, hw⟩ := frequently_atTop.1 this (N - a).toNat
  refine ⟨n + a, by omega, ?_⟩
  rwa [zsh_one_iterate, wd_zsh, wd_zsh, zero_add] at hw

/-- The event that the mirror image of the first `n` letters occurs. -/
def Mn (n : ℕ) : Set (ℤ → Bool) := {x | Oc x (wd x 0 n).reverse}

lemma meas_Mn (n : ℕ) : MeasurableSet (Mn n) := by
  have : Mn n = ⋃ w : List Bool, ({x | wd x 0 n = w} ∩ {x | Oc x w.reverse}) := by
    ext; simp [Mn]
  rw [this]
  exact .iUnion fun w => (measurableSet_wd 0 n (· = w)).inter (meas_oc _)

lemma anti_Mn : Antitone Mn := by
  refine antitone_nat_of_succ_le fun n x hx => ?_
  refine Oc.infix hx ?_
  rw [wd_add, reverse_append]
  exact (suffix_append _ _).isInfix

lemma mir_of_Mn (hr : ∀ w, Oc x w → ∀ N : ℤ, ∃ b ≥ N, wd x b w.length = w) (h : ∀ n, x ∈ Mn n) :
    Mir x := by
  intro w hw
  obtain ⟨b, hb, e⟩ := hr w hw 0
  refine Oc.infix (h (b.toNat + w.length)) (reverse_infix.2 ?_)
  rw [← e, length_wd, e]
  conv_lhs => rw [← e]
  exact wd_infix x (by omega) (by push_cast; omega)

/-- **Theorem 1 (mirror test).** Either almost every point contains every smooth word, and then the
mirror image of the first `n` letters occurs with probability 1 for all `n`; or almost no point
does, and then this probability tends to 0. -/
theorem theorem_one : ((∀ᵐ x ∂nu, Full x) ∧ ∀ n, nu.real (Mn n) = 1) ∨
    ((∀ᵐ x ∂nu, ¬ Full x) ∧ Tendsto (fun n => nu.real (Mn n)) atTop (𝓝 0)) := by
  rcases zero_one meas_full fun x hx => full_DD hx with h | h
  · right
    refine ⟨h, ?_⟩
    have t := tendsto_measure_iInter_atTop (μ := nu) (fun n => (meas_Mn n).nullMeasurableSet)
      anti_Mn ⟨0, measure_ne_top _ _⟩
    have z : nu (⋂ n, Mn n) = 0 := by
      have hm : ∀ᵐ x ∂nu, ¬ Mir x := by
        rcases zero_one meas_mir fun x hx => mir_DD hx with k | k
        · exact k
        · exact (not_both (full_of_clo (clo_of_mir k)) h).elim
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hm, ae_row] with x a b c
      exact a (mir_of_Mn b (mem_iInter.1 c))
    rw [z] at t
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  · left
    refine ⟨h, fun n => ?_⟩
    refine (congrArg ENNReal.toReal ((prob_compl_eq_zero_iff (meas_Mn n)).1 ?_)).trans ENNReal.toReal_one
    refine mem_ae_iff.1 ?_
    filter_upwards [h, ae_Xs nu_mem] with x a hx
    exact a _ (DB.smooth_reverse (hx 0 n))

/-- One positive lower bound for infinitely many `n` would answer the question. -/
theorem one_test {c : ℝ} (hc : 0 < c) (h : ∃ᶠ n in atTop, c ≤ nu.real (Mn n)) :
    ∀ᵐ x ∂nu, Full x := by
  rcases theorem_one with a | a
  · exact a.1
  · obtain ⟨n, h1, h2⟩ := (h.and_eventually (a.2.eventually_lt_const hc)).exists
    exact absurd h1 (not_le.2 h2)

end Kol.Aer
