import LlLock
import DkMass
import KolakoskiCore.FGNote

/-! limit-laws, Theorem 3: limit laws of K with finitely many ergodic components. -/
namespace Kol.Ll
open List Set MeasureTheory Kol.TT Kol.TZ Kol.FG Kol.DZ
open scoped Classical
open Kol.OM (cpl cpl_cpl MinSub)
open Kol.FS (Ms der dc_base Freq Per law_MX flip all_free)

variable {μ ξ : Measure (ℤ → Bool)} {F : Finset (Measure (ℤ → Bool))} {φ : ℝ}

/-- μ has finitely many ergodic components, and F is the set of these. -/
def Comps (μ : Measure (ℤ → Bool)) (F : Finset (Measure (ℤ → Bool))) : Prop :=
  (∀ ξ ∈ F, ξ ∈ MX ∧ Ergodic (zsh 1) ξ) ∧
    ∃ p : Measure (ℤ → Bool) → ENNReal, (∀ ξ ∈ F, p ξ ≠ 0) ∧ μ = ∑ ξ ∈ F, p ξ • ξ

lemma Comps.apply_zero (h : Comps μ F) {S : Set (ℤ → Bool)} : μ S = 0 ↔ ∀ ξ ∈ F, ξ S = 0 := by
  obtain ⟨-,p,p0,rfl⟩ := h
  rw [FunLike.coe_sum,Finset.sum_apply,Finset.sum_eq_zero_iff]
  refine forall₂_congr fun ξ hξ => ?_
  rw [smul_apply,smul_eq_mul,mul_eq_zero]
  exact or_iff_right (p0 ξ hξ)

lemma Comps.ac (h : Comps μ F) (hξ : ξ ∈ F) : ξ ≪ μ := fun _ hS => h.apply_zero.1 hS ξ hξ

/-- An ergodic law which is absolutely continuous with respect to μ is a component. -/
lemma Comps.mem_of_ac (h : Comps μ F) (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (a : ξ ≪ μ) :
    ξ ∈ F := by
  by_contra n
  have := MX.prob hξ
  have s : ∀ η ∈ F, ξ ⟂ₘ η := fun η hη => by
    have := MX.prob (h.1 η hη).1
    exact he.mutuallySingular_of_ne (h.1 η hη).2 fun e => n (e ▸ hη)
  choose! U mU U1 U2 using s
  have z : ξ (⋃ η ∈ F, U η) = 0 := (measure_biUnion_null_iff F.countable_toSet).2 U1
  have w : μ (⋃ η ∈ F, U η)ᶜ = 0 := h.apply_zero.2 fun η hη =>
    measure_mono_null (compl_subset_compl.2 (subset_biUnion_of_mem (u := U) hη)) (U2 η hη)
  have := measure_union_null z (a w)
  rw [union_compl_self,measure_univ] at this
  exact one_ne_zero this

lemma ac_P (h : μ ∈ PL) : Palm μ ≪ μ := by
  rw [BD.palm_eq]
  exact Measure.smul_absolutelyContinuous.trans (PL_le h).absolutelyContinuous

lemma ac_R (h : μ ∈ RA) : Palm μ ≪ μ ∧ μ ≪ Palm μ := by
  have L := RA_law h
  have M := law_MX OM.Yh_sub_Xs L
  have := L.1
  have b := RA_bounds h (rate_of_band band_hand (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)
  have key {S : Set (ℤ → Bool)} (hS : MeasurableSet S) : Palm μ S = 0 ↔ μ S = 0 := by
    rw [palm_null M hS,← A_cyl hS]
    have fA : IsFiniteMeasure (BD.A μ) := ⟨by rw [A_cyl .univ]; exact measure_lt_top _ _⟩
    rw [← measureReal_eq_zero_iff (μ := BD.A μ),← measureReal_eq_zero_iff (μ := μ)]
    have := b S
    constructor <;> intro e <;> rw [e] at this
    · have n := measureReal_nonneg (μ := μ) (s := S)
      linarith [this.1]
    · have n := measureReal_nonneg (μ := BD.A μ) (s := S)
      linarith [this.2]
  exact ⟨.mk fun S hS e => (key hS).2 e,.mk fun S hS e => (key hS).1 e⟩

/-- **Theorem 3(a).** The derivative maps F into F. -/
theorem three_a (hμ : μ ∈ MX) (a : Palm μ ≪ μ) (h : Comps μ F) (hξ : ξ ∈ F) : Palm ξ ∈ F :=
  h.mem_of_ac (MX.palm_mem (h.1 ξ hξ).1) (FG.palm_ergodic (h.1 ξ hξ).1 (h.1 ξ hξ).2)
    ((palm_ac (h.ac hξ) hμ (h.1 ξ hξ).1).trans a)

/-- **Theorem 3(a), case (R).** The derivative permutes F. -/
theorem three_a_perm (hμ : μ ∈ MX) (a : Palm μ ≪ μ) (a' : μ ≪ Palm μ) (h : Comps μ F) :
    BijOn Palm (F : Set (Measure (ℤ → Bool))) F := by
  have mt : MapsTo Palm (F : Set (Measure (ℤ → Bool))) F := fun ξ hξ => three_a hμ a h hξ
  have sj : SurjOn Palm (F : Set (Measure (ℤ → Bool))) F := by
    intro ξ hξ
    have hξ : ξ ∈ F := hξ
    by_contra n
    have := MX.prob (h.1 ξ hξ).1
    have s : ∀ η ∈ F, ξ ⟂ₘ Palm η := fun η hη => by
      have g := h.1 _ (three_a hμ a h hη)
      have := MX.prob g.1
      exact (h.1 ξ hξ).2.mutuallySingular_of_ne g.2 fun e => n ⟨η,hη,e.symm⟩
    choose! U mU U1 U2 using s
    have m : MeasurableSet (⋃ η ∈ F, U η)ᶜ :=
      (Finset.measurableSet_biUnion F fun η hη => mU η hη).compl
    have z : ξ (⋃ η ∈ F, U η) = 0 := (measure_biUnion_null_iff F.countable_toSet).2 U1
    have w : Palm μ (⋃ η ∈ F, U η)ᶜ = 0 := by
      rw [palm_null hμ m]
      refine h.apply_zero.2 fun η hη => (palm_null (h.1 η hη).1 m).1 ?_
      exact measure_mono_null (compl_subset_compl.2 (subset_biUnion_of_mem (u := U) hη)) (U2 η hη)
    have := measure_union_null z (h.ac hξ (a' w))
    rw [union_compl_self,measure_univ] at this
    exact one_ne_zero this
  exact ⟨mt,Finset.injOn_of_surjOn_of_card_le Palm mt sj le_rfl,sj⟩

lemma iter_F (m : ∀ ξ ∈ F, Palm ξ ∈ F) (hξ : ξ ∈ F) (n : ℕ) : Palm^[n] ξ ∈ F := by
  induction n with
  | zero => exact hξ
  | succ n ih => rw [Function.iterate_succ_apply']; exact m _ ih

/-- In a finite set the orbit repeats before |F| steps. -/
lemma repeats (m : ∀ ξ ∈ F, Palm ξ ∈ F) (hξ : ξ ∈ F) :
    ∃ q < F.card, ∃ p ≥ 1, Palm^[p] (Palm^[q] ξ) = Palm^[q] ξ := by
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (F.card+1)) (t := F) (by simp) (f := fun n => Palm^[n] ξ)
    fun n _ => iter_F m hξ n
  have key {i j : ℕ} (l : i < j) (hj : j < F.card+1) (e : Palm^[i] ξ = Palm^[j] ξ) :
      ∃ q < F.card, ∃ p ≥ 1, Palm^[p] (Palm^[q] ξ) = Palm^[q] ξ :=
    ⟨i,by omega,j-i,by omega,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le,e]⟩
  rcases lt_or_gt_of_ne ne with l | l
  · exact key l (Finset.mem_range.1 hj) e
  · exact key l (Finset.mem_range.1 hi) e.symm

/-- Two consecutive laws without the eigenvalue −1 on a cycle: the law is Dekking's. -/
theorem cycle_nu {η : Measure (ℤ → Bool)} (hη : η ∈ MX) (he : Ergodic (zsh 1) η) {p : ℕ}
    (p1 : 1 ≤ p) (per : Palm^[p] η = η) {j : ℕ} (h0 : ¬ Locked (Palm^[j] η))
    (h1 : ¬ Locked (Palm^[j+1] η)) : η = nu := by
  have g (n : ℕ) : Palm^[n] η ∈ MX ∧ Ergodic (zsh 1) (Palm^[n] η) := by
    induction n with
    | zero => exact ⟨hη,he⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨MX.palm_mem ih.1,FG.palm_ergodic ih.1 ih.2⟩
  have down (d : ℕ) : ∀ i, i+d = j → ¬ Locked (Palm^[i] η) ∧ ¬ Locked (Palm^[i+1] η) := by
    induction d with
    | zero => rintro i rfl; exact ⟨h0,h1⟩
    | succ d ih =>
      intro i hi
      obtain ⟨a,b⟩ := ih (i+1) (by omega)
      refine ⟨fun l => ?_,a⟩
      rw [Function.iterate_succ_apply'] at a
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at b
      exact lemma1_4 (g i).1 (g i).2 l a b
  obtain ⟨a,b⟩ := down j 0 (by omega)
  have perk (k : ℕ) : Palm^[k*p] η = η := by
    have : Function.IsPeriodicPt Palm p η := per
    exact this.const_mul k
  have all (i : ℕ) : ¬ Locked (Palm^[i] η) := by
    have down' (d : ℕ) : ∀ n i, i+d = n*p → ¬ Locked (Palm^[i] η) ∧ ¬ Locked (Palm^[i+1] η) := by
      induction d with
      | zero =>
        intro n i hi
        rw [add_zero] at hi
        rw [hi,Function.iterate_succ_apply',perk]
        exact ⟨a,b⟩
      | succ d ih =>
        intro n i hi
        obtain ⟨a,b⟩ := ih n (i+1) (by omega)
        refine ⟨fun l => ?_,a⟩
        rw [Function.iterate_succ_apply'] at a
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at b
        exact lemma1_4 (g i).1 (g i).2 l a b
    have : i ≤ i*p := Nat.le_mul_of_pos_right i p1
    exact (down' (i*p-i) i i (by omega)).1
  refine (lemma1_5 hη he fun i => (lemma1_3 (g i).1 (g i).2).2 ?_).1
  rw [← Function.iterate_succ_apply' Palm]
  exact all (i+1)

/-- Of two consecutive laws of a cycle one has the property: then at least half of them do. -/
lemma half_count {Q : ℕ → Prop} {p : ℕ} (per : ∀ i, Q (i+p) ↔ Q i) (h : ∀ i, Q i ∨ Q (i+1)) :
    p ≤ 2*((Finset.range p).filter Q).card := by
  let f (i : ℕ) : ℕ := if Q i then 1 else 0
  have e : ∑ i ∈ Finset.range p, f (i+1) = ∑ i ∈ Finset.range p, f i := by
    have a := Finset.sum_range_succ f p
    have b := Finset.sum_range_succ' f p
    have c : f p = f 0 := by
      have := per 0
      rw [zero_add] at this
      simp only [f,this]
    omega
  have t : ∑ _i ∈ Finset.range p, 1 ≤ ∑ i ∈ Finset.range p, (f i+f (i+1)) :=
    Finset.sum_le_sum fun i _ => by
      rcases h i with q | q <;> simp only [f,q,ite_true] <;> omega
  rw [Finset.sum_add_distrib,e,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at t
  rw [Finset.card_filter]
  change p ≤ 2*∑ i ∈ Finset.range p, f i
  omega

/-- If ν is a component then K contains every smooth word. -/
theorem all_smooth (hμ : μ ∈ DZ.Law FC.Yh) (h : Comps μ F) (hn : nu ∈ F) {w : List Bool}
    (hw : DB.Smooth w) : Tgt.IsFactor w := by
  have pos := Dk.m_pos hw
  by_contra no
  have z : nu FC.Yhᶜ = 0 := h.ac hn hμ.2.2
  have : nu (Dk.cyl w) = 0 := measure_mono_null (show Dk.cyl w ⊆ FC.Yhᶜ from fun x hx hy => by
    obtain ⟨p,e⟩ := hy 0 w.length
    exact no ⟨p,by rw [← e]; exact hx⟩) z
  rw [Dk.m,measureReal_def,this] at pos
  exact lt_irrefl _ pos

/-- **Theorem 3(b).** -/
theorem three_b (hμ : μ ∈ DZ.Law FC.Yh) (a : Palm μ ≪ μ) (h : Comps μ F) :
    (nu ∈ F ∧ Ergodic (zsh 1) nu ∧ ∀ w, DB.Smooth w → Tgt.IsFactor w) ∨
    ∀ ξ ∈ F, ∃ q < F.card, ∃ p ≥ 1, Palm^[p] (Palm^[q] ξ) = Palm^[q] ξ ∧
      (∀ j, Palm^[j] (Palm^[q] ξ) ∈ F) ∧
      (∀ j, Locked (Palm^[j] (Palm^[q] ξ)) ∨ Locked (Palm^[j+1] (Palm^[q] ξ))) ∧
      p ≤ 2*((Finset.range p).filter fun j => Locked (Palm^[j] (Palm^[q] ξ))).card := by
  have M := law_MX OM.Yh_sub_Xs hμ
  have m : ∀ ξ ∈ F, Palm ξ ∈ F := fun ξ hξ => three_a M a h hξ
  by_cases hn : nu ∈ F
  · exact .inl ⟨hn,(h.1 _ hn).2,fun w hw => all_smooth hμ h hn hw⟩
  right
  intro ξ hξ
  obtain ⟨q,hq,p,p1,per⟩ := repeats m hξ
  have hF := iter_F m hξ q
  have two (j : ℕ) : Locked (Palm^[j] (Palm^[q] ξ)) ∨ Locked (Palm^[j+1] (Palm^[q] ξ)) := by
    by_contra c
    rw [not_or] at c
    exact hn (cycle_nu (h.1 _ hF).1 (h.1 _ hF).2 p1 per c.1 c.2 ▸ hF)
  refine ⟨q,hq,p,p1,per,iter_F m hF,two,half_count (fun i => ?_) two⟩
  rw [Function.iterate_add_apply,per]

/-- The derivative of a law on A is a law on DA. -/
lemma palm_carried (hξ : ξ ∈ MX) (A : Ms FC.Yh) (h : ξ A.1ᶜ = 0) : Palm ξ (D A).1ᶜ = 0 := by
  rw [palm_null hξ (D A).2.2.closed.measurableSet.compl]
  exact measure_mono_null (show _ ⊆ A.1ᶜ from fun x hx hA => hx.2 ⟨x,hA,DD_of_isRS (mem_Bs_iff.1 hx.1)⟩) h

lemma palm_carried_iter (hξ : ξ ∈ MX) (A : Ms FC.Yh) (h : ξ A.1ᶜ = 0) (n : ℕ) :
    Palm^[n] ξ (D^[n] A).1ᶜ = 0 := by
  have g (n : ℕ) : Palm^[n] ξ ∈ MX := by
    induction n with
    | zero => exact hξ
    | succ n ih => rw [Function.iterate_succ_apply']; exact MX.palm_mem ih
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact palm_carried (g n) _ ih

/-- Minimal subsystems which carry one law are equal. -/
lemma carrier_eq [IsProbabilityMeasure ξ] (A B : Ms FC.Yh) (a : ξ A.1ᶜ = 0) (b : ξ B.1ᶜ = 0) :
    A = B := by
  have : (A.1 ∩ B.1).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    have := measure_union_null a b
    rw [← compl_inter,e,compl_empty,measure_univ] at this
    exact one_ne_zero this
  obtain ⟨x,x1,x2⟩ := this
  exact Subtype.ext (FS.eq_of_mem A.2.2 B.2.2 x1 x2)

lemma component (h : Comps μ F) (A : Ms FC.Yh) (pos : μ A.1 ≠ 0) : ∃ ξ ∈ F, ξ A.1ᶜ = 0 := by
  by_contra! c
  exact pos (h.apply_zero.2 fun ξ hξ =>
    (erg_or (h.1 ξ hξ).2 (inv_mem A)).resolve_right (c ξ hξ))

/-- **Theorem 3(c), case (P).** -/
theorem three_c (hμ : μ ∈ MX) (a : Palm μ ≪ μ) (h : Comps μ F) (A : Ms FC.Yh) (pos : μ A.1 ≠ 0) :
    ∃ q < F.card, Per (dc_base BY) (D^[q] A) := by
  obtain ⟨ξ,hξ,z⟩ := component h A pos
  have m : ∀ ξ ∈ F, Palm ξ ∈ F := fun ξ hξ => three_a hμ a h hξ
  obtain ⟨q,hq,p,p1,per⟩ := repeats m hξ
  have hF := (h.1 _ (iter_F m hξ q)).1
  have := MX.prob hF
  have c := palm_carried_iter (h.1 ξ hξ).1 A z q
  have d := palm_carried_iter hF _ c p
  rw [per] at d
  exact ⟨q,hq,p,p1,carrier_eq _ _ d c⟩

/-- **Theorem 3(c), case (R).** -/
theorem three_c_perm (hμ : μ ∈ MX) (a : Palm μ ≪ μ) (a' : μ ≪ Palm μ) (h : Comps μ F)
    (A : Ms FC.Yh) (pos : μ A.1 ≠ 0) : Per (dc_base BY) A := by
  obtain ⟨ξ,hξ,z⟩ := component h A pos
  have m : ∀ ξ ∈ F, Palm ξ ∈ F := fun ξ hξ => three_a hμ a h hξ
  obtain ⟨q,-,p,p1,per⟩ := repeats m hξ
  have b := (three_a_perm hμ a a' h).injOn
  have e : Palm^[p] ξ = ξ := by
    have key (n : ℕ) : ∀ η ∈ F, ∀ ζ ∈ F, Palm^[n] η = Palm^[n] ζ → η = ζ := by
      induction n with
      | zero => exact fun _ _ _ _ e => e
      | succ n ih =>
        intro η hη ζ hζ e
        rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at e
        exact b hη hζ (ih _ (m _ hη) _ (m _ hζ) e)
    refine key q _ (iter_F m hξ p) _ hξ ?_
    rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply,per]
  have := MX.prob (h.1 ξ hξ).1
  have d := palm_carried_iter (h.1 ξ hξ).1 A z p
  rw [e] at d
  exact ⟨p,p1,carrier_eq _ _ d z⟩

/-- (A1) for members of X_K. -/
lemma free_X (A : Ms FC.Yh) (s : ∀ i, flip (D^[i] A).1 = (D^[i] A).1) : A.1 = Xs := by
  let t (B : Ms FC.Yh) : Ms Xs := ⟨B.1,B.2.1.trans OM.Yh_sub_Xs,B.2.2⟩
  have c : Function.Semiconj t D (der (dc_base BX)) := fun _ => Subtype.ext rfl
  refine all_free (t A) fun i => ?_
  have e := congrArg Subtype.val (c.iterate_right i A)
  change (D^[i] A).1 = ((der (dc_base BX))^[i] (t A)).1 at e
  change flip ((der (dc_base BX))^[i] (t A)).1 = ((der (dc_base BX))^[i] (t A)).1
  rw [← e]
  exact s i

/-- **Theorem 3(d).** -/
theorem three_d (h : Freq [true] φ) (hi : ¬ IsIntegral ℤ (1+φ)) (hμ : μ ∈ RA) (c : Comps μ F)
    (A : Ms FC.Yh) (pos : μ A.1 ≠ 0) : A.1 = Xs ∨
      (∃ i, flip (D^[i] A).1 = (D^[i] A).1) ∧ ∃ i, flip (D^[i] A).1 ≠ (D^[i] A).1 := by
  have M := law_MX OM.Yh_sub_Xs (RA_law hμ)
  have per (B : Ms FC.Yh) (z : μ B.1 ≠ 0) : Per (dc_base BY) B :=
    three_c_perm M (ac_R hμ).1 (ac_R hμ).2 c B z
  by_cases X : A.1 = Xs
  · exact .inl X
  refine .inr ⟨?_,?_⟩
  · by_contra! no
    obtain ⟨p,p1,hp⟩ := per A pos
    obtain ⟨l,s,q,n⟩ := lemma_3_1 h hi hμ A p1 hp no pos
    exact n (per (FS.neg (D^[l] A) s) q)
  · by_contra! no
    exact X (free_X A no)

/-- For φ = 1/2 the hypothesis of (d) holds. -/
lemma half_not_integral : ¬ IsIntegral ℤ ((1 : ℝ)+1/2) := by
  have := Ray.not_isIntegral (f := 0) (p := 1) (by norm_num)
  norm_num at this ⊢
  exact this

/-- **Theorem 3, ergodic limit laws.** Both for prefixes and for averages over rows. -/
theorem three_ergodic (hμ : μ ∈ DZ.Law FC.Yh) (a : Palm μ ≪ μ) (he : Ergodic (zsh 1) μ) :
    Palm μ = μ ∧ (μ = nu ∨ Locked μ ∧ μ.map cpl ≠ μ) ∧
    ∀ A : Ms FC.Yh, μ A.1 ≠ 0 → D A = A ∧
      (A.1 = Xs ∨ flip A.1 ≠ A.1 ∧ Irrational (mb μ)) := by
  have M := law_MX OM.Yh_sub_Xs hμ
  have := hμ.1
  have c : Comps μ {μ} := ⟨by simpa using ⟨M,he⟩,fun _ => 1,by simp,by simp⟩
  have e : Palm μ = μ := by simpa using three_a M a c (Finset.mem_singleton_self μ)
  refine ⟨e,?_,fun A pos => ?_⟩
  · by_cases l : Locked μ
    · refine .inr ⟨l,fun s => (lemma1_3 M he).1 s ?_⟩
      rwa [e]
    · exact .inl (cycle_nu M he (p := 1) le_rfl e (j := 0) l (by change ¬ Locked (Palm μ); rwa [e]))
  · have z := (erg_or he (inv_mem A)).resolve_left pos
    have z' := palm_carried M A z
    rw [e] at z'
    have d : D A = A := carrier_eq _ _ z' z
    refine ⟨d,?_⟩
    by_cases s : flip A.1 = A.1
    · refine .inl (free_X A fun i => ?_)
      rw [Function.iterate_fixed d]; exact s
    refine .inr ⟨s,?_⟩
    have hZ : T^[1] (FS.emb A) = FS.emb A := by
      rw [FS.emb_iter]; exact congrArg FS.emb d
    have val (i : ℕ) : ((cyc (FS.emb A) 1 le_rfl hZ).1 i) = FS.emb A := by
      change T^[(1-1)*i] _ = _
      simp
    have int := cycle_integral (c := cyc (FS.emb A) 1 le_rfl hZ) (p := 1) (ζ := fun _ => μ)
      (fun i => by rw [val]; exact A.2.2) (fun i t => by
        rw [val] at t
        refine s (Subset.antisymm (fun x hx => ?_) fun x hx => t x hx)
        have := t _ (show cpl x ∈ _ from hx)
        rwa [cpl_cpl] at this) (fun i => by rw [val]; exact ⟨hμ.1,hμ.2.1,z⟩) (fun _ => e) rfl
    rw [Finset.prod_range_one] at int
    rintro ⟨r,hr⟩
    have b := mb_hand μ hμ
    rw [← hr] at int b
    obtain ⟨n,hn⟩ := Rat.exists_int_eq_of_isIntegral int
    rw [← hn] at b
    have b1 : (1 : ℝ) < (n : ℤ) := by push_cast at b; linarith [b.1]
    have b2 : ((n : ℤ) : ℝ) < 2 := by push_cast at b; linarith [b.2]
    have b1 : 1 < n := by exact_mod_cast b1
    have b2 : n < 2 := by exact_mod_cast b2
    omega

/-- An ergodic limit law which gives the letter 2 the mass 1/2 has no minimal part except X. -/
theorem three_ergodic_half (hμ : μ ∈ DZ.Law FC.Yh) (a : Palm μ ≪ μ) (he : Ergodic (zsh 1) μ)
    (hf : freq μ = 1/2) (A : Ms FC.Yh) (ne : A.1 ≠ Xs) : μ A.1 = 0 := by
  by_contra pos
  have := (((three_ergodic hμ a he).2.2 A pos).2.resolve_left ne).2
  refine this ⟨3/2,?_⟩
  rw [mb,hf]; norm_num

end Kol.Ll
#print axioms Kol.Ll.ac_P
#print axioms Kol.Ll.ac_R
#print axioms Kol.Ll.three_a_perm
#print axioms Kol.Ll.three_b
#print axioms Kol.Ll.three_c
#print axioms Kol.Ll.three_c_perm
#print axioms Kol.Ll.three_d
#print axioms Kol.Ll.half_not_integral
#print axioms Kol.Ll.three_ergodic
#print axioms Kol.Ll.three_ergodic_half
