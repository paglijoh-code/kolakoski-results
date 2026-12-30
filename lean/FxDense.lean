import FxSign
import KolakoskiCore.DZDens

/-!
# structure/fixed-columns, §§2, 4: the distance, Lemmas 5 and 6, Theorem B(a), (b)
-/

namespace Kol.Fx
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl cp Agr Cy fm cons)
open scoped Kol.Ca
open Kol.Ca (eg cy)

/-! ### The distance -/

/-- **d(g,h)** = μ{u : g(u) ≠ h(u)}. -/
noncomputable def dd (g h : Equiv.Perm R) : ℝ := fm.real {u : R | g u ≠ h u}

lemma dd_nonneg (g h : Equiv.Perm R) : 0 ≤ dd g h := measureReal_nonneg
lemma dd_self (g : Equiv.Perm R) : dd g g = 0 := by
  rw [dd,show {u : R | g u ≠ g u} = ∅ from eq_empty_of_forall_notMem fun _ h => h rfl,
    measureReal_empty]
lemma dd_comm (g h : Equiv.Perm R) : dd g h = dd h g := by
  rw [dd,dd]; congr 1; ext u; exact ne_comm
lemma dd_tri (g h k : Equiv.Perm R) : dd g k ≤ dd g h+dd h k := by
  refine (measureReal_mono (h := ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro u hu
  by_contra q
  rw [mem_union,not_or] at q
  exact hu ((not_not.1 q.1).trans (not_not.1 q.2))
lemma dd_left (k g h : Equiv.Perm R) : dd (k*g) (k*h) = dd g h := by
  rw [dd,dd]; congr 1; ext u
  exact not_congr k.injective.eq_iff
lemma meas_ne {g h : Equiv.Perm R} (hg : g ∈ Au) (hh : h ∈ Au) :
    MeasurableSet {u : R | g u ≠ h u} :=
  (isClosed_eq (Au_cont hg) (Au_cont hh)).measurableSet.compl
lemma dd_right {k g h : Equiv.Perm R} (hk : k ∈ Au) (hg : g ∈ Au) (hh : h ∈ Au) :
    dd (g*k) (h*k) = dd g h :=
  (Au_mp hk).measureReal_preimage (meas_ne hg hh).nullMeasurableSet
lemma dd_inv {g h : Equiv.Perm R} (hg : g ∈ Au) (hh : h ∈ Au) : dd g⁻¹ h⁻¹ = dd g h := by
  rw [← dd_left g,← dd_right hh (mul_mem hg (inv_mem hg)) (mul_mem hg (inv_mem hh)),mul_inv_cancel,
    one_mul,inv_mul_cancel_right,dd_comm]
lemma dd_mul {a b c d : Equiv.Perm R} (hb : b ∈ Au) (ha : a ∈ Au) (hc : c ∈ Au) :
    dd (a*b) (c*d) ≤ dd a c+dd b d := by
  have := dd_tri (a*b) (c*b) (c*d)
  rwa [dd_right hb ha hc,dd_left] at this
/-- d(g,1) = 1 − μ(Fix g). -/
lemma dd_one {g : Equiv.Perm R} (hg : g ∈ Au) : dd g 1 = 1-fm.real (Fz g) := by
  rw [← probReal_compl_eq_one_sub (Fz_meas hg)]; rfl
/-- **d(g_V) = 1 − f(V).** -/
theorem dd_word (V : List Bool) : dd (gw V) 1 = 1-ff V := dd_one (gw_Au V)

/-! ### Lemma 5 -/

open Classical in
/-- The conditional share of Fix(g_V), given the first m digits. -/
noncomputable def Xm (V : List Bool) (m : ℕ) (s : R) : ℝ :=
  if ∀ i < m, Even (Le V s i) then ff (Wr V s m) else 0

lemma Wr_congr {V : List Bool} {m : ℕ} {s t : R} (h : Agr m s t) : Wr V s m = Wr V t m := by
  rw [Wr,Wr,Ca.pre_agr.2 h]

lemma Xm_dep (V : List Bool) (m : ℕ) : DZ.Ray.DepN m (Xm V m) := fun s t h => by
  have : (∀ i < m, Even (Le V s i)) ↔ ∀ i < m, Even (Le V t i) :=
    forall₂_congr fun i hi => by rw [Le,Le,Wr_congr (h.mono hi.le)]
  rw [Xm,Xm,Wr_congr h]; simp only [this]

lemma Xm_cons (V : List Bool) (m : ℕ) (a : Bool) (u : R) :
    Xm V (m+1) (cons a u) = if Even V.length then Xm (E a V) m u else 0 := by
  classical
  have : (∀ i < m+1, Even (Le V (cons a u) i)) ↔
      Even V.length ∧ ∀ i < m, Even (Le (E a V) u i) := by
    rw [Nat.forall_lt_succ_left]
    refine and_congr Iff.rfl (forall₂_congr fun i _ => ?_)
    rw [Le,Wr_cons]; rfl
  rw [Xm,Wr_cons]
  by_cases h : Even V.length
  · rw [ite_eq_left h,Xm]; simp only [this,h,true_and]
  · rw [ite_eq_right h,ite_eq_right fun q => h (this.1 q).1]

lemma int_half {X : R → ℝ} {n : ℕ} (h : DZ.Ray.DepN n X) :
    ∫ u, X u ∂fm = (∫ u, X (cons false u) ∂fm+∫ u, X (cons true u) ∂fm)/2 := by
  have p : ∀ a, IsProbabilityMeasure (fm.map (cons a)) := fun a =>
    (Measure.isProbabilityMeasure_map_iff (Ct.measurable_cons a).aemeasurable).2 inferInstance
  have m : Measurable X := h.measurable.mono (DZ.Ray.Fil.le n) le_rfl
  have i : ∀ a, Integrable X (fm.map (cons a)) := fun a => by
    have := p a; exact h.integrable
  conv_lhs => rw [Ct.fm_half]
  rw [integral_smul_measure,integral_add_measure (i _) (i _),
    integral_map (Ct.measurable_cons _).aemeasurable m.aestronglyMeasurable,
    integral_map (Ct.measurable_cons _).aemeasurable m.aestronglyMeasurable,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,smul_eq_mul]
  ring

/-- The conditional shares have the right integrals over the sets given by m digits. -/
lemma Xm_int (m : ℕ) : ∀ (V : List Bool) (S : Set R), MeasurableSet[DZ.Ray.Fil m] S →
    ∫ u in S, Xm V m u ∂fm = fm.real (S ∩ Fz (gw V)) := by
  classical
  induction m with
  | zero =>
    intro V S hS
    have k := DZ.Ray.mem_Fil.1 hS
    have x : ∀ u, Xm V 0 u = ff V := fun u => by rw [Xm]; exact ite_eq_left (by simp)
    simp only [x]
    rcases S.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · simp
    · have : S = univ := eq_univ_of_forall fun w => (k v w fun i hi => absurd hi (by omega)).1 hv
      rw [this,univ_inter,setIntegral_univ,integral_const,probReal_univ,one_smul]; rfl
  | succ m ih =>
    intro V S hS
    have k := DZ.Ray.mem_Fil.1 hS
    have mS : MeasurableSet S := DZ.Ray.Fil.le _ _ hS
    have hd : DZ.Ray.DepN (m+1) (S.indicator (Xm V (m+1))) := fun s t h => by
      have := k s t h
      by_cases q : s ∈ S
      · rw [indicator_of_mem q,indicator_of_mem (this.1 q),Xm_dep V (m+1) s t h]
      · rw [indicator_of_notMem q,indicator_of_notMem fun z => q (this.2 z)]
    have fS : ∀ a, MeasurableSet[DZ.Ray.Fil m] (cons a ⁻¹' S) := fun a =>
      DZ.Ray.mem_Fil.2 fun v w h => k _ _ fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact h i (by omega)
    rw [← integral_indicator mS,int_half hd,
      fm_real_half (mS.inter (Fz_meas (gw_Au V)))]
    have key : ∀ a, ∫ u, S.indicator (Xm V (m+1)) (cons a u) ∂fm =
        fm.real (cons a ⁻¹' (S ∩ Fz (gw V))) := fun a => by
      have e : (fun u => S.indicator (Xm V (m+1)) (cons a u)) =
          (cons a ⁻¹' S).indicator fun u => Xm V (m+1) (cons a u) := rfl
      rw [e,integral_indicator (DZ.Ray.Fil.le _ _ (fS a))]
      simp only [Xm_cons]
      by_cases q : Even V.length
      · simp only [q,ite_true]
        rw [ih _ _ (fS a)]
        congr 1; ext u
        refine and_congr Iff.rfl ?_
        show _ ↔ gw V (cons a u) = cons a u
        rw [fixes_cons]
        exact (and_iff_right q).symm
      · simp only [q,ite_false,integral_zero]
        have : cons a ⁻¹' (S ∩ Fz (gw V)) = ∅ := eq_empty_of_forall_notMem fun u hu =>
          q ((fixes_cons V a u).1 hu.2).1
        rw [this,measureReal_empty]
    rw [key,key]

/-- **Lemma 5**: for almost every column s fixed by V, f(W_m) → 1. (For f(V) = 0 there is nothing
to prove.) -/
theorem lemma_five (V : List Bool) :
    ∀ᵐ s ∂fm, gw V s = s → Tendsto (fun m => ff (Wr V s m)) atTop (𝓝 1) := by
  classical
  set D : R → ℝ := (Fz (gw V)).indicator fun _ => 1
  have mF := Fz_meas (gw_Au V)
  have sD : StronglyMeasurable D := (measurable_const.indicator mF).stronglyMeasurable
  have hi : Integrable D fm := (integrable_const (1:ℝ)).indicator mF
  have h1 : ∀ n, Xm V n =ᵐ[fm] fm[D | DZ.Ray.Fil n] := fun n => by
    refine ae_eq_condExp_of_forall_setIntegral_eq (DZ.Ray.Fil.le n) hi
      (fun S _ _ => ((Xm_dep V n).integrable (μ := fm)).integrableOn) (fun S hS _ => ?_)
      (Xm_dep V n).measurable.stronglyMeasurable.aestronglyMeasurable
    rw [Xm_int n V S hS,setIntegral_indicator mF,setIntegral_const,smul_eq_mul,mul_one]
  have h2 : fm[D | ⨆ n, DZ.Ray.Fil n] = D := by
    rw [DZ.Ray.iSup_Fil]
    exact condExp_of_stronglyMeasurable le_rfl sD hi
  have h3 := tendsto_ae_condExp (μ := fm) (ℱ := DZ.Ray.Fil) D
  rw [h2] at h3
  filter_upwards [h3,ae_all_iff.2 h1] with s h4 h5 hs
  have d1 : D s = 1 := indicator_of_mem (s := Fz (gw V)) hs _
  rw [d1] at h4
  refine h4.congr fun n => ?_
  rw [← h5 n,Xm,ite_eq_left fun i _ => (fixes_iff V s).1 hs i]

/-- If (E) fails, words with f as close to 1 as we like occur below one fixed column. -/
lemma column (h : ¬ EE) : ∃ V : List Bool, V ≠ [] ∧ ∃ s : R, gw V s = s ∧
    Tendsto (fun m => ff (Wr V s m)) atTop (𝓝 1) := by
  rw [EE] at h; push Not at h
  obtain ⟨V,hV,h⟩ := h
  refine ⟨V,hV,?_⟩
  by_contra q
  push Not at q
  refine h ((measureReal_eq_zero_iff (measure_ne_top _ _)).2 (measure_eq_zero_iff_ae_notMem.2 ?_))
  filter_upwards [lemma_five V] with s hs k
  exact q s k (hs k)

/-! ### Lemma 6 -/

lemma near (h : ¬ EE) {ε : ℝ} (e : 0 < ε) :
    ∃ V : List Bool, V ≠ [] ∧ Even V.length ∧ 1-ff V < ε := by
  obtain ⟨V,hV,s,hs,t⟩ := column h
  obtain ⟨m,hm⟩ := (t.eventually (lt_mem_nhds (show 1-ε < 1 by linarith))).exists
  exact ⟨Wr V s m,Wr_ne hV s m,(fixes_iff V s).1 hs m,by linarith⟩

lemma child {V : List Bool} (h : Even V.length) (c : Bool) : 1-ff (E c V) ≤ 2*(1-ff V) := by
  have a := ff_mean h
  have b := ff_le_one (E false V)
  have d := ff_le_one (E true V)
  cases c <;> linarith

lemma E_head (c : Bool) {V : List Bool} (h : V ≠ []) : ∃ T, E c V = c::T := by
  obtain ⟨v,V,rfl⟩ := exists_cons_of_ne_nil h
  rw [E]
  cases v
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- **Lemma 6**, one letter. -/
theorem lemma_six_letter (h : ¬ EE) (c : Bool) {ε : ℝ} (e : 0 < ε) :
    ∃ T : List Bool, T ≠ [] ∧ dd (gw T) (eg c)⁻¹ < ε := by
  obtain ⟨V,hV,ev,hf⟩ := near h (half_pos e)
  obtain ⟨T,hT⟩ := E_head c hV
  refine ⟨T,?_,?_⟩
  · rintro rfl
    have l := len_E c V
    rw [hT] at l
    have a := length_le_valsum V
    have b := length_pos_iff.2 hV
    obtain ⟨r,hr⟩ := ev
    simp at l; omega
  · have := child ev c
    rw [hT,← dd_word,gw_cons'] at this
    rw [← dd_right (eg_Au c) (gw_Au T) (inv_mem (eg_Au c)),inv_mul_cancel]
    linarith

/-- **Lemma 6**: if (E) fails, words come as close as we like to every signed word, so to every
element of G. -/
theorem lemma_six (h : ¬ EE) (S : List (Bool×Bool)) : ∀ {ε : ℝ}, 0 < ε →
    ∃ W : List Bool, W ≠ [] ∧ dd (gw W) (sw S) < ε := by
  induction S with
  | nil =>
    intro ε e
    obtain ⟨V,hV,-,hf⟩ := near h e
    exact ⟨V,hV,by rw [show sw [] = 1 from rfl,dd_word]; exact hf⟩
  | cons p S ih =>
    intro ε e
    obtain ⟨W,hW,a⟩ := ih (half_pos e)
    have : ∃ T : List Bool, dd (gw T) (lt p) < ε/2 := by
      obtain ⟨c,b⟩ := p
      cases b
      · obtain ⟨T,-,k⟩ := lemma_six_letter h c (half_pos e); exact ⟨T,k⟩
      · exact ⟨[c],by rw [gw_one]; exact (dd_self _).trans_lt (half_pos e)⟩
    obtain ⟨T,k⟩ := this
    refine ⟨T++W,by simp [hW],?_⟩
    rw [gw_app]
    refine (dd_mul (gw_Au T) (gw_Au W) (sw_Au S)).trans_lt ?_
    linarith
theorem lemma_six' (h : ¬ EE) {g : Equiv.Perm R} (hg : g ∈ GG) {ε : ℝ} (e : 0 < ε) :
    ∃ W : List Bool, W ≠ [] ∧ dd (gw W) g < ε := by
  obtain ⟨S,rfl⟩ := GG_sw hg; exact lemma_six h S e

/-! ### Theorem B(a), (b) -/

lemma sw_countable : Countable GG := by
  have : Function.Surjective fun S : List (Bool×Bool) => (⟨sw S,sw_GG S⟩ : GG) := fun g => by
    obtain ⟨S,hS⟩ := GG_sw g.2; exact ⟨S,Subtype.ext hS⟩
  exact this.countable

/-- A property of almost every column holds, for almost every u, on the whole orbit of u. -/
lemma orbit_ae {p : R → Prop} (h : ∀ᵐ u ∂fm, p u) : ∀ᵐ u ∂fm, ∀ g ∈ GG, p (g u) := by
  have := sw_countable
  have : ∀ᵐ u ∂fm, ∀ g : GG, p (g.1 u) := ae_all_iff.2 fun g =>
    (Au_mp (GG_le g.2)).quasiMeasurePreserving.ae h
  filter_upwards [this] with u hu g hg using hu ⟨g,hg⟩

/-- **Theorem B(a)**: under (E) the orbit graph of almost every column has no directed cycle: no
(nonempty) word leads from a column of the orbit back to itself. -/
theorem theorem_B_a (h : EE) : ∀ᵐ u ∂fm, ∀ g ∈ GG, ∀ V : List Bool, V ≠ [] →
    gw V (g u) ≠ g u := by
  refine orbit_ae (p := fun z => ∀ V : List Bool, V ≠ [] → gw V z ≠ z) ?_
  refine ae_all_iff.2 fun V => ?_
  by_cases hV : V = []
  · exact ae_of_all _ fun _ q => absurd hV q
  · have := measure_eq_zero_iff_ae_notMem.1
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 (h V hV))
    filter_upwards [this] with u hu _ using hu

/-- **Theorem B(b)**: if (E) fails, the orbit graph of almost every column is strongly connected:
from every column of the orbit a word leads to every other. -/
theorem theorem_B_b (h : ¬ EE) : ∀ᵐ u ∂fm, ∀ g ∈ GG, ∀ g' ∈ GG,
    ∃ V : List Bool, gw V (g u) = g' u := by
  have one : ∀ c : Bool, ∀ᵐ z ∂fm, ∃ V : List Bool, gw V z = (eg c)⁻¹ z := fun c => by
    refine (ae_iff (p := fun z => ∃ V : List Bool, gw V z = (eg c)⁻¹ z)).2 ?_
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
    refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) measureReal_nonneg
    obtain ⟨T,-,hT⟩ := lemma_six_letter h c e
    rw [zero_add]
    refine le_trans (measureReal_mono (h := ?_) (measure_ne_top _ _)) hT.le
    intro z hz q
    exact hz ⟨T,q⟩
  filter_upwards [orbit_ae (ae_all_iff.2 one)] with u hu
  have all : ∀ S : List (Bool×Bool), ∀ g ∈ GG, ∃ V : List Bool, gw V (g u) = sw S (g u) := by
    intro S
    induction S with
    | nil => intro g _; exact ⟨[],rfl⟩
    | cons p S ih =>
      intro g hg
      obtain ⟨V,hV⟩ := ih (lt p*g) (mul_mem (lt_GG p) hg)
      have : ∃ T : List Bool, gw T (g u) = lt p (g u) := by
        obtain ⟨c,b⟩ := p
        cases b
        · exact hu g hg c
        · exact ⟨[c],by rw [gw_one]; rfl⟩
      obtain ⟨T,hT⟩ := this
      refine ⟨T++V,?_⟩
      rw [gw_app,Equiv.Perm.mul_apply,hT]; exact hV
  intro g hg g' hg'
  obtain ⟨S,hS⟩ := GG_sw (mul_mem hg' (inv_mem hg))
  obtain ⟨V,hV⟩ := all S g hg
  refine ⟨V,?_⟩
  rw [hV,hS]
  show g' (g⁻¹ (g u)) = _
  rw [show g⁻¹ (g u) = u from g.symm_apply_apply u]
end Kol.Fx
#print axioms Kol.Fx.theorem_B_a
#print axioms Kol.Fx.theorem_B_b
