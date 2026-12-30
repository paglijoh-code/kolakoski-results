import SplitMin
import LlRow

/-! split-measures, section 2: the class G of ergodic laws whose support has a distinct exchanged
image in the hull, its mass in an ergodic decomposition, and the dichotomy for a law and its
derivative. -/
namespace Kol.Split
open List Set MeasureTheory ProbabilityTheory Filter TT TZ OM FG DZ Kol.FS
variable {ξ μ ν : Measure (ℤ → Bool)} {x : ℤ → Bool} {w : List Bool}

/-- ξ is an ergodic law on the hull, and the exchanged image of its support lies in the hull and
differs from the support. -/
def G (ξ : Measure (ℤ → Bool)) : Prop :=
  ErgLaw ξ ∧ flip ξ.support ⊆ FC.Yh ∧ flip ξ.support ≠ ξ.support

def Occ (x : ℤ → Bool) (w : List Bool) := ∃ a : ℤ, wd x a w.length = w

/-- The points which carry the class G. -/
def Gh : Set (ℤ → Bool) := {x | cpl x ∈ FC.Yh ∧ ∃ w, Occ x w ∧ ¬ Occ x (cw w)}

lemma null_of {A : Set (ℤ → Bool)} (h : ∀ᵐ x ∂ξ, x ∉ A) : ξ A = 0 := by
  simpa [ae_iff] using h

lemma meas_occ (w : List Bool) : MeasurableSet {x | Occ x w} := by
  have : {x | Occ x w} = ⋃ a : ℤ, {x | wd x a w.length = w} := by ext; simp [Occ]
  rw [this]; exact .iUnion fun a => measurableSet_wd a _ (· = w)

lemma meas_Gh : MeasurableSet Gh := by
  have : Gh = cpl ⁻¹' FC.Yh ∩ ⋃ w, {x | Occ x w} ∩ {x | Occ x (cw w)}ᶜ := by ext; simp [Gh]
  rw [this]
  exact (measurableSet_Yh.preimage continuous_cpl.measurable).inter
    (.iUnion fun w => (meas_occ w).inter (meas_occ _).compl)

lemma ae_occ (h : ErgLaw ξ) : ∀ᵐ x ∂ξ, x ∈ ξ.support ∧ ∀ w, Occ x w ↔ w ∈ Lg ξ.support := by
  have := h.prob
  have a : ∀ᵐ x ∂ξ, ∀ w, w ∈ Lg ξ.support → Occ x w := ae_all_iff.2 fun w => by
    by_cases q : w ∈ Lg ξ.support
    · filter_upwards [h.ae_occurs q] with x hx _ using hx
    · exact ae_of_all _ fun x t => absurd t q
  filter_upwards [a,(show ∀ᵐ x ∂ξ, x ∈ ξ.support from Measure.support_mem_ae)] with x hx s
  exact ⟨s,fun w => ⟨fun ⟨a,e⟩ => ⟨x,s,a,e⟩,hx w⟩⟩

lemma supp_inv (h : ErgLaw ξ) (x : ℤ → Bool) : zsh 1 x ∈ ξ.support ↔ x ∈ ξ.support :=
  ⟨fun q => by simpa [zsh_zsh] using h.support_inv q (-1),fun q => h.support_inv q 1⟩

lemma flip_eq (h : ErgLaw ξ) (q : ∀ w ∈ Lg ξ.support, cw w ∈ Lg ξ.support) :
    flip ξ.support = ξ.support := by
  have s : flip ξ.support ⊆ ξ.support :=
    sub_of_words Measure.isClosed_support (supp_inv h) fun w hw => by
      have := q _ (Lg_flip.1 hw)
      rwa [cw_cw] at this
  refine s.antisymm ?_
  have := flip_mono s
  rwa [FS.flip_flip] at this

/-- An ergodic law in G is carried by Gh, any other ergodic law on the hull by the complement. -/
lemma ae_G (h : ErgLaw ξ) : ∀ᵐ x ∂ξ, (x ∈ Gh ↔ G ξ) := by
  filter_upwards [ae_occ h] with x ⟨s,o⟩
  constructor
  · rintro ⟨y,w,a,b⟩
    refine ⟨h,fun z hz => mem_Yh_iff.2 fun i n => ?_,fun e => ?_⟩
    · obtain ⟨j,hj⟩ := (o _).2 (wd_mem_Lg (show cpl z ∈ ξ.support from hz) i n)
      rw [length_wd] at hj
      have := mem_Yh_iff.1 y j n
      rwa [wd_cpl',hj,wd_cpl',cw_cw] at this
    · rw [o] at a b
      rw [← e,Lg_flip,cw_cw] at b
      exact b a
  · rintro ⟨-,y,ne⟩
    refine ⟨y (by change cpl (cpl x) ∈ ξ.support; rwa [cpl_cpl]),?_⟩
    by_contra! q
    refine ne (flip_eq h fun w hw => ?_)
    rw [← o] at hw ⊢
    exact q w hw

lemma G_one (h : G ξ) : ξ Ghᶜ = 0 := by
  refine null_of ?_
  filter_upwards [ae_G h.1] with x hx q using q (hx.2 h)

lemma law_MX (h : μ ∈ Law FC.Yh) : μ ∈ MX :=
  ⟨h.1,h.2.1,measure_mono_null (compl_subset_compl.2 Yh_sub_Xs) h.2.2⟩

/-- In every ergodic decomposition of a law on the hull the class G has the mass μ(Gh). -/
theorem mass_eq {α : Type*} [MeasurableSpace α] {π : Measure α} {κ : Kernel α (ℤ → Bool)}
    [IsMarkovKernel κ] (hμ : μ ∈ Law FC.Yh) (h : π.bind κ = μ)
    (he : ∀ᵐ a ∂π, Ergodic (zsh 1) (κ a)) : π {a | G (κ a)} = μ Gh := by
  have hY : ∀ᵐ x ∂(π.bind κ), x ∈ FC.Yh := by rw [h]; exact mem_ae_iff.2 hμ.2.2
  have hE : ∀ᵐ a ∂π, ErgLaw (κ a) := by
    filter_upwards [he,Measure.ae_ae_of_ae_comp hY] with a h2 h3
    exact ⟨inferInstance,h2,mem_ae_iff.1 h3⟩
  have m : MeasurableSet {a | κ a Gh = 1} := κ.measurable_coe meas_Gh (measurableSet_singleton 1)
  have val : ∀ᵐ a ∂π, (G (κ a) ↔ κ a Gh = 1) ∧ κ a Gh = {a | κ a Gh = 1}.indicator 1 a := by
    filter_upwards [hE] with a ha
    by_cases q : G (κ a)
    · have : κ a Gh = 1 := (prob_compl_eq_zero_iff meas_Gh).1 (G_one q)
      exact ⟨iff_of_true q this,by rw [indicator_of_mem (show a ∈ {a | κ a Gh = 1} from this)]
                                   exact this⟩
    · have : κ a Gh = 0 := null_of ((ae_G ha).mono fun x hx t => q (hx.1 t))
      have n : κ a Gh ≠ 1 := by rw [this]; exact zero_ne_one
      exact ⟨iff_of_false q n,by rw [indicator_of_notMem (show a ∉ {a | κ a Gh = 1} from n),this]⟩
  rw [← h,Measure.bind_apply meas_Gh κ.aemeasurable,lintegral_congr_ae (val.mono fun a ha => ha.2),
    lintegral_indicator_one m]
  refine measure_congr (val.mono fun a ha => ?_)
  exact ha.1

/-- One of ξ and Dξ is in G. -/
lemma one_of (hD : ¬ Tgt.Dekking) (h : ErgLaw ξ) (h1 : flip ξ.support ⊆ FC.Yh)
    (h2 : flip (Palm ξ).support ⊆ FC.Yh) : G ξ ∨ G (Palm ξ) := by
  by_contra! q
  have a : flip ξ.support = ξ.support := by by_contra t; exact q.1 ⟨h,h1,t⟩
  have b : flip (Palm ξ).support = (Palm ξ).support := by by_contra t; exact q.2 ⟨h.palm,h2,t⟩
  have := h.prob
  let Y : Sh BY := ⟨ξ.support,Measure.nonempty_support (IsProbabilityMeasure.ne_zero _),
    Measure.isClosed_support,supp_inv h,h.support_sub⟩
  have e : (T Y).1 = (Palm ξ).support := by
    rw [support_palm h]; exact image_eq_DA Y.2.noTri Y.2.inv
  exact no_two_free (Y := Y) h.directed (sym_of_flip a) (by rw [e]; exact sym_of_flip b)
    (finRank_BY (bounded_rank (hull_ne hD)) _)

/-- Almost every run start of a law on the hull lies in Gh, or its derivative does, when the
exchanged points lie in the hull. -/
theorem starts (hD : ¬ Tgt.Dekking) (h : ν ∈ Law FC.Yh) (h1 : ∀ᵐ x ∂ν, cpl x ∈ FC.Yh)
    (h2 : ∀ᵐ x ∂ν, x ∈ Bs → cpl (Dz x) ∈ FC.Yh) :
    ν (Bs ∩ (Ghᶜ ∩ Dz ⁻¹' Ghᶜ)) = 0 := by
  have := h.1
  have hM := law_MX h
  have hY : ∀ᵐ x ∂ν, x ∈ FC.Yh := mem_ae_iff.2 h.2.2
  have mb : MeasurableSet (Bs ∩ (Ghᶜ ∩ Dz ⁻¹' Ghᶜ)) :=
    measurableSet_Bs.inter (meas_Gh.compl.inter (measurable_Dz meas_Gh.compl))
  have cY : IsClosed (cpl ⁻¹' FC.Yh) := isClosed_Yh.preimage continuous_cpl
  rw [← bind_cK (μ := ν)] at hY h1 h2
  rw [← bind_cK (μ := ν),Measure.bind_apply mb (cK ν).aemeasurable,
    lintegral_eq_zero_iff ((cK ν).measurable_coe mb)]
  filter_upwards [cK_ergodic hM,Measure.ae_ae_of_ae_comp hY,Measure.ae_ae_of_ae_comp h1,
    Measure.ae_ae_of_ae_comp h2] with ω e y a b
  have L : ErgLaw (cK ν ω) := ⟨inferInstance,e,mem_ae_iff.1 y⟩
  have s1 : flip (cK ν ω).support ⊆ FC.Yh := fun z hz => by
    have := Measure.support_subset_of_isClosed cY a (show cpl z ∈ (cK ν ω).support from hz)
    rwa [Set.mem_preimage,cpl_cpl] at this
  have s2 : flip (Palm (cK ν ω)).support ⊆ FC.Yh := fun z hz => by
    have n : cpl ⁻¹' FC.Yh ∈ ae (Palm (cK ν ω)) := by
      have z : cK ν ω (Bs ∩ Dz ⁻¹' (cpl ⁻¹' FC.Yh)ᶜ) = 0 :=
        null_of (b.mono fun x hx q => q.2 (hx q.1))
      rw [mem_ae_iff,Palm_apply _ cY.measurableSet.compl,z,mul_zero]
    have := Measure.support_subset_of_isClosed cY n
      (show cpl z ∈ (Palm (cK ν ω)).support from hz)
    rwa [Set.mem_preimage,cpl_cpl] at this
  rcases one_of hD L s1 s2 with g | g
  · exact measure_mono_null (fun x hx => hx.2.1) (G_one g)
  · have t := G_one g
    rw [Palm_apply _ meas_Gh.compl,mul_eq_zero] at t
    have t := t.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    have i : Bs ∩ (Ghᶜ ∩ Dz ⁻¹' Ghᶜ) ⊆ Bs ∩ Dz ⁻¹' Ghᶜ := fun x hx => ⟨hx.1,hx.2.2⟩
    exact measure_mono_null i t

#print axioms mass_eq
#print axioms starts
end Kol.Split
