import SplitClass
import SplitCount

/-! split-measures, section 2: under the note's hypotheses some limit of the prefix laws of K
gives the class G a mass of at least the lower limit of (P(b)-b-1)/P(P(b)). -/
namespace Kol.Split
open List Set MeasureTheory Filter Topology SymbolicDynamics TT TZ OM FG DZ Kol.FS
open Kol.ReturnGaps (left right)
open Kol.FirstStart (grows)
open scoped Classical ENNReal NNReal

/-- An interval of sites carrying only boundedly many points of S. -/
lemma null_lim {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {n f : ℕ → ℕ} {B : ℕ} {v : ℝ}
    (grow : Tendsto n atTop atTop) (h : ∀ j, f j ≤ B)
    (t : Tendsto (fun j => (f j : ℝ)/((n j+1 : ℕ) : ℝ)) U (𝓝 v)) : v = 0 := by
  have z : Tendsto (fun j => (B : ℝ)/((n j+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)).comp
      grow
  exact tendsto_nhds_unique t (squeeze_zero (fun _ => by positivity)
    (fun j => div_le_div_of_nonneg_right (Nat.cast_le.2 (h j)) (by positivity)) (z.mono_left hU))

theorem mass_of (hD : ¬ Tgt.Dekking) {a b : ℕ → ℕ} {c : ℝ} (ab : ∀ j, a j < b j)
    (sep : ∀ j, b j ≤ P (a j))
    (grow : Tendsto (fun j => P (P (b j))-P (P (a j))-1) atTop atTop)
    (f1 : ∀ j, F (DZ.cw (seg (P (a j)) (P (b j)))))
    (f2 : ∀ j, F (DZ.cw (seg (P (P (a j))) (P (P (b j))))))
    (low : ∀ᶠ j in atTop, c*(P (P (b j)) : ℝ) ≤ ((P (b j)-P (a j) : ℕ) : ℝ)) :
    ∃ μ ∈ Ll.PL, c ≤ μ.real Gh := by
  set s : ℕ → ℕ := fun j => P (P (a j)) with hs
  set e : ℕ → ℕ := fun j => P (P (b j)) with he
  set n : ℕ → ℕ := fun j => e j-s j-1 with hn
  have ps (j : ℕ) : P (a j) < P (b j) := FG.P_strictMono (ab j)
  have se (j : ℕ) : s j < e j := FG.P_strictMono (ps j)
  have en (j : ℕ) : s j+(n j+1) = e j := by have := se j; simp only [hn]; omega
  obtain ⟨U,hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop := ⟨Ultrafilter.of atTop,Ultrafilter.of_le _⟩
  obtain ⟨ν,-,hν⟩ := isCompact_univ.ultrafilter_le_nhds
    (U.map fun j => BD.em (zsh (s j) Kz) (n j)) (by simp)
  obtain ⟨μ,-,hμ⟩ := isCompact_univ.ultrafilter_le_nhds
    (U.map fun j => BD.em (zsh (0 : ℕ) Kz) (e j-1)) (by simp)
  have hν : Tendsto (fun j => BD.em (zsh (s j) Kz) (n j)) U (𝓝 ν) := hν
  have hμ : Tendsto (fun j => BD.em (zsh (0 : ℕ) Kz) (e j-1)) U (𝓝 μ) := hμ
  have te : Tendsto (fun j => e j-1) atTop atTop :=
    tendsto_atTop_mono (fun j => by have := en j; omega) grow
  have hP : (μ : Measure (ℤ → Bool)) ∈ Ll.PL := by
    change _ ∈ BD.V (BD.pad k)
    rw [BD.V_eq (BD.pads_pad k) (show BD.Pads Kz k from fun n => Kz_nat n),BD.V_iff]
    refine ⟨U.map fun j => e j-1,te.mono_left hU,?_⟩
    have : zsh ((0 : ℕ) : ℤ) Kz = Kz := by simp
    rw [this] at hμ
    exact hμ
  refine ⟨μ,hP,?_⟩
  have hi := BD.inv_of_varying grow hU hν
  have t1 {S : Set (ℤ → Bool)} (hS : IsClopen S) :
      Tendsto (fun j => (cnt (s j) (e j) S : ℝ)/((n j+1 : ℕ) : ℝ)) U
        (𝓝 ((ν : Measure (ℤ → Bool)).real S)) := by
    refine (BD.tendsto_real hν hS).congr fun j => ?_
    rw [em_cnt _ _ hS.isOpen.measurableSet,en]
  have t2 {S : Set (ℤ → Bool)} (hS : IsClopen S) :
      Tendsto (fun j => (cnt 0 (e j) S : ℝ)/(e j : ℝ)) U
        (𝓝 ((μ : Measure (ℤ → Bool)).real S)) := by
    refine (BD.tendsto_real hμ hS).congr fun j => ?_
    have : e j-1+1 = e j := by have := se j; omega
    rw [em_cnt _ _ hS.isOpen.measurableSet,this,Nat.zero_add]
  have hB {S : Set (ℤ → Bool)} (hS : IsClopen S) : IsClopen (Bs ∩ Dz ⁻¹' S) :=
    isClopen_Bs.inter (hS.preimage continuous_Dz)
  have cB (j : ℕ) (S : Set (ℤ → Bool)) :
      cnt (s j) (e j) (Bs ∩ Dz ⁻¹' S) = cnt (P (a j)) (P (b j)) S := cnt_Bs _ _ _
  -- ν is a law on the hull, with exchanged points and derivatives in the hull
  have hL : (ν : Measure (ℤ → Bool)) ∈ Law FC.Yh := by
    refine Ll.law_of_bad hi fun i m => null_lim (B := i.natAbs) hU grow (fun j => ?_)
      (t1 (Ll.clopen_bad i m))
    refine (Finset.card_le_card (t := Finset.range i.natAbs) fun z hz => ?_).trans
      (Finset.card_range _).le
    rw [Finset.mem_range]
    by_contra c
    exact Ll.good (fun n => Kz_nat n) (by omega) m (Finset.mem_filter.1 hz).2
  have n1 (i : ℤ) (m : ℕ) : (ν : Measure (ℤ → Bool)).real (Cx i m) = 0 :=
    null_lim hU grow (fun j => cnt_Cx (f2 j) i m) (t1 (clopen_Cx i m))
  have n2 (i : ℤ) (m : ℕ) : (ν : Measure (ℤ → Bool)).real (Bs ∩ Dz ⁻¹' Cx i m) = 0 :=
    null_lim hU grow (fun j => (cB j _).trans_le (cnt_Cx (f1 j) i m)) (t1 (hB (clopen_Cx i m)))
  have h1 : ∀ᵐ x ∂(ν : Measure (ℤ → Bool)), cpl x ∈ FC.Yh := by
    have : ∀ᵐ x ∂(ν : Measure (ℤ → Bool)), ∀ (i : ℤ) (m : ℕ), x ∉ Cx i m :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun m =>
        measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 (n1 i m))
    filter_upwards [this] with x hx
    refine mem_Yh_iff.2 fun i m => ?_
    rw [wd_cpl']
    exact not_not.1 (hx i m)
  have h2 : ∀ᵐ x ∂(ν : Measure (ℤ → Bool)), x ∈ Bs → cpl (Dz x) ∈ FC.Yh := by
    have : ∀ᵐ x ∂(ν : Measure (ℤ → Bool)), ∀ (i : ℤ) (m : ℕ), x ∉ Bs ∩ Dz ⁻¹' Cx i m :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun m =>
        measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 (n2 i m))
    filter_upwards [this] with x hx b
    refine mem_Yh_iff.2 fun i m => ?_
    rw [wd_cpl']
    exact not_not.1 fun q => hx i m ⟨b,q⟩
  have st := starts hD hL h1 h2
  -- the share of the last interval
  have r1 (j : ℕ) : ((n j+1 : ℕ) : ℝ)/(e j : ℝ) ∈ Icc (0 : ℝ) 1 := by
    have : (0 : ℝ) < e j := by exact_mod_cast (Nat.zero_le _).trans_lt (se j)
    refine ⟨by positivity,(div_le_one this).2 ?_⟩
    have := en j
    exact_mod_cast (by omega : n j+1 ≤ e j)
  obtain ⟨β,hβ,tβ⟩ := isCompact_Icc.ultrafilter_le_nhds
    (U.map fun j => ((n j+1 : ℕ) : ℝ)/(e j : ℝ)) (tendsto_principal.2 (Filter.Eventually.of_forall r1))
  have tβ : Tendsto (fun j => ((n j+1 : ℕ) : ℝ)/(e j : ℝ)) U (𝓝 β) := tβ
  have pt (j : ℕ) (x : ℝ) :
      ((n j+1 : ℕ) : ℝ)/(e j : ℝ)*(x/((n j+1 : ℕ) : ℝ)) = x/(e j : ℝ) := by
    have h : ((n j+1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_mul_div_comm,mul_comm,mul_div_mul_right _ _ h]
  have main {S : Set (ℤ → Bool)} (hS : IsClopen S) :
      β*((ν : Measure (ℤ → Bool)).real S+(ν : Measure (ℤ → Bool)).real (Bs ∩ Dz ⁻¹' S)) ≤
        (μ : Measure (ℤ → Bool)).real S := by
    refine le_of_tendsto_of_tendsto' (tβ.mul ((t1 hS).add (t1 (hB hS)))) (t2 hS) fun j => ?_
    rw [mul_add,pt,pt,← add_div,cB]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := cnt_two (S := S) (s := P (a j)) (P_mono (sep j)) (le_refl (e j)) (se j).le
    rw [add_comm]; exact_mod_cast this
  have share : c ≤ β*(ν : Measure (ℤ → Bool)).real Bs := by
    have := tβ.mul (t1 isClopen_Bs)
    refine ge_of_tendsto this (hU ?_)
    filter_upwards [low] with j hj
    have q := cB j univ
    rw [preimage_univ,inter_univ,cnt_univ] at q
    have : (0 : ℝ) < e j := by exact_mod_cast (Nat.zero_le _).trans_lt (se j)
    rw [pt,q,le_div_iff₀ this]
    exact hj
  have fA : IsFiniteMeasure (BD.A (ν : Measure (ℤ → Bool))) := by unfold BD.A; infer_instance
  let β' : ℝ≥0 := ⟨β,hβ.1⟩
  have val (S : Set (ℤ → Bool)) (hS : MeasurableSet S) :
      (β' • ((ν : Measure (ℤ → Bool))+BD.A ν)).real S =
        β*((ν : Measure (ℤ → Bool)).real S+(ν : Measure (ℤ → Bool)).real (Bs ∩ Dz ⁻¹' S)) := by
    rw [measureReal_nnreal_smul_apply,measureReal_add_apply]
    congr 2
    rw [measureReal_def,Ll.A_cyl hS]; rfl
  have le : β' • ((ν : Measure (ℤ → Bool))+BD.A ν) ≤ (μ : Measure (ℤ → Bool)) := by
    refine TwoSided.le_of_forall_segCylinder_le fun i m w => ?_
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    have := main (TwoSided.isClopen_segCylinder i w)
    rw [← val _ (TwoSided.measurableSet_segCylinder i w)] at this
    exact this
  have fin := ENNReal.toReal_mono (measure_ne_top _ _) (le Gh)
  change (β' • ((ν : Measure (ℤ → Bool))+BD.A ν)).real Gh ≤ (μ : Measure (ℤ → Bool)).real Gh at fin
  rw [val _ meas_Gh] at fin
  refine share.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hβ.1) fin)
  have sub : Bs ⊆ Gh ∪ (Bs ∩ Dz ⁻¹' Gh) ∪ (Bs ∩ (Ghᶜ ∩ Dz ⁻¹' Ghᶜ)) := fun x hx => by
    by_cases p : x ∈ Gh
    · exact .inl (.inl p)
    by_cases q : Dz x ∈ Gh
    · exact .inl (.inr ⟨hx,q⟩)
    · exact .inr ⟨hx,p,q⟩
  have z : (ν : Measure (ℤ → Bool)).real (Bs ∩ (Ghᶜ ∩ Dz ⁻¹' Ghᶜ)) = 0 :=
    (measureReal_eq_zero_iff).2 st
  calc _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by rw [z,add_zero]; exact measureReal_union_le _ _

/-- The mass from a lower bound for the shares (P(b)-b-1)/P(P(b)). -/
theorem mass (hD : ¬ Tgt.Dekking) (s : Splits) {c : ℝ}
    (low : ∀ᶠ b : ℕ in atTop, c*(P (P b) : ℝ) ≤ (P b : ℝ)-b-1) :
    ∃ μ ∈ Ll.PL, c ≤ μ.real Gh := by
  have key (j : ℕ) : ∃ a, j+9 ≤ a ∧ Odd a (left a) ∧ Odd (P a) (P (left a)) := by
    obtain ⟨t,ht,y,hy,h,g⟩ := s (j+9)
    obtain ⟨m,rfl⟩ : ∃ m, t = m+2 := ⟨t-2,by omega⟩
    have o := odd_copy hy h g
    have a3 := grows (le_refl 3) (m+2)
    have ab := order_one m
    rw [show m+3 = (m+2)+1 by rfl,Function.iterate_succ_apply'] at ab
    rw [show m+2 = (m+1)+1 by rfl,Function.iterate_succ_apply' right] at o
    set a := left^[m+1+1] 3
    set b := right^[m+1] 3
    change 3+(m+2) ≤ a at a3
    change left a ≤ b at ab
    have g1 := (left_gap (show 5 ≤ a by omega)).1
    have pb := le_P b
    have pa := le_P a
    have pm := P_mono g1
    have pn := P_mono ab
    exact ⟨a,by omega,o.sub le_rfl g1 (by unfold right; omega),
      o.sub pa pm (by unfold right; omega)⟩
  choose a a9 o1 o2 using key
  have lt (j : ℕ) : a j < left (a j) := by
    have := left_gap (show 5 ≤ a j by have := a9 j; omega)
    have := a9 j
    omega
  have lp (j : ℕ) : left (a j)+1 = P (a j) := by
    have := le_P (a j)
    have := a9 j
    change P (a j)-1+1 = _; omega
  refine mass_of hD (a := a) (b := fun j => left (a j)) lt (fun j => by have := lp j; omega) ?_
    (fun j => (o1 j).cw (lt j).le) (fun j => (o2 j).cw (P_mono (lt j).le)) ?_
  · refine tendsto_atTop.2 fun M => (eventually_ge_atTop (3*M+20)).mono fun j hj => ?_
    have g := (left_gap (show 5 ≤ a j by have := a9 j; omega)).2
    have := a9 j
    have := lt j
    have := P_growth (lt j).le
    have := P_growth (P_mono (lt j).le)
    omega
  · have ta : Tendsto (fun j => left (a j)) atTop atTop :=
      tendsto_atTop_mono (fun j => by
        change j ≤ _; have := a9 j; have := lt j; omega) tendsto_id
    filter_upwards [ta.eventually low] with j hj
    have : P (a j) ≤ P (left (a j)) := P_mono (lt j).le
    rw [Nat.cast_sub this,← lp j]
    push_cast
    linarith

/-- By hand: a mass of at least 1/9. -/
theorem mass_hand (hD : ¬ Tgt.Dekking) (s : Splits) : ∃ μ ∈ Ll.PL, 1/9 ≤ μ.real Gh := by
  refine mass hD s ?_
  filter_upwards [eventually_ge_atTop 200] with b hb
  have h1 : (4*b : ℝ) ≤ 3*P b+2 := by exact_mod_cast PR.P_four b
  have h2 : (P (P b) : ℝ) ≤ 2*P b := by exact_mod_cast PR.P_le_two (P b)
  have h3 : (b : ℝ) ≤ P b := by exact_mod_cast le_P b
  have h4 : (200 : ℝ) ≤ b := by exact_mod_cast hb
  linarith

/-- The mass of G in every ergodic decomposition of a prefix limit is μ(Gh). -/
theorem mass_all {μ : Measure (ℤ → Bool)} (h : μ ∈ Ll.PL) {α : Type*} [MeasurableSpace α]
    {π : Measure α} {κ : ProbabilityTheory.Kernel α (ℤ → Bool)}
    [ProbabilityTheory.IsMarkovKernel κ] (e : π.bind κ = μ)
    (he : ∀ᵐ a ∂π, Ergodic (zsh 1) (κ a)) : π.real {a | G (κ a)} = μ.real Gh := by
  rw [measureReal_def,mass_eq (Ll.PL_law h) e he]; rfl

/-- By hand: for some prefix limit, the class G has the mass 1/9 in every ergodic decomposition. -/
theorem claim_hand (hD : ¬ Tgt.Dekking) (s : Splits) : ∃ μ ∈ Ll.PL,
    ∀ {α : Type} [MeasurableSpace α] (π : Measure α)
      (κ : ProbabilityTheory.Kernel α (ℤ → Bool)) [ProbabilityTheory.IsMarkovKernel κ],
      π.bind κ = μ → (∀ᵐ a ∂π, Ergodic (zsh 1) (κ a)) → 1/9 ≤ π.real {a | G (κ a)} := by
  obtain ⟨μ,h,l⟩ := mass_hand hD s
  exact ⟨μ,h,fun π κ _ e he => by rwa [mass_all h e he]⟩

#print axioms mass
#print axioms mass_all
#print axioms claim_hand
#print axioms mass_hand
end Kol.Split
