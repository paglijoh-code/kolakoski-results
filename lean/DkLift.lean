import DkBack
import Foundations.Dynamics.Ergodic.MutuallySingular

/-! dekking-law, Lemma 7.3(b),(c): the two ergodic lifts of a component and their probabilities. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory
open Kol.OM (cpl cpl_cpl Dz_cpl)
open Kol.DZ.Ray (cpl_MX palm_cpl)
variable {x : ℤ → Bool} {η ξ ξ₁ : Law} {Φ T : Law → ℝ}

/-- A symmetric event among cut points is seen by the derivative. -/
lemma sym_event {S : Set (ℤ → Bool)} (h : ∀ x, cpl x ∈ S ↔ x ∈ S) (hx : x ∈ Xs) (h0 : x ∈ Bs) :
    lf true (Dz x) ∈ S ↔ x ∈ S := by
  cases e : x 0 with
  | true => rw [lf_Dz ⟨hx,mem_Bs_iff.1 h0,e⟩]
  | false =>
    have := lf_Dz (c := true) (x := cpl x) ⟨cpl_mem_Xs hx,isRS_cpl.2 (mem_Bs_iff.1 h0),by simp [cpl,e]⟩
    rw [Dz_cpl] at this
    rw [this,h]

/-- **Lemma 7.3(b)**: an ergodic law has at most two ergodic lifts, exchanged by the letter swap. -/
theorem lemma_73b (g : Gd ξ) (g₁ : Gd ξ₁) (e : Palm ξ = Palm ξ₁) : ξ₁ = ξ ∨ ξ₁ = ξ.map cpl := by
  by_contra! n
  have p := MX.prob g.1
  have p₁ := MX.prob g₁.1
  have pc := MX.prob g.cpl.1
  obtain ⟨A,mA,a,a'⟩ := g.2.mutuallySingular_of_ne g₁.2 n.1.symm
  obtain ⟨B,mB,b,b'⟩ := g.cpl.2.mutuallySingular_of_ne g₁.2 n.2.symm
  rw [Measure.map_apply measurable_cpl' mB] at b
  have mc := measurable_cpl' (mA.inter mB)
  let S := (A ∩ B) ∪ cpl ⁻¹' (A ∩ B)
  have mS : MeasurableSet S := (mA.inter mB).union mc
  have hS (x : ℤ → Bool) : cpl x ∈ S ↔ x ∈ S := by
    simp only [S,mem_union,mem_preimage,cpl_cpl]; exact or_comm
  have mF : MeasurableSet (lf true ⁻¹' S) := measurable_lf true mS
  have z : ξ S = 0 := by
    refine measure_union_null (measure_mono_null inter_subset_left a) ?_
    exact measure_mono_null (show cpl ⁻¹' (A ∩ B) ⊆ cpl ⁻¹' B from preimage_mono inter_subset_right) b
  have z₁ : ξ₁ Sᶜ = 0 := by
    refine measure_mono_null (t := Aᶜ ∪ Bᶜ) (fun x hx => ?_) (measure_union_null a' b')
    rw [← compl_inter]; exact fun h => hx (.inl h)
  have X {ζ : Law} (hz : ζ ∈ MX) {U : Set (ℤ → Bool)} (mU : MeasurableSet U) (hU : ∀ x, cpl x ∈ U ↔ x ∈ U)
      (h : ζ U = 0) : Palm ζ (lf true ⁻¹' U) = 0 := by
    rw [palm_null hz (measurable_lf true mU)]
    refine measure_mono_null (t := U ∪ Xsᶜ) (fun x hx => ?_) (measure_union_null h hz.2.2)
    by_cases c : x ∈ Xs
    · exact .inl ((sym_event hU c hx.1).1 hx.2)
    · exact .inr c
  have u := X g.1 mS hS z
  have v := X g₁.1 mS.compl (fun x => not_congr (hS x)) z₁
  rw [e] at u
  have := MX.prob (MX.palm_mem g₁.1)
  have w := measure_add_measure_compl (μ := Palm ξ₁) mF
  rw [u,preimage_compl.symm,v,measure_univ,add_zero] at w
  exact zero_ne_one w

lemma palm_swap (h : η ∈ MX) : Palm (η.map cpl) = Palm η := palm_cpl h

/-- **Lemma 7.3(c)**, level 0: given the derived component, both lifts have probability ½. -/
theorem lemma_73c_zero (hΦ : Nice Φ) (hc : Nice fun η => Φ (η.map cpl)) (hT : Nice T) :
    Ex (fun η => Φ η*T (Palm η)) = Ex fun η => (1/2*Φ η+1/2*Φ (η.map cpl))*T (Palm η) := by
  have a := ex_cpl (Φ := fun η => Φ η*T (Palm η)) (hΦ.mul hT.palm).1
  have a' : Ex (fun η => Φ (η.map cpl)*T (Palm η)) = Ex fun η => Φ η*T (Palm η) := by
    rw [← a]; exact ex_congr fun η g => by rw [palm_swap g.1]
  have e : (fun η => (1/2*Φ η+1/2*Φ (η.map cpl))*T (Palm η)) =
      fun η => 1/2*(Φ η*T (Palm η))+1/2*(Φ (η.map cpl)*T (Palm η)) := by funext η; ring
  rw [e,ex_add ((Nice.con _).mul (hΦ.mul hT.palm)) ((Nice.con _).mul (hc.mul hT.palm)),ex_mulc,ex_mulc,a']
  ring

/-- **Lemma 7.3(c)**, levels i ≥ 1: the law of Ξ_i is that of the component of a point of law np, and
given Ξ_{i+1} = D_*Ξ_i the values ξ and Cξ have probabilities (1+ξ[2])/3 and (2−ξ[2])/3. -/
theorem lemma_73c (hΦ : Nice Φ) (hc : Nice fun η => Φ (η.map cpl)) (hT : Nice T) :
    ∫ x, Φ (Kp x)*T (Palm (Kp x)) ∂np =
      ∫ x, ((1+freq (Kp x))/3*Φ (Kp x)+(2-freq (Kp x))/3*Φ ((Kp x).map cpl))*T (Palm (Kp x)) ∂np := by
  have n1 := hΦ.mul hT.palm
  have n2 := hc.mul hT.palm
  have nm := nice_mb
  have w1 : Nice fun η => mb η/3 := by
    have := (Nice.con (1/3)).mul nm
    exact (show (fun η => 1/3*mb η) = fun η => mb η/3 by funext η; ring) ▸ this
  have w2 : Nice fun η => 1-mb η/3 := (Nice.con 1).sub w1
  have G : Nice fun η => mb η/3*(Φ η*T (Palm η))+(1-mb η/3)*(Φ (η.map cpl)*T (Palm η)) :=
    (w1.mul n1).add (w2.mul n2)
  have e : (fun x => ((1+freq (Kp x))/3*Φ (Kp x)+(2-freq (Kp x))/3*Φ ((Kp x).map cpl))*T (Palm (Kp x))) =
      fun x => (fun η => mb η/3*(Φ η*T (Palm η))+(1-mb η/3)*(Φ (η.map cpl)*T (Palm η))) (Kp x) := by
    funext x; simp only [mb]; ring
  rw [e,np_comp G,np_comp n1]
  congr 1
  have s : Ex (fun η => (1-mb η/3)*(Φ (η.map cpl)*T (Palm η))*mb η) =
      Ex fun η => mb η/3*(Φ η*T (Palm η))*(3-mb η) := by
    rw [← ex_cpl (Φ := fun η => mb η/3*(Φ η*T (Palm η))*(3-mb η)) ((w1.mul n1).mul ((Nice.con 3).sub nm)).1]
    exact ex_congr fun η g => by rw [palm_swap g.1,mb_cpl g.1]; ring
  have d : (fun η => (mb η/3*(Φ η*T (Palm η))+(1-mb η/3)*(Φ (η.map cpl)*T (Palm η)))*mb η) =
      fun η => mb η/3*(Φ η*T (Palm η))*mb η+(1-mb η/3)*(Φ (η.map cpl)*T (Palm η))*mb η := by funext η; ring
  rw [d,ex_add ((w1.mul n1).mul nm) ((w2.mul n2).mul nm),s,
    ← ex_add ((w1.mul n1).mul nm) ((w1.mul n1).mul ((Nice.con 3).sub nm))]
  exact congrArg Ex (by funext η; ring)

end Kol.Dk
#print axioms Kol.Dk.lemma_73b
#print axioms Kol.Dk.lemma_73c_zero
#print axioms Kol.Dk.lemma_73c
