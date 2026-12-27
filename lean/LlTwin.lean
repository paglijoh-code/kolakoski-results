import LlAtom
import LlComp

/-! limit-laws, Section 6, Theorem 10: reflected components of a row average. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG
open Kol.FL (Law Gd)
open Kol.OM (cpl cpl_cpl)
open Kol.DZ.Ray (palm_cpl)
open Kol.FS (law_MX)
open scoped Classical ENNReal

/-! ### The combinatorial part -/

section comb
variable {X : Type*} {a : X → ℝ≥0∞} {C T : X → X} {U : ℝ≥0∞}

/-- The mass of the other member of a reflected pair. -/
noncomputable def tw (a : X → ℝ≥0∞) (C : X → X) (x : X) : ℝ≥0∞ := if C x = x then 0 else a (C x)

/-- The mass of x if x is its own reflection. -/
noncomputable def sm (a : X → ℝ≥0∞) (C : X → X) (x : X) : ℝ≥0∞ := if C x = x then a x else 0

lemma flip_split : ∑' x, a x*a (C x) = ∑' x, a x*tw a C x+∑' x, sm a C x*sm a C x := by
  rw [← tsum_add]
  refine tsum_congr fun x => ?_
  by_cases h : C x = x <;> simp [tw,sm,h]

/-- One fibre of T carries at most the square of the mass of its image. -/
lemma fibre (cc : ∀ x, C (C x) = x) (hT : ∀ x y, a x ≠ 0 → a y ≠ 0 → T x = T y → y = x ∨ y = C x)
    (h : ∀ x, a x ≠ 0 → U*(a x+tw a C x) ≤ a (T x)) (z : X) :
    ∑' x : T ⁻¹' {z}, U^2*(a x*(a x+tw a C x)) ≤ a z*a z := by
  by_cases e : ∃ x, T x = z ∧ a x ≠ 0
  · obtain ⟨x,rfl,hx⟩ := e
    have l : ∑' y : T ⁻¹' {T x}, U^2*(a y*(a y+tw a C y)) ≤
        ∑ y ∈ ({x,C x} : Finset X), U^2*(a y*(a y+tw a C y)) := by
      rw [tsum_subtype (T ⁻¹' {T x}) fun y => U^2*(a y*(a y+tw a C y))]
      rw [tsum_eq_sum (s := ({x,C x} : Finset X)) fun y hy => ?_]
      · exact Finset.sum_le_sum fun y _ => indicator_le_self _ _ y
      · by_cases m : y ∈ T ⁻¹' {T x}
        · rw [indicator_of_mem m]
          by_contra n
          have ay : a y ≠ 0 := fun g => n (by rw [g]; simp)
          have := hT x y hx ay (show T y = T x from m).symm
          exact hy (by simpa using this)
        · exact indicator_of_notMem m _
    refine l.trans ?_
    have g := h x hx
    have k : ∑ y ∈ ({x,C x} : Finset X), U^2*(a y*(a y+tw a C y)) =
        U*(a x+tw a C x)*(U*(a x+tw a C x)) := by
      by_cases c : C x = x
      · simp only [tw,c,ite_true,Finset.pair_eq_singleton,Finset.sum_singleton]; ring
      · rw [Finset.sum_pair (Ne.symm c)]
        simp only [tw,cc,ite_eq_right c,ite_eq_right (Ne.symm c)]; ring
    rw [k]
    exact mul_le_mul' g g
  · push Not at e
    have : ∑' x : T ⁻¹' {z}, U^2*(a x*(a x+tw a C x)) = 0 :=
      tsum_eq_zero_iff.2 fun x => by rw [e x.1 x.2]; simp
    rw [this]; exact zero_le

lemma pairs_le (cc : ∀ x, C (C x) = x)
    (hT : ∀ x y, a x ≠ 0 → a y ≠ 0 → T x = T y → y = x ∨ y = C x)
    (h : ∀ x, a x ≠ 0 → U*(a x+tw a C x) ≤ a (T x)) :
    U^2*(∑' x, a x*a x+∑' x, a x*tw a C x) ≤ ∑' x, a x*a x := by
  rw [← tsum_add,← ENNReal.tsum_mul_left]
  have e : ∑' x, U^2*(a x*a x+a x*tw a C x) = ∑' x, U^2*(a x*(a x+tw a C x)) :=
    tsum_congr fun x => by ring
  rw [e,← tsum_fiberwise (fun x => U^2*(a x*(a x+tw a C x))) T]
  exact tsum_le_tsum fun z => fibre cc hT h z

lemma syms_le (hT : ∀ x y, a x ≠ 0 → a y ≠ 0 → T x = T y → y = x ∨ y = C x)
    (h : ∀ x, a x ≠ 0 → U*(a x+tw a C x) ≤ a (T x))
    (hs : ∀ x, a x ≠ 0 → C x = x → C (T x) ≠ T x) :
    (1+U^2)*∑' x, sm a C x*sm a C x ≤ ∑' x, a x*a x := by
  let F := {x | a x ≠ 0 ∧ C x = x}
  let b (x : X) : ℝ≥0∞ := if C x = x then 0 else a x
  have e : ∑' x, a x*a x = ∑' x, sm a C x*sm a C x+∑' x, b x*b x := by
    rw [← tsum_add]
    refine tsum_congr fun x => ?_
    by_cases c : C x = x <;> simp [b,sm,c]
  rw [e,add_mul,one_mul]
  refine add_le_add le_rfl ?_
  rw [← ENNReal.tsum_mul_left]
  have inj : Function.Injective fun x : F => T x.1 := fun x y g => Subtype.ext <| by
    rcases hT x.1 y.1 x.2.1 y.2.1 g with k | k
    · exact k.symm
    · rw [k,x.2.2]
  have r : ∑' x, U^2*(sm a C x*sm a C x) = ∑' x : F, U^2*(sm a C x*sm a C x) := by
    refine (tsum_subtype_eq_of_support_subset
      (f := fun x => U^2*(sm a C x*sm a C x)) fun x g => ?_).symm
    by_contra n
    refine g ?_
    change U^2*(sm a C x*sm a C x) = 0
    by_cases c : C x = x
    · have : a x = 0 := by by_contra z; exact n ⟨z,c⟩
      simp [sm,this]
    · simp [sm,c]
  rw [r]
  refine le_trans (tsum_le_tsum fun x : F => ?_)
    (tsum_comp_le_tsum_of_injective inj fun y => b y*b y)
  have g := h x.1 x.2.1
  have k : tw a C x.1 = 0 := ite_eq_left x.2.2
  rw [k,add_zero] at g
  have i : b (T x.1) = a (T x.1) := ite_eq_right (hs _ x.2.1 x.2.2)
  have j : sm a C x.1 = a x.1 := ite_eq_left x.2.2
  change _ ≤ b (T x.1)*b (T x.1)
  rw [i,j]
  calc U^2*(a x.1*a x.1) = U*a x.1*(U*a x.1) := by ring
    _ ≤ _ := mul_le_mul' g g

end comb

/-! ### The one-sided form of (6.1) -/

variable {μ ξ : Law}

/-- **(6.1), lower half**: the image of a pair of reflected atoms is an atom of mass at least u times
the mass of the pair. -/
theorem atom_step [IsFiniteMeasure μ] (hμ : μ ∈ RA) {bm bp : ℝ} (hr : Rate bm bp)
    (hb : MB FC.Yh bm bp) (b1 : 1 ≤ bm) (b2 : 1 ≤ bp) (h : at' μ ξ ≠ 0) :
    ENNReal.ofReal (bm/bp)*(at' μ ξ+tw (at' μ) (fun η => η.map cpl) ξ) ≤ at' μ (Palm ξ) := by
  have L := RA_law hμ
  have M := law_MX OM.Yh_sub_Xs L
  have g := atom_good M h
  have P := MX.prob g.1
  have PP := MX.prob g.palm.1
  have ac : Palm ξ ≪ μ := ((palm_ac (atom_ac M h) M g.1).trans (ac_R hμ).1)
  have full := atom_full M g.palm ac
  let G := Wa μ (Palm ξ)
  have mG : MeasurableSet G := measurableSet_Wa _
  have fG : (Palm ξ).real G = 1 := by
    rw [measureReal_def,(prob_compl_eq_zero_iff mG).1 (ae_iff.1 full)]; simp
  let S : Set (ℤ → Bool) := Bs ∩ Dz ⁻¹' G
  have mS : MeasurableSet S := measurableSet_Bs.inter (measurable_Dz mG)
  have law : Palm ξ ∈ DZ.Law FC.Yh := ⟨PP,g.palm.1.2.1,ac L.2.2⟩
  have bb := hb _ law
  -- the measure of S under ξ
  have q {ζ : Law} (hz : Gd ζ) (e : Palm ζ = Palm ξ) : ζ.real S = (mb (Palm ξ))⁻¹ := by
    have := MX.prob hz.1
    have p := Palm_real ζ mG
    rw [e,fG] at p
    have z : ζ.real Bs = (mb (Palm ξ))⁻¹ := by rw [← e]; exact Bs_real hz.1
    have z0 : ζ.real Bs ≠ 0 := by rw [z]; exact inv_ne_zero (by linarith [bb.1])
    rw [← z]
    change 1 = (ζ.real Bs)⁻¹*ζ.real S at p
    field_simp at p
    exact p.symm
  have r1 (ζ : Law) : μ.real (S ∩ Wa μ ζ) = (at' μ ζ).toReal*ζ.real S := by
    rw [measureReal_def,atom_restrict M mS,ENNReal.toReal_mul]; rfl
  have lower : ((at' μ ξ).toReal+(tw (at' μ) (fun η => η.map cpl) ξ).toReal)*(mb (Palm ξ))⁻¹ ≤
      μ.real S := by
    by_cases c : ξ.map cpl = ξ
    · have : tw (at' μ) (fun η => η.map cpl) ξ = 0 := ite_eq_left c
      rw [this,ENNReal.toReal_zero,add_zero,← q g rfl,← r1]
      exact measureReal_mono inter_subset_left (measure_ne_top _ _)
    · have t : tw (at' μ) (fun η => η.map cpl) ξ = at' μ (ξ.map cpl) := ite_eq_right c
      have e : Palm (ξ.map cpl) = Palm ξ := palm_cpl g.1
      have d : _root_.Disjoint (S ∩ Wa μ ξ) (S ∩ Wa μ (ξ.map cpl)) :=
        Set.disjoint_left.2 fun x hx hy => c ((show cK μ x = _ from hy.2).symm.trans hx.2)
      have v := measureReal_union (μ := μ) d (mS.inter (measurableSet_Wa _))
      rw [r1,r1,q g rfl,q g.cpl e] at v
      rw [t,add_mul,← v]
      exact measureReal_mono (union_subset inter_subset_left inter_subset_left)
        (measure_ne_top _ _)
  have up := (RA_bounds hμ hr b1 b2 G).2
  have A : (BD.A μ).real G = μ.real S := by rw [measureReal_def,A_cyl mG]; rfl
  rw [A] at up
  have fa (ζ : Law) : at' μ ζ ≠ ∞ := measure_ne_top _ _
  have ft : tw (at' μ) (fun η => η.map cpl) ξ ≠ ∞ := by
    unfold tw; split_ifs
    · exact ENNReal.zero_ne_top
    · exact fa _
  have b0 : 0 < bm := by linarith
  have p0 : 0 < bp := by linarith
  have m0 : 0 < mb (Palm ξ) := by linarith [bb.1]
  rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨fa ξ,ft⟩),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [ENNReal.toReal_add (fa _) ft]
  set s := (at' μ ξ).toReal+(tw (at' μ) (fun η => η.map cpl) ξ).toReal
  have s0 : 0 ≤ s := by positivity
  have w := lower.trans up
  change _ ≤ (at' μ (Palm ξ)).toReal/bm at w
  rw [le_div_iff₀ b0] at w
  have i : bp⁻¹ ≤ (mb (Palm ξ))⁻¹ := inv_anti₀ m0 bb.2
  calc bm/bp*s = s*bp⁻¹*bm := by ring
    _ ≤ s*(mb (Palm ξ))⁻¹*bm := by gcongr
    _ ≤ _ := w

/-- If K omits a smooth word, the derivative of a symmetric atom is not symmetric. -/
lemma sym_step [IsFiniteMeasure μ] (hμ : μ ∈ RA) {w : List Bool} (hw : DB.Smooth w)
    (ho : ¬ ∃ a, seg a (a+w.length) = w) (h : at' μ ξ ≠ 0) (c : ξ.map cpl = ξ) :
    (Palm ξ).map cpl ≠ Palm ξ := by
  intro d
  have L := RA_law hμ
  have M := law_MX OM.Yh_sub_Xs L
  have g := atom_good M h
  have n1 := (lemma1_3 g.1 g.2).1 c
  have n2 := (lemma1_3 g.palm.1 g.palm.2).1 d
  obtain ⟨m,y,hy⟩ := OM.misses_of_omitted hw ho
  have e : OM.ErgLaw (Palm ξ) := ⟨MX.prob g.palm.1,g.palm.2,
    ((palm_ac (atom_ac M h) M g.1).trans (ac_R hμ).1) L.2.2⟩
  rcases OM.thmC_b hy e 0 with k | k
  · obtain ⟨_,_,_,f,f1,f2,f3,_⟩ := k
    exact n1 ⟨f,f1,f2,f3⟩
  · obtain ⟨_,_,_,f,f1,f2,f3,_⟩ := k
    exact n2 ⟨f,f1,f2,f3⟩

/-- Same component. -/
noncomputable def eS (μ : Law) [IsFiniteMeasure μ] : ℝ := (μ.prod μ).real {p | cK μ p.1 = cK μ p.2}
/-- Reflected component. -/
noncomputable def eC (μ : Law) [IsFiniteMeasure μ] : ℝ :=
  (μ.prod μ).real {p | cK μ p.2 = (cK μ p.1).map cpl}

/-- The function R(u) of Theorem 10. -/
noncomputable def Rf (u : ℝ) : ℝ := (u^2)⁻¹-1+1/(1+u^2)

section main
variable [IsFiniteMeasure μ]

lemma atom_inj (M : μ ∈ MX) (ξ ζ : Law) (h : at' μ ξ ≠ 0) (h' : at' μ ζ ≠ 0)
    (e : Palm ξ = Palm ζ) : ζ = ξ ∨ ζ = ξ.map cpl :=
  Dk.lemma_73b (atom_good M h) (atom_good M h') e

/-- **Theorem 10**, for any rates b₋ ≤ b₊. -/
theorem theorem_ten (hμ : μ ∈ RA) {bm bp : ℝ} (hr : Rate bm bp) (hb : MB FC.Yh bm bp)
    (b1 : 1 ≤ bm) (b2 : 1 ≤ bp) {w : List Bool} (hw : DB.Smooth w)
    (ho : ¬ ∃ a, seg a (a+w.length) = w) : eC μ ≤ Rf (bm/bp)*eS μ := by
  have M := law_MX OM.Yh_sub_Xs (RA_law hμ)
  have st (ξ : Law) (h : at' μ ξ ≠ 0) := atom_step hμ hr hb b1 b2 h
  have p := pairs_le (T := Palm) (cplcpl) (atom_inj M) st
  have s := syms_le (T := Palm) (atom_inj M) st fun ξ h c => sym_step hμ hw ho h c
  have f := flip_split (a := at' μ) (C := fun η : Law => η.map cpl)
  rw [← pair_same] at p s
  rw [← pair_flip] at f
  set E := (μ.prod μ) {p | cK μ p.1 = cK μ p.2}
  set K := (μ.prod μ) {p | cK μ p.2 = (cK μ p.1).map cpl}
  set A := ∑' x, at' μ x*tw (at' μ) (fun η : Law => η.map cpl) x
  set B := ∑' x, sm (at' μ) (fun η : Law => η.map cpl) x*sm (at' μ) (fun η : Law => η.map cpl) x
  have fE : E ≠ ∞ := measure_ne_top _ _
  have fK : K ≠ ∞ := measure_ne_top _ _
  rw [f] at fK
  have fA := (ENNReal.add_ne_top.1 fK).1
  have fB := (ENNReal.add_ne_top.1 fK).2
  have u0 : 0 < bm/bp := by have : 0 < bm := by linarith
                            have : 0 < bp := by linarith
                            positivity
  have p' := ENNReal.toReal_mono fE p
  have s' := ENNReal.toReal_mono fE s
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal u0.le,
    ENNReal.toReal_add fE fA] at p'
  rw [ENNReal.toReal_mul,ENNReal.toReal_add ENNReal.one_ne_top (by finiteness),
    ENNReal.toReal_pow,ENNReal.toReal_ofReal u0.le,ENNReal.toReal_one] at s'
  have k : eC μ = A.toReal+B.toReal := by
    change K.toReal = _
    rw [f,ENNReal.toReal_add fA fB]
  have e : eS μ = E.toReal := rfl
  rw [k,e,Rf]
  set u := bm/bp
  have a1 : E.toReal+A.toReal ≤ (u^2)⁻¹*E.toReal := by
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]; linarith
  have a2 : B.toReal ≤ 1/(1+u^2)*E.toReal := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]; linarith
  linarith

/-- **Theorem 10**, by hand. -/
theorem theorem_ten_hand (hμ : μ ∈ RA) {w : List Bool} (hw : DB.Smooth w)
    (ho : ¬ ∃ a, seg a (a+w.length) = w) :
    eC μ ≤ 42979/61685*eS μ ∧ (42979/61685 : ℝ) < 0.697 := by
  have := theorem_ten hμ (rate_of_band band_hand (by norm_num) (by norm_num)) mb_hand
    (by norm_num) (by norm_num) hw ho
  refine ⟨this.trans_eq ?_,by norm_num⟩
  rw [Rf]; norm_num

/-- Always e′ ≤ e. -/
theorem reflected_le : eC μ ≤ eS μ := by
  have a : ∑' ξ : Law, at' μ (ξ.map cpl)*at' μ (ξ.map cpl) = ∑' ξ, at' μ ξ*at' μ ξ :=
    (Equiv.mk (fun η : Law => η.map cpl) (fun η : Law => η.map cpl) cplcpl cplcpl).tsum_eq
      fun ξ => at' μ ξ*at' μ ξ
  have h : 2*∑' ξ : Law, at' μ ξ*at' μ (ξ.map cpl) ≤ 2*∑' ξ, at' μ ξ*at' μ ξ := by
    calc _ = ∑' ξ : Law, 2*(at' μ ξ*at' μ (ξ.map cpl)) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' ξ : Law, (at' μ ξ*at' μ ξ+at' μ (ξ.map cpl)*at' μ (ξ.map cpl)) := by
        refine tsum_le_tsum fun ξ => ?_
        have f (ζ : Law) : at' μ ζ ≠ ∞ := measure_ne_top _ _
        lift at' μ ξ to NNReal using f ξ with x
        lift at' μ (ξ.map cpl) to NNReal using f _ with y
        norm_cast
        rw [← NNReal.coe_le_coe]; push_cast
        nlinarith [sq_nonneg ((x:ℝ)-y)]
      _ = _ := by rw [tsum_add,a,two_mul]
  rw [← pair_same,← pair_flip] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h)

/-- **Theorem 10**, remark: with finitely many components, e′ ≤ e/(1+u²). -/
theorem reflected_finite (hμ : μ ∈ RA) {bm bp : ℝ} (hr : Rate bm bp) (hb : MB FC.Yh bm bp)
    (b1 : 1 ≤ bm) (b2 : 1 ≤ bp) {w : List Bool} (hw : DB.Smooth w)
    (ho : ¬ ∃ a, seg a (a+w.length) = w) {F : Finset Law} (hF : Comps μ F) :
    eC μ ≤ eS μ/(1+(bm/bp)^2) := by
  have M := law_MX OM.Yh_sub_Xs (RA_law hμ)
  have st (ξ : Law) (h : at' μ ξ ≠ 0) := atom_step hμ hr hb b1 b2 h
  have s := syms_le (T := Palm) (atom_inj M) st fun ξ h c => sym_step hμ hw ho h c
  have f := flip_split (a := at' μ) (C := fun η : Law => η.map cpl)
  have z : ∑' x, at' μ x*tw (at' μ) (fun η : Law => η.map cpl) x = 0 := by
    refine tsum_eq_zero_iff.2 fun x => ?_
    by_contra n
    have hx := left_ne_zero_of_mul n
    have ht := right_ne_zero_of_mul n
    by_cases c : x.map cpl = x
    · exact ht (ite_eq_left c)
    · have e : tw (at' μ) (fun η : Law => η.map cpl) x = at' μ (x.map cpl) := ite_eq_right c
      rw [e] at ht
      have g := atom_good M hx
      have g' := atom_good M ht
      have m1 := hF.mem_of_ac g.1 g.2 (atom_ac M hx)
      have m2 := hF.mem_of_ac g'.1 g'.2 (atom_ac M ht)
      exact c ((three_a_perm M (ac_R hμ).1 (ac_R hμ).2 hF).injOn m2 m1 (palm_cpl g.1))
  rw [z,zero_add,← pair_flip] at f
  rw [← f,← pair_same] at s
  have s' := ENNReal.toReal_mono (measure_ne_top _ _) s
  have : 0 < bm := by linarith
  have : 0 < bp := by linarith
  have u0 : 0 < bm/bp := by positivity
  rw [ENNReal.toReal_mul,ENNReal.toReal_add ENNReal.one_ne_top (by finiteness),
    ENNReal.toReal_pow,ENNReal.toReal_ofReal u0.le,ENNReal.toReal_one] at s'
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact s'

end main

/-! ### The extreme case -/

/-- The words that occur in some point of Z. -/
def Occ (Z : Set (ℤ → Bool)) (w : List Bool) : Prop := ∃ x ∈ Z, ∃ a : ℤ, wd x a w.length = w

lemma occ_E {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (a : ℤ) {w : List Bool}
    (h : wd (Dz x) a w.length = w) :
    wd x (rs x a) (E (x (rs x a)) w).length = E (x (rs x a)) w := by
  have n := hx.zsh (rs x a)
  have r : IsRS (zsh (rs x a) x) 0 := isRS_zsh.2 (by rw [zero_add]; exact isRS_rs hx h0 a)
  have e := wd_rs n r w.length
  rw [Dz_shift hx h0,wd_zsh,wd_zsh,zero_add,zero_add,h,zsh_apply,zero_add] at e
  have l := congrArg List.length e
  rw [length_wd] at l
  rw [← l]; exact e

lemma occ_step {Z : Set (ℤ → Bool)} (hZ : Z ⊆ Xs) (hc : ∀ x ∈ Z, cpl x ∈ Z)
    (hd : ∀ y ∈ Z, ∃ x ∈ Z, x ∈ Bs ∧ Dz x = y) (c : Bool) {w : List Bool} (h : Occ Z w) :
    Occ Z (E c w) := by
  obtain ⟨y,hy,a,ha⟩ := h
  obtain ⟨x,hx,hB,rfl⟩ := hd y hy
  have r := mem_Bs_iff.1 hB
  by_cases e : x (rs x a) = c
  · exact ⟨x,hx,_,e ▸ occ_E (noTri_of_mem_Xs (hZ hx)) r a ha⟩
  · have k := occ_E (noTri_of_mem_Xs (hZ (hc x hx))) (isRS_cpl.2 r) a (by rwa [OM.Dz_cpl])
    have e' : cpl x (rs (cpl x) a) = c := by
      rw [rs_cpl]; change (!x (rs x a)) = c
      cases c <;> simpa using e
    rw [e'] at k
    exact ⟨cpl x,hc x hx,_,k⟩

lemma occ_Wf {Z : Set (ℤ → Bool)} (hZ : Z ⊆ Xs) (hc : ∀ x ∈ Z, cpl x ∈ Z)
    (hd : ∀ y ∈ Z, ∃ x ∈ Z, x ∈ Bs ∧ Dz x = y) (ts : List Bool) :
    ∀ w, Occ Z w → Occ Z (Wf w ts) := by
  induction ts with
  | nil => exact fun w h => h
  | cons t ts ih => exact fun w h => ih _ (occ_step hZ hc hd t h)

/-- **Theorem 10, the extreme case**: a row average whose support is closed under the exchange
forces every smooth word into K. -/
theorem extreme {μ : Law} (hμ : μ ∈ RA) (hc : ∀ x ∈ μ.support, cpl x ∈ μ.support)
    {w : List Bool} (hw : DB.Smooth w) : ∃ a, seg a (a+w.length) = w := by
  have L := RA_law hμ
  have M := law_MX OM.Yh_sub_Xs L
  have := L.1
  have sY : μ.support ⊆ FC.Yh :=
    Measure.support_subset_of_isClosed OM.isClosed_Yh (mem_ae_iff.2 L.2.2)
  have hZ := sY.trans OM.Yh_sub_Xs
  have cl : IsClosed (OM.DA μ.support) :=
    ((Measure.isClosed_support.inter OM.isClopen_Bs.1).isCompact.image OM.continuous_Dz).isClosed
  have z : Palm μ (OM.DA μ.support)ᶜ = 0 := by
    have h0 : μ (Bs ∩ Dz ⁻¹' (OM.DA μ.support)ᶜ) = 0 :=
      measure_mono_null (show _ ⊆ μ.supportᶜ from fun x hx hs => hx.2 ⟨x,⟨hs,hx.1⟩,rfl⟩)
        Measure.measure_compl_support
    rw [Palm_apply μ cl.measurableSet.compl,h0,mul_zero]
  have sub : μ.support ⊆ OM.DA μ.support :=
    Measure.support_subset_of_isClosed cl (mem_ae_iff.2 ((ac_R hμ).2 z))
  have hd : ∀ y ∈ μ.support, ∃ x ∈ μ.support, x ∈ Bs ∧ Dz x = y := fun y hy => by
    obtain ⟨x,⟨h1,h2⟩,h3⟩ := sub hy
    exact ⟨x,h1,h2,h3⟩
  obtain ⟨c,ts,A,B,e,-,-⟩ := OM.tile_embedding w hw 0
  obtain ⟨x,hx⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have o : Occ μ.support [c] := by
    by_cases g : x 0 = c
    · exact ⟨x,hx,0,by change wd x 0 1 = _; rw [wd_one,g]⟩
    · refine ⟨cpl x,hc x hx,0,?_⟩
      change wd (cpl x) 0 1 = _
      rw [wd_one]
      change [!x 0] = [c]
      cases c <;> simpa using g
  obtain ⟨y,hy,a,ha⟩ := occ_Wf hZ hc hd ts _ o
  obtain ⟨p,hp⟩ := sY hy a (Wf [c] ts).length
  rw [ha] at hp
  change W c ts = _ at hp
  have q : A++w++B = seg p (p+A.length)++seg (p+A.length) (p+A.length+w.length)++
      seg (p+A.length+w.length) (p+(W c ts).length) := by
    have l := congrArg List.length e
    simp only [List.length_append] at l
    rw [seg_append (by omega) (by omega),seg_append (by omega) (by omega),← e]; exact hp
  have i := List.append_inj_left q (by simp [length_seg])
  have j := List.append_inj_right i (by simp [length_seg])
  exact ⟨_,j.symm⟩

end Kol.Ll
#print axioms Kol.Ll.theorem_ten_hand
#print axioms Kol.Ll.reflected_le
#print axioms Kol.Ll.reflected_finite
#print axioms Kol.Ll.extreme
