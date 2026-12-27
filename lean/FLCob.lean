import KolakoskiCore.FGNote

/-! free-levels: coboundaries of a law and of its derivative.

A sign is written as a Bool: `true` is -1. `Cob η φ` says that φ is a coboundary for η. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology
variable {μ ξ η : Measure (ℤ → Bool)}

/-- φ is a coboundary: g(Sy) = φ(y) g(y) almost everywhere, in signs. -/
def Cob (η : Measure (ℤ → Bool)) (φ : (ℤ → Bool) → Bool) : Prop :=
  ∃ g : (ℤ → Bool) → Bool, Measurable g ∧ ∀ᵐ y ∂η, g (zsh 1 y) = (φ y ^^ g y)

lemma meas_xor {α : Type*} [MeasurableSpace α] {f g : α → Bool} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => (f x ^^ g x) :=
  (measurable_of_countable fun p : Bool × Bool => (p.1 ^^ p.2)).comp (hf.prodMk hg)

lemma meas_and {α : Type*} [MeasurableSpace α] {f g : α → Bool} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => (f x && g x) :=
  (measurable_of_countable fun p : Bool × Bool => (p.1 && p.2)).comp (hf.prodMk hg)

lemma meas_not {α : Type*} [MeasurableSpace α] {f : α → Bool} (hf : Measurable f) :
    Measurable fun x => !f x := (measurable_of_countable (! ·)).comp hf

lemma meas_at (i : ℤ) : Measurable fun x : ℤ → Bool => x i := measurable_pi_apply i

lemma back_one (x : ℤ → Bool) : zsh (-1) (zsh 1 x) = x := by
  funext z; simp only [zsh_apply]; congr 1; omega

lemma one_back (x : ℤ → Bool) : zsh 1 (zsh (-1) x) = x := by
  funext z; simp only [zsh_apply]; congr 1; omega

lemma one_one (x : ℤ → Bool) : zsh 1 (zsh 1 x) = zsh 2 x := by
  funext z; simp only [zsh_apply]; congr 1; omega

lemma two_back' (x : ℤ → Bool) : zsh 2 (zsh (-1) x) = zsh 1 x := by
  funext z; simp only [zsh_apply]; congr 1; omega

lemma base_ae (hξ : ξ ∈ MX) {p : (ℤ → Bool) → Prop} :
    (∀ᵐ x ∂mB ξ, p x) ↔ ∀ᵐ x ∂ξ, x ∈ Bs → p x := by
  have := MX.prob hξ
  rw [ae_iff,mB_apply,mul_eq_zero,or_iff_right (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)),
    ae_iff]
  have e : {x | ¬ p x} ∩ Bs = {x | ¬ (x ∈ Bs → p x)} := by
    ext x
    exact ⟨fun h g => h.1 (g h.2),fun h => ⟨fun g => h fun _ => g,by_contra fun g => h fun j => absurd j g⟩⟩
  rw [e]

lemma ae_Q (hξ : ξ ∈ MX) : ∀ᵐ x ∂mB ξ, x ∈ Q (x 0) :=
  (base_ae hξ).2 ((ae_Xs hξ).mono fun _ hx hB => ⟨hx,mem_Bs_iff.1 hB,rfl⟩)

lemma palm_ae {p : (ℤ → Bool) → Prop} (hp : MeasurableSet {y | p y}) :
    (∀ᵐ y ∂Palm ξ, p y) ↔ ∀ᵐ x ∂mB ξ, p (Dz x) := by
  rw [palm_eq_map]
  exact ae_map_iff measurable_Dz.aemeasurable hp

/-- The product of φ over the run that starts at 0. -/
def col (φ : (ℤ → Bool) → Bool) (x : ℤ → Bool) : Bool := φ x ^^ (Dz x 0 && φ (zsh 1 x))

lemma Dz_zero (x : ℤ → Bool) : Dz x 0 = decide (x 0 = x 1) := by simp [Dz]

lemma measurable_col {φ : (ℤ → Bool) → Bool} (h : Measurable φ) : Measurable (col φ) :=
  meas_xor h (meas_and ((meas_at 0).comp measurable_Dz) (h.comp (measurable_zsh 1)))

/-- A coboundary equation can be solved on the run starts. -/
theorem cob_base (hξ : ξ ∈ MX) {φ : (ℤ → Bool) → Bool} (hφ : Measurable φ) :
    Cob ξ φ ↔ ∃ G : (ℤ → Bool) → Bool, Measurable G ∧
      ∀ᵐ x ∂mB ξ, G (fr x) = (col φ x ^^ G x) := by
  constructor
  · rintro ⟨g,hg,h⟩
    refine ⟨g,hg,(base_ae hξ).2 ?_⟩
    filter_upwards [h,(mp_zsh hξ 1).quasiMeasurePreserving.ae h] with x a b _
    rw [one_one] at b
    rw [fr_eq,col,Dz_zero]
    by_cases e : x 0 = x 1
    · rw [ite_eq_left e,b,a,decide_eq_true e,Bool.true_and,← Bool.xor_assoc,
        Bool.xor_comm (φ (zsh 1 x))]
    · rw [ite_eq_right e,a,decide_eq_false e,Bool.false_and,Bool.xor_false]
  · rintro ⟨G,hG,h⟩
    have h := (base_ae hξ).1 h
    refine ⟨fun x => if x (-1) = x 0 then (φ (zsh (-1) x) ^^ G (zsh (-1) x)) else G x,
      Measurable.ite (measurableSet_two (· = ·) (-1) 0)
        (meas_xor (hφ.comp (measurable_zsh _)) (hG.comp (measurable_zsh _))) hG,?_⟩
    filter_upwards [h,(mp_zsh hξ (-1)).quasiMeasurePreserving.ae h,ae_Xs hξ] with x a b hx
    have hN := noTri_of_mem_Xs hx
    have n1 := hN (-1)
    have n2 := hN (-2)
    norm_num at n1 n2
    have e0 : zsh 1 x (-1) = x 0 := rfl
    have e1 : zsh 1 x 0 = x 1 := rfl
    rw [e0,e1,back_one]
    by_cases h1 : x 0 = x 1
    · have h2 : ¬ x (-1) = x 0 := fun h => n1 h h1
      rw [ite_eq_left h1,ite_eq_right h2]
    · rw [ite_eq_right h1]
      by_cases h2 : x (-1) = x 0
      · rw [ite_eq_left h2]
        have o : zsh (-1) x 0 = zsh (-1) x 1 := h2
        have c := b (mem_Bs_iff.2 fun h => n2 h h2)
        rw [fr_eq,ite_eq_left o,two_back',col,Dz_zero,decide_eq_true o,Bool.true_and,one_back] at c
        rw [c,← Bool.xor_assoc,Bool.xor_comm (φ x)]
      · rw [ite_eq_right h2]
        have c := a (mem_Bs_iff.2 h2)
        rwa [fr_eq,ite_eq_right h1,col,Dz_zero,decide_eq_false h1,Bool.false_and,
          Bool.xor_false] at c

lemma fr_lf {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) : fr (lf c y) = lf (!c) (zsh 1 y) := by
  unfold FG.fr
  rw [Dz_lf h,lf_step h]

lemma lf_zero {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) : lf c y 0 = c := (lf_mem h c).2.2

/-- If the derivative is free, a property holds at almost every run start when it holds for both
lifts of almost every derived point. -/
lemma half (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : ¬ Locked (Palm ξ))
    {p : (ℤ → Bool) → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂mB ξ, p x) ↔ ∀ᵐ y ∂Palm ξ, ∀ c, p (lf c y) := by
  have L := (lemma1_3a hξ he h).2
  have mT : ∀ c, MeasurableSet {y | ¬ p (lf c y)} := fun c => (measurable_lf c hp).compl
  have q0 := ae_iff.1 (ae_Q hξ)
  constructor
  · intro g
    rw [ae_all_iff]
    intro c
    rw [ae_iff]
    have z : mB ξ ({x | x 0 = c} ∩ Dz ⁻¹' {y | ¬ p (lf c y)}) = 0 := by
      refine measure_mono_null ?_ (measure_union_null (ae_iff.1 g) q0)
      rintro x ⟨a,b⟩
      by_cases hx : x ∈ Q (x 0)
      · left
        have a' : x 0 = c := a
        rw [a'] at hx
        have b' : ¬ p (lf c (Dz x)) := b
        rwa [lf_Dz hx] at b'
      · exact .inr hx
    rw [L c _ (mT c)] at z
    simpa using z
  · intro g
    rw [ae_all_iff] at g
    rw [ae_iff]
    have z : ∀ c, mB ξ ({x | x 0 = c} ∩ Dz ⁻¹' {y | ¬ p (lf c y)}) = 0 := fun c => by
      rw [L c _ (mT c),ae_iff.1 (g c),mul_zero]
    refine measure_mono_null ?_ (measure_union_null (measure_iUnion_null z) q0)
    intro x a
    by_cases hx : x ∈ Q (x 0)
    · left
      refine mem_iUnion.2 ⟨x 0,rfl,?_⟩
      change ¬ p (lf (x 0) (Dz x))
      rwa [lf_Dz hx]
    · exact .inr hx

lemma measurable_pick {G : Bool → (ℤ → Bool) → Bool} (hG : ∀ c, Measurable (G c)) :
    Measurable fun x : ℤ → Bool => G (x 0) (Dz x) := by
  have e : (fun x : ℤ → Bool => G (x 0) (Dz x)) =
      fun x => if x 0 = true then G true (Dz x) else G false (Dz x) := by
    funext x; cases h : x 0 <;> simp
  rw [e]
  exact Measurable.ite (measurableSet_letter true) ((hG _).comp measurable_Dz)
    ((hG _).comp measurable_Dz)

/-- The coboundary equation over a free derivative. -/
theorem cob_free (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : ¬ Locked (Palm ξ))
    {φ : (ℤ → Bool) → Bool} (hφ : Measurable φ) :
    Cob ξ φ ↔ ∃ G : Bool → (ℤ → Bool) → Bool, (∀ c, Measurable (G c)) ∧
      ∀ᵐ y ∂Palm ξ, ∀ c, G (!c) (zsh 1 y) = (col φ (lf c y) ^^ G c y) := by
  have hX := ae_Xs (MX.palm_mem hξ)
  have me : ∀ {G : (ℤ → Bool) → Bool}, Measurable G →
      MeasurableSet {x | G (fr x) = (col φ x ^^ G x)} := fun hG =>
    measurableSet_eq_fun (hG.comp measurable_fr) (meas_xor (measurable_col hφ) hG)
  rw [cob_base hξ hφ]
  constructor
  · rintro ⟨G,hG,g⟩
    refine ⟨fun c y => G (lf c y),fun c => hG.comp (measurable_lf c),?_⟩
    filter_upwards [(half hξ he h (me hG)).1 g,hX] with y a hy c
    rw [← fr_lf hy]
    exact a c
  · rintro ⟨G,hG,g⟩
    refine ⟨fun x => G (x 0) (Dz x),measurable_pick hG,
      (half hξ he h (me (measurable_pick hG))).2 ?_⟩
    filter_upwards [g,hX] with y a hy c
    have hy' : zsh 1 y ∈ Xs := zsh_mem_Xs hy 1
    rw [fr_lf hy,lf_zero hy',lf_zero hy,Dz_lf hy',Dz_lf hy]
    exact a c

/-- Over a locked derivative the letter at a run start is a function of the derived point. -/
lemma lock_letter (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : Locked (Palm ξ)) :
    ∃ q : (ℤ → Bool) → Bool, Measurable q ∧ (∀ᵐ x ∂mB ξ, x 0 = q (Dz x)) ∧
      ∀ᵐ y ∂Palm ξ, q (zsh 1 y) = !q y := by
  obtain ⟨q,hq,g⟩ := (lemma1_3b hξ he h).2
  have g0 : ∀ᵐ x ∂mB ξ, x 0 = q (Dz x) := (base_ae hξ).2 (g.mono fun x hx hB => by
    have := hx hB 0
    rwa [rs_zero,zsh_zero] at this)
  refine ⟨q,hq,g0,(palm_ae (measurableSet_eq_fun (hq.comp (measurable_zsh 1)) (meas_not hq))).2 ?_⟩
  filter_upwards [g0,(base_mp hξ).quasiMeasurePreserving.ae g0,ae_Q hξ] with x a b hx
  obtain ⟨s1,s2⟩ := fr_spec hx
  change q (zsh 1 (Dz x)) = !q (Dz x)
  rw [← a,← s2,← b]
  exact s1.2.2

lemma measurable_sec {q : (ℤ → Bool) → Bool} (hq : Measurable q) :
    Measurable fun y => lf (q y) y := by
  have e : (fun y => lf (q y) y) = fun y => if q y = true then lf true y else lf false y := by
    funext y; cases h : q y <;> simp
  rw [e]
  exact Measurable.ite (hq (measurableSet_singleton true)) (measurable_lf _) (measurable_lf _)

/-- The coboundary equation over a locked derivative. -/
theorem cob_locked (hξ : ξ ∈ MX) {q : (ℤ → Bool) → Bool} (hq : Measurable q)
    (h : ∀ᵐ x ∂mB ξ, x 0 = q (Dz x)) {φ : (ℤ → Bool) → Bool} (hφ : Measurable φ) :
    Cob ξ φ ↔ Cob (Palm ξ) fun y => col φ (lf (q y) y) := by
  have mc : Measurable fun y => col φ (lf (q y) y) := (measurable_col hφ).comp (measurable_sec hq)
  have h' := (base_mp hξ).quasiMeasurePreserving.ae h
  have hQ := ae_Q hξ
  have hQ' := (base_mp hξ).quasiMeasurePreserving.ae hQ
  rw [cob_base hξ hφ]
  constructor
  · rintro ⟨G,hG,g⟩
    have mg := hG.comp (measurable_sec hq)
    refine ⟨_,mg,(palm_ae (measurableSet_eq_fun (mg.comp (measurable_zsh 1))
      (meas_xor mc mg))).2 ?_⟩
    filter_upwards [g,h,h',hQ,hQ'] with x a b b' c c'
    dsimp only [Function.comp_apply]
    rw [← (fr_spec c).2,← b',← b,lf_Dz c,lf_Dz c']
    exact a
  · rintro ⟨g,hg,e⟩
    refine ⟨_,hg.comp measurable_Dz,?_⟩
    filter_upwards [(palm_ae (measurableSet_eq_fun (hg.comp (measurable_zsh 1))
      (meas_xor mc hg))).1 e,h,hQ] with x a b c
    rw [← b,lf_Dz c] at a
    dsimp only [Function.comp_apply]
    rw [(fr_spec c).2]
    exact a

#print axioms cob_base
#print axioms cob_free
#print axioms cob_locked
end Kol.FL
