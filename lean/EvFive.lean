import EvLaw

/-!
# structure/even-spreading, Theorem 5: laws with the same relations

Cocycles over measure-preserving maps give laws with the relations (L1) to (L3). Among their limits
are laws under which F(A) has the law λδ₁ + (1 − λ)·Haar, for every λ in [0, 1].
-/

namespace Kol.Ev
open Fx MeasureTheory Filter Topology
open scoped ENNReal
open Kol.Mt (Gc)

section Five
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The hypotheses of Theorem 5: V is an invertible map that preserves ν, κ is a measurable cocycle
over V with values in the closed group, and for a fair colour y independent of ω the family
κ(n, ω)|_y has the same law as κ(n, ω). -/
structure Coc (ν : Measure Ω) (V : Equiv.Perm Ω) (κ : ℤ → Ω → Gc) : Prop where
  mp : MeasurePreserving V ν ν
  mp' : MeasurePreserving V.symm ν ν
  meas : ∀ n, Measurable (κ n)
  coc : ∀ m n ω, κ (m+n) ω = κ m ((V^n) ω)*κ n ω
  desc : half (ν.map fun ω n => sC false (κ n ω)) (ν.map fun ω n => sC true (κ n ω)) =
    ν.map fun ω n => κ n ω

/-- F_{p,ω}(g) = κ(χ(g|_p), ω). -/
noncomputable def Fk (κ : ℤ → Ω → Gc) (q : List Bool) (ω : Ω) : XX := fun g => κ (ch (seL q g)) ω

/-- Λ′_h, the law of F_{p,ω} when p is fair of length h and ω is independent of p. -/
noncomputable def Lk' (ν : Measure Ω) (κ : ℤ → Ω → Gc) (n : ℕ) : Measure XX := Lw ν n (Fk κ)

variable {ν : Measure Ω} {V : Equiv.Perm Ω} {κ : ℤ → Ω → Gc}

lemma meas_Fk (h : Coc ν V κ) (q : List Bool) : Measurable (Fk κ q) :=
  measurable_pi_iff.2 fun _ => h.meas _

lemma Coc.zp (h : Coc ν V κ) (n : ℤ) : MeasurePreserving ⇑(V^n) ν ν := by
  have a : ∀ k : ℕ, MeasurePreserving ⇑(V^k) ν ν := fun k => by
    induction k with
    | zero => exact MeasurePreserving.id ν
    | succ k ih => rw [pow_succ]; exact ih.comp h.mp
  have b : ∀ k : ℕ, MeasurePreserving ⇑(V⁻¹^k) ν ν := fun k => by
    induction k with
    | zero => exact MeasurePreserving.id ν
    | succ k ih => rw [pow_succ]; exact ih.comp h.mp'
  cases n with
  | ofNat k => exact a k
  | negSucc k => rw [zpow_negSucc,← inv_pow]; exact b (k+1)

lemma Lk_prob [IsProbabilityMeasure ν] (h : Coc ν V κ) (n : ℕ) :
    IsProbabilityMeasure (Lk' ν κ n) := Lw_prob (meas_Fk h)

/-- **Theorem 5(a), (L1).** -/
theorem five_one (h : Coc ν V κ) (n : ℕ) (g : GS.G) : (Lk' ν κ n).map (b1 g) = Lk' ν κ n := by
  rw [Lk',Lw_map (cont_b1 g).measurable (meas_Fk h),← Lw_shift (ga g) (Fk κ)]
  refine Lw_congr fun q _ => ?_
  have e : b1 g∘Fk κ q = Fk κ (gl (ga g) q)∘⇑(V^(ch (seL q g))) := by
    funext ω g'
    show κ (ch (seL q (g'*g))) ω*(κ (ch (seL q g)) ω)⁻¹ = κ (ch (seL _ g')) _
    rw [ch_seL,h.coc,mul_inv_cancel_right]
  rw [e,← Measure.map_map (meas_Fk h _) (h.zp _).measurable,(h.zp _).map_eq]

/-- **Theorem 5(a), (L2).** -/
theorem five_two (h : Coc ν V κ) (n : ℕ) :
    half ((Lk' ν κ n).map (b2 false)) ((Lk' ν κ n).map (b2 true)) = Lk' ν κ (n+1) := by
  rw [Lk',Lw_map (cont_b2 _).measurable (meas_Fk h),Lw_map (cont_b2 _).measurable (meas_Fk h)]
  rfl

/-- **Theorem 5(a), (L3).** -/
theorem five_three (h : Coc ν V κ) (n : ℕ) :
    half ((Lk' ν κ n).map (b3 false)) ((Lk' ν κ n).map (b3 true)) = Lk' ν κ n := by
  rw [Lk',Lw_map (cont_b3 _).measurable (meas_Fk h),Lw_map (cont_b3 _).measurable (meas_Fk h)]
  refine (Lw_half fun q => ?_).symm
  have r : Measurable fun (u : ℤ → Gc) (g : GS.G) => u (ch (seL q g)) :=
    measurable_pi_iff.2 fun g => measurable_pi_apply _
  have s : ∀ c, Measurable fun ω n => sC c (κ n ω) := fun c =>
    measurable_pi_iff.2 fun n => (cont_sC c).measurable.comp (h.meas n)
  have d := congrArg (fun m : Measure (ℤ → Gc) => m.map fun (u : ℤ → Gc) (g : GS.G) => u (ch (seL q g))) h.desc
  simp only [half_map _ _ r] at d
  rw [Measure.map_map r (s _),Measure.map_map r (s _),Measure.map_map r (measurable_pi_iff.2 h.meas)] at d
  exact d.symm

/-- **Theorem 5(a), limits:** every limit of the averages of the Λ′_h is admissible. -/
theorem five_adm [∀ n, IsProbabilityMeasure (Lk' ν κ n)] (h : Coc ν V κ) {Λ : ProbabilityMeasure XX}
    (hl : IsLm (Lk' ν κ) Λ) : Adm Λ :=
  adm_lim hl (five_one h) (five_two h) (Or.inl (five_three h))

/-! ### Part (b) -/

/-- The product of the generators for a word, in G. -/
def wG : List Bool → GS.G
  | [] => 1
  | c::w => wG w*(if c then GS.gB else GS.gA)

lemma ga_wG (w : List Bool) : ga (wG w) = gA w := by
  induction w with
  | nil => exact map_one _
  | cons c w ih =>
    rw [wG,map_mul,ih,gA_cons]
    cases c
    · rw [eA_ga]; rfl
    · rw [show eA true = ga GS.gB from Subtype.ext ac_B.symm]; rfl

/-- The lengths of the sections of a product with positive exponents are positive. -/
lemma ch_pos {w : List Bool} (hw : w ≠ []) (q : List Bool) : 0 < ch (seL q (wG w)) := by
  have e : ch (seL q (wG w)) = (valsum (Wf w q):ℕ) := by
    have a := X_ga (seL q (wG w))
    rw [ga_seL,ga_wG,sv_gA,(X_word _).2] at a
    exact_mod_cast a.symm
  have b := (valsum_grow q w).1
  have c : 0 < valsum w := by
    obtain ⟨c,v,rfl⟩ := List.exists_cons_of_ne_nil hw
    cases c <;> simp [valsum,val]
  rw [e]; exact_mod_cast c.trans_le b

/-- **Theorem 5(b).** If κ(n, ·) has the law L for all n ≠ 0, then under every limit F(g) has the law
L, for every product g of at least one factor A or B. -/
theorem five_b [∀ n, IsProbabilityMeasure (Lk' ν κ n)] (h : Coc ν V κ) {Λ : ProbabilityMeasure XX}
    (hl : IsLm (Lk' ν κ) Λ) {L : Measure Gc} (hL : ∀ n ≠ 0, ν.map (κ n) = L) {w : List Bool}
    (hw : w ≠ []) : (Λ:Measure XX).map (fun F => F (wG w)) = L := by
  refine eval_lim hl _ fun n => ?_
  rw [Lk',Lw_map (measurable_pi_apply _) (meas_Fk h)]
  exact Lw_const fun q => hL _ (ch_pos hw q).ne'

end Five

/-! ### Part (c): the examples -/

/-- The first example: κ = 1. -/
theorem coc_one : Coc (Measure.dirac ()) 1 (fun _ _ => 1) where
  mp := MeasurePreserving.id _
  mp' := MeasurePreserving.id _
  meas := fun _ => measurable_const
  coc := fun _ _ _ => (one_mul 1).symm
  desc := by simp only [sC_one]; exact half_self _

/-- The shift V of the index. -/
def shf : Equiv.Perm (ℤ → Gc) where
  toFun := fun Y n => Y (n+1)
  invFun := fun Y n => Y (n-1)
  left_inv := fun Y => funext fun n => congrArg Y (by ring)
  right_inv := fun Y => funext fun n => congrArg Y (by ring)

lemma shf_zp (n : ℤ) : ∀ (Y : ℤ → Gc) (m : ℤ), (shf^n) Y m = Y (m+n) := by
  have a : ∀ (k : ℕ) (Y : ℤ → Gc) (m : ℤ), (shf^k) Y m = Y (m+k) := fun k => by
    induction k with
    | zero => intro Y m; simp
    | succ k ih =>
      intro Y m
      rw [pow_succ,Equiv.Perm.mul_apply,ih]
      show Y (m+k+1) = _
      push_cast; ring_nf
  cases n with
  | ofNat k => exact a k
  | negSucc k =>
    intro Y m
    have := a (k+1) ((shf^(Int.negSucc k)) Y) (m+Int.negSucc k)
    rw [zpow_negSucc,← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply] at this
    rw [zpow_negSucc,this]
    rw [Int.negSucc_eq]; push_cast; ring

/-- κ(n) = Y_nY₀⁻¹. -/
noncomputable def kH (n : ℤ) (Y : ℤ → Gc) : Gc := Y n*(Y 0)⁻¹

section Haar
variable (μ : Measure Gc) [IsProbabilityMeasure μ]

/-- The law of independent Y_n with the law μ. -/
noncomputable abbrev nuH : Measure (ℤ → Gc) := Measure.infinitePi fun _ : ℤ => μ

lemma reindex (e : ℤ ≃ ℤ) : MeasurePreserving (fun (Y : ℤ → Gc) n => Y (e n)) (nuH μ) (nuH μ) := by
  have m : Measurable fun (Y : ℤ → Gc) n => Y (e n) := measurable_pi_iff.2 fun n => measurable_pi_apply _
  refine ⟨m,Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply m (.pi s.countable_toSet fun _ _ => ht _)]
  have : (fun (Y : ℤ → Gc) n => Y (e n))⁻¹' (Set.pi s t) =
      Set.pi (s.map e.toEmbedding : Finset ℤ) fun n => t (e.symm n) := by
    ext Y
    constructor
    · intro h n hn
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hn)
      have := h i hi
      simpa using this
    · intro h i hi
      have := h (e i) (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hi))
      simpa using this
  rw [this,Measure.infinitePi_pi _ fun _ _ => ht _,Finset.prod_map]
  simp

lemma pair_law {n : ℤ} (hn : n ≠ 0) : (nuH μ).map (fun Y => (Y n,Y 0)) = μ.prod μ := by
  have m : Measurable fun Y : ℤ → Gc => (Y n,Y 0) := (measurable_pi_apply n).prodMk (measurable_pi_apply 0)
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply m (hs.prod ht)]
  have : (fun Y : ℤ → Gc => (Y n,Y 0))⁻¹' (s ×ˢ t) =
      Set.pi ({n,0}:Finset ℤ) fun i => if i = n then s else t := by
    ext Y; simp [hn.symm]
  rw [this,Measure.infinitePi_pi _ fun i _ => by split_ifs <;> assumption,Finset.prod_pair hn]
  simp [hn.symm]

variable [μ.IsHaarMeasure]

/-- For n ≠ 0 the value κ(n) = Y_nY₀⁻¹ is Haar distributed. -/
theorem kH_law {n : ℤ} (hn : n ≠ 0) : (nuH μ).map (kH n) = μ := by
  have R := Kol.Mt.right_inv μ
  have m : Measurable fun Y : ℤ → Gc => (Y n,Y 0) := (measurable_pi_apply n).prodMk (measurable_pi_apply 0)
  have d : Measurable fun q : Gc×Gc => q.1*q.2⁻¹ := measurable_fst.mul measurable_snd.inv
  have e : kH n = (fun q : Gc×Gc => q.1*q.2⁻¹)∘fun Y => (Y n,Y 0) := rfl
  rw [e,← Measure.map_map d m,pair_law μ hn]
  ext s hs
  rw [Measure.map_apply d hs,Measure.prod_apply_symm (d hs)]
  have : ∀ y : Gc, μ ((fun x => (x,y))⁻¹' ((fun q : Gc×Gc => q.1*q.2⁻¹)⁻¹' s)) = μ s := fun y =>
    measure_preimage_mul_right μ y⁻¹ s
  simp only [this,lintegral_const,measure_univ,mul_one]

/-- The second example: κ(n) = Y_nY₀⁻¹ with independent Haar distributed Y_n. -/
theorem coc_haar : Coc (nuH μ) shf kH where
  mp := reindex μ (Equiv.addRight 1)
  mp' := reindex μ (Equiv.subRight 1)
  meas := fun n => (measurable_pi_apply n).mul (measurable_pi_apply 0).inv
  coc := fun m n Y => by
    simp only [kH,shf_zp]
    rw [zero_add,← mul_assoc,inv_mul_cancel_right]
  desc := by
    have mk : Measurable fun (Y : ℤ → Gc) n => kH n Y :=
      measurable_pi_iff.2 fun n => (measurable_pi_apply n).mul (measurable_pi_apply 0).inv
    have ms := fun c => (cont_sC c).measurable
    -- the sections at a fixed colour
    have t : ∀ c, (nuH μ).map (fun Y n => sC c (Y n)*(sC c (Y 0))⁻¹) = (nuH μ).map fun Y n => kH n Y :=
      fun c => by
        have m2 : Measurable fun (Y : ℤ → Gc) n => sC c (Y n) :=
          measurable_pi_iff.2 fun n => (ms c).comp (measurable_pi_apply n)
        have e : (fun (Y : ℤ → Gc) n => sC c (Y n)*(sC c (Y 0))⁻¹) =
          (fun (Y : ℤ → Gc) n => kH n Y)∘fun Y n => sC c (Y n) := rfl
        have a : (nuH μ).map (fun (Y : ℤ → Gc) n => sC c (Y n)) = nuH μ := by
          rw [Measure.infinitePi_map_pi (fun _ : ℤ => μ) fun _ => ms c]
          simp only [haar_sC μ c]
        rw [e,← Measure.map_map mk m2,a]
    have mt : ∀ c, Measurable fun (Y : ℤ → Gc) n => sC c (Y n)*(sC c (Y 0))⁻¹ := fun c =>
      measurable_pi_iff.2 fun n =>
        ((ms c).comp (measurable_pi_apply n)).mul ((ms c).comp (measurable_pi_apply 0)).inv
    have mb : ∀ c, Measurable fun (Y : ℤ → Gc) n => sC c (kH n Y) := fun c =>
      measurable_pi_iff.2 fun n => (ms c).comp ((measurable_pi_apply n).mul (measurable_pi_apply 0).inv)
    have f : ∀ c (Y : ℤ → Gc) n, sC c (kH n Y) = sC (c ^^ pC (Y 0)) (Y n)*(sC (c ^^ pC (Y 0)) (Y 0))⁻¹ :=
      fun c Y n => by rw [kH,sC_mul,pC_inv,sC_inv]
    have g : half ((nuH μ).map fun Y n => sC false (kH n Y)) ((nuH μ).map fun Y n => sC true (kH n Y)) =
        half ((nuH μ).map fun Y n => sC false (Y n)*(sC false (Y 0))⁻¹)
          ((nuH μ).map fun Y n => sC true (Y n)*(sC true (Y 0))⁻¹) := by
      rw [half,half]
      congr 1
      ext s hs
      rw [add_apply,add_apply,Measure.map_apply (mb _) hs,Measure.map_apply (mb _) hs,
        Measure.map_apply (mt _) hs,Measure.map_apply (mt _) hs]
      have mA : MeasurableSet {Y : ℤ → Gc | pC (Y 0) = true} :=
        (cont_pC.measurable.comp (measurable_pi_apply 0)) (measurableSet_singleton true)
      have sp := fun B : Set (ℤ → Gc) => (measure_inter_add_sdiff (μ := nuH μ) B mA).symm
      have c1 : ∀ c, ((fun (Y : ℤ → Gc) n => sC c (kH n Y))⁻¹' s)∩{Y | pC (Y 0) = true} =
          ((fun (Y : ℤ → Gc) n => sC (!c) (Y n)*(sC (!c) (Y 0))⁻¹)⁻¹' s)∩{Y | pC (Y 0) = true} := fun c => by
        ext Y
        refine and_congr_left fun h => ?_
        have h' : pC (Y 0) = true := h
        show (fun n => sC c (kH n Y)) ∈ s ↔ (fun n => _) ∈ s
        simp only [f,h',Bool.xor_true]
      have c2 : ∀ c, ((fun (Y : ℤ → Gc) n => sC c (kH n Y))⁻¹' s)\{Y | pC (Y 0) = true} =
          ((fun (Y : ℤ → Gc) n => sC c (Y n)*(sC c (Y 0))⁻¹)⁻¹' s)\{Y | pC (Y 0) = true} := fun c => by
        ext Y
        refine and_congr_left fun h => ?_
        have h' : pC (Y 0) = false := by simpa using h
        show (fun n => sC c (kH n Y)) ∈ s ↔ (fun n => _) ∈ s
        simp only [f,h',Bool.xor_false]
      rw [sp ((fun (Y : ℤ → Gc) n => sC false (kH n Y))⁻¹' s),
        sp ((fun (Y : ℤ → Gc) n => sC true (kH n Y))⁻¹' s),
        sp ((fun (Y : ℤ → Gc) n => sC false (Y n)*(sC false (Y 0))⁻¹)⁻¹' s),
        sp ((fun (Y : ℤ → Gc) n => sC true (Y n)*(sC true (Y 0))⁻¹)⁻¹' s),c1,c1,c2,c2,
        Bool.not_false,Bool.not_true]
      abel
    rw [g,t,t,half_self]

end Haar

/-- The mixture λμ + (1 − λ)μ′. -/
noncomputable def mix {Y : Type*} [MeasurableSpace Y] (a b : ℝ≥0∞) (μ μ' : Measure Y) : Measure Y := a•μ+b•μ'

lemma mix_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (a b : ℝ≥0∞) (μ μ' : Measure Y)
    {f : Y → Z} (hf : Measurable f) : (mix a b μ μ').map f = mix a b (μ.map f) (μ'.map f) := by
  rw [mix,Measure.map_add _ _ hf,Measure.map_smul (hf := hf.aemeasurable),Measure.map_smul (hf := hf.aemeasurable)]
  rfl

lemma mix_half {Y : Type*} [MeasurableSpace Y] (a b : ℝ≥0∞) (μ μ' ν ν' : Measure Y) :
    half (mix a b μ μ') (mix a b ν ν') = mix a b (half μ ν) (half μ' ν') := by
  simp only [half,mix,smul_add,smul_comm a,smul_comm b]
  abel

/-- Mixtures of admissible laws are admissible. -/
lemma Adm.mix {Λ Λ' : Measure XX} (h : Adm Λ) (h' : Adm Λ') (a b : ℝ≥0∞) : Adm (mix a b Λ Λ') := by
  refine ⟨fun g => ?_,?_,?_⟩
  · rw [mix_map _ _ _ _ (cont_b1 g).measurable,h.1,h'.1]
  · rw [mix_map _ _ _ _ (cont_b2 _).measurable,mix_map _ _ _ _ (cont_b2 _).measurable,mix_half,h.2.1,h'.2.1]
  · rw [mix_map _ _ _ _ (cont_b3 _).measurable,mix_map _ _ _ _ (cont_b3 _).measurable,mix_half,h.2.2,h'.2.2]

/-- **Theorem 5(c).** For every λ in [0, 1] there is an admissible law under which F(g) has the law
λδ₁ + (1 − λ)·Haar for every product g of at least one factor A or B, in particular for g = A. -/
theorem five_c (μ : Measure Gc) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] {a b : ℝ≥0∞} (hab : a+b = 1) :
    ∃ Λ : ProbabilityMeasure XX, Adm Λ ∧ ∀ w : List Bool, w ≠ [] →
      (Λ:Measure XX).map (fun F => F (wG w)) = a•Measure.dirac 1+b•μ := by
  have p1 : ∀ n, IsProbabilityMeasure (Lk' (Measure.dirac ()) (fun _ _ => 1) n) :=
    Lk_prob coc_one
  have p2 : ∀ n, IsProbabilityMeasure (Lk' (nuH μ) kH n) := Lk_prob (coc_haar μ)
  obtain ⟨Λ1,h1⟩ := lim_ex (Lk' (Measure.dirac ()) fun _ _ => 1)
  obtain ⟨Λ2,h2⟩ := lim_ex (Lk' (nuH μ) kH)
  refine ⟨⟨mix a b Λ1 Λ2,⟨?_⟩⟩,(five_adm coc_one h1).mix (five_adm (coc_haar μ) h2) a b,fun w hw => ?_⟩
  · rw [mix,add_apply,smul_apply,smul_apply,measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,
      mul_one,hab]
  · have e1 := five_b coc_one h1 (L := Measure.dirac 1) (fun n _ => by
      rw [Measure.map_const,measure_univ,one_smul]) hw
    have e2 := five_b (coc_haar μ) h2 (fun n hn => kH_law μ hn) hw
    show (mix a b (Λ1:Measure XX) Λ2).map _ = _
    rw [mix_map _ _ _ _ (measurable_pi_apply _),e1,e2]; rfl

/-- Under the law λδ₁ + (1 − λ)·Haar the element changes the first colour with probability
(1 − λ)/2. -/
theorem five_share (μ : Measure Gc) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (a b : ℝ≥0∞) :
    (a•Measure.dirac 1+b•μ:Measure Gc) {g | pC g = true} = b/2 := by
  have m : ∀ c, MeasurableSet {g : Gc | pC g = c} := fun c => cont_pC.measurable (measurableSet_singleton c)
  have q : μ {g | pC g = true} = 2⁻¹ := by
    have pA : pC (ofA (eA false) (eA_Gb false)) = true := by rw [pC,au_of]; exact (eA_sec false false).1
    have e : μ {g | pC g = false} = μ {g | pC g = true} := by
      rw [← measure_preimage_mul μ (ofA (eA false) (eA_Gb false)) {g | pC g = true}]
      congr 1
      ext g
      show pC g = false ↔ pC (_*g) = true
      rw [pC_mul,pA]; cases pC g <;> simp
    have s := prob_add_prob_compl (μ := μ) (m true)
    have c : {g : Gc | pC g = true}ᶜ = {g | pC g = false} := by ext g; simp
    rw [c,e,← two_mul] at s
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact s)
  have o : ¬ (1:Gc) ∈ {g : Gc | pC g = true} := by
    show ¬ pC 1 = true
    rw [pC,au_one]; simp [p_one]
  rw [add_apply,smul_apply,smul_apply,q,Measure.dirac_apply' _ (m true),Set.indicator_of_notMem o,
    smul_zero,zero_add,smul_eq_mul,div_eq_mul_inv]

end Kol.Ev
#print axioms Kol.Ev.five_adm
#print axioms Kol.Ev.five_b
#print axioms Kol.Ev.five_c
#print axioms Kol.Ev.five_share
