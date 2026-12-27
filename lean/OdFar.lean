import FLMass

/-!
[structure/odometer-dichotomy], Proposition 12: how far an ergodic law is from its exchange, seen
through the pieces of depth k. The type of a piece is its key `kz k`. `J` exchanges the last entry.
-/
namespace Kol.Od
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl)

variable {μ ν : Law}

/-- The exchange of the last entry of a type. -/
def J (y : List Bool) : List Bool := y.dropLast ++ [!y.getLastD true]

lemma J_snoc (w : List Bool) (b : Bool) : J (w++[b]) = w++[!b] := by simp [J]

lemma kz_snoc (n : ℕ) (x : ℤ → Bool) : ∃ w b, kz n x = w++[b] ∧ kz n (cpl x) = w++[!b] := by
  cases n with
  | zero => exact ⟨[],x 0,rfl,rfl⟩
  | succ n => exact ⟨_,_,kz_succ n x,kz_cpl n x⟩

lemma kz_J (n : ℕ) (x : ℤ → Bool) : kz n (cpl x) = J (kz n x) := by
  obtain ⟨w,b,e,f⟩ := kz_snoc n x
  rw [e,f,J_snoc]

lemma J_J {y : List Bool} (h : y ≠ []) : J (J y) = y := by
  obtain ⟨w,b,rfl⟩ := (List.eq_nil_or_concat' y).resolve_left h
  rw [J_snoc,J_snoc,Bool.not_not]

lemma KS_ne {n : ℕ} {y : List Bool} (h : y ∈ KS n) : y ≠ [] := by
  rintro rfl; simp [mem_KS] at h

/-- The sites of type y. -/
def Ty (n : ℕ) (y : List Bool) : Set (ℤ → Bool) := {x | kz n x = y}

lemma measurableSet_Ty (n : ℕ) (y : List Bool) : MeasurableSet (Ty n y) := measurableSet_kz_eq n y

lemma cpl_Ty {n : ℕ} {y : List Bool} (h : y ∈ KS n) : cpl ⁻¹' Ty n y = Ty n (J y) := by
  ext x
  change kz n (cpl x) = y ↔ kz n x = J y
  rw [kz_J]
  constructor
  · intro e; rw [← e,J_J (KS_ne (kz_mem_KS n x))]
  · intro e; rw [e,J_J (KS_ne h)]

/-- `A_k(μ)`: the share of the sites left over when each type is paired with its exchange. -/
noncomputable def far (μ : Law) (k : ℕ) : ℝ :=
  1/2*∑ y ∈ KS k, |μ.real (Ty k y)-μ.real (Ty k (J y))|

/-- The common mass of two laws on the types of depth n. -/
noncomputable def ov (μ ν : Law) (n : ℕ) : ℝ := ∑ y ∈ KS n, min (μ.real (Ty n y)) (ν.real (Ty n y))

lemma sum_Ty [IsProbabilityMeasure μ] (n : ℕ) : ∑ y ∈ KS n, μ.real (Ty n y) = 1 := by
  have a := sum_kz (μ := μ) n univ
  simp only [univ_inter,probReal_univ] at a
  exact a

lemma cpl_real {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (μ.map cpl).real S = μ.real (cpl ⁻¹' S) := by
  rw [measureReal_def,measureReal_def,Measure.map_apply measurable_cpl' hS]

lemma far_eq (h : μ ∈ MX) (n : ℕ) : far μ n = 1-ov μ (μ.map cpl) n := by
  have := MX.prob h
  have := MX.prob (DZ.Ray.cpl_MX h)
  have a := sum_Ty (μ := μ) n
  have b := sum_Ty (μ := μ.map cpl) n
  have c : ∑ y ∈ KS n, |μ.real (Ty n y)-μ.real (Ty n (J y))| =
      ∑ y ∈ KS n, (μ.real (Ty n y)+(μ.map cpl).real (Ty n y)-
        2*min (μ.real (Ty n y)) ((μ.map cpl).real (Ty n y))) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [cpl_real (measurableSet_Ty n y),cpl_Ty hy]
    rcases le_total (μ.real (Ty n y)) (μ.real (Ty n (J y))) with q | q
    · rw [min_eq_left q,abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right q,abs_of_nonneg (by linarith)]; ring
  unfold far ov
  rw [c,Finset.sum_sub_distrib,Finset.sum_add_distrib,a,b,← Finset.mul_sum]
  ring

/-- A set read from the types and places of depth m separates two laws by at least `ov`. -/
lemma ov_le (h : μ ∈ MX) (k : ν ∈ MX) (m : ℕ) {B : Set (ℤ → Bool)}
    (hB : ∀ x ∈ Xs, ∀ y ∈ Xs, FG.Rec m x y → (x ∈ B ↔ y ∈ B)) : ov μ ν m ≤ μ.real B+ν.real Bᶜ := by
  have := MX.prob h
  have := MX.prob k
  have iu : FG.Inv (univ : Set (ℤ → Bool)) := ⟨.univ,rfl⟩
  rw [← sum_kz (μ := μ) m B,← sum_kz (μ := ν) m Bᶜ,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have a := mass_key h iu m y
  have b := mass_key k iu m y
  rw [univ_inter,univ_inter] at a b
  change min (μ.real {x | kz m x = y}) (ν.real {x | kz m x = y}) ≤ _
  rw [a,b,← mul_min_of_nonneg _ _ (Nat.cast_nonneg _),sum_Of h,sum_Of k,← Finset.sum_add_distrib,
    ← nsmul_eq_mul]
  nth_rw 1 [← Finset.card_range (Lty y)]
  rw [← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => ?_
  have c := offset_uniform h iu m (Finset.mem_range.1 hj)
  have d := offset_uniform k iu m (Finset.mem_range.1 hj)
  rw [univ_inter,univ_inter] at c d
  rw [← c,← d]
  have le : ∀ {ρ : Law}, ρ ∈ MX → ∀ {C : Set (ℤ → Bool)}, (∀ x ∈ Xs, x ∈ Of m y j → x ∈ C) →
      ρ.real (Of m y j) ≤ ρ.real (C ∩ Of m y j) := fun {ρ} r C q => by
    have := MX.prob r
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs r] with x hx o
    exact ⟨q x hx o,o⟩
  by_cases e : ∃ x ∈ Xs, x ∈ Of m y j ∧ x ∈ B
  · obtain ⟨x,hx,ox,bx⟩ := e
    refine (min_le_left _ _).trans ((le h fun z hz oz => ?_).trans
      (le_add_of_nonneg_right measureReal_nonneg))
    exact (hB x hx z hz ⟨ox.1.trans oz.1.symm,ox.2.trans oz.2.symm⟩).1 bx
  · push Not at e
    exact (min_le_right _ _).trans ((le k fun z hz oz => e z hz oz).trans
      (le_add_of_nonneg_left measureReal_nonneg))

/-- The types themselves attain `ov`. -/
lemma ov_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    ∃ T : Set (List Bool), ov μ ν n = μ.real (kz n ⁻¹' T)+ν.real (kz n ⁻¹' T)ᶜ := by
  refine ⟨{y | μ.real (Ty n y) ≤ ν.real (Ty n y)},?_⟩
  set T := {y | μ.real (Ty n y) ≤ ν.real (Ty n y)} with hT
  rw [← sum_kz (μ := μ) n (kz n ⁻¹' T),← sum_kz (μ := ν) n (kz n ⁻¹' T)ᶜ,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases c : μ.real (Ty n y) ≤ ν.real (Ty n y)
  · have a : kz n ⁻¹' T ∩ {x | kz n x = y} = Ty n y := by
      refine inter_eq_right.2 fun x (hx : kz n x = y) => ?_
      change kz n x ∈ T
      rw [hx]; exact c
    have b : (kz n ⁻¹' T)ᶜ ∩ {x | kz n x = y} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hx.1 ?_
      change kz n x ∈ T
      rw [show kz n x = y from hx.2]; exact c
    rw [a,b,measureReal_empty,add_zero,min_eq_left c]
  · have a : (kz n ⁻¹' T)ᶜ ∩ {x | kz n x = y} = Ty n y := by
      refine inter_eq_right.2 fun x (hx : kz n x = y) (t : kz n x ∈ T) => ?_
      rw [hx] at t; exact c t
    have b : kz n ⁻¹' T ∩ {x | kz n x = y} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have t : kz n x ∈ T := hx.1
      rw [show kz n x = y from hx.2] at t; exact c t
    rw [a,b,measureReal_empty,zero_add,min_eq_right (not_le.1 c).le]

lemma ov_anti (h : μ ∈ MX) (k : ν ∈ MX) : Antitone (ov μ ν) := fun n m l => by
  have := MX.prob h
  have := MX.prob k
  obtain ⟨T,e⟩ := ov_eq (μ := μ) (ν := ν) n
  rw [e]
  refine ov_le h k m fun x hx y hy r => ?_
  change kz n x ∈ T ↔ kz n y ∈ T
  rw [(r.mono l hx hy).1]

/-- An ergodic law that is not its own exchange lives on an invariant set that the exchange
misses. -/
lemma apart (g : Gd μ) (h : μ.map cpl ≠ μ) : ∃ A, FG.Inv A ∧ μ Aᶜ = 0 ∧ (μ.map cpl) A = 0 := by
  have := MX.prob g.1
  have s : ¬ FG.Sym μ := fun s => h (s.map_cpl g.1.2.1)
  unfold FG.Sym at s
  push Not at s
  obtain ⟨A,o,p⟩ := s
  have a := (erg_or g.2 o.inv).resolve_left p
  refine ⟨A,o.inv,a,?_⟩
  rw [Measure.map_apply measurable_cpl' o.inv.meas]
  exact measure_mono_null (show cpl ⁻¹' A ⊆ Aᶜ from fun x hx q => o.disj x q hx) a

lemma ov_zero (g : Gd μ) (h : μ.map cpl ≠ μ) : Tendsto (ov μ (μ.map cpl)) atTop (𝓝 0) := by
  have := MX.prob g.1
  have := MX.prob (DZ.Ray.cpl_MX g.1)
  obtain ⟨A,iA,a,b⟩ := apart g h
  have k := (key_approx (sym_mem g.1) iA).const_mul 2
  rw [mul_zero] at k
  refine squeeze_zero (fun n => Finset.sum_nonneg fun _ _ =>
    le_min measureReal_nonneg measureReal_nonneg) (fun n => ?_) k
  unfold ov kerr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    sym_real g.1 (iA.meas.inter (measurableSet_kz_eq n y)),
    sym_real g.1 (iA.meas.compl.inter (measurableSet_kz_eq n y)),
    ← cpl_real (iA.meas.compl.inter (measurableSet_kz_eq n y))]
  have full : ∀ {ρ : Law} [IsProbabilityMeasure ρ] {C : Set (ℤ → Bool)}, ρ Cᶜ = 0 →
      ρ.real (Ty n y) ≤ ρ.real (C ∩ {x | kz n x = y}) := fun {ρ} _ C z => by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with x hx o
    exact ⟨not_not.1 hx,o⟩
  refine min_le_min ?_ ?_
  · exact (full a).trans (le_add_of_nonneg_right measureReal_nonneg)
  · exact (full (by rwa [compl_compl])).trans (le_add_of_nonneg_left measureReal_nonneg)

/-- **Proposition 12**: `A_k(μ)` lies in [0,1] and does not decrease. It is 0 throughout if μ is
its own exchange, and it tends to 1 otherwise. -/
theorem proposition_twelve (g : Gd μ) : (∀ k, 0 ≤ far μ k ∧ far μ k ≤ 1) ∧ Monotone (far μ) ∧
    (μ.map cpl = μ → ∀ k, far μ k = 0) ∧ (μ.map cpl ≠ μ → Tendsto (far μ) atTop (𝓝 1)) := by
  have p := MX.prob g.1
  have c := DZ.Ray.cpl_MX g.1
  refine ⟨fun k => ⟨?_,?_⟩,fun n m l => ?_,fun e k => ?_,fun e => ?_⟩
  · unfold far; positivity
  · rw [far_eq g.1]
    have : 0 ≤ ov μ (μ.map cpl) k := Finset.sum_nonneg fun _ _ =>
      le_min measureReal_nonneg measureReal_nonneg
    linarith
  · rw [far_eq g.1,far_eq g.1]
    linarith [ov_anti g.1 c l]
  · rw [far_eq g.1,e]
    unfold ov
    simp only [min_self]
    rw [sum_Ty]; ring
  · have z := (ov_zero g e).const_sub 1
    rw [sub_zero] at z
    exact z.congr fun k => (far_eq g.1 k).symm

/-- A fixed paired share at infinitely many depths makes the law its own exchange. -/
theorem paired_share (g : Gd μ) {θ : ℝ} (t : 0 < θ) (h : ∃ᶠ k in atTop, far μ k ≤ 1-θ) :
    μ.map cpl = μ := by
  by_contra e
  have a := ((proposition_twelve g).2.2.2 e).eventually_const_lt (show 1-θ < 1 by linarith)
  obtain ⟨k,b,c⟩ := (h.and_eventually a).exists
  exact absurd b (not_le.2 c)

#print axioms proposition_twelve
#print axioms paired_share
end Kol.Od
