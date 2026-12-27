import FLNum

/-! free-levels: the mass balance, Theorem A(b), (d) and the bound (6).

`bal` is the mass of the balanced components of Dekking's law. If that law is not ergodic, the
types of the components have fixed masses in terms of `bal`, and `bal ≤ 81/202`. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl cpl_cpl Dz_cpl)
open Kol.DZ.Ray (cpl_MX palm_cpl)
variable {ξ η : Law} {Φ Ψ : Law → ℝ}

/-- Measurable, and bounded on the ergodic laws on X. -/
def Nice (Φ : Law → ℝ) : Prop := Measurable Φ ∧ ∃ C, ∀ η, Gd η → |Φ η| ≤ C

lemma Nice.int (h : Nice Φ) : Integrable (fun ω => Φ (Kp ω)) nu := by
  obtain ⟨a,C,b⟩ := h; exact ex_int a b
lemma Nice.add (h : Nice Φ) (g : Nice Ψ) : Nice (fun η => Φ η+Ψ η) := by
  obtain ⟨a,C,b⟩ := h; obtain ⟨a',C',b'⟩ := g
  exact ⟨a.add a',C+C',fun η k => (abs_add_le _ _).trans (add_le_add (b η k) (b' η k))⟩
lemma Nice.mul (h : Nice Φ) (g : Nice Ψ) : Nice (fun η => Φ η*Ψ η) := by
  obtain ⟨a,C,b⟩ := h; obtain ⟨a',C',b'⟩ := g
  refine ⟨a.mul a',C*C',fun η k => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (b η k) (b' η k) (abs_nonneg _) ((abs_nonneg _).trans (b η k))
lemma Nice.con (c : ℝ) : Nice (fun _ => c) := ⟨measurable_const,|c|,fun _ _ => le_rfl⟩
lemma Nice.sub (h : Nice Φ) (g : Nice Ψ) : Nice (fun η => Φ η-Ψ η) := by
  have e : (fun η => Φ η-Ψ η) = fun η => Φ η+(-1)*Ψ η := by funext η; ring
  rw [e]; exact h.add ((Nice.con (-1)).mul g)
lemma Nice.palm (h : Nice Φ) : Nice (fun η => Φ (Palm η)) := by
  obtain ⟨a,C,b⟩ := h; exact ⟨a.comp measurable_Palm,C,fun η k => b _ k.palm⟩

lemma ex_add (h : Nice Φ) (g : Nice Ψ) : Ex (fun η => Φ η+Ψ η) = Ex Φ+Ex Ψ :=
  integral_add h.int g.int
lemma ex_sub (h : Nice Φ) (g : Nice Ψ) : Ex (fun η => Φ η-Ψ η) = Ex Φ-Ex Ψ :=
  integral_sub h.int g.int
lemma ex_con (c : ℝ) : Ex (fun _ => c) = c := by simp [Ex]
lemma ex_mulc (c : ℝ) (Φ : Law → ℝ) : Ex (fun η => c*Φ η) = c*Ex Φ := integral_const_mul _ _
lemma ex_mono (h : Nice Φ) (g : Nice Ψ) (l : ∀ᵐ ω ∂nu, Φ (Kp ω) ≤ Ψ (Kp ω)) : Ex Φ ≤ Ex Ψ :=
  integral_mono_ae h.int g.int l

lemma ex_symN (h : Nice Φ) (hs : ∀ η, Gd η → Φ (η.map cpl) = Φ η) :
    Ex (fun η => Φ (Palm η)) = Ex Φ := by
  obtain ⟨a,C,b⟩ := h; exact ex_sym a b hs

/-! ### The weight 1/e(D ξ) -/
noncomputable def j (η : Law) : ℝ := (mb (Palm η))⁻¹

lemma nice_mb : Nice mb := ⟨measurable_mb,5/3,fun η h => by
  have := mb_bounds h.1; rw [abs_le]; constructor <;> linarith⟩
lemma j_bounds (h : Gd η) : 0 < j η ∧ j η ≤ 1 := by
  have := (mb_bounds h.palm.1).1
  exact ⟨inv_pos.2 (by linarith),inv_le_one_of_one_le₀ (by linarith)⟩
lemma nice_j : Nice j := ⟨(measurable_mb.comp measurable_Palm).inv,1,fun η h => by
  rw [abs_of_pos (j_bounds h).1]; exact (j_bounds h).2⟩
lemma j_cpl (h : Gd η) : j (η.map cpl) = j η := by unfold j; rw [palm_cpl h.1]

/-- (6a). -/
lemma ex_J (h : Measurable Φ) : Ex (fun η => Φ (Palm η)*j η) = 2/3*Ex Φ := by
  rw [← ex_palm h]; rfl

/-! ### The indicators of the types -/
/-- The laws for which φ is a coboundary. -/
def Cs (φ : (ℤ → Bool) → Bool) : Set Law := {η | η (Dc φ) ≠ 0}
lemma meas_Cs {φ : (ℤ → Bool) → Bool} (h : Measurable φ) : MeasurableSet (Cs φ) :=
  (Measure.measurable_coe (measurableSet_Dc h) (measurableSet_singleton 0)).compl
lemma mem_Cs {φ : (ℤ → Bool) → Bool} (h : Measurable φ) (g : Gd η) : η ∈ Cs φ ↔ Cob η φ := by
  have := MX.prob g.1
  exact (dc_iff h g.2).symm

lemma nice_ind {T : Set Law} (h : MeasurableSet T) : Nice (T.indicator fun _ => (1:ℝ)) :=
  ⟨measurable_const.indicator h,1,fun η _ => by by_cases a : η ∈ T <;> simp [a]⟩

noncomputable def fA (i : Bool) : Law → ℝ :=
  ((Cs neg)ᶜ ∩ (Cs (chi i) ∩ (Cs (chi !i))ᶜ)).indicator fun _ => 1
noncomputable def fP : Law → ℝ :=
  (Cs neg ∩ ((Cs (chi false))ᶜ ∩ (Cs (chi true))ᶜ)).indicator fun _ => 1
noncomputable def fT : Law → ℝ :=
  (Cs neg ∩ (Cs (chi false) ∩ Cs (chi true))).indicator fun _ => 1

lemma nice_A (i : Bool) : Nice (fA i) := nice_ind ((meas_Cs measurable_neg).compl.inter
  ((meas_Cs (measurable_chi _)).inter (meas_Cs (measurable_chi _)).compl))
lemma nice_P : Nice fP := nice_ind ((meas_Cs measurable_neg).inter
  ((meas_Cs (measurable_chi _)).compl.inter (meas_Cs (measurable_chi _)).compl))
lemma nice_T : Nice fT := nice_ind ((meas_Cs measurable_neg).inter
  ((meas_Cs (measurable_chi _)).inter (meas_Cs (measurable_chi _))))

lemma ind_val {T : Set Law} {p : Prop} [Decidable p] (e : η ∈ T ↔ p) :
    T.indicator (fun _ => (1:ℝ)) η = if p then 1 else 0 := by
  by_cases t : p
  · rw [indicator_of_mem (e.2 t),ite_eq_left t]
  · rw [indicator_of_notMem (mt e.1 t),ite_eq_right t]

open Classical in
lemma val_A (g : Gd η) (i : Bool) : fA i η = if TypeA i η then 1 else 0 := ind_val (by
  unfold TypeA
  simp only [mem_inter_iff,mem_compl_iff,mem_Cs measurable_neg g,mem_Cs (measurable_chi _) g])
open Classical in
lemma val_P (g : Gd η) : fP η = if TypeP η then 1 else 0 := ind_val (by
  unfold TypeP
  simp only [mem_inter_iff,mem_compl_iff,mem_Cs measurable_neg g,mem_Cs (measurable_chi _) g])
open Classical in
lemma val_T (g : Gd η) : fT η = if TypeT η then 1 else 0 := ind_val (by
  unfold TypeT
  simp only [mem_inter_iff,mem_Cs measurable_neg g,mem_Cs (measurable_chi _) g])

lemma A_cpl (g : Gd η) (i : Bool) : fA i (η.map cpl) = fA (!i) η := by
  classical
  rw [val_A g.cpl,val_A g]
  unfold TypeA; rw [cpl_neg,cpl_chi,cpl_chi]
lemma P_cpl (g : Gd η) : fP (η.map cpl) = fP η := by
  classical
  rw [val_P g.cpl,val_P g]
  refine if_congr ?_ rfl rfl
  unfold TypeP; rw [cpl_neg,cpl_chi,cpl_chi]
  exact and_congr_right fun _ => and_comm
lemma T_cpl (g : Gd η) : fT (η.map cpl) = fT η := by
  classical
  rw [val_T g.cpl,val_T g]
  refine if_congr ?_ rfl rfl
  unfold TypeT; rw [cpl_neg,cpl_chi,cpl_chi]
  exact and_congr_right fun _ => and_comm

/-- T after T. -/
noncomputable def fU (η : Law) : ℝ := fT η*fT (Palm η)
lemma nice_U : Nice fU := nice_T.mul nice_T.palm

lemma nonneg_T (g : Gd η) : 0 ≤ fT η := by
  classical rw [val_T g]; split_ifs <;> norm_num
lemma nonneg_A (g : Gd η) (i : Bool) : 0 ≤ fA i η := by
  classical rw [val_A g]; split_ifs <;> norm_num
lemma nonneg_U (g : Gd η) : 0 ≤ fU η := mul_nonneg (nonneg_T g) (nonneg_T g.palm)

/-- The arrows, as four equations between indicators. -/
lemma arrow_eqs (g : Gd ξ) (a : Arrow (Palm ξ) ξ) :
    fA false ξ+fA true ξ+fP ξ+fT ξ = 1 ∧ fP (Palm ξ) = fA false ξ+fA true ξ ∧
      fA true (Palm ξ)+fT (Palm ξ) = fP ξ+fU ξ ∧ fT ξ = fA false (Palm ξ)+fU ξ := by
  classical
  unfold fU
  rw [val_A g,val_A g,val_P g,val_T g,val_A g.palm,val_A g.palm,val_P g.palm,val_T g.palm]
  revert a
  unfold Arrow TypeA TypeP TypeT
  simp only [Bool.not_false,Bool.not_true]
  by_cases a1 : Cob ξ neg <;> by_cases a2 : Cob ξ (chi false) <;>
    by_cases a3 : Cob ξ (chi true) <;> by_cases b1 : Cob (Palm ξ) neg <;>
    by_cases b2 : Cob (Palm ξ) (chi false) <;> by_cases b3 : Cob (Palm ξ) (chi true) <;>
    simp [a1,a2,a3,b1,b2,b3]

/-- The mass of the balanced components. -/
noncomputable def bal : ℝ := nu.real {ω | (Kp ω).map cpl = Kp ω}

open Classical in
/-- A law without type 0 is free iff it has type A1 or A2. -/
lemma free_val (g : Gd η) (n : ¬ Type0 η) : fA false η+fA true η = if Cob η neg then 0 else 1 := by
  rw [val_A g,val_A g]
  revert n
  unfold Type0 TypeA
  simp only [Bool.not_false,Bool.not_true]
  have k := fun a : Cob η (chi false) => fun b : Cob η (chi true) => ((a.add b).congr (add_chi false) : Cob η neg)
  by_cases a1 : Cob η neg <;> by_cases a2 : Cob η (chi false) <;>
    by_cases a3 : Cob η (chi true) <;> simp [a1,a2,a3]
  exact a1 (k a2 a3)

/-- The balanced components have the mass of the free ones. -/
lemma bal_free (hn : ¬ Ergodic (zsh 1) nu) : bal = Ex fun η => fA false η+fA true η := by
  classical
  have s : ∀ η, Gd η → fA false (η.map cpl)+fA true (η.map cpl) = fA false η+fA true η :=
    fun η g => by rw [A_cpl g,A_cpl g]; exact add_comm _ _
  rw [← ex_symN ((nice_A false).add (nice_A true)) s]
  let T : Set (ℤ → Bool) := {ω | ¬ Palm (Kp ω) ∈ Cs neg}
  have m : MeasurableSet T :=
    (measurable_Kp (measurable_Palm (meas_Cs measurable_neg))).compl
  have e : ({ω | (Kp ω).map cpl = Kp ω} : Set (ℤ → Bool)) =ᵐ[nu] T := by
    filter_upwards [kp_good] with ω g
    change (Kp ω).map cpl = Kp ω ↔ ¬ Palm (Kp ω) ∈ Cs neg
    rw [mem_Cs measurable_neg g.palm,← locked_iff]
    exact lemma1_3 g.1 g.2
  unfold bal
  rw [measureReal_congr e,← integral_indicator_one m]
  refine integral_congr_ae ?_
  filter_upwards [kp_good,kp_palm (p := fun η => ¬ Type0 η) (no_type0 hn)] with ω g a
  rw [free_val g.palm a]
  by_cases c : Cob (Palm (Kp ω)) neg
  · have : ω ∉ T := fun k => k ((mem_Cs measurable_neg g.palm).2 c)
    simp [this,c]
  · have : ω ∈ T := fun k => c ((mem_Cs measurable_neg g.palm).1 k)
    simp [this,c]

lemma eqs (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu,
    fA false (Kp ω)+fA true (Kp ω)+fP (Kp ω)+fT (Kp ω) = 1 ∧
    fP (Palm (Kp ω)) = fA false (Kp ω)+fA true (Kp ω) ∧
    fA true (Palm (Kp ω))+fT (Palm (Kp ω)) = fP (Kp ω)+fU (Kp ω) ∧
    fT (Kp ω) = fA false (Palm (Kp ω))+fU (Kp ω) := by
  filter_upwards [kp_good,theorem_a hn] with ω g a using arrow_eqs g (a 0)

lemma ex_A_symm {Ψ : Law → ℝ} (h : Nice Ψ) (s : ∀ η, Gd η → Ψ (η.map cpl) = Ψ η) :
    Ex (fun η => fA false η*Ψ η) = Ex (fun η => fA true η*Ψ η) := by
  rw [← ex_cpl ((nice_A true).mul h).1]
  exact ex_congr fun η g => by rw [A_cpl g,s η g]; rfl

/-- The masses of the types. -/
theorem masses (hn : ¬ Ergodic (zsh 1) nu) : Ex fP = bal ∧ Ex fT = 1-2*bal ∧
    Ex (fA false) = bal/2 ∧ Ex (fA true) = bal/2 := by
  have q := eqs hn
  have same : Ex (fA false) = Ex (fA true) := by
    simpa using ex_A_symm (Nice.con 1) (fun _ _ => rfl)
  have b := bal_free hn
  have p : Ex fP = Ex fun η => fA false η+fA true η := by
    rw [← ex_symN nice_P (fun η g => P_cpl g)]
    exact ex_congr' (q.mono fun ω a => a.2.1)
  have s : Ex (fun η => fA false η+fA true η+fP η+fT η) = 1 := by
    rw [← ex_con 1]; exact ex_congr' (q.mono fun ω a => a.1)
  rw [ex_add (((nice_A _).add (nice_A _)).add nice_P) nice_T,
    ex_add ((nice_A _).add (nice_A _)) nice_P] at s
  have c := ex_add (nice_A false) (nice_A true)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- The exact form of (5), Remark 1. -/
theorem five (hn : ¬ Ergodic (zsh 1) nu) :
    1-2*bal = 2/3*Ex (fun η => fA false η*mb η)+Ex fU := by
  rw [← (masses hn).2.1,← ex_weight (nice_A false).1,← ex_add (nice_A _).palm nice_U]
  exact ex_congr' ((eqs hn).mono fun ω a => a.2.2.2)

lemma tau_nonneg : 0 ≤ Ex fU := integral_nonneg_of_ae (kp_good.mono fun _ g => nonneg_U g)

/-- (6): a lower bound for the mean letters bounds the balanced mass. -/
theorem six (hn : ¬ Ergodic (zsh 1) nu) {e : ℝ} (e0 : 0 ≤ e) (h : ∀ᵐ ω ∂nu, e ≤ mb (Kp ω)) :
    bal ≤ 1/(2+e/3) := by
  have a := five hn
  have b := tau_nonneg
  have c : e*(bal/2) ≤ Ex (fun η => fA false η*mb η) := by
    rw [← (masses hn).2.2.1,← ex_mulc]
    refine ex_mono ((Nice.con e).mul (nice_A _)) ((nice_A _).mul nice_mb) ?_
    filter_upwards [h,kp_good] with ω h g
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h (nonneg_A g _)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Theorem A(d).** -/
theorem theorem_d (hn : ¬ Ergodic (zsh 1) nu) (h : ∀ᵐ ω ∂nu, freq (Kp ω) = 1/2) :
    bal ≤ 2/5 := by
  refine (six hn (e := 3/2) (by norm_num) ?_).trans (by norm_num)
  filter_upwards [h] with ω h
  unfold mb; rw [h]; norm_num

/-- Remark 3, with the band of Lemma 4 alone. -/
theorem band_alone (hn : ¬ Ergodic (zsh 1) nu) : bal ≤ 40126/100000 :=
  (six hn (e := 14766/10000) (by norm_num) (kp_good.mono fun _ g => (band_mb g).1)).trans
    (by norm_num)

/-- Remark 3, with the trivial band. -/
theorem trivial_band (hn : ¬ Ergodic (zsh 1) nu) : bal ≤ 9/22 :=
  (six hn (e := 4/3) (by norm_num) (kp_good.mono fun _ g => (mb_bounds g.1).1)).trans
    (by norm_num)

#print axioms masses
#print axioms five
#print axioms theorem_d
#print axioms band_alone
end Kol.FL
