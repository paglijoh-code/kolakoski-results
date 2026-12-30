import OmLaw
import LlMain
import RmFlat
import OpOne

/-! structure/one-mean, Theorem 2: row limits, prefix limits and density 1/2.

`Kol.FG.LL` is the set of row limits, `Kol.Ll.PL` the set of prefix limits, as laws of two-sided
sequences. `Kol.FG.cK μ ω` is the ergodic component of μ at ω, `mb` the mean letter. -/
namespace Kol.Om
open List hiding range
open Kol.Lc Kol.Lc.Schr Kol.Lc.Cut Kol.Rm MeasureTheory Filter Topology
open Finset (range)
open Kol.TT (zsh MX)
open Kol.TZ (mb)
open Kol.FG (cK LL rhoP Kz)
open Kol.Ll (PL)
open Kol.Hist (Col)
open scoped ENNReal
variable {n i j N L H : ℕ} {x : ℤ → Bool} {μ : Measure (ℤ → Bool)} {c m : ℝ}

/-- The signs of K. -/
noncomputable def gf (i : ℕ) : ℝ := sg (k i)
lemma gf_abs (i : ℕ) : |gf i| ≤ 1 := (sg_abs _).le

lemma fx_Kz : fx Kz = gf := rfl
lemma fx_pad : fx (BD.pad k) = gf := funext fun i => by unfold fx gf; rw [BD.pads_pad k i]

lemma Sp_seg (a : ℕ) {b : ℕ} (h : a ≤ b) : Sp (fun i => gf (a+i)) (seg a b) := fun i hi => by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [length_seg] at hi
  have hi : i < n := by omega
  rw [SQ.seg_eq_map]
  simp [gf,hi]

lemma sum_seg (a : ℕ) {b : ℕ} (h : a ≤ b) : ∑ i ∈ range (b-a), gf (a+i) = d (seg a b) := by
  rw [d_sum,length_seg]
  refine Finset.sum_congr rfl fun i hi => Sp_seg a h i ?_
  rw [length_seg]; exact Finset.mem_range.1 hi

/-! ### Integrals -/

lemma int_rho (r : ℕ) {g : (ℤ → Bool) → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(rhoP r : Measure (ℤ → Bool)) =
      (∑ i ∈ range (Tr.N (r+1)-Tr.N r), g (zsh (Tr.N r+i : ℕ) Kz))/((Tr.N (r+1)-Tr.N r : ℕ):ℝ) := by
  rw [FG.coe_rhoP,FG.rho,integral_smul_measure,integral_finsetSum_measure fun s _ => int_cont hg]
  simp only [integral_dirac]
  rw [ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,inv_mul_eq_div,Kol.row,Finset.sum_Ico_eq_sum_range]
  rfl

lemma int_em (x : ℤ → Bool) (M : ℕ) {g : (ℤ → Bool) → ℝ} (hg : Continuous g) :
    ∫ y, g y ∂(BD.em x M : Measure (ℤ → Bool)) = (∑ i ∈ range (M+1), g (zsh i x))/((M+1 : ℕ):ℝ) := by
  have h2 (i : ℕ) : SymbolicDynamics.TwoSided.shift^[i] x = zsh i x := by
    rw [← TT.zsh_one_iterate]; rfl
  have a := integral_empiricalMeasure_eq_birkhoffaverage (f := SymbolicDynamics.TwoSided.shift) (x := x) (n := M)
    (g := BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩)
  change ∫ y, g y ∂(empiricalMeasure SymbolicDynamics.TwoSided.shift x M) = _ at a
  change ∫ y, g y ∂(empiricalMeasure SymbolicDynamics.TwoSided.shift x M) = _
  rw [a,birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ),birkhoffAverage,birkhoffSum,smul_eq_mul,
    inv_mul_eq_div]
  exact congrArg (·/((M+1 : ℕ):ℝ)) (Finset.sum_congr rfl fun i _ => by rw [h2]; rfl)

lemma Sq_Kz (s : ℕ) : Sq N c (zsh s Kz) = (av gf N s-c)^2 := by rw [Sq,An_zsh,fx_Kz]
lemma Sq_pad (s : ℕ) : Sq N c (zsh s (BD.pad k)) = (av gf N s-c)^2 := by rw [Sq,An_zsh,fx_pad]

/-! ### Rows -/

lemma mr_abs (H : ℕ) : |mr H| ≤ 1 := abs_psi H _

lemma len_pos (H : ℕ) : 0 < Tr.N (H+1)-Tr.N H := by have := N_lt H; omega

/-- (5.2) for a row. -/
theorem row_near (hS : SS) {q : ℕ} (h8 : 8 ≤ q) (hH : q ≤ H) (h : 0 < N) :
    ∑ i ∈ range (Tr.N (H+1)-Tr.N H), (av gf N (Tr.N H+i)-mr H)^2 ≤
      ((Tr.N (H+1)-Tr.N H : ℕ):ℝ)*Bw q N+4*N := by
  have a := tile_win' hS h8 hH h (Col 2) (f := fun i => gf (Tr.N H+i))
    (by rw [row_ex]; exact Sp_seg _ (N_le H)) fun i => gf_abs _
  rw [row_ex,length_seg] at a
  simp only [av_shift]
  exact a

lemma N_tend : Tendsto (fun H => (Tr.N H:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun H => by have := Tr.N_big H; change H ≤ _; omega) tendsto_id)

/-- A row is longer than a third of its left end, up to a constant. -/
lemma N_grow (H : ℕ) : 4*(Tr.N H:ℝ) ≤ 3*Tr.N (H+1)+2 := by
  have := P_growth (Nat.zero_le (Tr.N H))
  rw [P_zero] at this
  rw [N_succ]
  exact_mod_cast (by omega : 4*Tr.N H ≤ 3*P (Tr.N H)+2)

lemma N_double (H : ℕ) : (Tr.N (H+1):ℝ) ≤ 2*Tr.N H := by
  rw [N_succ]; exact_mod_cast Fr.P_two (Tr.N H)

/-- Rows, as laws. -/
theorem rho_near (hS : SS) {q : ℕ} (h8 : 8 ≤ q) (h : 0 < N) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ H in atTop, ∫ x, Sq N (mr H) x ∂(rhoP H : Measure (ℤ → Bool)) ≤ Bw q N+ε := by
  have t : Tendsto (fun H => ε*((Tr.N H:ℝ)-2)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-2) N_tend).const_mul_atTop e0
  filter_upwards [eventually_ge_atTop q,t.eventually_ge_atTop (12*N)] with H hH h2
  have p : (0:ℝ) < ((Tr.N (H+1)-Tr.N H : ℕ):ℝ) := Nat.cast_pos.2 (len_pos H)
  rw [int_rho H (Sq_cont N _),div_le_iff₀ p]
  simp only [Sq_Kz]
  refine (row_near hS h8 hH h).trans ?_
  have g := N_grow H
  rw [Nat.cast_sub (N_le H)]
  nlinarith

/-! ### Prefixes -/

/-- A linear recursion with a small error. -/
lemma recur {G b : ℕ → ℝ} {B : ℝ} (h : ∀ᶠ n in atTop, G (n+1) ≤ 9/10*G n+b n)
    (hb : ∀ᶠ n in atTop, b n ≤ B) {ε : ℝ} (e0 : 0 < ε) : ∀ᶠ n in atTop, G n ≤ 10*B+ε := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (h.and hb)
  have s (i : ℕ) : G (a+i)-10*B ≤ (9/10:ℝ)^i*(G a-10*B) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ha (a+i) (Nat.le_add_right a i)
      rw [← Nat.add_assoc,pow_succ]
      linarith [this.1,this.2]
  have t : Tendsto (fun i : ℕ => (9/10:ℝ)^i*(G a-10*B)) atTop (𝓝 (0*(G a-10*B))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at t
  obtain ⟨i,hi⟩ := eventually_atTop.1 (t.eventually_le_const e0)
  filter_upwards [eventually_ge_atTop (a+i)] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have := s (i+j)
  rw [← Nat.add_assoc] at this
  linarith [hi (i+j) (Nat.le_add_right i j)]

lemma SS.ez (hS : SS) : Ez := by
  have := (hS.tendsto_atTop_zero).sqrt
  rw [Real.sqrt_zero] at this
  exact this.congr fun m => Real.sqrt_sq (ee_nonneg m)

/-- All rows up to H together, with the bias of the last row. -/
theorem pre_near (hS : SS) {q : ℕ} (h8 : 8 ≤ q) (h : 0 < N) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ H in atTop, ∑ s ∈ range (Tr.N (H+1)), (av gf N s-mr H)^2 ≤ (10*Bw q N+ε)*Tr.N (H+1) := by
  let G (H : ℕ) : ℝ := (∑ s ∈ range (Tr.N (H+1)), (av gf N s-mr H)^2)/Tr.N (H+1)
  let b (H : ℕ) : ℝ := 9*|mr (H+1)-mr H|^2+Bw q N+4*N/Tr.N (H+2)
  have p (H : ℕ) : (0:ℝ) < Tr.N H := Nat.cast_pos.2 (by have := Tr.N_big H; omega)
  have hb : ∀ᶠ H in atTop, b H ≤ Bw q N+ε/20 := by
    have t1 := ((steps_of hS.ez).pow 2).const_mul 9
    have t2 : Tendsto (fun H => 4*(N:ℝ)/Tr.N (H+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_add_atTop_iff_nat 2).2 N_tend)
    have t := t1.add t2
    norm_num only at t
    filter_upwards [t.eventually_le_const (show (0:ℝ) < ε/20 by linarith)] with H hH
    change 9*|mr (H+1)-mr H|^2+Bw q N+4*N/Tr.N (H+2) ≤ _
    linarith
  have hr : ∀ᶠ H in atTop, G (H+1) ≤ 9/10*G H+b H := by
    filter_upwards [eventually_ge_atTop q,N_tend.eventually_ge_atTop 10] with H hH hN
    have w : (Tr.N (H+1):ℝ) ≤ 4/5*Tr.N (H+2) := by
      have g := N_grow (H+1)
      have := Nat.cast_le (α := ℝ).2 (N_le H)
      change 4*(Tr.N (H+1):ℝ) ≤ 3*Tr.N (H+2)+2 at g
      linarith
    have q0 := p (H+2)
    have q1 := p (H+1)
    have s1 : ∑ s ∈ range (Tr.N (H+2)), (av gf N s-mr (H+1))^2 =
        ∑ s ∈ range (Tr.N (H+1)), (av gf N s-mr (H+1))^2+
        ∑ i ∈ range (Tr.N (H+2)-Tr.N (H+1)), (av gf N (Tr.N (H+1)+i)-mr (H+1))^2 := by
      rw [← Finset.sum_range_add,Nat.add_sub_cancel' (N_le (H+1))]
    have s2 := row_near hS h8 (show q ≤ H+1 by omega) h
    have s3 : ∑ s ∈ range (Tr.N (H+1)), (av gf N s-mr (H+1))^2 ≤
        9/8*∑ s ∈ range (Tr.N (H+1)), (av gf N s-mr H)^2+Tr.N (H+1)*(9*|mr (H+1)-mr H|^2) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ s ∈ range (Tr.N (H+1)), (9/8*(av gf N s-mr H)^2+9*|mr (H+1)-mr H|^2) := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [sq_abs]
            nlinarith [sq_nonneg ((av gf N s-mr H)+8*(mr (H+1)-mr H))]
        _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have gH : ∑ s ∈ range (Tr.N (H+1)), (av gf N s-mr H)^2 = G H*Tr.N (H+1) :=
      (div_mul_cancel₀ _ q1.ne').symm
    have g0 : 0 ≤ G H := div_nonneg (Finset.sum_nonneg fun s _ => sq_nonneg _) q1.le
    have bb := Bw_nonneg q N
    change (∑ s ∈ range (Tr.N (H+2)), (av gf N s-mr (H+1))^2)/Tr.N (H+2) ≤
      9/10*G H+(9*|mr (H+1)-mr H|^2+Bw q N+4*N/Tr.N (H+2))
    rw [div_le_iff₀ q0,s1]
    have e1 : 4*(N:ℝ)/Tr.N (H+2)*Tr.N (H+2) = 4*N := div_mul_cancel₀ _ q0.ne'
    change _ ≤ ((Tr.N (H+2)-Tr.N (H+1) : ℕ):ℝ)*Bw q N+4*N at s2
    rw [Nat.cast_sub (N_le (H+1))] at s2
    change _ ≤ ((Tr.N (H+2):ℝ)-Tr.N (H+1))*Bw q N+4*N at s2
    rw [gH] at s3
    have d0 := sq_nonneg |mr (H+1)-mr H|
    generalize |mr (H+1)-mr H|^2 = D at *
    have m1 := mul_le_mul_of_nonneg_left w g0
    have m2 := mul_le_mul_of_nonneg_left (show (Tr.N (H+1):ℝ) ≤ Tr.N (H+2) by linarith) d0
    have m3 := mul_nonneg q1.le bb
    linarith
  filter_upwards [recur hr hb (show 0 < ε/2 by linarith)] with H hH
  have := (div_le_iff₀ (p (H+1))).1 hH
  refine this.trans (mul_le_mul_of_nonneg_right (by linarith) (p _).le)

/-- The row of the last site of a prefix of M+1 letters. -/
lemma row_ex' (M : ℕ) : ∃ r, 2 ≤ M → M+1 ≤ Tr.N (r+1) ∧ Tr.N r < M+1 := by
  by_cases h : 2 ≤ M
  · obtain ⟨r,hr⟩ := Tr.row_of (x := M+1) (by omega)
    exact ⟨r,fun _ => hr⟩
  · exact ⟨0,fun h' => absurd h' h⟩
noncomputable def ro (M : ℕ) : ℕ := (row_ex' M).choose
lemma ro_spec {M : ℕ} (h : 2 ≤ M) : M+1 ≤ Tr.N (ro M+1) ∧ Tr.N (ro M) < M+1 := (row_ex' M).choose_spec h

lemma N_mono : Monotone Tr.N := monotone_nat_of_le_succ N_le

lemma ro_tend : Tendsto ro atTop atTop := by
  refine tendsto_atTop.2 fun H => ?_
  filter_upwards [eventually_ge_atTop (Tr.N H+2)] with M hM
  by_contra h
  have a := (ro_spec (M := M) (by omega)).1
  have := N_mono (show ro M+1 ≤ H by omega)
  omega

/-- Prefixes, as laws. -/
theorem em_near (hS : SS) {q : ℕ} (h8 : 8 ≤ q) (h : 0 < N) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ M in atTop, ∫ x, Sq N (mr (ro M)) x ∂(BD.em (BD.pad k) M : Measure (ℤ → Bool)) ≤ 20*Bw q N+ε := by
  filter_upwards [eventually_ge_atTop 2,ro_tend.eventually (pre_near hS h8 h (show 0 < ε/2 by linarith))]
    with M hM a
  obtain ⟨r1,r2⟩ := ro_spec hM
  have p : (0:ℝ) < ((M+1 : ℕ):ℝ) := by positivity
  rw [int_em _ M (Sq_cont N _),div_le_iff₀ p]
  simp only [Sq_pad]
  have b : ∑ i ∈ range (M+1), (av gf N i-mr (ro M))^2 ≤ ∑ i ∈ range (Tr.N (ro M+1)), (av gf N i-mr (ro M))^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono r1) fun i _ _ => sq_nonneg _
  have c : (Tr.N (ro M+1):ℝ) ≤ 2*((M+1 : ℕ):ℝ) := by
    have := N_double (ro M)
    have : (Tr.N (ro M):ℝ) ≤ ((M+1 : ℕ):ℝ) := Nat.cast_le.2 r2.le
    linarith
  have bb := Bw_nonneg q N
  have := mul_le_mul_of_nonneg_left c (show 0 ≤ 10*Bw q N+ε/2 by linarith)
  linarith

/-! ### Limits -/

/-- μ is a probability law, and almost all its ergodic components have the mean letter b. -/
def Comp (μ : Measure (ℤ → Bool)) (b : ℝ) : Prop :=
  ∃ _ : IsProbabilityMeasure μ, ∀ᵐ ω ∂μ, mb (cK μ ω) = b

/-- **One mean**, for limits of laws near a moving constant. -/
theorem lim_mean {ν : ℕ → ProbabilityMeasure (ℤ → Bool)} {b : ℕ → ℝ} (hb : ∀ r, |b r| ≤ 1)
    (h : ∀ q ≥ 8, ∀ N > 0, ∀ ε > 0, ∀ᶠ r in atTop,
      ∫ x, Sq N (b r) x ∂(ν r : Measure (ℤ → Bool)) ≤ 20*Bw q N+ε)
    {ζ : ProbabilityMeasure (ℤ → Bool)} (hζ : (ζ : Measure (ℤ → Bool)) ∈ MX) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (t : Tendsto ν U (𝓝 ζ)) :
    ∃ m, Tendsto b U (𝓝 m) ∧ mb (ζ : Measure (ℤ → Bool)) = (3+m)/2 ∧
      Comp (ζ : Measure (ℤ → Bool)) ((3+m)/2) := by
  obtain ⟨m,hm,tm⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).ultrafilter_le_nhds (U.map b)
    (le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun r => abs_le.1 (hb r))))
  have tm : Tendsto b U (𝓝 m) := tm
  have a : ∀ᵐ ω ∂(ζ : Measure (ℤ → Bool)), mb (cK (ζ : Measure (ℤ → Bool)) ω) = (3+m)/2 := by
    refine comp_of hζ fun ε e0 => ?_
    obtain ⟨q,q8,N,N0,hB⟩ := Bw_small (show 0 < ε/20 by linarith)
    refine ⟨N,N0,(weak_lim (b := 20*Bw q N) t hb tm (abs_le.2 hm) fun δ d0 =>
      hU (h q q8 N N0 δ d0)).trans (by linarith)⟩
  exact ⟨m,tm,mean_of_comp hζ a,inferInstance,a⟩

lemma PL_MX (h : μ ∈ PL) : μ ∈ MX := FS.law_MX OM.Yh_sub_Xs (Ll.PL_law h)

lemma row_lim (hS : SS) (h : μ ∈ LL) : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
    ∃ m, Tendsto mr U (𝓝 m) ∧ mb μ = (3+m)/2 ∧ Comp μ ((3+m)/2) := by
  have hM := FG.LL_subset_MX h
  obtain ⟨ν,rfl,h⟩ := h
  obtain ⟨U,hU,t⟩ := mapClusterPt_iff_ultrafilter.1 h
  exact ⟨U,hU,lim_mean mr_abs (fun q q8 N N0 ε e0 => (rho_near hS q8 N0 e0).mono fun r hr => by
    linarith [Bw_nonneg q N]) hM hU t⟩

lemma pre_lim (hS : SS) (h : μ ∈ PL) : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
    ∃ m, Tendsto (fun M => mr (ro M)) U (𝓝 m) ∧ mb μ = (3+m)/2 ∧ Comp μ ((3+m)/2) := by
  have hM := PL_MX h
  obtain ⟨ν,rfl,h⟩ := h
  obtain ⟨U,hU,t⟩ := mapClusterPt_iff_ultrafilter.1 h
  exact ⟨U,hU,lim_mean (fun M => mr_abs (ro M)) (fun q q8 N N0 ε e0 => em_near hS q8 N0 e0) hM hU t⟩

/-- **Theorem 2(a).** Under (S) almost all ergodic components of a prefix limit or a row limit have
its mean letter. -/
theorem two_a (hS : SS) (h : μ ∈ PL ∨ μ ∈ LL) : Comp μ (mb μ) := by
  rcases h with h | h
  · obtain ⟨U,_,m,_,a,b⟩ := pre_lim hS h; rwa [a]
  · obtain ⟨U,_,m,_,a,b⟩ := row_lim hS h; rwa [a]

/-- **Theorem 2(b).** Neighbouring rows, prefixes, and the density. -/
theorem two_b (hS : SS) : Tendsto (fun H => |mr (H+1)-mr H|) atTop (𝓝 0) ∧
    (∀ t > 0, ∃ H0, ∀ H ≥ H0, ∀ n : ℕ, Tr.N H < n → n ≤ Tr.N (H+1) → |Tr.dd n/n-mr H| ≤ t) ∧
    ((∃ m, Tr.Mean m) ↔ ∃ m, Tendsto mr atTop (𝓝 m)) :=
  ⟨(four_b hS.ez).1,(four_b hS.ez).2.1,(four_b hS.ez).2.2.1⟩

/-- **Theorem 2(c), (3) ⇒ (1)**, without (S). -/
theorem two_c_31 (h : ∀ μ ∈ PL, Comp μ (3/2)) : Tr.Mean 0 := by
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_)
  obtain ⟨ν,-,hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (BD.em (BD.pad k))) (by simp)
  have hν : Tendsto (BD.em (BD.pad k)) U (𝓝 ν) := hν
  have hP : (ν : Measure (ℤ → Bool)) ∈ PL := BD.V_iff.2 ⟨U,hU,hν⟩
  have a := mean_of_comp (PL_MX hP) (h _ hP).2
  have b := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν
    (BoundedContinuousFunction.mkOfCompact ⟨_,cont_sg 0⟩)
  change Tendsto (fun M => ∫ x, sg (x 0) ∂(BD.em (BD.pad k) M : Measure (ℤ → Bool))) U
    (𝓝 (∫ x, sg (x 0) ∂(ν : Measure (ℤ → Bool)))) at b
  rw [int_sg (PL_MX hP),a] at b
  norm_num only at b
  refine b.congr fun M => ?_
  rw [int_em _ M (cont_sg 0)]
  refine congrArg (·/((M+1 : ℕ):ℝ)) ?_
  have := sum_seg 0 (Nat.zero_le (M+1))
  rw [Nat.sub_zero] at this
  rw [Tr.dd,← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TT.zsh_apply,zero_add,zero_add,BD.pads_pad k i]; rfl

/-- **Theorem 2(c), (4) ⇒ (2)**, without (S). -/
theorem two_c_42 (h : ∀ μ ∈ LL, Comp μ (3/2)) : Tendsto mr atTop (𝓝 0) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  obtain ⟨ν,hν⟩ := FG.exists_lim U
  have hP : (ν : Measure (ℤ → Bool)) ∈ LL := FG.LL_iff.2 ⟨U,hU,hν⟩
  have hM := FG.LL_subset_MX hP
  have a := mean_of_comp hM (h _ hP).2
  have b := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν
    (BoundedContinuousFunction.mkOfCompact ⟨_,cont_sg 0⟩)
  change Tendsto (fun M => ∫ x, sg (x 0) ∂(rhoP M : Measure (ℤ → Bool))) U
    (𝓝 (∫ x, sg (x 0) ∂(ν : Measure (ℤ → Bool)))) at b
  rw [int_sg hM,a] at b
  norm_num only at b
  refine b.congr fun M => ?_
  rw [int_rho M (cont_sg 0)]
  have := sum_seg (Tr.N M) (N_le M)
  have e : mr M = (d (seg (Tr.N M) (Tr.N (M+1))):ℝ)/((Tr.N (M+1)-Tr.N M : ℕ):ℝ) := by
    rw [← length_seg,← row_ex]; rfl
  rw [e,← this]
  refine congrArg (·/((Tr.N (M+1)-Tr.N M : ℕ):ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [TT.zsh_apply,zero_add]; rfl

/-- **Theorem 2(c).** Under (S), four forms of density 1/2. -/
theorem two_c (hS : SS) : List.TFAE [Tendsto DB.q atTop (𝓝 (1/2)),Tendsto mr atTop (𝓝 0),
    ∀ μ ∈ PL, Comp μ (3/2),∀ μ ∈ LL, Comp μ (3/2)] := by
  have e : Tendsto DB.q atTop (𝓝 (1/2)) ↔ Tr.Mean 0 := by
    have := Op.share_iff (m := 0); rwa [add_zero] at this
  tfae_have 1 ↔ 2 := e.trans (four_b hS.ez).2.2.2
  tfae_have 3 → 1 := fun h => e.2 (two_c_31 h)
  tfae_have 4 → 2 := two_c_42
  tfae_have 2 → 3 := fun h μ hμ => by
    obtain ⟨U,hU,m,t,_,b⟩ := pre_lim hS hμ
    have : m = 0 := tendsto_nhds_unique t ((h.comp ro_tend).mono_left hU)
    rw [this,add_zero] at b; exact b
  tfae_have 2 → 4 := fun h μ hμ => by
    obtain ⟨U,hU,m,t,_,b⟩ := row_lim hS hμ
    have : m = 0 := tendsto_nhds_unique t (h.mono_left hU)
    rw [this,add_zero] at b; exact b
  tfae_finish

end Kol.Om
