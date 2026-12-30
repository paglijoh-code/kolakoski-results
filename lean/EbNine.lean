import EbTele
import EbOne
import SrCopy

/-! equal-types-phases, Lemma 9: the share of the copies of the type of a cell, against the
conditional probability of this type. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.Sr Kol.FG Kol.FL Kol.Dk Finset MeasureTheory Filter Topology
variable {x y : ℤ → Bool} {ξ : Law}

lemma exists_cell (n d : ℕ) (hx : x ∈ Xs) (h : tl (n+d) x = 0) {z : ℤ} (h0 : 0 ≤ z) (h1 : z < th (n+d) x) :
    ∃ l : ℕ, l < Wn n d x ∧ Dk.En n x l ≤ z ∧ z < Dk.En n x (l+1) := by
  obtain ⟨a,b,-⟩ := frame n d hx h
  have : ∀ M : ℕ, z < Dk.En n x (M:ℤ) → ∃ j : ℕ, j < M ∧ Dk.En n x j ≤ z ∧ z < Dk.En n x (j+1) := by
    intro M
    induction M with
    | zero => intro q; rw [Nat.cast_zero,a] at q; omega
    | succ M ih =>
      intro q
      rcases lt_or_ge z (Dk.En n x (M:ℤ)) with g | g
      · obtain ⟨j,u,v⟩ := ih g; exact ⟨j,by omega,v⟩
      · exact ⟨M,by omega,g,by push_cast at q; exact q⟩
  exact this _ (by rwa [b])

/-- All sites of a tile see the same number of cells. -/
lemma Wn_tile (n d : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl (n+d) x ≤ z ∧ z < th (n+d) x) :
    Wn n d (zsh z x) = Wn n d x := by
  obtain ⟨a,-,c,q⟩ := to_start (n+d) hx
  have t := (tile_zsh (n+d) hx q).2
  have T := tl_nonpos_th_pos (n+d) hx
  have e (w : ℤ) (hw : tl (n+d) x ≤ w ∧ w < th (n+d) x) : Wn n d (zsh w x) = Wn n d (zsh (tl (n+d) x) x) := by
    obtain ⟨l,hl,s⟩ := exists_cell n d a c (z := w-tl (n+d) x) (by omega) (by omega)
    have := (in_tile n d a c hl s).2.2.2.2
    rwa [zsh_zsh,sub_add_cancel] at this
  rw [e z hz]
  have := e 0 (by omega)
  rw [zsh_zero] at this; exact this.symm

/-- The share of the sites at which a cell starts. -/
lemma avg_start (n d : ℕ) (hx : x ∈ Xs) :
    tileAvg (n+d) ({y | tl n y = 0}.indicator fun _ => (1:ℝ)) x = Wn n d x/ln (n+d) x := by
  have main {x : ℤ → Bool} (hx : x ∈ Xs) (h : tl (n+d) x = 0) :
      tileAvg (n+d) ({y | tl n y = 0}.indicator fun _ => (1:ℝ)) x = Wn n d x/ln (n+d) x := by
    obtain ⟨a,b,-⟩ := frame n d hx h
    have mono := En_mono n hx
    unfold tileAvg
    congr 1
    have q := Es.sum_Ico_cells (fun s => ({y | tl n y = 0}.indicator fun _ => (1:ℝ)) (zsh s x)) (fun l => Dk.En n x l)
      (fun l => (mono (show (l:ℤ) < (l+1 : ℕ) by push_cast; omega)).le) (Wn n d x)
    simp only [Nat.cast_zero,a,b] at q
    rw [h,q,sum_congr rfl (g := fun _ => (1:ℝ)) fun l _ => ?_,sum_const,card_range,nsmul_one]
    have lt := mono (lt_add_one (l:ℤ))
    push_cast
    rw [sum_eq_single (Dk.En n x l)]
    · have := En_zsh n hx (En_self (n := n) hx l) 0
      rw [En_zero,add_zero,sub_self] at this
      exact Set.indicator_of_mem (s := {y | tl n y = 0}) this _
    · intro s hs ne
      have := En_zsh n hx (mem_Ico.1 hs) 0
      rw [En_zero,add_zero] at this
      exact Set.indicator_of_notMem (s := {y | tl n y = 0}) (fun k : tl n (zsh s x) = 0 => ne (by omega)) _
    · intro k; exact absurd (mem_Ico.2 ⟨le_rfl,lt⟩) k
  obtain ⟨a,-,c,q⟩ := to_start (n+d) hx
  rw [← avg_zsh _ _ hx q,main a c,Wn_tile n d hx q,ln_zsh _ hx q]

lemma cells_mean (n d : ℕ) (h : ξ ∈ MX) : ∫ x, (Wn n d x:ℝ)/ln (n+d) x ∂ξ = aa ξ n := by
  have m : MeasurableSet {x : ℤ → Bool | tl n x = 0} := (measurable_tl n) (measurableSet_singleton 0)
  rw [← integral_congr_ae ((ae_Xs h).mono fun x hx => avg_start n d hx),
    avg_mean h (n+d) (measurable_const.indicator m) (C := 1) fun x _ => by
      by_cases k : x ∈ {x : ℤ → Bool | tl n x = 0}
      · rw [Set.indicator_of_mem k]; simp
      · rw [Set.indicator_of_notMem k]; simp]
  exact integral_indicator_one m

lemma mass_v (h : ξ ∈ MX) (n : ℕ) (v : List Bool) : ξ.real {x | kz n x = v} = Lty v*W0 ξ n v := by
  have := mass_key h inv_Xs n v
  rwa [Xs_inter h,Xs_inter h] at this

lemma mean_len (h : ξ ∈ MX) (n : ℕ) : ∑ v ∈ KS n, fq ξ n v*Lty v = 1/aa ξ n := by
  have := MX.prob h
  have s := sum_kz (μ := ξ) n Set.univ
  simp only [Set.univ_inter,probReal_univ] at s
  rw [← s,sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [mass_v h,fq]; ring

/-- In a tile the sites of the type v are the copies times the length. -/
lemma fibre (n d : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl (n+d) x ≤ z ∧ z < th (n+d) x) :
    (((Ico (tl (n+d) x) (th (n+d) x)).filter fun s => kz n (zsh s x) = kz n (zsh z x)).card:ℝ) =
      NN n (n+d) (zsh z x)*Lty (kz n (zsh z x)) := by
  classical
  have hy := zsh_mem_Xs hx z
  have a := share_eq (n := n) (H := n+d) (by omega) hy
  unfold Sr.pt at a
  rw [avg_zsh _ _ hx hz,ln_zsh _ hx hz,ln_eq n hy] at a
  unfold tileAvg at a
  rw [div_left_inj₀ (ln_pos _ hx).ne'] at a
  rw [← a,card_filter]; push_cast
  exact sum_congr rfl fun s _ => by simp only [Set.indicator,Set.mem_ofPred_eq]

lemma fq_one (h : ξ ∈ MX) (n : ℕ) {v : List Bool} (hv : v ∈ KS n) : fq ξ n v ≤ 1 := by
  rw [← fq_sum h n]
  exact single_le_sum (f := fun v => fq ξ n v) (fun _ _ => fq_nonneg _ _) hv

/-- The integrand of the comparison. -/
noncomputable def gb (n d : ℕ) (ξ : Law) (x : ℤ → Bool) : ℝ := fq ξ n (kz n x)*Wn n d x/NN n (n+d) x

lemma avg_gb (n d : ℕ) (h : ξ ∈ MX) (hx : x ∈ Xs) :
    tileAvg (n+d) (gb n d ξ) x ≤ (Wn n d x/ln (n+d) x)*(1/aa ξ n) := by
  have L := ln_pos (n+d) hx
  rw [← mean_len h n]
  unfold tileAvg
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ L.le
  have e : ∑ z ∈ Ico (tl (n+d) x) (th (n+d) x), gb n d ξ (zsh z x) =
      ∑ z ∈ Ico (tl (n+d) x) (th (n+d) x), (Wn n d x:ℝ)*(fq ξ n (kz n (zsh z x))/NN n (n+d) (zsh z x)) :=
    sum_congr rfl fun z hz => by unfold gb; rw [Wn_tile n d hx (mem_Ico.1 hz)]; ring
  rw [e,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← sum_fiberwise_of_maps_to (t := KS n) (g := fun z => kz n (zsh z x)) fun z _ => kz_mem_KS n _]
  refine sum_le_sum fun v hv => ?_
  set F := (Ico (tl (n+d) x) (th (n+d) x)).filter fun z => kz n (zsh z x) = v with hF
  have p : 0 ≤ fq ξ n v*Lty v := mul_nonneg (fq_nonneg _ _) (Nat.cast_nonneg _)
  rcases F.eq_empty_or_nonempty with q | q
  · rw [q,sum_empty]; exact p
  have c : (0:ℝ) < F.card := by exact_mod_cast card_pos.2 q
  have s : ∀ z ∈ F, fq ξ n (kz n (zsh z x))/NN n (n+d) (zsh z x) = fq ξ n v*Lty v/F.card := by
    intro z hz
    obtain ⟨a,b⟩ := mem_filter.1 hz
    have f := fibre n d hx (mem_Ico.1 a)
    rw [b,← hF] at f
    have l : (0:ℝ) < Lty v := by
      have : v ≠ [] := by rintro rfl; have := mem_KS.1 hv; simp at this
      exact_mod_cast FG.Lty_pos v this
    rw [b,f,mul_div_mul_right _ _ l.ne']
  rw [sum_congr rfl s,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ c.ne']

lemma measurable_gb (n d : ℕ) (ξ : Law) : Measurable (gb n d ξ) :=
  ((meas_key n (F := fun v _ => fq ξ n v) fun _ => measurable_const).mul (measurable_Wn n d)).div
    (measurable_NN n _)

lemma gb_bound (n d : ℕ) (h : ξ ∈ MX) (hx : x ∈ Xs) : |gb n d ξ x| ≤ 2^(d+1) := by
  have a := fq_one h n (kz_mem_KS n x)
  have b := fq_nonneg (η := ξ) n (kz n x)
  have c := Wn_le n d x
  have e : (1:ℝ) ≤ NN n (n+d) x := by exact_mod_cast NN_pos (by omega) hx
  unfold gb
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by linarith)]
  have w : (0:ℝ) ≤ Wn n d x := Nat.cast_nonneg _
  have t : (0:ℝ) < 2^(d+1) := by positivity
  nlinarith

lemma gb_mean (n d : ℕ) (h : ξ ∈ MX) : ∫ x, gb n d ξ x ∂ξ ≤ 1 := by
  have := MX.prob h
  have p := aa_pos n h
  rw [← avg_mean h (n+d) (measurable_gb n d ξ) fun x hx => gb_bound n d h hx]
  have i : Integrable (fun x => (Wn n d x:ℝ)/ln (n+d) x*(1/aa ξ n)) ξ := by
    refine Integrable.mul_const (.of_bound ((measurable_Wn n d).div (measurable_ln _)).aestronglyMeasurable (2^(d+1)) ?_) _
    filter_upwards [ae_Xs h] with x hx
    have l := one_le_ln (n+d) hx
    have w : (0:ℝ) ≤ Wn n d x := Nat.cast_nonneg _
    change ‖(Wn n d x:ℝ)/ln (n+d) x‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg w (by linarith))]
    exact (div_le_self w l).trans (Wn_le n d x)
  refine (integral_mono_ae (Sr.avg_int h (n+d) (measurable_gb n d ξ) fun x hx => gb_bound n d h hx) i
    ((ae_Xs h).mono fun x hx => avg_gb n d h hx)).trans ?_
  rw [integral_mul_const,cells_mean n d h,mul_one_div,div_self p.ne']

/-- **The comparison, exact at every height**: 𝔼 log(|W|/K) ≤ A_n. -/
theorem gibbs_cells (n d : ℕ) :
    ∫ x, Real.log (Wn n d x) ∂nu-∫ x, Real.log (NN n (n+d) x) ∂nu ≤ Sr.An n := by
  have := MX.prob nu_mem
  have i1 : Integrable (fun x => Real.log (Wn n d x)) nu :=
    .of_bound (measurable_Wn n d).log.aestronglyMeasurable (d+1:ℕ) (.of_forall fun x => log_small (Wn_le n d x))
  have i2 : Integrable (fun x => Real.log (NN n (n+d) x)) nu := logN_int (by omega)
  have mg : Measurable fun x => gb n d (Kp x) x :=
    ((meas_key n (F := fun v x => fq (Kp x) n v) fun v => (meas_fq n v).comp measurable_Kp).mul
      (measurable_Wn n d)).div (measurable_NN n _)
  have ig : Integrable (fun x => gb n d (Kp x) x) nu := by
    refine .of_bound mg.aestronglyMeasurable (2^(d+1)) ?_
    filter_upwards [ae_Xs nu_mem,kp_good] with x hx g using gb_bound n d g.1 hx
  have pos : ∀ᵐ x ∂nu, 0 < fq (Kp x) n (kz n x) := by
    refine ae_comp ?_ ?_
    · exact measurableSet_lt measurable_const
        (meas_key n (F := fun v x => fq (Kp x) n v) fun v => (meas_fq n v).comp measurable_Kp)
    · filter_upwards [kp_good,kp_self] with ω g s
      filter_upwards [fq_pos g.1 n,s] with x a b
      rwa [b]
  have le : ∫ x, (Real.log (Wn n d x)-Real.log (NN n (n+d) x)-Sr.ph n x) ∂nu ≤ ∫ x, (gb n d (Kp x) x-1) ∂nu := by
    refine integral_mono_ae ((i1.sub i2).sub (ph_int n)) (ig.sub (integrable_const 1)) ?_
    filter_upwards [ae_Xs nu_mem,pos] with x hx p
    have a : (0:ℝ) < Wn n d x := by exact_mod_cast FG.Lty_pos _ (by unfold kz; simp)
    have b : (0:ℝ) < NN n (n+d) x := by exact_mod_cast NN_pos (by omega) hx
    have := Real.log_le_sub_one_of_pos (div_pos (mul_pos p a) b)
    rw [Real.log_div (mul_pos p a).ne' b.ne',Real.log_mul p.ne' a.ne'] at this
    change _ ≤ fq (Kp x) n (kz n x)*Wn n d x/NN n (n+d) x-1
    unfold Sr.ph
    linarith
  have one : ∫ x, gb n d (Kp x) x ∂nu ≤ 1 := by
    rw [int_comp ig]
    refine (integral_mono_ae (inner_int ig) (integrable_const 1) ?_).trans (by simp)
    filter_upwards [kp_good,kp_self] with ω g s
    exact (integral_congr_ae (s.mono fun x a => by rw [a])).trans_le (gb_mean n d g.1)
  have i12 : Integrable (fun x => Real.log (Wn n d x)-Real.log (NN n (n+d) x)) nu := i1.sub i2
  rw [integral_sub i12 (ph_int n),integral_sub i1 i2,integral_sub ig (integrable_const 1)] at le
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at le
  unfold Sr.An
  linarith

/-- **Lemma 9**, first claim (A_n here with the natural logarithm): Σ_{n=2}^{M} φ_n(ν) ≤ 6·A_{M+2},
with M = N+1. -/
theorem lemma_nine' (N : ℕ) : ∑ k ∈ range N, ps 2 (k+2) nu ≤ 6*Sr.An (N+3) := by
  have t : Tendsto (fun d => ∑ k ∈ range N, phi 2 (k+2) (k+2+d) nu) atTop (𝓝 (∑ k ∈ range N, ps 2 (k+2) nu)) :=
    tendsto_finsetSum _ fun k _ => (ps_lim nu_mem 2 (k+2)).comp (tendsto_add_atTop_nat (k+2) |>.congr fun d => by omega)
  refine le_of_tendsto' t fun d => (six_two d N).trans ?_
  have := gibbs_cells (N+3) d
  unfold La Ph
  linarith

/-- **Lemma 9** for every M ≥ 2, in bits: A_n = Sr.An n/log 2. -/
theorem lemma_nine {M : ℕ} (h : 2 ≤ M) :
    ∑ n ∈ Icc 2 M, ps 2 n nu ≤ 6*Real.log 2*(Sr.An (M+2)/Real.log 2) := by
  obtain ⟨N,rfl⟩ : ∃ N, M = N+1 := ⟨M-1,by omega⟩
  have e : ∑ n ∈ Icc 2 (N+1), ps 2 n nu = ∑ k ∈ range N, ps 2 (k+2) nu := by
    rw [range_eq_Ico,sum_Ico_add' (fun n => ps 2 n nu) 0 N 2]
    exact sum_congr (by ext; simp; omega) fun _ _ => rfl
  rw [e,mul_assoc,mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  exact lemma_nine' N

/-- **Lemma 9**, second claim: β₂(ν) ≤ 6·log 2·𝔟. -/
theorem lemma_nine_beta : beta 2 nu ≤ 6*Real.log 2*bal := by
  have t := Sr.proposition_six.2.2.2.2.2
  have a (N : ℕ) : (N:ℝ)*beta 2 nu ≤ 6*Sr.An (N+3) := by
    refine le_trans ?_ (lemma_nine' N)
    rw [← nsmul_eq_mul]
    simpa using card_nsmul_le_sum (range N) (fun k => ps 2 (k+2) nu) (beta 2 nu)
      fun k _ => ps_ge_beta nu_mem (by omega) _
  have l : Tendsto (fun N : ℕ => (1-3/(N:ℝ))*beta 2 nu) atTop (𝓝 ((1-0)*beta 2 nu)) :=
    (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 3)).mul_const _
  have r : Tendsto (fun N : ℕ => 6*(Sr.An N/N)) atTop (𝓝 (6*(bal*Real.log 2))) := t.const_mul 6
  have := le_of_tendsto_of_tendsto l r (by
    filter_upwards [eventually_ge_atTop 3] with N h
    obtain ⟨m,rfl⟩ : ∃ m, N = m+3 := ⟨N-3,by omega⟩
    have p : (0:ℝ) < ((m+3:ℕ):ℝ) := by positivity
    have b := div_le_div_of_nonneg_right (a m) p.le
    refine (Eq.trans_le ?_ b).trans_eq (by ring)
    field_simp; push_cast; ring)
  linarith

end Kol.Eb
#print axioms Kol.Eb.lemma_nine
#print axioms Kol.Eb.lemma_nine_beta
