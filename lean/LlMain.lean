import LlRow

/-! limit-laws, Theorem 1 for K, with the hand numbers, and the remark on a uniform frequency. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open scoped Classical
open Kol.FS (Band Ms der dc_base Freq hits P_count UFreq mean_law half_periodic Per law_MX)

variable {μ : Measure (ℤ → Bool)} {α β C φ bm bp : ℝ}

/-- D maps minimal subsystems of X_K to minimal subsystems of X_K. -/
noncomputable abbrev D (A : Ms FC.Yh) : Ms FC.Yh := der (dc_base BY) A

/-- A does not return to itself under D. -/
def NR (A : Ms FC.Yh) : Prop := ∀ d ≥ 1, D^[d] A ≠ A

instance : NeBot Fl := NeBot.comap_of_surj inferInstance Prod.snd_surjective

theorem PL_nonempty : PL.Nonempty := by
  obtain ⟨ν,h⟩ := exists_clusterPt_of_compactSpace (map (BD.em (BD.pad k)) atTop)
  exact ⟨ν,ν,rfl,h⟩

theorem RA_nonempty : RA.Nonempty := by
  obtain ⟨ν,h⟩ := exists_clusterPt_of_compactSpace (map avP Fl)
  exact ⟨ν,ν,rfl,h⟩

/-- **Theorem 1(a)**, with any numbers of (1.4). -/
theorem one_a (h : Band α β C) (a0 : 0 < α) (hμ : μ ∈ PL) (A : Ms FC.Yh) (ne : NR A) :
    μ.real A.1 ≤ 1-1/β :=
  share_band (dc_base BY) (law_band h) a0 (PL_law hμ) (PL_le hμ) A ne

/-- **Theorem 1(b)**, with any numbers of (1.4). -/
theorem one_b (h : Band α β C) (a1 : 1 ≤ α) (hμ : μ ∈ RA) (A : Ms FC.Yh) (ne : NR A) :
    μ.real A.1 ≤ (β-α)/(β+α) := by
  have m := law_band h μ (RA_law hμ)
  have b := RA_bounds hμ (rate_of_band h (by linarith) (by linarith [m.1,m.2])) a1
    (by linarith [m.1,m.2])
  exact share_rows (dc_base BY) (law_band h) (by linarith) (m.1.trans m.2) (RA_law hμ)
    (fun G _ => (b G).1) (fun G _ => (b G).2) A ne

/-- **Theorem 1**, least period p, with any numbers of (1.4). -/
theorem one_p (h : Band α β C) (a1 : 1 < α) (hμ : μ ∈ PL) (A : Ms FC.Yh) {p : ℕ} (p1 : 1 ≤ p)
    (hp : Function.minimalPeriod D A = p) : μ.real A.1 ≤ (1-1/β)/(1-(1/β)^p) := by
  have m := law_band h μ (PL_law hμ)
  refine share_period (dc_base BY) (law_band h) a1 (by linarith [m.1,m.2]) (PL_law hμ) (PL_le hμ)
    A p1 fun i hi j hj ij e => ij ?_
  exact Function.iterate_injOn_Iio_minimalPeriod (f := D) (x := A) (by simpa [hp] using hi)
    (by simpa [hp] using hj) e

theorem one_a_hand (hμ : μ ∈ PL) (A : Ms FC.Yh) (ne : NR A) : μ.real A.1 ≤ 5/14 := by
  have := one_a band_hand (by norm_num) hμ A ne; norm_num at this ⊢; exact this

theorem one_b_hand (hμ : μ ∈ RA) (A : Ms FC.Yh) (ne : NR A) : μ.real A.1 ≤ 1/27 := by
  have := one_b band_hand (by norm_num) hμ A ne; norm_num at this ⊢; exact this

theorem one_p_hand (hμ : μ ∈ PL) (A : Ms FC.Yh) {p : ℕ} (p2 : 2 ≤ p)
    (hp : Function.minimalPeriod D A = p) : μ.real A.1 ≤ 14/23 := by
  have h := one_p band_hand (by norm_num) hμ A (by omega) hp
  have q : (1/(14/9) : ℝ)^p ≤ (1/(14/9))^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) p2
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num at q ⊢; linarith)]
  norm_num at q ⊢; linarith

/-! ### A frequency -/

lemma hits_letter (n : ℕ) :
    hits [true] 0 n = ((Finset.range n).filter fun i => k i = true).card := by
  rw [hits,Kol.FS.cnt,← Finset.range_eq_Ico]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  simp [seg_single]

/-- If 2 has the frequency φ in K then every prefix limit has the mean letter 1+φ. -/
lemma PL_mb (h : Freq [true] φ) (hμ : μ ∈ PL) : mb μ = 1+φ := by
  obtain ⟨ν,rfl,hν⟩ := hμ
  obtain ⟨U,hU,t⟩ := BD.V_iff.1 (⟨ν,rfl,hν⟩ : (ν : Measure (ℤ → Bool)) ∈ BD.V (BD.pad k))
  have cl : IsClopen {x : ℤ → Bool | x 0 = true} :=
    (isClopen_discrete {true}).preimage (continuous_apply 0)
  have a := BD.tendsto_real t cl
  have b := (h.comp (tendsto_add_atTop_nat 1)).mono_left hU
  have e : freq (ν : Measure (ℤ → Bool)) = φ := by
    refine tendsto_nhds_unique a (b.congr fun N => ?_)
    rw [BD.em_real _ _ cl.isOpen.measurableSet,Function.comp_apply,hits_letter]
    push_cast
    refine congrArg (fun n : ℕ => (n : ℝ)/((N : ℝ)+1)) (congrArg Finset.card (Finset.ext fun i => ?_))
    have e : (zsh (i : ℤ) (BD.pad k) ∈ {x : ℤ → Bool | x 0 = true}) ↔ k i = true := by
      rw [Set.mem_ofPred_eq,zsh_apply,zero_add,BD.pads_pad k i]
    simp only [Finset.mem_filter]
    rw [e]
  rw [mb,e]

theorem palm_PL (hμ : μ ∈ PL) : Palm μ ∈ PL :=
  BD.palm_mem_V BL.hE_K (by simp [BL.Dens0]) (BD.pads_pad k) hμ

/-- **Theorem 1(c).** -/
theorem one_c (h : Freq [true] φ) (hμ : μ ∈ PL) (A : Ms FC.Yh) (ne : NR A) :
    μ.real A.1 ≤ φ/(1+φ) := by
  have := share_le (dc_base BY) (PL_law hμ) (PL_le hμ) A ne
  have m := mb_bounds (law_MX OM.Yh_sub_Xs (PL_law (palm_PL hμ)))
  rw [PL_mb h (palm_PL hμ)] at this m
  have : 1-1/(1+φ) = φ/(1+φ) := by field_simp [show 1+φ ≠ 0 by linarith [m.1]]; ring
  linarith

theorem one_c_half (h : Freq [true] (1/2)) (hμ : μ ∈ PL) (A : Ms FC.Yh) (ne : NR A) :
    μ.real A.1 ≤ 1/3 := by
  have := one_c h hμ A ne; norm_num at this ⊢; exact this

lemma u_le_N (r : ℕ) : u r ≤ 5*N r := by
  have a : (4/3 : ℝ)*((u r : ℕ)-(0 : ℕ))-2/3 ≤ (P (u r) : ℝ)-P 0 :=
    (Kol.FS.band_hand 0 (u r) (Nat.zero_le _)).1
  rw [P_zero] at a
  have a : 4*u r ≤ 3*P (u r)+2 := by
    have : (4 : ℝ)*u r ≤ 3*P (u r)+2 := by push_cast at a; linarith
    exact_mod_cast this
  have b := N_pos r
  rw [N,u_succ] at *
  omega

/-- If 2 has the frequency φ in K then N_{r+1}/N_r → 1+φ. -/
theorem rate_of_freq (h : Freq [true] φ) (f0 : 0 ≤ φ) : Rate (1+φ) (1+φ) := by
  have b0 : 0 < 1+φ := by linarith
  let e (n : ℕ) : ℝ := |(hits [true] 0 n : ℝ)/n-φ|
  have he : Tendsto e atTop (𝓝 0) := by
    have := (h.sub_const φ).abs; rwa [sub_self,abs_zero] at this
  have Pe (n : ℕ) : |(P n : ℝ)-(1+φ)*n| ≤ e n*n := by
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · simp [P_zero]
    have n0 : (0 : ℝ) < n := by exact_mod_cast n0
    have c : (seg 0 n).count true = hits [true] 0 n := by
      rw [hits_letter]
      clear n0
      clear n0
      induction n with
      | zero => simp [seg_self]
      | succ n ih =>
        rw [seg_snoc (Nat.zero_le n),count_append,ih,Finset.range_add_one,Finset.filter_insert]
        cases k n <;> simp
    have q : (P n : ℝ) = n+hits [true] 0 n := by rw [P_count,c]; push_cast; rfl
    have : (P n : ℝ)-(1+φ)*n = ((hits [true] 0 n : ℝ)/n-φ)*n := by rw [q]; field_simp; ring
    rw [this,abs_mul,abs_of_pos n0]
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono le_u tendsto_id
  have g : Tendsto (fun r => (N (r+1) : ℝ)/N r) atTop (𝓝 (1+φ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have z : Tendsto (fun r => e (u (r+1))*6+e (u r)*5) atTop (𝓝 0) := by
      have := ((he.comp (hu.comp (tendsto_add_atTop_nat 1))).mul_const 6).add
        ((he.comp hu).mul_const 5)
      simpa using this
    refine squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) z
    have n := N_real_pos r
    have i : ((u (r+1) : ℝ)-u r) = N r := by rw [N,Nat.cast_sub (u_lt_succ r).le]
    have j : (u r : ℝ) ≤ 5*N r := by exact_mod_cast u_le_N r
    have x := Pe (u (r+1))
    have y := Pe (u r)
    have x' : e (u (r+1))*u (r+1) ≤ e (u (r+1))*6*N r := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have y' : e (u r)*u r ≤ e (u r)*5*N r := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left j (abs_nonneg _)
    have w : (N (r+1) : ℝ)/N r-(1+φ) = ((P (u (r+1)) : ℝ)-(1+φ)*u (r+1)
        -((P (u r) : ℝ)-(1+φ)*u r))/N r := by
      rw [N_succ,← i]; rw [← i] at n; field_simp; ring
    rw [Real.dist_eq,w,abs_div,abs_of_pos n,div_le_iff₀ n]
    exact (abs_sub _ _).trans (by linarith)
  have g' : Tendsto (fun r => (N r : ℝ)/N (r+1)) atTop (𝓝 (1/(1+φ))) := by
    have := g.inv₀ b0.ne'
    rw [← one_div] at this
    exact this.congr fun r => inv_div _ _
  refine ⟨fun r => |(N r : ℝ)/N (r+1)-1/(1+φ)|,fun _ => abs_nonneg _,?_,fun r => ?_⟩
  · have := (g'.sub_const (1/(1+φ))).abs; rwa [sub_self,abs_zero] at this
  · have a := neg_abs_le ((N r : ℝ)/N (r+1)-1/(1+φ))
    have b := le_abs_self ((N r : ℝ)/N (r+1)-1/(1+φ))
    constructor <;> linarith

lemma freq_nonneg (h : Freq [true] φ) : 0 ≤ φ := ge_of_tendsto' h fun _ => by positivity

/-- **(1.2), case (R), with a frequency**: the run-start measure is λ/(1+φ). -/
theorem RA_freq (h : Freq [true] φ) (hμ : μ ∈ RA) (G : Set (ℤ → Bool)) :
    (BD.A μ).real G = μ.real G/(1+φ) := by
  have f := freq_nonneg h
  have b := RA_bounds hμ (rate_of_freq h f) (by linarith) (by linarith) G
  exact le_antisymm b.2 b.1

/-- A uniform frequency is a frequency. -/
lemma freq_of_uniform (h : UFreq φ) : Freq [true] φ := by
  rw [Freq,Metric.tendsto_atTop]
  intro r r0
  obtain ⟨n,hn⟩ := h (r/2) (half_pos r0)
  refine ⟨n,fun m hm => ?_⟩
  have := hn m hm 0
  have c : (seg 0 (0+m)).count true = hits [true] 0 m := by
    rw [zero_add,hits_letter]
    clear this hm
    induction m with
    | zero => simp [seg_self]
    | succ m ih =>
      rw [seg_snoc (Nat.zero_le m),count_append,ih,Finset.range_add_one,Finset.filter_insert]
      cases k m <;> simp
  rw [c] at this
  rw [Real.dist_eq]; linarith

/-- **The remark on a uniform frequency**: a row average gives mass 0 to a member which does not
return. -/
theorem uniform_zero (h : UFreq φ) (hμ : μ ∈ RA) (A : Ms FC.Yh) (ne : NR A) : μ.real A.1 = 0 := by
  have F := freq_of_uniform h
  have f := freq_nonneg F
  have m : MB FC.Yh (1+φ) (1+φ) := fun ν hν => by
    have : mb ν = 1+φ := mean_law h hν
    exact ⟨this.ge,this.le⟩
  have := share_rows (dc_base BY) m (by linarith) le_rfl (RA_law hμ)
    (fun G _ => (RA_freq F hμ G).ge) (fun G _ => (RA_freq F hμ G).le) A ne
  rw [sub_self,zero_div] at this
  exact le_antisymm this measureReal_nonneg

/-- With the uniform frequency 1/2 every row average gives mass 0 to every minimal A ≠ X. -/
theorem uniform_half (h : UFreq (1/2)) (hμ : μ ∈ RA) (A : Ms FC.Yh) (ne : A.1 ≠ Xs) :
    μ.real A.1 = 0 :=
  uniform_zero h hμ A fun d d1 e => ne (half_periodic h A ⟨d,d1,e⟩)

end Kol.Ll
#print axioms Kol.Ll.PL_nonempty
#print axioms Kol.Ll.RA_nonempty
#print axioms Kol.Ll.one_a_hand
#print axioms Kol.Ll.one_b_hand
#print axioms Kol.Ll.one_p_hand
#print axioms Kol.Ll.one_c
#print axioms Kol.Ll.uniform_half
