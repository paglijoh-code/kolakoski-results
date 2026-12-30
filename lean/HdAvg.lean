import HdMean

/-!
# measures/history-density, Theorem 4 (b): the means over the returns

* `mean_conv`: from densities of places to means over the later copies of x₀…x_{n−1}.
* `mean_history`: if d > 0 almost surely, then for almost every history the share of the first K later copies that
  belong to the history class has a limit as K → ∞ for each n, and these limits converge as n → ∞.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open FL hiding Gd
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal
variable {x y : ℤ → Bool}

lemma tm_all {n j : ℕ} (h : Cp.pw n (zsh j x) = Cp.pw n x) : ∃ k, j = Cp.tm (Cp.pw n) k x := by
  classical
  exact ⟨Nat.count (fun j : ℕ => Cp.pw n (zsh j x) = Cp.pw n x) j,
    (Nat.nth_count (p := fun j : ℕ => Cp.pw n (zsh j x) = Cp.pw n x) h).symm⟩

open Classical in
/-- The places of S at which the first n letters of x begin. -/
noncomputable def cb (n : ℕ) (x : ℤ → Bool) (S : Set ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun j : ℕ => Cp.pw n (zsh j x) = Cp.pw n x ∧ (j:ℤ) ∈ S).card

open Classical in
/-- The mean over the first K later copies. -/
noncomputable def mn (n K : ℕ) (x : ℤ → Bool) (S : Set ℤ) : ℝ :=
  (∑ k ∈ Finset.range K, if (Cp.tm (Cp.pw n) (k+1) x:ℤ) ∈ S then (1:ℝ) else 0)/K

lemma mn_nonneg (n K : ℕ) (x : ℤ → Bool) (S : Set ℤ) : 0 ≤ mn n K x S :=
  div_nonneg (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
lemma mn_le (n K : ℕ) (x : ℤ → Bool) (S : Set ℤ) : mn n K x S ≤ 1 := by
  refine div_le_one_of_le₀ ((Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans_eq ?_) (Nat.cast_nonneg _)
  · split_ifs <;> norm_num
  · rw [Finset.card_range,nsmul_eq_mul,mul_one]

/-- **From densities of places to means over the copies.** -/
theorem mean_conv {n : ℕ} (rc : Cp.Rc (Cp.pw n) x) {S : Set ℤ} {a b : ℝ} (b0 : 0 < b)
    (hb : Tendsto (fun N : ℕ => vis (Bw (fw n x)) N x/N) atTop (𝓝 b))
    (ha : Tendsto (fun N : ℕ => (cb n x S N:ℝ)/N) atTop (𝓝 a)) :
    Tendsto (fun K : ℕ => mn n K x S) atTop (𝓝 (a/b)) := by
  classical
  let t (k : ℕ) : ℕ := Cp.tm (Cp.pw n) k x
  have m : StrictMono t := Cp.tm_mono rc
  have tt := m.tendsto_atTop
  let f (k : ℕ) : ℝ := if (t k:ℤ) ∈ S then 1 else 0
  have c1 (K : ℕ) : vis (Bw (fw n x)) (t K) x = K := by
    rw [vis_card,card_cells (S := fun _ => True) m (fun j => ?_) K]
    · simp
    · constructor
      · intro h
        obtain ⟨k,hk⟩ := tm_all ((fw_iff n _ _).1 h)
        exact ⟨k,hk,trivial⟩
      · rintro ⟨k,rfl,-⟩
        exact (fw_iff n _ _).2 (Cp.tm_mem rc k)
  have c2 (K : ℕ) : (cb n x S (t K):ℝ) = ∑ k ∈ Finset.range K, f k := by
    have h := card_cells (p := fun j : ℕ => Cp.pw n (zsh j x) = Cp.pw n x ∧ (j:ℤ) ∈ S)
      (S := fun k => (t k:ℤ) ∈ S) m (fun j => ?_) K
    · have h' : cb n x S (t K) = ((Finset.range K).filter fun k => (t k:ℤ) ∈ S).card := by
        rw [cb]; convert h
      rw [h',Finset.card_filter]; push_cast; rfl
    · constructor
      · rintro ⟨h,s⟩
        obtain ⟨k,rfl⟩ := tm_all h
        exact ⟨k,rfl,s⟩
      · rintro ⟨k,rfl,s⟩
        exact ⟨Cp.tm_mem rc k,s⟩
  have l : Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, f k)/K) atTop (𝓝 (a/b)) := by
    refine ((ha.comp tt).div (hb.comp tt) b0.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have p : 0 < t K := lt_of_le_of_lt (Nat.zero_le _) (m hK)
    have p' : (t K:ℝ) ≠ 0 := by positivity
    show (cb n x S (t K):ℝ)/(t K:ℕ)/(vis (Bw (fw n x)) (t K) x/(t K:ℕ)) = _
    rw [c1,c2,div_div_div_cancel_right₀ p']
  have l1 := l.comp (tendsto_add_atTop_nat 1)
  have l2 : Tendsto (fun K : ℕ => ((K+1:ℕ):ℝ)/K) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have : (K:ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have l3 := (l1.mul l2).sub (tendsto_const_div_atTop_nhds_zero_nat (f 0))
  rw [mul_one,sub_zero] at l3
  refine l3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have k1 : (K:ℝ) ≠ 0 := by positivity
  have k2 : ((K+1:ℕ):ℝ) ≠ 0 := by positivity
  show (∑ k ∈ Finset.range (K+1), f k)/((K+1:ℕ):ℝ)*(((K+1:ℕ):ℝ)/K)-f 0/K = (∑ k ∈ Finset.range K, f (k+1))/K
  rw [Finset.sum_range_succ',div_mul_div_cancel₀ k2]; ring

/-- The frequency of the first n letters in the row is positive, for almost every row. -/
lemma row_freq : ∀ᵐ x ∂nu, ∀ n, 0 < (Kp x).real (Bw (fw n x)) ∧
    Tendsto (fun N : ℕ => vis (Bw (fw n x)) N x/N) atTop (𝓝 ((Kp x).real (Bw (fw n x)))) := by
  have v : ∀ᵐ x ∂nu, ∀ n (w : Fin n → Bool), Tendsto (fun N : ℕ => vis (Bw w) N x/N) atTop (𝓝 ((Kp x).real (Bw w))) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun w => (visits (meas_Bw w)).mono fun x h => ?_
    have := h 0
    rwa [show zsh 0 x = x from funext fun i => congrArg x (add_zero i)] at this
  have mb (n) : Measurable fun z : ℤ → Bool => (Kp z).real (Bw (fw n z)) := by
    have : Measurable fun p : (ℤ → Bool) × (Fin n → Bool) => (Kp p.1).real (Bw p.2) :=
      measurable_from_prod_countable_left fun v => meas_kp _ (meas_Bw v)
    exact this.comp (measurable_id.prodMk (measurable_fw n))
  have p : ∀ᵐ x ∂nu, ∀ n, 0 < (Kp x).real (Bw (fw n x)) := by
    refine ae_all_iff.2 fun n => Dk.ae_comp (p := fun x => 0 < (Kp x).real (Bw (fw n x)))
      (measurableSet_lt measurable_const (mb n)) ?_
    filter_upwards [kp_good,kp_self] with ω g s
    have : IsProbabilityMeasure (Kp ω) := g.1.1
    filter_upwards [s,wm_pos (P := Kp ω)] with x e h
    rw [e]; exact h n
  filter_upwards [v,p] with x a b n
  exact ⟨b n,a n _⟩

/-- **The means for one history.** -/
theorem mean_history (hd : ∀ᵐ w ∂Q, 0 < d 1 (pt w)) : ∀ᵐ z ∂(Q.map pt), ∃ κ : ℕ → ℝ, ∃ l : ℝ,
    (∀ n, Tendsto (fun K : ℕ => mn n K z.1 (Sw ⊤ z)) atTop (𝓝 (κ n))) ∧ Tendsto κ atTop (𝓝 l) := by
  classical
  have hd' : ∀ᵐ z ∂(Q.map pt), 0 < d 1 z :=
    (ae_map_iff Uq.measurable_pt.aemeasurable (measurableSet_lt measurable_const (measurable_d 1))).2 hd
  have a : ∀ᵐ z ∂(Q.map pt), ∀ i : ℕ, z ∈ Ev 1 (i:ℝ≥0∞)⁻¹ → (∀ k, Ga 1 ⊤ ((Sf 1)^[k] z) ≠ ⊤) ∧
      ∃ q : ℕ → ℝ, (∀ n, 0 < q n) ∧
      (∀ n, Tendsto (fun I : ℕ => birkhoffAverage ℝ (Sf 1)
        (fun y : Z => (Bw (fw n z.1)).indicator (fun _ => (1:ℝ)) y.1) I z) atTop (𝓝 (q n))) ∧
      ∃ L, Tendsto (fun n => (Kp z.1).real (Bw (fw n z.1))/q n) atTop (𝓝 L) := by
    refine ae_all_iff.2 fun i => (ae_restrict_iff' (meas_Ev 1 _)).1 ?_
    have e0 : (i:ℝ≥0∞)⁻¹ ≠ 0 := by simp
    filter_upwards [orbit (Sf_mp lw_Q 1 e0) (Ga_fin lw_Q 1 e0),class_visits e0] with z a b
    exact ⟨a,b⟩
  filter_upwards [hd',a,dens lw_Q 1,row_np row_freq,row_np (ae_all_iff.2 fun n => Cp.ae_rc (Cp.cl_pw n) nu_mem)]
    with z h0 a D F rc
  obtain ⟨i,hi⟩ := ENNReal.exists_inv_nat_lt h0.ne'
  obtain ⟨G,q,q0,hq,L,hL⟩ := a i hi.le
  have D := rt_real (d_ne _ _) D
  set δ := (d 1 z).toReal
  have δ0 : 0 < δ := ENNReal.toReal_pos h0.ne' (d_ne _ _)
  have ci : Tendsto (fun N => cn 1 (Sw ⊤ z) N) atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    refine (D.pos_mul_atTop δ0 (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N:ℝ) ≠ 0 := by positivity
    field_simp
  have c (n : ℕ) : Tendsto (fun N : ℕ => (cb n z.1 (Sw ⊤ z) N:ℝ)/N) atTop (𝓝 (q n*δ)) := by
    refine (((hq n).comp ci).mul D).congr' ?_
    filter_upwards [ci.eventually_gt_atTop 0] with N hN
    have p : (cn 1 (Sw ⊤ z) N:ℝ) ≠ 0 := by positivity
    have e : (cb n z.1 (Sw ⊤ z) N:ℝ) = ∑ i ∈ Finset.range (cn 1 (Sw ⊤ z) N),
        (Bw (fw n z.1)).indicator (fun _ => (1:ℝ)) ((Sf 1)^[i] z).1 := by
      have im : (Finset.range N).filter (fun j : ℕ => Cp.pw n (zsh j z.1) = Cp.pw n z.1 ∧ (j:ℤ) ∈ Sw ⊤ z) =
          ((Finset.range (cn 1 (Sw ⊤ z) N)).filter fun i => ((Sf 1)^[i] z).1 ∈ Bw (fw n z.1)).image
            fun i => Hd.ps 1 i z := by
        have s (i : ℕ) : ((Sf 1)^[i] z).1 = zsh (Hd.ps 1 i z) z.1 := by
          rw [(ps_iter G i).1,one_mul]; rfl
        ext j
        simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
        constructor
        · rintro ⟨h1,h2,h3⟩
          obtain ⟨i,rfl⟩ := ps_all G (k := j) (by rwa [one_mul])
          refine ⟨i,⟨(cn_ps G N i).2 h1,?_⟩,rfl⟩
          rw [s]; exact (fw_iff n _ _).2 h2
        · rintro ⟨i,⟨h1,h2⟩,rfl⟩
          rw [s] at h2
          have := (ps_iter G i).2
          rw [one_mul] at this
          exact ⟨(cn_ps G N i).1 h1,(fw_iff n _ _).1 h2,this⟩
      rw [cb,im,Finset.card_image_of_injective _ (ps_mono G).injective,Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases c : ((Sf 1)^[i] z).1 ∈ Bw (fw n z.1)
      · rw [indicator_of_mem c,ite_eq_left c]
      · rw [indicator_of_notMem c,ite_eq_right c]
    show birkhoffAverage ℝ (Sf 1) _ (cn 1 (Sw ⊤ z) N) z*((cn 1 (Sw ⊤ z) N:ℝ)/N) = _
    rw [Dk.birk_eq,← e]
    field_simp
  have M (n : ℕ) := mean_conv (rc n) (F n).1 (F n).2 (c n)
  refine ⟨_,δ/L,M,?_⟩
  have L0 : δ ≤ L := by
    refine ge_of_tendsto' hL fun n => ?_
    have := le_of_tendsto' (M n) fun K => mn_le _ _ _ _
    rw [le_div_iff₀ (q0 n)]
    rw [div_le_one (F n).1] at this
    linarith
  refine (tendsto_const_nhds.div hL (δ0.trans_le L0).ne').congr fun n => ?_
  have := (q0 n).ne'
  have := (F n).1.ne'
  show δ/((Kp z.1).real (Bw (fw n z.1))/q n) = q n*δ/(Kp z.1).real (Bw (fw n z.1))
  field_simp
end Kol.Hd
