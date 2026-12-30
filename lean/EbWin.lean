import EbErg

/-! equal-types-phases, Lemma 4, first part: averages over the tiles of a point, whatever the place
of the point in the tile is. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {x : ℤ → Bool} {η : Law} {q : ℕ}

/-- Averages to the right and to the left along an ergodic invertible map. -/
lemma two_sided {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {T : α ≃ᵐ α}
    (h : Ergodic T μ) {f : α → ℝ} (hf : Integrable f μ) : ∀ᵐ p ∂μ,
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (T^[i] p))/n) atTop (𝓝 (∫ p, f p ∂μ)) ∧
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (T.symm^[i+1] p))/n) atTop (𝓝 (∫ p, f p ∂μ)) := by
  have hs : Ergodic T.symm μ := h.symm
  have a := h.ae_tendsto_birkhoffAverage hf
  have b := hs.ae_tendsto_birkhoffAverage (hs.toMeasurePreserving.integrable_comp_of_integrable hf)
  have e : ∫ p, (f ∘ T.symm) p ∂μ = ∫ p, f p ∂μ :=
    hs.toMeasurePreserving.integral_comp T.symm.measurableEmbedding f
  rw [e] at b
  filter_upwards [a,b] with p a b
  constructor
  · refine a.congr fun n => ?_
    rw [birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div]
  · refine b.congr fun n => ?_
    rw [birkhoffAverage,birkhoffSum,smul_eq_mul,inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply']; rfl

/-- Two averages with the same limit, joined with any weights. -/
lemma mix {r l : ℕ → ℝ} {c : ℝ} (hr : Tendsto (fun n : ℕ => r n/n) atTop (𝓝 c))
    (hl : Tendsto (fun n : ℕ => l n/n) atTop (𝓝 c)) {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) :
    Tendsto (fun H => (r (b H)+l (a H))/((b H:ℝ)+a H)) atTop (𝓝 c) := by
  have u := ((((hr.comp hb).sub_const c).abs).add (((hl.comp ha).sub_const c).abs))
  rw [sub_self,abs_zero,add_zero] at u
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ u
  filter_upwards [ha.eventually_ge_atTop 1,hb.eventually_ge_atTop 1] with H h1 h2
  have p1 : (0:ℝ) < a H := by exact_mod_cast h1
  have p2 : (0:ℝ) < b H := by exact_mod_cast h2
  rw [Real.dist_eq]
  change _ ≤ |r (b H)/b H-c|+|l (a H)/a H-c|
  have e : (r (b H)+l (a H))/((b H:ℝ)+a H)-c =
      (b H:ℝ)/(b H+a H)*(r (b H)/b H-c)+(a H:ℝ)/(b H+a H)*(l (a H)/a H-c) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).2 (by linarith))
  · rw [abs_mul,abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).2 (by linarith))

/-- A sum over an interval around 0, split at 0. -/
lemma split_sum {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) (F : ℤ → ℝ) :
    ∑ z ∈ Finset.Ico a b, F z = (∑ i ∈ Finset.range b.toNat, F i)+∑ i ∈ Finset.range (-a).toNat, F (-((i+1:ℕ):ℤ)) := by
  rw [← Finset.Ico_union_Ico_eq_Ico ha hb,Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),add_comm]
  congr 1
  · refine Finset.sum_bij' (fun z _ => z.toNat) (fun i _ => (i:ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro z hz; rw [Finset.mem_Ico] at hz; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro z hz; rw [Finset.mem_Ico] at hz; omega
    · intro i _; omega
    · intro z hz; rw [Finset.mem_Ico] at hz; rw [Int.toNat_of_nonneg hz.1]
  · refine Finset.sum_bij' (fun z _ => (-z).toNat-1) (fun i _ => -((i+1:ℕ):ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro z hz; rw [Finset.mem_Ico] at hz; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro z hz; rw [Finset.mem_Ico] at hz; omega
    · intro i _; omega
    · intro z hz; rw [Finset.mem_Ico] at hz; congr 1; omega

lemma rn_one (a : ℤ) (x : ℤ → Bool) : (rn a (a+1) x : ZMod (2^q)) = rr q (zsh a x) := by
  have : Finset.Ico a (a+1) = {a} := by ext i; rw [Finset.mem_Ico,Finset.mem_singleton]; omega
  rw [rn,this,Finset.filter_singleton,rr,zsh_apply,zsh_apply,zero_add,add_comm 1 a]
  split_ifs <;> simp

/-- The signed number of runs between site 0 and the site z, modulo 2^q. -/
def sc (q : ℕ) (x : ℤ → Bool) (z : ℤ) : ZMod (2^q) := if 0 ≤ z then (rn 0 z x : ZMod (2^q)) else -(rn z 0 x)

lemma sc_zero : sc q x 0 = 0 := by rw [sc,ite_eq_left le_rfl,rn_self,Nat.cast_zero]

lemma sc_succ (z : ℤ) : sc q x (z+1) = sc q x z+rr q (zsh z x) := by
  rw [← rn_one]
  unfold sc
  by_cases h : 0 ≤ z
  · rw [ite_eq_left h,ite_eq_left (by omega),rn_add (a := 0) (b := z) (c := z+1) h (by omega),Nat.cast_add]
  · rw [ite_eq_right h,rn_add (a := z) (b := z+1) (c := 0) (by omega) (by omega)]
    by_cases k : 0 ≤ z+1
    · have : z+1 = 0 := by omega
      rw [ite_eq_left k,this,rn_self]; push_cast; ring
    · rw [ite_eq_right k]; push_cast; ring

/-- The phase from any site to the left of 0. -/
lemma pz_sc {a z : ℤ} (h : a ≤ 0) (k : a ≤ z) : pz q a x z = pz q a x 0+sc q x z := by
  unfold pz sc
  split_ifs with c
  · rw [rn_add h c,Nat.cast_add]
  · rw [rn_add (a := a) (b := z) (c := 0) k (by omega),Nat.cast_add]; ring

lemma St_iter (i : ℕ) : (St q)^[i] (x,0) = (zsh i x,sc q x i) := by
  induction i with
  | zero => rw [Function.iterate_zero,id,Nat.cast_zero,sc_zero,zsh_zero]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    refine Prod.ext ?_ ?_
    · change zsh 1 (zsh i x) = _
      rw [zsh_zsh]; exact congrArg (fun k => zsh k x) (by push_cast; ring)
    · change sc q x i+rr q (zsh i x) = _
      rw [← sc_succ]; push_cast; rfl

lemma St_symm_iter (i : ℕ) : (St q).symm^[i] (x,0) = (zsh (-(i:ℤ)) x,sc q x (-(i:ℤ))) := by
  induction i with
  | zero => rw [Function.iterate_zero,id,Nat.cast_zero,neg_zero,sc_zero,zsh_zero]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,MeasurableEquiv.symm_apply_eq]
    refine Prod.ext ?_ ?_
    · change _ = zsh 1 (zsh _ x)
      rw [zsh_zsh]; exact congrArg (fun k => zsh k x) (by push_cast; ring)
    · change _ = sc q x (-((i+1:ℕ):ℤ))+rr q (zsh (-((i+1:ℕ):ℤ)) x)
      rw [← sc_succ]; exact congrArg (sc q x) (by push_cast; ring)

/-- **The averages over the tiles**: for almost every x, the averages of a bounded function on the
skew product over the H-cell of x, started at (x,0), tend to the mean over the component of (x,0). -/
theorem tile_limit {m : ℕ} {h : m ≤ q} {g : (ℤ → Bool) → ZMod (2^q)} (k : Gd η) (mx : m = q ∨ ¬ Tf η (m+1))
    (mg : Measurable g) (e : ∀ᵐ x ∂η, red h (g x+rr q x-g (zsh 1 x)) = 0)
    {f : (ℤ → Bool) × ZMod (2^q) → ℝ} (mf : Measurable f) (bf : ∀ p, |f p| ≤ 1) :
    ∀ᵐ x ∂η, Tendsto (fun H => (∑ z ∈ Finset.Ico (tl H x) (th H x), f (zsh z x,sc q x z))/ln H x) atTop
      (𝓝 (∫ p, f p ∂Co η h g (-g x))) := by
  have := MX.prob k.1
  have A : ∀ κ, ∀ᵐ x ∂η, ∀ s : Ke h, (fun p =>
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f ((St q)^[i] p))/n) atTop (𝓝 (∫ p, f p ∂Co η h g κ)) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f ((St q).symm^[i+1] p))/n) atTop
        (𝓝 (∫ p, f p ∂Co η h g κ))) (x,g x+κ+s) := fun κ => by
    have := pCo (η := η) (h := h) (κ := κ) mg
    refine (Co_ae mg ?_).1 (two_sided (lemma_three k mx mg e) (.of_bound mf.aestronglyMeasurable 1 (.of_forall bf)))
    have m1 := measurableSet_tendsto (𝓝 (∫ p, f p ∂Co η h g κ)) (l := atTop)
      (f := fun (n : ℕ) p => (∑ i ∈ Finset.range n, f ((St q)^[i] p))/n) fun n =>
        (Finset.measurable_fun_sum _ fun i _ => mf.comp ((St q).measurable.iterate i)).div_const _
    have m2 := measurableSet_tendsto (𝓝 (∫ p, f p ∂Co η h g κ)) (l := atTop)
      (f := fun (n : ℕ) p => (∑ i ∈ Finset.range n, f ((St q).symm^[i+1] p))/n) fun n =>
        (Finset.measurable_fun_sum _ fun i _ => mf.comp ((St q).symm.measurable.iterate (i+1))).div_const _
    exact m1.inter m2
  filter_upwards [ae_all_iff.2 A,Sr.recede k.1,ae_Xs k.1] with x a ⟨r1,r2⟩ hx
  have b := a (-g x) 0
  rw [ZeroMemClass.coe_zero,add_zero,add_neg_cancel] at b
  refine (mix b.1 b.2 r2 r1).congr fun H => ?_
  obtain ⟨t0,t1⟩ := tl_nonpos_th_pos H hx
  have l : ln H x = ((th H x).toNat:ℝ)+((-tl H x).toNat:ℝ) := by
    unfold ln
    have : th H x-tl H x = ((th H x).toNat:ℤ)+((-tl H x).toNat:ℤ) := by omega
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  rw [l,split_sum t0 t1.le]
  congr 2
  · exact Finset.sum_congr rfl fun i _ => by rw [St_iter]
  · exact Finset.sum_congr rfl fun i _ => by rw [St_symm_iter]

#print axioms tile_limit
end Kol.Eb
