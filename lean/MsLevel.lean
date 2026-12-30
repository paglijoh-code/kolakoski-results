import MsOne
import TrStar

/-! structure/mean-square-gaps §8: every gap read on its own level. ν_a, the bound of Δ_h, and Proposition 7. -/
namespace Kol.Tr
open Finset Filter Topology Function
variable {a b h i j n w x y L₀ : ℕ} {u v c W : ℕ × ℕ}

lemma gp_eq (v : ℕ × ℕ) (a : ℕ) : gp v a = Gp v a := by
  unfold gp Gp
  by_cases s : Sp v
  · rw [ite_eq_left s]; exact (ite_eq_left (show mid (P v.1) (P v.2) < P v.2 from s)).symm
  · rw [ite_eq_right s]; exact (ite_eq_right (show ¬ mid (P v.1) (P v.2) < P v.2 from s)).symm

lemma nu_sq (a : ℕ) : nu a^2 = ⨆ j, nv a j := Real.sq_sqrt (Real.iSup_nonneg (nv_nonneg a))
lemma nv_nu (a j : ℕ) : nv a j ≤ nu a^2 := by rw [nu_sq]; exact le_ciSup (nv_bdd a) j
lemma nu_le (a : ℕ) : nu a ≤ 2 := by
  have : nu a^2 ≤ 4 := by rw [nu_sq]; exact ciSup_le (nv_le a)
  nlinarith [nu_nonneg a]

/-- ν_a ≤ γ̄_a. -/
theorem nu_gb (a : ℕ) : nu a^2 ≤ gb2 a := by
  rw [nu_sq]
  refine ciSup_le fun j => le_trans (le_of_eq ?_) (le_gb2 (j := j) (n := j+a+1) (by omega) le_rfl)
  unfold nv En wq q
  refine sum_congr rfl fun v _ => ?_
  rw [← gp_eq,show j+a+1-j = a+1 by omega,Nat.add_assoc]

lemma gp_root (a : ℕ) : gp root a ≤ nu a := by
  have e : nv a 0 = gp root a^2 := by
    have : row 0 = {root} := rfl
    rw [nv,this,sum_singleton,← gp_eq,q,Nat.zero_add]
    have := A_pos (a+1)
    change A (a+1)/A (a+1)*_ = _
    rw [div_self (by linarith),one_mul]
  have := nv_nu a 0
  rw [e] at this
  exact (pow_le_pow_iff_left₀ (gp_nonneg _ _) (nu_nonneg a) (by norm_num)).1 this

/-- The root: |M_{a+1} − M_a| ≤ ν_a. -/
lemma root_nu (a : ℕ) : |M (a+1)-M a| ≤ nu a := by
  rw [abs_sub_comm]; exact (kid_step root_pc root_kid a).trans (gp_root a)

/-! ### One split, exactly -/

/-- The conditional variance π(1−π)G². -/
noncomputable def vr (v : ℕ × ℕ) (a : ℕ) : ℝ := shr v a*(1-shr v a)*gp v a^2

lemma shr_01 (hv : Pc v) (a : ℕ) : 0 ≤ shr v a ∧ shr v a ≤ 1 := by
  unfold shr
  split_ifs with s
  · obtain ⟨l,r⟩ := sp_pc hv s
    have := L_pos l a
    have := L_pos r a
    exact ⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).2 (by linarith)⟩
  · exact ⟨zero_le_one,le_rfl⟩
lemma vr_nonneg (hv : Pc v) (a : ℕ) : 0 ≤ vr v a := by
  obtain ⟨s,t⟩ := shr_01 hv a
  exact mul_nonneg (mul_nonneg s (by linarith)) (sq_nonneg _)
lemma vr_le (v : ℕ × ℕ) (a : ℕ) : vr v a ≤ gp v a^2/4 := by
  unfold vr
  nlinarith [mul_nonneg (sq_nonneg (shr v a-1/2)) (sq_nonneg (gp v a))]

lemma one_mean (hv : Pc v) (a : ℕ) : ∑ c ∈ kids v, L a c*(F a c-F (a+1) v) = 0 := by
  have e : ∑ c ∈ kids v, L a c*(F a c-F (a+1) v) = ∑ c ∈ kids v, D a c-(∑ c ∈ kids v, L a c)*F (a+1) v := by
    rw [sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun c hc => by have := FL (kids_pc hv hc).1 a; linarith
  rw [e,D_kids hv,L_kids hv,← FL hv]; ring

lemma one_var (hv : Pc v) (a : ℕ) : ∑ c ∈ kids v, L a c*(F a c-F (a+1) v)^2 = L (a+1) v*vr v a := by
  by_cases s : Sp v
  · obtain ⟨l,r⟩ := sp_pc hv s
    have la := L_kids hv a
    have da := D_kids hv a
    rw [kids_sp hv s] at la da
    have xa := L_pos l a
    have ya := L_pos r a
    have fa : F (a+1) v = (L a (lc v)*F a (lc v)+L a (rc v)*F a (rc v))/(L a (lc v)+L a (rc v)) := by
      rw [F,← da,← la,← FL l,← FL r]; ring_nf
    have g2 : gp v a^2 = (F a (lc v)-F a (rc v))^2 := by rw [gp,ite_eq_left s,sq_abs]
    rw [kids_sp hv s,vr,g2,shr,ite_eq_left s,fa,← la]
    generalize L a (lc v) = x at *
    generalize L a (rc v) = y at *
    have : x+y ≠ 0 := by linarith
    field_simp; ring
  · have la := L_kids hv a
    have da := D_kids hv a
    rw [kids_ns s] at la da
    have fa : F a (P v.1,P v.2) = F (a+1) v := by rw [F,F,la,da]
    rw [kids_ns s,fa,vr,gp,ite_eq_right s]; ring

/-- E π(1−π)G(V_j, a)² on the level on which the gap is read. -/
noncomputable def sv (a j : ℕ) : ℝ := ∑ v ∈ row j, q j (a+1) v*vr v a
lemma sv_nonneg (a j : ℕ) : 0 ≤ sv a j :=
  sum_nonneg fun _ hv => mul_nonneg (q_nonneg _ hv) (vr_nonneg (row_pc hv) a)
lemma sv_le (a j : ℕ) : sv a j ≤ nv a j/4 := by
  unfold sv nv
  rw [sum_div]
  refine sum_le_sum fun v hv => ?_
  have := mul_le_mul_of_nonneg_left (vr_le v a) (q_nonneg (a+1) hv)
  rw [← gp_eq]; linarith

/-- E ξ² for ξ = F_a(V_{j+h}) − F_{a+h}(V_j) under Q_{j+h+a}. -/
noncomputable def xi2 (a h j : ℕ) : ℝ :=
  (∑ u ∈ row j, ∑ w ∈ desc h u, L a w*(F a w-F (a+h) u)^2)/A (j+h+a)

lemma var_step (hu : Pc u) (a h : ℕ) : ∑ w ∈ desc (h+1) u, L a w*(F a w-F (a+(h+1)) u)^2 =
    ∑ w ∈ desc h u, L (a+1) w*(F (a+1) w-F (a+1+h) u)^2+∑ v ∈ desc h u, L (a+1) v*vr v a := by
  have e : desc (h+1) u = (desc h u).biUnion kids := rfl
  rw [e,sum_biUnion (kids_disjoint hu h),← sum_add_distrib,show a+(h+1) = a+1+h by omega]
  refine sum_congr rfl fun v hv => ?_
  have pv := (desc_pc hu hv).1
  rw [← one_var pv a]
  have m := one_mean pv a
  have l := L_kids pv a
  generalize F (a+1+h) u = z
  have : ∀ c ∈ kids v, L a c*(F a c-z)^2 = L a c*(F a c-F (a+1) v)^2+
      2*(F (a+1) v-z)*(L a c*(F a c-F (a+1) v))+(F (a+1) v-z)^2*L a c := fun c _ => by ring
  rw [sum_congr rfl this,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,m,l]; ring

lemma xi2_step (a h j : ℕ) : xi2 a (h+1) j = sv a (j+h)+xi2 (a+1) h j := by
  unfold xi2 sv q
  rw [sum_congr rfl fun u hu => var_step (row_pc hu) a h,sum_add_distrib,add_div,add_comm,
    show j+(h+1)+a = j+h+(a+1) by omega]
  congr 1
  have dj : ((row j : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint (desc h) := desc_disjoint root_pc j h
  rw [row_add,sum_biUnion dj,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun v _ => by ring

/-- The increments are orthogonal, and each is read on its own level. -/
theorem xi2_eq (a h j : ℕ) : xi2 a h j = ∑ i ∈ range h, sv (a+i) (j+(h-1-i)) := by
  induction h generalizing a with
  | zero =>
    have : ∀ u ∈ row j, ∑ w ∈ desc 0 u, L a w*(F a w-F (a+0) u)^2 = 0 := fun u _ => by simp [desc]
    rw [xi2,sum_congr rfl this]; simp
  | succ h ih =>
    rw [xi2_step,ih,sum_range_succ',add_comm]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [show a+1+i = a+(i+1) by omega,show h+1-1-(i+1) = h-1-i by omega]

lemma ev_sq (h j : ℕ) : ev h j^2 ≤ xi2 h j 0 := by
  have e : xi2 h j 0 = ∑ v ∈ row j, q j h v*|F h v-M (j+h)|^2 := by
    have : row 0 = {root} := rfl
    rw [xi2,this,sum_singleton,sum_div,Nat.zero_add]
    refine sum_congr rfl fun v _ => ?_
    rw [sq_abs,q,Nat.add_comm h j,M]; ring
  have e' : ev h j = ∑ v ∈ row j, q j h v*|F h v-M (j+h)| := by
    rw [ev,sum_div]; exact sum_congr rfl fun v _ => by unfold q; ring
  have n := sum_nonneg fun v (hv : v ∈ row j) => mul_nonneg (q_nonneg h hv)
    (sq_nonneg (|F h v-M (j+h)|-ev h j))
  have : ∀ v ∈ row j, q j h v*(|F h v-M (j+h)|-ev h j)^2 = q j h v*|F h v-M (j+h)|^2-
      2*ev h j*(q j h v*|F h v-M (j+h)|)+ev h j^2*q j h v := fun v _ => by ring
  rw [sum_congr rfl this,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,q_sum,← e,← e'] at n
  linarith

/-- Second moments of F_h(V_j) − M_{j+h} from any bounds g_a of the conditional variances. -/
theorem second {g : ℕ → ℝ} (hg : ∀ a j, sv a j ≤ g a) (hs : Summable g) (h j : ℕ) :
    xi2 h j 0 ≤ ∑' a, g (a+h) := by
  have g0 : ∀ a, 0 ≤ g a := fun a => (sv_nonneg a 0).trans (hg a 0)
  rw [xi2_eq]
  refine (sum_le_sum fun i _ => hg _ _).trans ?_
  have := ((summable_nat_add_iff h).2 hs).sum_le_tsum (range j) fun i _ => g0 (i+h)
  exact (le_of_eq (sum_congr rfl fun i _ => by rw [Nat.add_comm])).trans this

theorem Dl_gen {g : ℕ → ℝ} (hg : ∀ a j, sv a j ≤ g a) (hs : Summable g) (h : ℕ) :
    Dl h ≤ √(∑' a, g (a+h)) :=
  ciSup_le fun j => Real.le_sqrt_of_sq_le ((ev_sq h j).trans (second hg hs h j))

/-- Γ_h = Σ_{a≥h} ν_a². -/
noncomputable def Gam (h : ℕ) : ℝ := ∑' a, nu (a+h)^2
lemma Gam_nonneg (h : ℕ) : 0 ≤ Gam h := tsum_nonneg fun _ => sq_nonneg _

lemma sv_nu (a j : ℕ) : sv a j ≤ nu a^2/4 := (sv_le a j).trans (by linarith [nv_nu a j])

/-- §8, "In terms of gaps": Δ_h ≤ ½(Σ_{a≥h}ν_a²)^{1/2}. -/
theorem Dl_nu (hs : Summable fun a => nu a^2) (h : ℕ) : Dl h ≤ √(Gam h)/2 := by
  have := Dl_gen sv_nu (hs.div_const 4) h
  rw [tsum_div_const] at this
  change Dl h ≤ √(Gam h/4) at this
  refine this.trans (le_of_eq ?_)
  rw [Real.sqrt_div (Gam_nonneg h),show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]

lemma nu_sq_sum (hs : Summable nu) : Summable fun a => nu a^2 :=
  (hs.mul_left 2).of_nonneg_of_le (fun a => sq_nonneg _) fun a => by nlinarith [nu_nonneg a,nu_le a]

lemma Gam_lim (hs : Summable fun a => nu a^2) : Tendsto Gam atTop (𝓝 0) :=
  (hs.tendsto_sum_tsum_nat.const_sub (∑' a, nu a^2)).congr' (by
    refine Eventually.of_forall fun h => ?_
    rw [Gam]; linarith [hs.sum_add_tsum_nat_add h]) |>.trans (by rw [sub_self])

/-- Theorem 8(a), first sentence: if Σν_a < ∞, then 2 has a density in K. -/
theorem nu_mean (hs : Summable nu) : ∃ m, Tendsto M atTop (𝓝 m) ∧ Mean m := by
  have cs : CauchySeq M := cauchySeq_of_dist_le_of_summable nu
    (fun a => by rw [dist_comm,Real.dist_eq]; exact root_nu a) hs
  obtain ⟨m,hm⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨m,hm,mean_of ?_ hm⟩
  have t := ((Real.continuous_sqrt.tendsto _).comp (Gam_lim (nu_sq_sum hs))).div_const 2
  rw [Real.sqrt_zero,zero_div] at t
  exact squeeze_zero Dl_nonneg (Dl_nu (nu_sq_sum hs)) t

/-! ### Powers -/

/-- A weighted sum of the squares bounds the tails, with a factor that tends to 0. -/
lemma Gam_weight {r : ℝ} (r0 : 0 ≤ r) (hs : Summable fun a : ℕ => (1+(a:ℝ))^r*nu a^2) (h : ℕ) :
    (1+(h:ℝ))^r*Gam h ≤ ∑' a : ℕ, (1+((a+h:ℕ):ℝ))^r*nu (a+h)^2 := by
  have one : ∀ a : ℕ, 1 ≤ (1+(a:ℝ))^r := fun a =>
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]) r0
  have s2 : Summable fun a => nu a^2 := hs.of_nonneg_of_le (fun a => sq_nonneg _) fun a =>
    le_mul_of_one_le_left (sq_nonneg _) (one a)
  rw [Gam,← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    (((summable_nat_add_iff h).2 s2).mul_left _) ((summable_nat_add_iff h).2 hs)
  refine Real.rpow_le_rpow (by positivity) ?_ r0
  push_cast; linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]

lemma Gam_small {r : ℝ} (r0 : 0 ≤ r) (hs : Summable fun a : ℕ => (1+(a:ℝ))^r*nu a^2) :
    Tendsto (fun h : ℕ => (1+(h:ℝ))^r*Gam h) atTop (𝓝 0) :=
  squeeze_zero (fun h => mul_nonneg (by positivity) (Gam_nonneg h)) (Gam_weight r0 hs)
    (tendsto_sum_nat_add fun a : ℕ => (1+(a:ℝ))^r*nu a^2)

/-- Under (D′), Γ_k = o(k^{−3/2}). -/
theorem DD.gam (hD : DD) : Tendsto (fun h : ℕ => (1+(h:ℝ))^(3/2:ℝ)*Gam h) atTop (𝓝 0) :=
  Gam_small (by norm_num) (hD.of_nonneg_of_le (fun a => by positivity) fun a =>
    mul_le_mul_of_nonneg_left (nu_gb a) (wt_pos a).le)

/-- (D′) implies Σν_a < ∞. -/
theorem DD.nu (hD : DD) : Summable nu :=
  (sqrt_summable hD).of_nonneg_of_le nu_nonneg fun a => Real.le_sqrt_of_sq_le (nu_gb a)

lemma pow_sum {p r C : ℝ} (pr : r+1 < p) (h : ∀ a : ℕ, nu a^2 ≤ C*(1+(a:ℝ))^(-p)) :
    Summable fun a : ℕ => (1+(a:ℝ))^r*nu a^2 := by
  have s : Summable fun a : ℕ => C*(1+(a:ℝ))^(-(p-r)) := by
    refine Summable.mul_left C ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -(p-r) < -1 by linarith))
    refine this.congr fun a => ?_
    push_cast; rw [add_comm]
  refine s.of_nonneg_of_le (fun a => by positivity) fun a => ?_
  have q : (0:ℝ) < 1+a := by positivity
  refine (mul_le_mul_of_nonneg_left (h a) (by positivity)).trans (le_of_eq ?_)
  rw [mul_left_comm,← Real.rpow_add q]; congr 2; ring

/-- §8: ν_a² = O(a^{−p}) with p > 3 gives ΣΔ_h < ∞. -/
theorem Dl_pow {p C : ℝ} (hp : 3 < p) (h : ∀ a : ℕ, nu a^2 ≤ C*(1+(a:ℝ))^(-p)) : Summable Dl := by
  set r := (p+1)/2 with hr
  have r2 : 2 < r := by linarith
  have hs := pow_sum (r := r) (by linarith) h
  have s2 : Summable fun a => nu a^2 := hs.of_nonneg_of_le (fun a => sq_nonneg _) fun a =>
    le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_rpow (by linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]) (by linarith))
  obtain ⟨B,hB⟩ := (Gam_small (by linarith) hs).bddAbove_range
  have s : Summable fun a : ℕ => √B/2*(1+(a:ℝ))^(-(r/2)) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -(r/2) < -1 by linarith))
    refine this.congr fun a => ?_
    push_cast; rw [add_comm]
  refine s.of_nonneg_of_le Dl_nonneg fun a => (Dl_nu s2 a).trans ?_
  have q : (0:ℝ) < 1+a := by positivity
  have b := hB ⟨a,rfl⟩
  dsimp only at b
  have g : Gam a ≤ B*(1+(a:ℝ))^(-r) := by
    rw [Real.rpow_neg q.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]; linarith
  have B0 : 0 ≤ B := (mul_nonneg (by positivity) (Gam_nonneg a)).trans b
  have := Real.sqrt_le_sqrt g
  rw [Real.sqrt_mul B0,Real.sqrt_eq_rpow ((1+(a:ℝ))^(-r)),← Real.rpow_mul q.le,
    show -r*(1/2) = -(r/2) by ring] at this
  linarith

/-- §8: ν_a² = O(a^{−p}) with p > 2 gives Σν_a < ∞, so 2 has a density. -/
theorem nu_pow {p C : ℝ} (hp : 2 < p) (h : ∀ a : ℕ, nu a^2 ≤ C*(1+(a:ℝ))^(-p)) : Summable nu := by
  have s : Summable fun a : ℕ => √C*(1+(a:ℝ))^(-(p/2)) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -(p/2) < -1 by linarith))
    refine this.congr fun a => ?_
    push_cast; rw [add_comm]
  refine s.of_nonneg_of_le nu_nonneg fun a => ?_
  have q : (0:ℝ) < 1+a := by positivity
  have C0 : 0 ≤ C := by
    have := (sq_nonneg _).trans (h 0)
    simpa using this
  have := Real.sqrt_le_sqrt (h a)
  rwa [Real.sqrt_sq (nu_nonneg a),Real.sqrt_mul C0,Real.sqrt_eq_rpow ((1+(a:ℝ))^(-p)),
    ← Real.rpow_mul q.le,show -p*(1/2) = -(p/2) by ring] at this

/-! ### Proposition 7 -/

lemma decay {f : ℕ → ℝ} (f0 : ∀ a, 0 ≤ f a) {θ q C : ℝ} (t1 : θ < 1) (q0 : 0 ≤ q) (q1 : q < 1)
    (C0 : 0 ≤ C) (a₀ : ℕ)
    (hf : ∀ a ≥ a₀, ∀ m, (∀ i < L₀, f (a+i) ≤ m) → f (a+L₀) ≤ θ*m+C*q^a) :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ r < 1 ∧ ∀ a, f a ≤ B*r^a := by
  obtain ⟨r,r1,rq,rt⟩ : ∃ r : ℝ, r < 1 ∧ q < r ∧ θ < r^L₀ := by
    have t : Tendsto (fun r : ℝ => r^L₀) (𝓝[<] 1) (𝓝 1) := by
      have := ((continuous_pow L₀).tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      rwa [one_pow] at this
    obtain ⟨r,h1,h2,h3⟩ := ((t.eventually_const_lt t1).and ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds q1)).and self_mem_nhdsWithin)).exists
    exact ⟨r,h3,h2,h1⟩
  have r0 : 0 < r := q0.trans_lt rq
  have k0 : 0 < r^L₀-θ := by linarith
  have s0 : ∀ i ∈ range (a₀+L₀), 0 ≤ f i/r^i := fun i _ => div_nonneg (f0 i) (by positivity)
  set B := C/(r^L₀-θ)+∑ i ∈ range (a₀+L₀), f i/r^i with hB
  have B1 : C ≤ B*(r^L₀-θ) := by
    rw [← div_le_iff₀ k0,hB]; linarith [sum_nonneg s0]
  have B0 : 0 ≤ B := add_nonneg (div_nonneg C0 k0.le) (sum_nonneg s0)
  refine ⟨B,r,B0,r0,r1,fun a => ?_⟩
  induction a using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n (a₀+L₀) with l | l
    · rw [← div_le_iff₀ (by positivity),hB]
      have := single_le_sum s0 (mem_range.2 l)
      linarith [div_nonneg C0 k0.le]
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show L₀ ≤ n by omega)
      refine (hf a (by omega) (B*r^a) fun i hi => (ih (a+i) (by omega)).trans ?_).trans ?_
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r0.le r1.le (by omega)) B0
      · have p1 : q^a ≤ r^a := pow_le_pow_left₀ q0 rq.le a
        have p2 : 0 < r^a := by positivity
        have := mul_le_mul_of_nonneg_left p1 C0
        have := mul_le_mul_of_nonneg_right B1 p2.le
        rw [pow_add]; linarith

lemma exp_tail {g : ℕ → ℝ} (g0 : ∀ a, 0 ≤ g a) {B r : ℝ} (B0 : 0 ≤ B) (r0 : 0 < r) (r1 : r < 1)
    (h : ∀ a, g a ≤ B*r^a) : Summable g ∧ Summable fun h => √(∑' a, g (a+h)) := by
  have s := (summable_geometric_of_lt_one r0.le r1).mul_left B
  have sg := s.of_nonneg_of_le g0 h
  refine ⟨sg,?_⟩
  have q1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  refine ((summable_geometric_of_lt_one (Real.sqrt_nonneg r) q1).mul_left √(B*(1-r)⁻¹)).of_nonneg_of_le
    (fun _ => Real.sqrt_nonneg _) fun k => ?_
  have : ∑' a, g (a+k) ≤ B*(1-r)⁻¹*r^k := by
    refine (((summable_nat_add_iff k).2 sg).tsum_le_tsum (fun a => h (a+k))
      ((summable_nat_add_iff k).2 s)).trans (le_of_eq ?_)
    rw [tsum_mul_left]
    simp_rw [pow_add]
    rw [tsum_mul_right,tsum_geometric_of_lt_one r0.le r1]; ring
  have w := Real.sqrt_le_sqrt this
  have n1 : 0 ≤ (1-r)⁻¹ := inv_nonneg.2 (by linarith)
  rwa [Real.sqrt_mul (mul_nonneg B0 n1),show √(r^k) = √r^k by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),← mul_pow,Real.mul_self_sqrt r0.le]] at w

/-- (8.1). The left side is read on the level R = j+a+L+1, and `xi2 a (L+1) j` is E_{Q_R} ξ². -/
def EightOne (L₀ : ℕ) (τ C q : ℝ) (a₀ : ℕ) : Prop :=
  ∀ j, ∀ a ≥ a₀, nv (a+L₀) j ≤ τ*xi2 a (L₀+1) j+C*q^a

/-- **Proposition 7.** -/
theorem seven_ms (hl : 1 ≤ L₀) {τ C q : ℝ} {a₀ : ℕ} (t0 : 0 ≤ τ) (t1 : τ < 4/(L₀+1)) (C0 : 0 ≤ C)
    (q0 : 0 ≤ q) (q1 : q < 1) (h : EightOne L₀ τ C q a₀) :
    (∃ B r : ℝ, 0 < r ∧ r < 1 ∧ ∀ a, nu a^2 ≤ B*r^a) ∧ Summable Dl := by
  have l1 : (1:ℝ) ≤ L₀ := by exact_mod_cast hl
  rw [lt_div_iff₀ (by linarith)] at t1
  have t4 : 0 < 4-τ := by nlinarith
  obtain ⟨B,r,B0,r0,r1,k⟩ := decay (f := fun a => nu a^2) (fun _ => sq_nonneg _) (θ := τ*L₀/(4-τ)) (q := q)
    (C := 4*C/(4-τ)) (by rw [div_lt_one t4]; linarith) q0 q1 (by positivity) a₀ fun a ha m hm => by
      rw [nu_sq]
      refine ciSup_le fun j => ?_
      have e := h j a ha
      rw [xi2_eq,sum_range_succ,show L₀+1-1-L₀ = 0 by omega,Nat.add_zero j] at e
      have s1 := sv_le (a+L₀) j
      have s2 : ∑ i ∈ range L₀, sv (a+i) (j+(L₀+1-1-i)) ≤ L₀*(m/4) := by
        refine (sum_le_card_nsmul _ _ (m/4) fun i hi => ?_).trans (by rw [card_range,nsmul_eq_mul])
        have := hm i (mem_range.1 hi)
        linarith [sv_nu (a+i) (j+(L₀+1-1-i))]
      have := mul_le_mul_of_nonneg_left (add_le_add s2 s1) t0
      have : nv (a+L₀) j*(4-τ) ≤ τ*L₀*m+4*C*q^a := by linarith
      rw [← le_div_iff₀ t4] at this
      refine this.trans (le_of_eq ?_); ring
  refine ⟨⟨B,r,r0,r1,k⟩,?_⟩
  have := exp_tail (g := fun a => nu a^2/4) (fun a => by positivity) (B := B/4) (by positivity) r0 r1
    fun a => by linarith [k a]
  exact this.2.of_nonneg_of_le Dl_nonneg (Dl_gen sv_nu this.1)

/-- The converse: exponential decay of ν_a gives (8.1) with τ = 0. -/
theorem seven_conv {B r : ℝ} (h : ∀ a, nu a^2 ≤ B*r^a) (L₀ : ℕ) : EightOne L₀ 0 (B*r^L₀) r 0 := fun j a _ => by
  have := (nv_nu (a+L₀) j).trans (h (a+L₀))
  rw [pow_add] at this; linarith

/-- The variant after Proposition 7, with π(1−π)G² in place of G² and τ < 1/(L+1). -/
theorem seven_var (hl : 1 ≤ L₀) {τ C q : ℝ} {a₀ : ℕ} (t0 : 0 ≤ τ) (t1 : τ < 1/(L₀+1)) (C0 : 0 ≤ C)
    (q0 : 0 ≤ q) (q1 : q < 1) (h : ∀ j, ∀ a ≥ a₀, sv (a+L₀) j ≤ τ*xi2 a (L₀+1) j+C*q^a) :
    (∃ B r : ℝ, 0 < r ∧ r < 1 ∧ ∀ a j, sv a j ≤ B*r^a) ∧ Summable Dl := by
  have l1 : (1:ℝ) ≤ L₀ := by exact_mod_cast hl
  rw [lt_div_iff₀ (by linarith)] at t1
  have t4 : 0 < 1-τ := by nlinarith
  have bd (a : ℕ) : BddAbove (Set.range (sv a)) := ⟨nu a^2/4,by rintro _ ⟨j,rfl⟩; exact sv_nu a j⟩
  obtain ⟨B,r,B0,r0,r1,k⟩ := decay (f := fun a => ⨆ j, sv a j) (fun a => Real.iSup_nonneg (sv_nonneg a))
    (θ := τ*L₀/(1-τ)) (q := q)
    (C := C/(1-τ)) (by rw [div_lt_one t4]; linarith) q0 q1 (by positivity) a₀ fun a ha m hm => by
      refine ciSup_le fun j => ?_
      have e := h j a ha
      rw [xi2_eq,sum_range_succ,show L₀+1-1-L₀ = 0 by omega,Nat.add_zero j] at e
      have s2 : ∑ i ∈ range L₀, sv (a+i) (j+(L₀+1-1-i)) ≤ L₀*m := by
        refine (sum_le_card_nsmul _ _ m fun i hi => ?_).trans (by rw [card_range,nsmul_eq_mul])
        exact (le_ciSup (bd _) _).trans (hm i (mem_range.1 hi))
      have := mul_le_mul_of_nonneg_left s2 t0
      have : sv (a+L₀) j*(1-τ) ≤ τ*L₀*m+C*q^a := by linarith
      rw [← le_div_iff₀ t4] at this
      refine this.trans (le_of_eq ?_); ring
  have k' : ∀ a j, sv a j ≤ B*r^a := fun a j => (le_ciSup (bd a) j).trans (k a)
  refine ⟨⟨B,r,r0,r1,k'⟩,?_⟩
  have := exp_tail (g := fun a => B*r^a) (fun a => by positivity) B0 r0 r1 fun a => le_rfl
  exact this.2.of_nonneg_of_le Dl_nonneg (Dl_gen k' this.1)

end Kol.Tr
