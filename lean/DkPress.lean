import DkTree
import DkGamma

/-! dekking-law, proof of Theorem B: the pressure, its slopes, and the growth of moments of the tile length. -/
namespace Kol.Dk
open Kol.CX Kol.TT Kol.TZ Kol.FG Kol.FL Kol.DZ.Ray MeasureTheory Filter Topology
variable {t s : ℝ} {k n : ℕ}

/-- A word with three letters to spare on both sides in a smooth word. -/
def Pad (u : List Bool) : Prop := ∃ A B, DB.Smooth (A ++ u ++ B) ∧ 3 ≤ A.length ∧ 3 ≤ B.length
lemma Pad.smooth {u : List Bool} (h : Pad u) : DB.Smooth u := by
  obtain ⟨A,B,h,-,-⟩ := h; exact DB.smooth_infix ⟨A,B,rfl⟩ h
lemma Pad.step {u : List Bool} (h : Pad u) (e : Bool) : Pad (Pd e u) := by
  obtain ⟨A,B,h,a,b⟩ := h
  obtain ⟨r1,r2,a1,b1,-,sm⟩ := pad_step h a b e
  exact ⟨r1,r2,sm,a1,b1⟩
lemma pad_rt (a : Option Bool) : Pad (rt a) := by
  obtain ⟨s,A,B,-,hA,hB,e⟩ := seeds a
  exact ⟨A,B,e ▸ Kol.DZ.smooth_W true s,hA,hB⟩
lemma Pad.path {u : List Bool} (h : Pad u) : ∀ p, Pad (Jt u p)
  | [] => h
  | e :: p => (h.path p).step e

/-- y = |u|+4. -/
noncomputable def yy (u : List Bool) : ℝ := (u.length:ℝ)+4
lemma yy_ge (u : List Bool) : 4 ≤ yy u := by unfold yy; linarith [Nat.cast_nonneg (α := ℝ) u.length]
lemma yy_pos (u : List Bool) : 0 < yy u := by linarith [yy_ge u]
lemma yy_step {u : List Bool} (h : Pad u) (e : Bool) : 4/3*yy u ≤ yy (Pd e u) ∧ yy (Pd e u) ≤ 2*yy u := by
  have a := count_ge h.smooth
  have b : u.count true ≤ u.length := List.count_le_length
  have a : (u.length:ℝ) ≤ 3*u.count true+2 := by exact_mod_cast a
  have b : (u.count true:ℝ) ≤ u.length := by exact_mod_cast b
  rw [yy,yy,length_Pd,valsum_eq]; push_cast
  constructor <;> linarith
lemma yy_path {u : List Bool} (h : Pad u) : ∀ p : List Bool,
    (4/3)^p.length*yy u ≤ yy (Jt u p) ∧ yy (Jt u p) ≤ 2^p.length*yy u
  | [] => by simp [Jt]
  | e :: p => by
    have i := yy_path h p
    have j := yy_step (h.path p) e
    rw [Jt,List.length_cons,pow_succ,pow_succ]
    constructor <;> linarith [i.1,i.2,j.1,j.2]
lemma YY_eq (a : Option Bool) (k : ℕ) (t : ℝ) : YY a k t = Sw k fun p => yy (Jt (rt a) p)^t := rfl

lemma YY_up {d : ℝ} (hd : 0 ≤ d) (a : Option Bool) (k : ℕ) : YY a k (t+d) ≤ (2^k*yy (rt a))^d*YY a k t := by
  rw [YY_eq,YY_eq,← Sw_mul]
  refine Sw_mono k fun p hp => ?_
  rw [Real.rpow_add (yy_pos _),mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (yy_pos _).le ?_ hd) (Real.rpow_nonneg (yy_pos _).le _)
  have := (yy_path (pad_rt a) p).2
  rwa [hp] at this
lemma YY_down {d : ℝ} (hd : 0 ≤ d) (a : Option Bool) (k : ℕ) : ((4/3)^k*yy (rt a))^d*YY a k t ≤ YY a k (t+d) := by
  rw [YY_eq,YY_eq,← Sw_mul]
  refine Sw_mono k fun p hp => ?_
  rw [Real.rpow_add (yy_pos _),mul_comm (yy _^t)]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by have := yy_pos (rt a); positivity) ?_ hd) (Real.rpow_nonneg (yy_pos _).le _)
  have := (yy_path (pad_rt a) p).1
  rwa [hp] at this

/-- The growth rate F(t) of the power sums. -/
noncomputable def FF (t : ℝ) : ℝ := sInf ((fun n : ℕ => Real.log (MM n t)/n) '' Set.Ici 1)
lemma sub_MM (ht : 1 ≤ t) : Subadditive fun n => Real.log (MM n t) := fun n m => by
  have t0 : 0 ≤ t := by linarith
  rw [← Real.log_mul (MM_pos t0 n).ne' (MM_pos t0 m).ne']
  exact Real.log_le_log (MM_pos t0 _) (MM_mul ht n m)
lemma bdd_MM (ht : 1 ≤ t) : BddBelow (Set.range fun n : ℕ => Real.log (MM n t)/n) :=
  ⟨0,by rintro _ ⟨n,rfl⟩; exact div_nonneg (Real.log_nonneg (MM_ge (by linarith) n)) (Nat.cast_nonneg _)⟩
lemma FF_eq (ht : 1 ≤ t) : (sub_MM ht).lim = FF t := by rw [Subadditive.lim]; rfl
theorem tendsto_FF (ht : 1 ≤ t) : Tendsto (fun n : ℕ => Real.log (MM n t)/n) atTop (𝓝 (FF t)) :=
  FF_eq ht ▸ (sub_MM ht).tendsto_lim (bdd_MM ht)
lemma FF_le (ht : 1 ≤ t) (n : ℕ) : Real.exp (n*FF t) ≤ MM n t := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simpa using MM_ge (by linarith) 0
  have p : (0:ℝ) < n := by exact_mod_cast h
  have := (sub_MM ht).lim_le_div (bdd_MM ht) h.ne'
  rw [FF_eq ht,le_div_iff₀ p] at this
  rw [← Real.le_log_iff_exp_le (MM_pos (by linarith) n)]; linarith

/-- Anything within constant factors of M_k has the same rate. -/
lemma rate_of {u : ℕ → ℝ} {c C : ℝ} (ht : 1 ≤ t) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ k, c*MM k t ≤ u k ∧ u k ≤ C*MM k t) : Tendsto (fun k : ℕ => Real.log (u k)/k) atTop (𝓝 (FF t)) := by
  have z (x : ℝ) : Tendsto (fun k : ℕ => (x+Real.log (MM k t))/k) atTop (𝓝 (FF t)) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat x).add (tendsto_FF ht)
    simpa only [← add_div,zero_add] using this
  have p k := MM_pos (t := t) (by linarith) k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (z (Real.log c)) (z (Real.log C)) (fun k => ?_) fun k => ?_
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Real.log_mul hc.ne' (p k).ne']; exact Real.log_le_log (mul_pos hc (p k)) (h k).1
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Real.log_mul hC.ne' (p k).ne']; exact Real.log_le_log ((mul_pos hc (p k)).trans_le (h k).1) (h k).2

/-- **Step 1**: the trees grow at the rate F. -/
theorem YY_rate (ht : 1 ≤ t) : Tendsto (fun k : ℕ => Real.log (YY (some true) k t)/k) atTop (𝓝 (FF t)) :=
  rate_of (c := 1) (C := (2*2^t)^4) ht one_pos (by positivity) fun k =>
    ⟨by rw [one_mul]; exact YY_ge (by linarith) k,YY_le (by linarith) _ k⟩

/-- **Step 2**: the slopes of F lie in [log(4/3), log 2]. -/
theorem slopes {d : ℝ} (ht : 1 ≤ t) (hd : 0 ≤ d) :
    FF t+d*Real.log (4/3) ≤ FF (t+d) ∧ FF (t+d) ≤ FF t+d*Real.log 2 := by
  have y0 := yy_pos (rt (some true))
  have P (x : ℝ) (hx : 0 < x) : Tendsto (fun k : ℕ => (d*Real.log (x^k*yy (rt (some true)))+Real.log (YY (some true) k t))/k)
      atTop (𝓝 (FF t+d*Real.log x)) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (d*Real.log (yy (rt (some true))))).add (YY_rate ht)).add_const (d*Real.log x)
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [Real.log_mul (pow_pos hx _).ne' y0.ne',Real.log_pow]; field_simp; ring
  have p k (t : ℝ) (ht : 1 ≤ t) : 0 < YY (some true) k t := (MM_pos (by linarith) k).trans_le (YY_ge (by linarith) k)
  constructor
  · refine le_of_tendsto_of_tendsto' (P (4/3) (by norm_num)) (YY_rate (by linarith : 1 ≤ t+d)) fun k => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Real.log_rpow (by positivity),← Real.log_mul (by positivity) (p k t ht).ne']
    exact Real.log_le_log (mul_pos (by positivity) (p k t ht)) (YY_down hd _ k)
  · refine le_of_tendsto_of_tendsto' (YY_rate (by linarith : 1 ≤ t+d)) (P 2 (by norm_num)) fun k => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Real.log_rpow (by positivity),← Real.log_mul (by positivity) (p k t ht).ne']
    exact Real.log_le_log (p k _ (by linarith)) (YY_up hd _ k)

/-- (5.4): the moments of the tile length are power sums over the types. -/
theorem moments (hs : 0 ≤ s) (k : ℕ) :
    1/2*MM k (1+s) ≤ 3^k*∫ x, ln k x^s ∂nu ∧ 3^k*∫ x, ln k x^s ∂nu ≤ 1*MM k (1+s) := by
  have e : ∫ x, ln k x^s ∂nu = ∫ x, (Lty (kz k x):ℝ)^s ∂nu :=
    integral_congr_ae (by filter_upwards [ae_Xs nu_mem] with x hx; rw [ln_eq k hx])
  have q : 3^k*∫ x, ln k x^s ∂nu = 1/2*(MM k (1+s)+Sw k fun p => ((W false p).length:ℝ)^(1+s)) := by
    rw [e,integral_kz k fun w => (Lty w:ℝ)^s]
    have : ∀ w ∈ KS k, nu.real {x | kz k x = w}*(Lty w:ℝ)^s = 1/(2*3^k)*(Lty w:ℝ)^(1+s) := fun w hw => by
      have p : (0:ℝ) < Lty w := by
        exact_mod_cast Lty_pos w (by rintro rfl; simp [mem_KS] at hw)
      rw [nu_kz hw,HH,Real.rpow_add p,Real.rpow_one]; ring
    rw [Finset.sum_congr rfl this,← Finset.mul_sum,sum_KS_cons]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_add_distrib,← Sw_ofFn k fun p => (Lty (true :: p):ℝ)^(1+s),
      ← Sw_ofFn k fun p => (Lty (false :: p):ℝ)^(1+s)]
    change 3^k*(1/(2*3^k)*(MM k (1+s)+Sw k fun p => ((W false p).length:ℝ)^(1+s))) = _
    field_simp
  have a : 0 ≤ Sw k fun p => ((W false p).length:ℝ)^(1+s) := Sw_nonneg (fun _ => by positivity) k
  have b : (Sw k fun p => ((W false p).length:ℝ)^(1+s)) ≤ MM k (1+s) :=
    Sw_mono k fun p _ => pow_mono (by linarith) (W_false_le p)
  rw [q]; constructor <;> linarith

/-- Λ(s). -/
noncomputable def Lam (s : ℝ) : ℝ := FF (1+s)-Real.log 3

/-- **Theorem B, the limit**: Λ(s) = lim (1/k) log E[L_k^s] exists for s ≥ 0. -/
theorem Lam_lim (hs : 0 ≤ s) : Tendsto (fun k : ℕ => Real.log (∫ x, ln k x^s ∂nu)/k) atTop (𝓝 (Lam s)) := by
  have h := (rate_of (t := 1+s) (c := 1/2) (C := 1) (by linarith) (by norm_num) one_pos (moments hs)).sub_const (Real.log 3)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have p : 0 < 3^k*∫ x, ln k x^s ∂nu := lt_of_lt_of_le (mul_pos (by norm_num) (MM_pos (by linarith) k)) (moments hs k).1
  have p := pos_of_mul_pos_right p (by positivity)
  rw [Real.log_mul (by positivity) p.ne',Real.log_pow]; field_simp; ring

lemma Lam_zero : Lam 0 = 0 := by
  refine tendsto_nhds_unique (Lam_lim le_rfl) ?_
  simp

lemma Lam_slopes {d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    Lam s+d*Real.log (4/3) ≤ Lam (s+d) ∧ Lam (s+d) ≤ Lam s+d*Real.log 2 := by
  have := slopes (t := 1+s) (by linarith) hd
  unfold Lam; rw [← add_assoc]; constructor <;> linarith [this.1,this.2]

lemma Lam_strict : StrictMonoOn Lam (Set.Ici 0) := fun a ha b _ h => by
  have := (Lam_slopes ha (sub_pos.2 h).le).1
  rw [add_sub_cancel] at this
  have p : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  nlinarith [mul_pos (sub_pos.2 h) p]
lemma Lam_cont : ContinuousOn Lam (Set.Ici 0) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨Real.log 2,l2.le⟩) fun a ha b hb => ?_).continuousOn
  change |Lam a-Lam b| ≤ Real.log 2*|a-b|
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm,abs_sub_comm a]; exact this b hb a ha (le_of_not_ge h)
  have := Lam_slopes hb (sub_nonneg.2 h)
  rw [add_sub_cancel] at this
  have q := mul_nonneg (sub_nonneg.2 h) l3.le
  rw [abs_of_nonneg (sub_nonneg.2 h),abs_of_nonneg (by linarith [this.1])]; linarith [this.2]

/-- **Theorem B, the exponent**: Λ(s) = c has exactly one solution s ≥ 0 for each c ≥ 0; it is positive if c is. -/
theorem solve {c : ℝ} (hc : 0 < c) : ∃! s, 0 < s ∧ Lam s = c := by
  have l3 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have T : 0 ≤ c/Real.log (4/3) := (div_pos hc l3).le
  have top := (Lam_slopes le_rfl T).1
  rw [zero_add,Lam_zero,div_mul_cancel₀ _ l3.ne',zero_add] at top
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc T (Lam_cont.mono fun x hx => hx.1)
    (show c ∈ Set.Icc (Lam 0) (Lam (c/Real.log (4/3))) from ⟨by rw [Lam_zero]; exact hc.le,top⟩)
  have p : 0 < s := lt_of_le_of_ne hs.1 fun h => by rw [← h,Lam_zero] at e; exact hc.ne e
  exact ⟨s,⟨p,e⟩,fun u hu => Lam_strict.injOn hu.1.le p.le (hu.2.trans e.symm)⟩

end Kol.Dk
#print axioms Kol.Dk.Lam_lim
#print axioms Kol.Dk.solve
#print axioms Kol.Dk.slopes
