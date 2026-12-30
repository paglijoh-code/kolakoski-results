import MtTree

/-!
# structure/matched-counts, §2: the pressure on [0,∞), Lemma 1, Lemma 2(d)
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open Kol.Dk (Sw Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_end Sw_one Sw_bool Sw_Bf
  Sw_app MM MM_pos MM_ge MM_mul FF tendsto_FF FF_le rt W_false_le one_le_W pow_mono)
open Kol.DZ.Ray (Wf_app)
variable {t s : ℝ}

/-! ### Sums over words -/

lemma Sw_ap (f : List Bool → ℝ) : ∀ (n : ℕ) (g : List Bool → Bool), Sw n (fun v => f (ap g v)) = Sw n f
  | 0, g => rfl
  | n+1, g => by
    rw [Sw_bool,Sw_bool]
    simp only [ap_cons]
    rw [Sw_ap (fun v => f ((true ^^ g [])::v)) n,Sw_ap (fun v => f ((false ^^ g [])::v)) n]
    cases g []
    · rfl
    · exact add_comm _ _

lemma Sw_pos {f : List Bool → ℝ} (h : ∀ v, 0 < f v) : ∀ n, 0 < Sw n f := by
  intro n
  induction n generalizing f with
  | zero => exact h []
  | succ n ih => rw [Sw_bool]; exact add_pos (ih fun v => h _) (ih fun v => h _)

/-- Hölder's inequality for sums of exponentials. -/
theorem log_hold (n : ℕ) (p q : List Bool → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    Real.log (Sw n fun v => Real.exp (a*p v+b*q v)) ≤
      a*Real.log (Sw n fun v => Real.exp (p v))+b*Real.log (Sw n fun v => Real.exp (q v)) := by
  have hP := Sw_pos (fun v => Real.exp_pos (p v)) n
  have hQ := Sw_pos (fun v => Real.exp_pos (q v)) n
  set P := Sw n fun v => Real.exp (p v) with eP
  set Q := Sw n fun v => Real.exp (q v) with eQ
  have key : Sw n (fun v => Real.exp (a*p v+b*q v)) ≤ Real.exp (a*Real.log P+b*Real.log Q) := by
    have c (v : List Bool) : Real.exp (a*p v+b*q v) ≤
        Real.exp (a*Real.log P+b*Real.log Q)*(a/P)*Real.exp (p v)+
          Real.exp (a*Real.log P+b*Real.log Q)*(b/Q)*Real.exp (q v) := by
      have := convexOn_exp.2 (mem_univ (p v-Real.log P)) (mem_univ (q v-Real.log Q)) ha hb h
      simp only [smul_eq_mul] at this
      rw [Real.exp_sub,Real.exp_sub,Real.exp_log hP,Real.exp_log hQ] at this
      have e : a*p v+b*q v = (a*Real.log P+b*Real.log Q)+(a*(p v-Real.log P)+b*(q v-Real.log Q)) := by ring
      rw [e,Real.exp_add]
      refine (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans (le_of_eq (by ring))
    refine (Sw_mono n fun v _ => c v).trans ?_
    rw [Sw_add,Sw_mul,Sw_mul,← eP,← eQ]
    refine le_of_eq ?_
    have : a/P*P+b/Q*Q = 1 := by rw [div_mul_cancel₀ _ hP.ne',div_mul_cancel₀ _ hQ.ne',h]
    linear_combination Real.exp (a*Real.log P+b*Real.log Q)*this
  exact (Real.log_le_log (Sw_pos (fun v => Real.exp_pos _) n) key).trans (Real.log_exp _).le

/-! ### Lengths -/

lemma len_up (p : List Bool) : ((W true p).length:ℝ)+1 ≤ 2*(5/3:ℝ)^p.length := by
  induction p using List.reverseRecOn with
  | nil => simp [W,Wf]; norm_num
  | append_singleton p i ih =>
    have a := three_up (Kol.DZ.smooth_W true p)
    have e : W true (p++[i]) = E i (W true p) := by rw [W,Wf_app]; rfl
    rw [e,length_E,valsum_eq,List.length_append,List.length_singleton,pow_succ]
    push_cast; linarith

lemma len_app (p : List Bool) (i : Bool) : ((W true (p++[i])).length:ℝ) =
    (W true p).length+(W true p).count true := by
  have e : W true (p++[i]) = E i (W true p) := by rw [W,Wf_app]; rfl
  rw [e,length_E,valsum_eq]; push_cast; rfl

/-! ### Lemma 1(c) -/

lemma word_low (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℕ) : ∀ w : List Bool,
    (w.length:ℝ)^(t-1)*(w.count true)*MM k t ≤ Sw k (fun p => ((Wf w p).length:ℝ)^t)
  | [] => by
    simp only [List.count_nil,Nat.cast_zero,mul_zero,zero_mul]
    exact Sw_nonneg (fun _ => by positivity) k
  | a::w => by
    have m0 := MM_pos h0 k
    have one : ((if a then 1 else 0:ℕ):ℝ)*MM k t ≤ Sw k (fun p => ((W a p).length:ℝ)^t) := by
      cases a
      · simpa using Sw_nonneg (f := fun p => ((W false p).length:ℝ)^t) (fun _ => by positivity) k
      · simp [MM]
    have ih := word_low h0 h1 k w
    have e (p : List Bool) : ((Wf (a::w) p).length:ℝ) = (W a p).length+(Wf w (Bf [a] p)).length := by
      rw [← List.singleton_append,Wf_append,List.length_append]; push_cast; rfl
    simp only [e]
    rcases w.eq_nil_or_concat' with rfl | ⟨w0,z,hw⟩
    · have : ∀ p, Wf [] p = [] := fun p => by induction p with
        | nil => rfl
        | cons a p ih => exact ih
      simp only [this,List.length_nil,Nat.cast_zero,add_zero]
      refine le_trans (le_of_eq ?_) one
      cases a <;> simp
    have L : (0:ℝ) < w.length := by rw [hw]; simp; positivity
    set l : ℝ := (w.length:ℝ) with hl
    have pt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        (l+1)^(t-1)*x^t+(l+1)^(t-1)*l*(l^t)⁻¹*y^t ≤ (x+y)^t := by
      have c := (Real.concaveOn_rpow h0 h1).2 (show x ∈ Set.Ici 0 from hx)
        (show y/l ∈ Set.Ici 0 from div_nonneg hy L.le)
        (show 0 ≤ 1/(l+1) by positivity) (show 0 ≤ l/(l+1) by positivity) (by field_simp; ring)
      simp only [smul_eq_mul] at c
      rw [show 1/(l+1)*x+l/(l+1)*(y/l) = (x+y)/(l+1) by field_simp,Real.div_rpow hy L.le,
        Real.div_rpow (by positivity) (by positivity),le_div_iff₀ (by positivity)] at c
      refine le_trans (le_of_eq ?_) c
      rw [Real.rpow_sub_one (by positivity)]; field_simp
    refine le_trans ?_ (Sw_mono k fun p _ => pt _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [Sw_add,Sw_mul,Sw_mul,Sw_Bf (fun q => ((Wf w q).length:ℝ)^t) k [a]]
    refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left one (by positivity))
      (mul_le_mul_of_nonneg_left ih (by positivity)))
    have e2 : l*(l^t)⁻¹*l^(t-1) = 1 := by
      rw [Real.rpow_sub_one L.ne']; have := (Real.rpow_pos_of_pos L t).ne'; field_simp
    rw [List.length_cons,List.count_cons]
    push_cast
    rw [← hl]
    have e3 : (if (a == true) = true then (1:ℝ) else 0) = if a = true then 1 else 0 := by cases a <;> rfl
    rw [e3]
    linear_combination (-(l+1)^(t-1)*(w.count true)*MM k t)*e2

/-- **Lemma 1(c).** -/
theorem one_c (h0 : 0 ≤ t) (h1 : t ≤ 1) {m : ℕ} (hm : 1 ≤ m) (l : ℕ) :
    1/2*MM m t*MM l t ≤ MM (m+l) t := by
  obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  have a : Sw (m+1) (fun p => ((W true p).length:ℝ)^(t-1)*((W true p).count true)*MM l t) ≤
      MM (m+1+l) t := by
    have e : MM (m+1+l) t = Sw (m+1) fun u => Sw l fun v => ((W true (u++v)).length:ℝ)^t := Sw_app _ _ _
    rw [e]
    refine Sw_mono _ fun p _ => ?_
    simp only [W,Wf_app]
    exact word_low h0 h1 l _
  refine le_trans (le_of_eq ?_) a
  rw [Sw_end,MM,Sw_end,← Sw_add,← Sw_add,mul_comm (1/2:ℝ),mul_assoc,mul_comm,← Sw_mul]
  refine Sw_congr m fun p _ => ?_
  have e (i : Bool) : W true (p++[i]) = E i (W true p) := by rw [W,Wf_app]; rfl
  have c : (((E true (W true p)).count true:ℕ):ℝ)+(E false (W true p)).count true =
      (E true (W true p)).length := by
    have := count_not (E false (W true p))
    rw [← Kol.DZ.Ray.E_not'] at this
    have l2 : (E false (W true p)).length = (E true (W true p)).length := by rw [length_E,length_E]
    rw [l2] at this; exact_mod_cast this
  have l2 : (E false (W true p)).length = (E true (W true p)).length := by rw [length_E,length_E]
  have pos : (0:ℝ) < (E true (W true p)).length := by
    have := one_le_W (p++[true]); rw [e] at this; exact_mod_cast this
  simp only [e,l2]
  have r : ((E true (W true p)).length:ℝ)^(t-1)*(E true (W true p)).length =
      ((E true (W true p)).length:ℝ)^t := by
    rw [Real.rpow_sub_one pos.ne']; field_simp
  linear_combination (-(MM l t))*r-((E true (W true p)).length:ℝ)^(t-1)*MM l t*c

/-! ### Lemma 1(d) -/

lemma MM_zero : MM 0 t = 1 := by simp [MM,Sw,W,Wf]

lemma MM_inc (δ : ℝ) (h : 0 ≤ δ) (n : ℕ) : MM n t ≤ MM n (t+δ) ∧
    MM n (t+δ) ≤ (2*(5/3:ℝ)^n)^δ*MM n t := by
  have p (v : List Bool) : (1:ℝ) ≤ (W true v).length := by exact_mod_cast one_le_W v
  constructor
  · exact Sw_mono n fun v _ => Real.rpow_le_rpow_of_exponent_le (p v) (by linarith)
  · rw [MM,MM,← Sw_mul]
    refine Sw_mono n fun v hv => ?_
    rw [Real.rpow_add (by linarith [p v]),mul_comm]
    have := len_up v
    rw [hv] at this
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith [p v]) (by linarith) h)
      (by have := p v; positivity)

lemma MM_at_zero (n : ℕ) : MM n 0 = 2^n := by simp only [MM,Real.rpow_zero]; exact Sw_one n

lemma MM_up (h : 0 ≤ t) (n : ℕ) : MM n t ≤ (2*(5/3:ℝ)^n)^t*2^n := by
  have := (MM_inc (t := 0) t h n).2
  rwa [zero_add,MM_at_zero] at this

lemma MM_low (h : 0 ≤ t) (n : ℕ) : 2^n ≤ MM n t := by
  have := (MM_inc (t := 0) t h n).1
  rwa [zero_add,MM_at_zero] at this

/-- The pressure F(t) = lim m⁻¹ log Z_m(t). -/
noncomputable def Pr (t : ℝ) : ℝ := limUnder atTop fun n : ℕ => Real.log (MM n t)/n

lemma log_low (h0 : 0 ≤ t) (h1 : t ≤ 1) : Subadditive fun n : ℕ => -Real.log (1/2*MM n t) := by
  intro m l
  have p := MM_pos h0 m; have q := MM_pos h0 l; have r := MM_pos h0 (m+l)
  rw [← neg_add,neg_le_neg_iff,← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [MM_zero,zero_add]; linarith
  · linarith [one_c h0 h1 hm l]

theorem tendsto_Pr (h0 : 0 ≤ t) : Tendsto (fun n : ℕ => Real.log (MM n t)/n) atTop (𝓝 (Pr t)) := by
  rcases le_total 1 t with h | h
  · exact tendsto_nhds_limUnder ⟨_,tendsto_FF h⟩
  · have b : BddBelow (range fun n : ℕ => -Real.log (1/2*MM n t)/n) := by
      refine ⟨-(t*(Real.log 2+Real.log (5/3))+Real.log 2),?_⟩
      rintro _ ⟨n,rfl⟩
      have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have l5 : 0 ≤ Real.log (5/3) := Real.log_nonneg (by norm_num)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · show _ ≤ _/((0:ℕ):ℝ)
        rw [Nat.cast_zero,div_zero]; linarith [mul_nonneg h0 (add_nonneg l2 l5)]
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      show _ ≤ _/_
      rw [le_div_iff₀ (by linarith),neg_mul,neg_le_neg_iff]
      have := Real.log_le_log (MM_pos h0 n) (MM_up h0 n)
      rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),
        Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at this
      have h3 : Real.log (1/2*MM n t) ≤ Real.log (MM n t) :=
        Real.log_le_log (by have := MM_pos h0 n; positivity) (by linarith [MM_pos h0 n])
      nlinarith [mul_nonneg h0 l2]
    have := (log_low h0 h).tendsto_lim b
    refine tendsto_nhds_limUnder ⟨-(log_low h0 h).lim,?_⟩
    have z : Tendsto (fun n : ℕ => Real.log 2/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    refine ((this.neg.add z).congr fun n => ?_).trans (by rw [add_zero])
    rw [Real.log_mul (by norm_num) (MM_pos h0 n).ne',one_div,Real.log_inv]; ring

lemma Pr_eq (h : 1 ≤ t) : Pr t = FF t :=
  tendsto_nhds_unique (tendsto_Pr (by linarith)) (tendsto_FF h)

/-- Z_m(t) ≥ e^{mF(t)} for t ≥ 1. -/
lemma Pr_le (h : 1 ≤ t) (n : ℕ) : Real.exp (n*Pr t) ≤ MM n t := by rw [Pr_eq h]; exact FF_le h n

lemma Pr_zero : Pr 0 = Real.log 2 := by
  refine tendsto_nhds_unique (tendsto_Pr le_rfl) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [MM_at_zero,Real.log_pow]; field_simp

lemma Pr_one : Pr 1 = Real.log 3 := by
  have := Kol.Dk.Lam_zero
  rw [Kol.Dk.Lam,add_zero] at this
  rw [Pr_eq le_rfl]; linarith

/-- 0 ≤ F(t+δ)-F(t) ≤ δ log(5/3). -/
theorem Pr_inc (h : 0 ≤ t) {δ : ℝ} (hd : 0 ≤ δ) :
    Pr t ≤ Pr (t+δ) ∧ Pr (t+δ) ≤ Pr t+δ*Real.log (5/3) := by
  have a := tendsto_Pr h
  have b := tendsto_Pr (add_nonneg h hd)
  constructor
  · refine le_of_tendsto_of_tendsto' a b fun n => ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log (MM_pos h n) (MM_inc δ hd n).1) (Nat.cast_nonneg _)
  · have z : Tendsto (fun n : ℕ => (δ*Real.log 2)/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have := (a.add_const (δ*Real.log (5/3))).add z
    rw [add_zero] at this
    refine le_of_tendsto_of_tendsto b this ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have p := MM_pos h n
    have q := Real.log_le_log (MM_pos (add_nonneg h hd) n) (MM_inc (t := t) δ hd n).2
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),
      Real.log_mul (by norm_num) (by positivity),Real.log_pow] at q
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    refine q.trans (le_of_eq ?_)
    field_simp; ring

lemma MM_exp (n : ℕ) (t : ℝ) : MM n t = Sw n fun v => Real.exp (t*Real.log (W true v).length) := by
  refine Sw_congr n fun v _ => ?_
  rw [mul_comm,Real.exp_mul,Real.exp_log (by exact_mod_cast one_le_W v)]

/-- **F is convex on [0,∞).** -/
theorem Pr_convex : ConvexOn ℝ (Ici 0) Pr := by
  refine ⟨convex_Ici 0,fun s hs t ht a b ha hb hab => ?_⟩
  have hs : 0 ≤ s := hs
  have ht : 0 ≤ t := ht
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (tendsto_Pr (by positivity))
    (((tendsto_Pr hs).const_mul a).add ((tendsto_Pr ht).const_mul b)) fun n => ?_
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have := log_hold n (fun v => s*Real.log (W true v).length) (fun v => t*Real.log (W true v).length) ha hb hab
  rw [MM_exp,MM_exp,MM_exp]
  convert this using 5; ring

/-- F(t) ≥ log 2+t log(3/2) for t ≥ 1. -/
lemma Pr_low (h : 1 ≤ t) : Real.log 2+t*Real.log (3/2) ≤ Pr t := by
  have t0 : 0 < t := by linarith
  have := Pr_convex.2 (show (0:ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) (show t ∈ Ici 0 from t0.le)
    (show 0 ≤ 1-1/t by rw [sub_nonneg,div_le_one t0]; exact h) (show 0 ≤ 1/t by positivity) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add] at this
  rw [one_div_mul_cancel t0.ne',Pr_zero,Pr_one] at this
  rw [Real.log_div (by norm_num) (by norm_num)]
  have := mul_le_mul_of_nonneg_left this t0.le
  have e : t*((1-1/t)*Real.log 2+1/t*Pr t) = (t-1)*Real.log 2+Pr t := by field_simp
  rw [e] at this; linarith

/-! ### Lemma 2(d) -/

lemma up_S (h : 0 ≤ t) (a : Option Bool) (n : ℕ) : Sw n (fun v => (hh (ut a v))^t) ≤ 2^t*MM (4+n) t := by
  obtain ⟨p,lp,s,b⟩ := two_b a
  calc _ ≤ Sw n (fun v => 2^t*((W true (p++ap s v)).length:ℝ)^t) := by
        refine Sw_mono n fun v _ => ?_
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        refine Real.rpow_le_rpow (hh_pos _).le ?_ h
        have a := b v true
        rw [len_app] at a
        have : ((W true (p++ap s v)).count true:ℝ) ≤ (W true (p++ap s v)).length := by
          exact_mod_cast List.count_le_length
        linarith
    _ = 2^t*Sw n (fun v => ((W true (p++v)).length:ℝ)^t) := by
        rw [Sw_mul,Sw_ap (fun v => ((W true (p++v)).length:ℝ)^t)]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [MM,Sw_app]
        have := Kol.Dk.part_le p (f := fun u => Sw n fun v => ((W true (u++v)).length:ℝ)^t)
          (fun u => Sw_nonneg (fun _ => by positivity) n) 0
        rw [lp] at this
        change Sw n (fun v => ((W true (p++[]++v)).length:ℝ)^t) ≤ _ at this
        rw [List.append_nil] at this; exact this

lemma low_S (h : 0 ≤ t) (a : Option Bool) (n : ℕ) :
    MM n t ≤ Sw (n+1) (fun v => ((ut a v).length:ℝ)^t) := by
  obtain ⟨s,b⟩ := two_c a (p := [true]) (by simp)
  rw [Sw_bool,MM,← Sw_ap _ n s]
  have := Sw_mono n (f := fun v => ((W true (ap s v)).length:ℝ)^t)
    (g := fun v => ((ut a (true::v)).length:ℝ)^t)
    fun v _ => Real.rpow_le_rpow (by positivity) (b v) h
  have q := Sw_nonneg (f := fun v => ((ut a (false::v)).length:ℝ)^t) (fun _ => by positivity) n
  exact this.trans (le_add_of_nonneg_right q)

lemma shift_Pr (h : 0 ≤ t) (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => (c+Real.log (MM (k+n) t))/n) atTop (𝓝 (Pr t)) := by
  have a := (tendsto_Pr h).comp (tendsto_add_atTop_nat k)
  have b : Tendsto (fun n : ℕ => 1+(k:ℝ)/n) atTop (𝓝 (1+0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).const_add 1
  have z : Tendsto (fun n : ℕ => c/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have := z.add (a.mul b)
  rw [zero_add,add_zero,mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [add_comm n k]; push_cast; field_simp; ring

lemma len_le_hh (u : List Bool) : (u.length:ℝ) ≤ hh u := by
  rw [hh]; have := Nat.cast_nonneg (α := ℝ) (u.count true); linarith

/-- **Lemma 2(d)**: n⁻¹ log S^a_n(t) → F(t) for t ≥ 0, for the lengths and for the weights h. -/
theorem two_d (h : 0 ≤ t) (a : Option Bool) :
    Tendsto (fun n : ℕ => Real.log (Sw n fun v => ((ut a v).length:ℝ)^t)/n) atTop (𝓝 (Pr t)) ∧
    Tendsto (fun n : ℕ => Real.log (Sw n fun v => (hh (ut a v))^t)/n) atTop (𝓝 (Pr t)) := by
  have lo : Tendsto (fun n : ℕ => Real.log (MM (n-1) t)/n) atTop (𝓝 (Pr t)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have b : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
    have := (tendsto_Pr h).mul b
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [Nat.add_sub_cancel]; push_cast; field_simp
  have up := shift_Pr h (t*Real.log 2) 4
  have ineq (n : ℕ) : Sw n (fun v => ((ut a v).length:ℝ)^t) ≤ Sw n (fun v => (hh (ut a v))^t) :=
    Sw_mono n fun v _ => Real.rpow_le_rpow (by positivity) (len_le_hh _) h
  have l1 : ∀ᶠ n : ℕ in atTop, MM (n-1) t ≤ Sw n (fun v => ((ut a v).length:ℝ)^t) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have := low_S h a (n-1); rwa [Nat.sub_add_cancel hn] at this
  have u1 (n : ℕ) : Real.log (Sw n (fun v => (hh (ut a v))^t)) ≤ t*Real.log 2+Real.log (MM (4+n) t) := by
    have := Real.log_le_log (Sw_pos (fun v => Real.rpow_pos_of_pos (hh_pos _) t) n) (up_S h a n)
    rwa [Real.log_mul (by positivity) (MM_pos h _).ne',Real.log_rpow (by norm_num)] at this
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
    · filter_upwards [l1] with n hn
      exact div_le_div_of_nonneg_right (Real.log_le_log (MM_pos h _) hn) (Nat.cast_nonneg _)
    · filter_upwards [l1] with n hn
      exact div_le_div_of_nonneg_right ((Real.log_le_log ((MM_pos h _).trans_le hn) (ineq n)).trans (u1 n))
        (Nat.cast_nonneg _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
    · filter_upwards [l1] with n hn
      exact div_le_div_of_nonneg_right (Real.log_le_log (MM_pos h _) (hn.trans (ineq n))) (Nat.cast_nonneg _)
    · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (u1 n) (Nat.cast_nonneg _)

#print axioms one_c
#print axioms tendsto_Pr
#print axioms Pr_inc
#print axioms Pr_convex
#print axioms Pr_low
#print axioms two_d
end Kol.Mt
