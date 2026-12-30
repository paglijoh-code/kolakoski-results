import MtCrit

/-!
# structure/matched-counts, §6: Theorems C and D
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_one)
variable {s t : ℝ}

open Classical in
/-- Counting words of length n with a property. -/
lemma count_eq (n : ℕ) (P : List Bool → Prop) :
    (({v : List Bool | v.length = n ∧ P v}.ncard : ℕ):ℝ) = Sw n fun v => if P v then 1 else 0 := by
  have e : {v : List Bool | v.length = n ∧ P v} =
      (fun i : Fin n → Bool => List.ofFn i) '' ↑(Finset.univ.filter fun i : Fin n → Bool => P (List.ofFn i)) := by
    ext v
    simp only [mem_ofPred_eq,mem_image,Finset.coe_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨fun i => v[(i:ℕ)],by rw [List.ofFn_getElem]; exact h,List.ofFn_getElem⟩
    · rintro ⟨i,h,rfl⟩; exact ⟨by simp,h⟩
  rw [e,ncard_image_of_injective _ List.ofFn_injective,ncard_coe_finset,Sw_ofFn,Finset.sum_boole]

/-- N_n^α(g,ε): both rates of h are within ε of α. -/
noncomputable def Na (g : List Bool → Bool) (a b : Option Bool) (α ε : ℝ) (n : ℕ) : ℕ :=
  {v : List Bool | v.length = n ∧ |Real.log (hh (ut a v))/n-α| ≤ ε ∧
    |Real.log (hh (ut b (ap g v)))/n-α| ≤ ε}.ncard

lemma pw (u : List Bool) (t : ℝ) : (hh u)^t = Real.exp (Real.log (hh u)*t) :=
  Real.rpow_def_of_pos (hh_pos u) t

lemma band_up (ht : 0 ≤ t) (g : List Bool → Bool) (a b : Option Bool) (α ε : ℝ) {n : ℕ} (hn : 0 < n) :
    Real.exp (n*(2*t*(α-ε)))*Na g a b α ε n ≤ XX g a b t t n := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Na,count_eq,← Sw_mul]
  refine Sw_mono n fun v _ => ?_
  split_ifs with h
  · rw [mul_one,pw,pw,← Real.exp_add]
    have h1 := (abs_le.1 h.1).1
    have h2 := (abs_le.1 h.2).1
    have h1 : (α-ε)*n ≤ Real.log (hh (ut a v)) := by rw [← le_div_iff₀ hn']; linarith
    have h2 : (α-ε)*n ≤ Real.log (hh (ut b (ap g v))) := by rw [← le_div_iff₀ hn']; linarith
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [mul_zero]; exact mul_nonneg (Real.rpow_nonneg (hh_pos _).le _) (Real.rpow_nonneg (hh_pos _).le _)

lemma count_ind (n : ℕ) (P : List Bool → Prop) : ∃ I : List Bool → ℝ,
    (({v : List Bool | v.length = n ∧ P v}.ncard : ℕ):ℝ) = Sw n I ∧ (∀ v, 0 ≤ I v) ∧
      (∀ v, P v → I v = 1) ∧ ∀ v, ¬P v → I v = 0 := by
  classical
  refine ⟨_,count_eq n P,fun v => ?_,fun v h => ite_eq_left h,fun v h => ite_eq_right h⟩
  split_ifs <;> norm_num

lemma band_low (ht : 0 ≤ t) (g : List Bool → Bool) (a b : Option Bool) (α ε : ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    {n : ℕ} (hn : 0 < n) :
    XX g a b t t n ≤ Real.exp (n*(2*t*(α+ε)))*Na g a b α ε n+
      (Real.exp (-(n*(δ*(α+ε))))*(XX g a b (t+δ) t n+XX g a b t (t+δ) n)+
       Real.exp (n*(δ*(α-ε)))*(XX g a b (t-δ) t n+XX g a b t (t-δ) n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨I,hI,I0,I1,-⟩ := count_ind n fun v => |Real.log (hh (ut a v))/n-α| ≤ ε ∧
    |Real.log (hh (ut b (ap g v)))/n-α| ≤ ε
  rw [Na,hI]
  simp only [XX]
  rw [← Sw_add,← Sw_add,← Sw_mul,← Sw_mul,← Sw_mul,← Sw_add,← Sw_add]
  refine Sw_mono n fun v _ => ?_
  simp only [pw]
  set x := Real.log (hh (ut a v))
  set y := Real.log (hh (ut b (ap g v)))
  simp only [← Real.exp_add,mul_add (Real.exp _)]
  have p := fun z => Real.exp_pos z
  have J0 : 0 ≤ Real.exp (n*(2*t*(α+ε)))*I v := mul_nonneg (p _).le (I0 v)
  by_cases h1 : x/n ≤ α+ε
  swap
  · have h1 := (lt_div_iff₀ hn').1 (not_le.1 h1)
    refine (Real.exp_le_exp.2 (?_ : _ ≤ -(n*(δ*(α+ε)))+(x*(t+δ)+y*t))).trans ?_
    · nlinarith
    · linarith [p (-(n*(δ*(α+ε)))+(x*t+y*(t+δ))),p (n*(δ*(α-ε))+(x*(t-δ)+y*t)),p (n*(δ*(α-ε))+(x*t+y*(t-δ)))]
  by_cases h2 : y/n ≤ α+ε
  swap
  · have h2 := (lt_div_iff₀ hn').1 (not_le.1 h2)
    refine (Real.exp_le_exp.2 (?_ : _ ≤ -(n*(δ*(α+ε)))+(x*t+y*(t+δ)))).trans ?_
    · nlinarith
    · linarith [p (-(n*(δ*(α+ε)))+(x*(t+δ)+y*t)),p (n*(δ*(α-ε))+(x*(t-δ)+y*t)),p (n*(δ*(α-ε))+(x*t+y*(t-δ)))]
  by_cases h3 : α-ε ≤ x/n
  swap
  · have h3 := (div_lt_iff₀ hn').1 (not_le.1 h3)
    refine (Real.exp_le_exp.2 (?_ : _ ≤ n*(δ*(α-ε))+(x*(t-δ)+y*t))).trans ?_
    · nlinarith
    · linarith [p (-(n*(δ*(α+ε)))+(x*(t+δ)+y*t)),p (-(n*(δ*(α+ε)))+(x*t+y*(t+δ))),p (n*(δ*(α-ε))+(x*t+y*(t-δ)))]
  by_cases h4 : α-ε ≤ y/n
  swap
  · have h4 := (div_lt_iff₀ hn').1 (not_le.1 h4)
    refine (Real.exp_le_exp.2 (?_ : _ ≤ n*(δ*(α-ε))+(x*t+y*(t-δ)))).trans ?_
    · nlinarith
    · linarith [p (-(n*(δ*(α+ε)))+(x*(t+δ)+y*t)),p (-(n*(δ*(α+ε)))+(x*t+y*(t+δ))),p (n*(δ*(α-ε))+(x*(t-δ)+y*t))]
  rw [I1 v ⟨abs_le.2 ⟨by linarith,by linarith⟩,abs_le.2 ⟨by linarith,by linarith⟩⟩,mul_one]
  have h1 := (div_le_iff₀ hn').1 h1
  have h2 := (div_le_iff₀ hn').1 h2
  refine (Real.exp_le_exp.2 (?_ : _ ≤ n*(2*t*(α+ε)))).trans (le_add_of_nonneg_right (by positivity))
  nlinarith

/-- From two-sided bounds with an error of order ε to the iterated limits. -/
lemma iter_lim {f : ℝ → ℕ → ℝ} {V c : ℝ}
    (h : ∀ ε > 0, ∀ η > 0, ∀ᶠ n in atTop, V-c*ε-η ≤ f ε n ∧ f ε n ≤ V+c*ε+η) :
    Tendsto (fun ε => liminf (f ε) atTop) (𝓝[>] 0) (𝓝 V) ∧
    Tendsto (fun ε => limsup (f ε) atTop) (𝓝[>] 0) (𝓝 V) := by
  have b (ε : ℝ) (hε : 0 < ε) : V-c*ε ≤ liminf (f ε) atTop ∧ liminf (f ε) atTop ≤ limsup (f ε) atTop ∧
      limsup (f ε) atTop ≤ V+c*ε := by
    have B1 : IsBoundedUnder (· ≤ ·) atTop (f ε) := ⟨_,eventually_map.2 ((h ε hε 1 one_pos).mono fun n q => q.2)⟩
    have B2 : IsBoundedUnder (· ≥ ·) atTop (f ε) := ⟨_,eventually_map.2 ((h ε hε 1 one_pos).mono fun n q => q.1)⟩
    refine ⟨le_of_forall_pos_sub_le fun η hη => ?_,liminf_le_limsup B1 B2,le_of_forall_pos_le_add fun η hη => ?_⟩
    · exact le_liminf_of_le B1.isCoboundedUnder_ge ((h ε hε η hη).mono fun n q => q.1)
    · exact limsup_le_of_le B2.isCoboundedUnder_le ((h ε hε η hη).mono fun n q => q.2)
  have z : Tendsto (fun ε : ℝ => c*ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => c*ε) (𝓝 0) (𝓝 (c*0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have l := z.const_sub V
  have u := z.const_add V
  rw [sub_zero] at l
  rw [add_zero] at u
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_ <;>
      filter_upwards [self_mem_nhdsWithin] with ε hε
    · exact (b ε hε).1
    · exact (b ε hε).2.1.trans (b ε hε).2.2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_ <;>
      filter_upwards [self_mem_nhdsWithin] with ε hε
    · exact (b ε hε).1.trans (b ε hε).2.1
    · exact (b ε hε).2.2

/-- (11): the exponent of Theorem C is positive. -/
lemma pos_C (ht : 0 < t) (h : (t:EReal) < tst) {α : ℝ} (hd : HasDerivAt Pr α t) :
    0 < 2*(Pr t-t*α)-Real.log 2 := by
  obtain ⟨r,h1,h2,h3,-⟩ := below ht.le h
  have a := (Pr_convex.le_slope_of_hasDerivAt (mem_Ici.2 ht.le) (mem_Ici.2 (ht.trans h1).le) h1 hd).trans
    ((slope_ld ht.le h1).trans (ld_rd (by linarith)))
  have := mul_le_mul_of_nonneg_left a ht.le
  linarith

/-- **Theorem C**, for a good element. -/
theorem Gg.C {g : List Bool → Bool} (G : Gg g) (a b : Option Bool) (ht : 0 < t) (h : (t:EReal) < tst)
    {α : ℝ} (hd : HasDerivAt Pr α t) :
    Tendsto (fun ε => liminf (fun n : ℕ => Real.log (Na g a b α ε n)/n) atTop) (𝓝[>] 0)
      (𝓝 (2*(Pr t-t*α)-Real.log 2)) ∧
    Tendsto (fun ε => limsup (fun n : ℕ => Real.log (Na g a b α ε n)/n) atTop) (𝓝[>] 0)
      (𝓝 (2*(Pr t-t*α)-Real.log 2)) ∧ 0 < 2*(Pr t-t*α)-Real.log 2 := by
  refine and_assoc.1 ⟨iter_lim (c := 2*t) fun ε hε η0 hη0 => ?_,pos_C ht h hd⟩
  -- a step δ
  have sl := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have near : ∀ᶠ z in 𝓝[≠] (0:ℝ), |z⁻¹*(Pr (t+z)-Pr t)-α| < ε/2 := by
    have := Metric.tendsto_nhds.1 sl (ε/2) (by linarith)
    simpa only [Real.dist_eq,smul_eq_mul] using this
  obtain ⟨r,r0,hr⟩ := Metric.mem_nhdsWithin_iff.1 near
  set δ := min (r/2) (t/2) with hδ
  have d0 : 0 < δ := lt_min (by linarith) (by linarith)
  have d1 : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have d2 : δ < t := (min_le_right _ _).trans_lt (by linarith)
  have e1 : Pr (t+δ)-Pr t ≤ δ*(α+ε/2) := by
    have := hr ⟨by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos d0]; exact d1,d0.ne'⟩
    have := (abs_lt.1 (show _ from this : |δ⁻¹*(Pr (t+δ)-Pr t)-α| < ε/2)).2
    rw [inv_mul_eq_div,sub_lt_iff_lt_add,div_lt_iff₀ d0] at this
    linarith
  have e2 : Pr (t-δ)-Pr t ≤ -(δ*(α-ε/2)) := by
    have := hr (show -δ ∈ _ from ⟨by rw [mem_ball_zero_iff,norm_neg,Real.norm_eq_abs,abs_of_pos d0]; exact d1,
      (neg_neg_of_pos d0).ne⟩)
    have := (abs_lt.1 (show _ from this : |(-δ)⁻¹*(Pr (t+-δ)-Pr t)-α| < ε/2)).1
    rw [← sub_eq_add_neg,inv_mul_eq_div,lt_sub_iff_add_lt,lt_div_iff_of_neg (by linarith)] at this
    linarith
  set η := min η0 (δ*ε/8)/2 with hη
  have m0 : 0 < min η0 (δ*ε/8) := lt_min hη0 (by positivity)
  have n0 : 0 < η := by linarith
  have n1 : 2*η ≤ η0 := by linarith [min_le_left η0 (δ*ε/8)]
  have n2 : 2*η ≤ δ*ε/8 := by linarith [min_le_right η0 (δ*ε/8)]
  have big : ∀ᶠ n : ℕ in atTop, Real.log 8 ≤ n*(δ*ε/4) ∧ Real.log 2 ≤ n*η := by
    have a := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (show 0 < δ*ε/4 by positivity)
    have b := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const n0
    exact (a.eventually_ge_atTop _).and (b.eventually_ge_atTop _)
  filter_upwards [G.up a b t t ht.le ht.le η n0,G.low a b t t ht.le ht.le h h η n0,
    G.up a b (t+δ) t (by linarith) ht.le η n0,G.up a b t (t+δ) ht.le (by linarith) η n0,
    G.up a b (t-δ) t (by linarith) ht.le η n0,G.up a b t (t-δ) ht.le (by linarith) η n0,big,
    eventually_gt_atTop 0] with n u l u1 u2 u3 u4 big hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have l := l.trans (XL_le_XX ht.le ht.le g a b n)
  set P := Pr t+Pr t-Real.log 2 with hP
  have tail (E F : ℝ) (hF : F ≤ P-δ*ε/2+η-E) : Real.exp (n*E)*Real.exp (n*F) ≤ 1/8*Real.exp (n*(P-η)) := by
    rw [← Real.exp_add,show (1/8:ℝ) = Real.exp (-Real.log 8) by
      rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num,← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (show E+F ≤ P-η-δ*ε/4 by linarith) hn'.le
    linarith [big.1]
  have c := band_low ht.le g a b α ε d0.le hn
  have t1 : Real.exp (-(n*(δ*(α+ε))))*(XX g a b (t+δ) t n+XX g a b t (t+δ) n) ≤ 1/4*Real.exp (n*(P-η)) := by
    rw [← mul_neg]
    have q1 := (mul_le_mul_of_nonneg_left u1 (Real.exp_pos (n*(-(δ*(α+ε))))).le).trans
      (tail _ _ (by rw [hP]; linarith))
    have q2 := (mul_le_mul_of_nonneg_left u2 (Real.exp_pos (n*(-(δ*(α+ε))))).le).trans
      (tail _ _ (by rw [hP]; linarith))
    linarith
  have t2 : Real.exp (n*(δ*(α-ε)))*(XX g a b (t-δ) t n+XX g a b t (t-δ) n) ≤ 1/4*Real.exp (n*(P-η)) := by
    have q1 := (mul_le_mul_of_nonneg_left u3 (Real.exp_pos (n*(δ*(α-ε)))).le).trans
      (tail _ _ (by rw [hP]; linarith))
    have q2 := (mul_le_mul_of_nonneg_left u4 (Real.exp_pos (n*(δ*(α-ε)))).le).trans
      (tail _ _ (by rw [hP]; linarith))
    linarith
  have low : Real.exp (n*(P-2*t*(α+ε)-2*η)) ≤ Na g a b α ε n := by
    have : 1/2*Real.exp (n*(P-η)) ≤ Real.exp (n*(2*t*(α+ε)))*Na g a b α ε n := by linarith
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos (-(n*(2*t*(α+ε))))).le
    rw [← mul_assoc (Real.exp _) (Real.exp _) (Na g a b α ε n:ℝ),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at this
    refine le_trans ?_ this
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num,
      ← mul_assoc,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [big.2])
  have up : (Na g a b α ε n:ℝ) ≤ Real.exp (n*(P-2*t*(α-ε)+η)) := by
    have := mul_le_mul_of_nonneg_left ((band_up ht.le g a b α ε hn).trans u) (Real.exp_pos (-(n*(2*t*(α-ε))))).le
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,← Real.exp_add] at this
    refine this.trans (Real.exp_le_exp.2 (le_of_eq (by ring)))
  have p := (Real.exp_pos _).trans_le low
  rw [le_div_iff₀ hn',div_le_iff₀ hn']
  constructor
  · refine le_trans ?_ ((Real.le_log_iff_exp_le p).2 low)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by rw [hP]; linarith) hn'.le
  · refine ((Real.log_le_iff_le_exp p).2 up).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by rw [hP]; linarith) hn'.le

/-! ### Beyond t_* -/

/-- The quenched exponent predicted by the mean, 𝒢(t) = 2F(t) − log 2. -/
noncomputable def GG' (t : ℝ) : ℝ := 2*Pr t-Real.log 2

/-- X_n(t). -/
noncomputable def Xn (g : List Bool → Bool) (a b : Option Bool) (t : ℝ) (n : ℕ) : ℝ :=
  Real.log (Sw n fun v => (hh (ut a v)*hh (ut b (ap g v)))^t)/n

lemma Xn_eq (g : List Bool → Bool) (a b : Option Bool) (t : ℝ) (n : ℕ) :
    Xn g a b t n = Real.log (XX g a b t t n)/n := by
  simp only [Xn,XX,Real.mul_rpow (hh_pos _).le (hh_pos _).le]

lemma at_T {g : List Bool → Bool} (G : Gg g) (a b : Option Bool) {T : ℝ} (hT : tst = (T:EReal)) (T1 : 1 < T) :
    Tendsto (Xn g a b T) atTop (𝓝 (GG' T)) := by
  have := rate_two (X := XX g a b T T) (L := Pr T+Pr T-Real.log 2) (fun η hη => ?_)
    (G.up a b T T (by linarith) (by linarith))
  · rw [GG',two_mul]; exact this.congr fun n => (Xn_eq g a b T n).symm
  · set r := max 1 (T-η/4) with hr
    have r1 : 1 ≤ r := le_max_left _ _
    have r2 : r < T := max_lt T1 (by linarith)
    have r3 : T-η/4 ≤ r := le_max_right _ _
    have r4 : (r:EReal) < tst := by rw [hT]; exact_mod_cast r2
    filter_upwards [G.low a b r r (by linarith) (by linarith) r4 r4 (η/2) (by linarith)] with n h
    refine (Real.exp_le_exp.2 ?_).trans (h.trans ((XL_le_XX (by linarith) (by linarith) g a b n).trans
      (XX_mono r2.le r2.le g a b n)))
    have := (Pr_near (by linarith : 0 ≤ r) r2.le).2
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

lemma Xn_convex (g : List Bool → Bool) (a b : Option Bool) {q T t : ℝ} (h1 : q < T) (h2 : T ≤ t) (n : ℕ) :
    Xn g a b T n+(t-T)*((Xn g a b T n-Xn g a b q n)/(T-q)) ≤ Xn g a b t n := by
  have d : 0 < t-q := by linarith
  have d' : 0 < T-q := by linarith
  have := log_hold n (fun v => Real.log (hh (ut a v)*hh (ut b (ap g v)))*q)
    (fun v => Real.log (hh (ut a v)*hh (ut b (ap g v)))*t) (a := (t-T)/(t-q)) (b := (T-q)/(t-q))
    (div_nonneg (by linarith) d.le) (div_nonneg d'.le d.le) (by rw [← add_div]; field_simp; ring)
  have e (s : ℝ) : (fun v => Real.exp (Real.log (hh (ut a v)*hh (ut b (ap g v)))*s)) =
      fun v => (hh (ut a v)*hh (ut b (ap g v)))^s :=
    funext fun v => (Real.rpow_def_of_pos (mul_pos (hh_pos _) (hh_pos _)) s).symm
  have e' : (fun v => Real.exp ((t-T)/(t-q)*(Real.log (hh (ut a v)*hh (ut b (ap g v)))*q)+
      (T-q)/(t-q)*(Real.log (hh (ut a v)*hh (ut b (ap g v)))*t))) =
      fun v => (hh (ut a v)*hh (ut b (ap g v)))^T := by
    rw [← e]; funext v; congr 1; field_simp; ring
  rw [e,e,e'] at this
  have this := div_le_div_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) n)
  rw [add_div,mul_div_assoc,mul_div_assoc] at this
  change Xn g a b T n ≤ (t-T)/(t-q)*Xn g a b q n+(T-q)/(t-q)*Xn g a b t n at this
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ d] at this
  rw [mul_div_assoc',← le_sub_iff_add_le',div_le_iff₀ d']
  linarith

lemma Xn_pow (g : List Bool → Bool) (a b : Option Bool) {T t : ℝ} (h1 : 0 < T) (h2 : T ≤ t) (n : ℕ) :
    Xn g a b t n ≤ t/T*Xn g a b T n := by
  let y : List Bool → ℝ := fun v => (hh (ut a v)*hh (ut b (ap g v)))^T
  have y0 (v : List Bool) : 0 < y v := Real.rpow_pos_of_pos (mul_pos (hh_pos _) (hh_pos _)) _
  have Y0 : 0 < Sw n y := Sw_pos y0 n
  have p1 : 0 ≤ t/T-1 := by rw [sub_nonneg,le_div_iff₀ h1]; linarith
  have b1 (v : List Bool) (hv : v.length = n) : (hh (ut a v)*hh (ut b (ap g v)))^t ≤
      (Sw n y)^(t/T-1)*y v := by
    have e : (hh (ut a v)*hh (ut b (ap g v)))^t = (y v)^(t/T-1)*y v := by
      rw [← Real.rpow_add_one (y0 v).ne',sub_add_cancel,← Real.rpow_mul (mul_pos (hh_pos _) (hh_pos _)).le,
        mul_div_cancel₀ _ h1.ne']
    rw [e]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (y0 v).le ?_ p1) (y0 v).le
    subst hv
    rw [Sw_ofFn]
    have := Finset.single_le_sum (f := fun i : Fin v.length → Bool => y (List.ofFn i))
      (fun i _ => (y0 _).le) (Finset.mem_univ fun i : Fin v.length => v[(i:ℕ)])
    simpa only [List.ofFn_getElem] using this
  have q := Sw_mono n b1
  rw [Sw_mul,← Real.rpow_add_one Y0.ne',sub_add_cancel] at q
  have q := Real.log_le_log (Sw_pos (fun v => Real.rpow_pos_of_pos (mul_pos (hh_pos _) (hh_pos _)) _) n) q
  rw [Real.log_rpow Y0] at q
  have := div_le_div_of_nonneg_right q (Nat.cast_nonneg (α := ℝ) n)
  rwa [mul_div_assoc] at this

lemma lim_bd {f : ℕ → ℝ} {A B : ℝ} (h1 : ∀ η > 0, ∀ᶠ n in atTop, A-η ≤ f n)
    (h2 : ∀ η > 0, ∀ᶠ n in atTop, f n ≤ B+η) :
    A ≤ liminf f atTop ∧ liminf f atTop ≤ limsup f atTop ∧ limsup f atTop ≤ B := by
  have B1 : IsBoundedUnder (· ≤ ·) atTop f := ⟨_,eventually_map.2 (h2 1 one_pos)⟩
  have B2 : IsBoundedUnder (· ≥ ·) atTop f := ⟨_,eventually_map.2 (h1 1 one_pos)⟩
  exact ⟨le_of_forall_pos_sub_le fun η hη => le_liminf_of_le B1.isCoboundedUnder_ge (h1 η hη),
    liminf_le_limsup B1 B2,
    le_of_forall_pos_le_add fun η hη => limsup_le_of_le B2.isCoboundedUnder_le (h2 η hη)⟩

lemma low_D {g : List Bool → Bool} (G : Gg g) (a b : Option Bool) {T : ℝ} (hT : tst = (T:EReal))
    (T1 : 1 < T) (h : T ≤ t) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, GG' T+(t-T)*(2*Ld T)-η ≤ Xn g a b t n := by
  have T0 : 0 < T := by linarith
  have d : 0 < t-T+1 := by linarith
  have e0 : 0 < η/(4*(t-T+1)) := by positivity
  obtain ⟨q,hq,q0,q1⟩ := (((tend_ld T0).eventually (lt_mem_nhds (show Ld T-η/(4*(t-T+1)) < Ld T by linarith))).and
    (((eventually_gt_nhds T0).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have q1 : q < T := q1
  have bq := G.B a b q0.le q0.le (by rw [hT]; exact_mod_cast q1) (by rw [hT]; exact_mod_cast q1)
  have cq : Tendsto (Xn g a b q) atTop (𝓝 (GG' q)) := by
    rw [GG',two_mul]; exact bq.1.congr fun n => (Xn_eq g a b q n).symm
  have cT := at_T G a b hT T1
  have lim := cT.add (((cT.sub cq).div_const (T-q)).const_mul (t-T))
  have e : (GG' T-GG' q)/(T-q) = 2*slope Pr q T := by rw [slope_def_field,GG',GG']; ring
  rw [e] at lim
  have : GG' T+(t-T)*(2*Ld T)-η < GG' T+(t-T)*(2*slope Pr q T) := by
    have a1 := mul_le_mul_of_nonneg_left hq.le (sub_nonneg.2 h)
    have a2 : (t-T)*(η/(4*(t-T+1))) ≤ η/4 := by
      rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  filter_upwards [lim.eventually (lt_mem_nhds this)] with n hn
  exact hn.le.trans (Xn_convex g a b q1 h n)

/-- **Theorem D, the two bounds.** -/
theorem Gg.D {g : List Bool → Bool} (G : Gg g) (a b : Option Bool) {T : ℝ} (hT : tst = (T:EReal)) (h : T ≤ t) :
    GG' T+(t-T)*derivWithin GG' (Iio T) T ≤ liminf (Xn g a b t) atTop ∧
    liminf (Xn g a b t) atTop ≤ limsup (Xn g a b t) atTop ∧
    limsup (Xn g a b t) atTop ≤ min (GG' t) (t*GG' T/T) := by
  have T1 : 1 < T := by have := one_lt_tst; rw [hT] at this; exact_mod_cast this
  have T0 : 0 < T := by linarith
  have e : derivWithin GG' (Iio T) T = 2*Ld T := by
    have := ((Pr_convex.hasDerivWithinAt_leftDeriv_of_mem_interior (mem_in T0)).const_mul 2).sub_const (Real.log 2)
    exact this.derivWithin (uniqueDiffWithinAt_Iio T)
  rw [e]
  refine lim_bd (fun η hη => low_D G a b hT T1 h hη) fun η hη => ?_
  have c := (at_T G a b hT T1).const_mul (t/T)
  filter_upwards [G.up a b t t (by linarith) (by linarith) η hη,eventually_gt_atTop 0,
    c.eventually (gt_mem_nhds (show t/T*GG' T < t/T*GG' T+η by linarith))] with n h1 hn h2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← min_add_add_right]
  refine le_min ?_ ?_
  · rw [Xn_eq,div_le_iff₀ hn']
    refine ((Real.log_le_iff_le_exp (XX_pos g a b t t n)).2 h1).trans (le_of_eq ?_)
    rw [GG']; ring
  · refine (Xn_pow g a b T0 h n).trans (h2.le.trans (le_of_eq ?_)); ring

/-- At a finite t_*: T·slope(T,s) ≥ F(T) − ½ log 2 for all s > T. -/
lemma right_T {T s : ℝ} (hT : tst = (T:EReal)) (T1 : 1 < T) (hs : T < s) :
    Pr T-T*slope Pr T s ≤ 1/2*Real.log 2 := by
  have T0 : 0 < T := by linarith
  have c : ContinuousAt (fun r => Pr r-r*slope Pr r s) T := by
    refine (cont_Pr T0).sub (continuousAt_id.mul ?_)
    have : (fun r => slope Pr r s) = fun r => (Pr s-Pr r)/(s-r) := funext fun r => slope_def_field _ _ _
    change ContinuousAt (fun r => slope Pr r s) T
    rw [this]
    exact (continuousAt_const.sub (cont_Pr T0)).div (continuousAt_const.sub continuousAt_id) (by simpa using (sub_pos.2 hs).ne')
  refine le_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi T))) ?_
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds] with r hr hr'
  have hr : T < r := hr
  have n : ¬ (1/2*Real.log 2 < Pr r-r*Rd r) := fun q => by
    have : (r:EReal) ≤ tst := le_sSup ⟨r,⟨by linarith,q⟩,rfl⟩
    rw [hT] at this
    exact absurd (EReal.coe_le_coe_iff.1 this) (not_le.2 hr)
  have := mul_le_mul_of_nonneg_left (rd_slope (T0.trans hr) hr') (T0.trans hr).le
  linarith [not_lt.1 n]

lemma left_T {T q : ℝ} (hT : tst = (T:EReal)) (q0 : 0 < q) (hq : q < T) :
    1/2*Real.log 2 ≤ Pr T-T*slope Pr q T := by
  have T0 : 0 < T := by linarith
  have c : ContinuousAt (fun r => Pr r-r*slope Pr q r) T := by
    refine (cont_Pr T0).sub (continuousAt_id.mul ?_)
    have : (fun r => slope Pr q r) = fun r => (Pr r-Pr q)/(r-q) := funext fun r => slope_def_field _ _ _
    change ContinuousAt (fun r => slope Pr q r) T
    rw [this]
    exact ((cont_Pr T0).sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_pos.2 hq).ne'
  refine ge_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))) ?_
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds hq).filter_mono nhdsWithin_le_nhds] with r hr hr'
  have r0 : 0 < r := q0.trans hr'
  obtain ⟨r',h1,h2,h3,-⟩ := below r0.le (show (r:EReal) < tst by rw [hT]; exact_mod_cast hr)
  have a := (slope_ld q0.le hr').trans ((ld_rd r0).trans ((rd_slope r0 h1).trans ((slope_ld r0.le h1).trans
    (ld_rd (by linarith)))))
  have := mul_le_mul_of_nonneg_left a r0.le
  linarith

/-- **Theorem D, freezing**: if F is differentiable at t_*, then X_n(t) → t𝒢(t_*)/t_*. -/
theorem Gg.D_freeze {g : List Bool → Bool} (G : Gg g) (a b : Option Bool) {T : ℝ} (hT : tst = (T:EReal))
    (hd : DifferentiableAt ℝ Pr T) (h : T ≤ t) :
    Tendsto (Xn g a b t) atTop (𝓝 (t*GG' T/T)) := by
  have T1 : 1 < T := by have := one_lt_tst; rw [hT] at this; exact_mod_cast this
  have T0 : 0 < T := by linarith
  have sl := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
  have e1 : Ld T = deriv Pr T := hd.derivWithin (uniqueDiffWithinAt_Iio T)
  have a1 : Pr T-T*deriv Pr T ≤ 1/2*Real.log 2 := by
    refine le_of_tendsto (((sl.mono_left (nhdsWithin_mono T (show Ioi T ⊆ {T}ᶜ from fun x (hx : T < x) => hx.ne'))).const_mul T).const_sub (Pr T)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using right_T hT T1 hs
  have a2 : 1/2*Real.log 2 ≤ Pr T-T*deriv Pr T := by
    rw [← e1]
    refine ge_of_tendsto (((tend_ld T0).const_mul T).const_sub (Pr T)) ?_
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds T0).filter_mono nhdsWithin_le_nhds] with q h1 h2
      using left_T hT h2 h1
  have e2 : GG' T+(t-T)*(2*Ld T) = t*GG' T/T := by
    have : GG' T = 2*(T*Ld T) := by rw [GG',e1]; linarith
    rw [this]; field_simp; ring
  have c := (at_T G a b hT T1).const_mul (t/T)
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [low_D G a b hT T1 h (half_pos hη),
    c.eventually (gt_mem_nhds (show t/T*GG' T < t/T*GG' T+η by linarith))] with n h1 h2
  rw [e2] at h1
  have h3 := (Xn_pow g a b T0 h n).trans_lt h2
  rw [show t/T*GG' T = t*GG' T/T by ring] at h3
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith

/-- **Theorem D, last claim**: the frozen value lies below 𝒢(t) as soon as F(t) − tF′₋(t) < ½ log 2. -/
theorem D_less {T : ℝ} (hT : tst = (T:EReal)) (h : T < t) (hF : Pr t-t*Ld t < 1/2*Real.log 2) :
    t*GG' T/T < GG' t := by
  have T1 : 1 < T := by have := one_lt_tst; rw [hT] at this; exact_mod_cast this
  have T0 : 0 < T := by linarith
  have t0 : 0 < t := by linarith
  have c := ((tend_ld t0).const_mul t).const_sub (Pr t)
  obtain ⟨q,q1,q2,q3⟩ := ((c.eventually (gt_mem_nhds hF)).and
    (((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have q3 : q < t := q3
  have q0 : 0 < q := T0.trans q2
  have a := right_T hT T1 q2
  have b1 := mul_lt_mul_of_pos_right q1 (sub_pos.2 q3)
  have b2 := mul_le_mul_of_nonneg_right a (sub_pos.2 q2).le
  rw [sub_mul,mul_assoc,slope_mul q3.ne] at b1
  rw [sub_mul,mul_assoc,slope_mul q2.ne] at b2
  have c1 : q*GG' T ≤ T*GG' q := by rw [GG',GG']; nlinarith
  have c2 : t*GG' q < q*GG' t := by rw [GG',GG']; nlinarith
  rw [div_lt_iff₀ T0]
  have d1 := mul_le_mul_of_nonneg_left c1 t0.le
  have d2 := mul_lt_mul_of_pos_left c2 T0
  have : q*(t*GG' T) < q*(GG' t*T) := by linarith
  exact lt_of_mul_lt_mul_left this q0.le

#print axioms Gg.C
#print axioms Gg.D
#print axioms Gg.D_freeze
#print axioms D_less
end Kol.Mt
