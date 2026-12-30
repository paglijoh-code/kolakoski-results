import MtRate
import MtDim

/-!
# structure/matched-counts, §4: Theorem A
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_one Sw_snoc rt)
open DZ.Ray (R)
open scoped Kol.Ca

/-! ### Part (a) -/

/-- Σ_{|v|=n} |u^a_v| |u^b_{gv}|. -/
noncomputable def S1 (g : List Bool → Bool) (a b : Option Bool) (n : ℕ) : ℝ :=
  Sw n fun v => ((ut a v).length:ℝ)*(ut b (ap g v)).length

lemma Qm_hh (g : List Bool → Bool) (a b : Option Bool) (n : ℕ) :
    Sw n (fun v => hh (ut a v)*hh (ut b (ap g v))) = (9/2)^n*(hh (rt a)*hh (rt b))*Qm (la a) (la b) g [] n := by
  have pa := (hh_pos (rt a)).ne'
  have pb := (hh_pos (rt b)).ne'
  rw [Qm,← mul_assoc,← Sw_mul]
  refine Sw_congr n fun v hv => ?_
  rw [List.nil_append,la,la,length_ap,hv,show (9/2:ℝ)^n = 3^n*3^n/2^n by rw [← mul_pow,← div_pow]; norm_num]
  field_simp

/-- **(10)** -/
theorem ten (g : List Bool → Bool) (a b : Option Bool) (n : ℕ) :
    Sw (n+1) (fun v => (((ut a v).length:ℝ)+4)*((ut b (ap g v)).length+4)) =
      2*Sw n (fun v => hh (ut a v)*hh (ut b (ap g v))) := by
  rw [Sw_snoc,← Sw_mul]
  refine Sw_congr n fun v _ => ?_
  have e (c : Option Bool) (w : List Bool) (i : Bool) : ((ut c (w++[i])).length:ℝ)+4 = hh (ut c w) := by
    rw [ut,Ut_snoc,len_Pc,ut]
  simp only [ap_snoc,e]
  simp

/-- The scaled sum of |u||u'| against Q_n. -/
lemma S1_near (g : List Bool → Bool) (a b : Option Bool) (n : ℕ) :
    |(2/9)^(n+1)*S1 g a b (n+1)-4/9*(hh (rt a)*hh (rt b))*Qm (la a) (la b) g [] n| ≤
      4/9*(hh (rt a)*hh (rt b))*(2*(3/4)^(n+1)*Qm (la a) (la b) g [] n) := by
  set T := Sw (n+1) fun v => (((ut a v).length:ℝ)+4)*((ut b (ap g v)).length+4)
  have eT : (2/9)^(n+1)*T = 4/9*(hh (rt a)*hh (rt b))*Qm (la a) (la b) g [] n := by
    have : (2/9:ℝ)^n*(9/2)^n = 1 := by rw [← mul_pow]; norm_num
    rw [show T = _ from ten g a b n,Qm_hh,pow_succ]
    linear_combination (4/9*(hh (rt a)*hh (rt b))*Qm (la a) (la b) g [] n)*this
  have up : S1 g a b (n+1) ≤ T := Sw_mono _ fun v _ => by
    have := Nat.cast_nonneg (α := ℝ) (ut a v).length
    have := Nat.cast_nonneg (α := ℝ) (ut b (ap g v)).length
    nlinarith
  have low : (1-2*(3/4)^(n+1))*T ≤ S1 g a b (n+1) := by
    rw [← Sw_mul]
    refine Sw_mono _ fun v hv => ?_
    have a1 := two_a' a v
    have a2 := two_a' b (ap g v)
    rw [length_ap] at a2
    rw [hv] at a1 a2
    set q : ℝ := (3/4)^(n+1)
    have q0 : 0 < q := by positivity
    have e : (4/3:ℝ)^(n+1)*q = 1 := by rw [← mul_pow]; norm_num
    set x := (((ut a v).length:ℝ)+4)
    set y := (((ut b (ap g v)).length:ℝ)+4)
    have b1 : 4 ≤ q*x := by nlinarith [mul_le_mul_of_nonneg_left a1 q0.le]
    have b2 : 4 ≤ q*y := by nlinarith [mul_le_mul_of_nonneg_left a2 q0.le]
    have x0 : 0 ≤ x := by positivity
    have y0 : 0 ≤ y := by positivity
    have : ((ut a v).length:ℝ)*(ut b (ap g v)).length = (x-4)*(y-4) := by simp only [x,y]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right b1 y0,mul_le_mul_of_nonneg_right b2 x0]
  have p : (0:ℝ) < (2/9)^(n+1) := by positivity
  have up := mul_le_mul_of_nonneg_left up p.le
  have low := mul_le_mul_of_nonneg_left low p.le
  rw [show (2/9:ℝ)^(n+1)*((1-2*(3/4)^(n+1))*T) = (1-2*(3/4)^(n+1))*((2/9)^(n+1)*T) by ring] at low
  rw [eT] at up low
  have q0 : (0:ℝ) < (3/4)^(n+1) := by positivity
  rw [abs_le]
  constructor
  · linarith
  · have : 0 ≤ 4/9*(hh (rt a)*hh (rt b))*(2*(3/4)^(n+1)*Qm (la a) (la b) g [] n) := by
      have : 0 ≤ (2/9:ℝ)^(n+1)*T := mul_nonneg p.le (Sw_nonneg (fun v => by positivity) _)
      rw [eT] at this
      calc (0:ℝ) ≤ 2*(3/4)^(n+1)*(4/9*(hh (rt a)*hh (rt b))*Qm (la a) (la b) g [] n) := by positivity
        _ = _ := by ring
    linarith

lemma q_zero : Tendsto (fun n : ℕ => 2*(3/4:ℝ)^(n+1)) atTop (𝓝 0) := by
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)).const_mul 2
  rwa [mul_zero] at this

/-- **Theorem A(a)**, the convergence for one element. -/
lemma A_a {g : List Bool → Bool} {a b : Option Bool} {Q : ℝ}
    (h : Tendsto (fun n => Qm (la a) (la b) g [] n) atTop (𝓝 Q)) :
    Tendsto (fun n : ℕ => (2/9)^n*S1 g a b n) atTop (𝓝 (4/9*(hh (rt a)*hh (rt b))*Q)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have z := (q_zero.mul h).const_mul (4/9*(hh (rt a)*hh (rt b)))
  rw [zero_mul,mul_zero] at z
  have := (squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact S1_near g a b n) z).add
    (h.const_mul (4/9*(hh (rt a)*hh (rt b))))
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-! ### Part (b) -/

/-- The band of (b): the length of u is e^{n(γ₀±ε)}. -/
def Bd (u : List Bool) (ε : ℝ) (n : ℕ) : Prop :=
  Real.exp (n*(g0-ε)) ≤ u.length ∧ (u.length:ℝ) ≤ Real.exp (n*(g0+ε))

/-- N_n(g,ε). -/
noncomputable def Nb (g : List Bool → Bool) (a b : Option Bool) (ε : ℝ) (n : ℕ) : ℕ :=
  {v : List Bool | v.length = n ∧ Bd (ut a v) ε n ∧ Bd (ut b (ap g v)) ε n}.ncard

/-- The upper bound for the count. -/
lemma Nb_up {g : List Bool → Bool} {a b : Option Bool} {Q : ℝ}
    (h : Tendsto (fun n => Qm (la a) (la b) g [] n) atTop (𝓝 Q)) :
    ∃ K, 0 < K ∧ ∀ ε n, (Nb g a b ε n:ℝ) ≤ K*Real.exp (n*(2*dd-Real.log 2+2*ε)) := by
  obtain ⟨K,hK⟩ := (A_a h).bddAbove_range
  refine ⟨max K 1,by positivity,fun ε n => ?_⟩
  have k : (2/9)^n*S1 g a b n ≤ K := hK ⟨n,rfl⟩
  obtain ⟨I,hI,I0,I1,I2⟩ := count_ind n fun v => Bd (ut a v) ε n ∧ Bd (ut b (ap g v)) ε n
  have lo : Real.exp (n*(g0-ε))*Real.exp (n*(g0-ε))*Nb g a b ε n ≤ S1 g a b n := by
    rw [Nb,hI,← Sw_mul]
    refine Sw_mono n fun v _ => ?_
    by_cases q : Bd (ut a v) ε n ∧ Bd (ut b (ap g v)) ε n
    · rw [I1 v q,mul_one]
      exact mul_le_mul q.1.1 q.2.1 (Real.exp_pos _).le (Nat.cast_nonneg _)
    · rw [I2 v q,mul_zero]; positivity
  have e : (2/9:ℝ)^n = Real.exp (n*(Real.log 2-2*Real.log 3)) := by
    rw [Real.exp_nat_mul,Real.exp_sub,Real.exp_log (by norm_num),two_mul,Real.exp_add,Real.exp_log (by norm_num)]
    norm_num
  have := (mul_le_mul_of_nonneg_left lo (show (0:ℝ) ≤ (2/9)^n by positivity)).trans k
  rw [e,← Real.exp_add,← mul_assoc,← Real.exp_add] at this
  have := mul_le_mul_of_nonneg_left (this.trans (le_max_left K 1)) (Real.exp_pos (n*(2*dd-Real.log 2+2*ε))).le
  rw [← mul_assoc,← Real.exp_add,show (n:ℝ)*(2*dd-Real.log 2+2*ε)+
    (n*(Real.log 2-2*Real.log 3)+(n*(g0-ε)+n*(g0-ε))) = 0 by rw [g0]; ring,Real.exp_zero,one_mul] at this
  rwa [mul_comm]

/-- In the band from some depth on. -/
lemma Ea_band {u : ℕ → List Bool} (hu : ∀ n, 0 < n → (1:ℝ) ≤ (u n).length)
    (h : Tendsto (fun n : ℕ => Real.log (u n).length/n) atTop (𝓝 g0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Bd (u n) ε n := by
  filter_upwards [h.eventually (lt_mem_nhds (show g0-ε < g0 by linarith)),
    h.eventually (gt_mem_nhds (show g0 < g0+ε by linarith)),eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have p : (0:ℝ) < (u n).length := by linarith [hu n hn]
  constructor
  · rw [← Real.le_log_iff_exp_le p]; rw [lt_div_iff₀ hn'] at h1; linarith
  · rw [← Real.log_le_iff_le_exp p]; rw [div_lt_iff₀ hn'] at h2; linarith

lemma band_a {a : Option Bool} {x : R} (h : x ∈ Ea a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Bd (ut a (ρ n x)) ε n :=
  Ea_band (fun n hn => one_ut a (by rw [DZ.Ray.length_pre]; exact hn)) h hε

lemma rate_small {m : Measure R} [IsFiniteMeasure m] {x : R} {V W : ℝ} (h : W < V)
    (hx : Tendsto (fun n : ℕ => -Real.log (m.real (Cl (ρ n x)))/n) atTop (𝓝 V)) :
    ∀ᶠ n : ℕ in atTop, m (Cl (ρ n x)) ≤ ENNReal.ofReal (Real.exp (-(n*W))) := by
  filter_upwards [hx.eventually (lt_mem_nhds h),eventually_gt_atTop 0] with n q hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases measureReal_nonneg.eq_or_lt with z | p
  · rw [← z]; exact (Real.exp_pos _).le
  · rw [← Real.log_le_iff_le_exp p]; rw [lt_div_iff₀ hn'] at q; linarith

/-- What part (b), (c) use of one element g. -/
structure Ga (g : List Bool → Bool) (a b : Option Bool) : Prop where
  lim : Tendsto (fun n => Qm (la a) (la b) g [] n) atTop (𝓝 (Ql (la a) (la b) g []))
  gd : Gd (la a) (la b) g
  ea : ∀ᵐ x ∂Qg (la a) (la b) g, x ∈ Ea a ∧ ay g x ∈ Ea b
  rate : ∀ᵐ x ∂Qg (la a) (la b) g, Tendsto (fun n : ℕ =>
    -Real.log ((Qg (la a) (la b) g).real (Cl (ρ n x)))/n) atTop (𝓝 (2*dd-Real.log 2))

lemma Cl_nil : Cl ([] : List Bool) = univ := by ext x; simp [Cl,DZ.Ray.pre]

lemma Ga.mass {g : List Bool → Bool} {a b : Option Bool} (G : Ga g a b) :
    Qg (la a) (la b) g univ = ENNReal.ofReal (Ql (la a) (la b) g []) := by
  rw [← Cl_nil,Qg_mass G.gd]; simp

lemma Ga.fin {g : List Bool → Bool} {a b : Option Bool} (G : Ga g a b) :
    IsFiniteMeasure (Qg (la a) (la b) g) := ⟨by rw [G.mass]; exact ENNReal.ofReal_lt_top⟩

/-- The lower bound for the count. -/
lemma Ga.low {g : List Bool → Bool} {a b : Option Bool} (G : Ga g a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Ql (la a) (la b) g []/2*Real.exp (n*(2*dd-Real.log 2-ε)) ≤ Nb g a b ε n := by
  have := G.fin
  set m := Qg (la a) (la b) g
  have R0 := G.gd.1 []
  let P : ℕ → List Bool → Prop := fun n v => (Bd (ut a v) ε n ∧ Bd (ut b (ap g v)) ε n) ∧
    m (Cl v) ≤ ENNReal.ofReal (Real.exp (-(n*(2*dd-Real.log 2-ε))))
  have ev : ∀ᵐ x ∂m, ∀ᶠ n in atTop, P n (ρ n x) := by
    filter_upwards [G.ea,G.rate] with x h1 h2
    have b2 := band_a h1.2 hε
    simp only [pre_ay] at b2
    filter_upwards [band_a h1.1 hε,b2,rate_small (show 2*dd-Real.log 2-ε < _ by linarith) h2] with n c1 c2 c3
      using ⟨⟨c1,c2⟩,c3⟩
  have t : Tendsto (fun n => m {x | P n (ρ n x)}) atTop (𝓝 (m univ)) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.univ
      (fun n => measurableSet_setOfPred.2 (meas_pre' n (P n))) (ev.mono fun x h => h.mono fun n q => iff_of_true q trivial)
  rw [G.mass] at t
  filter_upwards [t.eventually (lt_mem_nhds (show ENNReal.ofReal (Ql (la a) (la b) g []/2) < _ from
    (ENNReal.ofReal_lt_ofReal_iff R0).2 (by linarith)))] with n hn
  obtain ⟨I,hI,I0,I1,-⟩ := count_ind n fun v => Bd (ut a v) ε n ∧ Bd (ut b (ap g v)) ε n
  have c := cyl_bad m n (P := P n) (K := fun v => Real.exp (-(n*(2*dd-Real.log 2-ε)))*I v)
    (fun v => mul_nonneg (Real.exp_pos _).le (I0 v)) fun v _ h => by rw [I1 v h.1,mul_one]; exact h.2
  rw [Sw_mul,← hI] at c
  have c := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hn.le.trans c)
  have := mul_le_mul_of_nonneg_right c (Real.exp_pos (n*(2*dd-Real.log 2-ε))).le
  rwa [mul_right_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at this

/-- **Theorem A(b)**, for one element. -/
theorem Ga.b {g : List Bool → Bool} {a b : Option Bool} (G : Ga g a b) :
    Tendsto (fun ε => liminf (fun n : ℕ => Real.log (Nb g a b ε n)/n) atTop) (𝓝[>] 0) (𝓝 (2*dd-Real.log 2)) ∧
    Tendsto (fun ε => limsup (fun n : ℕ => Real.log (Nb g a b ε n)/n) atTop) (𝓝[>] 0) (𝓝 (2*dd-Real.log 2)) := by
  obtain ⟨K,K0,hK⟩ := Nb_up G.lim
  have R0 : 0 < Ql (la a) (la b) g []/2 := half_pos (G.gd.1 [])
  refine iter_lim (c := 2) fun ε hε η hη => ?_
  have big (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ n*η :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hη).eventually_ge_atTop c
  filter_upwards [G.low hε,big (Real.log K),big (-Real.log (Ql (la a) (la b) g []/2)),eventually_gt_atTop 0]
    with n l b1 b2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have p : (0:ℝ) < Nb g a b ε n := (mul_pos R0 (Real.exp_pos _)).trans_le l
  rw [le_div_iff₀ hn',div_le_iff₀ hn']
  have l := Real.log_le_log (mul_pos R0 (Real.exp_pos _)) l
  have u := Real.log_le_log p (hK ε n)
  rw [Real.log_mul R0.ne' (Real.exp_pos _).ne',Real.log_exp] at l
  rw [Real.log_mul K0.ne' (Real.exp_pos _).ne',Real.log_exp] at u
  constructor <;> nlinarith [mul_pos hn' hε]

/-! ### Part (c) -/

/-- Upper bound for a dimension from counts with exponent V + 2ε. -/
lemma dim_up' {A : Set R} {V : ℝ} (V0 : 0 ≤ V) (P : ℝ → ℕ → List Bool → Prop)
    (h1 : ∀ ε > 0, ∀ x ∈ A, ∀ᶠ n in atTop, P ε n (ρ n x))
    (h2 : ∀ ε > 0, ∃ K, ∀ n, (({v : List Bool | v.length = n ∧ P ε n v}.ncard : ℕ):ℝ) ≤ K*Real.exp (n*(V+2*ε))) :
    hdim A ≤ ENNReal.ofReal (V/Real.log 2) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ ε > 0, hdim A ≤ ENNReal.ofReal ((V+2*ε)/Real.log 2) := by
    intro ε hε
    obtain ⟨K,hK⟩ := h2 ε hε
    have s : A ⊆ ⋃ M : ℕ, {x | ∀ n, M ≤ n → P ε n (ρ n x)} := fun x hx =>
      mem_iUnion.2 (eventually_atTop.1 (h1 ε hε x hx))
    refine (dim_mono s).trans ?_
    rw [dim_iUnion]
    refine iSup_le fun M => ?_
    have fi (n : ℕ) : {v : List Bool | v.length = n ∧ P ε n v}.Finite :=
      (List.finite_length_eq Bool n).subset fun v h => h.1
    refine dim_up (K := K) (by positivity) (fun n => (fi n).toFinset) ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    refine ⟨fun v hv => ((fi n).mem_toFinset.1 hv).1,fun x hx => (fi n).mem_toFinset.2
      ⟨DZ.Ray.length_pre _ _,hx n hn⟩,?_⟩
    rw [← ncard_eq_toFinset_card _ (fi n),div_mul_cancel₀ _ l2.ne']
    exact hK n
  have t : Tendsto (fun ε : ℝ => ENNReal.ofReal ((V+2*ε)/Real.log 2)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (V/Real.log 2))) := by
    have : Continuous fun ε : ℝ => ENNReal.ofReal ((V+2*ε)/Real.log 2) :=
      ENNReal.continuous_ofReal.comp ((continuous_const.add (continuous_const.mul continuous_id)).div_const _)
    have := this.tendsto 0
    rw [mul_zero,add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε

/-- Lower bound for a dimension from a measure with pointwise rate V. -/
lemma dim_low' {A : Set R} (hA : MeasurableSet A) (m : Measure R) [IsFiniteMeasure m] (m0 : m univ ≠ 0) {V : ℝ}
    (V0 : 0 < V) (h1 : ∀ᵐ x ∂m, x ∈ A)
    (h2 : ∀ᵐ x ∂m, Tendsto (fun n : ℕ => -Real.log (m.real (Cl (ρ n x)))/n) atTop (𝓝 V)) :
    ENNReal.ofReal (V/Real.log 2) ≤ hdim A := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ W, 0 < W → W < V → ENNReal.ofReal (W/Real.log 2) ≤ hdim A := by
    intro W W0 hW
    let B : ℕ → Set R := fun N => A ∩ {x | ∀ n, N ≤ n → m (Cl (ρ n x)) ≤ ENNReal.ofReal (Real.exp (-(n*W)))}
    have mB (N : ℕ) : MeasurableSet (B N) := by
      refine hA.inter ?_
      have : {x : R | ∀ n, N ≤ n → m (Cl (ρ n x)) ≤ ENNReal.ofReal (Real.exp (-(n*W)))} =
          ⋂ n, {x | N ≤ n → m (Cl (ρ n x)) ≤ ENNReal.ofReal (Real.exp (-(n*W)))} := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun n => measurableSet_setOfPred.2
        (meas_pre' n fun v => N ≤ n → m (Cl v) ≤ ENNReal.ofReal (Real.exp (-(n*W))))
    obtain ⟨N,hN⟩ : ∃ N, m (B N) ≠ 0 := by
      by_contra q
      push Not at q
      refine m0 ?_
      have z := measure_iUnion_null q
      rw [← measure_union_null_iff.2 ⟨z,show m {x | x ∉ ⋃ N, B N} = 0 from ?_⟩]
      · congr 1; ext x
        exact iff_of_true (mem_univ x) (Classical.em (x ∈ ⋃ N, B N))
      · change ∀ᵐ x ∂m, x ∈ ⋃ N, B N
        filter_upwards [h1,h2] with x a1 a2
        obtain ⟨N,hN⟩ := eventually_atTop.1 (rate_small hW a2)
        exact mem_iUnion.2 ⟨N,a1,hN⟩
    refine (dim_low (mB N) m hN (div_pos W0 l2) N fun x hx n hn => ?_).trans (dim_mono inter_subset_left)
    rw [div_mul_cancel₀ _ l2.ne']
    exact hx.2 n hn
  have t : Tendsto (fun W : ℝ => ENNReal.ofReal (W/Real.log 2)) (𝓝[<] V) (𝓝 (ENNReal.ofReal (V/Real.log 2))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_id.div_const _)).tendsto V).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds V0).filter_mono nhdsWithin_le_nhds] with W h h'
    using key W h' h

lemma meas_Ea (a : Option Bool) : MeasurableSet (Ea a) :=
  measurableSet_tendsto _ fun n => meas_pre' n fun v => Real.log (ut a v).length/n

lemma meas_ay' (g : List Bool → Bool) : Measurable (ay g) := by
  have : pq [] g = ay g := by funext x i; simp [pq]
  rw [← this]; exact meas_pq [] g

/-- **Theorem A(c)**, the first dimension: dim_H E_a = d/log 2. -/
theorem dim_Ea (a : Option Bool) : hdim (Ea a) = ENNReal.ofReal (dd/Real.log 2) := by
  have d0 : 0 < dd := (Real.log_pos (by norm_num)).trans_le dd_ge
  have l3 : (3:ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
  refine le_antisymm (dim_up' d0.le (fun ε n v => Bd (ut a v) ε n) (fun ε hε x hx => band_a hx hε)
    fun ε hε => ⟨hh (rt a),fun n => ?_⟩) ?_
  · obtain ⟨I,hI,I0,I1,I2⟩ := count_ind n fun v => Bd (ut a v) ε n
    rw [hI]
    have tot : Sw n (la a) = 1 := by rw [((la_rt a).toAdd n).total n le_rfl,(la_rt a).one]
    have := Sw_mono (f := fun v => Real.exp (n*(g0-ε))/(3^n*hh (rt a))*I v) (g := la a) n fun v hv => by
      by_cases q : Bd (ut a v) ε n
      · rw [I1 v q,mul_one,la,hv]
        exact div_le_div_of_nonneg_right (q.1.trans (len_le_hh _)) (mul_pos (by positivity) (hh_pos _)).le
      · rw [I2 v q,mul_zero]; exact ((la_rt a).pos v).le
    rw [Sw_mul,tot,div_mul_eq_mul_div,div_le_one (mul_pos (by positivity) (hh_pos _))] at this
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos (-(n*(g0-ε)))).le
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,show (3:ℝ)^n = Real.exp (n*Real.log 3) by
      rw [Real.exp_nat_mul,← l3],← mul_assoc,← Real.exp_add] at this
    refine this.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hh_pos _).le
    rw [g0]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε.le]
  · obtain ⟨L,hL⟩ := exists_law' (fun v => ((la_rt a).pos v).le) (la_rt a).one (la_rt a).add
    have := hL.1
    have r := dd_la a hL
    refine dim_low' (meas_Ea a) L (by simp) d0 (r.mono fun x h => to_Ea a h) (r.mono fun x h => ?_)
    refine h.congr fun n => ?_
    rw [measureReal_def,hL.2,ENNReal.toReal_ofReal ((la_rt a).pos _).le]

/-- **Theorem A(c)**, the second dimension, for one element: dim_H(E_a ∩ g⁻¹E_b) = (2d − log 2)/log 2. -/
theorem Ga.c {g : List Bool → Bool} {a b : Option Bool} (G : Ga g a b) :
    hdim (Ea a ∩ ay g ⁻¹' Ea b) = ENNReal.ofReal ((2*dd-Real.log 2)/Real.log 2) := by
  have := G.fin
  refine le_antisymm (dim_up' dd_pos.2.le (fun ε n v => Bd (ut a v) ε n ∧ Bd (ut b (ap g v)) ε n)
    (fun ε hε x hx => ?_) fun ε _ => ?_) ?_
  · have hx2 : ay g x ∈ Ea b := hx.2
    have b2 := band_a hx2 hε
    simp only [pre_ay] at b2
    exact (band_a hx.1 hε).and b2
  · obtain ⟨K,-,hK⟩ := Nb_up G.lim
    exact ⟨K,hK ε⟩
  · refine dim_low' ((meas_Ea a).inter (meas_ay' g (meas_Ea b))) (Qg (la a) (la b) g) ?_ dd_pos.2 G.ea G.rate
    rw [G.mass]; exact (ENNReal.ofReal_pos.2 (G.gd.1 [])).ne'

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℕ} {s : Ω → List Bool → Bool}

theorem ae_Ga (S : Sgn B μ s) : ∀ᵐ ω ∂μ, ∀ a b, Ga (s ω) a b := by
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  obtain ⟨L,hL⟩ := exists_law' (fun v => ((la_rt a).pos v).le) (la_rt a).one (la_rt a).add
  obtain ⟨L',hL'⟩ := exists_law' (fun v => ((la_rt b).pos v).le) (la_rt b).one (la_rt b).add
  have q1 : (5/9:ℝ) < 2/3 := by norm_num
  have q2 : (1/2:ℝ) ≤ 5/9 := by norm_num
  filter_upwards [ae_Ql S q1 q2 (la_rt a) (la_rt b),ae_Gd S q1 q2 (la_rt a) (la_rt b),
    five_d S q1 q2 (la_rt a) (la_rt b) hL hL' (P := fun x => x ∈ Ea a) (P' := fun x => x ∈ Ea b)
      ((dd_la a hL).mono fun x h => to_Ea a h) ((dd_la b hL').mono fun x h => to_Ea b h),
    five_c S q1 q2 (la_rt a) (la_rt b) hL hL' (dd_la a hL) (dd_la b hL')] with ω h1 h2 h3 h4
  exact ⟨h1 [],h2,h3,by rw [two_mul]; exact h4⟩

lemma two_pow_mean {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) : (x+y)^p ≤ 2^(p-1)*(x^p+y^p) := by
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow x y hp

/-- **Theorem A(a), convergence in L^p** for 1 ≤ p < ∞. -/
theorem A_Lp (S : Sgn B μ s) (a b : Option Bool) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ => ∫ ω, |(2/9)^n*S1 (s ω) a b n-4/9*(hh (rt a)*hh (rt b))*Ql (la a) (la b) (s ω) []|^p ∂μ)
      atTop (𝓝 0) := by
  have q1 : (5/9:ℝ) < 2/3 := by norm_num
  have q2 : (1/2:ℝ) ≤ 5/9 := by norm_num
  have p0 : 0 ≤ p := by linarith
  set c := 4/9*(hh (rt a)*hh (rt b)) with hc
  have c0 : 0 ≤ c := by have := hh_pos (rt a); have := hh_pos (rt b); positivity
  rw [← tendsto_add_atTop_iff_nat 1]
  obtain ⟨K,hK⟩ := Qm_mom S q1 q2 (la_rt a) (la_rt b) p (μ := μ)
  have Q0 (ω : Ω) (n : ℕ) : 0 < Qm (la a) (la b) (s ω) [] n := Qm_pos (la_rt a) (la_rt b) _ _ _
  have lim : Tendsto (fun n : ℕ => 2^(p-1)*((c*(2*(3/4)^(n+1)))^p*K+
      c^p*∫ ω, |Ql (la a) (la b) (s ω) []-Qm (la a) (la b) (s ω) [] n|^p ∂μ)) atTop (𝓝 0) := by
    have t1 := (q_zero.const_mul c).rpow_const (p := p) (Or.inr p0)
    rw [mul_zero,Real.zero_rpow (by linarith)] at t1
    have := ((t1.mul_const K).add ((five_Lp S q1 q2 (la_rt a) (la_rt b) hp (μ := μ)).const_mul (c^p))).const_mul (2^(p-1))
    simpa using this
  have iR := five_moments S q1 q2 (la_rt a) (la_rt b) p (μ := μ)
  have mR := (ae_Ql S q1 q2 (la_rt a) (la_rt b) (μ := μ))
  refine squeeze_zero (fun n => integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) (fun n => ?_) lim
  have iQ : Integrable (fun ω => Qm (la a) (la b) (s ω) [] n^p) μ :=
    ((Dp_Qm (s := s) (la a) (la b) [] n).comp (·^p)).int S
  have iD : Integrable (fun ω => |Ql (la a) (la b) (s ω) []-Qm (la a) (la b) (s ω) [] n|^p) μ := by
    refine (iR.add iQ).mono' ?_ ?_
    · exact (((meas_Ql S []).sub ((Dp_Qm (s := s) (la a) (la b) [] n).fin S).1).abs.pow_const p).aestronglyMeasurable
    · filter_upwards [Ql_pos S q1 q2 (la_rt a) (la_rt b)] with ω h
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact max_pow (h []).le (Q0 ω n).le p0
  rw [← integral_const_mul]
  have e : (c*(2*(3/4)^(n+1)))^p*K ≥ ∫ ω, (c*(2*(3/4)^(n+1)))^p*Qm (la a) (la b) (s ω) [] n^p ∂μ := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hK n) (Real.rpow_nonneg (by positivity) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left e _) (Real.rpow_nonneg (by norm_num) _))
  rw [← integral_add (iQ.const_mul _) (iD.const_mul _),← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    (((iQ.const_mul _).add (iD.const_mul _)).const_mul _) (ae_of_all _ fun ω => ?_)
  dsimp only
  set q := Qm (la a) (la b) (s ω) [] n
  set r := Ql (la a) (la b) (s ω) []
  have near := S1_near (s ω) a b n
  have b1 : |(2/9)^(n+1)*S1 (s ω) a b (n+1)-c*r| ≤ c*(2*(3/4)^(n+1))*q+c*|r-q| := by
    have : c*|r-q| = |c*q-c*r| := by rw [← mul_sub,abs_mul,abs_of_nonneg c0,abs_sub_comm]
    rw [this]
    refine (abs_sub_le _ (c*q) _).trans (add_le_add_left (near.trans (le_of_eq (by ring))) _)
  refine (Real.rpow_le_rpow (abs_nonneg _) b1 p0).trans ?_
  have x0 : 0 ≤ c*(2*(3/4)^(n+1)) := by positivity
  rw [← Real.mul_rpow x0 (Q0 ω n).le,← Real.mul_rpow c0 (abs_nonneg _)]
  exact two_pow_mean (mul_nonneg x0 (Q0 ω n).le) (mul_nonneg c0 (abs_nonneg _)) hp

#print axioms Ga.b
#print axioms Ga.c
#print axioms dim_Ea
#print axioms ae_Ga
#print axioms A_Lp
end Kol.Mt
