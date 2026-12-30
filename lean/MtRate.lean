import MtBeyond
import TowLyap

/-!
# structure/matched-counts, §4: the pointwise rate of the history law λ_a

The history law of the tree with root a is dominated by a transported piece of the length law ν̃. So almost every
history has the rate d of ν̃, and the words along it grow at the rate γ₀ = log 3 − d.
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_one rt)
open DZ.Ray (R Agr Cy nm LL)
open scoped Kol.Ca

lemma pre_ofFn (x : R) (n : ℕ) : ρ n x = List.ofFn fun i : Fin n => x i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DZ.Ray.pre_succ,ih,List.ofFn_succ_last]; rfl

lemma Cl_mem {x : R} {n : ℕ} {v : List Bool} (h : v.length = n) : x ∈ Cl v ↔ ρ n x = v := by
  subst h; rfl

lemma Cl_split (m : Measure R) [IsFiniteMeasure m] (v : List Bool) :
    m.real (Cl (v++[false]))+m.real (Cl (v++[true])) = m.real (Cl v) := by
  have e (i : Bool) (x : R) : x ∈ Cl (v++[i]) ↔ x ∈ Cl v ∧ x v.length = i := by
    rw [Cl_mem (n := v.length+1) (by simp),DZ.Ray.pre_succ,Cl_mem rfl]
    constructor
    · intro h; have := List.append_inj' h rfl; exact ⟨this.1,by simpa using this.2⟩
    · rintro ⟨h,rfl⟩; rw [h]
  rw [← measureReal_union _ (meas_Cl _)]
  · congr 1; ext x
    rw [mem_union,e,e]
    cases x v.length <;> simp
  · exact Set.disjoint_left.2 fun x h1 h2 => by
      have := ((e _ x).1 h1).2.symm.trans ((e _ x).1 h2).2; cases this

/-- Domination on the cylinders of depth at least N gives absolute continuity. -/
lemma dom_ac {m m' : Measure R} [IsFiniteMeasure m] [IsProbabilityMeasure m'] (C : ℝ) (hC : 0 ≤ C) (N : ℕ)
    (h : ∀ v, N ≤ v.length → m.real (Cl v) ≤ C*m'.real (Cl v)) : m ≪ m' := by
  have all : ∀ j v, N ≤ v.length+j → m.real (Cl v) ≤ C*m'.real (Cl v) := by
    intro j
    induction j with
    | zero => exact fun v hv => h v hv
    | succ j ih =>
      intro v hv
      rw [← Cl_split m,← Cl_split m',mul_add]
      exact add_le_add (ih _ (by simp; omega)) (ih _ (by simp; omega))
  have al (v : List Bool) := all N v (by omega)
  have u0 : Cl ([] : List Bool) = univ := by ext x; simp [Cl,DZ.Ray.pre]
  have m0 : m'.real (Cl []) = 1 := by rw [u0]; exact probReal_univ
  set f : List Bool → ℝ := fun v => (C+1)*m'.real (Cl v)-m.real (Cl v) with hf
  have f0 (v : List Bool) : 0 ≤ f v := by
    have := al v; have := measureReal_nonneg (μ := m') (s := Cl v); rw [hf]; dsimp only; linarith
  have f1 : 0 < f [] := by have := al []; rw [hf]; dsimp only; rw [m0] at this ⊢; linarith
  obtain ⟨q,hq,hq'⟩ := exists_law' (la := fun v => f v/f []) (fun v => div_nonneg (f0 v) f1.le)
    (div_self f1.ne') fun v => by
      rw [← add_div]; congr 1
      have a := Cl_split m v
      have b := Cl_split m' v
      rw [hf]; dsimp only; rw [← a,← b]; ring
  have e : m+ENNReal.ofReal (f [])•q = ENNReal.ofReal (C+1)•m' := by
    have : IsFiniteMeasure (ENNReal.ofReal (f [])•q) := by have := hq; exact ⟨by
      rw [smul_apply,measure_univ,smul_eq_mul,mul_one]; exact ENNReal.ofReal_lt_top⟩
    refine DZ.Ray.ext_Cy fun n x => ?_
    rw [Cy_Cl,add_apply,smul_apply,smul_apply,hq',smul_eq_mul,smul_eq_mul,
      ← ENNReal.ofReal_mul f1.le,mul_div_cancel₀ _ f1.ne',← ofReal_measureReal (μ := m),
      ← ofReal_measureReal (μ := m'),← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add measureReal_nonneg (f0 _)]
    congr 1; rw [hf]; dsimp only; ring
  intro s hs
  have := congrArg (fun k : Measure R => k s) e
  simp only [add_apply,smul_apply,hs,smul_zero] at this
  exact (add_eq_zero.1 this).1

/-- The history p followed by the image of x under the action with signs s. -/
def pq (p : List Bool) (s : List Bool → Bool) (x : R) : R := fun i =>
  if i < p.length then p.getD i false else ay s x (i-p.length)

lemma pre_pq (p : List Bool) (s : List Bool → Bool) (x : R) (n : ℕ) :
    ρ (p.length+n) (pq p s x) = p++ap s (ρ n x) := by
  induction n with
  | zero =>
    have : ρ p.length (pq p s x) = ρ p.length (ry' p) := pre_eq.2 fun i hi => by simp [pq,ry',hi]
    rw [Nat.add_zero,this,pre_ry,show ρ 0 x = [] from rfl,ap_nil,List.append_nil]
  | succ n ih =>
    rw [← Nat.add_assoc,DZ.Ray.pre_succ,ih,← pre_ay,← pre_ay,DZ.Ray.pre_succ,← List.append_assoc]
    simp [pq]

lemma meas_pre' (n : ℕ) {β : Type*} [MeasurableSpace β] (f : List Bool → β) : Measurable fun x : R => f (ρ n x) := by
  let _ : MeasurableSpace (List Bool) := ⊤
  exact measurable_from_top.comp (measurable_to_countable' fun v => meas_pre n v)

lemma meas_pq (p : List Bool) (s : List Bool → Bool) : Measurable (pq p s) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i < p.length
  · simp only [pq,h,ite_true]; exact measurable_const
  · simp only [pq,h,ite_false,ay]
    exact (measurable_of_countable fun q : Bool × Bool => q.1 ^^ q.2).comp ((measurable_pi_apply _).prodMk
      (meas_pre' _ s))

lemma ap_inj {s : List Bool → Bool} : ∀ {v w : List Bool}, v.length = w.length → ap s v = ap s w → v = w := by
  intro v
  induction v using List.reverseRecOn with
  | nil => intro w h _; exact (List.length_eq_zero_iff.1 h.symm).symm
  | append_singleton v i ih =>
    intro w h e
    obtain rfl | ⟨w,j,rfl⟩ := List.eq_nil_or_concat' w
    · simp at h
    · rw [ap_snoc,ap_snoc] at e
      have := List.append_inj' e rfl
      have a := ih (by simpa using h) this.1
      subst a
      have := this.2
      simp only [List.cons.injEq,and_true] at this
      rw [Bool.xor_left_inj.1 this]

/-- The mass of ν̃ on pθ(v). -/
noncomputable def mt (p : List Bool) (s : List Bool → Bool) (v : List Bool) : ℝ := nm.real (Cl (p++ap s v))

lemma nm_real (n : ℕ) (x : R) : nm.real (Cl (ρ n x)) = LL (n+1) x/(2*3^n) := by
  rw [measureReal_def,← Cy_Cl,DZ.Ray.nm_Cy,ENNReal.toReal_ofReal (by positivity)]

/-- λ_a[v] ≤ 27·ν̃[pθ(v)]. -/
lemma la_mt (a : Option Bool) : ∃ p : List Bool, ∃ s : List Bool → Bool, ∀ v, la a v ≤ 27*mt p s v := by
  obtain ⟨p,lp,s,h⟩ := two_b a
  refine ⟨p,s,fun v => ?_⟩
  set x := pq p s (ry' v)
  have e1 : ρ (p.length+v.length) x = p++ap s v := by rw [pre_pq,pre_ry]
  have e2 : (LL (p.length+v.length+1) x:ℝ) = (W true (p++ap s v++[x (p.length+v.length)])).length := by
    rw [LL,DZ.Wt_eq_W,← pre_ofFn,DZ.Ray.pre_succ,e1]
  rw [mt,← e1,nm_real,e2,la]
  have h := h v (x (p.length+v.length))
  have h6 := hh_ge (rt a)
  rw [lp,pow_add,div_le_iff₀ (by have := hh_pos (rt a); positivity)]
  have k : (27:ℝ)*((W true (p++ap s v++[x (4+v.length)])).length/(2*(3^4*3^v.length)))*(3^v.length*hh (rt a)) =
      (W true (p++ap s v++[x (4+v.length)])).length*(hh (rt a)/6) := by field_simp; ring
  rw [k]
  rw [lp] at h
  have l0 : (0:ℝ) ≤ (W true (p++ap s v++[x (4+v.length)])).length := Nat.cast_nonneg _
  nlinarith [mul_nonneg l0 (sub_nonneg.2 h6)]

/-- Chebyshev on one generation. -/
lemma cyl_bad (L : Measure R) (n : ℕ) {P : List Bool → Prop}
    {K : List Bool → ℝ} (K0 : ∀ v, 0 ≤ K v) (h : ∀ v, v.length = n → P v → L (Cl v) ≤ ENNReal.ofReal (K v)) :
    L {x | P (ρ n x)} ≤ ENNReal.ofReal (Sw n K) := by
  classical
  have s : {x | P (ρ n x)} ⊆ ⋃ i : Fin n → Bool, if P (List.ofFn i) then Cl (List.ofFn i) else ∅ := by
    intro x hx
    refine mem_iUnion.2 ⟨fun i => x i,?_⟩
    rw [← pre_ofFn,ite_eq_left (show P (ρ n x) from hx)]
    exact (Cl_mem (DZ.Ray.length_pre _ _)).2 rfl
  refine (measure_mono s).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  rw [Sw_ofFn,ENNReal.ofReal_sum_of_nonneg fun i _ => K0 _]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hp
  · exact h _ (by simp) hp
  · simp

lemma law_bad {L : Measure R} {la : List Bool → ℝ} (hL : IsLaw L la) {P : ℕ → List Bool → Prop}
    {K : ℕ → List Bool → ℝ} (K0 : ∀ n v, 0 ≤ K n v) (h : ∀ n v, v.length = n → P n v → la v ≤ K n v)
    {c : ℕ → ℝ} (hc : Summable c) (hK : ∀ n, Sw n (K n) ≤ c n) : ∀ᵐ x ∂L, ∀ᶠ n in atTop, ¬P n (ρ n x) := by
  have b (n : ℕ) : L {x | P n (ρ n x)} ≤ ENNReal.ofReal (c n) :=
    (cyl_bad L n (K0 n) fun v hv hp => by rw [hL.2]; exact ENNReal.ofReal_le_ofReal (h n v hv hp)).trans
      (ENNReal.ofReal_le_ofReal (hK n))
  exact ae_eventually_notMem (ne_top_of_le_ne_top hc.tsum_ofReal_ne_top (tsum_le_tsum b))

lemma mt_sum (p : List Bool) (s : List Bool → Bool) (n : ℕ) : Sw n (mt p s) ≤ 1 := by
  have e : Sw n (mt p s) = Sw n fun v => nm.real (Cl (p++v)) := Sw_ap (fun v => nm.real (Cl (p++v))) n s
  have a : Add n fun v => nm.real (Cl (p++v)) := fun v _ => by
    dsimp only
    rw [← List.append_assoc,← List.append_assoc]; exact Cl_split nm _
  rw [e,a.total n le_rfl]
  exact measureReal_le_one

/-- **The rate of λ_a** (structure/matched-counts, §4). One constant d, the rate of ν̃, is the rate of every λ_a. -/
theorem rates : ∃ d : ℝ, Real.log (9/5) ≤ d ∧ d ≤ Real.log 2 ∧
    (∀ᵐ x ∂nm, Tendsto (fun n : ℕ => -Real.log (nm.real (Cl (ρ n x)))/n) atTop (𝓝 d)) ∧
    ∀ a L, IsLaw L (la a) → ∀ᵐ x ∂L, Tendsto (fun n : ℕ => -Real.log (la a (ρ n x))/n) atTop (𝓝 d) := by
  obtain ⟨l,hl⟩ := Kol.Tow.lyap
  have zero (c : ℝ) : Tendsto (fun n : ℕ => c/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat c
  have r0 : ∀ᵐ x ∂nm, Tendsto (fun n : ℕ => -Real.log (nm.real (Cl (ρ n x)))/n) atTop (𝓝 (Real.log 3-l)) := by
    filter_upwards [hl] with x hx
    have q : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)/n) atTop (𝓝 1) := by
      have := (zero 1).const_add 1
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n:ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have t := (((hx.comp (tendsto_add_atTop_nat 1)).mul q).const_sub (Real.log 3)).add (zero (Real.log 2))
    rw [mul_one,add_zero] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (n:ℝ) ≠ 0 := by positivity
    have n1 : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    have pL : (0:ℝ) < LL (n+1) x := by
      have h1 : 0 < LL (n+1) x := by
        rw [LL,DZ.Wt_eq_W]; exact_mod_cast Dk.one_le_W _
      exact_mod_cast h1
    rw [nm_real,Real.log_div pL.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    simp only [Function.comp_apply]
    field_simp; ring
  have r1 : ∀ a L, IsLaw L (la a) → ∀ᵐ x ∂L,
      Tendsto (fun n : ℕ => -Real.log (la a (ρ n x))/n) atTop (𝓝 (Real.log 3-l)) := by
    intro a L hL
    have := hL.1
    obtain ⟨p,s,hp⟩ := la_mt a
    have ac : L.map (pq p s) ≪ nm := by
      have : IsProbabilityMeasure (L.map (pq p s)) := 
        (Measure.isProbabilityMeasure_map_iff (meas_pq p s).aemeasurable).2 inferInstance
      refine dom_ac 27 (by norm_num) p.length fun w hw => ?_
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hw
      rw [map_measureReal_apply (meas_pq p s) (meas_Cl w)]
      rcases (pq p s ⁻¹' Cl w).eq_empty_or_nonempty with e | ⟨x,hx⟩
      · rw [e,measureReal_empty]; exact mul_nonneg (by norm_num) measureReal_nonneg
      · have hx : p++ap s (ρ n x) = w := by rw [← pre_pq]; exact (Cl_mem hn).1 hx
        have e : pq p s ⁻¹' Cl w = Cl (ρ n x) := by
          ext y
          rw [mem_preimage,Cl_mem hn,pre_pq,Cl_mem (DZ.Ray.length_pre _ _),← hx,List.append_cancel_left_eq]
          exact ⟨fun h => ap_inj (by rw [DZ.Ray.length_pre,DZ.Ray.length_pre]) h,fun h => by rw [h]⟩
        rw [e,measureReal_def,hL.2,ENNReal.toReal_ofReal ((la_rt a).pos _).le,← hx]
        exact hp _
    have g1 := ae_of_ae_map (meas_pq p s).aemeasurable (ac.ae_le r0)
    have bad : ∀ᵐ x ∂L, ∀ᶠ n : ℕ in atTop, ¬la a (ρ n x) ≤ mt p s (ρ n x)*(((n:ℝ)+1)^2)⁻¹ := by
      refine law_bad hL (P := fun n v => la a v ≤ mt p s v*(((n:ℝ)+1)^2)⁻¹)
        (K := fun n v => (((n:ℝ)+1)^2)⁻¹*mt p s v) (c := fun n => (((n:ℝ)+1)^2)⁻¹)
        (fun n v => mul_nonneg (by positivity) measureReal_nonneg) (fun n v _ h => by rw [mul_comm]; exact h) ?_
        fun n => ?_
      · have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
        simpa using this
      · rw [Sw_mul]
        exact mul_le_of_le_one_right (by positivity) (mt_sum p s n)
    filter_upwards [g1,bad] with x hx hb
    have q : Tendsto (fun n : ℕ => ((p.length+n:ℕ):ℝ)/n) atTop (𝓝 1) := by
      have := (zero p.length).const_add 1
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n:ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    have sh : Tendsto (fun n : ℕ => p.length+n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_left _ _) tendsto_id
    have t : Tendsto (fun n : ℕ => -Real.log (mt p s (ρ n x))/n) atTop (𝓝 (Real.log 3-l)) := by
      have := (hx.comp sh).mul q
      rw [mul_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have n0 : (n:ℝ) ≠ 0 := by positivity
      have n1 : ((p.length+n:ℕ):ℝ) ≠ 0 := by positivity
      simp only [Function.comp_apply]
      rw [pre_pq,div_mul_div_cancel₀ n1]; rfl
    have m0 (n : ℕ) : 0 < mt p s (ρ n x) := by have := hp (ρ n x); have := (la_rt a).pos (ρ n x); linarith
    have lo := t.sub (zero (Real.log 27))
    have hi := t.add (log_sub.const_mul 2)
    rw [sub_zero] at lo
    rw [mul_zero,add_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have := Real.log_le_log ((la_rt a).pos _) (hp (ρ n x))
      rw [Real.log_mul (by norm_num) (m0 n).ne'] at this
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    · filter_upwards [hb,eventually_gt_atTop 0] with n h hn
      have h := not_le.1 h
      have := Real.log_le_log (mul_pos (m0 n) (by positivity)) h.le
      rw [Real.log_mul (m0 n).ne' (by positivity),Real.log_inv,Real.log_pow] at this
      rw [← mul_div_assoc,← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      push_cast at this ⊢; linarith
  obtain ⟨L,hL⟩ := exists_law' (fun v => ((la_rt none).pos v).le) (la_rt none).one (la_rt none).add
  have := hL.1
  refine ⟨Real.log 3-l,?_,?_,r0,r1⟩
  · obtain ⟨x,hx⟩ := (r1 none L hL).exists
    refine ge_of_tendsto hx ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have := (la_rt none).up (by norm_num) [] (ρ n x)
    rw [List.nil_append,(la_rt none).one,mul_one,DZ.Ray.length_pre] at this
    have := Real.log_le_log ((la_rt none).pos _) this
    rw [Real.log_pow,show (5/9:ℝ) = (9/5)⁻¹ by norm_num,Real.log_inv] at this
    rw [le_div_iff₀ hn']; linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have bad : ∀ᵐ x ∂L, ∀ᶠ n : ℕ in atTop, ¬la none (ρ n x) ≤ Real.exp (-(n*(Real.log 2+ε))) := by
      refine law_bad hL (P := fun n v => la none v ≤ Real.exp (-(n*(Real.log 2+ε))))
        (K := fun n v => Real.exp (-(n*(Real.log 2+ε)))*(fun _ => 1) v) (c := fun n => (Real.exp (-ε))^n)
        (fun n v => by positivity) (fun n v _ h => by rw [mul_one]; exact h)
        (summable_geometric_of_lt_one (Real.exp_pos _).le ?_) fun n => le_of_eq ?_
      · rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      · rw [Sw_mul,Sw_one,show (2:ℝ)^n = Real.exp (n*Real.log 2) by
          rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],← Real.exp_add,← Real.exp_nat_mul]
        congr 1; ring
    obtain ⟨x,hx,hb⟩ := ((r1 none L hL).and bad).exists
    refine le_of_tendsto hx ?_
    filter_upwards [hb,eventually_gt_atTop 0] with n h hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have := Real.log_le_log (Real.exp_pos _) (not_le.1 h).le
    rw [Real.log_exp] at this
    rw [div_le_iff₀ hn']; linarith

/-- d, the pointwise rate of the length law ν̃: ν̃[x₁…x_n] = e^{-nd+o(n)} almost surely. -/
noncomputable def dd : ℝ := rates.choose
/-- γ₀ = log 3 − d. -/
noncomputable def g0 : ℝ := Real.log 3-dd
lemma dd_ge : Real.log (9/5) ≤ dd := rates.choose_spec.1
lemma dd_le : dd ≤ Real.log 2 := rates.choose_spec.2.1
/-- **(1)**, for ν̃. -/
theorem dd_nm : ∀ᵐ x ∂nm, Tendsto (fun n : ℕ => -Real.log (nm.real (Cl (ρ n x)))/n) atTop (𝓝 dd) :=
  rates.choose_spec.2.2.1
theorem dd_la (a : Option Bool) {L : Measure R} (hL : IsLaw L (la a)) :
    ∀ᵐ x ∂L, Tendsto (fun n : ℕ => -Real.log (la a (ρ n x))/n) atTop (𝓝 dd) := rates.choose_spec.2.2.2 a L hL

/-- 2d − log 2 ≥ log(81/50) > 0. -/
lemma dd_pos : Real.log (81/50) ≤ 2*dd-Real.log 2 ∧ 0 < 2*dd-Real.log 2 := by
  have e : Real.log (81/50) = 2*Real.log (9/5)-Real.log 2 := by
    rw [show (81/50:ℝ) = (9/5)^2/2 by norm_num,Real.log_div (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have p : 0 < Real.log (81/50:ℝ) := Real.log_pos (by norm_num)
  have := dd_ge
  constructor <;> linarith

/-- E_a: the histories along which the words of the tree grow at the rate γ₀. -/
def Ea (a : Option Bool) : Set R :=
  {x | Tendsto (fun n : ℕ => Real.log (ut a (ρ n x)).length/n) atTop (𝓝 g0)}

/-- The rate of λ_a gives the rate of the lengths. -/
lemma to_Ea (a : Option Bool) {x : R}
    (h : Tendsto (fun n : ℕ => -Real.log (la a (ρ n x))/n) atTop (𝓝 dd)) : x ∈ Ea a := by
  have zero (c : ℝ) : Tendsto (fun n : ℕ => c/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat c
  have hi := (h.const_sub (Real.log 3)).add (zero (Real.log (hh (rt a))))
  have lo := hi.sub (zero (Real.log 8))
  rw [add_zero] at hi lo
  rw [sub_zero] at lo
  have e (n : ℕ) (hn : 0 < n) : Real.log 3- -Real.log (la a (ρ n x))/n+Real.log (hh (rt a))/n =
      Real.log (hh (ut a (ρ n x)))/n := by
    have n0 : (n:ℝ) ≠ 0 := by positivity
    rw [la,Real.log_div (hh_pos _).ne' (mul_pos (by positivity) (hh_pos _)).ne',
      Real.log_mul (by positivity) (hh_pos _).ne',Real.log_pow,DZ.Ray.length_pre]
    field_simp; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn <;> rw [e n hn]
  · have l1 := one_ut a (v := ρ n x) (by rw [DZ.Ray.length_pre]; exact hn)
    have : hh (ut a (ρ n x)) ≤ 8*(ut a (ρ n x)).length := by
      have : ((ut a (ρ n x)).count true:ℝ) ≤ (ut a (ρ n x)).length := by exact_mod_cast List.count_le_length
      rw [hh]; linarith
    have := Real.log_le_log (hh_pos _) this
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · have l1 := one_ut a (v := ρ n x) (by rw [DZ.Ray.length_pre]; exact hn)
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (len_le_hh _)) (Nat.cast_nonneg _)

#print axioms rates
#print axioms to_Ea
end Kol.Mt
