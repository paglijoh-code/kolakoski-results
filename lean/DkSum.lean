import DkPower
import DkFork
import DkLen

/-! dekking-law, Theorem 5.2 and Corollary 5.3: power sums of the word masses. -/
namespace Kol.Dk
open Kol.CX Filter Topology Finset
variable {r : ℝ} {n k : ℕ}

theorem m_stat : Stat m where
  nonneg _ := MeasureTheory.measureReal_nonneg
  left w := by rw [Fintype.sum_bool]; exact m_left w
  right w := by rw [Fintype.sum_bool]; exact m_right w

lemma Sw_mass : ∀ n, Sw n m = 1
  | 0 => m_nil
  | n+1 => by
    rw [Sw_snoc,← Sw_mass n]
    exact Sw_congr n fun w _ => (m_stat.right w).symm

/-- S_r(n) tends to 0. -/
lemma PS_zero (hr : 1 < r) : Tendsto (PS m r) atTop (𝓝 0) := by
  have t : Tendsto (fun N : ℕ => (((1/3:ℝ)^N)^(r-1))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).rpow_const
      (p := r-1) (Or.inr (by linarith))
    rwa [Real.zero_rpow (by linarith)] at this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.1 t ε hε)
  obtain ⟨L,hL⟩ := mass_small N
  refine ⟨L,fun n hn => ?_⟩
  have h0 := PS_nonneg (r := r) m_stat n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  refine lt_of_le_of_lt ?_ ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN N le_rfl))
  calc PS m r n ≤ Sw n fun w => ((1/3:ℝ)^N)^(r-1)*m w := Sw_mono n fun w hw => by
        rcases (m_stat.nonneg w).eq_or_lt with h | h
        · rw [← h,Real.zero_rpow (by linarith)]; simp
        · have e : m w^r = m w^(r-1)*m w := by rw [Real.rpow_sub_one h.ne']; field_simp
          rw [e]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow h.le (hL w (hw ▸ hn)) (by linarith)) h.le
    _ = _ := by rw [Sw_mul,Sw_mass,mul_one]; simp

/-- The constant of the empty word. -/
noncomputable def ce (r : ℝ) : ℝ := 1-4*(1/2)^r+2*(1/3)^r+2*(1/6)^r
/-- The constant of the one-letter words. -/
noncomputable def cl (r : ℝ) : ℝ := (1/2)^r-2*(1/3)^r+(1/6)^r

/-- The two kinds of root: none is ε, some c is a letter. -/
def rt : Option Bool → List Bool
  | none => []
  | some c => [c]
noncomputable def cr' (r : ℝ) : Option Bool → ℝ
  | none => ce r
  | some _ => cl r

lemma scale (s : ℝ) (hs : 0 ≤ s) (x : ℝ) (hx : 0 ≤ x) : (s*x)^r = s^r*x^r := Real.mul_rpow hs hx

lemma gain_strong (_hr : 1 < r) (p : List Bool) : Bv m r (Mk p) = ((1/3)^p.length)^r*ce r := by
  obtain ⟨s,h⟩ := strong_table p
  have q : (0:ℝ) ≤ (1/3)^p.length := by positivity
  have c6 := scale (r := r) _ q (1/6) (by norm_num)
  have c3 := scale (r := r) _ q (1/3) (by norm_num)
  have c2 := scale (r := r) _ q (1/2) (by norm_num)
  have e1 : (1/3:ℝ)^p.length*(1/6)+(1/3)^p.length*(1/3) = (1/3)^p.length*(1/2) := by ring
  have e2 : (1/3:ℝ)^p.length*(1/3)+(1/3)^p.length*(1/6) = (1/3)^p.length*(1/2) := by ring
  have e3 : (1/3:ℝ)^p.length*(1/2)+(1/3)^p.length*(1/2) = (1/3)^p.length := by ring
  unfold Bv gain ce
  simp only [h,Fintype.sum_bool]
  cases s <;> simp only [Bool.xor_self,Bool.xor_false,Bool.false_xor,Bool.true_eq_false,ite_true,ite_false,
    Bool.false_eq_true,e1,e2,e3,c6,c3,c2] <;> ring

lemma gain_neutral (hr : 1 < r) (c : Bool) (p : List Bool) :
    Bv m r (Jt [c] p) = ((1/3)^p.length)^r*cl r := by
  obtain ⟨a0,b0,h⟩ := neutral_table c p
  have q : (0:ℝ) ≤ (1/3)^p.length := by positivity
  have z0 : (0:ℝ)^r = 0 := Real.zero_rpow (by linarith)
  have c6 := scale (r := r) _ q (1/6) (by norm_num)
  have c3 := scale (r := r) _ q (1/3) (by norm_num)
  have c2 := scale (r := r) _ q (1/2) (by norm_num)
  have e1 : (1/3:ℝ)^p.length*(1/6)+(1/3)^p.length*(1/6) = (1/3)^p.length*(1/3) := by ring
  have e2 : (1/3:ℝ)^p.length*(1/6)+(1/3)^p.length*(1/3) = (1/3)^p.length*(1/2) := by ring
  have e3 : (1/3:ℝ)^p.length*(1/3)+(1/3)^p.length*(1/6) = (1/3)^p.length*(1/2) := by ring
  unfold Bv gain cl
  simp only [h,Fintype.sum_bool]
  cases a0 <;> cases b0 <;> simp only [and_self,and_true,and_false,Bool.true_eq_false,ite_true,ite_false,
    Bool.false_eq_true,zero_add,add_zero,e1,e2,e3,z0,c6,c3,c2] <;> ring

lemma gain_root (hr : 1 < r) (a : Option Bool) (p : List Bool) :
    Bv m r (Jt (rt a) p) = ((1/3)^p.length)^r*cr' r a := by
  cases a with
  | none => rw [rt,Jt_nil]; exact gain_strong hr p
  | some c => exact gain_neutral hr c p

/-- Only bispecial words contribute. -/
lemma gain_zero (hr : 1 < r) {v : List Bool} (h : ¬ Bi v) : Bv m r v = 0 := by
  rw [Bi,not_and_or] at h
  rcases h with h | h
  · obtain ⟨z,hz⟩ := not_forall.1 h
    refine gain_col hr (!z) fun j hj i => m_null fun g => ?_
    have : j = z := by cases j <;> cases z <;> simp_all
    subst this
    exact hz (DB.smooth_suffix (List.suffix_cons i _) g)
  · obtain ⟨z,hz⟩ := not_forall.1 h
    refine gain_row hr (!z) fun i hi j => m_null fun g => ?_
    have : i = z := by cases i <;> cases z <;> simp_all
    subst this
    exact hz (DB.smooth_prefix ⟨[j],rfl⟩ g)

/-- Positive part of |u|+1-n. -/
noncomputable def pp (n : ℕ) (u : List Bool) : ℝ := max ((u.length:ℝ)+1-n) 0

/-- **Theorem 5.2**, summed over the roots a and the paths p of the three trees. -/
theorem theorem_52 (hr : 1 < r) (n : ℕ) : HasSum (fun x : Option Bool × List Bool =>
    cr' r x.1*(((1/3)^x.2.length)^r*pp n (Jt (rt x.1) x.2))) (PS m r n) := by
  obtain ⟨-,L,-,l,h⟩ := proposition_51 m_stat hr
  obtain rfl := tendsto_nhds_unique l (PS_zero hr)
  have h := h n
  rw [sub_zero] at h
  have inj : Function.Injective fun x : Option Bool × List Bool => Jt (rt x.1) x.2 := by
    rintro ⟨a,p⟩ ⟨b,q⟩ e
    obtain ⟨u,v⟩ := Jt_inj (by cases a <;> simp [rt]) (by cases b <;> simp [rt]) p q e
    refine Prod.ext ?_ v
    cases a <;> cases b <;> simp_all [rt]
  rw [← inj.hasSum_iff] at h
  · refine h.congr_fun ?_
    rintro ⟨a,p⟩
    change _ = pp n (Jt (rt a) p)*Bv m r (Jt (rt a) p)
    rw [gain_root hr]; ring
  · intro v hv
    rw [gain_zero hr,mul_zero]
    intro b
    rcases bi_iff.1 b with ⟨p,rfl⟩ | ⟨c,p,rfl⟩
    · exact hv ⟨(none,p),Jt_nil p⟩
    · exact hv ⟨(some c,p),rfl⟩

lemma ce_pos (hr : 1 < r) : 0 < ce r := by
  have k := gain_strong hr []
  have : 0 < Bv m r (Mk []) := gain_pos (fun _ _ => m_stat.nonneg _) hr (a := true) (b := false)
    (i := true) (c := true) (d := false) (by decide)
    (by change 0 < m [true,true]; rw [m_two]; simp)
    (by change 0 < m [false,true]; rw [m_two]; simp) (by decide)
    (by change 0 < m [true,false]; rw [m_two]; simp)
  rw [k] at this; simpa using this

lemma cl_pos (hr : 1 < r) : 0 < cl r := by
  have k := gain_neutral hr true []
  have : 0 < Bv m r (Jt [true] []) := gain_pos (fun _ _ => m_stat.nonneg _) hr (a := true) (b := false)
    (i := false) (c := false) (d := true) (by decide)
    (by change 0 < m [true,true,false]; rw [m_three]; simp)
    (by change 0 < m [false,true,false]; rw [m_three]; simp) (by decide)
    (by change 0 < m [false,true,true]; rw [m_three]; simp)
  rw [k] at this; simpa using this

/-! ### Generations -/

/-- The sum over generation k. -/
noncomputable def Gn (n : ℕ) (a : Option Bool) (k : ℕ) : ℝ := Sw k fun p => pp n (Jt (rt a) p)

lemma lists_sum {f : List Bool → ℝ} (h : Summable f) : HasSum (fun k => Sw k f) (∑' p, f p) := by
  have h := h.hasSum
  rw [← (List.equivSigmaTuple (α := Bool)).symm.hasSum_iff] at h
  refine h.sigma fun k => ?_
  rw [Sw_ofFn]; exact hasSum_fintype _

/-- **Theorem 5.2**, (5.1): summed over the generations. -/
theorem formula_51 (hr : 1 < r) (n : ℕ) : HasSum (fun k : ℕ => ((1/3:ℝ)^r)^k*
    (ce r*Gn n none k+cl r*(Gn n (some true) k+Gn n (some false) k))) (PS m r n) := by
  have h := theorem_52 hr n
  have s (a : Option Bool) : Summable fun p => cr' r a*(((1/3)^p.length)^r*pp n (Jt (rt a) p)) :=
    h.summable.comp_injective (i := fun p => (a,p)) fun p q e => (Prod.ext_iff.1 e).2
  have t := h.prod_fiberwise fun a => (s a).hasSum
  have t := t.unique (hasSum_fintype _)
  rw [t]
  have u := hasSum_sum (s := univ) fun a _ => lists_sum (s a)
  refine u.congr_fun fun k => ?_
  have e (a : Option Bool) : Sw k (fun p => cr' r a*(((1/3)^p.length)^r*pp n (Jt (rt a) p))) =
      ((1/3:ℝ)^r)^k*(cr' r a*Gn n a k) := by
    rw [Gn,← Sw_mul,← Sw_mul]
    refine Sw_congr k fun p hp => ?_
    rw [hp,← Real.rpow_natCast ((1/3:ℝ)^r),← Real.rpow_mul (by norm_num),mul_comm r,
      Real.rpow_mul (by norm_num),Real.rpow_natCast]; ring
  refine Eq.trans ?_ (sum_congr rfl fun a _ => e a).symm
  simp only [Fintype.sum_option,Fintype.sum_bool,cr']; ring

/-! ### Corollary 5.3 -/

lemma Pd_flip (u : List Bool) : Pd false u = (Pd true u).map (!·) := by
  rw [Pd_eq,Pd_eq]
  simp only [List.map_cons,List.map_append,Bool.false_xor,Bool.true_xor,List.map_nil]
  rw [E_not_map]
  cases u.length.bodd <;> simp [Function.comp_def]

lemma count_flip (u : List Bool) : (Pd true u).count true+(Pd false u).count true = valsum u+2 := by
  rw [Pd_flip,← length_Pd true u,← List.count_true_add_count_false (Pd true u)]
  congr 1
  have := List.count_map_of_injective (Pd true u) (!·) Bool.not_injective false
  simpa using this

/-- The number of letters and of 2s in generation k. -/
lemma gen_step (t : List Bool) (k : ℕ) :
    Sw (k+1) (fun p => ((Jt t p).count true:ℝ)) = Sw (k+1) (fun p => ((Jt t p).length:ℝ))/2 ∧
    Sw (k+1) (fun p => ((Jt t p).length:ℝ)) =
      2*Sw k (fun p => ((Jt t p).length:ℝ))+2*Sw k (fun p => ((Jt t p).count true:ℝ))+4*2^k := by
  have o : Sw k (fun _ : List Bool => (1:ℝ)) = 2^k := by simp [Sw_ofFn]
  have l : Sw (k+1) (fun p => ((Jt t p).length:ℝ)) =
      2*Sw k (fun p => ((Jt t p).length:ℝ))+2*Sw k (fun p => ((Jt t p).count true:ℝ))+4*2^k := by
    rw [← o,← Sw_mul,← Sw_mul,← Sw_mul,← Sw_add,← Sw_add,Sw,Fintype.sum_bool,← Sw_add]
    refine Sw_congr k fun p _ => ?_
    simp only [Jt,length_Pd,valsum_eq]; push_cast; ring
  refine ⟨?_,l⟩
  rw [l,← o,← Sw_mul,← Sw_mul,← Sw_mul,← Sw_add,← Sw_add,div_eq_inv_mul,← Sw_mul,Sw,
    Fintype.sum_bool,← Sw_add]
  refine Sw_congr k fun p _ => ?_
  have := count_flip (Jt t p)
  rw [valsum_eq] at this
  have c : (((Pd true (Jt t p)).count true:ℝ)+(Pd false (Jt t p)).count true) =
    (Jt t p).length+(Jt t p).count true+2 := by exact_mod_cast this
  simp only [Jt]; rw [c]; ring

/-- **(5.2)**, first sum. -/
theorem sum_strong : ∀ k, Sw k (fun p => ((Mk p).length+4:ℝ)) = 4*3^k := by
  have o (k) : Sw k (fun _ : List Bool => (4:ℝ)) = 4*2^k := by simp [Sw_ofFn]; ring
  have h : ∀ k, Sw k (fun p => ((Jt [] p).length:ℝ))+4*2^k = 4*3^k ∧
      Sw k (fun p => ((Jt [] p).count true:ℝ)) = Sw k (fun p => ((Jt [] p).length:ℝ))/2 := by
    intro k
    induction k with
    | zero => simp [Sw,Jt]
    | succ k ih =>
      refine ⟨?_,(gen_step [] k).1⟩
      rw [(gen_step [] k).2,ih.2,pow_succ,pow_succ]; linarith [ih.1]
  intro k
  rw [Sw_add,o,← (h k).1]; simp only [Jt_nil]

/-- **(5.2)**, second sum. -/
theorem sum_neutral (k : ℕ) : Sw k (fun p => ((Jt [true] p).length+4:ℝ))+
    Sw k (fun p => ((Jt [false] p).length+4:ℝ)) = 10*3^k := by
  have o (k) : Sw k (fun _ : List Bool => (4:ℝ)) = 4*2^k := by simp [Sw_ofFn]; ring
  have h : ∀ k, Sw k (fun p => ((Jt [true] p).length:ℝ))+Sw k (fun p => ((Jt [false] p).length:ℝ))+
      8*2^k = 10*3^k ∧
      Sw k (fun p => ((Jt [true] p).count true:ℝ))+Sw k (fun p => ((Jt [false] p).count true:ℝ)) =
      (Sw k (fun p => ((Jt [true] p).length:ℝ))+Sw k (fun p => ((Jt [false] p).length:ℝ)))/2 := by
    intro k
    induction k with
    | zero => simp [Sw,Jt]; norm_num
    | succ k ih =>
      refine ⟨?_,?_⟩
      · rw [(gen_step [true] k).2,(gen_step [false] k).2,pow_succ,pow_succ]; linarith [ih.1,ih.2]
      · rw [(gen_step [true] k).1,(gen_step [false] k).1]; ring
  rw [Sw_add,Sw_add,o]; linarith [(h k).1]

lemma len_gen (t : List Bool) : ∀ p, 2*p.length ≤ (Jt t p).length
  | [] => by simp
  | e :: p => by
    have := len_gen t p
    rw [Jt,length_Pd,valsum_eq,List.length_cons]; omega

/-- Late generations: the positive part can be dropped. -/
lemma late_gen (t : List Bool) (hk : n ≤ 2*k+1) :
    Sw k (fun p => pp n (Jt t p)) = Sw k (fun p => ((Jt t p).length+4:ℝ))-(n+3)*2^k := by
  have o : Sw k (fun _ : List Bool => -((n:ℝ)+3)) = -((n+3)*2^k) := by simp [Sw_ofFn]; ring
  rw [sub_eq_add_neg,← o,← Sw_add]
  refine Sw_congr k fun p hp => ?_
  have := len_gen t p
  have : (n:ℝ) ≤ (Jt t p).length+1 := by exact_mod_cast (by omega : n ≤ (Jt t p).length+1)
  rw [pp,max_eq_left (by linarith)]; ring

/-- **Corollary 5.3**, (5.3): S_r(n) is a finite sum plus a closed form. -/
theorem corollary_53 (hr : 1 < r) (n : ℕ) : PS m r n =
    ∑ k ∈ range (n/2), ((1/3:ℝ)^r)^k*(ce r*Gn n none k+cl r*(Gn n (some true) k+Gn n (some false) k))+
    (ce r*(4*(3*(1/3:ℝ)^r)^(n/2)/(1-3*(1/3:ℝ)^r)-(n+3)*(2*(1/3:ℝ)^r)^(n/2)/(1-2*(1/3:ℝ)^r))+
     cl r*(10*(3*(1/3:ℝ)^r)^(n/2)/(1-3*(1/3:ℝ)^r)-2*(n+3)*(2*(1/3:ℝ)^r)^(n/2)/(1-2*(1/3:ℝ)^r))) := by
  have h := (hasSum_nat_add_iff' (n/2)).2 (formula_51 hr n)
  set t := (1/3:ℝ)^r
  have t0 : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have t1 : t < 1/3 := by
    have := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/3) (by norm_num) hr
    rwa [Real.rpow_one] at this
  have g3 := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 3*t) (by linarith)).mul_left
    ((3*t)^(n/2)*(4*ce r+10*cl r))
  have g2 := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 2*t) (by linarith)).mul_left
    ((2*t)^(n/2)*(n+3)*(ce r+2*cl r))
  have e (k : ℕ) : t^(k+n/2)*(ce r*Gn n none (k+n/2)+cl r*(Gn n (some true) (k+n/2)+
      Gn n (some false) (k+n/2))) = (3*t)^(n/2)*(4*ce r+10*cl r)*(3*t)^k-
      (2*t)^(n/2)*(n+3)*(ce r+2*cl r)*(2*t)^k := by
    have l : n ≤ 2*(k+n/2)+1 := by omega
    have a := sum_strong (k+n/2)
    have b := sum_neutral (k+n/2)
    simp only [Gn,rt,late_gen _ l]
    simp only [Jt_nil]
    simp only [mul_pow,pow_add] at a b ⊢
    linear_combination t^k*t^(n/2)*(ce r*a+cl r*b)
  simp only [e] at h
  have := h.unique (g3.sub g2)
  simp only [div_eq_mul_inv]
  linear_combination this

/-! ### The values for r = 2 -/

lemma lens : (∀ p : Bool, (Jt [] [p]).length = 2) ∧ (∀ p q : Bool, (Jt [] [p,q]).length = 5) ∧
    (∀ p : Bool, (Jt [true] [p]).length = 4) ∧ (∀ p : Bool, (Jt [false] [p]).length = 3) ∧
    (∀ p q : Bool, (Jt [true] [p,q]).length = 8) ∧
    (∀ p q : Bool, (Jt [false] [p,q]).length = if q then 7 else 6) := by decide

/-- **Theorem B**, the values of S_2(n) for n = 1, …, 6. -/
theorem values : PS m 2 1 = 1/2 ∧ PS m 2 2 = 5/18 ∧ PS m 2 3 = 1/6 ∧ PS m 2 4 = 19/162 ∧
    PS m 2 5 = 13/162 ∧ PS m 2 6 = 1/18 := by
  obtain ⟨a1,a2,b1,c1,b2,c2⟩ := lens
  have t : (1/3:ℝ)^(2:ℝ) = 1/9 := by rw [Real.rpow_two]; norm_num
  have e : ce 2 = 5/18 := by unfold ce; simp only [Real.rpow_two]; norm_num
  have l : cl 2 = 1/18 := by unfold cl; simp only [Real.rpow_two]; norm_num
  have z (u : List Bool) : (Jt u []).length = u.length := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rw [corollary_53 (by norm_num),t,e,l] <;>
    norm_num [sum_range_succ,Gn,Sw,rt,pp,a1,a2,b1,b2,c1,c2,z]

end Kol.Dk
#print axioms Kol.Dk.theorem_52
#print axioms Kol.Dk.formula_51
#print axioms Kol.Dk.corollary_53
#print axioms Kol.Dk.values
#print axioms Kol.Dk.cl_pos
#print axioms Kol.Dk.ce_pos
