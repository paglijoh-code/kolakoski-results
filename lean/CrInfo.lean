import CrBase
import DkWinLp
import DkSum

/-! critical-order, Proposition 3.1: the entropy as a sum over padded words. -/
namespace Kol.Cr
open Kol.CX Kol.Dk MeasureTheory Filter Topology Finset
open Real (negMulLog)
variable {t v u : List Bool} {k n : ℕ}

/-- The four-entry information of a 2 × 2 table. -/
noncomputable def info (x : Bool → Bool → ℝ) : ℝ :=
  ∑ a, negMulLog (∑ b, x a b)+∑ b, negMulLog (∑ a, x a b)-
    negMulLog (∑ a, ∑ b, x a b)-∑ a, ∑ b, negMulLog (x a b)

/-- The mutual information of the two letters next to v, times the mass of v. -/
noncomputable def Iv (v : List Bool) : ℝ := info fun a b => m (a :: (v ++ [b]))

/-- The note's constants γ. -/
noncomputable def gi : Option Bool → ℝ
  | none => 5/3*Real.log 2-Real.log 3
  | some _ => 1/2*Real.log 3-2/3*Real.log 2

lemma ent_Sw (n : ℕ) : ent n = Sw n fun w => negMulLog (m w) := by
  rw [Sw_ofFn]; rfl

/-- The second difference of the block entropy. -/
theorem second (n : ℕ) : ent (n+2)-2*ent (n+1)+ent n = -Sw n Iv := by
  have a1 : ent (n+2) = Sw n fun v => ∑ i, ∑ j, negMulLog (m (i :: (v ++ [j]))) := by
    rw [ent_Sw,Sw]
    simp only [Sw_snoc n]
    simp only [Sw_ofFn]; rw [sum_comm]
  have a2 : ent (n+1) = Sw n fun v => ∑ i, negMulLog (∑ j, m (i :: (v ++ [j]))) := by
    rw [ent_Sw,Sw]; simp only [Sw_ofFn]; rw [sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
    rw [m_stat.right (i :: List.ofFn v)]; rfl
  have a3 : ent (n+1) = Sw n fun v => ∑ j, negMulLog (∑ i, m (i :: (v ++ [j]))) := by
    rw [ent_Sw,Sw_snoc]; simp only [Sw_ofFn]
    refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
    rw [m_stat.left (List.ofFn v ++ [j])]
  have a4 : ent n = Sw n fun v => negMulLog (∑ i, ∑ j, m (i :: (v ++ [j]))) := by
    rw [ent_Sw]; simp only [Sw_ofFn]
    refine sum_congr rfl fun v _ => ?_
    rw [m_stat.left]
    congr 1
    exact sum_congr rfl fun i _ => m_stat.right (i :: List.ofFn v)
  have t : 2*ent (n+1) = ent (n+1)+ent (n+1) := by ring
  rw [t]; nth_rw 1 [a2]; rw [a3,a1,a4]
  simp only [Sw_ofFn,Iv,info,sum_add_distrib,sum_sub_distrib]; ring

lemma nl (x : ℝ) : negMulLog x = -(x*Real.log x) := by rw [negMulLog]; ring

lemma nl_half : negMulLog (1/2) = 1/2*Real.log 2 := by
  rw [nl,one_div,Real.log_inv]; ring
lemma nl_third : negMulLog (1/3) = 1/3*Real.log 3 := by
  rw [nl,one_div,Real.log_inv]; ring
lemma nl_sixth : negMulLog (1/6) = 1/6*(Real.log 2+Real.log 3) := by
  rw [nl,one_div,Real.log_inv,show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- Scaling a table scales its information. -/
lemma info_mul (q : ℝ) (x : Bool → Bool → ℝ) : info (fun a b => q*x a b) = q*info x := by
  unfold info
  simp only [← mul_sum,Real.negMulLog_mul,sum_add_distrib,← sum_mul]
  rw [sum_comm (f := fun a b => x b a)]
  ring

lemma Iv_strong (p : List Bool) : Iv (Mk p) = (1/3)^p.length*gi none := by
  obtain ⟨s,h⟩ := strong_table p
  unfold Iv
  simp only [h,info_mul]
  congr 1
  have e : (1/6:ℝ)+1/3 = 1/2 := by norm_num
  have e' : (1/3:ℝ)+1/6 = 1/2 := by norm_num
  have e1 : (1/2:ℝ)+1/2 = 1 := by norm_num
  unfold info gi
  simp only [Fintype.sum_bool]
  cases s <;> simp only [Bool.xor_self,Bool.xor_false,Bool.false_xor,Bool.true_eq_false,ite_true,
    ite_false,Bool.false_eq_true,e,e',e1,nl_half,nl_third,nl_sixth,Real.negMulLog_one] <;> ring

lemma Iv_neutral (c : Bool) (p : List Bool) : Iv (Jt [c] p) = (1/3)^p.length*gi (some c) := by
  obtain ⟨a0,b0,h⟩ := neutral_table c p
  have h' (a b : Bool) : m (a :: (Jt [c] p ++ [b])) =
      (1/3)^p.length*(if a = a0 ∧ b = b0 then 0 else 1/6) := by
    rw [h]; split_ifs <;> ring
  unfold Iv
  simp only [h',info_mul]
  congr 1
  have e : (1/6:ℝ)+1/6 = 1/3 := by norm_num
  have e2 : (1/6:ℝ)+1/3 = 1/2 := by norm_num
  have e3 : (1/3:ℝ)+1/6 = 1/2 := by norm_num
  unfold info gi
  simp only [Fintype.sum_bool]
  cases a0 <;> cases b0 <;> simp only [and_self,and_true,and_false,Bool.true_eq_false,ite_true,
    ite_false,Bool.false_eq_true,zero_add,add_zero,e,e2,e3,nl_half,nl_third,nl_sixth,
    Real.negMulLog_zero] <;> ring

lemma Iv_root (a : Option Bool) (p : List Bool) : Iv (Jt (rt a) p) = (1/3)^p.length*gi a := by
  cases a with
  | none => rw [rt,Jt_nil]; exact Iv_strong p
  | some c => exact Iv_neutral c p

lemma info_col {x : Bool → Bool → ℝ} (z : Bool) (h : ∀ i, x i z = 0) : info x = 0 := by
  unfold info
  simp only [Fintype.sum_bool]
  cases z <;> simp [h]

lemma info_row {x : Bool → Bool → ℝ} (z : Bool) (h : ∀ i, x z i = 0) : info x = 0 := by
  unfold info
  simp only [Fintype.sum_bool]
  cases z <;> simp [h]

lemma Iv_zero (h : ¬ Bi v) : Iv v = 0 := by
  rw [Bi,not_and_or] at h
  rcases h with h | h
  · obtain ⟨z,hz⟩ := not_forall.1 h
    exact info_col z fun i => m_null fun g => hz (DB.smooth_suffix (List.suffix_cons i _) g)
  · obtain ⟨z,hz⟩ := not_forall.1 h
    exact info_row z fun j => m_null fun g => hz (DB.smooth_prefix ⟨[j],rfl⟩ g)

lemma gi_pos (a : Option Bool) : 0 < gi a := by
  have h1 : 3*Real.log 3 < 5*Real.log 2 := by
    have := Real.log_lt_log (by norm_num) (show (3:ℝ)^3 < 2^5 by norm_num)
    rw [Real.log_pow,Real.log_pow] at this; exact_mod_cast this
  have h2 : 4*Real.log 2 < 3*Real.log 3 := by
    have := Real.log_lt_log (by norm_num) (show (2:ℝ)^4 < 3^3 by norm_num)
    rw [Real.log_pow,Real.log_pow] at this; exact_mod_cast this
  cases a <;> unfold gi <;> linarith

lemma Iv_cases (v : List Bool) : Iv v = 0 ∨ ∃ a p, v = Jt (rt a) p := by
  by_cases b : Bi v
  · right
    rcases bi_iff.1 b with ⟨p,rfl⟩ | ⟨c,p,rfl⟩
    · exact ⟨none,p,(Jt_nil p).symm⟩
    · exact ⟨some c,p,rfl⟩
  · exact .inl (Iv_zero b)

lemma Iv_nonneg (v : List Bool) : 0 ≤ Iv v := by
  rcases Iv_cases v with h | ⟨a,p,rfl⟩
  · exact h.ge
  · rw [Iv_root]; exact mul_nonneg (by positivity) (gi_pos a).le

lemma Jt_root_inj : Function.Injective fun x : Option Bool × List Bool => Jt (rt x.1) x.2 := by
  rintro ⟨a,p⟩ ⟨b,q⟩ e
  obtain ⟨u,v⟩ := Jt_inj (by cases a <;> simp [rt]) (by cases b <;> simp [rt]) p q e
  refine Prod.ext ?_ v
  cases a <;> cases b <;> simp_all [rt]

/-- Sums against the information are sums over the three trees. -/
lemma trees (f : List Bool → ℝ) {s : ℝ} : HasSum (fun v => Iv v*f v) s ↔
    HasSum (fun x : Option Bool × List Bool => gi x.1*((1/3)^x.2.length*f (Jt (rt x.1) x.2))) s := by
  rw [← Jt_root_inj.hasSum_iff]
  · refine iff_of_eq (congrArg (fun g => HasSum g s) (funext ?_))
    rintro ⟨a,p⟩
    change Iv (Jt (rt a) p)*f (Jt (rt a) p) = _
    rw [Iv_root]; ring
  · intro v hv
    rcases Iv_cases v with h | ⟨a,p,rfl⟩
    · rw [h,zero_mul]
    · exact (hv ⟨(a,p),rfl⟩).elim

lemma third_sum : HasSum (fun p : List Bool => (1/3:ℝ)^p.length) 3 := by
  refine words_sum (fun p => by positivity) ?_
  have e (j : ℕ) : Sw j (fun p : List Bool => (1/3:ℝ)^p.length) = (2/3)^j := by
    rw [Sw_congr j (g := fun _ => (1/3:ℝ)^j) fun p hp => by rw [hp]]
    have o : Sw j (fun _ : List Bool => (1:ℝ)) = 2^j := by simp [Sw_ofFn]
    have := Sw_mul ((1/3:ℝ)^j) (fun _ : List Bool => (1:ℝ)) j
    simp only [mul_one] at this
    rw [this,o,← mul_pow]; norm_num
  simp only [e]
  have := hasSum_geometric_of_lt_one (r := (2/3:ℝ)) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- The total information is log 2. -/
lemma Iv_total : HasSum Iv (Real.log 2) := by
  have h : HasSum (fun x : Option Bool × List Bool => gi x.1*((1/3)^x.2.length*1)) (Real.log 2) := by
    have a : HasSum gi (∑ a, gi a) := hasSum_fintype gi
    have sm : Summable fun x : Option Bool × List Bool => gi x.1*(1/3:ℝ)^x.2.length :=
      Summable.mul_of_nonneg (f := gi) (g := fun p : List Bool => (1/3:ℝ)^p.length)
        a.summable third_sum.summable (fun a => (gi_pos a).le) (fun p => by positivity)
    have := HasSum.mul a third_sum sm
    have e : (∑ a, gi a)*3 = Real.log 2 := by
      simp only [Fintype.sum_option,Fintype.sum_bool,gi]; ring
    rw [e] at this
    exact this.congr_fun fun x => by rw [mul_one]
  have := (trees fun _ => 1).2 h
  simpa using this

lemma total_nat : HasSum (fun j => Sw j Iv) (Real.log 2) := by
  have := lists_sum Iv_total.summable
  rwa [Iv_total.tsum_eq] at this

lemma ent_zero : ent 0 = 0 := by rw [ent_Sw,Sw,m_nil,Real.negMulLog_one]
lemma ent_one : ent 1 = Real.log 2 := by
  rw [ent_Sw,Sw,Fintype.sum_bool]
  simp only [Sw,m_letter,nl_half]; ring

lemma first (n : ℕ) : ent (n+1)-ent n = Real.log 2-∑ j ∈ range n, Sw j Iv := by
  induction n with
  | zero => simp [ent_zero,ent_one]
  | succ n ih => have := second n; rw [sum_range_succ]; linarith

lemma ent_nat (n : ℕ) : HasSum (fun j : ℕ => Sw j Iv*min (n:ℝ) (j+1)) (ent n) := by
  induction n with
  | zero =>
    rw [ent_zero]
    have z : HasSum (fun _ : ℕ => (0:ℝ)) 0 := hasSum_zero
    refine z.congr_fun fun j => ?_
    rw [Nat.cast_zero,min_eq_left (by positivity),mul_zero]
  | succ n ih =>
    have h : HasSum (fun j => if j ∈ range n then Sw j Iv else 0) (∑ j ∈ range n, Sw j Iv) := by
      have this : HasSum (fun j => if j ∈ range n then Sw j Iv else 0)
          (∑ j ∈ range n, if j ∈ range n then Sw j Iv else 0) :=
        hasSum_sum_of_ne_finset_zero fun j hj => ite_eq_right hj
      rwa [sum_congr rfl fun j hj => ite_eq_left hj] at this
    have h := ih.add (total_nat.sub h)
    rw [← first,add_sub_cancel] at h
    refine h.congr_fun fun j => ?_
    by_cases c : j < n
    · have : (j:ℝ)+1 ≤ n := by exact_mod_cast c
      rw [ite_eq_left (mem_range.2 c),min_eq_right (by push_cast; linarith),min_eq_right this]; ring
    · have : (n:ℝ) ≤ j := by exact_mod_cast not_lt.1 c
      rw [ite_eq_right (by simpa using c),min_eq_left (by push_cast; linarith),
        min_eq_left (by linarith)]; push_cast; ring

/-- **Proposition 3.1.** The block entropy as a sum over the roots and the paths of the trees. -/
theorem proposition_31 (n : ℕ) : HasSum (fun x : Option Bool × List Bool =>
    gi x.1*((1/3)^x.2.length*min (n:ℝ) ((Jt (rt x.1) x.2).length+1))) (ent n) := by
  refine (trees fun u => min (n:ℝ) (u.length+1)).1 (words_sum
    (fun v => mul_nonneg (Iv_nonneg v) (le_min (by positivity) (by positivity))) ?_)
  refine (ent_nat n).congr_fun fun j => ?_
  rw [mul_comm,← Sw_mul]
  exact Sw_congr j fun v hv => by rw [hv]; ring

/-- Proposition 3.1 summed over the generations: the note's Σ γ_a C_a(n). -/
theorem entropy_generations (n : ℕ) : HasSum (fun k : ℕ => (2/3:ℝ)^k*∑ a, gi a*
    Ew Pd k (fun u => min (n:ℝ) (u.length+1)) (rt a)) (ent n) := by
  have h := proposition_31 n
  have s (a : Option Bool) := h.summable.comp_injective
    (i := fun p : List Bool => (a,p)) fun p q e => (Prod.ext_iff.1 e).2
  have t := h.prod_fiberwise fun a => (s a).hasSum
  have t := t.unique (hasSum_fintype _)
  rw [t]
  have u := hasSum_sum (s := univ) fun a _ => lists_sum (s a)
  refine u.congr_fun fun k => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have e : Sw k (fun p => gi a*((1/3:ℝ)^p.length*min (n:ℝ) ((Jt (rt a) p).length+1))) =
      gi a*((1/3)^k*Sw k fun p => min (n:ℝ) ((Jt (rt a) p).length+1)) := by
    rw [← Sw_mul,← Sw_mul]
    exact Sw_congr k fun p hp => by rw [hp]
  refine Eq.trans ?_ e.symm
  rw [Sw_Ew (rt a) k fun u => min (n:ℝ) (u.length+1),show (2/3:ℝ)^k = (1/3)^k*2^k by
    rw [← mul_pow]; norm_num]
  ring

end Kol.Cr
