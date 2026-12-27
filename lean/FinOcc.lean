import FinLong
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Mul

/-! finitely-many-subsystems, Theorem 3(a), the count: a word that lies in no minimal subsystem
occurs at most C·n^α times in each word of length n of L(X_K), with one α < 1. -/
namespace Kol.FS
open List Set TT TZ OM FG DZ Function Filter Topology
variable {u w v l m r : List Bool}

/-- The number of occurrences of u in w. -/
def occ (u w : List Bool) : ℕ := w.tails.countP fun t => decide (u <+: t)

lemma occ_cons (c : Bool) (w : List Bool) :
    occ u (c :: w) = occ u w+if u <+: c :: w then 1 else 0 := by
  rw [occ,tails_cons,countP_cons]; simp [occ]

lemma occ_nil (h : u ≠ []) : occ u [] = 0 := by
  simp [occ,h]

lemma occ_le (h : u ≠ []) (w : List Bool) : occ u w ≤ w.length := by
  induction w with
  | nil => rw [occ_nil h]; exact Nat.zero_le _
  | cons c w ih => rw [occ_cons,length_cons]; split_ifs <;> omega

lemma occ_zero (h : ¬ u <:+: w) : occ u w = 0 := by
  rw [occ,countP_eq_zero]
  intro t ht q
  exact h ((of_decide_eq_true q).isInfix.trans ((mem_tails _ _).1 ht).isInfix)

/-- Occurrences in u+v lie in one part or cross the seam. -/
lemma occ_append (_h : u ≠ []) (l w : List Bool) :
    occ u (l++w) ≤ occ u l+occ u w+min l.length u.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [cons_append,occ_cons,occ_cons,length_cons]
    by_cases q : u.length ≤ l.length+1
    · have : (if u <+: c :: (l++w) then 1 else 0) ≤ if u <+: c :: l then 1 else 0 := by
        by_cases p : u <+: c :: (l++w)
        · have : u <+: c :: l := prefix_of_prefix_length_le p (l₃ := c :: (l++w))
            ⟨w,rfl⟩ (by simpa using q)
          rw [ite_eq_left (by simpa using p),ite_eq_left (by simpa using this)]
        · rw [ite_eq_right (by simpa using p)]; exact Nat.zero_le _
      omega
    · split_ifs <;> omega

/-- Remove a part in which u does not occur. -/
lemma occ_remove (h : u ≠ []) (hm : ¬ u <:+: m) :
    occ u (l++m++r) ≤ occ u l+occ u r+2*u.length := by
  have a := occ_append h l (m++r)
  have b := occ_append h m r
  rw [occ_zero hm] at b
  rw [append_assoc]
  omega

/-- The exponent: for 0 < c ≤ 1 there is α with 0 < α < 1 and 2^{1−α}(1−c)^α < 1. -/
lemma exponent {c : ℝ} (c0 : 0 < c) (c1 : c < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ (2 : ℝ)^(1-α)*(1-c)^α < 1 := by
  have p : (0 : ℝ) < 1-c := by linarith
  have cont : Continuous fun α : ℝ => (2 : ℝ)^(1-α)*(1-c)^α :=
    ((continuous_const.rpow (continuous_const.sub continuous_id) fun _ => Or.inl (by norm_num))).mul
      (continuous_const.rpow continuous_id fun _ => Or.inl p.ne')
  have at1 : (2 : ℝ)^(1-(1 : ℝ))*(1-c)^(1 : ℝ) < 1 := by
    rw [sub_self,Real.rpow_zero,Real.rpow_one]; linarith
  have ev := (cont.tendsto 1).eventually (gt_mem_nhds at1)
  obtain ⟨e,e0,he⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨1-min (e/2) (1/2),?_,?_,he ?_⟩
  · have := min_le_right (e/2) (1/2 : ℝ); linarith
  · have : 0 < min (e/2) (1/2 : ℝ) := lt_min (by linarith) (by norm_num); linarith
  · have q : 0 < min (e/2) (1/2 : ℝ) := lt_min (by linarith) (by norm_num)
    have := min_le_left (e/2) (1/2 : ℝ)
    rw [Real.dist_eq,show 1-min (e/2) (1/2)-1 = -min (e/2) (1/2 : ℝ) by ring,abs_neg,abs_of_pos q]
    linarith

lemma two_parts {α x y : ℝ} (a0 : 0 < α) (a1 : α < 1) (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
    x^α+y^α ≤ 2^(1-α)*(x+y)^α := by
  have h := (Real.concaveOn_rpow a0.le a1.le).2 (mem_Ici.2 x0) (mem_Ici.2 y0)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2*x+1/2*y = (x+y)/2 by ring,Real.div_rpow (by linarith) (by norm_num)] at h
  have e : (2 : ℝ)^(1-α) = 2/2^α := by rw [Real.rpow_sub (by norm_num),Real.rpow_one]
  rw [e]
  have : 2/2^α*(x+y)^α = 2*((x+y)^α/2^α) := by ring
  rw [this]; linarith

/-- Theorem 3(a), the count. The exponent α < 1 does not depend on u. -/
theorem theorem_three_count (fin : Finite (Ms FC.Yh)) (h : CRK) : ∃ α : ℝ, 0 < α ∧ α < 1 ∧
    ∀ u : List Bool, (∀ Y : Ms FC.Yh, u ∉ Lg Y.1) → ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Lg FC.Yh,
      (occ u w : ℝ) ≤ C*(w.length : ℝ)^α := by
  obtain ⟨D,n₀,D0,stay⟩ := long_stay fin h
  have DR : (1 : ℝ) ≤ D := by exact_mod_cast D0
  set c : ℝ := 1/(D+1)
  have c0 : 0 < c := by positivity
  have c1 : c < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨α,a0,a1,hq⟩ := exponent c0 c1
  refine ⟨α,a0,a1,fun u hu => ?_⟩
  set q := (2 : ℝ)^(1-α)*(1-c)^α
  have ne : u ≠ [] := by
    rintro rfl
    obtain ⟨A,sub,hA⟩ := exists_minSub BY.ne BY.closed BY.inv
    obtain ⟨w,hw,l⟩ := some_word hA.ne 0
    rw [length_eq_zero_iff] at l
    exact hu ⟨A,sub,hA⟩ (l ▸ hw)
  set C := (n₀ : ℝ)+2*u.length/(1-q)
  have q1 : 0 < 1-q := by linarith
  have part : 0 ≤ 2*(u.length : ℝ)/(1-q) := by positivity
  have C0 : 0 ≤ C := by positivity
  have Cq : 2*(u.length : ℝ) ≤ (1-q)*C := by
    have : (1-q)*(2*(u.length : ℝ)/(1-q)) = 2*u.length := by field_simp
    have := mul_nonneg q1.le (Nat.cast_nonneg (α := ℝ) n₀)
    rw [mul_add]; linarith
  refine ⟨C,C0,?_⟩
  suffices ∀ n, ∀ w ∈ Lg FC.Yh, w.length = n → (occ u w : ℝ) ≤ C*(w.length : ℝ)^α from
    fun w hw => this _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw e
    rcases Nat.eq_zero_or_pos w.length with z | z
    · rw [length_eq_zero_iff.1 z,occ_nil ne]; positivity
    have one : (1 : ℝ) ≤ (w.length : ℝ)^α := Real.one_le_rpow (by exact_mod_cast z) a0.le
    rcases Nat.lt_or_ge w.length n₀ with s | s
    · have a : (occ u w : ℝ) ≤ n₀ := by exact_mod_cast (occ_le ne w).trans s.le
      have b : (n₀ : ℝ) ≤ C := by change (n₀ : ℝ) ≤ n₀+_; linarith
      exact (a.trans b).trans (le_mul_of_one_le_right C0 one)
    obtain ⟨Y,m,⟨l,r,rfl⟩,hm,big⟩ := stay w hw s
    have m0 : 0 < m.length := by
      by_contra y
      rw [show m.length = 0 by omega,Nat.mul_zero] at big; omega
    have rem := occ_remove (l := l) (r := r) ne fun i => hu Y (Lg_infix i hm)
    have len : (l++m++r).length = l.length+m.length+r.length := by simp only [length_append]
    have il := ih l.length (by omega) l (Lg_infix ⟨[],m++r,by simp⟩ hw) rfl
    have ir := ih r.length (by omega) r (Lg_infix ⟨l++m,[],by simp⟩ hw) rfl
    have conc := two_parts a0 a1 (Nat.cast_nonneg (α := ℝ) l.length)
      (Nat.cast_nonneg (α := ℝ) r.length)
    have short : (l.length : ℝ)+r.length ≤ (1-c)*((l++m++r).length : ℝ) := by
      have b : ((l++m++r).length : ℝ) ≤ D*m.length := by exact_mod_cast big
      have t : ((l++m++r).length : ℝ) = l.length+m.length+r.length := by exact_mod_cast len
      have : c*((l++m++r).length : ℝ) ≤ m.length := by
        rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ m.length := Nat.cast_nonneg _
        linarith
      rw [sub_mul,one_mul]; linarith
    have pw := Real.rpow_le_rpow (by positivity) short a0.le
    rw [Real.mul_rpow (by linarith) (by positivity)] at pw
    have k1 := mul_le_mul_of_nonneg_left pw (show (0 : ℝ) ≤ 2^(1-α) by positivity)
    have k2 : (l.length : ℝ)^α+(r.length : ℝ)^α ≤ q*((l++m++r).length : ℝ)^α := by
      refine conc.trans (k1.trans (le_of_eq ?_)); change _ = 2^(1-α)*(1-c)^α*_; ring
    have k3 := mul_le_mul_of_nonneg_left k2 C0
    have k4 : 2*(u.length : ℝ) ≤ (1-q)*C*((l++m++r).length : ℝ)^α :=
      Cq.trans (le_mul_of_one_le_right (by positivity) one)
    have rem : (occ u (l++m++r) : ℝ) ≤ occ u l+occ u r+2*u.length := by exact_mod_cast rem
    have : (1-q)*C*((l++m++r).length : ℝ)^α+C*(q*((l++m++r).length : ℝ)^α) =
      C*((l++m++r).length : ℝ)^α := by ring
    rw [mul_add] at k3
    linarith

end Kol.FS
#print axioms Kol.FS.theorem_three_count
