import RgUnif

/-!
# structure/decoding-group-random-elements, §§9.3–9.4: the uniform law for every k, and Theorem M

E C(F_n,k) = (2n)^{k−1}(1 + O_k(1/n)), and under the k-tilted law the vector of split depths is uniform
on {0, …, n−1}^{k−1} up to total variation O_k(1/n).
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

/-! ### Sets that meet an octet twice -/

/-- C(8B, m+1) in terms of the C(B, l). -/
lemma ch_oct (m : ℕ) : ∃ c : ℕ → ℕ, ∀ B : ℕ, (8*B).choose (m+1) =
    8^(m+1)*B.choose (m+1)+∑ j ∈ range m, c j*B.choose (j+1) := by
  let W : Polynomial ℕ := 8+28*Polynomial.X+56*Polynomial.X^2+70*Polynomial.X^3+56*Polynomial.X^4+
    28*Polynomial.X^5+8*Polynomial.X^6+Polynomial.X^7
  have hW : (1+Polynomial.X : Polynomial ℕ)^8 = 1+Polynomial.X*W := by
    show _ = 1+Polynomial.X*(8+28*Polynomial.X+56*Polynomial.X^2+70*Polynomial.X^3+56*Polynomial.X^4+
      28*Polynomial.X^5+8*Polynomial.X^6+Polynomial.X^7)
    ring
  have W0 : W.coeff 0 = 8 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    show (8+28*Polynomial.X+56*Polynomial.X^2+70*Polynomial.X^3+56*Polynomial.X^4+
      28*Polynomial.X^5+8*Polynomial.X^6+Polynomial.X^7 : Polynomial ℕ).eval 0 = 8
    simp
  let c : ℕ → ℕ := fun l => (Polynomial.X^l*W^l).coeff (m+1)
  have c0 : c 0 = 0 := by
    show (Polynomial.X^0*W^0).coeff (m+1) = 0
    rw [pow_zero,pow_zero,one_mul,Polynomial.coeff_one,ite_eq_right (Nat.succ_ne_zero m)]
  have ct : c (m+1) = 8^(m+1) := by
    show (Polynomial.X^(m+1)*W^(m+1)).coeff (m+1) = _
    have := Polynomial.coeff_X_pow_mul (W^(m+1)) (m+1) 0
    rw [Nat.zero_add] at this
    rw [this,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero,W0]
  have cb : ∀ l, m+1 < l → c l = 0 := fun l h => by
    show (Polynomial.X^l*W^l).coeff (m+1) = 0
    rw [Polynomial.coeff_X_pow_mul',ite_eq_right (not_le.2 h)]
  refine ⟨fun j => c (j+1),fun B => ?_⟩
  have a : (8*B).choose (m+1) = ∑ l ∈ range (B+1), c l*B.choose l := by
    have q := Polynomial.coeff_one_add_X_pow ℕ (8*B) (m+1)
    rw [Nat.cast_id] at q
    rw [← q,pow_mul,hW,add_comm,add_pow,Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun l _ => ?_
    rw [one_pow,mul_one,mul_pow,← Polynomial.C_eq_natCast,Polynomial.coeff_mul_C]
    rfl
  have b : ∑ l ∈ range (B+1), c l*B.choose l = ∑ l ∈ range (m+2), c l*B.choose l := by
    rw [sum_subset (range_mono (show B+1 ≤ B+m+2 by omega)) fun l _ h => by
        rw [Nat.choose_eq_zero_of_lt (by simp at h; omega),mul_zero],
      ← sum_subset (range_mono (show m+2 ≤ B+m+2 by omega)) fun l _ h => by
        rw [cb l (by simp at h; omega),zero_mul]]
  rw [a,b,sum_range_succ,sum_range_succ',c0,ct]; ring

/-- E C(F_n, m+1). -/
noncomputable def Pm (n m : ℕ) : ℝ := Ex n fun g => ((fx n g).choose (m+1):ℝ)

lemma Su_nonneg (r m : ℕ) : 0 ≤ Su r m := by
  have := Sv_mono (r := r) m (f := fun _ => 0) fun s _ _ => mv_nonneg (3+r) s
  rwa [Sv_zero] at this
lemma S_le (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℕ, 1 ≤ r → Su r m ≤ K*r^m := by
  refine ⟨2^m+2^(4*m+1)*(3*m^2),by positivity,fun r h => ?_⟩
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast h
  have a := S_bound r m
  have b : |Su r m-(2*r)^m| ≤ r*|Su r m-(2*r)^m| := le_mul_of_one_le_left (abs_nonneg _) r1
  have c := (le_abs_self _).trans (b.trans a)
  rw [mul_pow] at c
  linarith
lemma Pm_eq (m : ℕ) : ∃ c : ℕ → ℝ, (∀ j, 0 ≤ c j) ∧ ∀ r, Pm (3+r) m = Su r m+∑ j ∈ range m, c j*Su r j := by
  obtain ⟨c,hc⟩ := ch_oct m
  refine ⟨fun j => c j/8^(j+1),fun j => by positivity,fun r => ?_⟩
  have s : ∀ m, Su r m = Ex (3+r) fun g => (Ts g r m:ℝ) := Sv_mv (3+r) r
  have e : Pm (3+r) m = Ex (3+r) fun g => (Ts g r m:ℝ)+∑ j ∈ range m, c j/8^(j+1)*(Ts g r j:ℝ) :=
    Ex_congr fun g hg => by
      obtain ⟨B,b,t⟩ := Ts_oct hg
      rw [b,hc,t]
      push_cast
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [t]; push_cast
      field_simp
  rw [e,Ex_add,← s]
  congr 1
  unfold Ex
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [s j]
  unfold Ex
  rw [← mul_sum,mul_div_assoc]

lemma bern {N : ℕ} (hN : 4 ≤ N) (m c : ℕ) (hc : c ≤ 2*N) : 1-(c:ℝ)*m/N ≤ (((N:ℝ)-c)/N)^m := by
  have N0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc' : (c:ℝ) ≤ 2*N := by exact_mod_cast hc
  have := one_add_mul_le_pow (show (-2:ℝ) ≤ -(c/N) by
    rw [neg_le_neg_iff,div_le_iff₀ N0]; exact hc') m
  rw [show ((N:ℝ)-c)/N = 1+-(c/N) by field_simp; ring]
  refine le_trans (le_of_eq ?_) this
  ring

/-- **Corollary (uniform law)**: E C(F_n, k) = (2n)^{k−1}(1 + O_k(1/n)), here with k = m + 1. -/
theorem corollary_L_uniform (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 4 ≤ n →
    |Pm n m/(2*n)^m-1| ≤ K/n := by
  obtain ⟨c,c0,hc⟩ := Pm_eq m
  choose D D0 hD using S_le
  refine ⟨4*(2^(4*m+1)*(3*m^2))+2^m*(3*m)+∑ j ∈ range m, c j*D j,by
    have := sum_nonneg fun j (_ : j ∈ range m) => mul_nonneg (c0 j) (D0 j)
    positivity,fun n hn => ?_⟩
  obtain ⟨r,rfl⟩ : ∃ r, n = 3+r := ⟨n-3,by omega⟩
  have hr : 1 ≤ r := by omega
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  have cast : ((3+r:ℕ):ℝ) = 3+r := by push_cast; ring
  set N : ℝ := ((3+r:ℕ):ℝ) with hNd
  have N1 : 1 ≤ N := by rw [cast]; linarith
  have N0 : 0 < N := by linarith
  have rN : (r:ℝ) ≤ N := by rw [cast]; linarith
  have Nr : N ≤ 4*r := by rw [cast]; linarith
  have q : (r:ℝ)^m ≤ N^m := pow_le_pow_left₀ r0.le rN m
  have t1 : |Su r m-(2*r)^m| ≤ 4*(2^(4*m+1)*(3*m^2))*(N^m/N) := by
    have := S_bound r m
    have h2 : N*|Su r m-(2*r)^m| ≤ 4*(2^(4*m+1)*(3*m^2)*r^m) :=
      (mul_le_mul_of_nonneg_right Nr (abs_nonneg _)).trans (by linarith)
    have h3 : (2:ℝ)^(4*m+1)*(3*m^2)*r^m ≤ 2^(4*m+1)*(3*m^2)*N^m :=
      mul_le_mul_of_nonneg_left q (by positivity)
    rw [← mul_div_assoc,le_div_iff₀ N0]
    linarith
  have t2 : |(2*r:ℝ)^m-(2*N)^m| ≤ 2^m*(3*m)*(N^m/N) := by
    have b := bern hn m 3 (by omega)
    rw [← hNd,div_pow,le_div_iff₀ (by positivity)] at b
    have e : N-((3:ℕ):ℝ) = r := by rw [cast]; push_cast; ring
    rw [e] at b
    rw [mul_pow,mul_pow,← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^m),
      abs_of_nonpos (by linarith),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (1-((3:ℕ):ℝ)*m/N)*N^m = N^m-3*m*(N^m/N) := by push_cast; ring
    linarith
  have t3 : |∑ j ∈ range m, c j*Su r j| ≤ (∑ j ∈ range m, c j*D j)*(N^m/N) := by
    rw [abs_of_nonneg (sum_nonneg fun j _ => mul_nonneg (c0 j) (Su_nonneg r j)),sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hD j r hr).trans (mul_le_mul_of_nonneg_left ?_ (D0 j))) (c0 j)
    rw [le_div_iff₀ N0]
    calc (r:ℝ)^j*N ≤ N^j*N := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0.le rN j) N0.le
      _ = N^(j+1) := (pow_succ _ _).symm
      _ ≤ N^m := pow_le_pow_right₀ N1 (mem_range.1 hj)
  have tt : |Pm (3+r) m-(2*N)^m| ≤ (4*(2^(4*m+1)*(3*m^2))+2^m*(3*m)+∑ j ∈ range m, c j*D j)*(N^m/N) := by
    rw [hc,show Su r m+∑ j ∈ range m, c j*Su r j-(2*N)^m =
      (Su r m-(2*r)^m)+((2*r)^m-(2*N)^m)+∑ j ∈ range m, c j*Su r j by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add t1 t2) t3
  have P0 : (0:ℝ) < (2*N)^m := by positivity
  rw [show Pm (3+r) m/(2*N)^m-1 = (Pm (3+r) m-(2*N)^m)/(2*N)^m by field_simp,abs_div,abs_of_pos P0,
    div_le_iff₀ P0]
  refine tt.trans ?_
  have K0 : 0 ≤ 4*(2^(4*m+1)*(3*(m:ℝ)^2))+2^m*(3*m)+∑ j ∈ range m, c j*D j := by
    have := sum_nonneg fun j (_ : j ∈ range m) => mul_nonneg (c0 j) (D0 j)
    positivity
  have h2 : (1:ℝ) ≤ 2^m := one_le_pow₀ one_le_two
  rw [mul_pow,div_mul_eq_mul_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ K0) N0.le
  exact le_mul_of_one_le_left (by positivity) h2

/-! ### Theorem M -/

open Classical in
lemma big_bound (n : ℕ) : ∀ m, n*Sv n m (fun s => if ∀ x ∈ s, x+4 ≤ n then (0:ℝ) else 1) ≤ 3*m*n^m
  | 0 => by simp [Sv]
  | m+1 => by
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have a : Sv n (m+1) (fun s => if ∀ x ∈ s, x+4 ≤ n then (0:ℝ) else 1) ≤
        n*Sv n m (fun s => if ∀ x ∈ s, x+4 ≤ n then (0:ℝ) else 1)+3*n^m := by
      show ∑ a ∈ range n, Sv n m (fun s => if ∀ x ∈ a::s, x+4 ≤ n then (0:ℝ) else 1) ≤ _
      calc _ ≤ ∑ a ∈ range n, Sv n m fun s => (if ∀ x ∈ s, x+4 ≤ n then (0:ℝ) else 1)+
              if a+4 ≤ n then 0 else 1 := sum_le_sum fun a _ => Sv_mono m fun s _ _ => by
            by_cases h : ∀ x ∈ s, x+4 ≤ n
            · by_cases h' : a+4 ≤ n
              · rw [ite_eq_left (by simpa using ⟨h',h⟩),ite_eq_left h,ite_eq_left h',add_zero]
              · rw [ite_eq_left h,ite_eq_right h',zero_add]; split_ifs <;> norm_num
            · rw [ite_eq_right h]; split_ifs <;> norm_num
        _ = n*Sv n m (fun s => if ∀ x ∈ s, x+4 ≤ n then (0:ℝ) else 1)+
              n^m*∑ a ∈ range n, if a+4 ≤ n then (0:ℝ) else 1 := by
            simp only [Sv_add,Sv_const]
            rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_sum]
        _ ≤ _ := by
            have : ∑ a ∈ range n, (if a+4 ≤ n then (0:ℝ) else 1) ≤ 3 := by
              rw [sum_congr rfl fun a _ => (ite_not (a+4 ≤ n) (1:ℝ) 0).symm,sum_boole]
              have : #{a ∈ range n | ¬a+4 ≤ n} ≤ #(Finset.Ico (n-3) n) := card_le_card fun a ha => by
                simp only [mem_filter,mem_range,mem_Ico] at ha ⊢; omega
              rw [Nat.card_Ico] at this
              exact_mod_cast this.trans (by omega)
            have := mul_le_mul_of_nonneg_left this (pow_nonneg n0 m)
            linarith
    have b := mul_le_mul_of_nonneg_left a n0
    have c := mul_le_mul_of_nonneg_left (big_bound n m) n0
    have q : (n:ℝ)^(m+1) = n^m*n := pow_succ _ _
    rw [q]; push_cast; linarith

/-- The list of a vector. -/
def vl {m n : ℕ} (e : Fin m → Fin n) : List ℕ := List.ofFn fun i => (e i).val
/-- **The k-tilted law of the split depths**, k = m + 1: the probability of D = e when a pair (g, k-set of
fixed leaves of g) is chosen uniformly. -/
noncomputable def tl (n m : ℕ) (e : Fin m → Fin n) : ℝ := Ex n (Rn n (vl e))/Pm n m

lemma tl_nonneg (n m : ℕ) (e : Fin m → Fin n) : 0 ≤ tl n m e :=
  div_nonneg (mv_nonneg _ _) (Ex_nonneg fun _ _ => Nat.cast_nonneg _)
lemma tl_sum (n m : ℕ) : ∑ e, tl n m e = Pm n m/Pm n m := by
  unfold tl
  rw [← sum_div]
  congr 1
  exact (Sv_fin n m (mv n)).symm.trans (Sv_full n m)
lemma tl_le (n m : ℕ) : ∑ e, tl n m e ≤ 1 := by rw [tl_sum]; exact div_self_le_one _

/-- **Theorem M**: twice the total variation distance between the law of D and the uniform law on
{0, …, n−1}^{k−1} is O_k(1/n). -/
theorem theorem_M (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
    ∑ e : Fin m → Fin n, |tl n m e-1/n^m| ≤ K/n := by
  classical
  obtain ⟨K,K0,hK⟩ := corollary_L_uniform m
  refine ⟨6+4*K+3*(3*m^2+3*m),by positivity,fun n hn => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have nm : (0:ℝ) < n^m := by positivity
  have us : ∑ _e : Fin m → Fin n, (1:ℝ)/n^m = 1 := by simp [nm.ne']
  have two : ∑ e : Fin m → Fin n, |tl n m e-1/n^m| ≤ 2 := by
    calc _ ≤ ∑ e : Fin m → Fin n, (tl n m e+1/n^m) := sum_le_sum fun e _ => by
          have := tl_nonneg n m e
          have : (0:ℝ) ≤ 1/n^m := by positivity
          rw [abs_le]; constructor <;> linarith
      _ ≤ 2 := by rw [sum_add_distrib,us]; linarith [tl_le n m]
  have pos : (0:ℝ) ≤ 3*(3*m^2+3*m) := by positivity
  by_cases h4 : 4 ≤ n
  swap
  · refine two.trans ?_
    have : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    rw [le_div_iff₀ n0]; linarith
  by_cases h2K : (n:ℝ) < 2*K
  · refine two.trans ?_
    rw [le_div_iff₀ n0]; linarith
  have hx := abs_le.1 (hK n h4)
  have Kn : K/n ≤ 1/2 := by rw [div_le_iff₀ n0]; linarith
  have P2 : (0:ℝ) < (2*n)^m := by positivity
  set x := Pm n m/(2*n)^m with hxd
  have x0 : 1/2 ≤ x := by linarith
  have P0 : 0 < Pm n m := by
    have : Pm n m = x*(2*n)^m := by rw [hxd,div_mul_cancel₀ _ P2.ne']
    rw [this]; positivity
  set v : ℝ := 2^m/Pm n m with hv
  have hy : n^m*v = 1/x := by rw [hv,hxd,mul_pow]; field_simp
  let U : ℝ := Sv n m fun s => if Far s ∧ ∀ x ∈ s, x+4 ≤ n then (0:ℝ) else 1
  have hU : n*U ≤ (3*m^2+3*m)*n^m := by
    have a : U ≤ NF n m+Sv n m (fun s => if ∀ x ∈ s, x+4 ≤ n then (0:ℝ) else 1) := by
      unfold NF
      rw [← Sv_add]
      refine Sv_mono m fun s _ _ => ?_
      by_cases h : Far s
      · by_cases h' : ∀ x ∈ s, x+4 ≤ n
        · rw [ite_eq_left (And.intro h h'),ite_eq_left h,ite_eq_left h',add_zero]
        · rw [ite_eq_right fun q => h' q.2,ite_eq_left h,ite_eq_right h',zero_add]
      · rw [ite_eq_right fun q => h q.1,ite_eq_right h]
        split_ifs <;> norm_num
    have b := mul_le_mul_of_nonneg_left a n0.le
    have c := NF_bound n m
    have d := big_bound n m
    linarith
  have U0 : 0 ≤ U := by
    have := Sv_mono (r := n) m (f := fun _ => 0)
      (f' := fun s => if Far s ∧ ∀ x ∈ s, x+4 ≤ n then (0:ℝ) else 1) fun s _ _ => by
        split_ifs <;> norm_num
    rwa [Sv_zero] at this
  have key : ∑ e : Fin m → Fin n, |tl n m e-1/n^m| ≤
      1-n^m*v+n^m*|v-1/n^m|+U*(v+1/n^m) := by
    have e1 : U*(v+1/n^m) = ∑ e : Fin m → Fin n,
        (if Far (vl e) ∧ ∀ x ∈ vl e, x+4 ≤ n then (0:ℝ) else 1)*(v+1/n^m) := by
      rw [← sum_mul]; congr 1; exact Sv_fin n m _
    have e2 : (n:ℝ)^m*v = ∑ _e : Fin m → Fin n, v := by simp
    have e3 : (n:ℝ)^m*|v-1/n^m| = ∑ _e : Fin m → Fin n, |v-1/n^m| := by simp
    have e4 : (1:ℝ) = ∑ e, tl n m e := by rw [tl_sum,div_self P0.ne']
    rw [e1,e2,e3]
    nth_rewrite 2 [e4]
    rw [← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    have v0 : 0 ≤ v := by positivity
    have u0 : (0:ℝ) ≤ 1/n^m := by positivity
    have a0 := abs_nonneg (v-1/n^m)
    by_cases h : Far (vl e) ∧ ∀ x ∈ vl e, x+4 ≤ n
    · rw [ite_eq_left h,zero_mul,add_zero]
      have : tl n m e = v := by
        unfold tl
        rw [show Ex n (Rn n (vl e)) = 2^(vl e).length from
          mv_far h.1 (fun x hx => by have := h.2 x hx; omega) hn]
        unfold vl; rw [List.length_ofFn]
      rw [this,sub_self,zero_add]
    · rw [ite_eq_right h,one_mul]
      have := tl_nonneg n m e
      have : |tl n m e-1/n^m| ≤ tl n m e+1/n^m := by rw [abs_le]; constructor <;> linarith
      linarith
  have e5 : n^m*|v-1/n^m| = |1/x-1| := by
    rw [← hy,← abs_of_pos nm,← abs_mul,abs_of_pos nm]; congr 1; field_simp
  have xp : 0 < x := by linarith
  have y2 : 1/x ≤ 2 := by rw [div_le_iff₀ xp]; linarith
  have yb : |1/x-1| ≤ 2*(K/n) := by
    rw [show 1/x-1 = (1-x)*(1/x) by field_simp,abs_mul,abs_of_pos (by positivity : 0 < 1/x),mul_comm]
    exact mul_le_mul y2 (abs_le.2 ⟨by linarith,by linarith⟩) (abs_nonneg _) (by norm_num)
  have e6 : U*(v+1/n^m) = U/n^m*(1/x+1) := by rw [← hy]; field_simp
  have e7 : U/n^m ≤ (3*m^2+3*m)/n := by
    rw [div_le_div_iff₀ nm n0]; linarith
  have e8 : U/n^m*(1/x+1) ≤ (3*m^2+3*m)/n*3 :=
    mul_le_mul e7 (by linarith) (by positivity) (by positivity)
  refine key.trans ?_
  rw [hy,e5,e6]
  have e9 := (le_abs_self (1-1/x)).trans_eq (abs_sub_comm _ _)
  have e10 : (6+4*K+3*(3*m^2+3*m))/n = 6/n+4*(K/n)+(3*m^2+3*m)/n*3 := by ring
  have e11 : (0:ℝ) ≤ 6/n := by positivity
  rw [e10]; linarith

#print axioms corollary_L_uniform
#print axioms theorem_M
end Kol.Rg
