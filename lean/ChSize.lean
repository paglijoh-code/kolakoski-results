import CxRows
import ChFiveB
import ChColumns

/-! finitely-many-subsystems, the size of d_K, from growth bounds for the images of blocks. -/
namespace Kol.CH
open List Set TT TZ OM FG DZ Function Filter Topology
open Kol.ReturnGaps Kol.CX Kol.FS
variable {D : Set (List Bool)} {α β s t c C : ℝ} {N : ℕ}

/-- (5.2) with other growth constants. -/
theorem slope (d : Dict D) (s0 : 0 ≤ s) (st : s ≤ t) (α0 : 0 < α) (β0 : 0 < β) (c0 : 0 < c)
    (C0 : 0 < C) (h : ∀ p ∈ D, N ≤ p.length → c*α^p.length ≤ Y p ∧ (Y p : ℝ) ≤ C*β^p.length) :
    (t-s)*Real.log α ≤ lm D s-lm D t ∧ lm D s-lm D t ≤ (t-s)*Real.log β := by
  have t0 : 0 ≤ t := s0.trans st
  have L := (lm_limit d s0).sub (lm_limit d t0)
  have split (p : List Bool) : (Y p : ℝ)^(-s) = (Y p : ℝ)^(t-s)*(Y p : ℝ)^(-t) := by
    rw [← Real.rpow_add (Y_pos p)]; congr 1; ring
  have ts : 0 ≤ t-s := sub_nonneg.2 st
  have lg (a r : ℝ) (a0 : 0 < a) (r0 : 0 < r) (k : ℕ) (k0 : k ≠ 0) :
      Real.log ((a*r^k)^(t-s))/k = (t-s)*Real.log a/k+(t-s)*Real.log r := by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast k0
    rw [Real.log_rpow (by positivity),Real.log_mul a0.ne' (by positivity),Real.log_pow]
    field_simp
  have lim (a r : ℝ) : Tendsto (fun k : ℕ => (t-s)*Real.log a/k+(t-s)*Real.log r) atTop
      (𝓝 ((t-s)*Real.log r)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat ((t-s)*Real.log a)).add_const
      ((t-s)*Real.log r)
  constructor
  · refine le_of_tendsto_of_tendsto (lim c α) L ?_
    filter_upwards [eventually_ge_atTop (N+1)] with k hk
    have k0 : k ≠ 0 := by omega
    rw [← lg _ _ c0 α0 k k0,← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
    rw [le_sub_iff_add_le,← Real.log_mul (by positivity) (Wt_pos d k t).ne']
    refine Real.log_le_log (mul_pos (by positivity) (Wt_pos d k t)) ?_
    rw [CX.Wt,CX.Wt,Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨l,hp⟩ := mem_layer.1 hp
    rw [split p]
    refine mul_le_mul_of_nonneg_right ?_ (term_pos p t).le
    exact Real.rpow_le_rpow (by positivity) (l ▸ (h p hp (by omega)).1) ts
  · refine le_of_tendsto_of_tendsto L (lim C β) ?_
    filter_upwards [eventually_ge_atTop (N+1)] with k hk
    have k0 : k ≠ 0 := by omega
    rw [← lg _ _ C0 β0 k k0,← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
    rw [sub_le_iff_le_add,← Real.log_mul (by positivity) (Wt_pos d k t).ne']
    refine Real.log_le_log (Wt_pos d k s) ?_
    rw [CX.Wt,CX.Wt,Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨l,hp⟩ := mem_layer.1 hp
    rw [split p]
    refine mul_le_mul_of_nonneg_right ?_ (term_pos p t).le
    exact Real.rpow_le_rpow (Y_pos p).le (l ▸ (h p hp (by omega)).2) ts

/-- The pads of all generations add at most a constant times β^q on each side. -/
lemma pads (hβ : 1 < β) (G : Grow α β) : ∃ K : ℝ, 0 < K ∧ ∀ q a : ℕ,
    (P^[q] a : ℝ) ≤ left^[q] a+K*(β^q-1) ∧ (right^[q] a : ℝ) ≤ P^[q] a+K*(β^q-1) := by
  obtain ⟨C,C1,hG⟩ := G
  have b : 0 < β-1 := by linarith
  have mono (i j r : ℕ) (h : i ≤ j) : P^[r] i ≤ P^[r] j := (image_len h r).2
  refine ⟨C/(β-1),by positivity,fun q => ?_⟩
  have eK : C = C/(β-1)*(β-1) := (div_mul_cancel₀ _ b.ne').symm
  generalize C/(β-1) = K at eK ⊢
  induction q with
  | zero => intro a; simp
  | succ q ih =>
    intro a
    rw [iterate_succ_apply,iterate_succ_apply,iterate_succ_apply]
    have i1 := (ih (left a)).1
    have i2 := (ih (right a)).2
    have m1 : (P^[q] (P a) : ℝ) ≤ P^[q] (left a+1) :=
      Nat.cast_le.2 (mono _ _ _ (by unfold left; omega))
    have g1 := (hG (left a) (left a+1) q (by omega)).1
    have g2 := (hG (P a) (P a+1) q (by omega)).1
    push_cast at g1 g2
    change (P^[q] (P a+1) : ℝ)-_ ≤ _ at g2
    change (right^[q] (right a) : ℝ) ≤ P^[q] (P a+1)+_ at i2
    have e : C*β^q = K*(β^(q+1)-β^q) := by rw [pow_succ]; linear_combination β^q*eK
    constructor <;> linarith

/-- The size of a record of depth k lies between c·α^k and C·β^k. -/
theorem sizes (hα : 1 < α) (hβ : 1 < β) (G : Grow α β) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ p ∈ CX.RK, 3 ≤ p.length → c*α^p.length ≤ Y p ∧ (Y p : ℝ) ≤ C*β^p.length := by
  have α0 : 0 < α := by linarith
  have β0 : 0 < β := by linarith
  obtain ⟨c,c0,low⟩ := size_low G α0
  obtain ⟨K,K0,hK⟩ := pads hβ G
  refine ⟨c*7/α^2,4+2*K,by positivity,by positivity,fun p ⟨a,o⟩ l => ?_⟩
  obtain ⟨g,-,h1,h2,h3⟩ := occ_gap p a (by rintro rfl; simp at l) o
  have F : Frame p g := ⟨h1,by rw [← h3,← h2]; exact o⟩
  constructor
  · have y : 7 ≤ Y (p.drop (0+(p.length-2))) := by
      have q : (p.drop (0+(p.length-2))).length = 2 := by rw [length_drop]; omega
      obtain ⟨x,y,e⟩ := length_eq_two.1 q
      rw [e]
      have h1 := (Y_step x [y]).1
      have h2 := (Y_step y []).1
      have h3 : Y [] = 4 := rfl
      omega
    have b := low p g 0 (p.length-2) F (by omega) y
    rw [drop_zero] at b
    have y' : (7 : ℝ) ≤ Y (p.drop (0+(p.length-2))) := by exact_mod_cast y
    have e : α^p.length = α^(p.length-2)*α^2 := by rw [← pow_add]; congr 1; omega
    refine le_trans ?_ b
    rw [e]
    calc c*7/α^2*(α^(p.length-2)*α^2) = c*α^(p.length-2)*7 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left y' (by positivity)
  · obtain ⟨k1,k2⟩ := hK p.length g
    have e : (Y p : ℝ) = right^[p.length] g-left^[p.length] g+4 := by
      rw [← h3,← h2]; unfold Y; push_cast; ring
    have b1 : (1 : ℝ) ≤ β^p.length := one_le_pow₀ hβ.le
    rw [e]; nlinarith

/-- d_K lies between h/log β and h/log α, with h the growth rate of the number of records. -/
theorem dK_growth (hα : 1 < α) (hβ : 1 < β) (G : Grow α β) :
    dK*Real.log α ≤ lm CX.RK 0 ∧ lm CX.RK 0 ≤ dK*Real.log β := by
  obtain ⟨c,C,c0,C0,h⟩ := sizes hα hβ G
  have := slope dict_RK le_rfl dK_bounds.1 (by linarith) (by linarith) c0 C0 h
  rwa [show lm CX.RK dK = 0 from (ex_spec dict_RK).2,sub_zero,sub_zero] at this

lemma log_values : (170944/100000 : ℝ)*Real.log ((3+501/10^7)/2) ≤ Real.log 2 ∧
    Real.log 2 ≤ (170959/100000 : ℝ)*Real.log ((3-501/10^7)/2) := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  obtain ⟨c1,c2⟩ := abs_le.1 Real.log_three_near_10
  have u : Real.log ((3+501/10^7)/2) = Real.log 3-Real.log 2+Real.log (1+167/10^7) := by
    rw [← Real.log_div (by norm_num) (by norm_num),← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have l : Real.log ((3-501/10^7)/2) = Real.log 3-Real.log 2+Real.log (1-167/10^7) := by
    rw [← Real.log_div (by norm_num) (by norm_num),← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have u1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1+167/10^7 by norm_num)
  have l1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1-167/10^7 by norm_num)
  rw [u,l]
  norm_num at u1 l1 c1 c2 ⊢
  constructor <;> linarith

/-- The size of d_K, from the growth bounds of [CE, Theorem 6(b)]. -/
theorem size_of (G : Grow ((3-501/10^7)/2) ((3+501/10^7)/2)) (fin : Finite (Ms FC.Yh)) :
    ∃ (A : Ms FC.Yh) (p : ℕ), 0 < p ∧ IsPeriodicPt (der (dc_base BY)) p A ∧
    (∀ (Y : Ms FC.Yh) (q : ℕ), 0 < q → IsPeriodicPt (der (dc_base BY)) q Y →
      (free Y q : ℝ)/q ≤ (free A p : ℝ)/p) ∧
    170944/100000*((free A p : ℝ)/p) ≤ dK ∧ dK ≤ 170959/100000*((free A p : ℝ)/p) := by
  obtain ⟨A,p,p0,q,mx,T,-⟩ := five_c fin
  refine ⟨A,p,p0,q,mx,?_⟩
  have e := tendsto_nhds_unique rate.1 T
  obtain ⟨a,b⟩ := dK_growth (by norm_num) (by norm_num) G
  rw [e] at a b
  obtain ⟨u,l⟩ := log_values
  have f0 : (0 : ℝ) ≤ (free A p : ℝ)/p := by positivity
  have d0 := dK_bounds.1
  have u0 : 0 < Real.log ((3+501/10^7)/2) := Real.log_pos (by norm_num)
  have l0 : 0 < Real.log ((3-501/10^7)/2) := Real.log_pos (by norm_num)
  generalize (free A p : ℝ)/p = f at *
  constructor
  · refine le_of_mul_le_mul_right ?_ u0
    nlinarith [mul_le_mul_of_nonneg_right u f0]
  · refine le_of_mul_le_mul_right ?_ l0
    nlinarith [mul_le_mul_of_nonneg_right l f0]

/-- If K omits a smooth word, d_K < 0.8548. -/
theorem size_omit (G : Grow ((3-501/10^7)/2) ((3+501/10^7)/2)) (fin : Finite (Ms FC.Yh))
    (o : FC.Yh ≠ Xs) : dK < 8548/10000 := by
  obtain ⟨A,p,p0,q,-,-,h⟩ := size_of G fin
  have p1 : (0 : ℝ) < p := Nat.cast_pos.2 p0
  have : (free A p : ℝ)/p ≤ 1/2 := by
    rw [div_le_iff₀ p1]
    have : ((2*free A p : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (lemma_two_two o A p0 q).le
    push_cast at this; linarith
  linarith

/-- The bound without a computation: if X_K is finite and K omits a smooth word, d_K < 1.205. -/
theorem omit_bound (fin : Finite (Ms FC.Yh)) (o : FC.Yh ≠ Xs) :
    dK ≤ Real.log 2/(2*Real.log (4/3)) ∧ Real.log 2/(2*Real.log (4/3)) < 1205/1000 := by
  have l0 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  constructor
  · obtain ⟨A,p,p0,q,-,T,-⟩ := five_c fin
    have e := tendsto_nhds_unique rate.1 T
    have a := rate.2.1
    have p1 : (0 : ℝ) < p := Nat.cast_pos.2 p0
    have : (free A p : ℝ)/p ≤ 1/2 := by
      rw [div_le_iff₀ p1]
      have : ((2*free A p : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (lemma_two_two o A p0 q).le
      push_cast at this; linarith
    rw [e] at a
    rw [le_div_iff₀ (by positivity)]
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this l2.le]
  · have a := Real.log_two_gt_d9
    have b := Real.log_two_lt_d9
    obtain ⟨c1,c2⟩ := abs_le.1 Real.log_three_near_10
    have e : Real.log (4/3) = 2*Real.log 2-Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
    rw [div_lt_iff₀ (by positivity),e]
    norm_num at c1 c2 ⊢
    linarith

end Kol.CH
#print axioms Kol.CH.dK_growth
#print axioms Kol.CH.size_of
#print axioms Kol.CH.size_omit
#print axioms Kol.CH.omit_bound
