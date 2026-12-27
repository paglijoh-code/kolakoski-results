import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Sigma

/-! dekking-law, Proposition 5.1: power sums of the word masses of any stationary law. -/
namespace Kol.Dk
open Filter Topology Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The gain of a table of masses. -/
noncomputable def gain (r : ℝ) (p : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, p i j^r-∑ i, (∑ j, p i j)^r-∑ j, (∑ i, p i j)^r+(∑ i, ∑ j, p i j)^r

omit [Fintype ι] in
lemma sum_rpow_le {s : Finset ι} {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, z i^r ≤ (∑ i ∈ s, z i)^r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : r ≠ 0)]
  | insert a s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (add_le_add_right ih _).trans
      (Real.add_rpow_le_rpow_add (hz a) (sum_nonneg fun i _ => hz i) hr)

/-- One column of the estimate. -/
lemma column {r p c s : ℝ} (hr : 1 < r) (hc : 0 < c) (hcp : c ≤ p) (hs : s ≤ c^r) :
    p^(r-1)*c-c^r+s-s*(p/c)^(r-1) ≥ (c^r-s)*((p/c)^(r-1)-1) ∧ 0 ≤ (c^r-s)*((p/c)^(r-1)-1) := by
  have hp := hc.trans_le hcp
  have e : c^r*(p/c)^(r-1) = p^(r-1)*c := by
    rw [Real.div_rpow hp.le hc.le,Real.rpow_sub_one hc.ne']; field_simp
  have k : 1 ≤ (p/c)^(r-1) := Real.one_le_rpow ((one_le_div hc).2 hcp) (by linarith)
  refine ⟨le_of_eq ?_,mul_nonneg (by linarith) (by linarith)⟩
  linear_combination e

/-- The table inequality with its remainder. -/
lemma gain_ge {p : ι → κ → ℝ} (h0 : ∀ i j, 0 ≤ p i j) {r : ℝ} (hr : 1 < r) :
    ∑ j, ((∑ i, p i j)^r-∑ i, p i j^r)*(((∑ i, ∑ j, p i j)/(∑ i, p i j))^(r-1)-1)*
      (if (∑ i, p i j) = 0 then 0 else 1) ≤ gain r p := by
  set P := ∑ i, ∑ j, p i j with hP
  let C := fun j => ∑ i, p i j
  have C0 (j : κ) : 0 ≤ C j := sum_nonneg fun i _ => h0 i j
  have PC : P = ∑ j, C j := sum_comm
  have CP (j : κ) : C j ≤ P := by rw [PC]; exact single_le_sum (fun j _ => C0 j) (mem_univ j)
  have z0 : (0:ℝ)^r = 0 := Real.zero_rpow (by linarith)
  rcases (sum_nonneg fun j _ => C0 j : 0 ≤ ∑ j, C j).eq_or_lt with h | h
  · have c0 (j : κ) : C j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ => C0 j).1 h.symm j (mem_univ j)
    have p0 (i : ι) (j : κ) : p i j = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i _ => h0 i j).1 (c0 j) i (mem_univ i)
    simp [gain,p0,z0]
  rw [← PC] at h
  have row (i : ι) : (∑ j, p i j)^r ≤ ∑ j, p i j^r*(P/C j)^(r-1) := by
    have k := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun j => C j/P) (fun j => P*p i j/C j)
      (fun j _ => div_nonneg (C0 j) h.le) (by rw [← sum_div,← PC,div_self h.ne'])
      (fun j _ => div_nonneg (mul_nonneg h.le (h0 i j)) (C0 j)) hr.le
    have a (j : κ) : C j/P*(P*p i j/C j) = p i j := by
      by_cases g : C j = 0
      · rw [g,(sum_eq_zero_iff_of_nonneg fun i _ => h0 i j).1 g i (mem_univ i)]; simp
      · field_simp
    have b (j : κ) : C j/P*(P*p i j/C j)^r = p i j^r*(P/C j)^(r-1) := by
      by_cases g : C j = 0
      · rw [g,(sum_eq_zero_iff_of_nonneg fun i _ => h0 i j).1 g i (mem_univ i)]; simp [z0]
      · have hj := (C0 j).lt_of_ne' g
        rw [show P*p i j/C j = p i j*(P/C j) by ring,Real.mul_rpow (h0 i j) (by positivity),
          Real.rpow_sub_one (by positivity)]
        field_simp
    simpa only [a,b] using k
  have rows : ∑ i, (∑ j, p i j)^r ≤ ∑ j, (∑ i, p i j^r)*(P/C j)^(r-1) := by
    refine (sum_le_sum fun i _ => row i).trans (le_of_eq ?_)
    rw [sum_comm]; simp only [sum_mul]
  have tot : P^r = ∑ j, P^(r-1)*C j := by
    rw [← mul_sum,← PC,Real.rpow_sub_one h.ne']; field_simp
  have g : gain r p = P^r-∑ j, C j^r+∑ j, ∑ i, p i j^r-∑ i, (∑ j, p i j)^r := by
    unfold gain; rw [sum_comm (f := fun i j => p i j^r)]; ring
  rw [g,tot]
  have m : ∑ j, ((C j)^r-∑ i, p i j^r)*((P/C j)^(r-1)-1)*(if C j = 0 then 0 else 1) ≤
      ∑ j, (P^(r-1)*C j-C j^r+∑ i, p i j^r-(∑ i, p i j^r)*(P/C j)^(r-1)) := by
    refine sum_le_sum fun j _ => ?_
    by_cases q : C j = 0
    · have p0 (i : ι) : p i j = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => h0 i j).1 q i (mem_univ i)
      simp [q,p0,z0]
    · rw [ite_eq_right q,mul_one]
      exact (column hr ((C0 j).lt_of_ne' q) (CP j) (sum_rpow_le (fun i => h0 i j) hr.le)).1
  simp only [sum_sub_distrib,sum_add_distrib] at m
  change ∑ j, ((C j)^r-∑ i, p i j^r)*((P/C j)^(r-1)-1)*(if C j = 0 then 0 else 1) ≤ _
  linarith

/-- **Proposition 5.1, the sign.** -/
theorem gain_nonneg {p : ι → κ → ℝ} (h0 : ∀ i j, 0 ≤ p i j) {r : ℝ} (hr : 1 < r) : 0 ≤ gain r p := by
  refine (sum_nonneg fun j _ => ?_).trans (gain_ge h0 hr)
  split_ifs with h
  · simp
  · rw [mul_one]
    exact (column hr ((sum_nonneg fun i _ => h0 i j).lt_of_ne' h) (by
      rw [sum_comm]; exact single_le_sum (f := fun j => ∑ i, p i j)
        (fun j _ => sum_nonneg fun i _ => h0 i j) (mem_univ j))
      (sum_rpow_le (fun i => h0 i j) hr.le)).2

/-- Two positive entries make the power of the sum strictly larger. -/
lemma sum_rpow_lt {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) {r : ℝ} (hr : 1 < r) {a b : ι} (ab : a ≠ b)
    (ha : 0 < z a) (hb : 0 < z b) : ∑ i, z i^r < (∑ i, z i)^r := by
  set S := ∑ i, z i with hS
  have lt (i : ι) (j : ι) (ij : i ≠ j) (hj : 0 < z j) : z i < S := by
    classical
    have := sum_le_sum_of_subset_of_nonneg (subset_univ {i,j}) fun i _ _ => hz i
    rw [sum_pair ij] at this; linarith
  have S0 : 0 < S := (hz b).trans_lt (lt b a ab.symm ha)
  have e : S^r = ∑ i, z i*S^(r-1) := by
    rw [← sum_mul,← hS,Real.rpow_sub_one S0.ne']; field_simp
  have f (i : ι) (hi : 0 < z i) : z i^r = z i*z i^(r-1) := by
    rw [Real.rpow_sub_one hi.ne']; field_simp
  rw [e]
  refine sum_lt_sum (fun i _ => ?_) ⟨a,mem_univ a,?_⟩
  · rcases (hz i).eq_or_lt with h | h
    · rw [← h,Real.zero_rpow (by linarith)]; simp
    · rw [f i h]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.le
        (single_le_sum (fun i _ => hz i) (mem_univ i)) (by linarith)) h.le
  · rw [f a ha]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le (lt a b ab hb) (by linarith)) ha

/-- **Proposition 5.1, strictness.** -/
theorem gain_pos {p : ι → κ → ℝ} (h0 : ∀ i j, 0 ≤ p i j) {r : ℝ} (hr : 1 < r) {a b i : ι} {c d : κ}
    (ab : a ≠ b) (ha : 0 < p a c) (hb : 0 < p b c) (cd : c ≠ d) (hd : 0 < p i d) : 0 < gain r p := by
  classical
  have C0 (j : κ) : 0 ≤ ∑ i, p i j := sum_nonneg fun i _ => h0 i j
  have c0 : 0 < ∑ i, p i c := ha.trans_le (single_le_sum (fun i _ => h0 i c) (mem_univ a))
  have d0 : 0 < ∑ i, p i d := hd.trans_le (single_le_sum (fun i _ => h0 i d) (mem_univ i))
  have le (j : κ) : ∑ i, p i j ≤ ∑ i, ∑ j, p i j := by
    rw [sum_comm]; exact single_le_sum (f := fun j => ∑ i, p i j) (fun j _ => C0 j) (mem_univ j)
  have lt : ∑ i, p i c < ∑ i, ∑ j, p i j := by
    have := sum_le_sum_of_subset_of_nonneg (f := fun j => ∑ i, p i j) (subset_univ {c,d})
      fun j _ _ => C0 j
    rw [sum_pair cd,sum_comm] at this; linarith
  refine (sum_pos' (fun j _ => ?_) ⟨c,mem_univ c,?_⟩).trans_le (gain_ge h0 hr)
  · split_ifs with h
    · simp
    · rw [mul_one]
      exact (column hr ((C0 j).lt_of_ne' h) (le j) (sum_rpow_le (fun i => h0 i j) hr.le)).2
  · rw [ite_eq_right c0.ne',mul_one]
    refine mul_pos (sub_pos.2 (sum_rpow_lt (fun i => h0 i c) hr ab ha hb)) (sub_pos.2 ?_)
    exact Real.one_lt_rpow ((one_lt_div c0).2 lt) (by linarith)

/-- **Proposition 5.1, tables with one row.** -/
theorem gain_row {p : ι → κ → ℝ} {r : ℝ} (hr : 1 < r) (a : ι) (h : ∀ i ≠ a, ∀ j, p i j = 0) :
    gain r p = 0 := by
  classical
  have z0 : (0:ℝ)^r = 0 := Real.zero_rpow (by linarith)
  have e1 (j : κ) : ∑ i, p i j = p a j := Fintype.sum_eq_single a fun i hi => h i hi j
  have e2 : ∑ i, ∑ j, p i j^r = ∑ j, p a j^r := Fintype.sum_eq_single a fun i hi => by simp [h i hi,z0]
  have e3 : ∑ i, (∑ j, p i j)^r = (∑ j, p a j)^r := Fintype.sum_eq_single a fun i hi => by
    simp [h i hi,z0]
  have e4 : ∑ i, ∑ j, p i j = ∑ j, p a j := Fintype.sum_eq_single a fun i hi => by simp [h i hi]
  unfold gain; rw [e2,e3,e4]; simp only [e1]; ring

/-- **Proposition 5.1, tables with one column.** -/
theorem gain_col {p : ι → κ → ℝ} {r : ℝ} (hr : 1 < r) (c : κ) (h : ∀ j ≠ c, ∀ i, p i j = 0) :
    gain r p = 0 := by
  have k := gain_row (p := fun j i => p i j) hr c h
  unfold gain at k ⊢
  rw [sum_comm (f := fun i j => p i j^r),sum_comm (f := fun i j => p i j)]; linarith

/-! ### Convex sequences -/

/-- A nonnegative convex sequence that does not grow is its limit plus the weighted sum of its second
differences. -/
theorem convex_sum {S b : ℕ → ℝ} (h0 : ∀ n, 0 ≤ S n) (anti : Antitone S) (hb : ∀ n, 0 ≤ b n)
    (e : ∀ n, S (n+2)-2*S (n+1)+S n = b n) :
    ∃ L, 0 ≤ L ∧ Tendsto S atTop (𝓝 L) ∧ ∀ n, HasSum (fun k : ℕ => (k+1)*b (n+k)) (S n-L) := by
  have bd : BddBelow (Set.range S) := ⟨0,by rintro _ ⟨n,rfl⟩; exact h0 n⟩
  have lim := tendsto_atTop_ciInf anti bd
  refine ⟨_,ge_of_tendsto' lim h0,lim,fun n => ?_⟩
  set L := ⨅ i, S i
  let G := fun n => S n-S (n+1)
  have Ganti : Antitone G := antitone_nat_of_succ_le fun n => by
    have := e n; have := hb n; simp only [G]; linarith
  have G0 (n : ℕ) : 0 ≤ G n := sub_nonneg.2 (anti (Nat.le_succ n))
  have tele (a k : ℕ) : S a-S (a+k) = ∑ i ∈ range k, G (a+i) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,← ih]; simp only [G]; rw [← add_assoc]; ring
  have small : Tendsto (fun K : ℕ => K*G (n+K)) atTop (𝓝 0) := by
    have half : Tendsto (fun K : ℕ => K/2) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
    have t1 : Tendsto (fun K : ℕ => 2*(S (n+K/2)-S (n+K))) atTop (𝓝 0) := by
      have a := lim.comp (tendsto_atTop_mono (fun K => Nat.le_add_left (K/2) n) half)
      have b := lim.comp (tendsto_atTop_mono (fun K => Nat.le_add_left K n) tendsto_id)
      simpa using (a.sub b).const_mul 2
    refine squeeze_zero (fun K => mul_nonneg K.cast_nonneg (G0 _)) (fun K => ?_) t1
    have t := tele (n+K/2) (K-K/2)
    have w : ((K-K/2 : ℕ):ℝ)*G (n+K) ≤ ∑ i ∈ range (K-K/2), G (n+K/2+i) := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun i hi => Ganti ?_).trans_eq' (by rw [card_range])
      have := mem_range.1 hi; omega
    rw [show n+K/2+(K-K/2) = n+K by omega] at t
    have q : (K:ℝ) ≤ 2*((K-K/2 : ℕ):ℝ) := by exact_mod_cast (by omega : K ≤ 2*(K-K/2))
    have := mul_le_mul_of_nonneg_right q (G0 (n+K))
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => mul_nonneg (by positivity) (hb _)]
  have f : ∀ K, ∑ k ∈ range K, ((k:ℝ)+1)*b (n+k) = S n-S (n+K)-K*G (n+K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ,ih,← e (n+K)]
      simp only [G]; push_cast
      rw [show n+(K+1) = n+K+1 from rfl,show n+K+1+1 = n+K+2 from rfl]; ring
  simp only [f]
  have b := lim.comp (tendsto_atTop_mono (fun K => Nat.le_add_left K n) tendsto_id)
  simpa using (b.const_sub (S n)).sub small

/-! ### Sums over words -/
variable {A : Type*} [Fintype A]

/-- The sum of f over the words of length n. -/
def Sw : ℕ → (List A → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => ∑ a, Sw n fun w => f (a :: w)

lemma Sw_ofFn : ∀ (n : ℕ) (f : List A → ℝ), Sw n f = ∑ v : Fin n → A, f (List.ofFn v)
  | 0,f => by simp [Sw]
  | n+1,f => by
    rw [Sw,← (Fin.consEquiv fun _ => A).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Sw_ofFn n]
    refine sum_congr rfl fun v _ => ?_
    congr 1
    rw [List.ofFn_succ]; simp [Fin.consEquiv]

lemma Sw_snoc : ∀ (n : ℕ) (f : List A → ℝ), Sw (n+1) f = Sw n fun w => ∑ a, f (w ++ [a])
  | 0,f => rfl
  | n+1,f => by
    rw [Sw]
    have k (a : A) := Sw_snoc n fun w => f (a :: w)
    simp only [k]; rfl

lemma Sw_congr {f g : List A → ℝ} : ∀ n, (∀ w, w.length = n → f w = g w) → Sw n f = Sw n g
  | 0,h => h [] rfl
  | n+1,h => sum_congr rfl fun a _ => Sw_congr n fun w hw => h _ (by simp [hw])

lemma Sw_mono {f g : List A → ℝ} : ∀ n, (∀ w, w.length = n → f w ≤ g w) → Sw n f ≤ Sw n g
  | 0,h => h [] rfl
  | n+1,h => sum_le_sum fun a _ => Sw_mono n fun w hw => h _ (by simp [hw])

lemma Sw_add (f g : List A → ℝ) (n : ℕ) : Sw n (fun w => f w+g w) = Sw n f+Sw n g := by
  simp only [Sw_ofFn,sum_add_distrib]
lemma Sw_mul (c : ℝ) (f : List A → ℝ) (n : ℕ) : Sw n (fun w => c*f w) = c*Sw n f := by
  simp only [Sw_ofFn,mul_sum]
lemma Sw_nonneg {f : List A → ℝ} (h : ∀ w, 0 ≤ f w) (n : ℕ) : 0 ≤ Sw n f := by
  rw [Sw_ofFn]; exact sum_nonneg fun _ _ => h _

/-- The word masses of a stationary law. -/
structure Stat (q : List A → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ q w
  left : ∀ w, q w = ∑ a, q (a :: w)
  right : ∀ w, q w = ∑ a, q (w ++ [a])

/-- The power sum of the masses of the n-words. -/
noncomputable def PS (q : List A → ℝ) (r : ℝ) (n : ℕ) : ℝ := Sw n fun w => q w^r
/-- The gain of the word v. -/
noncomputable def Bv (q : List A → ℝ) (r : ℝ) (v : List A) : ℝ := gain r fun i j => q (i :: (v ++ [j]))

variable {q : List A → ℝ} {r : ℝ}

lemma Bv_nonneg (h : Stat q) (hr : 1 < r) (v : List A) : 0 ≤ Bv q r v :=
  gain_nonneg (fun _ _ => h.nonneg _) hr

lemma second_diff (h : Stat q) (n : ℕ) :
    PS q r (n+2)-2*PS q r (n+1)+PS q r n = Sw n (Bv q r) := by
  have a1 : PS q r (n+2) = Sw n fun v => ∑ i, ∑ j, q (i :: (v ++ [j]))^r := by
    unfold PS
    rw [Sw]
    simp only [Sw_snoc n]
    simp only [Sw_ofFn]; rw [sum_comm]
  have a2 : PS q r (n+1) = Sw n fun v => ∑ i, (∑ j, q (i :: (v ++ [j])))^r := by
    unfold PS
    rw [Sw]; simp only [Sw_ofFn]; rw [sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
    rw [h.right (i :: List.ofFn v)]; rfl
  have a3 : PS q r (n+1) = Sw n fun v => ∑ j, (∑ i, q (i :: (v ++ [j])))^r := by
    unfold PS
    rw [Sw_snoc]; simp only [Sw_ofFn]
    refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
    rw [h.left (List.ofFn v ++ [j])]
  have a4 : PS q r n = Sw n fun v => (∑ i, ∑ j, q (i :: (v ++ [j])))^r := by
    unfold PS; simp only [Sw_ofFn]
    refine sum_congr rfl fun v _ => ?_
    rw [h.left]
    congr 1
    exact sum_congr rfl fun i _ => h.right (i :: List.ofFn v)
  have t : 2*PS q r (n+1) = PS q r (n+1)+PS q r (n+1) := by ring
  rw [t]; nth_rw 1 [a2]; rw [a3,a1,a4]
  simp only [Sw_ofFn,Bv,gain,sum_add_distrib,sum_sub_distrib]; ring

lemma PS_anti (h : Stat q) (hr : 1 < r) : Antitone (PS q r) := antitone_nat_of_succ_le fun n => by
  unfold PS; rw [Sw_snoc]
  refine Sw_mono n fun w _ => ?_
  rw [h.right w]
  exact sum_rpow_le (fun a => h.nonneg _) hr.le

lemma PS_nonneg (h : Stat q) (n : ℕ) : 0 ≤ PS q r n := Sw_nonneg (fun w => Real.rpow_nonneg (h.nonneg w) r) n

/-- From sums over each length to a sum over all words. -/
lemma words_sum {f : List A → ℝ} (h0 : ∀ v, 0 ≤ f v) {s : ℝ} (h : HasSum (fun n => Sw n f) s) :
    HasSum f s := by
  rw [← (List.equivSigmaTuple (α := A)).symm.hasSum_iff]
  have e (n : ℕ) : HasSum (fun v : Fin n → A => f (List.ofFn v)) (Sw n f) := by
    rw [Sw_ofFn]; exact hasSum_fintype _
  have sm : Summable (f ∘ (List.equivSigmaTuple (α := A)).symm) := by
    refine (summable_sigma_of_nonneg fun x => h0 _).2 ⟨fun n => (e n).summable,?_⟩
    refine h.summable.congr fun n => ?_
    exact (e n).tsum_eq.symm
  exact HasSum.sigma_of_hasSum h e sm

/-- **Proposition 5.1.** The power sums of a stationary law fall to a limit L, and S(n) - L is the sum
over all words v of (|v|+1-n)₊ B(v). -/
theorem proposition_51 (h : Stat q) (hr : 1 < r) :
    Antitone (PS q r) ∧ ∃ L, 0 ≤ L ∧ Tendsto (PS q r) atTop (𝓝 L) ∧
      ∀ n : ℕ, HasSum (fun v : List A => max ((v.length:ℝ)+1-n) 0*Bv q r v) (PS q r n-L) := by
  obtain ⟨L,l0,l1,l2⟩ := convex_sum (PS_nonneg h) (PS_anti h hr)
    (fun n => Sw_nonneg (Bv_nonneg h hr) n) (second_diff h)
  refine ⟨PS_anti h hr,L,l0,l1,fun n => words_sum
    (fun v => mul_nonneg (le_max_right _ _) (Bv_nonneg h hr v)) ?_⟩
  have e (m : ℕ) : Sw m (fun v : List A => max ((v.length:ℝ)+1-n) 0*Bv q r v) =
      max ((m:ℝ)+1-n) 0*Sw m (Bv q r) := by
    rw [← Sw_mul]; exact Sw_congr m fun w hw => by rw [hw]
  simp only [e]
  rw [← hasSum_nat_add_iff' n]
  have z : ∑ i ∈ range n, max ((i:ℝ)+1-n) 0*Sw i (Bv q r) = 0 := sum_eq_zero fun i hi => by
    have : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.1 hi
    rw [max_eq_right (by linarith),zero_mul]
  rw [z,sub_zero]
  refine (l2 n).congr_fun ?_
  intro k
  rw [max_eq_left (by push_cast; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]),add_comm k n]
  push_cast; ring

end Kol.Dk
#print axioms Kol.Dk.proposition_51
#print axioms Kol.Dk.gain_pos
#print axioms Kol.Dk.gain_col
