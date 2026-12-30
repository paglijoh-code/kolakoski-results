import TrRen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! first-conflict, section 7: visits, first returns and deleted loops, for sequences. -/
namespace Kol.Vis
open Filter Topology Finset PowerSeries

/-- Σ_{k≤n} h_k z^k. -/
noncomputable def ev (z : ℝ) (n : ℕ) (H : PowerSeries ℝ) : ℝ := ∑ k ∈ range (n+1), coeff k H*z^k
/-- All coefficients are ≥ 0. -/
def Nn (H : PowerSeries ℝ) : Prop := ∀ n, 0 ≤ coeff n H

variable {F G H K : PowerSeries ℝ} {z : ℝ} {n : ℕ}

lemma Nn.mul (h : Nn H) (k : Nn K) : Nn (H*K) := fun n => by
  rw [coeff_mul]; exact sum_nonneg fun p _ => mul_nonneg (h _) (k _)
lemma Nn.one : Nn 1 := fun n => by rw [coeff_one]; split_ifs <;> norm_num
lemma Nn.pow (h : Nn H) (s : ℕ) : Nn (H^s) := by
  induction s with
  | zero => rw [pow_zero]; exact Nn.one
  | succ s ih => rw [pow_succ]; exact ih.mul h
lemma ev_nonneg (h : Nn H) (hz : 0 ≤ z) (n : ℕ) : 0 ≤ ev z n H :=
  sum_nonneg fun k _ => mul_nonneg (h k) (pow_nonneg hz k)
lemma ev_mono (h : Nn H) (hz : 0 ≤ z) {m n : ℕ} (l : m ≤ n) : ev z m H ≤ ev z n H :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => mul_nonneg (h k) (pow_nonneg hz k)

lemma mul_mono (h : Nn H) (l : ∀ n, coeff n G ≤ coeff n K) (n : ℕ) : coeff n (H*G) ≤ coeff n (H*K) := by
  rw [coeff_mul,coeff_mul]; exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (l _) (h _)

lemma ev_mul_eq (z : ℝ) (n : ℕ) (H K : PowerSeries ℝ) :
    ev z n (H*K) = ∑ k ∈ range (n+1), coeff k H*z^k*ev z (n-k) K := by
  unfold ev
  have a : ∀ m, coeff m (H*K)*z^m = ∑ k ∈ range (m+1), coeff k H*z^k*(coeff (m-k) K*z^(m-k)) := fun m => by
    rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    dsimp only
    rw [show z^m = z^k*z^(m-k) by rw [← pow_add]; congr 1; omega]; ring
  simp_rw [a,mul_sum]
  rw [range_eq_Ico]
  rw [sum_sigma',sum_sigma']
  refine sum_nbij' (fun p => ⟨p.2,p.1-p.2⟩) (fun p => ⟨p.1+p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h; simp only [mem_sigma,mem_Ico,mem_range] at h ⊢; omega
  · rintro ⟨a,b⟩ h; simp only [mem_sigma,mem_Ico,mem_range] at h ⊢; omega
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_Ico,mem_range] at h
    simp only [Sigma.mk.injEq,heq_eq_eq,and_true]; omega
  · rintro ⟨a,b⟩ h; simp
  · rintro ⟨a,b⟩ h; rfl

lemma ev_mul (h : Nn H) (k : Nn K) (hz : 0 ≤ z) (n : ℕ) : ev z n (H*K) ≤ ev z n H*ev z n K := by
  rw [ev_mul_eq]; unfold ev; rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ev_mono k hz (Nat.sub_le _ _))
    (mul_nonneg (h j) (pow_nonneg hz j))

lemma ev_pow (h : Nn H) (hz : 0 ≤ z) {t : ℝ} (ht : ev z n H ≤ t) (s : ℕ) : ev z n (H^s) ≤ t^s := by
  induction s with
  | zero => unfold ev; rw [pow_zero,pow_zero]; simp [coeff_one]
  | succ s ih =>
    rw [pow_succ,pow_succ]
    exact (ev_mul (h.pow s) h hz n).trans (mul_le_mul ih ht (ev_nonneg h hz n)
      (pow_nonneg ((ev_nonneg h hz n).trans ht) s))

/-- First returns F, returns R, tails of the visited tree B, rows A. -/
structure Vs (F R B A : PowerSeries ℝ) (lam : ℝ) : Prop where
  f : Nn F
  r : Nn R
  b : Nn B
  f0 : coeff 0 F = 0
  ren : R = 1+F*R
  fb : ∀ n, coeff n (F*B) ≤ coeff n B
  ba : ∀ n, coeff n B ≤ coeff n A
  ap : ∀ n, 0 < coeff n A
  l1 : 1 < lam
  rl : ∀ n, coeff n R ≤ lam^n
  low : ∀ a, 0 < a → a < lam → ∃ c > 0, ∀ n, c*a^n ≤ coeff n A
  up : ∀ b, lam < b → ∃ C, ∀ n, coeff n A ≤ C*b^n

variable {R B A : PowerSeries ℝ} {lam : ℝ}

/-- F(z) < 1 for z < 1/Λ. -/
lemma Vs.lt_one (h : Vs F R B A lam) {y : ℝ} (y0 : 0 ≤ y) (y1 : y < 1) (n : ℕ) : ev (y/lam) n F ≤ 1 := by
  have lp : 0 < lam := by linarith [h.l1]
  have z0 : 0 ≤ y/lam := div_nonneg y0 lp.le
  have bd : ∀ m, ev (y/lam) m R ≤ (1-y)⁻¹ := fun m => by
    refine le_trans (sum_le_sum (g := fun k => y^k) fun k _ => ?_)
      (((summable_geometric_of_lt_one y0 y1).sum_le_tsum _ fun k _ => pow_nonneg y0 k).trans
        (tsum_geometric_of_lt_one y0 y1).le)
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos lp k),mul_comm]
    exact mul_le_mul_of_nonneg_left (h.rl k) (pow_nonneg y0 k)
  by_contra c
  set t := ev (y/lam) n F with ht
  have t1 : 1 < t := not_le.1 c
  have st : ∀ m, 1+t*ev (y/lam) m R ≤ ev (y/lam) (m+n) R := fun m => by
    have e : ev (y/lam) (m+n) R = 1+ev (y/lam) (m+n) (F*R) := by
      conv_lhs => rw [h.ren]
      unfold ev
      simp only [map_add,add_mul,sum_add_distrib]
      congr 1; simp [coeff_one]
    rw [e,ev_mul_eq]
    refine add_le_add le_rfl ?_
    rw [ht]; unfold ev; rw [sum_mul]
    refine le_trans (sum_le_sum (g := fun k => coeff k F*(y/lam)^k*ev (y/lam) (m+n-k) R) fun k hk => ?_)
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ =>
        mul_nonneg (mul_nonneg (h.f k) (pow_nonneg z0 k)) (ev_nonneg h.r z0 _))
    have := mem_range.1 hk
    exact mul_le_mul_of_nonneg_left (ev_mono h.r z0 (by omega)) (mul_nonneg (h.f k) (pow_nonneg z0 k))
  have gr : ∀ j : ℕ, (j:ℝ) ≤ ev (y/lam) (j*n) R := fun j => by
    induction j with
    | zero => rw [Nat.cast_zero]; exact ev_nonneg h.r z0 _
    | succ j ih =>
      have := st (j*n)
      rw [Nat.succ_mul]; push_cast
      nlinarith [ev_nonneg h.r z0 (j*n)]
  obtain ⟨j,hj⟩ := exists_nat_gt (1-y)⁻¹
  linarith [gr j,bd (j*n)]

/-- g_q = f_q Λ^{−q}. -/
noncomputable def gq (F : PowerSeries ℝ) (lam : ℝ) (q : ℕ) : ℝ := coeff q F/lam^q

lemma ev_gq (F : PowerSeries ℝ) (lam y : ℝ) (n : ℕ) : ev (y/lam) n F = ∑ k ∈ range (n+1), gq F lam k*y^k :=
  sum_congr rfl fun k _ => by unfold gq; rw [div_pow]; ring

lemma Vs.gq_nonneg (h : Vs F R B A lam) (q : ℕ) : 0 ≤ gq F lam q :=
  div_nonneg (h.f q) (pow_nonneg (by linarith [h.l1]) q)

/-- F(1/Λ) ≤ 1. -/
theorem Vs.le_one (h : Vs F R B A lam) (n : ℕ) : ∑ k ∈ range n, gq F lam k ≤ 1 := by
  have c : Tendsto (fun y : ℝ => ∑ k ∈ range (n+1), gq F lam k*y^k) (𝓝[<] 1)
      (𝓝 (∑ k ∈ range (n+1), gq F lam k*1^k)) :=
    ((continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_id.pow k)).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have := le_of_tendsto c (by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with y hy
    rw [← ev_gq]; exact h.lt_one hy.1.le hy.2 n)
  simp only [one_pow,mul_one] at this
  rw [sum_range_succ] at this
  linarith [h.gq_nonneg n]

/-- The recurrent case with finite mean, (7.2). -/
def Good (F : PowerSeries ℝ) (lam : ℝ) : Prop :=
  HasSum (gq F lam) 1 ∧ Summable fun q : ℕ => q*gq F lam q

/-- If (7.2) fails, F(z) is smaller than any given power of y = Λz, for some y < 1. -/
lemma Vs.small (h : Vs F R B A lam) (ng : ¬Good F lam) (m : ℕ) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t < y^m ∧ ∀ n, ev (y/lam) n F ≤ t := by
  have sm : Summable (gq F lam) := summable_of_sum_range_le h.gq_nonneg h.le_one
  have s0 : 0 ≤ ∑' q, gq F lam q := tsum_nonneg h.gq_nonneg
  have s1 : ∑' q, gq F lam q ≤ 1 := sm.tsum_le_of_sum_range_le h.le_one
  rcases lt_or_eq_of_le s1 with l | e
  · have c : Tendsto (fun y : ℝ => y^m) (𝓝[<] 1) (𝓝 (1^m)) :=
      ((continuous_id.pow m).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow] at c
    obtain ⟨y,hy,⟨a,b⟩⟩ := ((c.eventually_const_lt l).and
      (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).exists
    refine ⟨y,a,b,_,s0,hy,fun n => ?_⟩
    rw [ev_gq]
    refine (sum_le_sum fun k _ => ?_).trans (sm.sum_le_tsum _ fun k _ => h.gq_nonneg k)
    exact mul_le_of_le_one_right (h.gq_nonneg k) (pow_le_one₀ a.le b.le)
  · have ns : ¬Summable fun q : ℕ => q*gq F lam q := fun c => ng ⟨e ▸ sm.hasSum,c⟩
    obtain ⟨Q,hQ⟩ : ∃ Q, (2*(m+1):ℝ) < ∑ q ∈ range Q, q*gq F lam q := by
      by_contra c; push Not at c
      exact ns (summable_of_sum_range_le (fun q => mul_nonneg q.cast_nonneg (h.gq_nonneg q)) c)
    let v : ℝ := 1/(Q+2)
    have v0 : 0 < v := by positivity
    have v1 : v < 1 := by rw [div_lt_one (by positivity)]; linarith [Q.cast_nonneg (α := ℝ)]
    have vQ : v*Q ≤ 1 := by
      change 1/((Q:ℝ)+2)*Q ≤ 1
      rw [div_mul_eq_mul_div,div_le_one (by positivity)]; linarith
    have y0 : 0 < 1-v := by linarith
    -- (1-v)^q ≤ 1-qv/2 for qv ≤ 1
    have bq : ∀ q : ℕ, v*q ≤ 1 → (1-v)^q ≤ 1-v*q/2 := fun q => by
      induction q with
      | zero => simp
      | succ q ih =>
        intro hq; push_cast at hq ⊢
        have := ih (by nlinarith)
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right this y0.le]
    refine ⟨1-v,y0,by linarith,∑' q, gq F lam q*(1-v)^q,
      tsum_nonneg fun q => mul_nonneg (h.gq_nonneg q) (pow_nonneg y0.le q),?_,fun n => ?_⟩
    · have sy : Summable fun q => gq F lam q*(1-v)^q := Summable.of_nonneg_of_le
        (fun q => mul_nonneg (h.gq_nonneg q) (pow_nonneg y0.le q))
        (fun q => mul_le_of_le_one_right (h.gq_nonneg q) (pow_le_one₀ y0.le (by linarith))) sm
      have a : v*(m+1) < ∑' q, (gq F lam q-gq F lam q*(1-v)^q) := by
        refine lt_of_lt_of_le ?_ ((sm.sub sy).sum_le_tsum (range Q) fun q _ => ?_)
        · have : ∑ q ∈ range Q, v/2*(q*gq F lam q) ≤ ∑ q ∈ range Q, (gq F lam q-gq F lam q*(1-v)^q) :=
            sum_le_sum fun q hq => by
              have l : (q:ℝ) ≤ Q := Nat.cast_le.2 (mem_range.1 hq).le
              have := bq q ((mul_le_mul_of_nonneg_left l v0.le).trans vQ)
              nlinarith [mul_le_mul_of_nonneg_left this (h.gq_nonneg q)]
          rw [← mul_sum] at this
          nlinarith
        · linarith [mul_le_of_le_one_right (h.gq_nonneg q) (pow_le_one₀ (n := q) y0.le (by linarith))]
      rw [sm.tsum_sub sy,e] at a
      have := one_add_mul_le_pow (a := -v) (by linarith) m
      rw [show 1+-v = 1-v by ring] at this
      nlinarith
    · rw [ev_gq]
      exact (Summable.of_nonneg_of_le (fun q => mul_nonneg (h.gq_nonneg q) (pow_nonneg y0.le q))
        (fun q => mul_le_of_le_one_right (h.gq_nonneg q) (pow_le_one₀ y0.le (by linarith))) sm).sum_le_tsum _
        fun q _ => mul_nonneg (h.gq_nonneg q) (pow_nonneg y0.le q)

/-- The visits with at least s earlier ones, and the rest. -/
lemma Vs.split (h : Vs F R B A lam) (s : ℕ) : R*B = ∑ i ∈ range s, F^i*B+F^s*R*B := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e : F^s*R = F^s+F^(s+1)*R := by
      conv_lhs => rw [h.ren]
      ring
    conv_lhs => rw [ih,e]
    rw [sum_range_succ]; ring

lemma Vs.pow_le (h : Vs F R B A lam) (i n : ℕ) : coeff n (F^i*B) ≤ coeff n A := by
  refine le_trans ?_ (h.ba n)
  induction i generalizing n with
  | zero => rw [pow_zero,one_mul]
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_mono h.f ih n).trans (h.fb n)

/-- (7.3), summed over the number of visits. -/
lemma Vs.visits (h : Vs F R B A lam) {z t C : ℝ} (z0 : 0 < z) (zl : z*lam ≤ 1) (n s : ℕ)
    (ht : ev z n F ≤ t) (hC : ∀ k, coeff k A*z^k ≤ C) :
    coeff n (R*B) ≤ s*coeff n A+t^s*(n+1)*C/z^n := by
  have t0 := (ev_nonneg h.f z0.le n).trans ht
  rw [h.split s,map_add,map_sum]
  refine add_le_add ((sum_le_sum fun i _ => h.pow_le i n).trans (by simp)) ?_
  rw [le_div_iff₀ (pow_pos z0 n)]
  have nr := (h.f.pow s).mul h.r
  have a : ev z n (F^s*R) ≤ t^s*(n+1) := by
    refine (ev_mul (h.f.pow s) h.r z0.le n).trans (mul_le_mul (ev_pow h.f z0.le ht s) ?_
      (ev_nonneg h.r z0.le n) (pow_nonneg t0 s))
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => ?_).trans (by simp)
    calc _ ≤ lam^k*z^k := mul_le_mul_of_nonneg_right (h.rl k) (pow_nonneg z0.le k)
      _ = (z*lam)^k := by rw [mul_pow]; ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg z0.le (by linarith [h.l1])) zl
  have C0 : 0 ≤ C := (mul_nonneg (h.ap 0).le (pow_nonneg z0.le 0)).trans (hC 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a C0)
  refine (mul_le_mul_of_nonneg_right (mul_mono nr h.ba n) (pow_nonneg z0.le n)).trans ?_
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold ev; rw [sum_mul,sum_mul]
  refine sum_le_sum fun k hk => ?_
  have := mem_range.1 hk
  dsimp only
  rw [show z^n = z^k*z^(n-k) by rw [← pow_add]; congr 1; omega,
    show coeff k (F^s*R)*coeff (n-k) A*(z^k*z^(n-k)) = coeff k (F^s*R)*z^k*(coeff (n-k) A*z^(n-k)) by ring]
  exact mul_le_mul_of_nonneg_left (hC _) (mul_nonneg (nr k) (pow_nonneg z0.le k))

/-- If (7.2) fails, the mean number of visits is o(n). -/
theorem Vs.few (h : Vs F R B A lam) (ng : ¬Good F lam) {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, coeff n (R*B) ≤ ((n:ℝ)/m+2)*coeff n A := by
  have lp : 0 < lam := by linarith [h.l1]
  obtain ⟨y,y0,y1,t,t0,ty,ht⟩ := h.small ng m
  -- a < Λ with t·(Λ/(ya))^m < 1
  have cb : ContinuousAt (fun a : ℝ => t*(lam/(y*a))^m) lam :=
    continuousAt_const.mul ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_pos y0 lp).ne').pow m)
  have l1 : t*(lam/(y*lam))^m < 1 := by
    rw [show lam/(y*lam) = 1/y by field_simp,one_div,inv_pow,← div_eq_mul_inv,div_lt_one (pow_pos y0 m)]
    exact ty
  obtain ⟨a,ha,⟨a0,al⟩⟩ := (((cb.eventually_lt continuousAt_const l1).filter_mono
    (nhdsWithin_le_nhds (s := Set.Iio lam))).and (Ioo_mem_nhdsLT lp)).exists
  obtain ⟨c,c0,hc⟩ := h.low a a0 al
  obtain ⟨C,hC⟩ := h.up (lam/y) (by rw [lt_div_iff₀ y0]; nlinarith)
  have zp : 0 < y/lam := div_pos y0 lp
  have hC' : ∀ k, coeff k A*(y/lam)^k ≤ C := fun k => by
    refine (mul_le_mul_of_nonneg_right (hC k) (pow_nonneg zp.le k)).trans_eq ?_
    rw [mul_assoc,← mul_pow,show lam/y*(y/lam) = 1 by field_simp,one_pow,mul_one]
  have C0 : 0 ≤ C := (mul_nonneg (h.ap 0).le (pow_nonneg zp.le 0)).trans (hC' 0)
  set β := lam/(y*a) with hβ
  have b1 : 1 ≤ β := by
    rw [hβ,le_div_iff₀ (mul_pos y0 a0)]; nlinarith
  set θ := t*β^m with hθ
  have θ0 : 0 ≤ θ := by positivity
  -- (ms+1)θ^s → 0
  have l0 : Tendsto (fun s : ℕ => (m*(s*θ^s)+θ^s)*(C/c)) atTop (𝓝 ((m*0+0)*(C/c))) :=
    (((tendsto_self_mul_const_pow_of_lt_one θ0 ha).const_mul _).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one θ0 ha)).mul_const _
  rw [mul_zero,zero_add,zero_mul] at l0
  have ds : Tendsto (fun n : ℕ => n/m+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (show m ≠ 0 by omega))
  filter_upwards [(l0.comp ds).eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with n hn
  set s := n/m+1 with hs
  change (m*(s*θ^s)+θ^s)*(C/c) < 1 at hn
  have ns : n ≤ m*s := by
    rw [hs]; have := Nat.div_add_mod n m; have := Nat.mod_lt n (show 0 < m by omega); nlinarith
  have v := h.visits zp (by rw [div_mul_cancel₀ _ lp.ne']; exact y1.le) n s (ht n) hC'
  have sl : (s:ℝ) ≤ n/m+1 := by rw [hs]; push_cast; linarith [Nat.cast_div_le (α := ℝ) (m := n) (n := m)]
  have an := h.ap n
  have key : t^s*(n+1)*C/(y/lam)^n ≤ coeff n A := by
    have e : 1/(y/lam)^n = β^n*a^n := by
      rw [← mul_pow,hβ,one_div,← inv_pow]; congr 1; field_simp
    have x1 : t^s*β^n ≤ θ^s := by
      rw [hθ,mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1 ns) (pow_nonneg t0 s)
    have x2 : (n:ℝ)+1 ≤ m*s+1 := by have : (n:ℝ) ≤ m*s := by exact_mod_cast ns
                                    linarith
    calc t^s*(n+1)*C/(y/lam)^n = (t^s*β^n)*(n+1)*(C/c)*(c*a^n) := by
          rw [div_eq_mul_one_div,e]; field_simp
      _ ≤ θ^s*(m*s+1)*(C/c)*(c*a^n) := by gcongr
      _ = ((m*(s*θ^s)+θ^s)*(C/c))*(c*a^n) := by ring
      _ ≤ 1*(c*a^n) := mul_le_mul_of_nonneg_right hn.le (by positivity)
      _ ≤ _ := by rw [one_mul]; exact hc n
  nlinarith [mul_le_mul_of_nonneg_right sl an.le]

/-- The renewal theorem for the returns. -/
theorem Vs.limit (h : Vs F R B A lam) (g : Good F lam) :
    let δ := Nat.setGcd {q | 0 < coeff q F}
    1 ≤ δ ∧ ∃ c > 0, Tendsto (fun k => coeff (δ*k) R/lam^(δ*k)) atTop (𝓝 c) := by
  intro δ
  have lp : 0 < lam := by linarith [h.l1]
  have gp : ∀ q, 0 < gq F lam q ↔ 0 < coeff q F := fun q => div_pos_iff_of_pos_right (pow_pos lp q)
  have g0 : gq F lam 0 = 0 := by unfold gq; rw [h.f0,zero_div]
  have dv : ∀ q, ¬δ ∣ q → gq F lam q = 0 := fun q hq => by
    by_contra c
    exact hq (Nat.setGcd_dvd_of_mem ((gp q).1 (lt_of_le_of_ne (h.gq_nonneg q) (Ne.symm c))))
  have d1 : 1 ≤ δ := by
    by_contra c
    have d0 : Nat.setGcd {q | 0 < coeff q F} = 0 := by change δ = 0; omega
    have z : ∀ q, gq F lam q = 0 := fun q => by
      by_contra e
      have := Nat.setGcd_eq_zero_iff.1 d0 ((gp q).1 (lt_of_le_of_ne (h.gq_nonneg q) (Ne.symm e)))
      rw [Set.mem_singleton_iff] at this
      exact e (this ▸ g0)
    have := g.1.unique (by simp_rw [funext z]; exact hasSum_zero)
    norm_num at this
  have inj : Function.Injective fun k => δ*k := fun a b e => Nat.eq_of_mul_eq_mul_left d1 e
  have nr : ∀ q, q ∉ Set.range (fun k => δ*k) → ¬δ ∣ q := fun q hq ⟨k,e⟩ => hq ⟨k,e.symm⟩
  have rc : ∀ n, coeff (n+1) R/lam^(n+1) =
      ∑ k ∈ range (n+2), gq F lam k*(coeff (n+1-k) R/lam^(n+1-k)) := fun n => by
    conv_lhs => rw [h.ren]
    rw [map_add,coeff_one,ite_eq_right (Nat.succ_ne_zero n),zero_add,coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_div]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    dsimp only; unfold gq
    rw [div_mul_div_comm,← pow_add]; congr 2; omega
  have rn : Ren.Rn (fun k => gq F lam (δ*k)) (fun k => coeff (δ*k) R/lam^(δ*k)) := by
    refine ⟨fun k => h.gq_nonneg _,by rw [Nat.mul_zero]; exact g0,?_,?_,?_,fun n => ?_⟩
    · exact (inj.hasSum_iff fun q hq => dv q (nr q hq)).2 g.1
    · have := g.2.comp_injective inj
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg k.cast_nonneg (h.gq_nonneg _)) (fun k => ?_) this
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_mul_of_pos_left k d1)) (h.gq_nonneg _)
    · have : coeff 0 R = 1 := by
        rw [h.ren,map_add,coeff_mul]; simp [h.f0]
      rw [Nat.mul_zero,this]; simp
    · obtain ⟨N,hN⟩ : ∃ N, δ*(n+1) = N+1 := ⟨δ*(n+1)-1,by have := Nat.mul_pos d1 (show 0 < n+1 by omega); omega⟩
      rw [hN,rc]
      symm
      refine sum_of_injOn (fun k => δ*k) (inj.injOn) (fun k hk => ?_) (fun q hq nq => ?_) (fun k hk => ?_)
      · have := mem_range.1 (mem_coe.1 hk)
        have := Nat.mul_le_mul_left δ (show k ≤ n+1 by omega)
        exact mem_coe.2 (mem_range.2 (show δ*k < N+2 by omega))
      · rw [dv q fun ⟨k,e⟩ => nq ⟨k,mem_coe.2 (mem_range.2 ?_),e.symm⟩,zero_mul]
        have := mem_range.1 hq
        have := Nat.le_of_mul_le_mul_left (show δ*k ≤ δ*(n+1) by omega) d1
        omega
      · rw [Nat.mul_sub,hN]
  have gc : Nat.setGcd {k | 0 < gq F lam (δ*k)} = 1 := by
    refine Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left d1 ?_)
    rw [Nat.mul_one]
    refine Nat.dvd_setGcd_iff.2 fun q hq => ?_
    obtain ⟨k,rfl⟩ := Nat.setGcd_dvd_of_mem hq
    exact Nat.mul_dvd_mul_left _ (Nat.setGcd_dvd_of_mem ((gp _).2 hq))
  have := rn.limit gc
  exact ⟨d1,_,inv_pos.2 this.1,this.2⟩

end Kol.Vis
