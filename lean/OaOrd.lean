import OaPar
import OaCount
import OaThm

/-!
# relatives/odd-alphabet-complexity, Theorem 3: the exact order over two odd letters

* `Tk a b k`: generation k of the tree; `SS a b s k` = Σ (|w|+2)^(-s) over it; `Ph a b s` the limit
  of log SS / k.
* `Odds.pressure`: for s ≥ 0 the limit exists, is continuous and strictly decreasing, is log 2 at 0
  and tends to −∞, and it has exactly one zero d > 0.
* `Odds.PI_order`: Π(n) lies between two constant multiples of n^(1+d).
* `Odds.d_gt`: d > D = log 2/log((a+b)/2).
* `Odds.order`: p(n) lies between two constant multiples of n^(1+d) for every n ≥ 1, under the
  hypothesis `CH a b`, the inequality of Cassaigne and Henry
  1 + n + Π(n) ≤ p(n) ≤ 1 + n + 3Π(n).
-/

namespace Kol.Oa
open List Filter Topology

/-- The inequality of Cassaigne and Henry, a hypothesis here. -/
def CH (a b : ℕ) : Prop := ∀ n, 1+n+PI a b n ≤ pn a b n ∧ pn a b n ≤ 1+n+3*PI a b n

def Tk (a b k : ℕ) : Finset (List Bool) := (bt k).image (nd a b)
noncomputable def SS (a b : ℕ) (s : ℝ) (k : ℕ) : ℝ := ∑ w ∈ Tk a b k, ((w.length : ℝ)+2)^(-s)
noncomputable def Ph (a b : ℕ) (s : ℝ) : ℝ := limUnder atTop fun k : ℕ => Real.log (SS a b s k)/k

variable {a b : ℕ} {d : ℝ}

lemma ln_ge (ha : 1 ≤ a) (hb : a < b) (s : List Bool) : s.length ≤ ln a b s := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have := (ln_le hb x s).2
    have := Nat.le_mul_of_pos_left (ln a b s) ha
    rw [length_cons]; omega

lemma nd_inj (ha : 1 ≤ a) (hb : a < b) : Function.Injective (nd a b) := by
  have p (x s) : ln a b (x::s) ≠ 0 := by
    have := ln_ge ha hb (x::s); rw [length_cons] at this; omega
  have key : ∀ s t : List Bool, rn a b s = rn a b t → s = t := by
    intro s
    induction s with
    | nil =>
      intro t e
      rcases t with _ | ⟨x,t⟩
      · rfl
      · exact absurd (by rw [ln_eq,← e]; rfl) (p x t)
    | cons q s ih =>
      intro t e
      rcases t with _ | ⟨x,t⟩
      · exact absurd (by rw [ln_eq,e]; rfl) (p q s)
      · obtain ⟨rfl,e'⟩ := Q_inj ha hb e
        rw [ih t e']
  intro s t e
  rw [nd_eq,nd_eq] at e
  exact key s t (reverse_injective e)

/-! ### Sums over strings of choices and over sign words -/

lemma sum_sg (F : List Bool → ℝ) (k : ℕ) :
    ∀ p q, ∑ t ∈ bt k, F (sg (p::q::t)) = ∑ u ∈ bt k, F u := by
  induction k generalizing F with
  | zero => intro p q; simp [bt,sg]
  | succ k ih =>
    intro p q
    rw [sum_bt,sum_bt,Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp only [sg]
    have i1 := ih (fun u => F ((q ^^ true)::u)) q true
    have i2 := ih (fun u => F ((q ^^ false)::u)) q false
    rw [i1,i2]
    cases q
    · rfl
    · exact add_comm _ _

lemma sum_two (F : List Bool → ℝ) (k : ℕ) :
    ∑ s ∈ bt (k+2), F (sg s) = 4*∑ u ∈ bt k, F u := by
  rw [sum_bt,sum_bt]
  simp only [Finset.sum_add_distrib,sum_sg]
  ring

/-- The number of strings shorter than m with Z < N. -/
noncomputable def cG (a b : ℕ) (N : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, ∑ s ∈ bt k, if ZZ a b s < N then 1 else 0

lemma cG_tot {Z : List Bool → ℝ} (hZ : ∀ p q t, Z (sg (p::q::t)) = ZZ a b (p::q::t)) (N : ℝ) (m : ℕ) :
    4*tot Z N m [] ≤ cG a b N (m+2) ∧ cG a b N (m+2) ≤ 3+4*tot Z N m [] := by
  have e : cG a b N (m+2) = 4*tot Z N m []+∑ s ∈ bt 1, (if ZZ a b s < N then 1 else 0)+
      ∑ s ∈ bt 0, (if ZZ a b s < N then 1 else 0) := by
    unfold cG tot
    rw [Finset.sum_range_succ',Finset.sum_range_succ',Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold cnt
    rw [← sum_two]
    refine Finset.sum_congr rfl fun s hs => ?_
    rcases s with _ | ⟨p,_ | ⟨q,t⟩⟩
    · have := (mem_bt _ _).1 hs; simp at this
    · have := (mem_bt _ _).1 hs; simp at this
    · rw [append_nil,hZ]
  have g (k) : 0 ≤ ∑ s ∈ bt k, (if ZZ a b s < N then (1 : ℝ) else 0) ∧
      ∑ s ∈ bt k, (if ZZ a b s < N then (1 : ℝ) else 0) ≤ 2^k := by
    constructor
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · calc _ ≤ ∑ s ∈ bt k, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = 2^k := by rw [Finset.sum_const,card_bt,nsmul_eq_mul,mul_one]; norm_num
  have g0 := g 0; have g1 := g 1
  rw [e]
  constructor <;> linarith

lemma tot_mono {Z : List Bool → ℝ} {N N' : ℝ} (h : N ≤ N') (m u) : tot Z N m u ≤ tot Z N' m u := by
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun v _ => ?_
  by_cases z : Z (v++u) < N
  · rw [ite_eq_left z,ite_eq_left (z.trans_le h)]
  · rw [ite_eq_right z]; split_ifs <;> norm_num

/-- Π as a sum over strings. -/
lemma PI_eq (ha : 1 ≤ a) (hb : a < b) {n m : ℕ} (hm : n ≤ m) :
    PI a b n = ∑ k ∈ Finset.range m, ∑ s ∈ bt k, (n-ln a b s-1) := by
  classical
  have dj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) bt := by
    intro i _ j _ ij
    rw [Function.onFun,Finset.disjoint_left]
    intro s h1 h2
    exact ij (((mem_bt _ _).1 h1).symm.trans ((mem_bt _ _).1 h2))
  rw [PI,Tr,finsum_mem_range (nd_inj ha hb),← Finset.sum_biUnion dj]
  refine finsum_eq_sum_of_support_subset _ fun s hs => ?_
  have : n-(nd a b s).length-1 ≠ 0 := hs
  have := ln_ge ha hb s
  unfold ln at this
  rw [Finset.mem_coe,Finset.mem_biUnion]
  exact ⟨s.length,Finset.mem_range.2 (by omega),(mem_bt _ _).2 rfl⟩

lemma PI_cG (ha : 1 ≤ a) (hb : a < b) {n m : ℕ} (hm : n ≤ m) :
    (n : ℝ)/2*cG a b (n/2+1) m ≤ PI a b n ∧ (PI a b n : ℝ) ≤ n*cG a b (n+1) m := by
  rw [PI_eq ha hb hm]
  push_cast
  unfold cG
  constructor <;> rw [Finset.mul_sum] <;> refine Finset.sum_le_sum fun k _ => ?_ <;>
    rw [Finset.mul_sum] <;> refine Finset.sum_le_sum fun s _ => ?_
  · split_ifs with z
    · have : (n : ℝ) ≤ ((n-ln a b s-1 : ℕ) : ℝ)+ln a b s+1 := by
        have : n ≤ (n-ln a b s-1)+ln a b s+1 := by omega
        exact_mod_cast this
      unfold ZZ at z; linarith
    · rw [mul_zero]; positivity
  · split_ifs with z
    · rw [mul_one]; exact_mod_cast (by omega : n-ln a b s-1 ≤ n)
    · have : ¬ln a b s+2 < n+1 := fun q => z (by unfold ZZ; exact_mod_cast q)
      rw [show n-ln a b s-1 = 0 by omega]; simp

/-! ### The limit function -/

lemma SS_eq (ha : 1 ≤ a) (hb : a < b) (s : ℝ) (k : ℕ) :
    SS a b s k = ∑ t ∈ bt k, ZZ a b t^(-s) := by
  unfold SS Tk
  rw [Finset.sum_image fun _ _ _ _ e => nd_inj ha hb e]; rfl

variable {R Q Z : List Bool → ℝ} {c K c1 L B : ℝ}

lemma SS_lim (ha : 1 ≤ a) (hb : a < b) (S : Sys R Q Z c K c1 L B)
    (hZ : ∀ p q t, Z (sg (p::q::t)) = ZZ a b (p::q::t)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun k : ℕ => Real.log (SS a b s k)/k) atTop (𝓝 (ph R c s)) := by
  have e (k) : SS a b s (k+2) = 4*∑ u ∈ bt k, Z u^(-s) := by
    rw [SS_eq ha hb,← sum_two]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases t with _ | ⟨p,_ | ⟨q,t⟩⟩
    · have := (mem_bt _ _).1 ht; simp at this
    · have := (mem_bt _ _).1 ht; simp at this
    · rw [hZ]
  have t1 : Tendsto (fun k : ℕ => Real.log (SS a b s (k+2))/k) atTop (𝓝 (ph R c s)) := by
    refine rate_congr (k1 := 4) (k2 := 4*4^s) (by norm_num) (fun k => U_pos S.Rp s k) (fun k => ?_)
      (S.ph_lim hs)
    rw [e k]
    unfold U
    constructor
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by norm_num)
      exact anti (zero_lt_one.trans_le (S.Z1 u)) (S.ZR u) hs
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have z := S.Z1 u
      have := anti (S.Rp u) (S.RZ u) hs
      rw [Real.mul_rpow (by norm_num) (by linarith)] at this
      calc Z u^(-s) = 4^s*(4^(-s)*Z u^(-s)) := by
            rw [← mul_assoc,← Real.rpow_add (by norm_num),add_neg_cancel,Real.rpow_zero,one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have t2 : Tendsto (fun k : ℕ => (k : ℝ)/(k+2)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 2
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  have t3 := t1.mul t2
  rw [mul_one] at t3
  refine t3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  push_cast; field_simp

lemma Ph_eq (ha : 1 ≤ a) (hb : a < b) (S : Sys R Q Z c K c1 L B)
    (hZ : ∀ p q t, Z (sg (p::q::t)) = ZZ a b (p::q::t)) {s : ℝ} (hs : 0 ≤ s) :
    Ph a b s = ph R c s := (SS_lim ha hb S hZ hs).limUnder_eq

namespace Odds
variable (h : Odds a b)
include h

/-- The limit function of the tree and its zero d. -/
theorem pressure :
    (∀ s, 0 ≤ s → Tendsto (fun k : ℕ => Real.log (SS a b s k)/k) atTop (𝓝 (Ph a b s))) ∧
    ContinuousOn (Ph a b) (Set.Ici 0) ∧ StrictAntiOn (Ph a b) (Set.Ici 0) ∧
    Ph a b 0 = Real.log 2 ∧ Tendsto (Ph a b) atTop atBot ∧ ∃! d, 0 < d ∧ Ph a b d = 0 := by
  obtain ⟨R,Q,Z,c,K,c1,L,B,S,hZ⟩ := h.sys
  have e {s : ℝ} (hs : 0 ≤ s) := Ph_eq h.one h.lt S hZ hs
  refine ⟨fun s hs => by rw [e hs]; exact SS_lim h.one h.lt S hZ hs,
    S.ph_cont.congr fun s hs => e hs,S.ph_anti.congr fun s hs => (e hs).symm,
    (e le_rfl).trans S.ph_zero,?_,?_⟩
  · refine S.ph_bot.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    exact (e hs).symm
  · obtain ⟨d,hd,u⟩ := S.exists_d
    exact ⟨d,⟨hd.1,(e hd.1.le).trans hd.2⟩,fun y hy => u y ⟨hy.1,(e hy.1.le).symm.trans hy.2⟩⟩

/-- The order of Π. -/
theorem PI_order (hd : 0 < d) (z : Ph a b d = 0) : ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
    (∀ n : ℕ, 1 ≤ n → (PI a b n : ℝ) ≤ K*(n : ℝ)^(1+d)) ∧
    ∃ n0 : ℕ, ∀ n, n0 ≤ n → k*(n : ℝ)^(1+d) ≤ PI a b n := by
  obtain ⟨R,Q,Z,c,K,c1,L,B,S,hZ⟩ := h.sys
  rw [Ph_eq h.one h.lt S hZ hd.le] at z
  obtain ⟨k1,p1,h1⟩ := S.count_le hd z
  obtain ⟨k2,p2,h2⟩ := S.count_ge hd z
  have z1 := S.Z1 []
  refine ⟨2*k2*(1/2)^d,3+4*(k1*(2+Z [])^d),by positivity,by positivity,fun n hn => ?_,?_⟩
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have a1 := (PI_cG h.one h.lt (show n ≤ n+2 by omega)).2
    have a2 := (cG_tot hZ (n+1) n).2
    have a3 := tot_mono (Z := Z) (show (n : ℝ)+1 ≤ (2+Z [])*n by nlinarith) n []
    have a4 := h1 ((2+Z [])*n) (by nlinarith) n
    rw [Real.mul_rpow (by linarith) (by linarith)] at a4
    have o : 1 ≤ (n : ℝ)^d := Real.one_le_rpow n1 hd.le
    rw [Real.rpow_add (by linarith),Real.rpow_one]
    calc _ ≤ (n : ℝ)*cG a b (n+1) (n+2) := a1
      _ ≤ n*((3+4*(k1*(2+Z [])^d))*(n : ℝ)^d) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        linarith
      _ = _ := by ring
  · obtain ⟨n0,hn0⟩ := exists_nat_gt (2*Z [])
    refine ⟨n0+1,fun n hn => ?_⟩
    have n1 : (n0 : ℝ)+1 ≤ n := by exact_mod_cast hn
    have n0' : (0 : ℝ) ≤ n0 := by positivity
    obtain ⟨m0,hm⟩ := h2 (n/2+1) (by linarith)
    have a1 := (PI_cG h.one h.lt (show n ≤ max n m0+2 by omega)).1
    have a2 := (cG_tot hZ (n/2+1) (max n m0)).1
    have a3 := hm (max n m0) (le_max_right _ _)
    have a4 : (n : ℝ)^d*(1/2)^d ≤ (n/2+1)^d := by
      rw [← Real.mul_rpow (by linarith) (by norm_num)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hd.le
    have a5 := mul_le_mul_of_nonneg_left a4 p2.le
    rw [Real.rpow_add (by linarith),Real.rpow_one]
    calc _ = (n : ℝ)/2*(4*(k2*((n : ℝ)^d*(1/2)^d))) := by ring
      _ ≤ (n : ℝ)/2*cG a b (n/2+1) (max n m0+2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        linarith
      _ ≤ _ := a1

/-- d > D, that is 1 + d > ρ. -/
theorem d_gt (hd : 0 < d) (z : Ph a b d = 0) : DD a b < d := by
  have gt := h.t_gt h.kap_pos h.kap
  change _ < tt a b (k0 a b) at gt
  refine gt.trans_le ?_
  by_contra nt
  have lt := not_le.1 nt
  set t := tt a b (k0 a b)
  obtain ⟨-,K,-,K0,up,-⟩ := h.PI_order hd z
  have Y1 := h.Y1
  have cp := h.cpos
  set Y := cc a b*mm a b^2 with Y0
  have tp : 0 < t := h.t_pos h.kap_pos h.kap
  have g : Tendsto (fun n : ℕ => (n : ℝ)^(t-d)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,⟨n1,n2⟩,n3⟩ := ((g.eventually_gt_atTop (4*(8*Y)^t*K)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (8*Y))).and (eventually_ge_atTop 1) |>.exists
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast n3
  have p := h.PI_low h.kap_pos h.kap n2
  change ((n : ℝ)/(8*Y))^t*_ ≤ _ at p
  have q : 0 < ((n : ℝ)/(8*Y))^t := by positivity
  have p1 : ((n : ℝ)/(8*Y))^t*(n/4) ≤ K*(n : ℝ)^(1+d) := by
    refine (mul_le_mul_of_nonneg_left ?_ q.le).trans (p.trans (up n n3))
    linarith
  have y0 : 0 < (8*Y)^t := by positivity
  rw [Real.div_rpow (by linarith) (by linarith),Real.rpow_add (by linarith),Real.rpow_one,
    show (n : ℝ)^t = (n : ℝ)^(t-d)*(n : ℝ)^d by rw [← Real.rpow_add (by linarith)]; congr 1; ring] at p1
  have nd : 0 < (n : ℝ)^d := by positivity
  have p2 : (n : ℝ)^(t-d)*(n*(n : ℝ)^d) ≤ 4*(8*Y)^t*K*(n*(n : ℝ)^d) := by
    have e : (n : ℝ)^(t-d)*(n : ℝ)^d/(8*Y)^t*(n/4) = (n : ℝ)^(t-d)*(n*(n : ℝ)^d)/(4*(8*Y)^t) := by
      field_simp
    rw [e,div_le_iff₀ (by positivity)] at p1
    linarith
  exact absurd (le_of_mul_le_mul_right p2 (by positivity)) (not_le.2 n1)

/-- **Theorem 3**: the exact order of p, under the inequality of Cassaigne and Henry. -/
theorem order (ch : CH a b) (hd : 0 < d) (z : Ph a b d = 0) : ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
    ∀ n : ℕ, 1 ≤ n → k*(n : ℝ)^(1+d) ≤ pn a b n ∧ (pn a b n : ℝ) ≤ K*(n : ℝ)^(1+d) := by
  obtain ⟨k,K,k0,K0,up,n0,low⟩ := h.PI_order hd z
  refine ⟨min k (1/((n0 : ℝ)+1)^(1+d)),2+3*K,by positivity,by positivity,fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n : ℝ)^(1+d) := by positivity
  have c1 : (1 : ℝ)+n+PI a b n ≤ pn a b n := by exact_mod_cast (ch n).1
  have c2 : (pn a b n : ℝ) ≤ 1+n+3*PI a b n := by exact_mod_cast (ch n).2
  have p0 : (0 : ℝ) ≤ PI a b n := by positivity
  constructor
  · rcases le_total n0 n with g | g
    · have := low n g
      have := mul_le_mul_of_nonneg_right (min_le_left k (1/((n0 : ℝ)+1)^(1+d))) np.le
      linarith
    · have q := mul_le_mul_of_nonneg_right (min_le_right k (1/((n0 : ℝ)+1)^(1+d))) np.le
      have g' : (n : ℝ) ≤ n0 := by exact_mod_cast g
      have : (n : ℝ)^(1+d) ≤ ((n0 : ℝ)+1)^(1+d) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have : 1/((n0 : ℝ)+1)^(1+d)*(n : ℝ)^(1+d) ≤ 1 := by
        rw [one_div_mul_eq_div]; exact div_le_one_of_le₀ this (by positivity)
      linarith
  · have := up n hn
    have o : (n : ℝ) ≤ (n : ℝ)^(1+d) := by
      have := Real.rpow_le_rpow_of_exponent_le n1 (show (1 : ℝ) ≤ 1+d by linarith)
      rwa [Real.rpow_one] at this
    linarith

end Odds
end Kol.Oa
#print axioms Kol.Oa.Odds.pressure
#print axioms Kol.Oa.Odds.PI_order
#print axioms Kol.Oa.Odds.d_gt
#print axioms Kol.Oa.Odds.order
