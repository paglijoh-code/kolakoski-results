import OaLim
import OaCH

/-!
# relatives/odd-alphabet-complexity, Theorems 2 and 4

For all letters 1 ≤ a < b, with d the zero of the limit function `Ph a b`, D = log 2/log((a+b)/2):

* `theorem_two`: log p(n)/log n tends to 1 + d; d ≥ D (`D_le`), with equality for even letters
  (`even_eq`) and strict inequality for odd ones (`Odds.d_gt`).
* `lower_d`: p(n) ≥ k·n^(1+d) for every n ≥ 1, with a constant k > 0. This is more than the note says.
  It is proved by comparing, over the words that first reach size x, the sums at a depth where
  the sums of the powers −d are nearly maximal.
* `theorem_four`: p(n) lies between two constant multiples of n^(1+D) if and only if the sums
  M_k(−D) are bounded; if they are not, p(n)/n^(1+D) tends to infinity.
-/

namespace Kol.Oa
open List Filter Topology

variable {a b : ℕ} {s d : ℝ}

/-! ### Counting by a threshold in a binary tree -/

variable {Z : List Bool → ℝ} {x K : ℝ}

/-- If the sums below every word of size ≥ x are at most K, the whole sum is at most K(1 + count). -/
lemma leaf_up {k0 : ℕ} (hK : ∀ j ≤ k0, ∀ v, x ≤ Z v → WW Z s j v ≤ K)
    (dp : ∀ v : List Bool, v.length = k0 → x ≤ Z v) (K0 : 0 ≤ K) (j : ℕ) :
    ∀ v : List Bool, v.length+j = k0 → WW Z s j v ≤ K*(1+tot Z x j v) := by
  induction j with
  | zero =>
    intro v hv
    have := hK 0 (by omega) v (dp v (by omega))
    simpa [tot] using this
  | succ j ih =>
    intro v hv
    rcases le_or_gt x (Z v) with g | g
    · have := hK (j+1) (by omega) v g
      nlinarith [mul_nonneg K0 (tot_nn (Z := Z) (N := x) (j+1) v)]
    · have h1 := ih (true::v) (by rw [length_cons]; omega)
      have h2 := ih (false::v) (by rw [length_cons]; omega)
      rw [WW_succ,tot_succ,ite_eq_left g]; linarith

/-- With a supermartingale bound the count is at most the sum. -/
lemma leaf_low {β : ℝ} (hs : 0 ≤ s) (pos : ∀ v, 0 < Z v)
    (mono : ∀ q v, Z v ≤ Z (q::v)) (up : ∀ q v, Z (q::v) ≤ β*Z v) (β0 : 0 < β)
    (sub : ∀ v, Z v^(-s) ≤ Z (true::v)^(-s)+Z (false::v)^(-s)) (j : ℕ) :
    ∀ v, Z v ≤ β*x → (β*x)^(-s)*(1+tot Z x j v) ≤ WW Z s j v := by
  have base (j : ℕ) : ∀ v, Z v^(-s) ≤ WW Z s j v := by
    induction j with
    | zero => intro v; simp [WW,bt]
    | succ j ih => intro v; rw [WW_succ]; linarith [sub v,ih (true::v),ih (false::v)]
  have zero (j : ℕ) : ∀ v, x ≤ Z v → tot Z x j v = 0 := by
    induction j with
    | zero => intro v _; simp [tot]
    | succ j ih =>
      intro v g
      rw [tot_succ,ite_eq_right (not_lt.2 g),ih _ (g.trans (mono _ _)),ih _ (g.trans (mono _ _))]; ring
  induction j with
  | zero =>
    intro v hv
    refine le_trans ?_ (base 0 v)
    simpa [tot] using anti (pos v) hv hs
  | succ j ih =>
    intro v hv
    rcases le_or_gt x (Z v) with g | g
    · rw [zero _ v g,add_zero,mul_one]; exact (anti (pos v) hv hs).trans (base _ v)
    · have c (q) : Z (q::v) ≤ β*x := (up q v).trans (mul_le_mul_of_nonneg_left g.le β0.le)
      rw [WW_succ,tot_succ,ite_eq_left g]
      have := ih _ (c true); have := ih _ (c false); linarith

/-- Stopping later: the sum at a depth where all sizes are below x is at most the sum at the leaves. -/
lemma leaf_stop (hs : 0 ≤ s) (hx : 0 < x) {k0 j0 : ℕ}
    (sub : ∀ v, Z v^(-s) ≤ Z (true::v)^(-s)+Z (false::v)^(-s))
    (dp : ∀ v : List Bool, v.length = k0 → x ≤ Z v) (sh : ∀ v : List Bool, v.length < j0 → Z v < x)
    (m : ℕ) : ∀ j ≤ m, ∀ v : List Bool, v.length+m = k0 → v.length+j = j0 →
      WW Z s j v ≤ x^(-s)*(1+tot Z x m v) := by
  have xp : 0 < x^(-s) := by positivity
  induction m with
  | zero =>
    intro j hj v h1 _
    obtain rfl : j = 0 := by omega
    simpa [WW,bt,tot] using anti hx (dp v (by omega)) hs
  | succ m ih =>
    intro j hj v h1 h2
    cases j with
    | zero =>
      have e (w) : WW Z s 0 w = Z w^(-s) := by simp [WW,bt]
      rcases le_or_gt x (Z v) with g | g
      · rw [e]
        have := anti hx g hs
        nlinarith [mul_nonneg xp.le (tot_nn (Z := Z) (N := x) (m+1) v)]
      · -- here v is below x: go on with its children
        have key (m : ℕ) : ∀ w : List Bool, w.length+m = k0 → Z w^(-s) ≤ x^(-s)*(1+tot Z x m w) := by
          induction m with
          | zero => intro w hw; simpa [tot] using anti hx (dp w (by omega)) hs
          | succ m ih =>
            intro w hw
            rcases le_or_gt x (Z w) with g | g
            · have := anti hx g hs
              nlinarith [mul_nonneg xp.le (tot_nn (Z := Z) (N := x) (m+1) w)]
            · have := ih (true::w) (by rw [length_cons]; omega)
              have := ih (false::w) (by rw [length_cons]; omega)
              rw [tot_succ,ite_eq_left g]; linarith [sub w]
        rw [e]; exact key _ v h1
    | succ j =>
      have g := sh v (by omega)
      have := ih j (by omega) (true::v) (by rw [length_cons]; omega) (by rw [length_cons]; omega)
      have := ih j (by omega) (false::v) (by rw [length_cons]; omega) (by rw [length_cons]; omega)
      rw [WW_succ,tot_succ,ite_eq_left g]; linarith

lemma tot_le_tot {m m' : ℕ} (h : m ≤ m') (N : ℝ) (v) : tot Z N m v ≤ tot Z N m' v :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma cG_eq (N : ℝ) (m : ℕ) : cG a b N m = tot (ZZ a b) N m [] := by
  unfold cG tot cnt; simp only [append_nil]

/-! ### The lower bound at every s with nonnegative rate -/

/-- Indices at which a positive sequence is nearly maximal so far, when it does not tend to 0. -/
lemma record {M : ℕ → ℝ} {C : ℝ} (C0 : 0 < C) (h : ∀ n, 1 ≤ n → 1 ≤ C*M n) (M0 : 1 ≤ C*M 0) :
    ∃ R, 0 < R ∧ ∀ k0, ∃ k ≥ k0, ∀ j ≤ k, M j ≤ R*M k := by
  have p (n) : 1 ≤ C*M n := by rcases Nat.eq_zero_or_pos n with rfl | g; exacts [M0,h n g]
  have q (n) : 0 < M n := pos_of_mul_pos_right (zero_lt_one.trans_le (p n)) C0.le
  by_cases bd : ∃ B, ∀ n, M n ≤ B
  · obtain ⟨B,hB⟩ := bd
    have B0 : 0 < B := (q 0).trans_le (hB 0)
    refine ⟨B*C,by positivity,fun k0 => ⟨k0,le_rfl,fun j _ => (hB j).trans ?_⟩⟩
    rw [mul_assoc]; exact le_mul_of_one_le_right B0.le (p k0)
  · push Not at bd
    refine ⟨1,one_pos,fun k0 => ?_⟩
    obtain ⟨i,-,hi⟩ := Finset.exists_max_image (Finset.range (k0+1)) M ⟨0,by simp⟩
    obtain ⟨n,hn⟩ := bd (M i)
    obtain ⟨k,hk,hk'⟩ := Finset.exists_max_image (Finset.range (n+1)) M ⟨0,by simp⟩
    have nk := hk' n (by simp)
    refine ⟨k,?_,fun j hj => ?_⟩
    · by_contra g
      have := hi k (Finset.mem_range.2 (by omega)); linarith
    · rw [one_mul]; exact hk' j (Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega))

lemma WW_tree (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) (j : ℕ) {v : List Bool} (hv : v ≠ []) :
    WW (ZZ a b) s j v ≤ (6*b : ℝ)^s*ZZ a b v^(-s)*Mk a b (-s) j := by
  obtain ⟨q,w,rfl⟩ := exists_cons_of_ne_nil hv
  have r : Rn b (rn a b (q::w)) := Rn_Q ha hb q _
  obtain ⟨Φ,g,l⟩ := split_tree (a := a) (b := b) (rn a b (q::w))
  have e (u : List Bool) : ZZ a b (u++q::w) = ((Tx a b (rn a b (q::w)) u.reverse).length : ℝ)+2 := by
    unfold ZZ; rw [ln_Tx,reverse_append,Tx_append,← rn_eq_Tx]
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have l2 : (2 : ℝ) ≤ (rn a b (q::w)).length := by exact_mod_cast r.1
  have z : ZZ a b (q::w) ≤ 2*(rn a b (q::w)).length := by unfold ZZ; rw [ln_eq]; linarith
  have z0 := ZZ_two (a := a) (b := b) (q::w)
  unfold WW
  simp only [e]
  rw [good_reverse j fun u => (((Tx a b (rn a b (q::w)) u).length : ℝ)+2)^(-s)]
  refine (key_Rn ha hb r hs g (W := fun u => ((Tx a b (rn a b (q::w)) u).length : ℝ)+2)
    (fun u => ?_) j).trans ?_
  · have : ((∑ i ∈ Finset.range ((rn a b (q::w)).count true), (Ex a b [true] (Φ i u)).length : ℕ) : ℝ) ≤
      ((Tx a b (rn a b (q::w)) u).length : ℝ) := by exact_mod_cast l u
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (M_pos ha hb _ _).le
    have t := anti (by linarith) z hs
    rw [Real.mul_rpow (by norm_num) (by linarith)] at t
    calc _ = (3*b : ℝ)^s*2^s*(2^(-s)*((rn a b (q::w)).length : ℝ)^(-s)) := by
          have : (2 : ℝ)^s*2^(-s) = 1 := by
            rw [← Real.rpow_add (by norm_num),add_neg_cancel,Real.rpow_zero]
          linear_combination (-((3*b : ℝ)^s*((rn a b (q::w)).length : ℝ)^(-s)))*this
      _ ≤ (3*b : ℝ)^s*2^s*ZZ a b (q::w)^(-s) := mul_le_mul_of_nonneg_left t (by positivity)
      _ = _ := by rw [← Real.mul_rpow (by positivity) (by norm_num)]; congr 2; ring

theorem count_low (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) (z : 0 ≤ Ph a b s) :
    ∃ k, 0 < k ∧ ∀ x : ℝ, 2 < x → ∃ m0, ∀ m, m0 ≤ m → k*x^s ≤ cG a b x m := by
  have C := C_ge ha hb hs
  have C0 : 0 < (3*b : ℝ)^s := by linarith
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨R,R0,hR⟩ := record C0 (M := Mk a b (-s)) (fun n hn => by
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have := mul_nonneg (z.trans (Ph_le_M ha hb hs hn)) n0.le
    rw [div_mul_cancel₀ _ n0.ne'] at this
    exact (Real.log_nonneg_iff (mul_pos C0 (M_pos ha hb _ _))).1 this) (by rw [M_zero,mul_one]; exact C)
  obtain ⟨k1,_,p1,_,h1⟩ := S_M ha hb zero_lt_two hs
  set E := (6*b : ℝ)^s*R with hE
  have E0 : 0 < E := by positivity
  refine ⟨k1/(2*E),by positivity,fun x hx => ?_⟩
  obtain ⟨k0,hk0⟩ := exists_nat_ge x
  obtain ⟨k,kk,hk⟩ := hR (k0+1)
  have Mp := M_pos ha hb (-s) k
  have xp : 0 < x^s := by positivity
  have l := leaf_up (Z := ZZ a b) (s := s) (x := x) (K := E*x^(-s)*Mk a b (-s) k) (k0 := k)
    (fun j hj v hv => ?_) (fun v hv => ?_) (by positivity) k [] (by simp)
  · refine ⟨k,fun m hm => ?_⟩
    have t := tot_le_tot (Z := ZZ a b) hm x []
    have o : 1 ≤ tot (ZZ a b) x k [] := by
      obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      rw [tot_succ,ite_eq_left (by rw [show ZZ a b [] = 2 by simp [ZZ,ln,nd]]; exact hx)]
      linarith [tot_nn (Z := ZZ a b) (N := x) k [true],tot_nn (Z := ZZ a b) (N := x) k [false]]
    have e : WW (ZZ a b) s k [] = Sc a b 2 s k := by unfold WW Sc ZZ; simp only [append_nil]
    rw [e] at l
    have l2 := (h1 k).1.trans l
    have l3 : k1 ≤ E*x^(-s)*(1+tot (ZZ a b) x k []) := le_of_mul_le_mul_right (by linarith) Mp
    have xx : x^s*x^(-s) = 1 := by rw [← Real.rpow_add (by linarith),add_neg_cancel,Real.rpow_zero]
    have l4 := mul_le_mul_of_nonneg_left l3 xp.le
    have l5 : x^s*(E*x^(-s)*(1+tot (ZZ a b) x k [])) = E*(1+tot (ZZ a b) x k []) := by
      linear_combination (E*(1+tot (ZZ a b) x k []))*xx
    rw [l5] at l4
    rw [cG_eq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  · have ne : v ≠ [] := by rintro rfl; simp [ZZ,ln,nd] at hv; linarith
    refine (WW_tree ha hb hs j ne).trans ?_
    have g1 := anti (by linarith) hv hs
    calc _ ≤ (6*b : ℝ)^s*x^(-s)*(R*Mk a b (-s) k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left g1 (by positivity)) (hk j hj)
            (M_pos ha hb _ _).le (by positivity)
      _ = _ := by rw [hE]; ring
  · have := ln_ge ha hb v
    have : (k0 : ℝ) ≤ ln a b v := by exact_mod_cast (by omega : k0 ≤ ln a b v)
    unfold ZZ; linarith

/-! ### The upper bound at every s with negative rate -/

theorem count_up (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) (z : Ph a b s < 0) :
    ∃ k, 0 < k ∧ ∀ x : ℝ, 0 < x → ∀ m, cG a b x m ≤ k*x^s := by
  have su : Summable (SS a b s) := by
    obtain ⟨n0,h0⟩ := eventually_atTop.1
      ((SS_tend ha hb hs).eventually_lt_const (show Ph a b s < Ph a b s/2 by linarith))
    have g : Summable fun n : ℕ => Real.exp (Ph a b s/2)^n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
    refine Summable.of_norm_bounded_eventually_nat g ?_
    filter_upwards [eventually_ge_atTop (n0+1)] with n hn
    have n1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have := h0 n (by omega)
    rw [div_lt_iff₀ n1] at this
    rw [Real.norm_of_nonneg (SS_pos ha hb s n).le,← Real.exp_nat_mul,mul_comm]
    exact ((Real.log_lt_iff_lt_exp (SS_pos ha hb s n)).1 this).le
  refine ⟨∑' k, SS a b s k,su.tsum_pos (fun k => (SS_pos ha hb s k).le) 0 (SS_pos ha hb s 0),
    fun x hx m => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (su.sum_le_tsum (Finset.range m) fun k _ =>
    (SS_pos ha hb s k).le) (Real.rpow_nonneg hx.le s))
  rw [cG,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [SS_eq ha hb,Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  have u0 : 0 < ZZ a b u := by have := ZZ_two (a := a) (b := b) u; linarith
  split_ifs with g
  · have := mul_le_mul_of_nonneg_right (anti u0 g.le hs) (Real.rpow_nonneg hx.le s)
    rwa [← Real.rpow_add hx,neg_add_cancel,Real.rpow_zero] at this
  · positivity

/-! ### From the counts to p -/

lemma to_low (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s)
    (h : ∃ k, 0 < k ∧ ∀ x : ℝ, 2 < x → ∃ m0, ∀ m, m0 ≤ m → k*x^s ≤ cG a b x m) :
    ∃ k, 0 < k ∧ ∀ n : ℕ, 1 ≤ n → k*(n : ℝ)^(1+s) ≤ pn a b n := by
  obtain ⟨k,k0,h⟩ := h
  refine ⟨min (k*(1/2)^s/2) (1/(2:ℝ)^s),by positivity,fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n : ℝ)^(1+s) := by positivity
  have c1 : (1 : ℝ)+n+PI a b n ≤ pn a b n := by exact_mod_cast (ch ha hb n).1
  have p0 : (0 : ℝ) ≤ PI a b n := by positivity
  have e : (n : ℝ)^(1+s) = n*(n : ℝ)^s := by rw [Real.rpow_add (by linarith),Real.rpow_one]
  rcases Nat.lt_or_ge 2 n with g | g
  · have g' : (2 : ℝ) < n := by exact_mod_cast g
    obtain ⟨m0,hm⟩ := h (n/2+1) (by linarith)
    have a1 := (PI_cG ha hb (le_max_left n m0)).1
    have a3 := hm (max n m0) (le_max_right _ _)
    have a4 : (n : ℝ)^s*(1/2)^s ≤ (n/2+1)^s := by
      rw [← Real.mul_rpow (by linarith) (by norm_num)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hs
    have a5 := mul_le_mul_of_nonneg_left a4 k0.le
    have a6 := mul_le_mul_of_nonneg_left (a5.trans a3) (show (0 : ℝ) ≤ n/2 by linarith)
    have := mul_le_mul_of_nonneg_right (min_le_left (k*(1/2)^s/2) (1/(2:ℝ)^s)) np.le
    have e2 : k*(1/2)^s/2*(n : ℝ)^(1+s) = n/2*(k*((n : ℝ)^s*(1/2)^s)) := by rw [e]; ring
    linarith
  · have g' : (n : ℝ) ≤ 2 := by exact_mod_cast g
    have := mul_le_mul_of_nonneg_right (min_le_right (k*(1/2)^s/2) (1/(2:ℝ)^s)) np.le
    have t : (n : ℝ)^s ≤ 2^s := Real.rpow_le_rpow (by linarith) g' hs
    have p2 : (0 : ℝ) < 2^s := by positivity
    have : 1/(2:ℝ)^s*(n : ℝ)^(1+s) ≤ n := by
      rw [one_div_mul_eq_div,div_le_iff₀ p2,e]; exact mul_le_mul_of_nonneg_left t (by linarith)
    linarith

lemma to_up (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s)
    (h : ∃ k, 0 < k ∧ ∀ x : ℝ, 2 ≤ x → ∀ m, cG a b x m ≤ k*x^s) :
    ∃ k, 0 < k ∧ ∀ n : ℕ, 1 ≤ n → (pn a b n : ℝ) ≤ k*(n : ℝ)^(1+s) := by
  obtain ⟨k,k0,h⟩ := h
  refine ⟨2+3*(k*2^s),by positivity,fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have c2 : (pn a b n : ℝ) ≤ 1+n+3*PI a b n := by exact_mod_cast (ch ha hb n).2
  have e : (n : ℝ)^(1+s) = n*(n : ℝ)^s := by rw [Real.rpow_add (by linarith),Real.rpow_one]
  have a1 := (PI_cG ha hb (le_refl n)).2
  have a2 := h (n+1) (by linarith) n
  have a3 : ((n : ℝ)+1)^s ≤ 2^s*(n : ℝ)^s := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hs
  have a4 := mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left a3 k0.le))
    (show (0 : ℝ) ≤ n by linarith)
  have o := mul_le_mul_of_nonneg_left (Real.one_le_rpow n1 hs) (show (0 : ℝ) ≤ n by linarith)
  rw [e]; nlinarith

/-- **Lower bound with the exact exponent, over every alphabet.** -/
theorem lower_d (ha : 1 ≤ a) (hb : a < b) (hd : 0 < d) (z : Ph a b d = 0) :
    ∃ k, 0 < k ∧ ∀ n : ℕ, 1 ≤ n → k*(n : ℝ)^(1+d) ≤ pn a b n :=
  to_low ha hb hd.le (count_low ha hb hd.le z.ge)

theorem upper_s (ha : 1 ≤ a) (hb : a < b) (hd : 0 < d) (z : Ph a b d = 0) (h : d < s) :
    ∃ k, 0 < k ∧ ∀ n : ℕ, 1 ≤ n → (pn a b n : ℝ) ≤ k*(n : ℝ)^(1+s) := by
  have s0 : 0 ≤ s := by linarith
  obtain ⟨k,k0,hk⟩ := count_up ha hb s0 (z ▸ Ph_anti ha hb hd.le s0 h)
  exact to_up ha hb s0 ⟨k,k0,fun x hx => hk x (by linarith)⟩

/-- **Theorem 2**, the exponent. -/
theorem exponent (ha : 1 ≤ a) (hb : a < b) (hd : 0 < d) (z : Ph a b d = 0) :
    Tendsto (fun n : ℕ => Real.log (pn a b n)/Real.log n) atTop (𝓝 (1+d)) := by
  obtain ⟨k,k0,low⟩ := lower_d ha hb hd z
  have L : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have q (c e : ℝ) : Tendsto (fun n : ℕ => Real.log c/Real.log n+e) atTop (𝓝 e) := by
    simpa using (tendsto_const_nhds (x := Real.log c)).div_atTop L |>.add_const e
  have pp (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < pn a b n :=
    (mul_pos k0 (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)).trans_le (low n hn)
  have ev (c e : ℝ) (c0 : 0 < c) (n : ℕ) (hn : 2 ≤ n) :
      Real.log (c*(n : ℝ)^e)/Real.log n = Real.log c/Real.log n+e := by
    have n1 : (1 : ℝ) < n := by exact_mod_cast hn
    have := Real.log_pos n1
    rw [Real.log_mul c0.ne' (by positivity),Real.log_rpow (by linarith)]; field_simp
  have l0 (n : ℕ) : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  refine tendsto_order.2 ⟨fun e he => ?_,fun e he => ?_⟩
  · filter_upwards [(q k (1+d)).eventually_const_lt he,eventually_ge_atTop 2] with n h1 h2
    rw [← ev k _ k0 n h2] at h1
    exact h1.trans_le (div_le_div_of_nonneg_right (Real.log_le_log
      (mul_pos k0 (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _))
      (low n (by omega))) (l0 n))
  · obtain ⟨s,s1,s2⟩ := exists_between (show d < e-1 by linarith)
    obtain ⟨K,K0,up⟩ := upper_s ha hb hd z s1
    filter_upwards [(q K (1+s)).eventually_lt_const (show 1+s < e by linarith),
      eventually_ge_atTop 2] with n h1 h2
    rw [← ev K _ K0 n h2] at h1
    exact (div_le_div_of_nonneg_right (Real.log_le_log (pp n (by omega)) (up n (by omega)))
      (l0 n)).trans_lt h1

/-! ### The mean, and the exponent D -/

lemma mm_gt (ha : 1 ≤ a) (hb : a < b) : 1 < mm a b := by
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have : (a : ℝ)+1 ≤ b := by exact_mod_cast hb
  unfold mm; linarith
lemma cc_pos (ha : 1 ≤ a) (hb : a < b) : 0 < cc a b := by
  have := mm_gt ha hb
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  unfold cc; exact div_pos (by linarith) (by linarith)
lemma cc_mm (ha : 1 ≤ a) (hb : a < b) : mm a b*cc a b = 2*a+cc a b := by
  have := mm_gt ha hb
  have : mm a b-1 ≠ 0 := by linarith
  unfold cc; field_simp; ring

lemma DD_pos (ha : 1 ≤ a) (hb : a < b) : 0 < DD a b :=
  div_pos (Real.log_pos one_lt_two) (Real.log_pos (mm_gt ha hb))
lemma mm_D (ha : 1 ≤ a) (hb : a < b) : mm a b^(-DD a b) = 1/2 := by
  have m := mm_gt ha hb
  have : Real.log (mm a b) ≠ 0 := (Real.log_pos m).ne'
  rw [Real.rpow_def_of_pos (by linarith),DD,show Real.log (mm a b)*-(Real.log 2/Real.log (mm a b)) =
    -Real.log 2 by field_simp,Real.exp_neg,Real.exp_log (by norm_num)]; norm_num

/-- The size of the children of s, plus c. -/
noncomputable def Ac (a b : ℕ) (s : List Bool) : ℝ := ln a b (true::s)+cc a b

lemma su_two (l : List ℕ) : ∀ q, su a b (wr q l)+su a b (wr (!q) l) = (a+b)*l.sum := by
  have r (n : ℕ) (q : Bool) : su a b (replicate n q) = n*vl a b q := by simp [su]
  induction l with
  | nil => intro q; simp [wr,su]
  | cons n l ih =>
    intro q
    have := ih (!q)
    have v : vl a b q+vl a b (!q) = a+b := by cases q <;> simp [vl]; omega
    simp only [wr,su_app,r,sum_cons]
    calc _ = n*(vl a b q+vl a b (!q))+(su a b (wr (!q) l)+su a b (wr (!(!q)) l)) := by ring
      _ = _ := by rw [v,this]; ring

/-- The mean of the two next sizes is m times the size. -/
lemma Ac_mean (ha : 1 ≤ a) (hb : a < b) (s : List Bool) :
    Ac a b (true::s)+Ac a b (false::s) = 2*mm a b*Ac a b s := by
  have h : ln a b (true::true::s)+ln a b (true::false::s) = 4*a+(a+b)*ln a b (true::s) := by
    rw [ln_cons,ln_cons,ln_eq (true::s)]
    have := su_two (a := a) (b := b) (rr a b (rn a b s)) true
    rw [← length_wr true] at this
    change 2*a+su a b (wr true _)+(2*a+su a b (wr false _)) = 4*a+(a+b)*(wr true _).length
    rw [← this]; simp only [Bool.not_true]; ring
  have h' : (ln a b (true::true::s) : ℝ)+ln a b (true::false::s) = 4*a+(a+b)*ln a b (true::s) := by
    exact_mod_cast h
  have c := cc_mm ha hb
  have m : 2*mm a b = a+b := by unfold mm; ring
  unfold Ac; rw [m]; linear_combination h'-2*c+cc a b*m

lemma Ac_pos (ha : 1 ≤ a) (hb : a < b) (s) : 0 < Ac a b s := by
  have := cc_pos ha hb; unfold Ac; positivity

/-- Jensen: the sum of the powers −D does not decrease. -/
lemma Ac_sub (ha : 1 ≤ a) (hb : a < b) (s : List Bool) :
    Ac a b s^(-DD a b) ≤ Ac a b (true::s)^(-DD a b)+Ac a b (false::s)^(-DD a b) := by
  have m := mm_gt ha hb
  have p := Ac_pos ha hb s
  have P := power_mean (n := 2) (by norm_num) (D := fun i => Ac a b ((i == 0)::s)) (W := 2*mm a b*Ac a b s)
    (fun i => Ac_pos ha hb _) (DD_pos ha hb).le (by
      rw [Finset.sum_range_succ,Finset.sum_range_one]; exact (Ac_mean ha hb s).le)
  rw [Finset.sum_range_succ,Finset.sum_range_one,Real.mul_rpow (by linarith) p.le,
    Real.mul_rpow (by norm_num) (by linarith),mm_D ha hb] at P
  push_cast at P
  rw [Real.rpow_sub (by norm_num),Real.rpow_one] at P
  have t : (0 : ℝ) < 2^(-DD a b) := by positivity
  have e : (2 : ℝ)^(-DD a b)*(1/2)*Ac a b s^(-DD a b) = 2^(-DD a b)/2*Ac a b s^(-DD a b) := by ring
  rw [e] at P
  exact le_of_mul_le_mul_left P (by positivity)

lemma Ac_WW (a b : ℕ) (s : ℝ) (k : ℕ) : 2*WW (Ac a b) s k [] = Sc a b (cc a b) s (k+1) := by
  unfold WW Sc Ac
  rw [sum_bt,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [append_nil,ln_any false true]; ring

lemma WW_mono (ha : 1 ≤ a) (hb : a < b) : Monotone fun k => WW (Ac a b) (DD a b) k [] := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold WW
  rw [sum_bt]
  exact Finset.sum_le_sum fun u _ => by simp only [append_nil]; exact Ac_sub ha hb u

/-- d ≥ D: the rate at D is nonnegative. -/
theorem Ph_D (ha : 1 ≤ a) (hb : a < b) : 0 ≤ Ph a b (DD a b) := by
  have c := cc_pos ha hb
  have t := (tendsto_add_atTop_iff_nat 1).2 (Sc_lim ha hb c (DD_pos ha hb).le).1
  set w := WW (Ac a b) (DD a b) 0 [] with hw
  have w0 : 0 < w := by rw [hw]; simp only [WW,bt,Finset.sum_singleton,append_nil]
                        exact Real.rpow_pos_of_pos (Ac_pos ha hb _) _
  have z : Tendsto (fun k : ℕ => Real.log (2*w)/((k+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (Real.log (2*w)))
  refine le_of_tendsto_of_tendsto z t (Eventually.of_forall fun k => ?_)
  refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (by positivity)
  rw [← Ac_WW]; exact mul_le_mul_of_nonneg_left (WW_mono ha hb (Nat.zero_le k)) (by norm_num)

theorem D_le (ha : 1 ≤ a) (hb : a < b) (hd : 0 < d) (z : Ph a b d = 0) : DD a b ≤ d := by
  by_contra g
  have := Ph_anti ha hb hd.le (DD_pos ha hb).le (not_le.1 g)
  have := Ph_D ha hb; linarith

/-! ### Even letters -/

lemma al_even (l : List ℕ) (h : ∀ r ∈ l, Even r) :
    ∀ q, al a b (wr q l) = 0 := by
  induction l with
  | nil => intro q; rfl
  | cons r l ih =>
    intro q
    have e : r.bodd = false := by
      obtain ⟨k,rfl⟩ := h r (by simp); rw [Nat.bodd_add]; cases k.bodd <;> rfl
    rw [wr,al_rep,e]; exact ih (fun r hr => h r (by simp [hr])) _

/-- Over even letters all words of a generation have the same size. -/
lemma Y_even (ea : Even a) (eb : Even b) (ha : 1 ≤ a) (hb : a < b) (s : List Bool) :
    (ln a b s : ℝ)+cc a b = cc a b*mm a b^s.length := by
  have vl2 (x : Bool) : Even (vl a b x) := by cases x; exacts [ea,eb]
  have rr2 (u : List Bool) : ∀ r ∈ rr a b u, Even r := by
    intro r hr
    simp only [rr,mem_cons,mem_append,List.mem_map,not_mem_nil,or_false] at hr
    rcases hr with rfl | ⟨x,-,rfl⟩ | rfl
    exacts [ea,vl2 x,ea]
  have sm (l : List ℕ) (h : ∀ r ∈ l, Even r) : l.sum.bodd = false := by
    obtain ⟨k,hk⟩ : Even l.sum := by
      induction l with
      | nil => simp
      | cons r l ih => rw [sum_cons]; exact (h r (by simp)).add (ih fun r hr => h r (by simp [hr]))
    rw [hk,Nat.bodd_add]; cases k.bodd <;> rfl
  have alz (s : List Bool) : al a b (rn a b s) = 0 ∧ (rn a b s).length.bodd = false := by
    cases s with
    | nil => exact ⟨by simp [rn,al,aN],by simp [rn]⟩
    | cons q s => exact ⟨al_even _ (rr2 _) _,by
        change (wr q _).length.bodd = false; rw [length_wr]; exact sm _ (rr2 _)⟩
  have c := cc_mm ha hb
  have m : 2*mm a b = a+b := by unfold mm; ring
  have step (q : Bool) (s : List Bool) :
      (ln a b (q::s) : ℝ)+cc a b = mm a b*(ln a b s+cc a b) := by
    have h : (ln a b (q::s) : ℝ) = 2*a+su a b (rn a b s) := by exact_mod_cast ln_cons q s
    have g : 2*(su a b (rn a b s) : ℝ) = (a+b)*ln a b s := by
      cases s with
      | nil => simp [rn,su,ln,nd]
      | cons p s =>
        have := step_one (a := a) (b := b) p (rn a b s) (alz s).2
        rw [(alz s).1,mul_zero,sub_zero] at this
        rw [ln_eq]; exact_mod_cast this
    linear_combination h+g/2-c-(ln a b s : ℝ)/2*m
  induction s with
  | nil => simp [ln,nd]
  | cons q s ih => rw [step,ih,length_cons,pow_succ]; ring

/-- Over even letters the sum over every generation is c^(−D). -/
lemma even_sum (ea : Even a) (eb : Even b) (ha : 1 ≤ a) (hb : a < b) (k : ℕ) :
    Sc a b (cc a b) (DD a b) k = cc a b^(-DD a b) := by
  have c := cc_pos ha hb
  have m := mm_gt ha hb
  unfold Sc
  rw [Finset.sum_congr rfl fun u hu => by rw [Y_even ea eb ha hb u,(mem_bt _ _).1 hu],
    Finset.sum_const,card_bt,nsmul_eq_mul,Real.mul_rpow c.le (by positivity),
    ← Real.rpow_natCast (mm a b) k,← Real.rpow_mul (by linarith),mul_comm (k : ℝ),
    Real.rpow_mul (by linarith),mm_D ha hb,Real.rpow_natCast]
  push_cast
  have : (2 : ℝ)^k*(1/2)^k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (cc a b^(-DD a b))*this

theorem even_eq (ea : Even a) (eb : Even b) (ha : 1 ≤ a) (hb : a < b) (hd : 0 < d)
    (z : Ph a b d = 0) : d = DD a b := by
  have D0 := DD_pos ha hb
  have t := (Sc_lim ha hb (cc_pos ha hb) D0.le).1
  simp only [even_sum ea eb ha hb] at t
  have z0 := tendsto_nhds_unique t (tendsto_const_div_atTop_nhds_zero_nat _)
  exact (Ph_anti ha hb).injOn hd.le D0.le (z.trans z0.symm)

/-- **Theorem 2**: over every alphabet the exponent exists; d ≥ D, with equality for two even
letters and strict inequality for two odd ones. -/
theorem theorem_two (ha : 1 ≤ a) (hb : a < b) : ∃! d, 0 < d ∧ Ph a b d = 0 ∧
    Tendsto (fun n : ℕ => Real.log (pn a b n)/Real.log n) atTop (𝓝 (1+d)) ∧ DD a b ≤ d ∧
    (Even a → Even b → d = DD a b) ∧ (Odd a → Odd b → DD a b < d) := by
  obtain ⟨d,⟨h1,h2⟩,u⟩ := Ph_root ha hb
  exact ⟨d,⟨h1,h2,exponent ha hb h1 h2,D_le ha hb h1 h2,fun x y => even_eq x y ha hb h1 h2,
    fun x y => (⟨x,y,hb⟩ : Odds a b).d_gt h1 h2⟩,fun y hy => u y ⟨hy.1,hy.2.1⟩⟩

/-! ### Theorem 4 -/

lemma Ac_props (ha : 1 ≤ a) (hb : a < b) : (∀ q v, Ac a b v ≤ Ac a b (q::v)) ∧
    ∀ q v, Ac a b (q::v) ≤ b*Ac a b v := by
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have c := cc_pos ha hb
  have m := cc_mm ha hb
  have mb : mm a b ≤ b := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hb.le
    unfold mm; linarith
  constructor <;> intro q v <;> unfold Ac
  · have := su_mono ha hb (rn a b (q::v))
    rw [← ln_eq,ln_any q true] at this
    rw [ln_cons true (q::v)]
    have : (ln a b (true::v) : ℝ) ≤ (2*a+su a b (rn a b (q::v)) : ℕ) := by exact_mod_cast (by omega)
    linarith
  · have := (ln_le hb true (q::v)).1
    rw [ln_any q true] at this
    have : (ln a b (true::q::v) : ℝ) ≤ 2*a+b*ln a b (true::v) := by exact_mod_cast this
    nlinarith

lemma cG_A (N : ℝ) (m : ℕ) : cG a b N (m+1) = 2*tot (Ac a b) (N-2+cc a b) m []+
    if (2 : ℝ) < N then 1 else 0 := by
  unfold cG tot cnt
  rw [Finset.sum_range_succ',Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_bt,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : (ZZ a b (true::u) < N) = (Ac a b (u++[]) < N-2+cc a b) := by
      rw [append_nil]; unfold ZZ Ac; exact propext ⟨fun h => by linarith,fun h => by linarith⟩
    have e' : ZZ a b (false::u) = ZZ a b (true::u) := by unfold ZZ; rw [ln_any]
    rw [e']; simp only [e]; ring
  · simp [bt,ZZ,ln,nd]

lemma Ac_depth (ha : 1 ≤ a) (hb : a < b) (v : List Bool) : (v.length : ℝ) ≤ Ac a b v ∧
    Ac a b v ≤ (b : ℝ)^v.length*Ac a b [] := by
  have c := cc_pos ha hb
  constructor
  · have := ln_ge ha hb (true::v)
    have : (v.length : ℝ) ≤ ln a b (true::v) := by
      rw [length_cons] at this; exact_mod_cast (by omega : v.length ≤ ln a b (true::v))
    unfold Ac; linarith
  · induction v with
    | nil => simp
    | cons q v ih =>
      have := (Ac_props ha hb).2 q v
      have := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) b)
      rw [length_cons,pow_succ]; linarith

/-- Bounded sums at D give the upper bound with the exponent D. -/
lemma four_up (ha : 1 ≤ a) (hb : a < b) (bd : ∃ B, ∀ k, Mk a b (-DD a b) k ≤ B) :
    ∃ k, 0 < k ∧ ∀ n : ℕ, 1 ≤ n → (pn a b n : ℝ) ≤ k*(n : ℝ)^(1+DD a b) := by
  obtain ⟨B,hB⟩ := bd
  have D0 := DD_pos ha hb
  have c := cc_pos ha hb
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have B0 : 0 < B := (M_pos ha hb _ 0).trans_le (hB 0)
  obtain ⟨_,k2,_,p2,h2⟩ := S_M ha hb c D0.le
  set A0 := Ac a b [] with hA
  have A0p : 0 < A0 := Ac_pos ha hb []
  set F := A0+1+cc a b with hF
  refine to_up ha hb D0.le ⟨(b*F)^DD a b*(k2*B)+1,by positivity,fun x hx m => ?_⟩
  have xD : 1 ≤ x^DD a b := Real.one_le_rpow (by linarith) D0.le
  have t := leaf_low (Z := Ac a b) (x := F*x) (β := b) D0.le (Ac_pos ha hb)
    (Ac_props ha hb).1 (Ac_props ha hb).2 b0 (Ac_sub ha hb) m []
    (by have : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
        have h1 : A0 ≤ F*x := by nlinarith
        have : 0 < F*x := by positivity
        rw [← hA]; nlinarith)
  have w : 2*WW (Ac a b) (DD a b) m [] ≤ k2*B := by
    rw [Ac_WW]; exact (h2 _).2.trans (mul_le_mul_of_nonneg_left (hB _) p2.le)
  have p : 0 < (b*(F*x))^DD a b := by positivity
  have t2 := mul_le_mul_of_nonneg_left t p.le
  rw [← mul_assoc,← Real.rpow_add (by positivity),add_neg_cancel,Real.rpow_zero,one_mul] at t2
  have mo : tot (Ac a b) (x-2+cc a b) m [] ≤ tot (Ac a b) (F*x) m [] := tot_mono (by nlinarith) m []
  have g := cG_A (a := a) (b := b) x m
  have g2 : cG a b x m ≤ cG a b x (m+1) := by
    rw [cG_eq,cG_eq]; exact tot_le_tot (Nat.le_succ m) x []
  have g3 : (if (2 : ℝ) < x then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have e : (b*(F*x))^DD a b = (b*F)^DD a b*x^DD a b := by
    rw [← mul_assoc,Real.mul_rpow (by positivity) (by linarith)]
  have t3 := mul_le_mul_of_nonneg_left w p.le
  rw [e] at t2 t3
  nlinarith

/-- Unbounded sums at D: p(n)/n^(1+D) tends to infinity. -/
theorem four_inf (ha : 1 ≤ a) (hb : a < b) (ub : ¬∃ B, ∀ k, Mk a b (-DD a b) k ≤ B) :
    Tendsto (fun n : ℕ => (pn a b n : ℝ)/(n : ℝ)^(1+DD a b)) atTop atTop := by
  have D0 := DD_pos ha hb
  have c := cc_pos ha hb
  obtain ⟨k1,_,p1,_,h1⟩ := S_M ha hb c D0.le
  have A0p : 0 < Ac a b [] := Ac_pos ha hb []
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have q4 : (0 : ℝ) < (1/4)^DD a b := by positivity
  refine tendsto_atTop.2 fun H => ?_
  set H' := (max H 0+1)/(1/4)^DD a b+1 with hH
  have H0 : 0 < H' := by positivity
  push Not at ub
  obtain ⟨i,hi⟩ := ub (max (Mk a b (-DD a b) 0) (2*H'/k1))
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := by
    cases i with
    | zero => exact absurd hi (not_lt.2 (le_max_left _ _))
    | succ j => exact ⟨j,rfl⟩
  have w : H' ≤ WW (Ac a b) (DD a b) j [] := by
    have a1 := (h1 (j+1)).1
    rw [← Ac_WW] at a1
    have a2 := (le_max_right _ _).trans_lt hi
    rw [div_lt_iff₀ p1] at a2; linarith
  obtain ⟨n0,hn0⟩ := exists_nat_gt (4*((b : ℝ)^j*Ac a b [])+4)
  filter_upwards [eventually_ge_atTop (n0+4)] with n hn
  have n0' : (n0 : ℝ)+4 ≤ n := by exact_mod_cast hn
  have np : (0 : ℝ) ≤ n0 := by positivity
  set x := (n : ℝ)/2-1+cc a b with hx
  have x4 : (n : ℝ)*(1/4) ≤ x := by linarith
  have xp : 0 < x := by linarith
  obtain ⟨m0,hm0⟩ := exists_nat_ge x
  set m := max (max n m0) j with hm
  have st := leaf_stop (Z := Ac a b) (x := x) (k0 := m) (j0 := j) D0.le xp (Ac_sub ha hb)
    (fun v hv => hm0.trans (le_trans (by exact_mod_cast (by omega : m0 ≤ v.length)) (Ac_depth ha hb v).1))
    (fun v hv => ?_) m j (by omega) [] (by simp) (by simp)
  · have u := w.trans st
    have xD : 0 < x^DD a b := by positivity
    have u2 := mul_le_mul_of_nonneg_left u xD.le
    rw [← mul_assoc,← Real.rpow_add xp,add_neg_cancel,Real.rpow_zero,one_mul] at u2
    have cg := cG_A (a := a) (b := b) ((n : ℝ)/2+1) m
    rw [show (n : ℝ)/2+1-2+cc a b = x by rw [hx]; ring,ite_eq_left (by linarith)] at cg
    have a1 := (PI_cG ha hb (show n ≤ m+1 by omega)).1
    have c1 : (1 : ℝ)+n+PI a b n ≤ pn a b n := by exact_mod_cast (ch ha hb n).1
    have nD : (n : ℝ)^DD a b*(1/4)^DD a b ≤ x^DD a b := by
      rw [← Real.mul_rpow (by linarith) (by norm_num)]
      exact Real.rpow_le_rpow (by linarith) x4 D0.le
    have n0D : 0 < (n : ℝ)^DD a b := Real.rpow_pos_of_pos (by linarith) _
    have hh : max H 0+1 ≤ (1/4)^DD a b*H' := by
      rw [hH,mul_add,mul_div_cancel₀ _ q4.ne']; linarith
    have u3 : (n : ℝ)^DD a b*(max H 0+1) ≤ x^DD a b*H' :=
      calc _ ≤ (n : ℝ)^DD a b*((1/4)^DD a b*H') := mul_le_mul_of_nonneg_left hh n0D.le
        _ = (n : ℝ)^DD a b*(1/4)^DD a b*H' := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right nD H0.le
    have npos : (0 : ℝ) < n := by linarith
    rw [le_div_iff₀ (by positivity),Real.rpow_add npos,Real.rpow_one]
    have h3 : (n : ℝ)^DD a b*(max H 0) ≤ 1+tot (Ac a b) x m [] := by nlinarith
    have h4 : H*(n*(n : ℝ)^DD a b) ≤ n*((n : ℝ)^DD a b*(max H 0)) := by
      have := mul_le_mul_of_nonneg_right (le_max_left H 0) (mul_pos npos n0D).le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 npos.le
    rw [cg] at a1
    nlinarith
  · have d1 := (Ac_depth ha hb v).2
    have d2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1 hv.le) A0p.le
    linarith

/-- **Theorem 4**: the conjectured order n^(1+D) holds if and only if the sums M_k(−D) are bounded;
otherwise p(n)/n^(1+D) tends to infinity. -/
theorem theorem_four (ha : 1 ≤ a) (hb : a < b) :
    ((∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n → k*(n : ℝ)^(1+DD a b) ≤ pn a b n ∧
      (pn a b n : ℝ) ≤ K*(n : ℝ)^(1+DD a b)) ↔ ∃ B, ∀ k, Mk a b (-DD a b) k ≤ B) ∧
    ((¬∃ B, ∀ k, Mk a b (-DD a b) k ≤ B) →
      Tendsto (fun n : ℕ => (pn a b n : ℝ)/(n : ℝ)^(1+DD a b)) atTop atTop) := by
  refine ⟨⟨?_,fun h => ?_⟩,four_inf ha hb⟩
  · rintro ⟨k,K,-,-,h⟩
    by_contra g
    obtain ⟨n,h1,h2⟩ := (((four_inf ha hb g).eventually_gt_atTop K).and (eventually_ge_atTop 1)).exists
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast h2) _)] at h1
    linarith [(h n h2).2]
  · obtain ⟨k,k0,low⟩ := to_low ha hb (DD_pos ha hb).le (count_low ha hb (DD_pos ha hb).le (Ph_D ha hb))
    obtain ⟨K,K0,up⟩ := four_up ha hb h
    exact ⟨k,K,k0,K0,fun n hn => ⟨low n hn,up n hn⟩⟩

end Kol.Oa
#print axioms Kol.Oa.lower_d
#print axioms Kol.Oa.theorem_two
#print axioms Kol.Oa.theorem_four
