import ChUp
import ChHull
import CxSeven

/-! finitely-many-subsystems, Theorem 4. -/
namespace Kol.CH
open List Kol.ReturnGaps Kol.CX Filter Topology

section growth
variable {f g : ℕ → ℕ} {a s c K : ℝ}

/-- Change of the scale. -/
lemma rescale {M : ℕ} (mo : Monotone g) (g1 : ∀ n, 1 ≤ g n) (a0 : 0 ≤ a) (c0 : 0 < c) (M0 : 1 ≤ M)
    (h : ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^a ≤ g (M*n)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, 1 ≤ n → c'*(n : ℝ)^a ≤ g n := by
  have m0 : (0 : ℝ) < M := Nat.cast_pos.2 M0
  refine ⟨min c 1*(1/(2*M))^a,by positivity,fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : min c 1*(1/(2*M))^a*(n : ℝ)^a = min c 1*((n : ℝ)/(2*M))^a := by
    rw [mul_assoc,← Real.mul_rpow (by positivity) n0.le]; congr 2; ring
  rw [e]
  have r0 : (0 : ℝ) ≤ ((n : ℝ)/(2*M))^a := by positivity
  rcases lt_or_ge n M with l | l
  · have h1 : ((n : ℝ)/(2*M))^a ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_one (by positivity)).2 (by
        have : (n : ℝ) ≤ M := Nat.cast_le.2 l.le
        linarith)) a0
    have h2 : (1 : ℝ) ≤ g n := by exact_mod_cast g1 n
    calc _ ≤ 1*((n : ℝ)/(2*M))^a := mul_le_mul_of_nonneg_right (min_le_right _ _) r0
      _ ≤ _ := by linarith
  · have q1 : 1 ≤ n/M := (Nat.one_le_div_iff M0).2 l
    have h1 := h _ q1
    have h2 : (n : ℝ)/(2*M) ≤ (n/M : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      have := Nat.lt_mul_div_succ n M0
      have : n ≤ n/M*(2*M) := by nlinarith
      exact_mod_cast this
    calc _ ≤ c*((n : ℝ)/(2*M))^a := mul_le_mul_of_nonneg_right (min_le_left _ _) r0
      _ ≤ c*((n/M : ℕ) : ℝ)^a :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 a0) c0.le
      _ ≤ g (M*(n/M)) := h1
      _ ≤ g n := Nat.cast_le.2 (mo (Nat.mul_div_le n M))

/-- Lower bounds for the first differences. -/
lemma sum_lower (f1 : ∀ n, 1 ≤ f n) (a0 : 0 ≤ a) (c0 : 0 < c)
    (h : ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^a ≤ (f (n+1) : ℝ)-f n) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, 1 ≤ n → c'*(n : ℝ)^(1+a) ≤ f n := by
  obtain ⟨c',c1,h'⟩ := add_up c0 a0 ((eventually_ge_atTop 1).mono h)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h'
  set r : ℝ := ((N+1 : ℕ) : ℝ)^(1+a)
  have r0 : 0 < r := by positivity
  refine ⟨min c' (1/r),by positivity,fun n hn => ?_⟩
  have p0 : (0 : ℝ) ≤ (n : ℝ)^(1+a) := by positivity
  rcases le_total N n with l | l
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) p0).trans (hN n l)
  · have h1 : (n : ℝ)^(1+a) ≤ r :=
      Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 (by omega)) (by linarith)
    calc _ ≤ 1/r*(n : ℝ)^(1+a) := mul_le_mul_of_nonneg_right (min_le_right _ _) p0
      _ ≤ 1/r*r := by gcongr
      _ = 1 := by field_simp
      _ ≤ _ := by exact_mod_cast f1 n

/-- Upper bounds for the first differences. -/
lemma sum_upper (s0 : 0 ≤ s) (K0 : 0 < K)
    (h : ∀ n : ℕ, 1 ≤ n → (f (n+1) : ℝ) ≤ f n+K*(n : ℝ)^s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ C*(n : ℝ)^(1+s) := by
  have key : ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ f 1+K*(n*(n : ℝ)^s) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => have : 0 ≤ K*(((1 : ℕ) : ℝ)*((1 : ℕ) : ℝ)^s) := by positivity
              linarith
    | succ n hn ih =>
      have h4 : (n : ℝ)^s ≤ ((n+1 : ℕ) : ℝ)^s :=
        Real.rpow_le_rpow (by positivity) (by push_cast; linarith) s0
      have h6 : K*(((n+1 : ℕ) : ℝ)*(n : ℝ)^s) ≤ K*(((n+1 : ℕ) : ℝ)*((n+1 : ℕ) : ℝ)^s) := by gcongr
      have h7 : K*(((n+1 : ℕ) : ℝ)*(n : ℝ)^s) = K*(n*(n : ℝ)^s)+K*(n : ℝ)^s := by push_cast; ring
      have := h n hn
      linarith
  refine ⟨f 1+K,by positivity,fun n hn => (key n hn).trans ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ)^(1+s) := Real.one_le_rpow n1 (by linarith)
  have h2 : (f 1 : ℝ) ≤ f 1*(n : ℝ)^(1+s) := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  rw [Real.rpow_add (by linarith),Real.rpow_one] at h2 ⊢
  linarith

/-- Both bounds give the exponent. -/
lemma rate_of (c0 : 0 < c) (lo : ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^(1+a) ≤ f n)
    (up : ∀ s > a, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ C*(n : ℝ)^(1+s)) :
    Tendsto (fun n : ℕ => Real.log (f n)/Real.log n) atTop (𝓝 (1+a)) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine exponent_limit (f := fun n => (f n : ℝ)) (c := c*Real.log 2) (by positivity)
    (fun n hn => ?_) fun r hr => ?_
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have L : Real.log 2 ≤ Real.log (2*n) := Real.log_le_log (by norm_num) (by linarith)
    have P : (0 : ℝ) ≤ c*(n : ℝ)^(1+a) := by positivity
    refine le_trans ?_ (lo n hn)
    rw [div_le_iff₀ (l2.trans_le L)]
    calc _ = c*(n : ℝ)^(1+a)*Real.log 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left L P
  · obtain ⟨C,C0,hC⟩ := up (r-1) (by linarith)
    exact ⟨C,C0,fun n hn => by have := hC n hn; rwa [show 1+(r-1) = r by ring] at this⟩

end growth

variable {A : ℕ → Set (List Bool)} {p L i j m n : ℕ}

/-- (5.3) -/
lemma stops_sub (D : Set (List Bool)) (n : ℕ) : stops D n ⊆ short D (2*n+3) := by
  intro z hz
  obtain ⟨h1,h2,h3⟩ := mem_stops.1 hz
  refine mem_short.2 ⟨h1,?_⟩
  cases z with
  | nil => simp [Mk]
  | cons e v =>
    have a := h3 [e] v rfl (by simp)
    have b := (Y_step e v).2
    have : Y (e :: v) = (Mk (e :: v)).length+4 := rfl
    omega

variable (H : Chain A p L)
include H

lemma Chain.climb (hm : L ≤ m) (t : ℕ) : bn A i m ≤ bn A (i+t) (2^t*(m+2)-2) := by
  classical
  induction t with
  | zero => exact bn_mono A i (by simp)
  | succ t ih =>
    have q : m+2 ≤ 2^t*(m+2) := Nat.le_mul_of_pos_left _ (by positivity)
    have a := H.bn_lift (i := i+t) (m := 2^t*(m+2)-2) (by omega)
    have c : 1 ≤ (if Free A (i+t) then 2 else 1) := by split_ifs <;> norm_num
    refine (ih.trans (Nat.le_mul_of_pos_right _ c)).trans (a.trans (le_of_eq ?_))
    rw [pow_succ]; congr 1
    generalize hq : 2^t*(m+2) = M at q ⊢
    rw [show 2^t*2*(m+2) = 2*(2^t*(m+2)) by ring,hq]; omega

/-- Each member of the cycle is bounded by each other member, on a longer scale. -/
lemma Chain.compare (hi : i < p) (j m : ℕ) : bn A i m ≤ bn A j (4^p*(m+L+2)) := by
  have h := H.climb (i := i) (m := m+L) (by omega) (j%p+p-i)
  have r := Nat.mod_lt j H.pos
  rw [show i+(j%p+p-i) = j%p+p by omega,bn_eq ((H.per (j%p)).trans (H.per_mod j))] at h
  refine (bn_mono A i (Nat.le_add_right m L)).trans (h.trans (bn_mono A j ?_))
  have : 2^(j%p+p-i) ≤ 4^p := by
    rw [show 4 = 2^2 by rfl,← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ this)

/-- The number B of (5.5), from below, for every member. -/
theorem Chain.bn_lower (hj : Free A j) (i : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c*(n : ℝ)^(ex H.dict) ≤ bn A i n := by
  obtain ⟨c,c0,hc⟩ := count_stops H.dict
  obtain ⟨C,hC⟩ := H.records hj
  have p0 := H.pos
  have key (n : ℕ) (hn : 1 ≤ n) : (stops (Rs A) n).card ≤ C*p*bn A i (4^p*(7+L)*n) := by
    refine (Finset.card_le_card (stops_sub _ n)).trans ((hC _).trans ?_)
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    refine (Finset.sum_le_card_nsmul _ _ (bn A i (4^p*(7+L)*n)) fun k hk => ?_).trans
      (by rw [Finset.card_range,smul_eq_mul])
    refine (H.compare (Finset.mem_range.1 hk) i _).trans (bn_mono A i ?_)
    rw [mul_assoc]; refine Nat.mul_le_mul_left _ ?_
    nlinarith [Nat.zero_le (L*(n-1)),Nat.le_mul_of_pos_right L hn]
  have C0 : 0 < C := by
    rcases Nat.eq_zero_or_pos C with r | r
    · have a := key 1 le_rfl
      rw [r,zero_mul,zero_mul] at a
      have b := hc 1 le_rfl
      rw [Nat.le_zero.1 a,Nat.cast_one,Real.one_rpow,Nat.cast_zero] at b
      linarith
    · exact r
  refine rescale (bn_mono A i) (H.bn_pos i) (ex_spec H.dict).1 (c := c/(C*p)) (by positivity)
    (M := 4^p*(7+L)) (Nat.mul_pos (by positivity) (by omega)) fun n hn => ?_
  have a : ((stops (Rs A) n).card : ℝ) ≤ C*p*bn A i (4^p*(7+L)*n) := by exact_mod_cast key n hn
  have b := hc n hn
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

/-- (5.1) -/
theorem Chain.size : fr A 0 p/p*(Real.log 2/Real.log (5/3)) ≤ ex H.dict ∧
    ex H.dict ≤ fr A 0 p/p*(Real.log 2/Real.log (4/3)) := by
  have a := lm_slope H.dict le_rfl (ex_spec H.dict).1
  rw [(ex_spec H.dict).2,H.depth_rate.1,sub_zero,sub_zero] at a
  have l1 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ l2,le_div_iff₀ l1]
  exact ⟨a.2,a.1⟩

lemma Chain.word_pos (i n : ℕ) : 1 ≤ (wn (A i) n).card := by
  obtain ⟨w,l,h⟩ := H.special i n
  exact Finset.card_pos.2 ⟨w,mem_wn.2 ⟨l,H.inf _ _ _ (prefix_append _ _).isInfix (h true)⟩⟩

/-- Theorem 4 for the languages of a cycle: the first differences. -/
theorem Chain.differences (hj : Free A j) (i : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c*(n : ℝ)^(ex H.dict) ≤ ((wn (A i) (n+1)).card : ℝ)-(wn (A i) n).card := by
  obtain ⟨c,c0,hc⟩ := H.bn_lower hj i
  refine ⟨c,c0,fun n hn => (hc n hn).trans ?_⟩
  have : ((wn (A i) n).card : ℝ)+bn A i n ≤ (wn (A i) (n+1)).card := by
    exact_mod_cast H.diff_ge i n
  linarith

/-- Theorem 4 for the languages of a cycle. -/
theorem Chain.theorem_four (hj : Free A j) (i : ℕ) :
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^(1+ex H.dict) ≤ (wn (A i) n).card) ∧
    (∀ s > ex H.dict, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((wn (A i) n).card : ℝ) ≤ C*(n : ℝ)^(1+s)) ∧
    Tendsto (fun n : ℕ => Real.log (wn (A i) n).card/Real.log n) atTop (𝓝 (1+ex H.dict)) := by
  have a0 := (ex_spec H.dict).1
  have lo : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c*(n : ℝ)^(1+ex H.dict) ≤ (wn (A i) n).card := by
    obtain ⟨c,c0,hc⟩ := H.differences hj i
    exact sum_lower (H.word_pos i) a0 c0 hc
  have up (s : ℝ) (hs : ex H.dict < s) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((wn (A i) n).card : ℝ) ≤ C*(n : ℝ)^(1+s) := by
    obtain ⟨C,C0,hC⟩ := short_le H.dict hs
    have s0 : 0 ≤ s := a0.trans hs.le
    refine sum_upper (f := fun n => (wn (A i) n).card) s0 (K := 4*(C*5^s)) (by positivity)
      fun n hn => ?_
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((wn (A i) (n+1)).card : ℝ) ≤ (wn (A i) n).card+4*(short (Rs A) n).card := by
      exact_mod_cast H.diff_le hn i
    have h2 := hC n
    have h3 : ((n : ℝ)+4)^s ≤ 5^s*(n : ℝ)^s := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) s0
    have h5 := mul_le_mul_of_nonneg_left h3 C0.le
    have h6 : 4*(C*5^s)*(n : ℝ)^s = 4*(C*(5^s*(n : ℝ)^s)) := by ring
    rw [h6]; linarith
  obtain ⟨c,c0,hc⟩ := lo
  exact ⟨⟨c,c0,hc⟩,up,rate_of c0 hc up⟩

end Kol.CH
#print axioms Kol.CH.Chain.size
#print axioms Kol.CH.Chain.theorem_four
