import CxMain
import CxSmooth

/-! complexity-exponent, Theorem 4: the count of all smooth words, d ≥ D, and the exponent 1+d. -/
namespace Kol.CX
open List Filter Topology
variable {a b c g i j m n h L : ℕ} {p q u v w x y : List Bool} {s : ℝ}

/-- D = log 2/log(3/2). -/
noncomputable def DD : ℝ := Real.log 2/Real.log (3/2)

lemma DD_pos : 0 < DD := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- q^D = 2. -/
lemma q_DD : (3/2 : ℝ)^DD = 2 := by
  have l : Real.log (3/2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num),DD,mul_div_cancel₀ _ l,Real.exp_log (by norm_num)]

/-- The records of depth k+1, by their first letter. -/
lemma layer_succ (f : List Bool → ℝ) (k : ℕ) : ∑ p ∈ layer Set.univ (k+1), f p =
    ∑ p ∈ layer Set.univ k, (f (true :: p)+f (false :: p)) := by
  classical
  have inj (c : Bool) : Function.Injective fun v : List Bool => c :: v :=
    fun _ _ h => (cons_eq_cons.1 h).2
  have eq : layer Set.univ (k+1) = (layer Set.univ k).image (fun v => true :: v) ∪
      (layer Set.univ k).image fun v => false :: v := by
    ext p
    simp only [Finset.mem_union,Finset.mem_image,mem_layer,Set.mem_univ,and_true]
    constructor
    · intro l
      cases p with
      | nil => simp at l
      | cons e p =>
        have l' : p.length = k := by simpa using l
        cases e
        · exact Or.inr ⟨p,l',rfl⟩
        · exact Or.inl ⟨p,l',rfl⟩
    · rintro (⟨q,rfl,rfl⟩ | ⟨q,rfl,rfl⟩) <;> rfl
  rw [eq,Finset.sum_union,Finset.sum_image fun _ _ _ _ h => inj true h,
    Finset.sum_image fun _ _ _ _ h => inj false h,Finset.sum_add_distrib]
  rw [Finset.disjoint_left]
  intro u h1 h2
  obtain ⟨v,-,rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨w,-,h⟩ := Finset.mem_image.1 h2
  simp at h

lemma layer_card (k : ℕ) : ((layer Set.univ k).card : ℝ) = 2^k := by
  induction k with
  | zero =>
    have : layer Set.univ 0 = {[]} := by ext p; simp [mem_layer]
    rw [this]; simp
  | succ k ih =>
    have := layer_succ (fun _ => (1 : ℝ)) k
    rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,ih] at this
    rw [pow_succ]; linarith

/-- The mean of Y(p) over the records of depth k is 4q^k. -/
theorem mean_Y (k : ℕ) : ∑ p ∈ layer Set.univ k, (Y p : ℝ) = 4*3^k := by
  have zero : layer Set.univ 0 = {[]} := by ext p; simp [mem_layer]
  have same (p) (a b : Bool) : Y (a :: p) = Y (b :: p) := by rw [Y_cons,Y_cons]
  cases k with
  | zero => rw [zero]; simp [Y,Mk]
  | succ k =>
    induction k with
    | zero =>
      rw [layer_succ,zero]
      have (e : Bool) : Y [e] = 6 := by cases e <;> decide
      rw [Finset.sum_singleton,this,this]; norm_num
    | succ k ih =>
      rw [layer_succ,layer_succ]
      rw [layer_succ] at ih
      have (p : List Bool) : (Y (true :: true :: p) : ℝ)+Y (false :: true :: p)+
          (Y (true :: false :: p)+Y (false :: false :: p)) =
          3*(Y (true :: p)+Y (false :: p)) := by
        have a := Y_pair true true p
        have b := Y_pair false false p
        exact_mod_cast (by omega : Y (true :: true :: p)+Y (false :: true :: p)+
          (Y (true :: false :: p)+Y (false :: false :: p)) = 3*(Y (true :: p)+Y (false :: p)))
      rw [Finset.sum_congr rfl fun p _ => this p,← Finset.mul_sum,ih,pow_succ]; ring

/-- The moments at D are bounded below: S_k(D) ≥ 4^{−D}. -/
theorem moment_low (k : ℕ) : (4 : ℝ)^(-DD) ≤ Wt Set.univ k DD := by
  have D0 := DD_pos
  have ne : (layer Set.univ k).Nonempty := by
    rw [← Finset.card_pos]
    have := layer_card k
    have t : (0 : ℝ) < 2^k := by positivity
    rw [← this] at t; exact_mod_cast t
  have a := convex_sum (layer Set.univ k) ne (fun p => (Y p : ℝ)) (fun p _ => Y_pos p) D0.le
  rw [mean_Y,layer_card] at a
  change _ ≤ _*Wt Set.univ k DD at a
  have two : (2 : ℝ)^k ≠ 0 := by positivity
  have P : (0 : ℝ) < (2 : ℝ)^k := by positivity
  have e : ((2 : ℝ)^k)^(-DD-1)*4^(-DD) = (4*3^k)^(-DD) := by
    have h3 : (3 : ℝ)^k = (3/2)^k*2^k := by rw [← mul_pow]; norm_num
    have hq : (((3 : ℝ)/2)^k)^(-DD) = ((2 : ℝ)^k)⁻¹ := by
      rw [Real.rpow_neg (by positivity),← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
        mul_comm,Real.rpow_mul (by norm_num),q_DD,Real.rpow_natCast]
    rw [Real.mul_rpow (by norm_num) (by positivity),h3,Real.mul_rpow (by positivity) P.le,hq,
      Real.rpow_sub_one two]
    field_simp
  rw [← e] at a
  exact le_of_mul_le_mul_left a (by positivity)

/-- d ≥ D. -/
theorem DD_le : DD ≤ dA := by
  by_contra h
  have h := ex_neg dict_all (not_le.1 h)
  have l := lm_limit dict_all DD_pos.le
  have z : Tendsto (fun k : ℕ => Real.log ((4 : ℝ)^(-DD))/k) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have := le_of_tendsto_of_tendsto' z l fun k =>
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (moment_low k)) (Nat.cast_nonneg k)
  linarith

/-- Theorem 4. -/
theorem theorem_four : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c*(n : ℝ)^dA ≤ (short Set.univ n).card ∧ c*(n : ℝ)^(1+dA) ≤ ps n := by
  obtain ⟨c,c0,hc⟩ := count_stops dict_all
  change ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^dA ≤ _ at hc
  have d0 : 0 < dA := DD_pos.trans_le DD_le
  have grow : ∀ m n : ℕ, 1 ≤ m → (n : ℝ)*(c*(m : ℝ)^dA) ≤ ps (m+n) := by
    intro m n hm
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (ps (m+(n+1)) : ℝ) = ps (m+n)+(stops Set.univ (m+n)).card := by
        exact_mod_cast (first_difference (m+n)).2
      have h2 := hc (m+n) (by omega)
      have h3 : (m : ℝ)^dA ≤ ((m+n : ℕ) : ℝ)^dA :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
          d0.le
      have h4 := mul_le_mul_of_nonneg_left h3 c0.le
      rw [h1]; push_cast at *; linarith
  have t0 : (0 : ℝ) < 3^(1+dA) := by positivity
  refine ⟨min (c/2) (c/3^(1+dA)),by positivity,?_⟩
  have big : Tendsto (fun n : ℕ => (n : ℝ)^dA) atTop atTop :=
    (tendsto_rpow_atTop d0).comp tendsto_natCast_atTop_atTop
  filter_upwards [big.eventually_ge_atTop (2/c),eventually_ge_atTop 2] with n h1 hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have P0 : (0 : ℝ) < (n : ℝ)^dA := by positivity
  have P1 : (0 : ℝ) < (n : ℝ)^(1+dA) := by positivity
  constructor
  · have h2 := hc n (by omega)
    rw [(counts_agree n).2] at h2
    push_cast at h2
    rw [div_le_iff₀ c0] at h1
    calc _ ≤ c/2*(n : ℝ)^dA := mul_le_mul_of_nonneg_right (min_le_left _ _) P0.le
      _ ≤ _ := by linarith
  · have h2 := grow (n/2) (n-n/2) (by omega)
    rw [show n/2+(n-n/2) = n by omega] at h2
    have h3 : (n : ℝ)/3 ≤ (n/2 : ℕ) := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : n ≤ n/2*3)
    have h4 : (n : ℝ)/3 ≤ (n-n/2 : ℕ) := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : n ≤ (n-n/2)*3)
    have h5 := Real.rpow_le_rpow (by positivity) h3 d0.le
    calc _ ≤ c/3^(1+dA)*(n : ℝ)^(1+dA) := mul_le_mul_of_nonneg_right (min_le_right _ _) P1.le
      _ = (n : ℝ)/3*(c*((n : ℝ)/3)^dA) := by
        rw [Real.div_rpow n0.le (by norm_num),Real.rpow_add n0,Real.rpow_add (by norm_num),
          Real.rpow_one,Real.rpow_one]; field_simp
      _ ≤ (n-n/2 : ℕ)*(c*((n/2 : ℕ) : ℝ)^dA) := by gcongr
      _ ≤ _ := h2

/-- The upper bound for the number of smooth words. -/
theorem ps_upper (hs : dA < s) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (ps n : ℝ) ≤ C*(n : ℝ)^(1+s) := by
  obtain ⟨C,C0,hC⟩ := short_le dict_all hs
  have s0 : 0 ≤ s := (DD_pos.le.trans DD_le).trans hs.le
  set A := 1+C*5^s
  have A0 : 0 < A := by positivity
  have key : ∀ n : ℕ, 1 ≤ n → (ps n : ℝ) ≤ ps 1+A*(n*(n : ℝ)^s) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => have : 0 ≤ A*(((1 : ℕ) : ℝ)*((1 : ℕ) : ℝ)^s) := by positivity
              linarith
    | succ n hn ih =>
      have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (ps (n+1) : ℝ) = ps n+(1+(short Set.univ n).card) := by
        exact_mod_cast (first_difference n).1
      have h2 := hC n
      have h3 : ((n : ℝ)+4)^s ≤ 5^s*(n : ℝ)^s := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow (by linarith) (by linarith) s0
      have h0 : (1 : ℝ) ≤ (n : ℝ)^s := Real.one_le_rpow n1 s0
      have h4 : (n : ℝ)^s ≤ ((n+1 : ℕ) : ℝ)^s :=
        Real.rpow_le_rpow (by linarith) (by push_cast; linarith) s0
      have h5 := mul_le_mul_of_nonneg_left h3 C0.le
      have h6 : A*(((n+1 : ℕ) : ℝ)*(n : ℝ)^s) ≤ A*(((n+1 : ℕ) : ℝ)*((n+1 : ℕ) : ℝ)^s) := by gcongr
      have h7 : A*(((n+1 : ℕ) : ℝ)*(n : ℝ)^s) =
          A*(n*(n : ℝ)^s)+((n : ℝ)^s+C*(5^s*(n : ℝ)^s)) := by
        simp only [A]; push_cast; ring
      linarith
  refine ⟨ps 1+A,by positivity,fun n hn => (key n hn).trans ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ)^(1+s) := Real.one_le_rpow n1 (by linarith)
  have h2 : (ps 1 : ℝ) ≤ ps 1*(n : ℝ)^(1+s) := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  rw [Real.rpow_add (by linarith),Real.rpow_one] at h2 ⊢
  linarith

/-- The number of smooth words has the exponent 1+d. -/
theorem smooth_exponent :
    Tendsto (fun n : ℕ => Real.log (ps n)/Real.log n) atTop (𝓝 (1+dA)) := by
  obtain ⟨c,c0,hc⟩ := theorem_four
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- change the finitely many first values
  let f : ℕ → ℝ := fun n => if N ≤ n then ps n else (N : ℝ)^(1+dA)*c+ps n+1
  have ev : (fun n : ℕ => Real.log (f n)/Real.log n) =ᶠ[atTop]
      fun n : ℕ => Real.log (ps n)/Real.log n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [f,ite_eq_left hn]
  have d0 : 0 ≤ 1+dA := by have := DD_pos.trans_le DD_le; linarith
  refine (exponent_limit (f := f) (c := c*Real.log 2) (by positivity) (fun n hn => ?_)
    fun r hr => ?_).congr' ev
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have L : Real.log 2 ≤ Real.log (2*n) := Real.log_le_log (by norm_num) (by linarith)
    have P : (0 : ℝ) ≤ c*(n : ℝ)^(1+dA) := by positivity
    have : c*Real.log 2*(n : ℝ)^(1+dA)/Real.log (2*n) ≤ c*(n : ℝ)^(1+dA) := by
      rw [div_le_iff₀ (l2.trans_le L)]
      calc _ = c*(n : ℝ)^(1+dA)*Real.log 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left L P
    refine this.trans ?_
    simp only [f]
    split_ifs with h
    · exact (hN n h).2
    · have : (n : ℝ)^(1+dA) ≤ (N : ℝ)^(1+dA) :=
        Real.rpow_le_rpow (by linarith) (by exact_mod_cast (by omega : n ≤ N)) d0
      have := mul_le_mul_of_nonneg_left this c0.le
      have := Nat.cast_nonneg (α := ℝ) (ps n)
      linarith
  · obtain ⟨C,C0,hC⟩ := ps_upper (show dA < r-1 by linarith)
    have K0 : (0 : ℝ) ≤ (N : ℝ)^(1+dA)*c+1 := by positivity
    refine ⟨C+((N : ℝ)^(1+dA)*c+1),by positivity,fun n hn => ?_⟩
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ (n : ℝ)^r := Real.one_le_rpow n1 (by linarith)
    have h2 := hC n hn
    rw [show 1+(r-1) = r by ring] at h2
    have h3 : (N : ℝ)^(1+dA)*c+1 ≤ ((N : ℝ)^(1+dA)*c+1)*(n : ℝ)^r := le_mul_of_one_le_right K0 h1
    rw [add_mul]
    simp only [f]
    split_ifs <;> linarith

end Kol.CX
#print axioms Kol.CX.DD_le
#print axioms Kol.CX.theorem_four
#print axioms Kol.CX.smooth_exponent
