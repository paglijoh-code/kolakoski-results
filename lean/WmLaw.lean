import WmSum

/-!
# structure/self-reading-model, Section 5: Theorem 2 (i), (ii) and the finite strings of Theorem 1 (b)
-/

namespace Kol.Wm
open Finset

variable {D j1 : ℕ} {X : St}

open Classical in
/-- The number of cuts p < N with the letter a behind them whose column begins with the n digits u₀, …, u_{n−1}. -/
noncomputable def cnt (W : ℕ → Bool) (n : ℕ) (a : Bool) (u : ℕ → Bool) (N : ℕ) : ℕ :=
  #{x ∈ range N | W x = a ∧ ∀ m < n, (it W m x).bodd = u m}

open Classical in
/-- The sum for the digit number n. -/
noncomputable def TT (W : ℕ → Bool) (n : ℕ) (a : Bool) (u : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ x ∈ range N with W x = a ∧ ∀ m < n, (it W m x).bodd = u m, sg (it W n x).bodd

lemma two_count (s : Finset ℕ) (f : ℕ → Bool) (b : Bool) :
    |2*(#{x ∈ s | f x = b} : ℝ)-#s| ≤ |∑ x ∈ s, sg (f x)| := by
  have e : ∑ x ∈ s, sg (f x) = (#{x ∈ s | f x = false} : ℝ)-#{x ∈ s | f x = true} := by
    rw [card_filter,card_filter]; push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by cases f x <;> simp [sg]
  have t : (#{x ∈ s | f x = false} : ℝ)+#{x ∈ s | f x = true} = #s := by
    rw [card_filter,card_filter]; push_cast
    rw [← sum_add_distrib,card_eq_sum_ones]; push_cast
    exact sum_congr rfl fun x _ => by cases f x <;> simp
  rw [e,← t]
  cases b
  · exact le_of_eq (by congr 1; ring)
  · rw [abs_sub_comm (#{x ∈ s | f x = false} : ℝ)]; exact le_of_eq (by congr 1; ring)

lemma cnt_succ (W : ℕ → Bool) (n : ℕ) (a : Bool) (u : ℕ → Bool) (N : ℕ) :
    |2*(cnt W (n+1) a u N : ℝ)-cnt W n a u N| ≤ |TT W n a u N| := by
  classical
  refine le_trans (le_of_eq ?_) (two_count {x ∈ range N | W x = a ∧ ∀ m < n, (it W m x).bodd = u m}
    (fun x => (it W n x).bodd) (u n))
  have : cnt W (n+1) a u N =
      #{x ∈ {x ∈ range N | W x = a ∧ ∀ m < n, (it W m x).bodd = u m} | (it W n x).bodd = u n} := by
    unfold cnt
    rw [filter_filter]
    congr 1
    refine filter_congr fun x _ => ?_
    constructor
    · rintro ⟨q1,q2⟩
      exact ⟨⟨q1,fun m hm => q2 m (by omega)⟩,q2 n (by omega)⟩
    · rintro ⟨⟨q1,q2⟩,q3⟩
      refine ⟨q1,fun m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c | rfl
      · exact q2 m c
      · exact q3
  rw [this]
  unfold cnt
  congr

lemma TT_succ (W : ℕ → Bool) (i : ℕ) (a : Bool) (u : ℕ → Bool) (N : ℕ) : TT W (i+1) a u N = SS W i a u N := by
  classical
  unfold TT SS
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  exact and_congr_right fun _ => ⟨fun f m hm => f m (by omega),fun f m hm => f m (by omega)⟩

lemma card_triv (N : ℕ) (P : ℕ → Prop) [DecidablePred P] : (#{x ∈ range N | P x} : ℝ) ≤ N := by
  have := card_filter_le (range N) P
  rw [card_range] at this
  exact_mod_cast this

lemma SS_le (W : ℕ → Bool) (i : ℕ) (a : Bool) (u : ℕ → Bool) (N : ℕ) : |SS W i a u N| ≤ N := by
  classical
  exact (sum_sg_le fun x => (it W (i+1) x).bodd).trans (card_triv _ _)

section
variable (h : Full (par D j1) X)
include h

/-- (6), for all i, with the logarithm of N. -/
theorem Full.six' : ∃ C > 0, ∀ N : ℕ, 2 ≤ N → ∀ i a u, (|SS X.W i a u N|)*Real.log N^D ≤ C*2^i*N := by
  obtain ⟨C,C0,hC⟩ := h.six
  refine ⟨10^D*(C+4^D+(2*j1+2)^D+1),by positivity,fun N hN i a u => ?_⟩
  have N1 : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have l0 := Real.log_pos N1
  have g5 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have tr := SS_le X.W i a u N
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have triv : ∀ B : ℝ, 0 ≤ B → Real.log N^D ≤ 10^D*(B*2^i) → B ≤ C+4^D+(2*j1+2)^D+1 →
      (|SS X.W i a u N|)*Real.log N^D ≤ 10^D*(C+4^D+(2*j1+2)^D+1)*2^i*N := by
    intro B B0 h1 h2
    calc _ ≤ (N:ℝ)*(10^D*(B*2^i)) := by gcongr
      _ ≤ (N:ℝ)*(10^D*((C+4^D+(2*j1+2)^D+1)*2^i)) := by gcongr
      _ = _ := by ring
  have lb : ∀ L, N < A X.W (L+1) → Real.log N ≤ L+9 := by
    intro L hL
    have := A_le X.W (L+1)
    have : (N:ℝ) ≤ 2^(L+9) := by exact_mod_cast hL.le.trans this
    calc _ ≤ Real.log (2^(L+9)) := Real.log_le_log (by linarith) this
      _ = ((L+9 : ℕ):ℝ)*Real.log 2 := Real.log_pow _ _
      _ ≤ ((L+9 : ℕ):ℝ)*1 := by gcongr
      _ = _ := by push_cast; ring
  have small : ∀ L, N < A X.W (L+1) → L < 2*(j1+1) → (|SS X.W i a u N|)*Real.log N^D ≤
      10^D*(C+4^D+(2*j1+2)^D+1)*2^i*N := by
    intro L hL hl
    refine triv ((2*j1+2)^D) (by positivity) ?_ (by linarith [show (0:ℝ) < 4^D by positivity])
    have a1 : (L:ℝ)+1 ≤ 2*j1+2 := by exact_mod_cast (by omega : L+1 ≤ 2*j1+2)
    calc _ ≤ (10*(2*(j1:ℝ)+2))^D := by gcongr; linarith [lb L hL,Nat.cast_nonneg (α := ℝ) L]
      _ = 10^D*((2*(j1:ℝ)+2)^D*1) := by rw [mul_pow,mul_one]
      _ ≤ _ := by gcongr
  rcases Nat.lt_or_ge N 256 with c | c
  · exact small 0 (c.trans_le (A_ge _ _)) (by omega)
  obtain ⟨L,h1,h2⟩ := h.lev' N c
  rcases Nat.lt_or_ge L (2*(j1+1)) with q | q
  · exact small L h2 q
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have lL : Real.log N ≤ 10*L := by linarith [lb L h2]
  rcases Nat.lt_or_ge (D*Nat.clog 2 (L/2)) i with r | r
  · refine triv (4^D) (by positivity) ?_ (by linarith [show (0:ℝ) < (2*j1+2)^D by positivity])
    have a1 : L/2 ≤ 2^Nat.clog 2 (L/2) := Nat.le_pow_clog (by norm_num) _
    have a2 : L ≤ 4*2^Nat.clog 2 (L/2) := by omega
    have a3 : (L:ℝ) ≤ 4*2^Nat.clog 2 (L/2) := by exact_mod_cast a2
    calc _ ≤ (10*(4*2^Nat.clog 2 (L/2)) : ℝ)^D := by gcongr; linarith
      _ = 10^D*(4^D*2^(D*Nat.clog 2 (L/2))) := by rw [mul_pow,mul_pow,← pow_mul,mul_comm D]
      _ ≤ _ := by gcongr; norm_num
  · have s := hC L i q r a u N h1 h2
    have p : (0:ℝ) < (L:ℝ)^D := by positivity
    calc _ ≤ C*2^i*(N/(L:ℝ)^D)*(10*L)^D := by gcongr
      _ = 10^D*C*2^i*N := by rw [mul_pow]; field_simp
      _ ≤ _ := by
        gcongr
        linarith [show (0:ℝ) < 4^D by positivity,show (0:ℝ) < (2*j1+2)^D by positivity]

omit h in
lemma sum_group (W : ℕ → Bool) (f : ℕ → ℝ) (M : ℕ) :
    ∑ x ∈ range (PW W M), f x = ∑ u ∈ range M, ∑ s ∈ range (val (W u)), f (PW W u+s) := by
  induction M with
  | zero => simp [PW_zero]
  | succ M ih => rw [sum_range_succ,← ih,PW_succ,sum_range_add]

omit h in
/-- The first digit of the cuts is read from the second digit of the cuts one row higher. -/
lemma first_digit (W : ℕ → Bool) (a : Bool) (u : ℕ → Bool) (M : ℕ) :
    |TT W 0 a u (PW W M)-SS W 0 false (fun _ => a) M| ≤ 2*cBad W M := by
  classical
  have e1 : TT W 0 a u (PW W M) = ∑ x ∈ range (PW W M), if W x = a then sg x.bodd else 0 := by
    unfold TT
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by simp [it_zero]
  have e2 : SS W 0 false (fun _ => a) M = ∑ x ∈ range M, if W x = false ∧ x.bodd = a then sg (PW W x).bodd else 0 := by
    unfold SS Dig
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have : (∀ m ≤ 0, (it W m x).bodd = a) ↔ x.bodd = a :=
      ⟨fun f => f 0 le_rfl,fun f m hm => by obtain rfl := Nat.le_zero.1 hm; exact f⟩
    simp only [this]
    rfl
  rw [e1,e2,sum_group,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e3 : (2:ℝ)*cBad W M = ∑ x ∈ range M, if ¬ Good W x then 2 else 0 := by
    unfold cBad
    rw [card_filter]; push_cast; rw [mul_sum]
    exact sum_congr rfl fun x _ => by split <;> simp
  rw [e3]
  refine sum_le_sum fun x _ => ?_
  by_cases g : Good W x
  · rw [ite_eq_right (not_not.2 g)]
    have g0 := g 0
    have g1 := g 1
    cases hx : W x
    · rw [hx] at g0
      have g0 := g0 (by decide)
      rw [add_zero] at g0
      simp [val,g0]
    · rw [hx] at g0 g1
      have g0 := g0 (by decide)
      have g1 := g1 (by decide)
      rw [add_zero] at g0
      by_cases c : x.bodd = a <;> simp [val,g0,g1,sum_range_succ,sg_not,c]
  · have b : ∀ y, |if W y = a then sg y.bodd else 0| ≤ 1 := fun y => by
      split
      · rw [sg_abs]
      · simp
    have b' : |if W x = false ∧ x.bodd = a then sg (PW W x).bodd else 0| ≤ 1 := by
      split
      · rw [sg_abs]
      · simp
    rw [ite_eq_left g]
    cases hx : W x
    · have v : val false = 1 := rfl
      rw [v,sum_range_one]
      rw [hx] at b'
      have := abs_sub (if W (PW W x+0) = a then sg (PW W x+0).bodd else 0)
        (if false = false ∧ x.bodd = a then sg (PW W x).bodd else 0)
      linarith [b (PW W x+0)]
    · have e : (if true = false ∧ x.bodd = a then sg (PW W x).bodd else 0) = 0 := by simp
      rw [e,sub_zero]
      have : val true = 2 := rfl
      rw [this,sum_range_succ,sum_range_one]
      refine (abs_add_le _ _).trans ?_
      linarith [b (PW W x+0),b (PW W x+1)]

omit h in
lemma TT_add (W : ℕ → Bool) (n : ℕ) (a : Bool) (u : ℕ → Bool) (K t : ℕ) :
    |TT W n a u (K+t)| ≤ |TT W n a u K|+t := by
  classical
  unfold TT
  rw [sum_filter,sum_filter,sum_range_add]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _x ∈ range t, (1:ℝ) := sum_le_sum fun x _ => by
        split
        · rw [sg_abs]
        · simp
    _ = t := by simp

lemma Full.zero_digit : ∃ C > 0, ∀ N : ℕ, 2 ≤ N → ∀ a u, (|TT X.W 0 a u N|)*Real.log N^D ≤ C*N := by
  classical
  obtain ⟨C,C0,hC⟩ := h.six'
  obtain ⟨C1,C10,hC1⟩ := h.bad
  obtain ⟨C2,C20,hC2⟩ := log_pow_le D
  refine ⟨3^D*C+2*C1+C2+2^D,by positivity,fun N hN a u => ?_⟩
  have N1 : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have l0 := Real.log_pos N1
  have tr : |TT X.W 0 a u N| ≤ N := (sum_sg_le fun x => (it X.W 0 x).bodd).trans (card_triv _ _)
  rcases Nat.lt_or_ge N 5 with c | c
  · have l2 : Real.log N ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      have := Real.add_one_le_exp (1:ℝ)
      have e : Real.exp 2 = Real.exp 1*Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have : (N:ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
      nlinarith
    calc _ ≤ (N:ℝ)*2^D := by gcongr
      _ ≤ _ := by
        have : 0 ≤ (3^D*C+2*C1+C2)*N := by positivity
        linarith
  obtain ⟨M,hM⟩ : ∃ M, M = up X.W N := ⟨_,rfl⟩
  obtain ⟨m1,m2⟩ := up_spec (W := X.W) N
  rw [← hM] at m1 m2
  have m3 := PW_le (W := X.W) (M+1)
  have m4 := le_PW (W := X.W) M
  have m5 := PW_succ (W := X.W) M
  have m6 := val_le_two (X.W M)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le m1
  have t1 : (t:ℝ) ≤ 1 := by exact_mod_cast (by omega : t ≤ 1)
  have M2 : 2 ≤ M := by omega
  set N := PW X.W M+t
  have MN : (M:ℝ) ≤ N := by exact_mod_cast (by omega : M ≤ N)
  have M2' : (2:ℝ) ≤ M := by exact_mod_cast M2
  have lM : Real.log N ≤ 3*Real.log M := by
    have : (N:ℝ) ≤ (M:ℝ)^3 := by
      have : (N:ℝ) ≤ 2*M+1 := by exact_mod_cast (by omega : N ≤ 2*M+1)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ M-2 by linarith) (show (0:ℝ) ≤ M by linarith),
        mul_nonneg (mul_nonneg (show (0:ℝ) ≤ M-2 by linarith) (show (0:ℝ) ≤ M by linarith)) (show (0:ℝ) ≤ M by linarith)]
    calc _ ≤ Real.log ((M:ℝ)^3) := Real.log_le_log (by linarith) this
      _ = _ := by rw [Real.log_pow]; norm_num
  have f := first_digit X.W a u M
  have g := TT_add X.W 0 a u (PW X.W M) t
  have b : (cBad X.W M : ℝ) ≤ cBad X.W N := by
    unfold cBad
    exact_mod_cast card_le_card (filter_subset_filter _ (range_subset_range.2 (by omega : M ≤ N)))
  have k : |TT X.W 0 a u N| ≤ |SS X.W 0 false (fun _ => a) M|+2*cBad X.W N+1 := by
    have := abs_sub_abs_le_abs_sub (TT X.W 0 a u (PW X.W M)) (SS X.W 0 false (fun _ => a) M)
    linarith
  have s1 : (|SS X.W 0 false (fun _ => a) M|)*Real.log N^D ≤ 3^D*C*N := by
    have := hC M M2 0 false (fun _ => a)
    rw [pow_zero,mul_one] at this
    calc _ ≤ (|SS X.W 0 false (fun _ => a) M|)*(3*Real.log M)^D := by gcongr
      _ = 3^D*((|SS X.W 0 false (fun _ => a) M|)*Real.log M^D) := by rw [mul_pow]; ring
      _ ≤ 3^D*(C*M) := by gcongr
      _ ≤ 3^D*(C*N) := by gcongr
      _ = _ := by ring
  have s2 := hC1 N hN
  have s3 : Real.log N^D ≤ C2*N := (hC2 N N1.le).trans (by
    gcongr
    exact Real.sqrt_le_iff.2 ⟨by linarith,by nlinarith⟩)
  have p : 0 < Real.log N^D := by positivity
  have : 0 ≤ (2:ℝ)^D*N := by positivity
  nlinarith [mul_le_mul_of_nonneg_right k p.le]

omit h in
lemma sum_letters (W : ℕ → Bool) (N : ℕ) : ∑ x ∈ range N, sg (W x) = -(d (ws W 0 N) : ℝ) := by
  induction N with
  | zero => simp [ws,d]
  | succ N ih =>
    rw [sum_range_succ,ih,ws_succ,d_app,zero_add]
    push_cast
    have : sg (W N) = -(d [W N] : ℝ) := by cases W N <;> norm_num [sg,d,Kol.eps]
    rw [this]; ring

/-- Theorem 2 (i), pointwise: the letter behind a cut p < N and the first n digits of its column take each of their
2^(n+1) values with the share 2^(−n−1), up to C·2^n/(log N)^D. -/
theorem Full.law_point : ∃ C > 0, ∀ N : ℕ, 2 ≤ N → ∀ n a u,
    (|(cnt X.W n a u N : ℝ)-N/2^(n+1)|)*Real.log N^D ≤ C*2^n*N := by
  classical
  obtain ⟨C,C0,hC⟩ := h.six'
  obtain ⟨C1,C10,hC1⟩ := h.zero_digit
  obtain ⟨C2,C20,hC2⟩ := h.bias
  refine ⟨C+C1+C2,by positivity,fun N hN n a u => ?_⟩
  have N1 : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have l0 := Real.log_pos N1
  have p : 0 < Real.log N^D := by positivity
  have N0 : (0:ℝ) < N := by linarith
  have tt : ∀ n, (|TT X.W n a u N|)*Real.log N^D ≤ (C+C1)*2^n*N := by
    intro n
    cases n with
    | zero =>
      have := hC1 N hN a u
      rw [pow_zero,mul_one]
      nlinarith [mul_pos C0 N0]
    | succ i =>
      rw [TT_succ]
      refine (hC N hN i a u).trans ?_
      have : (2:ℝ)^i ≤ 2^(i+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
      linarith
  induction n with
  | zero =>
    have a1 := two_count (range N) X.W a
    rw [sum_letters,abs_neg,card_range] at a1
    have a2 : cnt X.W 0 a u N = #{x ∈ range N | X.W x = a} := by
      unfold cnt; congr 1; ext x; rw [mem_filter,mem_filter]; simp
    rw [← a2] at a1
    have a3 := hC2 N hN
    have a4 : |(cnt X.W 0 a u N : ℝ)-N/2^(0+1)| ≤ |(d (ws X.W 0 N) : ℝ)| := by
      rw [show (cnt X.W 0 a u N : ℝ)-N/2^(0+1) = (2*(cnt X.W 0 a u N : ℝ)-N)/2 by ring,abs_div]
      have := abs_nonneg (2*(cnt X.W 0 a u N : ℝ)-N)
      norm_num; linarith
    calc _ ≤ (|(d (ws X.W 0 N) : ℝ)|)*Real.log N^D := by gcongr
      _ ≤ C2*N := a3
      _ ≤ _ := by rw [pow_zero,mul_one]; gcongr; linarith
  | succ n ih =>
    have a1 := cnt_succ X.W n a u N
    have a2 := tt n
    have a3 : 2*|(cnt X.W (n+1) a u N : ℝ)-N/2^(n+1+1)| ≤ |TT X.W n a u N|+|(cnt X.W n a u N : ℝ)-N/2^(n+1)| := by
      have e : 2*((cnt X.W (n+1) a u N : ℝ)-N/2^(n+1+1)) =
          (2*(cnt X.W (n+1) a u N : ℝ)-cnt X.W n a u N)+((cnt X.W n a u N : ℝ)-N/2^(n+1)) := by
        rw [pow_succ _ (n+1)]; field_simp; ring
      have := abs_add_le (2*(cnt X.W (n+1) a u N : ℝ)-cnt X.W n a u N) ((cnt X.W n a u N : ℝ)-N/2^(n+1))
      rw [← e,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at this
      linarith
    have a4 := mul_le_mul_of_nonneg_right a3 p.le
    have : 0 ≤ C2*2^n*(N:ℝ) := by positivity
    have q : (C+C1+C2)*2^(n+1)*(N:ℝ) = 2*((C+C1+C2)*2^n*N) := by ring
    rw [q]
    have : 0 ≤ (C+C1+C2)*2^n*(N:ℝ) := by positivity
    linarith

/-- Theorem 2 (i): the ℓ¹-distance from the uniform law is O(2^n/(log N)^(D/2)), uniformly in n. -/
theorem Full.law {e : ℕ} (he : 2*e ≤ D) : ∃ C > 0, ∃ N0, ∀ N : ℕ, N0 ≤ N → ∀ n,
    (∑ q : Bool × (Fin n → Bool), |(cnt X.W n q.1 (fun m => if h : m < n then q.2 ⟨m,h⟩ else false) N : ℝ)/N-1/2^(n+1)|)
      *Real.log N^e ≤ C*2^n := by
  classical
  obtain ⟨C,C0,hC⟩ := h.law_point
  refine ⟨2*C+2,by positivity,3,fun N hN n => ?_⟩
  have N1 : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have l1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : (3:ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have N0 : (0:ℝ) < N := by linarith
  set L := Real.log N
  set T := ∑ q : Bool × (Fin n → Bool),
    |(cnt X.W n q.1 (fun m => if h : m < n then q.2 ⟨m,h⟩ else false) N : ℝ)/N-1/2^(n+1)| with hT
  have cardq : (#(univ : Finset (Bool × (Fin n → Bool))) : ℝ) = 2*2^n := by simp
  have t1 : T*L^D ≤ 2*C*(2^n)^2 := by
    rw [hT,sum_mul]
    calc _ ≤ ∑ _q : Bool × (Fin n → Bool), C*2^n := sum_le_sum fun q _ => by
          have := hC N (by omega) n q.1 (fun m => if h : m < n then q.2 ⟨m,h⟩ else false)
          rw [show (cnt X.W n q.1 (fun m => if h : m < n then q.2 ⟨m,h⟩ else false) N : ℝ)/N-1/2^(n+1) =
            ((cnt X.W n q.1 (fun m => if h : m < n then q.2 ⟨m,h⟩ else false) N : ℝ)-N/2^(n+1))/N by field_simp,
            abs_div,abs_of_pos N0,div_mul_eq_mul_div,div_le_iff₀ N0]
          exact this
      _ = _ := by rw [sum_const,nsmul_eq_mul,cardq]; ring
  have t2 : T ≤ 2 := by
    have s : ∑ q : Bool × (Fin n → Bool),
        (cnt X.W n q.1 (fun m => if h : m < n then q.2 ⟨m,h⟩ else false) N : ℝ) ≤ N := by
      have : ∑ q : Bool × (Fin n → Bool), cnt X.W n q.1 (fun m => if h : m < n then q.2 ⟨m,h⟩ else false) N =
          #(range N) := by
        rw [card_eq_sum_card_fiberwise (f := fun x => ((X.W x,fun m : Fin n => (it X.W m x).bodd) : Bool × (Fin n → Bool)))
          (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
        refine sum_congr rfl fun q _ => ?_
        unfold cnt
        congr 1; ext x
        rw [mem_filter,mem_filter,Prod.ext_iff]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        constructor
        · intro f; ext m; simpa using congrArg (· = true) (f m m.2)
        · intro f m hm
          have := congrFun f ⟨m,hm⟩
          simpa [hm] using this
      rw [card_range] at this
      exact_mod_cast this.le
    calc T ≤ ∑ q : Bool × (Fin n → Bool),
          ((cnt X.W n q.1 (fun m => if h : m < n then q.2 ⟨m,h⟩ else false) N : ℝ)/N+1/2^(n+1)) :=
          sum_le_sum fun q _ => by
            refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
      _ ≤ 1+1 := by
        rw [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul,cardq]
        refine add_le_add ((div_le_one N0).2 s) (le_of_eq ?_)
        rw [pow_succ]; field_simp
      _ = 2 := by norm_num
  have T0 : 0 ≤ T := sum_nonneg fun _ _ => abs_nonneg _
  have l2 : (L^e)^2 ≤ L^D := by rw [← pow_mul]; exact pow_le_pow_right₀ l1 (by omega)
  have g : (0:ℝ) < 2^n := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (T*L^e)^2 = T*(T*(L^e)^2) := by ring
    _ ≤ 2*(2*C*(2^n)^2) := by
      refine mul_le_mul t2 ((mul_le_mul_of_nonneg_left l2 T0).trans t1) (by positivity) (by norm_num)
    _ ≤ _ := by
      have : 0 ≤ (4*C^2+4*C+4)*((2:ℝ)^n)^2 := by positivity
      nlinarith

/-- Theorem 1 (b), first part: each finite string of digits and each letter occur behind arbitrarily large cuts;
their share tends to 2^(−n−1). -/
theorem Full.strings (hD : 1 ≤ D) (n : ℕ) (a : Bool) (u : ℕ → Bool) :
    Filter.Tendsto (fun N : ℕ => (cnt X.W n a u N : ℝ)/N) Filter.atTop (nhds (1/2^(n+1))) := by
  obtain ⟨C,C0,hC⟩ := h.law_point
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l : Filter.Tendsto (fun N : ℕ => C*2^n/Real.log N) Filter.atTop (nhds 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  have N1 : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have N0 : (0:ℝ) < N := by linarith
  have l1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : (3:ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have a := hC N (by omega) n a u
  rw [Real.norm_eq_abs,le_div_iff₀ (by linarith)]
  rw [show (cnt X.W n _ u N : ℝ)/N-1/2^(n+1) = ((cnt X.W n _ u N : ℝ)-N/2^(n+1))/N by field_simp,
    abs_div,abs_of_pos N0,div_mul_eq_mul_div,div_le_iff₀ N0]
  refine le_trans ?_ a
  gcongr
  exact le_self_pow₀ l1 (by omega)

/-- Theorem 2 (ii): the cuts with a given column have density zero. -/
theorem Full.one_column (hD : 1 ≤ D) (s : ℕ → Bool) :
    Filter.Tendsto (fun N : ℕ => (Nat.card {p // p < N ∧ ∀ m, (it X.W m p).bodd = s m} : ℝ)/N) Filter.atTop (nhds 0) := by
  classical
  have le : ∀ n N, (Nat.card {p // p < N ∧ ∀ m, (it X.W m p).bodd = s m} : ℝ) ≤ cnt X.W n false s N+cnt X.W n true s N := by
    intro n N
    have : Nat.card {p // p < N ∧ ∀ m, (it X.W m p).bodd = s m} = #{p ∈ range N | ∀ m, (it X.W m p).bodd = s m} := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by rw [mem_filter,mem_range])
    rw [this]
    have : #{p ∈ range N | ∀ m, (it X.W m p).bodd = s m} ≤ cnt X.W n false s N+cnt X.W n true s N := by
      unfold cnt
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro p hp
      obtain ⟨p1,p2⟩ := mem_filter.1 hp
      rw [mem_union,mem_filter,mem_filter]
      cases c : X.W p
      · exact Or.inl ⟨p1,rfl,fun m _ => p2 m⟩
      · exact Or.inr ⟨p1,rfl,fun m _ => p2 m⟩
    exact_mod_cast this
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ε0 (show (1/2:ℝ) < 1 by norm_num)
  have t := (h.strings hD n false s).add (h.strings hD n true s)
  have e : (1:ℝ)/2^(n+1)+1/2^(n+1) = (1/2)^n := by rw [div_pow,one_pow,pow_succ]; field_simp; norm_num
  rw [e] at t
  obtain ⟨N0,hN⟩ := Filter.eventually_atTop.1 (t.eventually_lt_const hn)
  refine ⟨N0,fun N hN' => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ (hN N hN')
  rw [← add_div]
  exact div_le_div_of_nonneg_right (le n N) (Nat.cast_nonneg _)

end

end Kol.Wm
