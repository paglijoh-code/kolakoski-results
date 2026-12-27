import LcCover
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# local-comparison, Theorem 9

* `Ra θ`, `Rb θ`, `Rc γ`: the three rates (a), (b), (c) of the theorem.
-/

namespace Kol.Lc.Cut
open List Kol.FS Kol.Lc.Schr Filter Topology

/-- (a) with the rate θ. -/
def Ra (θ : ℝ) : Prop := ∃ c : ℝ, ∀ m : ℕ, ee m ≤ c*θ^m
/-- (b) with the rate θ. -/
def Rb (θ : ℝ) : Prop := ∃ c : ℝ, ∀ (m : ℕ) (w : Ray), |rr m w| ≤ c*θ^m
/-- (c) with the exponent γ. -/
def Rc (γ : ℝ) : Prop := ∃ c : ℝ, ∀ u : List Bool, DB.Smooth u → |(d u : ℝ)| ≤ c*(u.length : ℝ)^γ

lemma len_succ (n : ℕ) (y : Ray) :
    ((ex (n+1) y).length : ℝ) = (ex n y).length*((3+psi n y)/2) := by
  have a := DZ.length_E' (y n) (ex n y)
  have b := DZ.count_add (ex n y)
  have c := d_ex n y
  rw [show ex (n+1) y = E (y n) (ex n y) from Ex_snoc n _ _]
  have e : 2*((E (y n) (ex n y)).length : ℝ) = 3*(ex n y).length+d (ex n y) := by
    have : 2*((E (y n) (ex n y)).length : ℤ) = 3*(ex n y).length+d (ex n y) := by unfold d; omega
    exact_mod_cast this
  rw [c] at e; linarith

lemma log_near {t : ℝ} (h : |t| ≤ 1) : |Real.log ((3+t)/2)-Real.log (3/2)| ≤ |t|/2 := by
  obtain ⟨h1,h2⟩ := abs_le.1 h
  have p : 0 < 1+t/3 := by linarith
  rw [← Real.log_div (by linarith) (by norm_num),show (3+t)/2/(3/2) = 1+t/3 by ring]
  have a := Real.log_le_sub_one_of_pos p
  have b := Real.one_sub_inv_le_log_of_pos p
  have e : 1-(1+t/3)⁻¹ = t/(3+t) := by
    have n : 3+t ≠ 0 := by linarith
    rw [show 1+t/3 = (3+t)/3 by ring,inv_div]; field_simp; ring
  rw [e] at b
  have c : -(|t|/2) ≤ t/(3+t) := by
    rw [le_div_iff₀ (by linarith)]
    rcases abs_cases t with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> nlinarith
  rw [abs_le]; constructor
  · linarith
  · linarith [le_abs_self t,abs_nonneg t]

/-- The length rule of Step 3, summed. -/
lemma log_len (n : ℕ) (y : Ray) :
    |Real.log (ex n y).length-n*Real.log (3/2)| ≤ 1/2*∑ i ∈ Finset.range n, |psi i y| := by
  induction n with
  | zero => simp [ex,Ex]
  | succ n ih =>
    have a := abs_le.1 (abs_psi n y)
    rw [len_succ,Real.log_mul (ex_pos n y).ne' (by linarith),Finset.sum_range_succ]
    have b := log_near (abs_psi n y)
    push_cast
    rw [abs_le] at *
    constructor <;> linarith [ih.1,ih.2,b.1,b.2]

lemma Rb.psi {θ : ℝ} (h0 : 0 < θ) (h : Rb θ) : ∃ K : ℝ, 0 < K ∧ ∀ n y, |psi n y| ≤ K*θ^n := by
  obtain ⟨c,h⟩ := h
  have c0 : 0 ≤ c := by
    have := (abs_nonneg _).trans (h 0 fun _ => true); simpa using this
  refine ⟨c/θ+1,by positivity,fun n y => ?_⟩
  have p : 0 ≤ c/θ := by positivity
  cases n with
  | zero => have := abs_psi 0 y; rw [pow_zero]; linarith
  | succ n =>
    rw [← abs_rr]
    have : (c/θ+1)*θ^(n+1) = c*θ^n+θ^(n+1) := by rw [pow_succ]; field_simp
    have := h n y
    have := pow_pos h0 (n+1)
    linarith

/-- (BR) from (b). -/
lemma Rb.len {θ K : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hK : 0 < K) (h : ∀ n y, |Cut.psi n y| ≤ K*θ^n) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ n y, Real.exp (-s)*(3/2)^n ≤ (ex n y).length ∧
      ((ex n y).length : ℝ) ≤ Real.exp s*(3/2)^n := by
  refine ⟨1/2*(K*(1-θ)⁻¹),by have := sub_pos.2 h1; positivity,fun n y => ?_⟩
  have a : ∑ i ∈ Finset.range n, |Cut.psi i y| ≤ K*(1-θ)⁻¹ := by
    refine (Finset.sum_le_sum fun i _ => h i y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv h0.le h1) hK.le
  have b := abs_le.1 ((log_len n y).trans (mul_le_mul_of_nonneg_left a (by norm_num)))
  have e : ((3 : ℝ)/2)^n = Real.exp (n*Real.log (3/2)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [e,← Real.exp_add,← Real.exp_add,← Real.exp_log (ex_pos n y)]
  constructor <;> refine Real.exp_le_exp.2 ?_ <;> linarith [b.1,b.2]
where
  geom_sum_le_inv {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {n : ℕ} :
      ∑ i ∈ Finset.range n, θ^i ≤ (1-θ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun i _ => pow_nonneg h0 i

section parts
variable {M ρ : ℝ}

lemma d_pre (h1 : 1 < ρ) (hM : 1 ≤ M) (h : ∀ n c y, |(d (Ex n [c] y) : ℝ)| ≤ M*ρ^n) (n : ℕ) :
    ∀ c y u, u <+: Ex n [c] y → |(d u : ℝ)| ≤ (M/(ρ-1)+M)*ρ^n := by
  have p : 0 < ρ-1 := by linarith
  have q : 0 ≤ M/(ρ-1) := by positivity
  induction n with
  | zero =>
    intro c y u hu
    have a := DZ.Ray.abs_dR u
    have b : (u.length : ℝ) ≤ 1 := by exact_mod_cast hu.length_le
    rw [pow_zero]; linarith
  | succ n ih =>
    intro c y u hu
    have pn : 0 < ρ^n := by positivity
    have key : (M/(ρ-1)+M)*ρ^(n+1) = M*ρ^n+(M/(ρ-1)+M)*ρ^n+M*(ρ-1)*ρ^n := by
      rw [pow_succ]; field_simp; ring
    have r : 0 ≤ M*(ρ-1)*ρ^n := by positivity
    have r' : 0 ≤ M*ρ^n := by positivity
    rw [key]
    cases c
    · have := ih _ _ u hu; linarith
    · change u <+: Ex n ([y 0]++[y 0]) _ at hu
      rw [Ex_append] at hu
      obtain hu | ⟨q,rfl,hq⟩ := pre_app hu
      · have := ih _ _ u hu; linarith
      · have a := ih _ _ q hq
        have b := h n (y 0) fun i => y (i+1)
        rw [d_append]; push_cast
        have := abs_add_le (d (Ex n [y 0] fun i => y (i+1)) : ℝ) (d q)
        linarith

lemma d_inf (h1 : 1 < ρ) (hM : 1 ≤ M) (h : ∀ n c y, |(d (Ex n [c] y) : ℝ)| ≤ M*ρ^n) {n : ℕ}
    {c : Bool} {y : Ray} {u : List Bool} (hu : u <:+: Ex n [c] y) :
    |(d u : ℝ)| ≤ 2*((M/(ρ-1)+M)*ρ^n) := by
  obtain ⟨A,B,e⟩ := hu
  have a := d_pre h1 hM h n c y (A++u) ⟨B,e⟩
  have b := d_pre h1 hM h n c y A ⟨u++B,by rw [← append_assoc]; exact e⟩
  rw [d_append] at a; push_cast at a
  have := abs_sub ((d A : ℝ)+d u) (d A)
  rw [add_sub_cancel_left] at this
  linarith

lemma d_ones (h : ∀ n c y, |(d (Ex n [c] y) : ℝ)| ≤ M*ρ^n) (n : ℕ) (v : List Bool) :
    ∀ y, |(d (Ex n v y) : ℝ)| ≤ v.length*(M*ρ^n) := by
  induction v with
  | nil => intro y; rw [Ex_nil]; simp [d]
  | cons c v ih =>
    intro y
    rw [show c::v = [c]++v from rfl,Ex_append,d_append,length_append]
    have a := h n c y
    have b := ih (cr [c] y)
    have := abs_add_le (d (Ex n [c] y) : ℝ) (d (Ex n v (cr [c] y)))
    push_cast; simp only [length_singleton,Nat.cast_one]; linarith

end parts

/-- Step 3: (b) with θ gives (c) with γ = 1+log θ/log(3/2). -/
theorem b_c {θ : ℝ} (h0 : 2/3 < θ) (h1 : θ < 1) (h : Rb θ) : Rc (1+Real.log θ/Real.log (3/2)) := by
  have p : 0 < θ := by linarith
  obtain ⟨K,hK,hp⟩ := h.psi p
  obtain ⟨s,hs,hl⟩ := Rb.len p h1 hK hp
  set ρ : ℝ := θ*(3/2) with hρ
  have r1 : 1 < ρ := by rw [hρ]; linarith
  set M : ℝ := K*Real.exp s+1 with hM
  have M1 : 1 ≤ M := by rw [hM]; have := Real.exp_pos s; nlinarith
  have one : ∀ n c y, |(d (Ex n [c] y) : ℝ)| ≤ M*ρ^n := by
    intro n
    induction n with
    | zero =>
      intro c y
      have : |(d (Ex 0 [c] y) : ℝ)| ≤ 1 := by
        have := DZ.Ray.abs_dR (Ex 0 [c] y); simpa [Ex] using this
      rw [pow_zero]; linarith
    | succ n ih =>
      intro c y
      cases c
      · refine (ih (y 0) fun i => y (i+1)).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1.le n.le_succ) (by linarith)
      · have a := d_ex (n+1) y
        unfold ex at a
        rw [a,abs_mul,Nat.abs_cast]
        calc _ ≤ (K*θ^(n+1))*(Real.exp s*(3/2)^(n+1)) :=
              mul_le_mul (hp _ _) (hl (n+1) y).2 (Nat.cast_nonneg _) (by positivity)
          _ = K*Real.exp s*ρ^(n+1) := by rw [hρ,mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (by positivity)
  set N : ℝ := M/(ρ-1)+M with hN
  have N1 : M ≤ N := by have : 0 < ρ-1 := by linarith
                        have : 0 ≤ M/(ρ-1) := by positivity
                        linarith
  set γ : ℝ := 1+Real.log θ/Real.log (3/2) with hγ
  have l0 : 0 < Real.log (3/2 : ℝ) := Real.log_pos (by norm_num)
  have g0 : (3/2 : ℝ)^γ = ρ := by
    rw [Real.rpow_def_of_pos (by norm_num),hγ,show Real.log (3/2)*(1+Real.log θ/Real.log (3/2)) =
      Real.log θ+Real.log (3/2) by field_simp; ring,Real.exp_add,Real.exp_log p,
      Real.exp_log (by norm_num)]
  have γ0 : 0 < γ := by
    by_contra! g
    have := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 3/2) g
    rw [g0] at this; linarith
  refine ⟨6*N*ρ*(Real.exp s)^γ,fun u hu => ?_⟩
  rcases eq_or_ne u [] with rfl | ne
  · simp only [d,count_nil,length_nil]; norm_num
    exact mul_nonneg (by have : 0 ≤ N := by linarith
                         positivity) (Real.rpow_nonneg le_rfl _)
  have u1 : (1 : ℝ) ≤ u.length := by exact_mod_cast length_pos_iff.2 ne
  -- the level J
  have ex : ∃ J : ℕ, (u.length : ℝ) < Real.exp (-s)*(3/2)^J := by
    obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (u.length*Real.exp s) (by norm_num : (1 : ℝ) < 3/2)
    refine ⟨J,?_⟩
    rw [Real.exp_neg,inv_mul_eq_div,lt_div_iff₀ (Real.exp_pos s)]; exact hJ
  classical
  have h3 := Nat.find_spec ex
  have h4 : ∀ j < Nat.find ex, _ := fun j hj => Nat.find_min ex hj
  set J := Nat.find ex
  have J1 : J ≠ 0 := by
    intro e
    rw [e,pow_zero,mul_one] at h3
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs)
    linarith
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero J1
  have h5 := not_lt.1 (h4 j (by omega))
  have key : |(d u : ℝ)| ≤ 6*N*ρ^J := by
    have pJ : 0 < ρ^J := by positivity
    obtain ⟨n,c,y,hi⟩ := tile hu
    by_cases c1 : n ≤ J
    · have a := d_inf r1 M1 one hi
      have b := pow_le_pow_right₀ r1.le c1
      have := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ N)
      have : 0 ≤ N*ρ^J := by have : 0 ≤ N := by linarith
                             positivity
      linarith
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt (not_le.1 c1))
    rw [Ex_add] at hi
    have NJ : M*ρ^J ≤ N*ρ^J := mul_le_mul_of_nonneg_right N1 pJ.le
    have M0 : 0 ≤ M*ρ^J := by positivity
    obtain ⟨a,z,h6⟩ | ⟨v1,mid,v2,A,B,a,b,z,z',e1,e2,hA,hB⟩ := cover J _ u _ hi
    · have := d_inf r1 M1 one h6; linarith
    · have a1 := d_inf r1 M1 one hA.isInfix
      have a2 := d_pre r1 M1 one J b z' B hB
      have a3 := d_ones one J mid (cr v1 (sh m y))
      have sm : DB.Smooth mid :=
        DB.smooth_infix ⟨v1,v2,e1.symm⟩ (smooth_Ex (smooth_one c) m y)
      have nt : true ∉ mid := by
        intro t
        obtain ⟨p,q,rfl⟩ := append_of_mem t
        have l1 := (hl J (cr p (cr v1 (sh m y)))).1
        have l2 : (Cut.ex J (cr p (cr v1 (sh m y)))).length ≤ u.length := by
          rw [e2,show p++true::q = p++([true]++q) from rfl,Ex_append,Ex_append]
          simp only [length_append]; unfold Cut.ex; omega
        have l3 : ((Cut.ex J (cr p (cr v1 (sh m y)))).length : ℝ) ≤ u.length := by exact_mod_cast l2
        linarith
      have a4 : (mid.length : ℝ) ≤ 2 := by exact_mod_cast ones sm nt
      have a5 := mul_le_mul_of_nonneg_right a4 M0
      rw [e2,d_append,d_append]; push_cast
      have := abs_add_three (d A : ℝ) (d (Ex J mid (cr v1 (sh m y)))) (d B)
      linarith
  refine key.trans ?_
  have N0 : 0 ≤ N := by linarith
  have a : ((3/2 : ℝ)^j) ≤ Real.exp s*u.length := by
    rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos s)] at h5; linarith
  have b : ρ^j ≤ (Real.exp s)^γ*(u.length : ℝ)^γ := by
    rw [← Real.mul_rpow (Real.exp_pos s).le (by linarith),← g0,← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num),mul_comm γ,Real.rpow_mul (by norm_num),Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) a γ0.le
  calc 6*N*ρ^J = 6*N*ρ*ρ^j := by rw [hj,pow_succ]; ring
    _ ≤ 6*N*ρ*((Real.exp s)^γ*(u.length : ℝ)^γ) := by gcongr
    _ = _ := by ring

/-- (b) implies (a), with the same rate. -/
theorem b_a {θ : ℝ} (h : Rb θ) : Ra θ := by
  obtain ⟨c,h⟩ := h
  refine ⟨2*c,fun m => ciSup_le fun w => ?_⟩
  have := abs_add_le (rr m w) (rr m (C w))
  linarith [h m w,h m (C w)]

lemma sub_exp {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (n : ℝ)*2^(√(n : ℝ))*t^n ≤ K := by
  set e : ℝ := -Real.log t/2 with he
  have e0 : 0 < e := by have := Real.log_neg h0 h1; rw [he]; linarith
  set l : ℝ := Real.log 2
  have s0 := Real.exp_pos (-e)
  have s1 : Real.exp (-e) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 e0)
  obtain ⟨B,hB⟩ := (tendsto_self_mul_const_pow_of_lt_one s0.le s1).bddAbove_range
  refine ⟨Real.exp (l^2/(4*e))*(|B|+1),by positivity,fun n => ?_⟩
  have a : (n : ℝ)*(Real.exp (-e))^n ≤ |B|+1 := by
    have : (n : ℝ)*(Real.exp (-e))^n ≤ B := hB ⟨n,rfl⟩
    linarith [le_abs_self B]
  have q := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have b : (2 : ℝ)^(√(n : ℝ))*t^n ≤ Real.exp (l^2/(4*e))*(Real.exp (-e))^n := by
    rw [Real.rpow_def_of_pos two_pos,← Real.exp_nat_mul,← Real.exp_add]
    have : t^n = Real.exp (n*Real.log t) := by rw [Real.exp_nat_mul,Real.exp_log h0]
    rw [this,← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have k : l*√(n : ℝ) ≤ e*n+l^2/(4*e) := by
      have : 0 ≤ (2*e*√(n : ℝ)-l)^2/(4*e) := by positivity
      have i : (2*e*√(n : ℝ)-l)^2/(4*e) = e*(√(n : ℝ))^2+l^2/(4*e)-l*√(n : ℝ) := by
        field_simp; ring
      rw [i,q] at this; linarith
    have : Real.log t = -(2*e) := by rw [he]; ring
    rw [this]; linarith
  calc _ = n*(2^(√(n : ℝ))*t^n) := by ring
    _ ≤ n*(Real.exp (l^2/(4*e))*(Real.exp (-e))^n) := by gcongr
    _ = Real.exp (l^2/(4*e))*(n*(Real.exp (-e))^n) := by ring
    _ ≤ _ := by gcongr

/-- Step 1: (a) with θ gives (b) with every larger rate. -/
theorem a_b {θ θ' : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (h : Ra θ) (h' : θ < θ') : Rb θ' := by
  obtain ⟨c,h⟩ := h
  obtain ⟨B,hB,b⟩ := nine_two'
  have p' : 0 < θ' := h0.trans h'
  obtain ⟨K,hK,k⟩ := sub_exp (div_pos h0 p') ((div_lt_one p').2 h')
  have c0 : 0 ≤ c := by have := (ee_nonneg 0).trans (h 0); simpa using this
  refine ⟨B*(12*c/θ)*K*θ',fun m w => (b m w).trans ?_⟩
  have pm : 0 < θ^m := by positivity
  have e : 5*ee m+5*ee (m+1)+2*ee (m+2) ≤ 12*c*θ^m := by
    have a1 : ee (m+1) ≤ c*θ^m := (h _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1.le (by omega)) c0)
    have a2 : ee (m+2) ≤ c*θ^m := (h _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1.le (by omega)) c0)
    have := h m
    linarith
  have k' := k (m+1)
  rw [div_pow,mul_div_assoc',div_le_iff₀ (by positivity)] at k'
  calc _ ≤ B*(m+1 : ℕ)*2^(√((m+1 : ℕ) : ℝ))*(12*c*θ^m) := by gcongr
    _ = B*(12*c/θ)*((m+1 : ℕ)*2^(√((m+1 : ℕ) : ℝ))*θ^(m+1)) := by
      rw [pow_succ]; field_simp
    _ ≤ B*(12*c/θ)*(K*θ'^(m+1)) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- Step 5: (c) implies (b). -/
theorem c_b {γ : ℝ} (h1 : γ < 1) (h : Rc γ) : ∃ θ, 0 < θ ∧ θ < 1 ∧ Rb θ := by
  obtain ⟨c,h⟩ := h
  have c0 : 0 ≤ c := by
    have := (abs_nonneg _).trans (h [true] (smooth_one _)); simpa using this
  obtain ⟨a,ha,l⟩ := DZ.Ray.lm_geo
  set t : ℝ := (71/50 : ℝ)^(γ-1) with ht
  have t0 : 0 < t := by positivity
  have t1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨t,t0,t1,c*a^(γ-1)*t,fun m w => ?_⟩
  rw [abs_rr]
  have p := ex_pos (m+1) w
  have a1 := h (ex (m+1) w) (smooth_Ex (smooth_one _) _ _)
  have a2 : a*(71/50)^(m+1) ≤ (ex (m+1) w).length := by
    obtain ⟨ts,e1,e2⟩ := ex_Wf (m+1) [true] w
    have := DZ.Ray.lm_le ts
    rw [e1] at this
    refine (l (m+1)).trans ?_
    rw [show ex (m+1) w = Wf [true] ts from e2]; exact_mod_cast this
  rw [psi,abs_div,abs_of_pos p,div_le_iff₀ p]
  calc _ ≤ c*((ex (m+1) w).length : ℝ)^γ := a1
    _ = c*((ex (m+1) w).length : ℝ)^(γ-1)*(ex (m+1) w).length := by
      rw [mul_assoc,← Real.rpow_add_one p.ne']; ring_nf
    _ ≤ c*(a*(71/50)^(m+1))^(γ-1)*(ex (m+1) w).length := by
      have := Real.rpow_le_rpow_of_nonpos (by positivity) a2 (by linarith : γ-1 ≤ 0)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this c0) p.le
    _ = c*a^(γ-1)*t*t^m*(ex (m+1) w).length := by
      rw [Real.mul_rpow ha.le (by positivity),← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
        mul_comm ((m+1 : ℕ) : ℝ),Real.rpow_mul (by norm_num),Real.rpow_natCast,pow_succ]; ring

/-- **Theorem 9**: the three statements are equivalent. -/
theorem theorem_nine : ((∃ θ, 0 < θ ∧ θ < 1 ∧ Ra θ) ↔ ∃ θ, 0 < θ ∧ θ < 1 ∧ Rb θ) ∧
    ((∃ θ, 0 < θ ∧ θ < 1 ∧ Rb θ) ↔ ∃ γ < 1, Rc γ) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨θ,h0,h1,h⟩
    exact ⟨(θ+1)/2,by linarith,by linarith,a_b h0 h1 h (by linarith)⟩
  · rintro ⟨θ,h0,h1,h⟩; exact ⟨θ,h0,h1,b_a h⟩
  · rintro ⟨θ,h0,h1,c,h⟩
    have m1 : max θ (3/4) < 1 := max_lt h1 (by norm_num)
    have m0 : (3/4 : ℝ) ≤ max θ (3/4) := le_max_right _ _
    refine ⟨_,?_,b_c (θ := max θ (3/4)) (by linarith) m1 ⟨c,fun m w => (h m w).trans ?_⟩⟩
    · have := div_neg_of_neg_of_pos (Real.log_neg (by linarith) m1)
        (Real.log_pos (by norm_num : (1 : ℝ) < 3/2))
      linarith
    · have c0 : 0 ≤ c := by have := (abs_nonneg _).trans (h 0 fun _ => true); simpa using this
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le (le_max_left _ _) m) c0
  · rintro ⟨γ,h1,h⟩; exact c_b h1 h

/-- The range of γ. -/
theorem range_nine {θ γ : ℝ} (h0 : 2/3 ≤ θ) (h1 : θ < 1) (h : Ra θ)
    (hγ : 1+Real.log θ/Real.log (3/2) < γ) : Rc γ := by
  have l0 : 0 < Real.log (3/2 : ℝ) := Real.log_pos (by norm_num)
  have p : 0 < θ := by linarith
  -- a rate θ' between
  obtain ⟨θ',t1,t2,t3⟩ : ∃ θ', θ < θ' ∧ θ' < 1 ∧ 1+Real.log θ'/Real.log (3/2) ≤ γ := by
    have a : θ < Real.exp ((γ-1)*Real.log (3/2)) := by
      rw [← Real.log_lt_iff_lt_exp p,← div_lt_iff₀ l0]; linarith
    obtain ⟨t,h2,h3⟩ := exists_between (lt_min a h1)
    refine ⟨t,h2,h3.trans_le (min_le_right _ _),?_⟩
    have := (Real.log_lt_iff_lt_exp (p.trans h2)).2 (h3.trans_le (min_le_left _ _))
    rw [← div_lt_iff₀ l0] at this; linarith
  obtain ⟨c,hc⟩ := b_c (h0.trans_lt t1) t2 (a_b p h1 h t1)
  have c0 : 0 ≤ c := by
    have := (abs_nonneg _).trans (hc [true] (smooth_one _)); simpa using this
  refine ⟨c,fun u hu => ?_⟩
  rcases eq_or_ne u [] with rfl | ne
  · simp only [d,count_nil,length_nil]; norm_num
    exact mul_nonneg c0 (Real.rpow_nonneg le_rfl _)
  · refine (hc u hu).trans (mul_le_mul_of_nonneg_left ?_ c0)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast length_pos_iff.2 ne) t3

/-- The first N letters of K. -/
theorem K_nine {γ : ℝ} (h : Rc γ) :
    ∃ c : ℝ, ∀ N : ℕ, |((pre N).count true : ℝ)-N/2| ≤ c*(N : ℝ)^γ := by
  obtain ⟨c,h⟩ := h
  refine ⟨c/2,fun N => ?_⟩
  have a := h (pre N) (DB.smooth_pre N)
  have b := DZ.count_add (pre N)
  have l : (pre N).length = N := length_pre N
  rw [l] at a b
  have e : (d (pre N) : ℝ) = 2*((pre N).count true-N/2) := by
    have : d (pre N) = 2*((pre N).count true : ℤ)-N := by unfold d; omega
    rw [this]; push_cast; ring
  rw [e,abs_mul,abs_two] at a
  linarith

end Kol.Lc.Cut
#print axioms Kol.Lc.Cut.theorem_nine
#print axioms Kol.Lc.Cut.range_nine
#print axioms Kol.Lc.Cut.K_nine
