import CrCount
import CrForm

/-! critical-order, Theorem 5 (upper limit) and the order of p(n) in terms of the moment m. -/
namespace Kol.Cr
open Kol.Dk hiding Y
open Kol.CX Filter Topology Finset
variable {t w u : List Bool} {k n f g j : ℕ} {N : ℝ} {F G : ℕ → List Bool → ℝ}

/-- ρ = 1 + D. -/
noncomputable def rh : ℝ := 1+DD
lemma rh_pos : 0 < rh := by have := DD_pos; unfold rh; linarith
lemma rh_eq : rh = Real.log 3/Real.log (3/2) := by
  have L0 : Real.log (3/2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have : Real.log 3 = Real.log (3/2)+Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  unfold rh DD; rw [this]; field_simp
lemma q_rh : (3/2:ℝ)^rh = 3 := by
  rw [rh,Real.rpow_add (by norm_num),q_DD,Real.rpow_one]; norm_num
lemma q_rh_pow (H : ℕ) : (((3:ℝ)/2)^H)^rh = 3^H := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),
    q_rh,Real.rpow_natCast]

/-- s = 4 log 2/(3 log 3). -/
noncomputable def ss : ℝ := 4*Real.log 2/(3*Real.log 3)
/-- C₀. -/
noncomputable def C0 : ℝ := 2/rh*4^(-DD)*ss^DD

lemma C0_eq : C0 = (2*rh/DD-2)/(2*rh/DD)^rh := by
  have d := DD_pos
  have r := rh_pos
  have a2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have L0 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have e : ss = 4*DD/(3*rh) := by rw [ss,rh_eq,DD]; field_simp
  have c : 0 < 2*rh/DD := by positivity
  have e2 : (4:ℝ)^(-DD)*ss^DD = 1/2*(2*rh/DD)^(-DD) := by
    have h2 : (1/2:ℝ) = ((3/2:ℝ))^(-DD) := by rw [Real.rpow_neg (by norm_num),q_DD]; norm_num
    rw [h2,← Real.mul_rpow (by norm_num) c.le,e,Real.rpow_neg (by norm_num),
      Real.rpow_neg (by positivity),← Real.inv_rpow (by norm_num),← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; field_simp
  rw [C0,mul_assoc,e2]
  nth_rw 5 [rh]
  rw [Real.rpow_add c,Real.rpow_one,Real.rpow_neg c.le]
  have := (Real.rpow_pos_of_pos c DD).ne'
  have e3 : 2*rh/DD-2 = 2/DD := by unfold rh; field_simp; ring
  rw [e3]; field_simp

lemma C0_pos : 0 < C0 := by
  have := rh_pos
  have a2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have : 0 < ss := by unfold ss; positivity
  unfold C0; positivity

/-- The lengths n = ⌊cq^H⌋ − 3 of the proof, c = 2ρ/D. -/
noncomputable def nh (H : ℕ) : ℕ := ⌊2*rh/DD*(3/2)^H⌋₊-3

/-- **Theorem 5**, the upper limit: p(n)/n^ρ comes above every number below C₀ infinitely often. -/
theorem five_b {c : ℝ} (hc : c < C0) : ∃ᶠ n : ℕ in atTop, c < ps n/(n:ℝ)^rh := by
  have d := DD_pos
  have r := rh_pos
  set A := 2*rh/DD with hA
  have A2 : 2 < A := by rw [hA,lt_div_iff₀ d]; unfold rh; linarith
  have A0 : 0 < A := by linarith
  have big : Tendsto (fun H : ℕ => A*(3/2:ℝ)^H) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop A0
  have T : Tendsto nh atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [big.eventually_ge_atTop ((b:ℝ)+3)] with H h
    have : b+3 ≤ ⌊A*(3/2:ℝ)^H⌋₊ := Nat.le_floor (by push_cast; exact h)
    unfold nh; rw [← hA]; omega
  have lim : Tendsto (fun H : ℕ => (A-2)/A^rh-(2/3:ℝ)^H*(1/A^rh)) atTop (𝓝 (C0-0*(1/A^rh))) := by
    rw [C0_eq]
    exact tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _)
  rw [zero_mul,sub_zero] at lim
  refine T.frequently (Eventually.frequently ?_)
  filter_upwards [lim.eventually_const_lt hc,big.eventually_ge_atTop 5] with H h1 h2
  refine h1.trans_le ?_
  have q : (0:ℝ) < (3/2)^H := by positivity
  have f5 : 5 ≤ ⌊A*(3/2:ℝ)^H⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  have e : ((nh H:ℕ):ℝ) = (⌊A*(3/2:ℝ)^H⌋₊:ℝ)-3 := by
    unfold nh; rw [← hA,Nat.cast_sub (by omega)]; norm_num
  have u := Nat.floor_le (show 0 ≤ A*(3/2:ℝ)^H by positivity)
  have l := Nat.lt_floor_add_one (A*(3/2:ℝ)^H)
  have n0 : (0:ℝ) < nh H := by
    rw [e]; have : (5:ℝ) ≤ ⌊A*(3/2:ℝ)^H⌋₊ := by exact_mod_cast f5
    linarith
  have P := five_a (nh H) H
  have Q : ((nh H:ℕ):ℝ)^rh ≤ A^rh*3^H := by
    rw [← q_rh_pow,← Real.mul_rpow A0.le q.le]
    exact Real.rpow_le_rpow n0.le (by linarith) r.le
  have three : (2:ℝ)^H*(3/2)^H = 3^H := by rw [← mul_pow]; norm_num
  have R : 3^H*(A-2)-2^H ≤ (ps (nh H):ℝ) := by
    have : (2:ℝ)^H*(A*(3/2)^H-1) ≤ 2^H*(nh H+3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [← three]; rw [← three] at P; linarith
  have Ar := Real.rpow_pos_of_pos A0 rh
  have nr := Real.rpow_pos_of_pos n0 rh
  rw [le_div_iff₀ nr]
  by_cases s : 0 ≤ (A-2)/A^rh-(2/3:ℝ)^H*(1/A^rh)
  · refine (mul_le_mul_of_nonneg_left Q s).trans (le_trans (le_of_eq ?_) R)
    have : (2/3:ℝ)^H*3^H = 2^H := by rw [← mul_pow]; norm_num
    field_simp; rw [← this]; ring
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.1 s).le nr.le).trans (Nat.cast_nonneg _)

/-- **Theorem 5**: limsup p(n)/n^ρ ≥ C₀. -/
theorem five_limsup : (C0:EReal) ≤ limsup (fun n : ℕ => ((ps n/(n:ℝ)^rh:ℝ):EReal)) atTop := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨d,h1,h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  refine h1.trans_le (le_limsup_of_frequently_le ?_)
  exact (five_b (EReal.coe_lt_coe_iff.1 h2)).mono fun n h => (EReal.coe_lt_coe_iff.2 h).le

/-! ### The order of p(n) -/

/-- E X_k^(−D) over the chain. -/
lemma EX_Ew (k : ℕ) : EX k = 4^DD*(2^k*Ew Pd k (fun u => yy u^(-DD)) []) := by
  rw [EX_eq,Wt,← layer_Ew]
  simp only [Y_yy]

lemma St_mono' (h : ∀ j w, yy w < N → F j w ≤ G j w) :
    ∀ (f j : ℕ) (w : List Bool), yy w < N → St (Up N) F f j w ≤ St (Up N) G f j w
  | 0,j,w,b => h j w b
  | f+1,j,w,b => by
    by_cases c : Up N w
    · rw [St_stop c,St_stop c]; exact h j w b
    · rw [St_go c,St_go c]
      have s (e : Bool) := St_mono' h f (j+1) (Pd e w) (by rw [yy_Pd]; exact not_le.1 c)
      linarith [s true,s false]

lemma low_big : ∀ (k : ℕ) (v : List Bool), N ≤ yy v → Ew Pd k (fun u => max (N-yy u) 0) v = 0
  | 0,_,h => max_eq_right (by linarith)
  | k+1,v,h => by
    have g (e : Bool) := low_big k (Pd e v) (by rw [yy_Pd]; linarith [zz_ge v])
    rw [Ew,g,g]; norm_num

/-- Partial sums of (6.1) are at most N times the number of stopped words. -/
lemma part (hN : 0 ≤ N) : ∀ (f j : ℕ) (w : List Bool), yy w < N →
    2^j*∑ k ∈ range f, (2:ℝ)^k*Ew Pd k (fun u => max (N-yy u) 0) w ≤
      N*(St (Up N) (fun j _ => (2:ℝ)^(j+1)) f j w-2^j)
  | 0,j,w,_ => by
    simp only [range_zero,sum_empty,mul_zero,St]
    exact mul_nonneg hN (by rw [pow_succ]; linarith [show (0:ℝ) < 2^j by positivity])
  | f+1,j,w,b => by
    have y := yy_pos w
    have j0 : (0:ℝ) < 2^j := by positivity
    rw [sum_range_succ']
    have v : (2:ℝ)^0*Ew Pd 0 (fun u => max (N-yy u) 0) w = N-yy w := by
      rw [pow_zero,one_mul]; exact max_eq_left (by linarith)
    rw [v]
    by_cases c : Up N w
    · rw [St_stop c,sum_eq_zero fun k _ => ?_]
      · rw [pow_succ]; nlinarith
      · have z (e : Bool) := low_big (N := N) k (Pd e w) (by rw [yy_Pd]; exact c)
        rw [Ew,z,z,add_zero,zero_div,mul_zero]
    · rw [St_go c]
      have s (e : Bool) := part hN f (j+1) (Pd e w) (by rw [yy_Pd]; exact not_le.1 c)
      have r : ∑ k ∈ range f, (2:ℝ)^(k+1)*Ew Pd (k+1) (fun u => max (N-yy u) 0) w =
          ∑ k ∈ range f, (2:ℝ)^k*Ew Pd k (fun u => max (N-yy u) 0) (Pd true w)+
          ∑ k ∈ range f, (2:ℝ)^k*Ew Pd k (fun u => max (N-yy u) 0) (Pd false w) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ => by rw [Ew,pow_succ]; ring
      have a := s true; have a' := s false
      rw [pow_succ _ j] at a a'
      rw [r]; nlinarith

lemma pow_sub (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2*(((x+y)/3)^(-DD)) ≤ 2*(x^(-DD)+y^(-DD)) := by
  have h := CX.convex_sum (univ : Finset Bool) ⟨true,mem_univ _⟩ (fun b => if b then x else y)
    (fun b _ => by cases b <;> simp [hx,hy]) DD_pos.le
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,card_univ,Fintype.card_bool] at h
  have e : ((x+y)/3)^(-DD) = (x+y)^(-DD)*3^DD := by
    rw [Real.div_rpow (by positivity) (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3) DD]
    field_simp
  have two : ((2:ℕ):ℝ)^(-DD-1)*3^DD = 1 := by
    have : (3:ℝ)^DD = 2^DD*2 := by
      nth_rw 1 [show (3:ℝ) = 2*(3/2) by norm_num]
      rw [Real.mul_rpow (by norm_num) (by norm_num),q_DD]
    push_cast
    rw [this,show -DD-1 = -(DD+1) by ring,Real.rpow_neg (by norm_num),
      Real.rpow_add (by norm_num),Real.rpow_one]
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 3^DD by positivity)
  rw [mul_right_comm,two,one_mul] at this
  linarith

/-- 2^j Y^(−D) is a submartingale. -/
lemma D_sub (j : ℕ) (w : List Bool) : 2*((2:ℝ)^(j+1)*zz w^(-DD)) ≤
    2^(j+1+1)*zz (Pd true w)^(-DD)+2^(j+1+1)*zz (Pd false w)^(-DD) := by
  have h := pow_sub _ _ (zz_pos (Pd true w)) (zz_pos (Pd false w))
  rw [zz_mean,mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)] at h
  have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^(j+1) by positivity)
  rw [pow_succ _ (j+1)]; linarith

/-- A bounded moment gives p(n) = O(n^ρ). -/
theorem order_upper {C : ℝ} (hC : ∀ k, EX k ≤ C) {n : ℕ} (hn : 2 ≤ n) :
    (ps n:ℝ)-(1+n) ≤ ((n:ℝ)+3)*((2*((n:ℝ)+3))^DD*(4^(-DD)*C)) := by
  set N : ℝ := (n:ℝ)+3
  have N5 : 5 ≤ N := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                        linarith
  have b : yy [] < N := by norm_num [yy]; linarith
  refine le_of_tendsto' (formula_61 n).tendsto_sum_nat fun f => ?_
  have h := part (N := N) (by linarith) f 0 [] b
  rw [pow_zero,one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  refine (sub_le_self _ zero_le_one).trans ?_
  have a := St_mono' (N := N) (F := fun j _ => (2:ℝ)^(j+1))
    (G := fun j w => (2*N)^DD*(2^(j+1)*zz w^(-DD))+0*0) (fun j w y => by
      have z := zz_lt w
      have : 1 ≤ (2*N)^DD*zz w^(-DD) := by
        rw [Real.rpow_neg (zz_pos w).le,← div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos (zz_pos w) _)]
        exact Real.rpow_le_rpow (zz_pos w).le (by linarith) DD_pos.le
      nlinarith [show (0:ℝ) < 2^(j+1) by positivity]) f 0 [] b
  rw [St_lin (F := fun j w => (2:ℝ)^(j+1)*zz w^(-DD)) (G := fun _ _ => 0),zero_mul,add_zero] at a
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have c := St_later (P := Up N) (Q := fun _ => False) (F := fun j w => (2:ℝ)^(j+1)*zz w^(-DD))
    D_sub (fun _ h => h.elim) (le_refl f) 0 []
  rw [St_never,zero_add,Ew_mul] at c
  refine c.trans ?_
  have x := hC (f+1)
  rw [EX_Ew,Ew_snoc] at x
  simp only [yy_Pd,add_self_div_two] at x
  rw [Real.rpow_neg (by norm_num),← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith

lemma EX_nonneg (k : ℕ) : 0 ≤ EX k := by
  rw [EX_Ew]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (Ew_nonneg (fun u => Real.rpow_nonneg (yy_pos u).le _) _ _))

/-- A bounded moment gives p(n) = Θ(n^ρ): the upper half as a plain power. -/
theorem order_upper' {C : ℝ} (hC : ∀ k, EX k ≤ C) : ∃ B : ℝ, ∀ n : ℕ, 2 ≤ n →
    (ps n:ℝ) ≤ B*(n:ℝ)^rh := by
  have C0 : 0 ≤ C := (EX_nonneg 0).trans (hC 0)
  refine ⟨2+3*(6^DD*(4^(-DD)*C)),fun n hn => ?_⟩
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h := order_upper hC hn
  have e : (n:ℝ)^rh = n*(n:ℝ)^DD := by rw [rh,Real.rpow_add (by linarith),Real.rpow_one]
  have o : 1 ≤ (n:ℝ)^DD := Real.one_le_rpow (by linarith) DD_pos.le
  have p : (2*((n:ℝ)+3))^DD ≤ 6^DD*(n:ℝ)^DD := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) DD_pos.le
  have q : (0:ℝ) ≤ 4^(-DD)*C := mul_nonneg (by positivity) C0
  have a : ((n:ℝ)+3)*((2*((n:ℝ)+3))^DD*(4^(-DD)*C)) ≤ (3*n)*((6^DD*(n:ℝ)^DD)*(4^(-DD)*C)) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right p q)
      (mul_nonneg (by positivity) q) (by linarith)
  rw [e]; nlinarith

/-- p(n)/n^ρ is eventually at least a fixed multiple of each moment E X_k^(−D). -/
theorem order_lower (k : ℕ) : ∀ᶠ n : ℕ in atTop, EX k/(3*15^DD) ≤ ps n/(n:ℝ)^rh := by
  obtain ⟨b,hb⟩ := exists_nat_gt (4*(5/3:ℝ)^k)
  filter_upwards [eventually_ge_atTop (2*b+2)] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have d := DD_pos
  have h := lemma_six_two_words (n := n/2) (k := k) (hb.trans_le (by
    have : (b:ℝ) ≤ (n/2:ℕ) := by exact_mod_cast (by omega : b ≤ n/2)
    linarith))
  have h3 : (n:ℝ)/3 ≤ (n/2:ℕ) := by
    have : (n:ℝ) ≤ 3*(n/2:ℕ) := by exact_mod_cast (by omega : n ≤ 3*(n/2))
    linarith
  have m : (ps (2*(n/2)):ℝ) ≤ ps n := by exact_mod_cast ps_mono (by omega)
  have p : ((n:ℝ)/15)^DD ≤ ((((n/2:ℕ):ℝ)+4)/5)^DD :=
    Real.rpow_le_rpow (by positivity) (by linarith) d.le
  have E := EX_nonneg k
  have a : (n:ℝ)/3*((n/15:ℝ)^DD*EX k) ≤ ps n := le_trans (mul_le_mul h3
    (mul_le_mul_of_nonneg_right p E) (by positivity) (Nat.cast_nonneg _)) (h.trans m)
  rw [Real.div_rpow n0.le (by norm_num)] at a
  rw [le_div_iff₀ (by positivity),rh,Real.rpow_add n0,Real.rpow_one]
  refine le_trans (le_of_eq ?_) a
  field_simp

/-- An unbounded moment gives p(n)/n^ρ → ∞. -/
theorem order_infinite (h : ¬ BddAbove (Set.range EX)) :
    Tendsto (fun n : ℕ => ps n/(n:ℝ)^rh) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := not_bddAbove_iff.1 h (b*(3*15^DD))
  filter_upwards [order_lower k] with n hn
  exact le_trans ((le_div_iff₀ (by positivity)).2 hk.le) hn

/-- p(n) = O(n^ρ) if and only if the moments E X_k^(−D) are bounded; then p(n) = Θ(n^ρ). -/
theorem order_iff : (∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ps n/(n:ℝ)^rh ≤ B) ↔ BddAbove (Set.range EX) := by
  constructor
  · rintro ⟨B,hB⟩
    by_contra h
    obtain ⟨n,a,b⟩ := (hB.and ((order_infinite h).eventually_gt_atTop B)).exists
    linarith
  · rintro ⟨C,hC⟩
    obtain ⟨B,hB⟩ := order_upper' (C := C) fun k => hC ⟨k,rfl⟩
    refine ⟨B,?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact (div_le_iff₀ (by positivity)).2 (hB n hn)

/-- The lower half: p(n) ≥ c n^ρ always, for large n. -/
theorem order_low : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ ps n/(n:ℝ)^rh := by
  refine ⟨EX 0/(3*15^DD),?_,order_lower 0⟩
  have : EX 0 = 1 := by
    rw [EX_Ew,Ew]; norm_num [yy]
    rw [← Real.rpow_add (by norm_num)]; simp
  rw [this]; positivity

end Kol.Cr
