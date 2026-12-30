import WmCnt

/-!
# structure/self-reading-model, 4.2: every cut is captured soon, so the columns have constant tails (Theorem 1 (b))
-/

namespace Kol.Wm
open Finset

variable {D j1 : ℕ} {X : St} {p : Par}

lemma J_add (q i m : ℕ) (h : ∀ r < i, hh p (q+r) ≤ m) : J p (q+i) ≤ J p q+i*m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc,J]
    have := ih fun r hr => h r (by omega)
    have := h i (by omega)
    rw [Nat.succ_mul]; omega

lemma hh_le' (q : ℕ) : hh p q ≤ 32+3*((p.E+1)*Nat.clog 2 (q+2)) := by
  have := clog_mm (p := p) q; unfold hh; omega

/-- The time of capture: 192+18(E+1)⌈log₂(j+7)⌉ steps for a cut of level j. -/
def tc (p : Par) (j : ℕ) : ℕ := 192+18*((p.E+1)*Nat.clog 2 (j+7))

variable (h : Full p X)
include h

/-- (4): a cut of level j is captured after at most `tc p j` steps. -/
theorem Full.capt {j x : ℕ} (h1 : A X.W j ≤ x) (h2 : x < A X.W (j+1)) {i : ℕ} (hi : tc p j ≤ i) :
    Cpt X.B (it X.W i x) := by
  obtain ⟨a1,a2⟩ := rd_spec p j
  set q0 := rd p j with hq
  have q0j : q0 ≤ j := ((J_strict p).le_apply).trans a1
  set r := 3*(q0/3+1) with hr
  have b1 : j < J p r := a2.trans_le ((J_strict p).monotone (by omega))
  have c : J p (r+3) ≤ j+tc p j := by
    refine ((J_strict p).monotone (show r+3 ≤ q0+6 by omega)).trans
      ((J_add q0 6 (32+3*((p.E+1)*Nat.clog 2 (j+7))) fun s hs => ?_).trans ?_)
    · refine (hh_le' _).trans ?_
      have : Nat.clog 2 (q0+s+2) ≤ Nat.clog 2 (j+7) := Nat.clog_mono_right 2 (by omega)
      gcongr
    · unfold tc; omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le b1.le
  have y := it_range h1 h2 u
  rw [← hu] at y
  set ρ := it X.W u x % 3 with hρ
  have ρ3 : ρ < 3 := Nat.mod_lt _ (by norm_num)
  have m1 : J p r < J p (r+ρ+1) := J_strict p (by omega)
  have m2 : J p (r+ρ+1) ≤ J p (r+3) := (J_strict p).monotone (by omega)
  have e3 : 3*((r+ρ)/3) = r := by omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_lt m1
  have cp := ((h.pre (J p r+v+1)).2 (J p r+v) (by omega)).cp (r+ρ) hv.symm (it X.W u x)
    (by rw [e3]; exact y.1) (by rw [e3]; exact y.2) (by omega)
  rw [e3,show J p r+v+1-J p r = v+1 by omega,← it_add] at cp
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show v+1+u ≤ i by omega)
  have z := it_range h1 h2 (v+1+u)
  rw [add_comm (v+1+u) w,it_add]
  exact (h.pre (j+(v+1+u)+w)).cpt_it z.1 z.2 cp w le_rfl

omit h in
lemma it_two (W : ℕ → Bool) (i : ℕ) (x : ℕ) : it W (i+1) x = PW W (it W i x) := it_succ _ _

/-- The parity of a captured cut is kept. -/
lemma Full.cpt_bodd {y : ℕ} (h0 : 256 ≤ y) (c : Cpt X.B y) : (PW X.W y).bodd = y.bodd := by
  have big : ∀ z, z < A X.W (z+1) := fun z => by have := (h.pre 0).1.A_ge (z+1); omega
  rcases c with b | ⟨b,b1,rfl⟩
  · rw [(h.pre y).sum_even b (big y).le,(h.pre y).even b (big y).le]
  · rw [PW_succ,((h.pre b).after b1 (big b)).1,Nat.bodd_add,(h.pre b).sum_even b1 (big b).le,Nat.bodd_add,
      (h.pre b).even b1 (big b).le]
    rfl

/-- The digits of a cut of level j are constant from the digit `tc p j` on. -/
theorem Full.tail {j x : ℕ} (h1 : A X.W j ≤ x) (h2 : x < A X.W (j+1)) {i : ℕ} (hi : tc p j ≤ i) :
    (it X.W i x).bodd = (it X.W (tc p j) x).bodd := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [← ih,← add_assoc,it_two]
    refine h.cpt_bodd ?_ (h.capt h1 h2 (by omega))
    exact ((A_ge _ _).trans h1).trans (le_it _ _)

omit h in
lemma it_01 (hb : Bas X) (i : ℕ) : it X.W i 0 = 0 ∧ it X.W i 1 = 1 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [it_succ,it_succ,ih.1,ih.2]
    refine ⟨PW_zero,?_⟩
    rw [PW_succ,PW_zero,hb.w 0 (by norm_num)]; rfl

omit h in
lemma it_grow (hb : Bas X) {x : ℕ} (hx : 2 ≤ x) (i : ℕ) : x+i ≤ it X.W i x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [it_succ]; have := hb.PW_gt (x := it X.W i x) (by omega); omega

lemma Full.lev' (z : ℕ) (hz : 256 ≤ z) : ∃ j, A X.W j ≤ z ∧ z < A X.W (j+1) := by
  obtain ⟨i,-,b⟩ := find_level (W := X.W) (n := z) hz (by have := (h.pre 0).1.A_ge (z+1); omega)
  exact ⟨i,b⟩

/-- Every column is eventually constant. -/
lemma Full.const (x : ℕ) : ∃ T, ∀ i ≥ T, (it X.W i x).bodd = (it X.W T x).bodd := by
  have hb := (h.pre 0).1
  rcases Nat.lt_or_ge x 2 with c | c
  · refine ⟨0,fun i _ => ?_⟩
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · rw [(it_01 hb i).1]; rfl
    · rw [(it_01 hb i).2]; rfl
  · obtain ⟨w,hw⟩ : ∃ w, w = 256 := ⟨_,rfl⟩
    obtain ⟨j,a,b⟩ := h.lev' (it X.W w x) (by have := it_grow hb c w; omega)
    refine ⟨tc p j+w,fun i hi => ?_⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
    have e : ∀ v, it X.W (v+w) x = it X.W v (it X.W w x) := fun v => it_add _ _ _
    generalize it X.W w x = y at a b e
    generalize ht : tc p j = t
    have e2 : t+w+u = (t+u)+w := by omega
    rw [e2,e,e]
    subst ht
    exact h.tail a b (by omega)

omit h in
lemma clog_le_log {n : ℕ} (hn : 2 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 1+2*Real.log n := by
  have a := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
  have c : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn
  obtain ⟨m,hm⟩ : ∃ m, Nat.clog 2 n = m+1 := ⟨_,(Nat.succ_pred_eq_of_pos c).symm⟩
  rw [hm,Nat.pred_succ] at a
  have : (m:ℝ)*Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast a.le)
  have l2 := Real.log_two_gt_d9
  rw [hm]; push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- The level of x is at most 4 log x. -/
lemma Full.lev_log {j x : ℕ} (h1 : A X.W j ≤ x) : (j:ℝ) ≤ 4*Real.log x := by
  have a := (h.pre j).A_grow' (j := j) (by omega)
  have x0 : (0:ℝ) < x := by have := A_ge X.W j; exact_mod_cast (by omega : 0 < x)
  have b : (j:ℝ)*Real.log (4/3) ≤ Real.log x := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (a.trans (by exact_mod_cast h1))
  have c : (1:ℝ)/4 ≤ Real.log (4/3) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 4/3 by norm_num); norm_num at this ⊢; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- Theorem 1 (b), second part: the column of x is constant from the digit C(1 + log log(x+3)) on. -/
theorem Full.tails : ∃ C > 0, ∀ x i i' : ℕ, C*(1+Real.log (Real.log (x+3))) ≤ i → i ≤ i' →
    (it X.W i' x).bodd = (it X.W i x).bodd := by
  choose T hT using h.const
  obtain ⟨w,hw⟩ : ∃ w, w = 256 := ⟨_,rfl⟩
  set M := ∑ x ∈ range w, T x with hM
  set K : ℝ := 192+18*((p.E:ℝ)+1)*9 with hK
  have K0 : 0 < K := by positivity
  refine ⟨K+M,by positivity,fun x i i' hi l => ?_⟩
  have L1 : (1:ℝ) ≤ Real.log (x+3) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; have := Nat.cast_nonneg (α := ℝ) x; linarith
  have L2 : 0 ≤ Real.log (Real.log (x+3)) := Real.log_nonneg L1
  rcases Nat.lt_or_ge x w with c | c
  · have a : (T x : ℝ) ≤ M := by exact_mod_cast single_le_sum (f := T) (fun _ _ => Nat.zero_le _) (mem_range.2 c)
    have b : T x ≤ i := by
      have : (T x : ℝ) ≤ i := by nlinarith
      exact_mod_cast this
    rw [hT x i b,hT x i' (b.trans l)]
  · obtain ⟨j,a,b⟩ := h.lev' x (hw ▸ c)
    suffices t : tc p j ≤ i by rw [h.tail a b t,h.tail a b (t.trans l)]
    have t1 := h.lev_log a
    have t2 := clog_le_log (n := j+7) (by omega)
    have x0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have t3 : Real.log x ≤ Real.log (x+3) := Real.log_le_log x0 (by linarith)
    have t4 : Real.log ((j+7 : ℕ):ℝ) ≤ 3+Real.log (Real.log (x+3)) := by
      calc _ ≤ Real.log (11*Real.log (x+3)) := Real.log_le_log (by positivity) (by push_cast; linarith)
        _ = Real.log 11+Real.log (Real.log (x+3)) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ _ := by
          have : Real.log 11 ≤ 3 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have := Real.exp_one_gt_d9
            calc (11:ℝ) ≤ (2.7182818283:ℝ)^3 := by norm_num
              _ ≤ Real.exp 1^3 := by gcongr
              _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
    set y := Real.log (Real.log (x+3))
    have : (tc p j : ℝ) ≤ i := by
      refine le_trans ?_ hi
      unfold tc; push_cast
      have : (Nat.clog 2 (j+7) : ℝ) ≤ 9*(1+y) := by linarith
      calc _ ≤ 192+18*(((p.E:ℝ)+1)*(9*(1+y))) := by gcongr
        _ ≤ (K+0)*(1+y) := by rw [hK]; nlinarith
        _ ≤ _ := by gcongr; positivity
    exact_mod_cast this

omit h in
/-- The column of a cut. -/
def col (W : ℕ → Bool) (x : ℕ) : ℕ → Bool := fun i => (it W i x).bodd

/-- Theorem 1 (b), third part: at most (log N)^C columns below N. -/
theorem Full.columns : ∃ C : ℝ, ∃ N0, ∀ N ≥ N0, ((col X.W '' {x | x < N}).ncard : ℝ) ≤ Real.log N^C := by
  classical
  obtain ⟨C,C0,hC⟩ := h.tails
  refine ⟨3*C+2,100,fun N hN => ?_⟩
  have N1 : (100:ℝ) ≤ N := by exact_mod_cast hN
  set y := Real.log (Real.log (N+3)) with hy
  set T := ⌈C*(1+y)⌉₊ with hT
  have L4 : (4:ℝ) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    calc Real.exp 4 = Real.exp 1^4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.7182818286:ℝ)^4 := by gcongr
      _ ≤ 100 := by norm_num
      _ ≤ _ := N1
  have Ly : Real.log N ≤ Real.log (N+3) := Real.log_le_log (by linarith) (by linarith)
  have y0 : 0 ≤ y := Real.log_nonneg (by linarith)
  set F : (Fin (T+1) → Bool) → ℕ → Bool := fun f i => f ⟨min i T,by omega⟩ with hF
  have sub : col X.W '' {x | x < N} ⊆ Set.range F := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨fun i => col X.W x i,?_⟩
    ext i
    change (it X.W (min i T) x).bodd = (it X.W i x).bodd
    rcases Nat.le_total i T with l | l
    · rw [min_eq_left l]
    · rw [min_eq_right l]
      refine (hC x T i ?_ l).symm
      refine le_trans ?_ (Nat.le_ceil _)
      have hx : (x:ℝ) ≤ N := by exact_mod_cast (show x < N from hx).le
      have l1 : 0 < Real.log ((x:ℝ)+3) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) x])
      have := Real.log_le_log l1 (Real.log_le_log (show (0:ℝ) < x+3 by positivity) (show (x:ℝ)+3 ≤ N+3 by linarith))
      nlinarith
  have cd : (col X.W '' {x | x < N}).ncard ≤ 2^(T+1) := by
    refine (Set.ncard_le_ncard sub (Set.finite_range F)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le).trans ?_
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have t : (T:ℝ)+1 ≤ C*(1+y)+2 := by have := Nat.ceil_lt_add_one (show 0 ≤ C*(1+y) by positivity); linarith
  have z : 1+y ≤ 3*Real.log (Real.log N) := by
    have a : Real.log (N+3) ≤ (3/2)*Real.log N := by
      have : (N:ℝ)+3 ≤ N*2 := by linarith
      calc _ ≤ Real.log (N*2) := Real.log_le_log (by linarith) this
        _ = Real.log N+Real.log 2 := Real.log_mul (by linarith) (by norm_num)
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    have e4 : Real.log 4 ≤ Real.log (Real.log N) := Real.log_le_log (by norm_num) L4
    have e5 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
    have b : y ≤ Real.log (3/2)+Real.log (Real.log N) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]; exact Real.log_le_log (by linarith) a
    have c := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num)
    have := Real.log_two_gt_d9
    nlinarith
  have LL1 : 1 ≤ Real.log (Real.log N) := by
    have e4 : Real.log 4 ≤ Real.log (Real.log N) := Real.log_le_log (by norm_num) L4
    have e5 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  rw [Real.rpow_def_of_pos (by linarith)]
  calc ((col X.W '' {x | x < N}).ncard : ℝ) ≤ (2:ℝ)^(T+1) := by exact_mod_cast cd
    _ ≤ (Real.exp 1)^(T+1) := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (T+1) := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
    _ ≤ _ := by
      rw [Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left z C0.le
      nlinarith

end Kol.Wm
