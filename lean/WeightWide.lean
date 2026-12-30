import WeightJump

/-! weighted-starts: the density of a light set, the claim, and growing widths. -/
namespace Kol.Weight
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages Kol.EndsTest Kol.Pairs Filter Asymptotics
variable {h i j m n r t u v w x y z M X : ℕ} {E D : Set ℕ} {a A B A' : ℝ}

open Classical in
/-- Finite weight in the words of the note: the sum over rows of `A^(-i) #(D ∩ R_i)`. -/
theorem light_iff (hA : 1 < A) : Light A D ↔
    Summable fun i => A⁻¹^i*((D ∩ Set.Ico (Kol.u i) (Kol.u (i+1))).ncard : ℝ) := by
  have one (i : ℕ) : A⁻¹^i*((D ∩ Set.Ico (Kol.u i) (Kol.u (i+1))).ncard : ℝ) =
      ∑ z ∈ Finset.Ico (Kol.u i) (Kol.u (i+1)), D.indicator (wt A) z := by
    have e : D ∩ Set.Ico (Kol.u i) (Kol.u (i+1)) =
        ↑((Finset.Ico (Kol.u i) (Kol.u (i+1))).filter (· ∈ D)) := by
      ext z; simp only [Set.mem_inter_iff,Set.mem_Ico,Finset.coe_filter,Finset.mem_Ico,Set.mem_ofPred_eq]; exact and_comm
    rw [e,Set.ncard_coe_finset,Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_Ico] at hz
    have := u_big i
    by_cases c : z ∈ D
    · rw [Set.indicator_of_mem c,ite_eq_left c,wt,ite_eq_left (by omega),row_eq hz.1 hz.2]; simp
    · rw [Set.indicator_of_notMem c,ite_eq_right c]; simp
  have all (N : ℕ) : ∑ i ∈ Finset.range N,
      A⁻¹^i*((D ∩ Set.Ico (Kol.u i) (Kol.u (i+1))).ncard : ℝ) =
      ∑ z ∈ Finset.Ico 2 (Kol.u N), D.indicator (wt A) z := by
    rw [Finset.sum_congr rfl fun i _ => one i,Finset.range_eq_Ico,
      blocks _ Kol.u u_mono.monotone (Nat.zero_le N)]
    rfl
  constructor
  · intro h
    exact summable_of_sum_range_le (fun i => by positivity)
      fun N => (all N).le.trans (h.partial hA _)
  · intro h
    refine light_of hA (∑' i, A⁻¹^i*((D ∩ Set.Ico (Kol.u i) (Kol.u (i+1))).ncard : ℝ)) fun X => ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl
      (by have := u_big X; omega)) fun y _ _ => ind_nonneg hA D y) ((all X).symm.le.trans
        (h.sum_le_tsum _ fun i _ => by positivity))

/-- Row starts grow at least like `a^i`. -/
lemma rows_grow (ha : Mean a) (a1 : 1 < a) : ∃ C > 0, ∀ i, a^i ≤ C*Kol.u i := by
  obtain ⟨n₀,h⟩ := ha
  have one (i : ℕ) : (1 : ℝ) ≤ Kol.u i := by have := u_big i; exact_mod_cast (by omega : 1 ≤ Kol.u i)
  have key (j : ℕ) : a^j ≤ Kol.u (n₀+j) := by
    induction j with
    | zero => rw [pow_zero]; exact one _
    | succ j ih =>
      have := h 0 (Kol.u (n₀+j)) (by have := u_big (n₀+j); omega)
      rw [Nat.zero_add,P_zero,Nat.cast_zero,sub_zero] at this
      rw [← Nat.add_assoc,u_next,pow_succ]
      nlinarith
  have p : 0 < a^n₀ := by positivity
  refine ⟨a^n₀,p,fun i => ?_⟩
  rcases Nat.lt_or_ge i n₀ with c | c
  · have := pow_le_pow_right₀ a1.le c.le
    nlinarith [one i]
  · have := key (i-n₀)
    rw [show n₀+(i-n₀) = i by omega] at this
    calc a^i = a^n₀*a^(i-n₀) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := by gcongr

lemma expo (a1 : 1 < a) (hA : 1 < A) (Aa : A < a) :
    0 < Real.log A/Real.log a ∧ Real.log A/Real.log a < 1 := by
  have h1 := Real.log_pos hA
  have h2 := Real.log_pos a1
  exact ⟨by positivity,by rw [div_lt_one h2]; exact Real.log_lt_log (by linarith) Aa⟩

/-- A set of finite weight has only `o(X^(log A/log a))` cuts below `X`. -/
theorem sparse (ha : Mean a) (hA : 1 < A) (Aa : A < a) (h : Light A D) :
    (fun X : ℕ => ((D ∩ Set.Iio X).ncard : ℝ)) =o[atTop]
      fun X : ℕ => (X : ℝ)^(Real.log A/Real.log a) := by
  classical
  have a1 : 1 < a := hA.trans Aa
  obtain ⟨θ0,-⟩ := expo a1 hA Aa
  set θ := Real.log A/Real.log a with hθ
  obtain ⟨C,C0,hC⟩ := rows_grow ha a1
  have Cθ : 0 < C^θ := Real.rpow_pos_of_pos C0 θ
  have row_le (X : ℕ) (hX : 2 ≤ X) : A^row X ≤ C^θ*(X : ℝ)^θ := by
    rw [← Real.mul_rpow C0.le (Nat.cast_nonneg X)]
    have e : A^row X = (a^row X)^θ := by
      rw [← Real.rpow_natCast a,← Real.rpow_mul (by linarith),mul_comm (row X : ℝ) θ,
        Real.rpow_mul (by linarith),hθ,Real.log_div_log,Real.rpow_logb (by linarith) (by linarith)
          (by linarith),Real.rpow_natCast]
    rw [e]
    refine Real.rpow_le_rpow (by positivity) ((hC _).trans ?_) θ0.le
    have : (Kol.u (row X) : ℝ) ≤ X := by exact_mod_cast (row_spec hX).1
    gcongr
  rw [isLittleO_iff]
  intro ε ε0
  obtain ⟨s,hs⟩ := (summable_iff_vanishing_norm.mp h) (ε/(2*C^θ)) (by positivity)
  let Y := s.sup id+2
  have big : ∀ᶠ X : ℕ in atTop, (Y : ℝ) ≤ ε/2*(X : ℝ)^θ := by
    have := ((tendsto_rpow_atTop θ0).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (show 0 < ε/2 by positivity)
    exact this.eventually_ge_atTop _
  filter_upwards [big,eventually_ge_atTop 2] with X hY hX
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  let F := (Finset.Ico Y X).filter (· ∈ D)
  have c1 : (D ∩ Set.Iio X).ncard ≤ Y+F.card := by
    calc _ ≤ (↑(Finset.range Y ∪ F) : Set ℕ).ncard := by
          refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
          rintro y ⟨yD,yX⟩
          rw [Set.mem_Iio] at yX
          simp only [F,Finset.coe_union,Set.mem_union,Finset.mem_coe,Finset.mem_range,
            Finset.mem_filter,Finset.mem_Ico]
          by_cases c : y < Y
          · exact .inl c
          · exact .inr ⟨⟨by omega,yX⟩,yD⟩
      _ ≤ _ := by
          rw [Set.ncard_coe_finset]
          exact (Finset.card_union_le _ _).trans (by rw [Finset.card_range])
  have dis : Disjoint F s := by
    rw [Finset.disjoint_left]
    intro y hy ys
    have : y ≤ s.sup id := Finset.le_sup (f := id) ys
    simp only [F,Finset.mem_filter,Finset.mem_Ico] at hy
    omega
  have t := hs F dis
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun y _ => ind_nonneg hA D y)] at t
  have c2 : (F.card : ℝ) ≤ A^row X*∑ y ∈ F, D.indicator (wt A) y := by
    rw [Finset.mul_sum,← nsmul_one,← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    simp only [F,Finset.mem_filter,Finset.mem_Ico] at hy
    have y2 : 2 ≤ y := by omega
    rw [Set.indicator_of_mem hy.2,wt,ite_eq_left y2,inv_pow,← div_eq_mul_inv,
      le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ hA.le (row_mono y2 hy.1.2.le)
  have c3 : (F.card : ℝ) ≤ ε/2*(X : ℝ)^θ := by
    have x0 : 0 ≤ (X : ℝ)^θ := by positivity
    calc (F.card : ℝ) ≤ C^θ*(X : ℝ)^θ*(ε/(2*C^θ)) :=
          c2.trans (mul_le_mul (row_le X hX) t.le
            (Finset.sum_nonneg fun y _ => ind_nonneg hA D y) (by positivity))
      _ = _ := by field_simp
  have : ((D ∩ Set.Iio X).ncard : ℝ) ≤ Y+F.card := by exact_mod_cast c1
  linarith

/-- Natural density zero. -/
def Null (D : Set ℕ) := Tendsto (fun X : ℕ => ((D ∩ Set.Iio X).ncard : ℝ)/X) atTop (nhds 0)

theorem Light.null (ha : Mean a) (hA : 1 < A) (Aa : A < a) (h : Light A D) : Null D := by
  obtain ⟨_,θ1⟩ := expo (hA.trans Aa) hA Aa
  have s := sparse ha hA Aa h
  have b : (fun X : ℕ => (X : ℝ)^(Real.log A/Real.log a)) =O[atTop] fun X : ℕ => (X : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have x1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    exact (Real.rpow_le_rpow_of_exponent_le x1 θ1.le).trans_eq (Real.rpow_one _)
  exact (s.trans_isBigO b).tendsto_div_nhds_zero

/-- **Claim**: one set of finite weight and density zero serves every fixed width. -/
theorem claim (ha : Mean a) (hA : 1 < A) (Aa : A < a) (h : Light A Slip) :
    ∃ D : Set ℕ, Light A D ∧ Null D ∧ ∀ w, ∃ N, ∀ x ≥ N, x ∉ D → ∀ r M, ∃ c ≥ M,
      seg c (c+w) = seg x (x+w) ∧ phs r c = phs r x := by
  have g := (slip_iff_fault ha hA Aa).mp h
  refine ⟨Fault,g,g.null ha hA Aa,fun w => ?_⟩
  obtain ⟨N,hN⟩ := wide w
  refine ⟨N,fun x hx no r M => ?_⟩
  have s : Strong x (x+w) := by
    by_contra c
    exact no ⟨x+w,by omega,hN x hx,c⟩
  obtain ⟨c,hc,e⟩ := (far_strong (by omega)).mpr s r M
  have := e.word
  rw [Nat.add_sub_cancel_left] at this
  exact ⟨c,hc,this,e.bits⟩

/-- The width allowed in row `i`. -/
noncomputable def wid (A A' : ℝ) (i : ℕ) : ℕ := ⌈(A'/A)^i⌉₊

lemma wid_two (hA : 1 < A) (AA : A < A') (i : ℕ) : (wid A A' i : ℝ) ≤ 2*(A'/A)^i := by
  have q : 1 ≤ A'/A := by rw [le_div_iff₀ (by linarith)]; linarith
  have := one_le_pow₀ (n := i) q
  have := Nat.ceil_lt_add_one (show 0 ≤ (A'/A)^i by linarith)
  unfold wid
  linarith

/-- The allowed width is at most the length of the next row, from some row on. -/
lemma wid_row (ha : Mean a) (hA : 1 < A) (AA : A < A') (Aa : A' < a) :
    ∃ I, ∀ i ≥ I, Kol.u (i+1)+wid A A' i ≤ Kol.u (i+2) := by
  have a1 : 1 < a := by linarith
  obtain ⟨C,C0,hC⟩ := rows_grow ha a1
  obtain ⟨n₀,h⟩ := ha
  let q := A'/A
  have q0 : 0 < q := div_pos (by linarith) (by linarith)
  have qa : q < a := by
    simp only [q]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have big := (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < a/q by rwa [one_lt_div q0])).eventually_ge_atTop (2*C/(a-1))
  obtain ⟨I,hI⟩ := eventually_atTop.mp big
  refine ⟨I+n₀,fun i hi => ?_⟩
  have g := hI i (by omega)
  rw [div_pow,div_le_div_iff₀ (by linarith) (by positivity)] at g
  have e := h 0 (Kol.u (i+1)) (by have := u_big (i+1); omega)
  rw [Nat.zero_add,P_zero,Nat.cast_zero,sub_zero,← u_next] at e
  have w := wid_two hA AA i
  have c := hC (i+1)
  have m : a^i ≤ a^(i+1) := pow_le_pow_right₀ a1.le (Nat.le_succ i)
  have : (Kol.u (i+1) : ℝ)+wid A A' i ≤ Kol.u (i+2) := by
    have k1 : C*(2*q^i) ≤ C*((a-1)*Kol.u (i+1)) := by nlinarith
    have k2 := le_of_mul_le_mul_left k1 C0
    simp only [q] at k2
    linarith
  exact_mod_cast this

/-- Cuts with a jump within the allowed width. -/
def Close (A A' : ℝ) : Set ℕ := {x | ∃ j ∈ Jump, x < j ∧ j ≤ x+wid A A' (row x)}

theorem close_light (ha : Mean a) (hA : 1 < A) (AA : A < A') (Aa : A' < a) (h : Light A Jump) :
    Light A' (Close A A') := by
  classical
  have hA' : 1 < A' := hA.trans AA
  have A0 : 0 < A := by linarith
  have A0' : 0 < A' := by linarith
  obtain ⟨I,hI⟩ := wid_row ha hA AA Aa
  let X₀ := Kol.u I
  have x2 : 2 ≤ X₀ := by have := u_big I; simp only [X₀]; omega
  choose g hg using fun x => show ∃ j, x ∈ Close A A' → j ∈ Jump ∧ x < j ∧ j ≤ x+wid A A' (row x) by
    by_cases c : x ∈ Close A A'
    · obtain ⟨j,hj⟩ := c; exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun q => (c q).elim⟩
  have near (x : ℕ) (hx : X₀ ≤ x) (hc : x ∈ Close A A') : row (g x) = row x ∨ row (g x) = row x+1 := by
    obtain ⟨_,l,r⟩ := hg x hc
    obtain ⟨h1,h2⟩ := row_spec (x2.trans hx)
    have i0 : I ≤ row x := by
      have := row_mono x2 hx
      rwa [show row X₀ = I from row_eq le_rfl (u_mono (Nat.lt_succ_self I))] at this
    have := hI _ i0
    rcases Nat.lt_or_ge (g x) (Kol.u (row x+1)) with c | c
    · exact .inl (row_eq (by omega) c)
    · exact .inr (row_eq c (by rw [show row x+1+1 = row x+2 by omega]; omega))
  have cost (s : ℕ) : (wid A A' s : ℝ)*A'⁻¹^s ≤ 2*A⁻¹^s := by
    calc _ ≤ 2*(A'/A)^s*A'⁻¹^s := by gcongr; exact wid_two hA AA s
      _ = _ := by rw [div_pow,inv_pow,inv_pow]; field_simp
  have fiber (T : Finset ℕ) (hT : ∀ x ∈ T, X₀ ≤ x ∧ x ∈ Close A A') (j : ℕ) (hj : 2 ≤ j) :
      ∑ x ∈ T with g x = j, wt A' x ≤ 2*(1+A)*wt A j := by
    have part (s : ℕ) : ∑ x ∈ T with g x = j ∧ row x = s, wt A' x ≤ 2*A⁻¹^s := by
      have e : ∀ x ∈ T.filter (fun x => g x = j ∧ row x = s), wt A' x = A'⁻¹^s := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [wt,ite_eq_left (x2.trans (hT x hx.1).1),hx.2.2]
      rw [Finset.sum_congr rfl e,Finset.sum_const,nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (cost s)
      have : (T.filter fun x => g x = j ∧ row x = s) ⊆ Finset.Ico (j-wid A A' s) j := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨_,l,r⟩ := hg x (hT x hx.1).2
        rw [hx.2.1,hx.2.2] at r
        rw [hx.2.1] at l
        rw [Finset.mem_Ico]; omega
      have := Finset.card_le_card this
      rw [Nat.card_Ico] at this
      exact_mod_cast (by omega : _ ≤ wid A A' s)
    have w0 (x : ℕ) := wt_nonneg hA' x
    have split : ∑ x ∈ T with g x = j, wt A' x ≤ ∑ x ∈ T with g x = j ∧ row x = row j, wt A' x +
        ∑ x ∈ T with g x = j ∧ row x = row j-1, wt A' x := by
      have sub : (T.filter fun x => g x = j) ⊆ (T.filter fun x => g x = j ∧ row x = row j) ∪
          (T.filter fun x => g x = j ∧ row x = row j-1) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have := near x (hT x hx.1).1 (hT x hx.1).2
        rw [hx.2] at this
        simp only [Finset.mem_union,Finset.mem_filter,hx.1,hx.2,true_and]
        omega
      have l := Finset.sum_le_sum_of_subset_of_nonneg sub fun x _ _ => w0 x
      have e := Finset.sum_union_inter (s₁ := T.filter fun x => g x = j ∧ row x = row j)
        (s₂ := T.filter fun x => g x = j ∧ row x = row j-1) (f := wt A')
      have n := Finset.sum_nonneg (s := (T.filter fun x => g x = j ∧ row x = row j) ∩
        (T.filter fun x => g x = j ∧ row x = row j-1)) fun x _ => w0 x
      linarith
    refine (split.trans (add_le_add (part _) (part _))).trans ?_
    rw [wt,ite_eq_left hj]
    have p : 0 < A⁻¹^row j := by positivity
    have : A⁻¹^(row j-1) ≤ A*A⁻¹^row j := by
      rcases Nat.eq_zero_or_pos (row j) with c | c
      · rw [c]; simp only [Nat.zero_sub,pow_zero,mul_one]; exact hA.le
      · obtain ⟨s,e⟩ : ∃ s, row j = s+1 := ⟨row j-1,by omega⟩
        rw [e,Nat.add_sub_cancel,pow_succ]
        field_simp
        exact le_rfl
    linarith
  let C := ∑ x ∈ Finset.range X₀, (Close A A').indicator (wt A') x
  let W := ∑' j, Jump.indicator (wt A) j
  refine summable_of_sum_range_le (ind_nonneg hA' _) (c := C+2*(1+A)*W) fun X => ?_
  let T := (Finset.range X).filter fun x => X₀ ≤ x ∧ x ∈ Close A A'
  have hT : ∀ x ∈ T, X₀ ≤ x ∧ x ∈ Close A A' := fun x hx => (Finset.mem_filter.mp hx).2
  have s1 : ∑ x ∈ Finset.range X, (Close A A').indicator (wt A') x ≤ C+∑ x ∈ T, wt A' x := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range X) (· < X₀)]
    refine add_le_add ?_ (le_of_eq ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp at hx ⊢; omega)
        fun x _ _ => ind_nonneg hA' _ x
    · simp only [T,Finset.sum_filter,Set.indicator]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases a1 : x < X₀ <;> by_cases a2 : x ∈ Close A A' <;> simp [a1,a2]
  have s2 : ∑ x ∈ T, wt A' x ≤ 2*(1+A)*W := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := T.image g) (g := g)
      (fun x hx => Finset.mem_image_of_mem g hx)]
    have q : ∀ j ∈ T.image g, 2 ≤ j ∧ j ∈ Jump := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨p1,p2,_⟩ := hg x (hT x hx).2
      exact ⟨by have := (hT x hx).1; omega,p1⟩
    refine (Finset.sum_le_sum fun j hj => fiber T hT j (q j hj).1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (h.partial hA (T.image g))) (by linarith)
    exact Finset.sum_congr rfl fun j hj => (Set.indicator_of_mem (q j hj).2 _).symm
  linarith

lemma empty_far (x : ℕ) : Far 0 x x := fun M => ⟨M,le_rfl,by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],rfl⟩

/-- **Theorem, part 2**: with a larger base the widths may grow with the row. -/
theorem growing (ha : Mean a) (hA : 1 < A) (AA : A < A') (Aa : A' < a) (h : Light A Slip) :
    ∃ D : Set ℕ, Light A' D ∧ Null D ∧ ∀ x ≥ 2, x ∉ D → ∀ w ≤ ⌈(A'/A)^row x⌉₊, Strong x (x+w) := by
  have hA' : 1 < A' := hA.trans AA
  have f := (slip_iff_fault ha hA (AA.trans Aa)).mp h
  have f' : Light A' Fault := by
    refine Summable.of_nonneg_of_le (ind_nonneg hA' _) (fun y => ?_) f
    by_cases c : y ∈ Fault
    · rw [Set.indicator_of_mem c,Set.indicator_of_mem c,wt,wt]
      split_ifs
      · have : A'⁻¹ ≤ A⁻¹ := by gcongr
        gcongr
      · exact le_rfl
    · rw [Set.indicator_of_notMem c,Set.indicator_of_notMem c]
  have g := f'.union hA' (close_light ha hA AA Aa (jump_light hA h))
  refine ⟨_,g,g.null ha hA' Aa,fun x _ no w hw => ?_⟩
  simp only [Set.mem_union,not_or] at no
  have q : Far 0 x (x+wid A A' (row x)) :=
    level (fun i l r hi => no.2 ⟨i,hi,l,r⟩) le_rfl (empty_far _)
  by_contra c
  exact no.1 ⟨x+w,by omega,q.sub le_rfl (by omega) (by unfold wid; omega),c⟩

/-- Eventual vanishing in parity-trimming makes `S` finite. -/
theorem slip_finite (h : ∃ n₀, ∀ n ≥ n₀, EP n = 0) : Slip.Finite := by
  obtain ⟨N,hN⟩ := common_cutoff ((parity_equivalence.out 3 4).mpr h)
  refine (Set.finite_Iio N).subset ?_
  rintro y ⟨z,hz,f,no⟩
  by_contra c
  rw [Set.mem_Iio,not_lt] at c
  exact no ((far_strong (by omega)).mpr (hN y c z (by omega) f) 1)

#print axioms light_iff
#print axioms sparse
#print axioms claim
#print axioms growing
#print axioms slip_finite
end Kol.Weight
