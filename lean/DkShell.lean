import DkReturn

/-! dekking-law, Theorem 8.3: the test for χ₊ shell by shell. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {η : Law} {A B : Set (ℤ → Bool)}

/-! ### Independent blocks of digits -/
lemma parts {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {c : (ℤ → Bool) → ι}
    (hc : Measurable c) (B : Set (ℤ → Bool)) : nu.real B = ∑ v, nu.real (B ∩ {x | c x = v}) := by
  have := sum_measureReal_preimage_singleton (μ := nu.restrict B) (f := c) Finset.univ
    (fun v _ => hc (measurableSet_singleton v))
  simp only [Finset.coe_univ,preimage_univ] at this
  rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter] at this
  rw [← this]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [measureReal_restrict_apply (hc (measurableSet_singleton v)),inter_comm]; rfl

/-- The event that the first n digits lie in P. -/
def Dig (n : ℕ) (P : Finset (Fin n → Fin 3)) : Set (ℤ → Bool) := {x | addr n x ∈ P}
lemma meas_Dig (n : ℕ) (P : Finset (Fin n → Fin 3)) : MeasurableSet (Dig n P) :=
  measurable_addr n P.measurableSet
lemma Dig_lab (n : ℕ) (P : Finset (Fin n → Fin 3)) {E : Set (ℤ → Bool)} (a : Bool) (z : Fin n → Fin 3) :
    nu.real (Dig n P ∩ E ∩ {x | lab n x = (a,z)}) = if z ∈ P then nu.real (cell n a z ∩ E) else 0 := by
  split_ifs with h
  · congr 1; ext x
    simp only [Dig,cell,at0,lab,Prod.mk.injEq,Set.mem_inter_iff,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_,e⟩,p,q⟩; exact ⟨⟨p,q⟩,e⟩
    · rintro ⟨⟨p,q⟩,e⟩; exact ⟨⟨q ▸ h,e⟩,p,q⟩
  · rw [show Dig n P ∩ E ∩ {x | lab n x = (a,z)} = ∅ from ?_,measureReal_empty]
    refine eq_empty_of_forall_notMem fun x hx => h ?_
    have e : addr n x = z := congrArg Prod.snd hx.2
    exact e ▸ hx.1.1

lemma Dig_letter (n : ℕ) (P : Finset (Fin n → Fin 3)) (b : Bool) :
    nu.real (Dig n P ∩ at0 b) = P.card/(2*3^n) := by
  rw [parts (measurable_lab n),Fintype.sum_prod_type]
  have k (a : Bool) (z : Fin n → Fin 3) : nu.real (Dig n P ∩ at0 b ∩ {x | lab n x = (a,z)}) =
      if a = b then (if z ∈ P then 1/(2*3^n) else 0) else 0 := by
    rw [Dig_lab]
    split_ifs with p q q
    · rw [← q,inter_eq_left.2 (show cell n a z ⊆ at0 a from fun x hx => hx.1),cell_mass]
    · rw [show cell n a z ∩ at0 b = ∅ from eq_empty_of_forall_notMem fun x hx => q (hx.1.1.symm.trans hx.2),
        measureReal_empty]
    · rfl
    · rfl
  simp only [k]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one_div]
lemma Dig_mass (n : ℕ) (P : Finset (Fin n → Fin 3)) : nu.real (Dig n P) = P.card/3^n := by
  have h := split_letter (Dig n P)
  rw [Dig_letter,Dig_letter] at h
  rw [h]; field_simp; ring

/-- Digits before place s are independent of digits after it. -/
lemma Dig_indep (s : ℕ) (P : Finset (Fin s → Fin 3)) (n : ℕ) (Q : Finset (Fin n → Fin 3)) :
    nu.real (Dig s P ∩ DD^[s] ⁻¹' Dig n Q) = nu.real (Dig s P)*nu.real (Dig n Q) := by
  rw [parts (measurable_lab s),Fintype.sum_prod_type]
  simp only [Dig_lab,cell_law (meas_Dig n Q),Dig_letter]
  simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_bool,Nat.cast_ofNat]
  rw [Dig_mass,Dig_mass,one_div_pow]; field_simp

lemma addr_iter (n s : ℕ) (x : ℤ → Bool) (i : Fin n) : addr n (DD^[s] x) i = dig (DD^[(i:ℕ)+s] x) := by
  rw [Function.iterate_add_apply]; rfl

/-- **Blocks of digits in disjoint places are independent.** -/
theorem blocks (s w : ℕ → ℕ) (Q : ∀ j, Finset (Fin (w j) → Fin 3)) (h : ∀ j, s j+w j ≤ s (j+1)) :
    iIndepSet (fun j => DD^[s j] ⁻¹' Dig (w j) (Q j)) nu := by
  classical
  have mono : Monotone s := monotone_nat_of_le_succ fun j => (Nat.le_add_right _ _).trans (h j)
  have meas (j : ℕ) : MeasurableSet (DD^[s j] ⁻¹' Dig (w j) (Q j)) := measurable_DD.iterate _ (meas_Dig _ _)
  refine (iIndepSet_iff_meas_biInter meas).2 fun S => ?_
  have k : nu.real (⋂ j ∈ S, DD^[s j] ⁻¹' Dig (w j) (Q j)) = ∏ j ∈ S, nu.real (DD^[s j] ⁻¹' Dig (w j) (Q j)) := by
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert a S hS ih =>
      let P : Finset (Fin (s a) → Fin 3) := Finset.univ.filter fun z =>
        ∀ j ∈ S, ∀ q : s j+w j ≤ s a, (fun i : Fin (w j) => z ⟨i+s j,by omega⟩) ∈ Q j
      have e : ⋂ j ∈ S, DD^[s j] ⁻¹' Dig (w j) (Q j) = Dig (s a) P := by
        ext x
        simp only [mem_iInter,mem_preimage,Dig,Set.mem_ofPred_eq,P,Finset.mem_filter,Finset.mem_univ,true_and]
        refine forall₂_congr fun j hj => ?_
        have q : s j+w j ≤ s a := (h j).trans (mono (hS j hj))
        rw [show addr (w j) (DD^[s j] x) = fun i : Fin (w j) => addr (s a) x ⟨i+s j,by omega⟩ from
          funext fun i => addr_iter _ _ _ i]
        exact ⟨fun a _ => a,fun a => a q⟩
      have n : a ∉ S := fun q => lt_irrefl _ (hS a q)
      have one : nu.real (DD^[s a] ⁻¹' Dig (w a) (Q a)) = nu.real (Dig (w a) (Q a)) := by
        have := Dig_indep (s a) Finset.univ (w a) (Q a)
        rwa [show Dig (s a) Finset.univ = univ from eq_univ_of_forall fun x => Finset.mem_univ _,univ_inter,
          probReal_univ,one_mul] at this
      rw [Finset.set_biInter_insert,Finset.prod_insert n,← ih,e,inter_comm,Dig_indep,one,mul_comm]
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _),
    ENNReal.toReal_prod]
  exact k

/-! ### Late returns seen inside one tile -/
/-- No return of the h-address up to time e^{ch}. -/
def Late (h : ℕ) (c : ℝ) (x : ℤ → Bool) : Prop :=
  ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ Real.exp (c*h) → lab h (zsh t x) ≠ lab h x
lemma late_iff {h : ℕ} {c : ℝ} (r : Rt h x) : Late h c x ↔ Real.exp (c*h) < Th h x := by
  constructor
  · intro l
    by_contra! n
    exact l _ (ret_spec r).1 n (ret_spec r).2
  · intro l t t1 t2 e
    have : (Th h x:ℝ) ≤ t := by exact_mod_cast ret_le t1 e
    linarith

/-- E_l(c), the event of Theorem 8.3. -/
def El (c : ℝ) (l : ℕ) : Set (ℤ → Bool) := {x | ∃ h : ℕ, 2^l ≤ h ∧ h < 2^(l+1) ∧ Real.exp (c*h) < Th h x}
lemma meas_El (c : ℝ) (l : ℕ) : MeasurableSet (El c l) := by
  have : El c l = ⋃ h : ℕ, ⋃ _ : 2^l ≤ h ∧ h < 2^(l+1), {x | Real.exp (c*h) < Th h x} := by
    ext x; simp only [El,Set.mem_ofPred_eq,mem_iUnion,exists_prop,and_assoc]
  rw [this]
  exact .iUnion fun h => .iUnion fun _ => measurableSet_lt measurable_const
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_Th h))

/-- The same event read inside one long tile. -/
def Gl (c : ℝ) (N : ℕ) : Set (ℤ → Bool) := {x | (∃ h : ℕ, N ≤ h ∧ h < 2*N ∧ Late h c x) ∧
  tl (6*N) x ≤ -((9^N:ℕ):ℤ) ∧ ((9^N:ℕ):ℤ) < th (6*N) x}

lemma lab_in_tile {k h : ℕ} (hk : h ≤ k) (hx : x ∈ Xs) (hy : y ∈ Xs) (e : lab k x = lab k y) {z : ℤ}
    (hz : tl k x ≤ z ∧ z < th k x) : lab h (zsh z x) = lab h (zsh z y) := by
  refine lab_mono hk (lab_iff.2 ⟨?_,addr_zsh k hx hy (lab_iff.1 e).2 hz⟩)
  have q := (addr_eq k hx hy (lab_iff.1 e).2).2.2 z hz.1 hz.2
  rw [(lab_iff.1 e).1] at q
  have q := Bool.xor_left_inj.1 q
  simpa [zsh_apply] using q

lemma Gl_det {c : ℝ} (c1 : c ≤ Real.log 3) {N : ℕ} (hx : x ∈ Xs) (hy : y ∈ Xs) (e : lab (6*N) x = lab (6*N) y)
    (h : x ∈ Gl c N) : y ∈ Gl c N := by
  obtain ⟨⟨h,h1,h2,l⟩,a,b⟩ := h
  have k := addr_eq (6*N) hx hy (lab_iff.1 e).2
  refine ⟨⟨h,h1,h2,fun t t1 t2 q => l t t1 t2 ?_⟩,k.1 ▸ a,k.2.1 ▸ b⟩
  have t3 : t ≤ 9^N := by
    have a : Real.exp (c*h) ≤ 3^h := by
      rw [← Real.exp_log (show (0:ℝ) < 3^h by positivity),Real.log_pow,mul_comm]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg _))
    have b : (3:ℝ)^h ≤ 3^(2*N) := pow_le_pow_right₀ (by norm_num) h2.le
    rw [pow_mul] at b
    norm_num at b
    exact_mod_cast t2.trans (a.trans b)
  have t0 := tl_nonpos (6*N) hx
  rw [lab_in_tile (by omega) hx hy e (z := t) ⟨by omega,by omega⟩,lab_mono (show h ≤ 6*N by omega) e]
  exact q

lemma El_le {c : ℝ} (l : ℕ) : nu.real (El c l) ≤ nu.real (Gl c (2^l))+2*(64/81)^l := by
  have a : nu.real (El c l) ≤ nu.real (Gl c (2^l) ∪ {x | ¬(tl (6*2^l) x ≤ -((9^(2^l):ℕ):ℤ) ∧
      ((9^(2^l):ℕ):ℤ) < th (6*2^l) x)}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [rt_ae nu_mem] with x r hx
    obtain ⟨h,h1,h2,h3⟩ := hx
    by_cases q : tl (6*2^l) x ≤ -((9^(2^l):ℕ):ℤ) ∧ ((9^(2^l):ℕ):ℤ) < th (6*2^l) x
    · exact Or.inl ⟨⟨h,h1,by rw [pow_succ] at h2; omega,(late_iff (r h)).2 h3⟩,q⟩
    · exact Or.inr q
  refine a.trans ((measureReal_union_le _ _).trans (add_le_add_right ?_ _))
  refine (cover (6*2^l) (9^(2^l))).trans ?_
  have e : 2*((9^(2^l):ℕ):ℝ)*(2/3)^(6*2^l) = 2*(64/81)^(2^l) := by
    rw [pow_mul]; push_cast
    rw [mul_assoc,← mul_pow]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le) (by norm_num)

lemma np_ge : 2/3*nu.real A ≤ np.real A := by
  have h : np.real A = 2/3*nu.real A+2/3*(nu.restrict (at0 true)).real A := by
    rw [np_eq,measureReal_add_apply,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply]; norm_num
  have : 0 ≤ (nu.restrict (at0 true)).real A := measureReal_nonneg
  linarith

lemma iter_Xs : ∀ᵐ x ∂nu, ∀ i, DD^[i] x ∈ Xs := by
  filter_upwards [ae_Xs nu_mem] with x hx i
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact DD_mem_Xs ih

/-- A set that is fixed by a label becomes, after s+1 derivatives, a block of digits. -/
lemma as_block {G : Set (ℤ → Bool)} (w s : ℕ) (d : ∀ x ∈ Xs, ∀ y ∈ Xs, lab w x = lab w y → x ∈ G → y ∈ G) :
    ∃ Q : Finset (Fin (w+1) → Fin 3), (∀ᵐ x ∂nu, x ∈ DD^[s] ⁻¹' Dig (w+1) Q ↔ DD^[s+1] x ∈ G) ∧
      2/3*nu.real G ≤ nu.real (DD^[s] ⁻¹' Dig (w+1) Q) := by
  classical
  let T : Finset (Bool × (Fin w → Fin 3)) := Finset.univ.filter fun q => ∃ x ∈ Xs, x ∈ G ∧ lab w x = q
  let Q : Finset (Fin (w+1) → Fin 3) := Finset.univ.filter fun z => (lt (z 0),Fin.tail z) ∈ T
  have t (x : ℤ → Bool) (hx : x ∈ Xs) : lab w x ∈ T ↔ x ∈ G := by
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨y,h1,h2,h3⟩ => d y h1 x hx h3 h2,fun h => ⟨x,hx,h,rfl⟩⟩
  have q (x : ℤ → Bool) (hx : x ∈ Xs) : x ∈ Dig (w+1) Q ↔ DD x ∈ G := by
    rw [← t _ (DD_mem_Xs hx)]
    simp only [Dig,Q,Set.mem_ofPred_eq,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [addr_succ,Fin.cons_zero,Fin.tail_cons,lab,(dig_spec hx).2]
  have mT : MeasurableSet (lab w ⁻¹' (T : Set (Bool × (Fin w → Fin 3)))) := measurable_lab w T.measurableSet
  have eq : ∀ᵐ x ∂nu, x ∈ DD^[s] ⁻¹' Dig (w+1) Q ↔ DD^[s+1] x ∈ G := by
    filter_upwards [iter_Xs] with x hx
    rw [mem_preimage,q _ (hx s),Function.iterate_succ_apply']
  refine ⟨Q,eq,?_⟩
  have e1 : nu.real G = nu.real (lab w ⁻¹' (T : Set (Bool × (Fin w → Fin 3)))) := by
    refine measureReal_congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    exact (t x hx).symm
  have e2 : nu.real (DD^[s] ⁻¹' Dig (w+1) Q) = np.real (lab w ⁻¹' (T : Set (Bool × (Fin w → Fin 3)))) := by
    rw [← (np_mp.iterate s).measureReal_preimage mT.nullMeasurableSet,np,
      map_measureReal_apply measurable_DD (measurable_DD.iterate s mT)]
    refine measureReal_congr ?_
    filter_upwards [eq,iter_Xs] with x e hx
    refine e.trans ((t _ (hx (s+1))).symm.trans ?_)
    rw [Function.iterate_succ_apply]; rfl
  rw [e1,e2]
  exact np_ge

lemma residue {f : ℕ → ℝ} (f0 : ∀ n, 0 ≤ f n) (k : ℕ) [NeZero k] (h : ∀ i : Fin k, Summable fun j => f (j*k+i)) :
    Summable f := by
  refine ((Nat.divModEquiv k).symm.summable_iff (f := f)).1 ?_
  refine (summable_prod_of_nonneg fun _ => f0 _).2 ⟨fun _ => Summable.of_finite,?_⟩
  simp only [tsum_fintype]
  exact summable_sum fun i _ => h i

theorem shell_ge {c : ℝ} (c0 : 0 < c) (c1 : c ≤ Real.log 3) (d : ¬Summable fun l => nu.real (El c l)) (p : ℕ) :
    c ≤ gam*chip*(1+(1/2)^p) := by
  have d1 : ¬Summable fun l => nu.real (Gl c (2^(l+p))) := by
    intro s
    refine d (.of_nonneg_of_le (fun _ => measureReal_nonneg) El_le (.add ?_ ?_))
    · exact (summable_nat_add_iff p).1 s
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  obtain ⟨i,d2⟩ : ∃ i : Fin (p+3), ¬Summable fun j => nu.real (Gl c (2^(j*(p+3)+i+p))) := by
    by_contra! n
    exact d1 (residue (fun _ => measureReal_nonneg) (p+3) n)
  let u : ℕ → ℕ := fun j => 2^(j*(p+3)+i)
  have hN (j : ℕ) : 2^(j*(p+3)+i+p) = u j*2^p := pow_add _ _ _
  have u1 (j : ℕ) : 1 ≤ u j := Nat.one_le_two_pow
  simp only [hN] at d2
  choose Q hQ hm using fun j => as_block (G := Gl c (u j*2^p)) (6*(u j*2^p)) (u j-1)
    fun x hx y hy e h => Gl_det c1 hx hy e h
  have ind := blocks (fun j => u j-1) (fun j => 6*(u j*2^p)+1) Q fun j => by
    have : u (j+1) = 8*(u j*2^p) := by
      change 2^((j+1)*(p+3)+i) = 8*(2^(j*(p+3)+i)*2^p)
      rw [show (j+1)*(p+3)+i = j*(p+3)+i+p+3 by ring,pow_add,pow_add _ _ p]; ring
    have b : u j ≤ u j*2^p := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos p)
    have := u1 j
    change u j-1+(6*(u j*2^p)+1) ≤ u (j+1)-1
    omega
  have top : ∑' j, nu (DD^[u j-1] ⁻¹' Dig (6*(u j*2^p)+1) (Q j)) = ⊤ := by
    by_contra n
    have s := ENNReal.summable_toReal n
    refine d2 (.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun j => ?_) (s.mul_left (3/2)))
    have := hm j
    rw [measureReal_def (s := DD^[u j-1] ⁻¹' _)] at this
    linarith
  have one := measure_limsup_eq_one (fun j => measurable_DD.iterate _ (meas_Dig _ _)) ind top
  have fr : ∀ᵐ x ∂nu, ∃ᶠ j in atTop, x ∈ DD^[u j-1] ⁻¹' Dig (6*(u j*2^p)+1) (Q j) := by
    have := (prob_compl_eq_zero_iff (.measurableSet_limsup fun j => measurable_DD.iterate _ (meas_Dig _ _))).2 one
    rw [← mem_ae_iff] at this
    exact Filter.Eventually.mono this fun x hx => mem_limsup_iff_frequently_mem.1 hx
  obtain ⟨x,f,e,pt,l⟩ := (fr.and ((ae_all_iff.2 hQ).and (pt_ae.and chip_spec))).exists
  have key : c/(1+(1/2)^p) ≤ gam*chip := by
    refine l.ge_of fun ε he => frequently_atTop.2 fun a => ?_
    obtain ⟨j,ja,hj⟩ := (frequently_atTop.1 f) a
    have g := (e j).1 hj
    rw [Nat.sub_add_cancel (u1 j)] at g
    obtain ⟨⟨h,h1,h2,h3⟩,-⟩ := g
    obtain ⟨r1,r2⟩ := lemma_82b h (u j) pt.mem (pt.ret _)
    have h3 := (late_iff r1).1 h3
    have uj : j < u j := by
      refine Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
      nlinarith
    refine ⟨h+u j,by omega,?_⟩
    have h0 : (0:ℝ) < h+u j := by
      have : (0:ℝ) < u j := by exact_mod_cast u1 j
      positivity
    have H : (u j:ℝ) ≤ h*(1/2)^p := by
      have : ((u j*2^p:ℕ):ℝ) ≤ h := by exact_mod_cast h1
      push_cast at this
      rw [one_div_pow,mul_one_div,le_div_iff₀ (by positivity)]; exact this
    have L : c*h < Real.log (Th (h+u j) x) := by
      rw [Real.lt_log_iff_exp_lt (by exact_mod_cast (ret_spec (pt.ret _)).1)]
      exact h3.trans_le (by exact_mod_cast r2)
    refine (sub_lt_self _ he).trans_le ?_
    rw [vv,div_le_div_iff₀ (by positivity) (by push_cast; exact h0)]
    push_cast
    have P : (0:ℝ) < (1/2)^p := by positivity
    nlinarith [mul_le_mul_of_nonneg_left H c0.le,mul_lt_mul_of_pos_right L (show (0:ℝ) < 1+(1/2)^p by positivity)]
  rwa [div_le_iff₀ (by positivity)] at key

lemma hb_nn : 0 ≤ hb := by
  by_cases h : Ergodic (zsh 1) nu
  · exact (ergodic_case h).2.1.ge
  · exact le_trans (mul_nonneg (by norm_num) (Real.binEntropy_nonneg (by norm_num) (by norm_num))) (hb_ge h)

/-- **Theorem 8.3.** -/
theorem theorem_83 : IsLUB {c : ℝ | 0 < c ∧ c ≤ Real.log 3 ∧ ¬Summable fun l => nu.real (El c l)} (gam*chip) := by
  have g0 := gam_pos
  have B := theorem_81.2
  constructor
  · rintro c ⟨c0,c1,d⟩
    have t : Tendsto (fun p : ℕ => gam*chip*(1+(1/2:ℝ)^p)) atTop (𝓝 (gam*chip*(1+0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_add 1).const_mul _
    rw [add_zero,mul_one] at t
    exact ge_of_tendsto' t (shell_ge c0 c1 d)
  · intro b hb'
    by_contra! n
    have G : gam ≤ gam*chip := le_mul_of_one_le_right g0.le (B.1.trans B.2.1)
    obtain ⟨c,c1,c2⟩ := exists_between (max_lt n (g0.trans_le G))
    have top : gam*chip ≤ Real.log 3 := by
      have := B.2.2
      rw [← kap_eq,kap,le_div_iff₀ g0] at this
      linarith [hb_nn]
    refine absurd (hb' ⟨(le_max_right _ _).trans_lt c1,c2.le.trans top,fun s => ?_⟩)
      (not_le.2 ((le_max_left _ _).trans_lt c1))
    have bc : ∀ᵐ x ∂nu, ∀ᶠ l in atTop, x ∉ El c l := by
      refine ae_eventually_notMem ?_
      simpa only [ofReal_measureReal (measure_ne_top nu _)] using s.tsum_ofReal_ne_top
    obtain ⟨x,e,l,p⟩ := (bc.and (chip_spec.and pt_ae)).exists
    obtain ⟨L,hL⟩ := eventually_atTop.1 e
    have f := l.2 (gam*chip-c) (by linarith)
    obtain ⟨h,h1,h2⟩ := frequently_atTop.1 f (2^L)
    have h0 : h ≠ 0 := by have := Nat.two_pow_pos L; omega
    refine hL (Nat.log 2 h) (Nat.le_log_of_pow_le (by norm_num) h1) ⟨h,Nat.pow_log_le_self 2 h0,
      Nat.lt_pow_succ_log_self (by norm_num) h,?_⟩
    have h2 : c < Real.log (Th h x)/h := by rw [sub_sub_cancel] at h2; exact h2
    rw [lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h0)] at h2
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (ret_spec (p.ret h)).1)).1 h2

/-- **Theorem 8.3, the last claim.** -/
theorem theorem_83b {c a : ℝ} (c1 : gam < c) (c2 : c ≤ Real.log 3) (ha : 0 < a)
    (H : ∀ᶠ l : ℕ in atTop, ∃ h : ℕ, 2^l ≤ h ∧ h < 2^(l+1) ∧ a/l ≤ nu.real {x | Real.exp (c*h) < Th h x}) :
    c/gam ≤ chip ∧ 1 < c/gam ∧ c-gam ≤ bal*Real.log 2 := by
  have g0 := gam_pos
  have d : ¬Summable fun l => nu.real (El c l) := by
    intro s
    have t : Summable fun l : ℕ => a/(l:ℝ) := by
      refine s.of_norm_bounded_eventually_nat ?_
      filter_upwards [H] with l h
      obtain ⟨h,h1,h2,h3⟩ := h
      rw [Real.norm_of_nonneg (by positivity)]
      exact h3.trans (measureReal_mono (fun x hx => ⟨h,h1,h2,hx⟩) (measure_ne_top _ _))
    refine Real.not_summable_one_div_natCast ((t.mul_left a⁻¹).congr fun l => ?_)
    field_simp
  have k := theorem_83.1 ⟨g0.trans c1,c2,d⟩
  have B := theorem_81.2.2.2
  have e : gam*(1+bal*Real.log 2/gam) = gam+bal*Real.log 2 := by field_simp
  have := mul_le_mul_of_nonneg_left B g0.le
  refine ⟨by rw [div_le_iff₀ g0]; linarith,(one_lt_div g0).2 c1,by linarith⟩

end Kol.Dk
#print axioms Kol.Dk.theorem_83
#print axioms Kol.Dk.theorem_83b
