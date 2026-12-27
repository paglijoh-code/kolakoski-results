import DkWords

/-! dekking-law, Corollary 8.6. -/
namespace Kol.Dk
open Kol.OM (cpl)
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
variable {u : ℕ → ℝ}

/-- u does not tend to 0 (for u ≥ 0). -/
def Often (u : ℕ → ℝ) : Prop := ∃ a : ℝ, 0 < a ∧ ∃ᶠ n : ℕ in atTop, a ≤ u n
lemma often_iff (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1) : 0 < limsup u atTop ↔ Often u := by
  have b : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨1,h1⟩
  have c : IsCoboundedUnder (· ≤ ·) atTop u := (isBoundedUnder_of ⟨0,h0⟩ : IsBoundedUnder (· ≥ ·) atTop u).isCoboundedUnder_le
  constructor
  · intro h
    exact ⟨_,half_pos h,(frequently_lt_of_lt_limsup c (half_lt_self h)).mono fun _ a => a.le⟩
  · rintro ⟨a,a0,h⟩
    exact a0.trans_le (le_limsup_of_frequently_le h b)

/-- The three tails of Corollary 8.6(c). -/
noncomputable def w2 (ε : ℝ) (n : ℕ) : ℝ := nu.real {x | (n:ℝ)^(1+ε) < tn n x}
noncomputable def w3 (ε : ℝ) (h : ℕ) : ℝ := nu.real {x | Real.exp (ε*gam*h) < tau h x}

lemma lin {s t : ℝ} (h : s < t) (c : ℝ) : ∀ᶠ L : ℝ in atTop, s*L+c ≤ t*L := by
  filter_upwards [eventually_ge_atTop (c/(t-s))] with L a
  rw [div_le_iff₀ (by linarith)] at a; linarith
lemma tiny {C D : ℝ} (hC : 0 ≤ C) (hD : 0 < D) : ∃ e : ℝ, 0 < e ∧ e < 1 ∧ e*C < D := by
  refine ⟨min (1/2) (D/(C+1)),lt_min (by norm_num) (by positivity),(min_le_left _ _).trans_lt (by norm_num),?_⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hC).trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith

lemma step12 {ε d : ℝ} (hd : 0 ≤ d) (h : d < ε) (H : Often (VV8 ε)) : Often (w2 d) := by
  obtain ⟨a,a0,H⟩ := H
  refine ⟨a/4,by linarith,(H.and_eventually ((eventually_ge_atTop (max 1 ⌈4/a⌉₊)).and
    (tendsto_logn.eventually (lin (show 1+d < 1+ε by linarith) (-Real.log (a/2)))))).mono fun n k => ?_⟩
  obtain ⟨k,n1,l⟩ := k
  have n0 : (0:ℝ) < n := by exact_mod_cast (le_max_left _ _).trans n1
  have n2 : 1/(n:ℝ) ≤ a/4 := by
    have : 4/a ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans n1)
    rw [div_le_iff₀ a0] at this
    rw [div_le_iff₀ n0]; linarith
  have v := V_up a0 ((le_max_left _ _).trans n1) (hd.trans_lt h)
  have p : (n:ℝ)^(1+d) ≤ a/2*(n:ℝ)^(1+ε) := by
    refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow n0,Real.log_rpow n0]; linarith
  have q : nu.real {x | a/2*(n:ℝ)^(1+ε) < rn n x} ≤ w2 d n := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [rn_le_tn] with x r b
    have b : a/2*(n:ℝ)^(1+ε) < rn n x := b
    exact (p.trans_lt b).trans_le (by exact_mod_cast r n)
  linarith

lemma step21 {ε d : ℝ} (hd : 0 ≤ d) (h : d < ε) (H : Often (w2 ε)) : Often (VV8 d) := by
  obtain ⟨a,a0,H⟩ := H
  have T : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n+1) tendsto_id
  refine ⟨a,a0,T.frequently ((H.and_eventually ((eventually_ge_atTop 1).and
    (tendsto_logn.eventually (lin (show 1+d < 1+ε by linarith) ((1+d)*Real.log 3))))).mono fun n k => ?_)⟩
  obtain ⟨k,n1,l⟩ := k
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  refine k.trans ((le_of_eq (tn_law n _)).trans (le_trans ?_ (V_low (by omega))))
  refine measureReal_mono (fun x (a : (n:ℝ)^(1+ε) < rn (2*n+1) x) =>
    show ((2*n+1:ℕ):ℝ)^(1+d) < rn (2*n+1) x from lt_of_le_of_lt ?_ a) (measure_ne_top _ _)
  have n3 : ((2*n+1:ℕ):ℝ) ≤ 3*n := by push_cast; linarith [show (1:ℝ) ≤ n by exact_mod_cast n1]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) n3 (by linarith)).trans ?_
  refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
  rw [Real.log_rpow (by positivity),Real.log_rpow n0,Real.log_mul (by norm_num) n0.ne']; linarith

lemma move {A B C : ℕ → Set (ℤ → Bool)} {a : ℝ} (a0 : 0 < a) (H : ∃ᶠ n : ℕ in atTop, a ≤ nu.real (A n))
    (z : Tendsto (fun n => nu.real (B n)) atTop (𝓝 0)) (s : ∀ᶠ n in atTop, ∀ᵐ x ∂nu, x ∈ A n → x ∈ B n ∪ C n) :
    ∃ᶠ n : ℕ in atTop, a/2 ≤ nu.real (C n) := by
  refine (H.and_eventually ((z.eventually (gt_mem_nhds (half_pos a0))).and s)).mono fun n k => ?_
  have := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae k.2.2)).trans (measureReal_union_le (μ := nu) (B n) (C n))
  change nu.real (A n) ≤ _ at this
  linarith [k.1,k.2.1]

lemma T0 : ∀ᵐ x ∂nu, (∀ h, (0:ℝ) < Th h x) ∧ ∀ n, (0:ℝ) < tn n x := by
  filter_upwards [rt_ae nu_mem,win_returns] with x r w
  exact ⟨fun h => by exact_mod_cast (ret_spec (r h)).1,fun n => by exact_mod_cast (ret_spec (w n)).1⟩
lemma m_nat {f : (ℤ → Bool) → ℕ} (h : Measurable f) : Measurable fun x => (f x:ℝ) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp h

lemma step32 {ε d : ℝ} (hd : 0 ≤ d) (h : d < ε) (H : Often (w3 ε)) : Often (w2 d) := by
  have g0 := gam_pos
  obtain ⟨a,a0,H⟩ := H
  obtain ⟨e,e0,e1,e2⟩ := tiny (C := gam*(1+ε)+2) (D := gam*(ε-d)) (by nlinarith) (mul_pos g0 (by linarith))
  have K := late_sites (α := ε*gam) e0 (half_lt_self a0) H
  let N (h : ℕ) : ℕ := ⌈Real.exp (gam*(h+1)/(1-e))⌉₊
  have N1 (h : ℕ) : Real.exp (gam*(h+1)/(1-e)) ≤ N h := Nat.le_ceil _
  have N0 (h : ℕ) : (0:ℝ) < N h := (Real.exp_pos _).trans_le (N1 h)
  have L1 (h : ℕ) : gam*(h+1)/(1-e) ≤ Real.log (N h) := (Real.le_log_iff_exp_le (N0 h)).2 (N1 h)
  have L2 (h : ℕ) : Real.log (N h) ≤ gam*(h+1)/(1-e)+1 := by
    rw [Real.log_le_iff_le_exp (N0 h),Real.exp_add]
    have : (N h:ℝ) < Real.exp (gam*(h+1)/(1-e))+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have o : 1 ≤ Real.exp (gam*(h+1)/(1-e)) := Real.one_le_exp (div_nonneg (by positivity) (by linarith))
    nlinarith [Real.add_one_le_exp (1:ℝ)]
  have hN : Tendsto N atTop atTop := by
    refine tendsto_natCast_atTop_iff (R := ℝ) |>.1 (tendsto_atTop_mono N1 (Real.tendsto_exp_atTop.comp ?_))
    refine Tendsto.atTop_div_const (by linarith) (Tendsto.const_mul_atTop g0 ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have z : Tendsto (fun h => nu.real {x | (tn (N h) x:ℝ) < Th h x}) atTop (𝓝 0) := by
    refine ev_zero (fun h => measurableSet_lt (m_nat (measurable_tn _)) (m_nat (measurable_Th h))) ?_
    filter_upwards [scale_ae,T0] with x s t
    filter_upwards [hN.eventually (s.rel e e0 e1)] with h r b
    have b : (tn (N h) x:ℝ) < Th h x := b
    have m : h ≤ ⌊(1-e)*Real.log (N h)/gam⌋₊ := Nat.le_floor (by
      have := L1 h
      rw [div_le_iff₀ (by linarith)] at this
      rw [le_div_iff₀ g0]; nlinarith)
    exact absurd (Real.log_lt_log (t.2 _) b) (not_lt.2 ((s.mono m).trans r.1))
  refine ⟨a/2/2,by linarith,hN.frequently (move (half_pos a0) K z ?_)⟩
  have sl : (1+d)*gam/(1-e) < gam+ε*gam-2*e := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (lin sl ((1+d)*(gam/(1-e)+1)))] with h l
  refine .of_forall fun x b => ?_
  rcases lt_or_ge (tn (N h) x:ℝ) (Th h x) with q | q
  · exact Or.inl q
  · suffices g : (N h:ℝ)^(1+d) ≤ Real.exp ((gam+ε*gam-2*e)*h) from
      Or.inr (g.trans_lt (lt_of_lt_of_le b q))
    rw [← Real.log_le_iff_le_exp (Real.rpow_pos_of_pos (N0 h) _),Real.log_rpow (N0 h)]
    refine (mul_le_mul_of_nonneg_left (L2 h) (by linarith)).trans (le_trans (le_of_eq ?_) l)
    ring

lemma step23 {ε d : ℝ} (hd : 0 ≤ d) (h : d < ε) (H : Often (w2 ε)) : Often (w3 d) := by
  have g0 := gam_pos
  obtain ⟨a,a0,H⟩ := H
  obtain ⟨e,e0,e1,e2⟩ := tiny (C := gam*(1+d)+6) (D := gam*(ε-d)) (by nlinarith) (mul_pos g0 (by linarith))
  let K (n : ℕ) : ℕ := ⌈(1+e)*Real.log n/gam⌉₊
  have K1 (n : ℕ) : (K n:ℝ) ≤ (1+e)*Real.log n/gam+1 :=
    (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith) (Real.log_natCast_nonneg n)) g0.le)).le
  have hK : Tendsto K atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp (Tendsto.atTop_div_const g0 (Tendsto.const_mul_atTop (by linarith) tendsto_logn))
  have z : Tendsto (fun n => nu.real {x | (Th (K n) x:ℝ) < tn n x}) atTop (𝓝 0) := by
    refine ev_zero (fun h => measurableSet_lt (m_nat (measurable_Th _)) (m_nat (measurable_tn _))) ?_
    filter_upwards [scale_ae,T0] with x s t
    filter_upwards [s.rel e e0 e1] with n r b
    exact absurd (Real.log_lt_log (t.1 _) b) (not_lt.2 r.2)
  have M : ∃ᶠ n : ℕ in atTop, a/2 ≤ nu.real {x | Real.exp ((gam+d*gam+3*e)*K n) < Th (K n) x} := by
    refine move a0 H z ?_
    have sl : (gam+d*gam+3*e)*((1+e)/gam) < 1+ε := by
      rw [← mul_div_assoc,div_lt_iff₀ g0]; nlinarith [mul_pos e0 (show 0 < 1-e by linarith)]
    filter_upwards [tendsto_logn.eventually (lin sl (gam+d*gam+3*e)),eventually_ge_atTop 1] with n l n1
    have n0 : (0:ℝ) < n := by exact_mod_cast n1
    refine .of_forall fun x b => ?_
    rcases lt_or_ge (Th (K n) x:ℝ) (tn n x) with q | q
    · exact Or.inl q
    · suffices g : Real.exp ((gam+d*gam+3*e)*K n) ≤ (n:ℝ)^(1+ε) from
        Or.inr (g.trans_lt (lt_of_lt_of_le b q))
      rw [← Real.le_log_iff_exp_le (Real.rpow_pos_of_pos n0 _),Real.log_rpow n0]
      refine (mul_le_mul_of_nonneg_left (K1 n) (by positivity)).trans (le_trans (le_of_eq ?_) l)
      ring
  exact ⟨a/2/2,by linarith,late_tiles (α := d*gam) e0 (half_lt_self (half_pos a0)) (hK.frequently M)⟩

lemma chip2 {ε : ℝ} (H : Often (w2 ε)) : 1+ε ≤ chip := by
  obtain ⟨a,a0,H⟩ := H
  by_contra! n
  have z : Tendsto (w2 ε) atTop (𝓝 0) := by
    refine ev_zero (fun n => measurableSet_lt measurable_const (m_nat (measurable_tn n))) ?_
    filter_upwards [theorem_81.1] with x l
    filter_upwards [l.2.2.1.1 (1+ε-chip) (by linarith),tendsto_logn.eventually_gt_atTop 0,eventually_ge_atTop 1]
      with n k h0 n1 b
    have b : (n:ℝ)^(1+ε) < tn n x := b
    have p : (0:ℝ) < n := by exact_mod_cast n1
    rw [add_sub_cancel,div_lt_iff₀ h0] at k
    have := Real.log_lt_log (Real.rpow_pos_of_pos p _) b
    rw [Real.log_rpow p] at this; linarith
  obtain ⟨n,p,q⟩ := (H.and_eventually (z.eventually (gt_mem_nhds a0))).exists
  linarith
lemma chip1 {ε : ℝ} (h : 0 < ε) (H : Often (VV8 ε)) : 1+ε ≤ chip := by
  refine le_of_forall_pos_le_add fun e he => ?_
  have := chip2 (step12 (d := max 0 (ε-e)) (le_max_left _ _) (max_lt h (by linarith)) H)
  linarith [le_max_right 0 (ε-e)]
lemma chip3 {ε : ℝ} (h : 0 < ε) (H : Often (w3 ε)) : 1+ε ≤ chip := by
  refine le_of_forall_pos_le_add fun e he => ?_
  have := chip2 (step32 (d := max 0 (ε-e)) (le_max_left _ _) (max_lt h (by linarith)) H)
  linarith [le_max_right 0 (ε-e)]

/-- **Corollary 8.6(a).** -/
theorem corollary_86a {ε a : ℝ} (h : 0 < ε) (a0 : 0 < a) (H : ∃ᶠ n : ℕ in atTop, a ≤ VV8 ε n) :
    1+ε ≤ chip ∧ ε*gam/Real.log 2 ≤ bal ∧ (∃ η, Gd η ∧ η.map cpl = η ∧ freq η = 1/2) ∧
    (27/67*Real.log 2/gam < ε → Ergodic (zsh 1) nu) ∧ (0.689 ≤ ε → Ergodic (zsh 1) nu) := by
  have g0 := gam_pos
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have c := chip1 h ⟨a,a0,H⟩
  have b := theorem_81.2.2.2
  have d : ε ≤ bal*Real.log 2/gam := by linarith
  rw [le_div_iff₀ g0] at d
  have f : ε*gam/Real.log 2 ≤ bal := by rwa [div_le_iff₀ l2]
  exact ⟨c,f,balanced_exists (lt_of_lt_of_le (by positivity) f),fun q => theorem_81d (by linarith),
    fun q => theorem_81d_number (by norm_num at q ⊢; linarith)⟩

/-- **Corollary 8.6(b).** -/
theorem corollary_86b {ε : ℝ} (h : 0 < ε) (c : chip-1 < ε) : Tendsto (VV8 ε) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a a0 => .of_forall fun n => a0.trans_le (V_nonneg ε n),fun a a0 => ?_⟩
  by_contra n
  have := chip1 h ⟨a,a0,(not_eventually.1 n).mono fun n b => not_lt.1 b⟩
  linarith
theorem corollary_86b_zero (b : bal = 0) {ε : ℝ} (h : 0 < ε) : Tendsto (VV8 ε) atTop (𝓝 0) := by
  refine corollary_86b h ?_
  have := theorem_81.2.2.2
  rw [b,zero_mul,zero_div] at this; linarith
theorem chip_le : chip-1 ≤ Real.log 2/Real.log (3/2) ∧ Real.log 2/Real.log (3/2) < 1.7096 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have b1 : bal ≤ 1 := measureReal_le_one
  constructor
  · have := theorem_81.2.2.2
    have : bal*Real.log 2/gam ≤ Real.log 2/Real.log (3/2) :=
      div_le_div₀ l2.le (by nlinarith) l3 gam_ge
    linarith
  · rw [div_lt_iff₀ l3,Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_three_gt_d9]
theorem corollary_86b_all {ε : ℝ} (h : 1.7096 ≤ ε) : Tendsto (VV8 ε) atTop (𝓝 0) :=
  corollary_86b (by norm_num at h; linarith) (by linarith [chip_le.1,chip_le.2])

/-- The supremum of the ε > 0 with property P, and 0 if there is none. -/
noncomputable def sup0 (P : ℝ → Prop) : ℝ := sSup {ε | ε = 0 ∨ 0 < ε ∧ P ε}
lemma sup0_bdd {P : ℝ → Prop} (h : ∀ ε, 0 < ε → P ε → 1+ε ≤ chip) : ∀ ε ∈ {ε | ε = 0 ∨ 0 < ε ∧ P ε}, ε ≤ chip-1 := by
  rintro ε (rfl | ⟨a,b⟩)
  · linarith [theorem_81.2.1,theorem_81.2.2.1]
  · linarith [h ε a b]
lemma sup0_le {P Q : ℝ → Prop} (hQ : ∀ ε, 0 < ε → Q ε → 1+ε ≤ chip) (h : ∀ ε d, 0 ≤ d → d < ε → P ε → Q d) :
    sup0 P ≤ sup0 Q := by
  have b : BddAbove {ε | ε = 0 ∨ 0 < ε ∧ Q ε} := ⟨_,fun _ => sup0_bdd hQ _⟩
  have z : 0 ≤ sup0 Q := le_csSup b (Or.inl rfl)
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro ε (rfl | ⟨a,p⟩)
  · exact z
  · refine le_of_forall_lt fun d hd => ?_
    obtain ⟨c,c1,c2⟩ := exists_between hd
    rcases le_or_gt c 0 with q | q
    · linarith
    · exact c1.trans_le (le_csSup b (Or.inr ⟨q,h ε c q.le c2 p⟩))

/-- **Corollary 8.6(c).** -/
theorem corollary_86c :
    sup0 (fun ε => 0 < limsup (VV8 ε) atTop) = sup0 (fun ε => 0 < limsup (w2 ε) atTop) ∧
    sup0 (fun ε => 0 < limsup (w2 ε) atTop) = sup0 (fun ε => 0 < limsup (w3 ε) atTop) ∧
    sup0 (fun ε => 0 < limsup (VV8 ε) atTop) ≤ chip-1 := by
  have e1 (ε : ℝ) := often_iff (V_nonneg ε) (V_le ε)
  have e2 (ε : ℝ) := often_iff (u := w2 ε) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  have e3 (ε : ℝ) := often_iff (u := w3 ε) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  simp only [e1,e2,e3]
  refine ⟨le_antisymm (sup0_le (fun _ _ => chip2) fun _ _ => step12) (sup0_le (fun _ => chip1) fun _ _ => step21),
    le_antisymm (sup0_le (fun _ => chip3) fun _ _ => step23) (sup0_le (fun _ _ => chip2) fun _ _ => step32),
    csSup_le ⟨0,Or.inl rfl⟩ (sup0_bdd fun _ => chip1)⟩

/-- The hypothesis of (a) holds for some ε, η if and only if that of Theorem 8.4 holds for some α, a. -/
theorem hypotheses_equal : (∃ ε a : ℝ, 0 < ε ∧ 0 < a ∧ ∃ᶠ n : ℕ in atTop, a ≤ VV8 ε n) ↔
    ∃ α a : ℝ, 0 < α ∧ 0 < a ∧ ∃ᶠ h : ℕ in atTop, a ≤ nu.real {x | Real.exp (α*h) < tau h x} := by
  have g0 := gam_pos
  constructor
  · rintro ⟨ε,a,e0,a0,H⟩
    obtain ⟨b,b0,K⟩ := step23 (d := ε/3) (ε := ε/2) (by linarith) (by linarith)
      (step12 (by linarith) (by linarith) ⟨a,a0,H⟩)
    exact ⟨ε/3*gam,b,by positivity,b0,K⟩
  · rintro ⟨α,a,e0,a0,H⟩
    have K : Often (w3 (α/gam)) := ⟨a,a0,by unfold w3; rwa [div_mul_cancel₀ _ g0.ne']⟩
    have p : 0 < α/gam := div_pos e0 g0
    obtain ⟨b,b0,K⟩ := step21 (d := α/gam/3) (ε := α/gam/2) (by linarith) (by linarith)
      (step32 (by linarith) (by linarith) K)
    exact ⟨α/gam/3,b,by linarith,b0,K⟩

end Kol.Dk
#print axioms Kol.Dk.corollary_86a
#print axioms Kol.Dk.corollary_86b_all
#print axioms Kol.Dk.corollary_86c
#print axioms Kol.Dk.hypotheses_equal
