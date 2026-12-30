import SrMeanB
import SrWord
import OdMain

/-! short-returns: the sufficient estimate (2.1), Corollary 9 and the order of the sufficient
conditions. The value of δ enters as the hypothesis `dl < 348/10^12`. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology
variable {x y : ℤ → Bool}

lemma pr_or (n : ℕ) {E F G : List Bool → Prop} (h : ∀ s, s.length = n → E s → F s ∨ G s) :
    pr n E ≤ pr n F+pr n G := by
  classical
  refine (pr_mono n h).trans ?_
  unfold pr
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  beta_reduce
  rw [← Nat.cast_add]
  refine Nat.cast_le.2 (le_trans (Finset.card_le_card fun s hs => ?_) (Finset.card_union_le _ _))
  simpa using hs

/-- The levels m < n at which 2^b divides the length. -/
def Hi (b n : ℕ) (V s : List Bool) : ℕ := ((Finset.range n).filter fun m => 2^b ∣ Ln val V s m).card

/-- The probability of the event 𝒟_n(V) in (2.1). -/
noncomputable def Dn (n : ℕ) (V : List Bool) : ℝ := pr n fun s =>
  (∀ m < n, 2 ∣ Ln val V s m) ∧ (1-1/10^5 : ℝ)*n ≤ Hi 11 n V s

/-- The bound of Theorem 3 in the form 4e^{-rn}. -/
lemma three_num {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) {q r : ℝ} (hq : 0 ≤ q)
    (hr : r ≤ q*(1/2)^a/(2*a)) (V : List Bool) :
    pr n (fun s => (∀ m < n, 2 ∣ Ln val V s m) ∧
      q*n ≤ ((Finset.range n).filter fun m => ¬2^(a+1) ∣ Ln val V s m).card) ≤ 4*Real.exp (-r*n) := by
  refine (theorem_three (by decide) V ha hn q).trans ?_
  have a0 : (0:ℝ) < a := Nat.cast_pos.2 ha
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  have z1 : ((1:ℝ)/2)^a ≤ 1/2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ha
  have z0 : (0:ℝ) < (1/2)^a := by positivity
  generalize ((1:ℝ)/2)^a = z at *
  have p : 0 < 1-z := by linarith
  rw [Real.rpow_sub p,Real.rpow_two,div_le_iff₀ (by positivity)]
  have e : (1-z)^(q*n/(2*a)) ≤ Real.exp (-r*n) := by
    refine (Real.rpow_le_rpow p.le (by have := Real.add_one_le_exp (-z); linarith :
      1-z ≤ Real.exp (-z)) (by positivity)).trans ?_
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hr n0.le
    have e : q*z/(2*a)*n = z*(q*n/(2*a)) := by ring
    linarith
  have s : 1 ≤ 4*(1-z)^2 := by nlinarith
  have := mul_le_mul_of_nonneg_left s (Real.exp_pos (-r*n)).le
  linarith

lemma Hi_add (b n : ℕ) (V s : List Bool) :
    Hi b n V s+((Finset.range n).filter fun m => ¬2^b ∣ Ln val V s m).card = n := by
  rw [Hi,Finset.card_filter_add_card_filter_not,Finset.card_range]

/-- fix_n(V) and Pr(𝒟_n(V)) differ little. -/
lemma fix_Dn {n : ℕ} (hn : 1 ≤ n) (V : List Bool) :
    fixn val n V ≤ Dn n V+4*Real.exp (-(48/10^11)*n) := by
  rw [fixn_eq]
  refine (pr_or n fun s _ h => ?_).trans (add_le_add le_rfl (three_num (a := 10) (n := n) (by norm_num) hn
    (q := 1/10^5) (by norm_num) (by norm_num) V))
  by_cases c : (1-1/10^5 : ℝ)*n ≤ Hi 11 n V s
  · exact .inl ⟨h,c⟩
  · refine .inr ⟨h,?_⟩
    have := congrArg (Nat.cast (R := ℝ)) (Hi_add 11 n V s)
    push_cast at this
    linarith

/-- For large n a term with a smaller rate wins. -/
lemma rate {C κ κ' r : ℝ} (hC : 0 ≤ C) (h : κ < κ') (hr : κ' ≤ r) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-κ'*n)+C*Real.exp (-r*n) < Real.exp (-κ*n) := by
  have t : Tendsto (fun n : ℕ => Real.exp ((κ'-κ)*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 h))
  filter_upwards [t.eventually_gt_atTop (1+C)] with n a
  have b : Real.exp (-r*n) ≤ Real.exp (-κ'*n) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) n); linarith)
  have e : Real.exp (-κ*n) = Real.exp ((κ'-κ)*n)*Real.exp (-κ'*n) := by
    rw [← Real.exp_add]; congr 1; ring
  have := mul_lt_mul_of_pos_right a (Real.exp_pos (-κ'*n))
  have := mul_le_mul_of_nonneg_left b hC
  rw [e]; linarith

/-- The conclusion of Theorem 2(b), for all γ > 0 and η > δ. -/
def Returns : Prop := ∀ γ η : ℝ, 0 < γ → dl < η →
  ∀ᶠ n : ℕ in atTop, Real.exp (-η*n) ≤ SM (fixn val n) n ⌊Real.exp (γ*n)⌋₊

theorem returns_zero (h : bal = 0) : Returns := fun _ _ a b => theorem_two_b h a b

lemma returns_word (M : Returns) {γ κ : ℝ} (hγ : 0 < γ) (hκ : dl < κ) :
    ∀ᶠ n : ℕ in atTop, ∃ V : List Bool, DB.Smooth V ∧ Even V.length ∧ V ≠ [] ∧
      (V.length:ℝ) ≤ Real.exp (γ*n) ∧ Real.exp (-κ*n) ≤ fixn val n V := by
  filter_upwards [M _ _ (lt_min hγ (show 0 < (κ-dl)/4 by linarith))
    (show dl < (κ+dl)/2 by linarith),eventually_ge_atTop 1] with n a n1
  exact word_step n1 (min_le_left _ _) (by have := min_le_right γ ((κ-dl)/4); linarith) a

/-- **Corollary 9(a)**: for all large n a smooth word V of even length ≤ e^{γn} such that with
probability ≥ e^{-3.6e-10 n} all lengths are even, 2^25 divides more than half of them, and 2^9
divides all but a share 1.5e-6. -/
theorem nine_a (hδ : dl < 348/10^12) (M : Returns) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∃ V : List Bool, DB.Smooth V ∧ Even V.length ∧ V ≠ [] ∧
      (V.length:ℝ) ≤ Real.exp (γ*n) ∧ Real.exp (-(36/10^11)*n) ≤ pr n fun s =>
        (∀ m < n, 2 ∣ Ln val V s m) ∧ (1/2:ℝ)*n < Hi 25 n V s ∧ (n:ℝ)-Hi 9 n V s < 15/10^7*n := by
  filter_upwards [returns_word M hγ (show dl < 35/10^11 by linarith),eventually_ge_atTop 1,
    rate (C := 8) (κ := 35/10^11) (κ' := 36/10^11) (r := 366/10^12) (by norm_num) (by norm_num) (by norm_num)]
    with n ⟨V,a,b,c,d,e⟩ n1 f
  refine ⟨V,a,b,c,d,?_⟩
  have g1 := three_num (a := 24) (n := n) (by norm_num) n1 (q := 1/2) (r := 366/10^12)
    (by norm_num) (by norm_num) V
  have g2 := three_num (a := 8) (n := n) (by norm_num) n1 (q := 15/10^7) (r := 366/10^12)
    (by norm_num) (by norm_num) V
  have o1 := pr_or n (E := fun s => ∀ m < n, 2 ∣ Ln val V s m)
    (F := fun s => (∀ m < n, 2 ∣ Ln val V s m) ∧ (1/2:ℝ)*n < Hi 25 n V s) (G := fun s =>
      (∀ m < n, 2 ∣ Ln val V s m) ∧
      (1/2:ℝ)*n ≤ ((Finset.range n).filter fun m => ¬2^(24+1) ∣ Ln val V s m).card) fun s _ h => by
    by_cases q : (1/2:ℝ)*n < Hi 25 n V s
    · exact .inl ⟨h,q⟩
    · refine .inr ⟨h,?_⟩
      have := congrArg (Nat.cast (R := ℝ)) (Hi_add 25 n V s)
      push_cast at this; linarith
  have o2 := pr_or n (E := fun s => (∀ m < n, 2 ∣ Ln val V s m) ∧ (1/2:ℝ)*n < Hi 25 n V s)
    (F := fun s => (∀ m < n, 2 ∣ Ln val V s m) ∧ (1/2:ℝ)*n < Hi 25 n V s ∧
      (n:ℝ)-Hi 9 n V s < 15/10^7*n) (G := fun s => (∀ m < n, 2 ∣ Ln val V s m) ∧
      (15/10^7:ℝ)*n ≤ ((Finset.range n).filter fun m => ¬2^(8+1) ∣ Ln val V s m).card) fun s _ h => by
    by_cases q : (n:ℝ)-Hi 9 n V s < 15/10^7*n
    · exact .inl ⟨h.1,h.2,q⟩
    · refine .inr ⟨h.1,?_⟩
      have := congrArg (Nat.cast (R := ℝ)) (Hi_add 9 n V s)
      push_cast at this; linarith
  rw [fixn_eq] at e
  linarith

/-- The word form (2.1) fails for all large n. -/
theorem word_fails (hδ : dl < 348/10^12) (M : Returns) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∃ V : List Bool, DB.Smooth V ∧ Even V.length ∧ V ≠ [] ∧
      (V.length:ℝ) ≤ Real.exp (γ*n) ∧ Real.exp (-(36/10^11)*n) < Dn n V := by
  filter_upwards [returns_word M hγ (show dl < 35/10^11 by linarith),eventually_ge_atTop 1,
    rate (C := 4) (κ := 35/10^11) (κ' := 36/10^11) (r := 48/10^11) (by norm_num) (by norm_num) (by norm_num)]
    with n ⟨V,a,b,c,d,e⟩ n1 f
  have := fix_Dn n1 V
  exact ⟨V,a,b,c,d,by linarith⟩

lemma SM_G {F : List Bool → ℝ} (h : ∀ V, 0 ≤ F V) (n : ℕ) {G G' : ℕ} (g : G ≤ G') : SM F n G ≤ SM F n G' :=
  Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl g) fun l _ _ => by
      split_ifs <;> first | exact h _ | exact le_rfl) (by positivity)

lemma SM_add {F F' : List Bool → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ V, F V ≤ F' V+b) (n G : ℕ) :
    SM F n G ≤ SM F' n G+G*b := by
  have one (T : List Bool) (i : ℕ) : rs' F G (Wty T) i ≤ rs' F' G (Wty T) i+G*b := by
    have e : (G:ℝ)*b = ∑ _l ∈ Finset.Icc 1 G, b := by simp
    rw [e,rs',rs',← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs
    · exact h _
    · linarith
  have t : (G:ℝ)*b = ∑ T ∈ KS n, ∑ i ∈ Finset.range (Wty T).length,
      (val ((Wty T).getD i false):ℝ)/3^(n+1)*(G*b) := by
    simp_rw [← Finset.sum_mul]; rw [SM_total,one_mul]
  rw [t,SM,SM,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (one T i) (by positivity)

/-- The mean form of (2.1) fails for all large n. -/
theorem mean_fails (hδ : dl < 348/10^12) (M : Returns) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(36/10^11)*n) < SM (Dn n) n ⌊Real.exp (γ*n)⌋₊ := by
  filter_upwards [M _ _ (lt_min hγ (show (0:ℝ) < 1/10^10 by norm_num)) (show dl < 35/10^11 by linarith),
    eventually_ge_atTop 1,
    rate (C := 4) (κ := 35/10^11) (κ' := 36/10^11) (r := 38/10^11) (by norm_num) (by norm_num) (by norm_num)]
    with n a n1 f
  set g := min γ (1/10^10) with hg
  have n0 := Nat.cast_nonneg (α := ℝ) n
  have b := SM_add (F' := Dn n) (by positivity) (fix_Dn n1) n ⌊Real.exp (g*n)⌋₊
  have c := SM_G (F := Dn n) (fun _ => pr_nonneg _ _) n (Nat.floor_le_floor
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left γ (1/10^10)) n0)))
  rw [← hg] at c
  have d : (⌊Real.exp (g*n)⌋₊:ℝ)*(4*Real.exp (-(48/10^11)*n)) ≤ 4*Real.exp (-(38/10^11)*n) := by
    have k : Real.exp (g*n)*Real.exp (-(48/10^11)*n) ≤ Real.exp (-(38/10^11)*n) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right (min_le_right γ (1/10^10)) n0
      rw [← hg] at this
      linarith
    have := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos (g*n)).le)
      (Real.exp_pos (-(48/10^11)*n)).le
    linarith
  linarith

/-- **(2.1)** for some γ > 0 and infinitely many n; V is not empty. -/
def EstWord : Prop := ∃ γ : ℝ, 0 < γ ∧ ∃ᶠ n : ℕ in atTop, ∀ V : List Bool, DB.Smooth V →
  Even V.length → V ≠ [] → (V.length:ℝ) ≤ Real.exp (γ*n) → Dn n V ≤ Real.exp (-(36/10^11)*n)
/-- The condition of Corollary 9(c). -/
def EstMean : Prop := ∃ γ : ℝ, 0 < γ ∧ ∃ᶠ n : ℕ in atTop,
  SM (Dn n) n ⌊Real.exp (γ*n)⌋₊ ≤ Real.exp (-(36/10^11)*n)
/-- The condition of Theorem R(b), to the right. -/
def Late : Prop := ∃ γ c : ℝ, 0 < γ ∧ 0 < c ∧
  ∃ᶠ n : ℕ in atTop, c ≤ nu.real {x | Real.exp (γ*n) < tau 1 n 1 x}

lemma not_word (hδ : dl < 348/10^12) (M : Returns) : ¬ EstWord := fun ⟨_,a,b⟩ => by
  obtain ⟨n,c,V,d,e,f,g,h⟩ := (b.and_eventually (word_fails hδ M a)).exists
  exact absurd (c V d e f g) (not_le.2 h)
lemma not_mean (hδ : dl < 348/10^12) (M : Returns) : ¬ EstMean := fun ⟨_,a,b⟩ => by
  obtain ⟨n,c,d⟩ := (b.and_eventually (mean_fails hδ M a)).exists
  exact absurd c (not_le.2 d)

/-- A positive 𝔟 gives a balanced ergodic law and smooth sequences with frequencies 1/2. -/
theorem half_of_bal (h : 0 < bal) : (∃ η, Gd η ∧ η.map OM.cpl = η) ∧ ∃ x ∈ Xs, ∀ s : ℤ, s = 1 ∨ s = -1 →
    Tendsto (fun n : ℕ => birkhoffAverage ℝ (zsh s)
      ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) n x) atTop (𝓝 (1/2)) := by
  obtain ⟨η,g,e⟩ := bal_exists h
  have := MX.prob g.1
  obtain ⟨x,a,b⟩ := ((ae_Xs g.1).and (Od.half_frequency g e)).exists
  exact ⟨⟨η,g,e⟩,x,a,b⟩

/-- **Corollary 9(b)**. -/
theorem nine_b (hδ : dl < 348/10^12) (h : EstWord) : 0 < bal :=
  lt_of_le_of_ne measureReal_nonneg fun e => not_word hδ (returns_zero e.symm) h
/-- **Corollary 9(c)**. -/
theorem nine_c (hδ : dl < 348/10^12) (h : EstMean) : 0 < bal :=
  lt_of_le_of_ne measureReal_nonneg fun e => not_mean hδ (returns_zero e.symm) h

/-! ### The order of the conditions -/

/-- An early return inside the 2n-cell is a near return. -/
lemma near_of_tau {n G : ℕ} (hx : x ∈ Xs) (e : ∃ i, 1 ≤ cp 1 n i x) (g : tau 1 n 1 x ≤ G)
    (h : tau 1 n 1 x ≤ Nr 1 n (n+n) x) : Near n G x := by
  have m := En_mono n hx
  have p : 1 ≤ cp 1 n (tau 1 n 1 x) x := Nat.sInf_mem (s := {i | 1 ≤ cp 1 n i x}) e
  obtain ⟨l,hl⟩ := Finset.card_pos.1 p
  simp only [Finset.mem_filter,Finset.mem_Icc,one_mul] at hl
  obtain ⟨⟨l1,l2⟩,l3⟩ := hl
  have b : Dk.En n x l < th (n+n) x := by
    by_contra q
    have : Nr 1 n (n+n) x ≤ (Finset.Icc 1 (l-1)).card := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter,Finset.mem_Icc,one_mul] at hi ⊢
      refine ⟨hi.1.1,?_⟩
      by_contra c
      have := m.monotone (show (l:ℤ) ≤ i by omega)
      omega
    rw [Nat.card_Icc] at this
    omega
  have lt : (l:ℤ) < th n (DD^[n] x) := by
    rw [← En_one (n+n),En_comp,En_one] at b
    exact m.lt_iff_lt.1 b
  exact ⟨l,Finset.mem_Icc.2 ⟨l1,l2.trans g⟩,lt,
    (claim_two n hx ⟨le_rfl,m (lt_add_one _)⟩).1 l3⟩

/-- **The order of the conditions**: without late returns the conclusion of Theorem 2(b) holds. -/
theorem returns_of_not_late (h : ¬ Late) : Returns := by
  intro γ η hγ hη
  have g0 := gam_pos
  set g := min γ (gam/4)
  have gp : 0 < g := lt_min hγ (by linarith)
  have A : ∀ᶠ n : ℕ in atTop, nu.real {x | Real.exp (g*n) < tau 1 n 1 x} < 1/4 := by
    by_contra c
    exact h ⟨g,1/4,gp,by norm_num,(not_eventually.1 c).mono fun n k => not_lt.1 k⟩
  have big : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.exp (gam/2*n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos g0))).eventually_ge_atTop _
  filter_upwards [mean_core (fun n : ℕ => ⌊Real.exp (γ*n)⌋₊) (show (0:ℝ) < 1/2 by norm_num) hη,A,
    (five_twelve (σ := 1) (Or.inl rfl) 2 (show 0 < gam/4 by linarith)).eventually_lt_const
      (show (0:ℝ) < 1/4 by norm_num),big] with n a b c d
  have n0 := Nat.cast_nonneg (α := ℝ) n
  refine a ?_
  have cov : nu.real univ ≤ nu.real ({x | Near n ⌊Real.exp (γ*n)⌋₊ x} ∪
      ({x | Real.exp (g*n) < tau 1 n 1 x} ∪ Bad 1 2 n (gam/4))) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs nu_mem,copies_ae 1 n 1] with x hx e _
    by_cases q1 : Real.exp (g*n) < tau 1 n 1 x
    · exact .inr (.inl q1)
    by_cases q2 : x ∈ Bad 1 2 n (gam/4)
    · exact .inr (.inr q2)
    refine .inl (near_of_tau hx e ?_ ?_)
    · exact Nat.le_floor ((not_lt.1 q1).trans (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (min_le_left _ _) n0)))
    · have k : gam*(((n+n:ℕ):ℝ)-n)-gam/4*n ≤ Real.log (1+Nr 1 n (n+n) x) :=
        not_lt.1 fun k => q2 ⟨n+n,by omega,by omega,k⟩
      push_cast at k
      have k := (Real.le_log_iff_exp_le (by positivity)).1 k
      have r : Real.exp (gam/4*n)*Real.exp (gam/2*n) ≤ 1+Nr 1 n (n+n) x := by
        rw [← Real.exp_add]
        exact le_trans (Real.exp_le_exp.2 (by linarith)) k
      have s := (not_lt.1 q1).trans (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (min_le_right γ (gam/4)) n0))
      have t : 1 ≤ Real.exp (gam/4*n) := Real.one_le_exp (by positivity)
      have u := mul_le_mul_of_nonneg_left d (Real.exp_pos (gam/4*n)).le
      have : (tau 1 n 1 x:ℝ) ≤ Nr 1 n (n+n) x := by linarith
      exact_mod_cast this
  rw [probReal_univ] at cov
  have := cov.trans ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  linarith

/-- (2.1) implies the condition of Theorem R(b). -/
theorem late_of_word (hδ : dl < 348/10^12) (h : EstWord) : Late :=
  by_contra fun q => not_word hδ (returns_of_not_late q) h
/-- The condition of Corollary 9(c) implies the condition of Theorem R(b). -/
theorem late_of_mean (hδ : dl < 348/10^12) (h : EstMean) : Late :=
  by_contra fun q => not_mean hδ (returns_of_not_late q) h

/-- The condition of Corollary U(a), limsup (1/n)ΣU(n,r) > 0, implies the condition of
Theorem R(b). -/
theorem late_of_U {c : ℝ} (hc : 0 < c) (h : ∃ᶠ n : ℕ in atTop,
    c*n ≤ ∑ r ∈ Finset.range n, UU n (r+1)) : Late := by
  have g0 := gam_pos
  have f : ∃ᶠ n : ℕ in atTop, c/4 ≤ UU n ⌈c/4*n⌉₊ := by
    refine (h.and_eventually (eventually_ge_atTop ⌈4/c⌉₊)).mono ?_
    rintro n ⟨a,b⟩
    by_contra q
    push Not at q
    have b : 4/c ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 b)
    have b' : 4 ≤ n*c := (div_le_iff₀ hc).1 b
    set t := ⌈c/4*n⌉₊
    have ht : (t:ℝ) < c/4*n+1 := Nat.ceil_lt_add_one (by positivity)
    have s : ∀ r ∈ Finset.range n, UU n (r+1) ≤ (if r < t then 1 else 0)+c/4 := fun r _ => by
      split_ifs with k
      · have := (UU_bounds n (r+1)).2; linarith
      · have := (UU_anti n (show t ≤ r+1 by omega)).trans q.le; linarith
    have s := Finset.sum_le_sum s
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one] at s
    have w : (((Finset.range n).filter (· < t)).card:ℝ) ≤ t := by
      have : ((Finset.range n).filter (· < t)).card ≤ (Finset.range t).card :=
        Finset.card_le_card fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2
      rw [Finset.card_range] at this; exact_mod_cast this
    linarith
  refine ⟨gam*c/16,c/8,by positivity,by positivity,(f.and_eventually ((theorem_R_c_prob (σ := 1) (Or.inl rfl)
    (θ := c/4) (ε := gam*c/8) (κ := c/8) (by positivity) (by positivity)).and
      (eventually_ge_atTop 1))).mono ?_⟩
  rintro n ⟨a,b,n1⟩
  refine le_trans (by linarith) (b.trans (measureReal_mono fun x k => ?_))
  refine lt_of_lt_of_le (Real.exp_lt_exp.2 ?_) (show _ ≤ _ from k)
  have : 0 < gam*c*n := mul_pos (mul_pos g0 hc) (Nat.cast_pos.2 n1)
  linarith

end Kol.Sr
#print axioms Kol.Sr.nine_a
#print axioms Kol.Sr.nine_b
#print axioms Kol.Sr.nine_c
#print axioms Kol.Sr.half_of_bal
#print axioms Kol.Sr.late_of_word
#print axioms Kol.Sr.late_of_mean
#print axioms Kol.Sr.late_of_U
