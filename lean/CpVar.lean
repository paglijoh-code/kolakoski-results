import CpThree

/-! two-copies, Proposition 7: words of variable length. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {c : (ℤ → Bool) → List Bool} {x y : ℤ → Bool} {η : Law} {P : Set (List Bool)}

/-- The word of x: its shortest beginning in P. It is empty if no beginning is in P. -/
noncomputable def wo (P : Set (List Bool)) (x : ℤ → Bool) : List Bool := by
  classical exact if h : ∃ n : ℕ, wd x 0 n ∈ P then wd x 0 (Nat.find h) else []

lemma wo_eq {n : ℕ} (h : wd x 0 n ∈ P) (hm : ∀ m < n, wd x 0 m ∉ P) : wo P x = wd x 0 n := by
  classical
  have e : ∃ n : ℕ, wd x 0 n ∈ P := ⟨n,h⟩
  rw [wo,dite_eq_left e,(Nat.find_eq_iff e).2 ⟨h,hm⟩]
lemma wo_none (h : ∀ n : ℕ, wd x 0 n ∉ P) : wo P x = [] := by
  classical
  rw [wo,dite_eq_right (by push Not; exact h)]

lemma wo_mem (h0 : [] ∉ P) (h : wo P x ∈ P) : wd x 0 (wo P x).length = wo P x := by
  classical
  by_cases e : ∃ n : ℕ, wd x 0 n ∈ P
  · rw [wo,dite_eq_left e,length_wd]
  · rw [wo_none (by push Not at e; exact e)] at h; exact absurd h h0

/-- If no word of P is a beginning of another, the word of x is w ∈ P exactly if x begins with w.
So the later copies are the places where w begins. -/
theorem wo_iff (h0 : [] ∉ P) (pf : ∀ u ∈ P, ∀ v ∈ P, u <+: v → u = v) {w : List Bool} (hw : w ∈ P) :
    wo P x = w ↔ wd x 0 w.length = w := by
  constructor
  · intro h
    have := wo_mem (x := x) h0 (h ▸ hw)
    rwa [h] at this
  · intro h
    refine (wo_eq (n := w.length) (by rwa [h]) fun m hm a => ?_).trans h
    have p : wd x 0 m <+: w := by
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_lt hm
      rw [← h,hr,add_assoc,wd_add]
      exact List.prefix_append _ _
    have := congrArg List.length (pf _ a _ hw p)
    rw [length_wd] at this
    omega

lemma cl_wo (P : Set (List Bool)) : Cl (wo P) := fun w => by
  have m (n : ℕ) (p : List Bool → Prop) : MeasurableSet {x : ℤ → Bool | p (wd x 0 n)} :=
    (isClopen_wd 0 n p).isOpen.measurableSet
  have e : {x | wo P x = w} = (⋃ n : ℕ, ({x | wd x 0 n ∈ P ∧ wd x 0 n = w} ∩
      ⋂ m ∈ Finset.range n, {x | wd x 0 m ∉ P})) ∪ ({x | w = []} ∩ ⋂ n : ℕ, {x | wd x 0 n ∉ P}) := by
    classical
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_iInter,
      Finset.mem_range]
    constructor
    · intro h
      by_cases e : ∃ n : ℕ, wd x 0 n ∈ P
      · refine .inl ⟨Nat.find e,⟨Nat.find_spec e,?_⟩,fun m hm => Nat.find_min e hm⟩
        rw [← h,wo,dite_eq_left e]
      · push Not at e
        exact .inr ⟨by rw [← h,wo_none e],e⟩
    · rintro (⟨n,⟨a,b⟩,d⟩ | ⟨a,b⟩)
      · rw [wo_eq a d,b]
      · rw [wo_none b,a]
  rw [e]
  refine (MeasurableSet.iUnion fun n => (m n fun u => u ∈ P ∧ u = w).inter
    (Finset.measurableSet_biInter _ fun k _ => m k fun u => u ∉ P)).union
      (MeasurableSet.const _ |>.inter (MeasurableSet.iInter fun k => m k fun u => u ∉ P))

lemma long_wo {N : ℕ} (hN : 0 < N) (h : ∀ u ∈ P, N ≤ u.length) : Long (wo P) P N := by
  have h0 : [] ∉ P := fun a => absurd (h _ a) (by simp; omega)
  intro x y hx e z hz
  have a := wo_mem h0 hx
  have b := wo_mem (x := y) h0 (e ▸ hx)
  rw [e] at b
  have hl := h _ hx
  have := congrArg (fun l : List Bool => l[z]?) (b.trans a.symm)
  simp only [wd] at this
  rw [List.getElem?_eq_getElem (by simp; omega),List.getElem?_eq_getElem (by simp; omega)] at this
  simpa using this

lemma var_zero {c : ℕ → (ℤ → Bool) → List Bool} (hc : ∀ n, Cl (c n)) {D : ℕ → Set (List Bool)}
    (hl : ∀ N, ∀ᶠ n in atTop, Long (c n) (D n) N)
    (g : Gd η) (t : ¬ Type0 η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k l, η.real ({x | c n x ∈ D n} ∩ Bk (c n) k l) ≤ ε := by
  classical
  have := MX.prob g.1
  have main {p : Bool → Bool} (r : Rl p η) (h : ∀ x i j, Df (zl i x) (zl j x) →
      lb p i x = true ∨ lb p j x = true) :
      ∀ᶠ n in atTop, ∀ k l, η.real ({x | c n x ∈ D n} ∩ Bk (c n) k l) ≤ ε := by
    obtain ⟨N,a⟩ := lemma_a g.1 r (show 0 < ε/3 by positivity)
    filter_upwards [hl N] with n b k l
    refine (measureReal_mono fun x hx => ?_).trans ((a (c n) (hc n) (D n) b {k,l}).trans ?_)
    · refine ⟨hx.1,?_⟩
      rcases h x _ _ ((mem_Bk k l).1 hx.2) with q | q
      · exact ⟨k,by simp,q⟩
      · exact ⟨l,by simp,q⟩
    · have : ((({k,l} : Finset (List Bool → ℕ)).card:ℕ):ℝ) ≤ 2 := by
        exact_mod_cast Finset.card_le_two
      nlinarith
  have : Rl pI η ∨ Rl pS η ∨ Rl pT η := by
    by_contra! no
    exact t no
  rcases this with r | r | r
  · exact main r fun x i j h => by
      have := (df_sub h).1; simpa only [zl_lb] using this
  · exact main r fun x i j h => by
      have := (df_sub h).2.1; simpa only [zl_lb] using this
  · exact main r fun x i j h => by
      have := (df_sub h).2.2; simpa only [zl_lb,lb_third] using this

lemma var_sup (hn : ¬ Ergodic (zsh 1) nu) {c : ℕ → (ℤ → Bool) → List Bool}
    (hc : ∀ n, Cl (c n)) {D : ℕ → Set (List Bool)} (hl : ∀ N, ∀ᶠ n in atTop, Long (c n) (D n) N)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k l, nu.real ({x | c n x ∈ D n} ∩ Bk (c n) k l) ≤ ε := by
  classical
  have mD n : MeasurableSet {x | c n x ∈ D n} := by
    have : {x | c n x ∈ D n} = ⋃ w ∈ D n, {x | c n x = w} := by ext x; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun w _ => hc n w
  let q (n : ℕ) : (List Bool → ℕ) × (List Bool → ℕ) :=
    if h : ∃ q : (List Bool → ℕ) × (List Bool → ℕ),
      ε < nu.real ({x | c n x ∈ D n} ∩ Bk (c n) q.1 q.2) then h.choose
    else (fun _ => 0,fun _ => 0)
  have a := event_zero (fun n => (mD n).inter (meas_Bk (hc n) (q n).1 (q n).2)) (by
    filter_upwards [kp_good,no_type0 hn] with ω g t
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    obtain ⟨N,h⟩ := eventually_atTop.1 (var_zero hc hl g t (half_pos hε))
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    exact (h n hn.le _ _).trans_lt (half_lt_self hε))
  filter_upwards [a.eventually (gt_mem_nhds hε)] with n b k l
  by_contra! no
  have no : ∃ q : (List Bool → ℕ) × (List Bool → ℕ),
    ε < nu.real ({x | c n x ∈ D n} ∩ Bk (c n) q.1 q.2) := ⟨(k,l),no⟩
  have e : q n = no.choose := dite_eq_left no
  rw [e] at b
  exact not_lt.2 b.le no.choose_spec

/-- **Proposition 7, not ergodic.** The numbers k and l may be functions of the word. -/
theorem seven_mixture (hn : ¬ Ergodic (zsh 1) nu) {P : ℕ → Set (List Bool)}
    (hP : ∀ N, ∀ᶠ j in atTop, ∀ u ∈ P j, N ≤ u.length) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ k l, nu.real ({x | wo (P j) x ∈ P j} ∩ Bk (wo (P j)) k l) ≤ ε :=
  var_sup hn (fun j => cl_wo (P j)) (fun N => (hP (N+1)).mono fun _ h x y hx e z hz =>
    long_wo (Nat.succ_pos N) h x y hx e z (hz.trans (Nat.lt_succ_self N))) hε

/-! ### The ergodic case, given one word -/
lemma given_lim (hc : Cl c) (g : Gd η) (t : Type0 η) (A : Set (ℤ → Bool)) :
    Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, η.real (A ∩ Bf c k l))/
      (K:ℝ)^2) atTop (𝓝 (η.real A*(3/8))) := by
  have := MX.prob g.1
  obtain ⟨D1,h1,z1⟩ := ms_lim pI hc g
  obtain ⟨D2,h2,z2⟩ := ms_lim pS hc g
  obtain ⟨D3,h3,z3⟩ := ms_lim pT hc g
  have e1 := z1 (mt rl_index.1 t.1)
  have e2 := z2 (mt rl_sum.1 t.2.1)
  have e3 := z3 (mt rl_third.1 t.2.2)
  have w : W 0 0 0 = 3/8 := by rw [W]; norm_num
  have q : ∀ᵐ x ∂η.restrict A, Tendsto (fun K => W (ms pI c K x) (ms pS c K x) (ms pT c K x)) atTop
      (𝓝 (3/8)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [h1,h2,h3] with x a1 a2 a3
    have := w_lim a1 a2 a3
    rwa [e1,e2,e3,w] at this
  have m K : Measurable fun x => W (ms pI c K x) (ms pS c K x) (ms pT c K x) :=
    w_meas (measurable_ms hc K) (measurable_ms hc K) (measurable_ms hc K)
  have b K : ∀ x, ‖W (ms pI c K x) (ms pS c K x) (ms pT c K x)‖ ≤ 9 := fun x =>
    w_bound (ms_abs K x) (ms_abs K x) (ms_abs K x)
  have a := tendsto_integral_of_dominated_convergence (fun _ => (9:ℝ))
    (fun K => (m K).aestronglyMeasurable (μ := η.restrict A)) (integrable_const _)
    (fun K => .of_forall (b K)) q
  rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  simp only [← share_pairs hK]
  have i k l : Integrable ((Bf c k l).indicator fun _ => (1:ℝ)) (η.restrict A) :=
    (integrable_const (1:ℝ)).indicator (meas_Bk hc _ _)
  rw [integral_div,integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i k l]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => i k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  have mB : MeasurableSet (Bf c k l) := meas_Bk hc _ _
  rw [integral_indicator_const (1:ℝ) mB,measureReal_restrict_apply mB,Set.inter_comm]
  simp

/-- **Proposition 7, ergodic.** For each word w of positive probability the mean over k < l ≤ K of
the conditional probability of three different labels tends to 3/8. -/
theorem seven_ergodic (he : Ergodic (zsh 1) nu) (hc : Cl c) {w : List Bool}
    (hw : nu.real {x | c x = w} ≠ 0) : Tendsto (fun K : ℕ =>
      (∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K with k < l,
        nu.real ({x | c x = w} ∩ Bf c k l)/nu.real {x | c x = w})/(K.choose 2:ℝ)) atTop (𝓝 (3/8)) := by
  have a := given_lim hc (show Gd nu from ⟨nu_mem,he⟩) (Ru.nu_zero he) {x | c x = w}
  refine pairs_lim (fun k l => nu.real ({x | c x = w} ∩ Bf c k l)/nu.real {x | c x = w})
    (fun k l => by rw [bf_comm]) (fun k => by simp [bf_self]) (fun l => by simp [bf_zero]) ?_
  have b := a.div_const (nu.real {x | c x = w})
  rw [mul_div_cancel_left₀ _ hw] at b
  refine b.congr fun K => ?_
  simp only [← Finset.sum_div]
  rw [div_right_comm]
end Kol.Cp
