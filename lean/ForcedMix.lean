import ForcedBits
import LlRow

/-! forced-columns, "Conditioning on run starts": the levels of run starts under a law fixed by the
derivative, and the independence of an almost invariant event from a fixed one. -/
namespace Kol.Forced
open Set MeasureTheory Filter Topology TT TZ OM FG DZ
variable {μ : Measure (ℤ → Bool)} {A B G S : Set (ℤ → Bool)}

/-- μ(B(j+i) ∩ r⁻ʲS) = μ(B(1))ʲ μ(B(i) ∩ S), for a law fixed by the derivative. -/
theorem lvl (h : μ ∈ MX) (f : Palm μ = μ) (hS : MeasurableSet S) (i : ℕ) : ∀ j : ℕ,
    μ.real (Aset (j+i) ∩ Dz^[j] ⁻¹' S) = μ.real Bs^j*μ.real (Aset i ∩ S)
  | 0 => by simp
  | j+1 => by
    have := h.1
    have m : MeasurableSet (Aset (j+i) ∩ Dz^[j] ⁻¹' S) :=
      (measurableSet_Aset _).inter ((measurable_Dz.iterate j) hS)
    have e : Aset (j+1+i) ∩ Dz^[j+1] ⁻¹' S = Bs ∩ Dz ⁻¹' (Aset (j+i) ∩ Dz^[j] ⁻¹' S) := by
      rw [show j+1+i = j+i+1 by ring]
      ext x; simp [Aset,and_assoc]
    have b : μ.real Bs ≠ 0 := by
      rw [measureReal_def]; exact ENNReal.toReal_ne_zero.2 ⟨MX.Bs_pos h,measure_ne_top _ _⟩
    have p := congrArg ENNReal.toReal (Palm_apply μ m)
    rw [f,ENNReal.toReal_mul,ENNReal.toReal_inv] at p
    change μ.real _ = (μ.real Bs)⁻¹*μ.real _ at p
    rw [e,pow_succ',mul_assoc,← lvl h f hS i j,p,mul_inv_cancel_left₀ b]

lemma level (h : μ ∈ MX) (f : Palm μ = μ) (j : ℕ) : μ.real (Aset j) = μ.real Bs^j := by
  have := h.1
  simpa [Aset] using lvl h f MeasurableSet.univ 0 j

/-- μ(B(j)) = b⁻ʲ, where b = 1 + freq μ is the mean letter. -/
theorem tower (h : μ ∈ MX) (f : Palm μ = μ) (j : ℕ) : μ.real (Aset j) = ((1+freq μ)^j)⁻¹ := by
  have k := MX.kac_real h
  rw [f] at k
  rw [level h f,eq_inv_of_mul_eq_one_left k,inv_pow]

lemma drift (h : μ ∈ MX) (hG : MeasurableSet G) (i : ℕ) :
    μ.real (G \ (zsh 1)^[i] ⁻¹' G) ≤ i*μ.real (G \ zsh 1 ⁻¹' G) := by
  have := h.1
  have mp : MeasurePreserving (zsh 1) μ μ := h.2.1
  induction i with
  | zero => simp
  | succ i ih =>
    have s : G \ (zsh 1)^[i+1] ⁻¹' G ⊆ (G \ (zsh 1)^[i] ⁻¹' G) ∪ (zsh 1)^[i] ⁻¹' (G \ zsh 1 ⁻¹' G) :=
      fun x hx => by
        by_cases q : (zsh 1)^[i] x ∈ G
        · exact .inr ⟨q,fun c => hx.2 (by
            rw [mem_preimage,Function.iterate_succ_apply']; exact c)⟩
        · exact .inl ⟨hx.1,q⟩
    refine (measureReal_mono s).trans ((measureReal_union_le _ _).trans ?_)
    rw [(mp.iterate i).measureReal_preimage (hG.diff ((measurable_zsh 1) hG)).nullMeasurableSet]
    push_cast; linarith

/-- An almost invariant event is almost independent of a fixed event. -/
theorem mix (h : μ ∈ MX) (e : Ergodic (zsh 1) μ) (hB : MeasurableSet B) {ε : ℝ} (e0 : 0 < ε) :
    ∃ η > 0, ∀ G, MeasurableSet G → μ.real (G \ zsh 1 ⁻¹' G) ≤ η →
      μ.real G*μ.real B ≤ μ.real (G ∩ B)+ε := by
  have := h.1
  set g : (ℤ → Bool) → ℝ := B.indicator fun _ => 1
  have ig : Integrable g μ := (integrable_const _).indicator hB
  have mg : Measurable g := measurable_const.indicator hB
  have g0 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => by
    by_cases q : x ∈ B <;> simp [g,q]
  have ma : ∀ n, Measurable fun x => birkhoffAverage ℝ (zsh 1) g n x := fun n =>
    measurable_birkhoffAverage (measurable_zsh 1) mg n
  have a01 : ∀ n x, 0 ≤ birkhoffAverage ℝ (zsh 1) g n x ∧ birkhoffAverage ℝ (zsh 1) g n x ≤ 1 :=
    fun n x => by
      rw [birkhoffAverage,birkhoffSum,smul_eq_mul]
      have s0 : 0 ≤ ∑ k ∈ Finset.range n, g ((zsh 1)^[k] x) := Finset.sum_nonneg fun k _ => (g0 _).1
      have s1 : ∑ k ∈ Finset.range n, g ((zsh 1)^[k] x) ≤ n := by
        simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => (g0 ((zsh 1)^[k] x)).2
      refine ⟨by positivity,?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | n1
      · simp
      · rw [inv_mul_le_iff₀ (by exact_mod_cast n1),mul_one]; exact s1
  have b01 : 0 ≤ μ.real B ∧ μ.real B ≤ 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have ae := e.ae_tendsto_birkhoffAverage ig
  have ib : ∫ x, g x ∂μ = μ.real B := by simp [g,integral_indicator_const _ hB]
  have lim : Tendsto (fun n => ∫ x, |birkhoffAverage ℝ (zsh 1) g n x-μ.real B| ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => |birkhoffAverage ℝ (zsh 1) g n x-μ.real B|) (f := fun _ => (0:ℝ))
      (fun _ => (1:ℝ)) (fun n => ((ma n).sub_const _).abs.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => by
        have := a01 n x
        rw [Real.norm_eq_abs,abs_abs,abs_le]; constructor <;> linarith)
      (by
        filter_upwards [ae] with x hx
        rw [ib] at hx
        simpa using (hx.sub_const (μ.real B)).abs)
    simpa using this
  obtain ⟨n,hn,n1⟩ := ((lim.eventually_lt_const (half_pos e0)).and (eventually_ge_atTop 1)).exists
  have np : (0:ℝ) < n := by exact_mod_cast n1
  refine ⟨ε/2/n,by positivity,fun G hG d => ?_⟩
  have iA : Integrable (fun x => birkhoffAverage ℝ (zsh 1) g n x) μ :=
    .of_bound (ma n).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (a01 n x).1]; exact (a01 n x).2)
  have iD := (iA.sub (integrable_const (μ.real B))).abs
  have one : μ.real G*μ.real B ≤ ∫ x in G, birkhoffAverage ℝ (zsh 1) g n x ∂μ+ε/2 := by
    have a : μ.real G*μ.real B = ∫ _ in G, μ.real B ∂μ := by simp
    have b : ∫ _ in G, μ.real B ∂μ ≤ ∫ x in G, (birkhoffAverage ℝ (zsh 1) g n x+
        |birkhoffAverage ℝ (zsh 1) g n x-μ.real B|) ∂μ :=
      setIntegral_mono (integrable_const _).integrableOn (iA.add iD).integrableOn fun x => by
        have := neg_abs_le (birkhoffAverage ℝ (zsh 1) g n x-μ.real B)
        dsimp only; linarith
    have c := integral_add (μ := μ.restrict G) iA.integrableOn iD.integrableOn
    have d' := setIntegral_le_integral (s := G) iD (ae_of_all _ fun x => abs_nonneg _)
    simp only [Pi.sub_apply] at c d'
    rw [a]; linarith
  have two : ∫ x in G, birkhoffAverage ℝ (zsh 1) g n x ∂μ ≤ μ.real (G ∩ B)+ε/2 := by
    have each : ∀ k ∈ Finset.range n, ∫ x in G, g ((zsh 1)^[k] x) ∂μ ≤ μ.real (G ∩ B)+ε/2 := by
      intro k hk
      have mk := (h.2.1 : MeasurePreserving (zsh 1) μ μ).iterate k
      have q : ∫ x in G, g ((zsh 1)^[k] x) ∂μ = μ.real (G ∩ (zsh 1)^[k] ⁻¹' B) := by
        have : (fun x => g ((zsh 1)^[k] x)) = ((zsh 1)^[k] ⁻¹' B).indicator fun _ => (1:ℝ) := rfl
        rw [this,setIntegral_indicator (mk.measurable hB)]; simp
      have s : G ∩ (zsh 1)^[k] ⁻¹' B ⊆ (zsh 1)^[k] ⁻¹' (G ∩ B) ∪ (G \ (zsh 1)^[k] ⁻¹' G) := fun x hx => by
        by_cases c : (zsh 1)^[k] x ∈ G
        · exact .inl ⟨c,hx.2⟩
        · exact .inr ⟨hx.1,c⟩
      rw [q]
      refine (measureReal_mono s).trans ((measureReal_union_le _ _).trans ?_)
      rw [mk.measureReal_preimage (hG.inter hB).nullMeasurableSet]
      have w := drift h hG k
      have kn : (k:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hk).le
      have : (k:ℝ)*μ.real (G \ zsh 1 ⁻¹' G) ≤ n*(ε/2/n) := by gcongr
      rw [mul_div_cancel₀ _ np.ne'] at this
      linarith
    simp only [birkhoffAverage,birkhoffSum,smul_eq_mul]
    have ik : ∀ k ∈ Finset.range n, Integrable (fun x => g ((zsh 1)^[k] x)) (μ.restrict G) :=
      fun k _ => (((h.2.1 : MeasurePreserving (zsh 1) μ μ).iterate k).integrable_comp_of_integrable
        ig).integrableOn
    rw [integral_const_mul,integral_finsetSum _ ik,inv_mul_le_iff₀ np]
    simpa [mul_add] using Finset.sum_le_sum each
  linarith

#print axioms tower
#print axioms mix
