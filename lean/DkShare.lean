import DkPart

/-! dekking-law, §7: the share of the true letter in its address cell tends to one in a component
that the exchange of letters moves, and is one half in a balanced component. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

lemma cell_split [IsFiniteMeasure η] (n : ℕ) (x : ℤ → Bool) :
    η.real (Ac n x) = η.real (at0 (x 0) ∩ Ac n x)+η.real (at0 (!x 0) ∩ Ac n x) := by
  rw [← measureReal_inter_add_sdiff (μ := η) (s := Ac n x) (meas_at0 (x 0))]
  congr 2
  · exact inter_comm _ _
  · ext y; simp only [Set.mem_sdiff,Set.mem_inter_iff,at0,Set.mem_ofPred_eq]
    cases x 0 <;> cases y 0 <;> simp

/-- In a balanced law the address says nothing about the letter. -/
theorem sh_half (g : Gd η) (c : η.map cpl = η) : ∀ᵐ x ∂η, ∀ n, sh η n x = 1/2 := by
  have := MX.prob g.1
  filter_upwards [pos_cells (η := η)] with x p n
  have m := (meas_at0 (!x 0)).inter (meas_Ac n x)
  have e : η.real (at0 (!x 0) ∩ Ac n x) = η.real (at0 (x 0) ∩ Ac n x) := by
    have h : (η.map cpl).real (at0 (!x 0) ∩ Ac n x) = η.real (at0 (!x 0) ∩ Ac n x) :=
      congrArg (fun q : Law => q.real (at0 (!x 0) ∩ Ac n x)) c
    rw [← h,map_measureReal_apply measurable_cpl' m]
    congr 1
    ext y
    simp only [mem_preimage,Set.mem_inter_iff,at0,Ac,Set.mem_ofPred_eq,addr_cpl,OM.cpl]
    cases x 0 <;> cases y 0 <;> simp
  have q := p n
  rw [sh,cell_split,e]; field_simp; norm_num

/-- The sites whose letter is not the strict majority of their cell. -/
def Bd (η : Law) (n : ℕ) : Set (ℤ → Bool) :=
  {x | η.real (at0 (x 0) ∩ Ac n x) ≤ η.real (at0 (!x 0) ∩ Ac n x)}
lemma pl_eq (n : ℕ) (b : Bool) (z : Fin n → Fin 3) : pl η n z b = η.real (at0 b ∩ {x | addr n x = z}) := by
  unfold pl; congr 1; ext x; exact and_comm
lemma meas_Bd (n : ℕ) : MeasurableSet (Bd η n) := by
  have : Bd η n = ⋃ q : Bool × (Fin n → Fin 3), cell n q.1 q.2 ∩ {_x | pl η n q.2 q.1 ≤ pl η n q.2 (!q.1)} := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,pl_eq]
    constructor
    · intro h; exact ⟨(x 0,addr n x),⟨rfl,rfl⟩,h⟩
    · rintro ⟨⟨b,z⟩,⟨h1,h2⟩,h⟩
      have h1 : x 0 = b := h1
      have h2 : addr n x = z := h2
      subst h1 h2; exact h
  rw [this]
  exact .iUnion fun q => (meas_cell n _ _).inter (.const _)

lemma Bd_mass [IsFiniteMeasure η] (n : ℕ) : η.real (Bd η n) ≤ 2*em η n := by
  rw [← sum_addr_inter (μ := η) n (Bd η n),TZ.em,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have s : {x | addr n x = z} ∩ Bd η n ⊆
      (at0 false ∩ ({x | addr n x = z} ∩ Bd η n)) ∪ (at0 true ∩ ({x | addr n x = z} ∩ Bd η n)) := by
    intro x hx
    cases e : x 0 with
    | false => exact .inl ⟨e,hx⟩
    | true => exact .inr ⟨e,hx⟩
  have k (b : Bool) : η.real (at0 b ∩ ({x | addr n x = z} ∩ Bd η n)) ≤ min (pl η n z false) (pl η n z true) := by
    by_cases e : (at0 b ∩ ({x | addr n x = z} ∩ Bd η n)).Nonempty
    · obtain ⟨x,h1,h2,h3⟩ := e
      have h1 : x 0 = b := h1
      have h2 : addr n x = z := h2
      have h3 : η.real (at0 (x 0) ∩ Ac n x) ≤ η.real (at0 (!x 0) ∩ Ac n x) := h3
      unfold Ac at h3
      rw [h2,h1,← pl_eq,← pl_eq] at h3
      have u : η.real (at0 b ∩ ({x | addr n x = z} ∩ Bd η n)) ≤ pl η n z b := by
        rw [pl_eq]
        exact measureReal_mono (inter_subset_inter_right _ inter_subset_left) (measure_ne_top _ _)
      cases b
      · exact le_min u (u.trans h3)
      · exact le_min (u.trans h3) u
    · rw [not_nonempty_iff_eq_empty.1 e,measureReal_empty]
      exact le_min (pl_nonneg _ _ _) (pl_nonneg _ _ _)
  have := (measureReal_mono (μ := η) s (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  linarith [k false,k true]

lemma one_sub_sh [IsFiniteMeasure η] {n N : ℕ} (h : N ≤ n) (hx : x ∉ Bd η N) (p : 0 < η.real (at0 (x 0) ∩ Ac n x)) :
    1-sh η n x ≤ η.real (Bd η N ∩ Ac n x)/η.real (Ac n x) := by
  have q : 0 < η.real (Ac n x) := p.trans_le (measureReal_mono inter_subset_right (measure_ne_top _ _))
  rw [sh,one_sub_div q.ne']
  refine div_le_div_of_nonneg_right ?_ q.le
  rw [cell_split,add_sub_cancel_left]
  refine measureReal_mono (fun y hy => ⟨?_,hy.2⟩) (measure_ne_top _ _)
  have a : addr N y = addr N x := addr_mono h hy.2
  have b : y 0 = !x 0 := hy.1
  have c : η.real (at0 (!x 0) ∩ Ac N x) < η.real (at0 (x 0) ∩ Ac N x) := not_le.1 hx
  change η.real (at0 (y 0) ∩ Ac N y) ≤ η.real (at0 (!y 0) ∩ Ac N y)
  unfold Ac at c ⊢
  rw [a,b,Bool.not_not]; exact c.le

/-- **The address determines the letter** in a component that is not balanced. -/
theorem sh_one (g : Gd η) (c : η.map cpl ≠ η) : ∀ᵐ x ∂η, Tendsto (fun n => sh η n x) atTop (𝓝 1) := by
  have := MX.prob g.1
  have key : ∀ k : ℕ, ∀ᵐ x ∂η, ∃ N, ∀ n, N ≤ n → 1-sh η n x < 1/((k:ℝ)+1) := by
    intro k
    set d : ℝ := 1/((k:ℝ)+1) with hd
    have d0 : 0 < d := by positivity
    let W : Set (ℤ → Bool) := {x | ¬ ∃ N, ∀ n, N ≤ n → 1-sh η n x < d}
    have b (N : ℕ) : η.real W ≤ 2*em η N+1/d*(2*em η N) := by
      have m := Bd_mass (η := η) N
      let P : ∀ n, (Fin n → Fin 3) → Prop := fun n z => N ≤ n ∧
        η.real (univ ∩ {x | addr n x = z}) ≤ 1/d*η.real (Bd η N ∩ {x | addr n x = z})
      have st := stop_le (η := η) (A := univ) (B := Bd η N) (c := 1/d) .univ (meas_Bd N) (P := P)
        fun n z h => h.2
      have st2 : η.real (univ ∩ {x | ∃ n, P n (addr n x)}) ≤ 1/d*(2*em η N) :=
        st.trans (mul_le_mul_of_nonneg_left ((measureReal_mono inter_subset_left (measure_ne_top _ _)).trans m)
          (by positivity))
      have sub : W ≤ᵐ[η] (Bd η N ∪ (univ ∩ {x | ∃ n, P n (addr n x)}) : Set (ℤ → Bool)) := by
        filter_upwards [pos_cells (η := η)] with x p hx
        by_contra t
        have t1 : x ∉ Bd η N := fun h => t (.inl h)
        have t2 : ¬ ∃ n, P n (addr n x) := fun h => t (.inr ⟨mem_univ _,h⟩)
        refine hx ⟨N,fun n hn => ?_⟩
        have q : 0 < η.real (Ac n x) := (p n).trans_le (measureReal_mono inter_subset_right (measure_ne_top _ _))
        refine (one_sub_sh hn t1 (p n)).trans_lt ?_
        by_contra! u
        refine t2 ⟨n,hn,?_⟩
        rw [le_div_iff₀ q] at u
        rw [univ_inter,one_div,← div_eq_inv_mul,le_div_iff₀ d0,mul_comm]
        exact u
      have h1 : η.real W ≤ η.real (Bd η N ∪ (univ ∩ {x | ∃ n, P n (addr n x)})) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
      have := h1.trans (measureReal_union_le _ _)
      linarith
    have T : Tendsto (fun N => 2*em η N+1/d*(2*em η N)) atTop (𝓝 (2*0+1/d*(2*0))) := by
      have := tendsto_em g.1 g.2 c
      exact (this.const_mul 2).add ((this.const_mul 2).const_mul _)
    have z : η.real W ≤ 0 := by
      have := ge_of_tendsto' T b; simpa using this
    have z : η W = 0 := (measureReal_eq_zero_iff).1 (le_antisymm z measureReal_nonneg)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with x hx using not_not.1 hx
  filter_upwards [ae_all_iff.2 key] with x h
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  obtain ⟨N,hN⟩ := h k
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (by linarith [sh_le (η := η) n x])]
  exact (hN n hn).trans hk

/-! ### Exponential tails -/
/-- A family with uniform exponential tails has an integrable majorant in every power. -/
theorem dom_tail {f : ℕ → (ℤ → Bool) → ℝ} [IsFiniteMeasure η] (hf : ∀ n, Measurable (f n)) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ k : ℕ, η.real {x | ∃ n, (k:ℝ) < f n x} ≤ C*Real.exp (-k)) {p : ℝ} (hp : 0 < p) :
    ∃ G : (ℤ → Bool) → ℝ, Integrable G η ∧ ∀ᵐ x ∂η, ∀ n, 0 ≤ f n x → (f n x)^p ≤ G x := by
  let E : ℕ → Set (ℤ → Bool) := fun k => {x | ∃ n, (k:ℝ) < f n x}
  have mE (k : ℕ) : MeasurableSet (E k) := by
    have : E k = ⋃ n, {x | (k:ℝ) < f n x} := by ext x; simp [E]
    rw [this]; exact .iUnion fun n => measurableSet_lt measurable_const (hf n)
  let g : ℕ → (ℤ → Bool) → ENNReal := fun k => (E k).indicator fun _ => ENNReal.ofReal (((k:ℝ)+1)^p)
  have mg (k : ℕ) : Measurable (g k) := measurable_const.indicator (mE k)
  let H : (ℤ → Bool) → ENNReal := fun x => ∑' k, g k x
  have mH : Measurable H := Measurable.tsum mg
  have fin : ∫⁻ x, H x ∂η ≠ ⊤ := by
    have e : ∫⁻ x, H x ∂η = ∑' k, ∫⁻ x, g k x ∂η := lintegral_tsum fun k => (mg k).aemeasurable
    rw [e]
    have S : Summable fun k : ℕ => ((k:ℝ)+1)^p*(C*Real.exp (-k)) := by
      have s0 := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul ⌈p⌉₊ (r := 1) one_pos)
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (s0.mul_left (C*Real.exp 1))
      have a : ((k:ℝ)+1)^p ≤ ((k:ℝ)+1)^⌈p⌉₊ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (Nat.le_ceil p)
      have b : Real.exp 1*Real.exp (-1*((k+1:ℕ):ℝ)) = Real.exp (-k) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc ((k:ℝ)+1)^p*(C*Real.exp (-k)) ≤ ((k:ℝ)+1)^⌈p⌉₊*(C*Real.exp (-k)) :=
            mul_le_mul_of_nonneg_right a (by positivity)
        _ = C*Real.exp 1*(((k+1:ℕ):ℝ)^⌈p⌉₊*Real.exp (-1*((k+1:ℕ):ℝ))) := by
            rw [← b]; push_cast; ring
    refine ne_top_of_le_ne_top S.tsum_ofReal_ne_top (tsum_le_tsum fun k => ?_)
    rw [lintegral_indicator_const (mE k),ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (h k)
  refine ⟨fun x => (H x).toReal,integrable_toReal_of_lintegral_ne_top mH.aemeasurable fin,?_⟩
  filter_upwards [ae_lt_top mH fin] with x hx n h0
  rcases h0.eq_or_lt with z | z
  · rw [← z,Real.zero_rpow hp.ne']; exact ENNReal.toReal_nonneg
  · obtain ⟨k,hk1,hk2⟩ : ∃ k : ℕ, (k:ℝ) < f n x ∧ f n x ≤ k+1 := by
      have c := Nat.ceil_pos.2 z
      refine ⟨⌈f n x⌉₊-1,?_,?_⟩
      · have := Nat.ceil_lt_add_one h0
        rw [Nat.cast_sub c]; push_cast; linarith
      · rw [Nat.cast_sub c]; push_cast
        linarith [Nat.le_ceil (f n x)]
    have m : x ∈ E k := ⟨n,hk1⟩
    have t : g k x ≤ H x := le_tsum (fun k => g k x) k
    have t2 : g k x = ENNReal.ofReal (((k:ℝ)+1)^p) := indicator_of_mem m _
    rw [t2] at t
    calc (f n x)^p ≤ ((k:ℝ)+1)^p := Real.rpow_le_rpow h0 hk2 hp.le
      _ = (ENNReal.ofReal (((k:ℝ)+1)^p)).toReal := (ENNReal.toReal_ofReal (by positivity)).symm
      _ ≤ (H x).toReal := ENNReal.toReal_mono hx.ne t

end Kol.Dk
#print axioms Kol.Dk.sh_half
#print axioms Kol.Dk.sh_one
#print axioms Kol.Dk.dom_tail
