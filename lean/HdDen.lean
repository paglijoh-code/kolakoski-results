import HdLaw

/-!
# measures/history-density: densities of the n-types

σ is the direction (1 or −1). `rt σ S N` is the share of the sites 0, σ, …, σ(N−1) in S, and `D σ N z` the upper
density of `Sw N z`, the sites with the N-type of site 0.
* `lim_D`: for finite n the density exists, almost surely for every law with `Lw`.
* `D_symm`: it is the same in both directions.
* `kac_n`: the mean of (density)·(distance to the next site of the n-type), over {D ≥ e}, is at most P(D ≥ e).
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Dk FG Filter Topology Kol.Uq
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (St ex rs rs_ex rs_agr)
open scoped ENNReal

open Classical in
noncomputable def cn (σ : ℤ) (S : Set ℤ) (N : ℕ) : ℕ := ((Finset.range N).filter fun k : ℕ => σ*(k:ℤ) ∈ S).card
noncomputable def rt (σ : ℤ) (S : Set ℤ) (N : ℕ) : ℝ≥0∞ := ENNReal.ofReal (cn σ S N/N)
noncomputable def D (σ : ℤ) (N : ℕ∞) (z : Z) : ℝ≥0∞ := limsup (rt σ (Sw N z)) atTop

lemma cn_le (σ : ℤ) (S : Set ℤ) (N : ℕ) : cn σ S N ≤ N := by
  classical
  unfold cn
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)
lemma cn_mono (σ : ℤ) {S S' : Set ℤ} (h : S ⊆ S') (N : ℕ) : cn σ S N ≤ cn σ S' N := by
  classical
  unfold cn
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun k _ hk => h hk)
lemma rt_mono (σ : ℤ) {S S' : Set ℤ} (h : S ⊆ S') (N : ℕ) : rt σ S N ≤ rt σ S' N := by
  unfold rt
  have := cn_mono σ h N
  gcongr
lemma rt_le (σ : ℤ) (S : Set ℤ) (N : ℕ) : rt σ S N ≤ 1 := by
  rw [rt,ENNReal.ofReal_le_one]
  exact div_le_one_of_le₀ (by exact_mod_cast cn_le σ S N) (Nat.cast_nonneg _)
lemma D_le (σ : ℤ) (N : ℕ∞) (z : Z) : D σ N z ≤ 1 :=
  limsup_le_of_le (by isBoundedDefault) (.of_forall fun n => rt_le σ _ n)

lemma Sw_anti {N M : ℕ∞} (h : N ≤ M) (z : Z) : Sw M z ⊆ Sw N z := fun _ hj => ⟨hj.1,fun m hm => hj.2 m (hm.trans_le h)⟩
lemma D_anti (σ : ℤ) {N M : ℕ∞} (h : N ≤ M) (z : Z) : D σ M z ≤ D σ N z :=
  limsup_le_limsup (.of_forall fun n => rt_mono σ (Sw_anti h z) n) (by isBoundedDefault) (by isBoundedDefault)

lemma Sw_agr {n : ℕ} {x : ℤ → Bool} {s t : R} (h : Agr n s t) : Sw n (x,s) = Sw n (x,t) := by
  rw [Sw_nat,Sw_nat,Sm_agr h]
lemma D_lev (σ : ℤ) (n : ℕ) : Lev n (D σ n) := fun x s t h => by unfold D; rw [Sw_agr h]

lemma measurable_rt (σ : ℤ) (N : ℕ∞) (n : ℕ) : Measurable fun z : Z => rt σ (Sw N z) n := by
  classical
  have : (fun z : Z => rt σ (Sw N z) n) =
      fun z => ENNReal.ofReal ((∑ k ∈ Finset.range n, {z : Z | σ*(k:ℤ) ∈ Sw N z}.indicator (fun _ => (1:ℝ)) z)/n) := by
    funext z
    unfold rt cn
    rw [Finset.card_filter]; push_cast
    congr 2
  rw [this]
  exact ((Finset.measurable_fun_sum _ fun k _ => measurable_const.indicator (meas_Sw N _)).div_const _).ennreal_ofReal
lemma measurable_D (σ : ℤ) (N : ℕ∞) : Measurable (D σ N) := Measurable.limsup fun n => measurable_rt σ N n

/-! ### The walk -/

lemma mv_iter (σ : ℤ) (k : ℕ) (z : Z) : (mv σ)^[k] z = mv (σ*k) z := by
  induction k with
  | zero => rw [Nat.cast_zero,mul_zero,mv_zero]; rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,mv_mv]; congr 1; push_cast; ring

lemma mem_Ty {n : ℕ} {a : Bool} {v : R} {z : Z} (h : z ∈ Ty n a v) (j : ℤ) : mv j z ∈ Ty n a v ↔ j ∈ Sw n z := by
  have e : zsh j z.1 0 = z.1 j := by rw [zsh_apply,zero_add]
  have p : z.1 0 = a := h.1
  rw [Sw_nat]
  show (zsh j z.1 0 = a ∧ Agr n (cr z.1 j z.2) v) ↔ (z.1 j = z.1 0 ∧ Agr n (cr z.1 j z.2) z.2)
  rw [e,p]
  exact and_congr Iff.rfl ⟨fun g => g.trans h.2.symm,fun g => g.trans h.2⟩

lemma avg_eq (σ : ℤ) {n : ℕ} {a : Bool} {v : R} {z : Z} (h : z ∈ Ty n a v) (N : ℕ) :
    birkhoffAverage ℝ (mv σ) ((Ty n a v).indicator fun _ => (1:ℝ)) N z = cn σ (Sw n z) N/N := by
  classical
  rw [birk_eq]
  congr 1
  unfold cn
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mv_iter,indicator_apply]
  simp only [mem_Ty h]

/-- The density of a type is its mass in the ergodic component. -/
lemma lim_Ty (σ : ℤ) (n : ℕ) (a : Bool) (v : R) : ∀ᵐ z ∂Pr, z ∈ Ty n a v →
    Tendsto (rt σ (Sw n z)) atTop (𝓝 (Kz (mv σ) Pr z (Ty n a v))) := by
  have mA := meas_Ty n a v
  filter_upwards [birk (mv_mp σ) (g := (Ty n a v).indicator fun _ => (1:ℝ)) (measurable_const.indicator mA)
    ((integrable_const _).indicator mA)] with z h hz
  have e : ∫ y, (Ty n a v).indicator (fun _ => (1:ℝ)) y ∂Kz (mv σ) Pr z = (Kz (mv σ) Pr z).real (Ty n a v) :=
    integral_indicator_one mA
  rw [e] at h
  have := ENNReal.tendsto_ofReal h
  rw [ofReal_measureReal] at this
  exact this.congr fun N => by rw [avg_eq σ hz]; rfl

lemma all_Ty {n : ℕ} {p : Bool → R → Z → Prop} {μ : Measure Z}
    (h : ∀ a v, ∀ᵐ z ∂μ, z ∈ Ty n a v → p a v z) : ∀ᵐ z ∂μ, p (z.1 0) (ex (rs n z.2)) z := by
  have : ∀ᵐ z ∂μ, ∀ q : Bool × St n, z ∈ Ty n q.1 (ex q.2) → p q.1 (ex q.2) z := ae_all_iff.2 fun q => h _ _
  filter_upwards [this] with z hz
  exact hz (z.1 0,rs n z.2) ⟨rfl,rs_agr.1 (rs_ex _).symm⟩

/-! ### From the product law to a law with `Lw` -/

lemma Lw.null {μ : Measure Z} (h : Lw μ) {n : ℕ} {p : Z → Prop} (m : MeasurableSet {z | p z}) (l : Lev n p)
    (a : ∀ᵐ z ∂Pr, p z) : ∀ᵐ z ∂μ, p z := by
  have lF : Lev n ({z | p z}ᶜ.indicator fun _ => (1:ℝ≥0∞)) := fun x s t g => by
    have := l x s t g
    by_cases q : p (x,s)
    · rw [indicator_of_notMem (show (x,s) ∉ {z | p z}ᶜ from fun c => c q),
        indicator_of_notMem (show (x,t) ∉ {z | p z}ᶜ from fun c => c (this.mp q))]
    · rw [indicator_of_mem (show (x,s) ∈ {z | p z}ᶜ from q),
        indicator_of_mem (show (x,t) ∈ {z | p z}ᶜ from fun c => q (this.mpr c))]
  have := h.comp n (F := {z | p z}ᶜ.indicator fun _ => 1) (G := fun _ => 0) (measurable_const.indicator m.compl)
    measurable_const lF (fun _ _ _ _ => rfl) fun b v => by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_indicator_const m.compl,one_mul]
      exact (ae_iff.1 a).le.trans bot_le
  rw [lintegral_indicator_const m.compl,one_mul,lintegral_zero] at this
  exact ae_iff.2 (le_antisymm this bot_le)

theorem lim_D {μ : Measure Z} (h : Lw μ) (σ : ℤ) (n : ℕ) :
    ∀ᵐ z ∂μ, Tendsto (rt σ (Sw n z)) atTop (𝓝 (D σ n z)) := by
  refine h.null (n := n) (measurableSet_tendsto_fun (measurable_rt σ n) (measurable_D σ n)) (fun x s t g => ?_) ?_
  · show Tendsto (rt σ (Sw n (x,s))) atTop (𝓝 (D σ n (x,s))) = Tendsto (rt σ (Sw n (x,t))) atTop (𝓝 (D σ n (x,t)))
    rw [Sw_agr g,D_lev σ n x s t g]
  · refine all_Ty (n := n) (p := fun _ _ z => Tendsto (rt σ (Sw n z)) atTop (𝓝 (D σ n z))) fun a v => ?_
    filter_upwards [lim_Ty σ n a v] with z hz m
    have := hz m
    rwa [← this.limsup_eq] at this

lemma D_Kz (σ : ℤ) (n : ℕ) (a : Bool) (v : R) : ∀ᵐ z ∂Pr, z ∈ Ty n a v → D σ n z = Kz (mv σ) Pr z (Ty n a v) := by
  filter_upwards [lim_Ty σ n a v] with z hz m
  exact (hz m).limsup_eq

theorem D_symm {μ : Measure Z} (h : Lw μ) (σ : ℤ) (n : ℕ) : ∀ᵐ z ∂μ, D (-σ) n z = D σ n z := by
  refine h.null (n := n) (measurableSet_eq_fun (measurable_D _ n) (measurable_D σ n)) (fun x s t g => ?_) ?_
  · show (D (-σ) n (x,s) = D σ n (x,s)) = (D (-σ) n (x,t) = D σ n (x,t))
    rw [D_lev σ n x s t g,D_lev (-σ) n x s t g]
  · refine all_Ty (n := n) (p := fun _ _ z => D (-σ) n z = D σ n z) fun a v => ?_
    filter_upwards [D_Kz σ n a v,D_Kz (-σ) n a v] with z h1 h2 m
    rw [h1 m,h2 m]
    exact congrArg (fun κ : Measure Z => κ (Ty n a v)) (Kz_symm (f := mv (-σ)) (g := mv σ)
      (fun w => by rw [mv_mv,neg_add_cancel,mv_zero]) (fun w => by rw [mv_mv,add_neg_cancel,mv_zero]) z)

/-! ### The distance to the next site of a type -/

noncomputable def Ga (σ : ℤ) (N : ℕ∞) (z : Z) : ℕ∞ := ⨅ (k : ℕ) (_ : 0 < k ∧ σ*k ∈ Sw N z), (k : ℕ∞)

lemma Ga_ret (σ : ℤ) {n : ℕ} {a : Bool} {v : R} {z : Z} (h : z ∈ Ty n a v) :
    returnTime (mv σ) (Ty n a v) z = Ga σ n z := by
  unfold returnTime Ga
  simp only [mv_iter,mem_Ty h]
lemma Ga_lev (σ : ℤ) (n : ℕ) : Lev n (Ga σ n) := fun x s t h => by unfold Ga; rw [Sw_agr h]
lemma Ga_top {σ : ℤ} {N : ℕ∞} {z : Z} : Ga σ N z = ⊤ ↔ ∀ k : ℕ, ¬(0 < k ∧ σ*k ∈ Sw N z) := by
  unfold Ga
  rw [iInf_eq_top]
  refine forall_congr' fun k => ?_
  rw [iInf_eq_top]
  exact forall_congr' fun _ => iff_of_false (ENat.natCast_ne_top k) id
lemma Ga_eq {σ : ℤ} {N : ℕ∞} {z : Z} {k : ℕ} :
    Ga σ N z = k ↔ (0 < k ∧ σ*k ∈ Sw N z) ∧ ∀ i < k, ¬(0 < i ∧ σ*i ∈ Sw N z) := by
  classical
  constructor
  · intro h
    have ex : ∃ i : ℕ, 0 < i ∧ σ*i ∈ Sw N z := by
      by_contra c
      push Not at c
      have := Ga_top.2 fun i q => c i q.1 q.2
      rw [h] at this; exact ENat.natCast_ne_top k this
    have a : Ga σ N z ≤ (Nat.find ex : ℕ) :=
      iInf₂_le (f := fun (k : ℕ) (_ : 0 < k ∧ σ*k ∈ Sw N z) => (k:ℕ∞)) _ (Nat.find_spec ex)
    have b : ((Nat.find ex : ℕ) : ℕ∞) ≤ Ga σ N z := le_iInf₂ fun i hi => by exact_mod_cast Nat.find_min' ex hi
    have c : k = Nat.find ex := by exact_mod_cast h.symm.trans (le_antisymm a b)
    rw [c]; exact ⟨Nat.find_spec ex,fun i hi => Nat.find_min ex hi⟩
  · rintro ⟨h,g⟩
    refine le_antisymm (iInf₂_le k h) (le_iInf₂ fun i hi => ?_)
    by_contra c
    exact g i (by exact_mod_cast not_le.1 c) hi
lemma measurable_Ga (σ : ℤ) (N : ℕ∞) : Measurable (Ga σ N) := by
  have m (k : ℕ) : MeasurableSet {z : Z | 0 < k ∧ σ*(k:ℤ) ∈ Sw N z} := (MeasurableSet.const (0 < k)).inter (meas_Sw N _)
  refine measurable_to_countable' fun k => ?_
  induction k using ENat.recTopCoe with
  | top =>
    have : Ga σ N ⁻¹' {⊤} = {z | ∀ k : ℕ, ¬(0 < k ∧ σ*k ∈ Sw N z)} := by ext z; exact Ga_top
    rw [this]; exact mall fun k => (m k).compl
  | coe k =>
    have : Ga σ N ⁻¹' {(k:ℕ∞)} = {z | (0 < k ∧ σ*k ∈ Sw N z) ∧ ∀ i, i < k → ¬(0 < i ∧ σ*i ∈ Sw N z)} := by
      ext z; exact Ga_eq
    rw [this]; exact mand (m k) (mall fun i => mimp (MeasurableSet.const _) (m i).compl)
lemma Ga_mono (σ : ℤ) {N M : ℕ∞} (h : N ≤ M) (z : Z) : Ga σ N z ≤ Ga σ M z :=
  le_iInf₂ fun k hk => iInf₂_le k ⟨hk.1,Sw_anti h z hk.2⟩

theorem kac_n {μ : Measure Z} (h : Lw μ) (σ : ℤ) (n : ℕ) (e : ℝ≥0∞) :
    ∫⁻ z in {z | e ≤ D σ n z}, D σ n z*(Ga σ n z : ℝ≥0∞) ∂μ ≤ μ {z | e ≤ D σ n z} := by
  have mE : MeasurableSet {z | e ≤ D σ n z} := measurableSet_le measurable_const (measurable_D σ n)
  have mG : Measurable fun z => (Ga σ n z : ℝ≥0∞) := measurable_from_top.comp (measurable_Ga σ n)
  have mF : Measurable fun z => D σ n z*(Ga σ n z : ℝ≥0∞) := (measurable_D σ n).mul mG
  rw [← lintegral_indicator mE,← lintegral_indicator_one mE]
  refine h.comp n (mF.indicator mE) (measurable_one.indicator mE) (fun x s t g => ?_) (fun x s t g => ?_) fun a v => ?_
  · simp only [indicator,Set.mem_ofPred_eq,D_lev σ n x s t g,Ga_lev σ n x s t g]
  · simp only [indicator,Set.mem_ofPred_eq,D_lev σ n x s t g,Pi.one_apply]
  have mA := meas_Ty n a v
  have mK := Kernel.measurable_coe (Kz (mv σ) Pr) mA
  rw [setLIntegral_indicator mE,setLIntegral_indicator mE]
  have eq : ({z | e ≤ D σ n z} ∩ Ty n a v : Set Z) =ᵐ[Pr] (Ty n a v ∩ {z | e ≤ Kz (mv σ) Pr z (Ty n a v)} : Set Z) := by
    filter_upwards [D_Kz σ n a v] with z hz
    constructor
    · exact fun q => ⟨q.2,(show e ≤ D σ n z from q.1).trans_eq (hz q.2)⟩
    · exact fun q => ⟨(show e ≤ Kz (mv σ) Pr z (Ty n a v) from q.2).trans_eq (hz q.1).symm,q.1⟩
  rw [Measure.restrict_congr_set eq]
  have k := kac (mv_mp σ) mA (J := {z | e ≤ Kz (mv σ) Pr z (Ty n a v)}) (measurableSet_le measurable_const mK) (by
    have : MeasurableSet[MeasurableSpace.invariants (mv σ)] {z | e ≤ Kz (mv σ) Pr z (Ty n a v)} :=
      (Kernel.measurable_coe (ProbabilityTheory.condExpKernel Pr (MeasurableSpace.invariants (mv σ))) mA) measurableSet_Ici
    exact (MeasurableSpace.measurableSet_invariants.1 this).2)
  simp only [Pi.one_apply,lintegral_one,Measure.restrict_apply_univ]
  refine le_trans (le_of_eq ?_) k
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (D_Kz σ n a v),
    ae_restrict_mem (mA.inter (measurableSet_le measurable_const mK))] with z h1 h2
  rw [h1 h2.1,Ga_ret σ h2.1]

end Kol.Hd
