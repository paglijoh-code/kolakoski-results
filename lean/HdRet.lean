import HdDen

/-!
# measures/history-density: the limit density and the return map

`d σ z` is the limit of the densities `D σ n z`, and `Ga σ ⊤ z` the distance from site 0 to the next copy in the
direction σ. `Sf σ z` moves site 0 to that copy.
* `kac_top`: over {d ≥ e}, the mean of d·(distance) is at most P(d ≥ e).
* `Sf_mp`: on {d ≥ e} with e > 0 the map `Sf` keeps the law.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Dk FG Filter Topology Kol.Uq
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal

noncomputable def d (σ : ℤ) (z : Z) : ℝ≥0∞ := ⨅ n : ℕ, D σ n z
lemma measurable_d (σ : ℤ) : Measurable (d σ) := Measurable.iInf fun n => measurable_D σ n
lemma d_le (σ : ℤ) (n : ℕ) (z : Z) : d σ z ≤ D σ n z := iInf_le _ n
lemma d_one (σ : ℤ) (z : Z) : d σ z ≤ 1 := (d_le σ 0 z).trans (D_le σ _ z)
lemma D_top_le (σ : ℤ) (z : Z) : D σ ⊤ z ≤ d σ z := le_iInf fun _ => D_anti σ le_top z

def Ev (σ : ℤ) (e : ℝ≥0∞) : Set Z := {z | e ≤ d σ z}
lemma meas_Ev (σ : ℤ) (e : ℝ≥0∞) : MeasurableSet (Ev σ e) := measurableSet_le measurable_const (measurable_d σ)

lemma Sw_ev {z : Z} {j : ℤ} (h : j ∉ Sw ⊤ z) : ∀ᶠ n : ℕ in atTop, j ∉ Sw n z := by
  have : ∃ n : ℕ, j ∉ Sw n z := by
    by_contra c
    push Not at c
    exact h ((Sw_iff ⊤ z j).2 fun n _ => Sw_nat n z ▸ c n)
  obtain ⟨n,hn⟩ := this
  filter_upwards [eventually_ge_atTop n] with m hm q
  exact hn (Sw_anti (by exact_mod_cast hm) z q)

lemma Ga_tends (σ : ℤ) (z : Z) :
    Tendsto (fun n : ℕ => (Ga σ n z : ℝ≥0∞)) atTop (𝓝 (Ga σ ⊤ z : ℝ≥0∞)) := by
  have big (k : ℕ) (h : ∀ i < k, ¬(0 < i ∧ σ*i ∈ Sw ⊤ z)) : ∀ᶠ n : ℕ in atTop, (k:ℕ∞) ≤ Ga σ n z := by
    have : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range k, 0 < i → σ*(i:ℤ) ∉ Sw n z := by
      rw [Filter.eventually_all_finset]
      intro i hi
      by_cases p : 0 < i
      · filter_upwards [Sw_ev fun q => h i (Finset.mem_range.1 hi) ⟨p,q⟩] with n hn _
        exact hn
      · exact .of_forall fun n q => absurd q p
    filter_upwards [this] with n hn
    refine le_iInf₂ fun i hi => ?_
    by_contra c
    exact hn i (Finset.mem_range.2 (by exact_mod_cast not_le.1 c)) hi.1 hi.2
  induction q : Ga σ ⊤ z using ENat.recTopCoe with
  | top =>
    rw [ENat.toENNReal_top]
    refine ENNReal.tendsto_nhds_top fun k => ?_
    filter_upwards [big (k+1) fun i _ => Ga_top.1 q i] with n hn
    have : ((k+1 : ℕ) : ℝ≥0∞) ≤ Ga σ n z := by exact_mod_cast ENat.toENNReal_mono hn
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) this
  | coe k =>
    have g := Ga_eq.1 q
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [big k g.2] with n hn
    rw [le_antisymm (hn) (q ▸ Ga_mono σ le_top z)]

lemma measurable_GE (σ : ℤ) (N : ℕ∞) : Measurable fun z => (Ga σ N z : ℝ≥0∞) := measurable_from_top.comp (measurable_Ga σ N)

theorem kac_top {μ : Measure Z} [IsFiniteMeasure μ] (h : Lw μ) (σ : ℤ) (e : ℝ≥0∞) :
    ∫⁻ z in Ev σ e, d σ z*(Ga σ ⊤ z : ℝ≥0∞) ∂μ ≤ μ (Ev σ e) := by
  have b (m : ℕ) : ∫⁻ z in Ev σ e, d σ z*(Ga σ m z : ℝ≥0∞) ∂μ ≤ μ (Ev σ e) := by
    have I : Ev σ e = ⋂ n : ℕ, {z | e ≤ D σ n z} := by
      ext z; simp only [Ev,d,Set.mem_ofPred_eq,le_iInf_iff,mem_iInter]
    have t : Tendsto (fun n : ℕ => μ {z | e ≤ D σ n z}) atTop (𝓝 (μ (Ev σ e))) := by
      rw [I]
      exact tendsto_measure_iInter_atTop (fun n => (measurableSet_le measurable_const (measurable_D σ n)).nullMeasurableSet)
        (fun a b hab z hz => (show e ≤ D σ b z from hz).trans (D_anti σ (by exact_mod_cast hab) z))
        ⟨0,measure_ne_top _ _⟩
    refine ge_of_tendsto t ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    refine le_trans ?_ (kac_n h σ n e)
    refine (lintegral_mono fun z => mul_le_mul' (d_le σ n z)
      (ENat.toENNReal_mono (Ga_mono σ (show (m:ℕ∞) ≤ n by exact_mod_cast hn) z))).trans ?_
    refine lintegral_mono_set fun z hz => ?_
    exact (show e ≤ d σ z from hz).trans (d_le σ n z)
  refine le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone
    (fun n => ((measurable_d σ).mul (measurable_GE σ n)).aemeasurable) (.of_forall fun z a b hab => ?_)
    (.of_forall fun z => ?_)) (.of_forall b)
  · exact mul_le_mul_right (ENat.toENNReal_mono (Ga_mono σ (by exact_mod_cast hab) z)) _
  · exact ENNReal.Tendsto.const_mul (Ga_tends σ z) (.inr ((d_one σ z).trans_lt ENNReal.one_lt_top).ne)

/-! ### The densities seen from a copy -/

lemma Kz_inv (σ : ℤ) (k : ℕ) (z : Z) {A : Set Z} (hA : MeasurableSet A) :
    Kz (mv σ) Pr (mv (σ*k) z) A = Kz (mv σ) Pr z A := by
  have m : Measurable[MeasurableSpace.invariants (mv σ)] fun z => Kz (mv σ) Pr z A :=
    Kernel.measurable_coe (condExpKernel Pr (MeasurableSpace.invariants (mv σ))) hA
  have e := MeasurableSpace.comp_eq_of_measurable_invariants m
  rw [← mv_iter]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',← ih]; exact congrFun e _

lemma D_move {μ : Measure Z} (h : Lw μ) (σ : ℤ) (n : ℕ) :
    ∀ᵐ z ∂μ, ∀ k : ℕ, σ*k ∈ Sw n z → D σ n (mv (σ*k) z) = D σ n z := by
  refine h.null (n := n) (mall fun k => mimp (meas_Sw n _)
    (measurableSet_eq_fun ((measurable_D σ n).comp (measurable_mv _)) (measurable_D σ n))) (fun x s t g => ?_) ?_
  · refine forall_congr fun k => ?_
    have e : D σ n (mv (σ*k) (x,s)) = D σ n (mv (σ*k) (x,t)) := D_lev σ n _ _ _ ((cr_Au x _ n s t).2 g)
    show (σ*k ∈ Sw n (x,s) → D σ n (mv (σ*k) (x,s)) = D σ n (x,s)) = _
    rw [e,D_lev σ n x s t g,Sw_agr g]
  · refine all_Ty (n := n) (p := fun _ _ z => ∀ k : ℕ, σ*k ∈ Sw n z → D σ n (mv (σ*k) z) = D σ n z) fun a v => ?_
    have a2 : ∀ᵐ z ∂Pr, ∀ k : ℕ, mv (σ*k) z ∈ Ty n a v → D σ n (mv (σ*k) z) = Kz (mv σ) Pr (mv (σ*k) z) (Ty n a v) :=
      ae_all_iff.2 fun k => (mv_mp (σ*k)).quasiMeasurePreserving.ae (D_Kz σ n a v)
    filter_upwards [D_Kz σ n a v,a2] with z h1 h2 m k hk
    rw [h1 m,h2 k ((mem_Ty m _).2 hk),Kz_inv σ k z (meas_Ty n a v)]

lemma d_move {μ : Measure Z} (h : Lw μ) (σ : ℤ) : ∀ᵐ z ∂μ, ∀ k : ℕ, σ*k ∈ Sw ⊤ z → d σ (mv (σ*k) z) = d σ z := by
  filter_upwards [ae_all_iff.2 (D_move h σ)] with z hz k hk
  exact iInf_congr fun n => hz n k (Sw_anti le_top z hk)

/-! ### The return map -/

noncomputable def Gn (σ : ℤ) (z : Z) : ℕ := (Ga σ ⊤ z).toNat
noncomputable def Sf (σ : ℤ) (z : Z) : Z := mv (σ*Gn σ z) z

lemma measurable_Gn (σ : ℤ) : Measurable (Gn σ) := measurable_from_top.comp (measurable_Ga σ ⊤)
lemma measurable_Sf (σ : ℤ) : Measurable (Sf σ) := by
  have : Measurable fun p : Z × ℕ => mv (σ*p.2) p.1 := measurable_from_prod_countable_left fun k => measurable_mv (σ*k)
  exact this.comp (measurable_id.prodMk (measurable_Gn σ))
lemma Gn_eq {σ : ℤ} {z : Z} (h : Ga σ ⊤ z ≠ ⊤) : Ga σ ⊤ z = Gn σ z := (ENat.natCast_toNat h).symm
lemma Gn_spec {σ : ℤ} {z : Z} (h : Ga σ ⊤ z ≠ ⊤) :
    (0 < Gn σ z ∧ σ*Gn σ z ∈ Sw ⊤ z) ∧ ∀ i < Gn σ z, ¬(0 < i ∧ σ*i ∈ Sw ⊤ z) := Ga_eq.1 (Gn_eq h)

/-- The copies seen from a copy. -/
lemma mv_copy {z : Z} {j : ℤ} (h : j ∈ Sw ⊤ z) : mv j z = (zsh j z.1,z.2) :=
  Prod.ext rfl (funext fun m => h.2 m (ENat.natCast_lt_top m))
lemma Sw_mv {z : Z} {j : ℤ} (h : j ∈ Sw ⊤ z) (m : ℤ) : m ∈ Sw ⊤ (mv j z) ↔ j+m ∈ Sw ⊤ z := by
  rw [mv_copy h]; exact Sw_move ⊤ h m

def Bk (σ : ℤ) (n : ℕ) : Set Z := {z | (0 < n ∧ -(σ*n) ∈ Sw ⊤ z) ∧ ∀ i : ℕ, i < n → ¬(0 < i ∧ -(σ*i) ∈ Sw ⊤ z)}
lemma meas_Bk (σ : ℤ) (n : ℕ) : MeasurableSet (Bk σ n) :=
  mand (mand (.const _) (meas_Sw ⊤ _)) (mall fun _ => mimp (.const _) (mand (.const _) (meas_Sw ⊤ _)).compl)
lemma Bk_disj (σ : ℤ) : Pairwise (Function.onFun Disjoint (Bk σ)) := by
  intro m n ne
  refine Set.disjoint_left.2 fun z p q => ne ?_
  rcases lt_trichotomy m n with l | l | l
  · exact absurd p.1 (q.2 m l)
  · exact l
  · exact absurd q.1 (p.2 n l)

lemma Sf_Bk {σ : ℤ} {z : Z} (h : Ga σ ⊤ z ≠ ⊤) : Sf σ z ∈ Bk σ (Gn σ z) := by
  have g := Gn_spec h
  have z0 : (0:ℤ) ∈ Sw ⊤ z := ⟨rfl,fun _ _ => rfl⟩
  refine ⟨⟨g.1.1,(Sw_mv g.1.2 _).2 (by rw [add_neg_cancel]; exact z0)⟩,fun i hi q => ?_⟩
  refine g.2 (Gn σ z-i) (by omega) ⟨by omega,?_⟩
  have := (Sw_mv g.1.2 _).1 q.2
  rwa [← sub_eq_add_neg,← mul_sub,← Nat.cast_sub hi.le] at this

theorem Sf_le {μ : Measure Z} (h : Lw μ) (σ : ℤ) {B : Set Z} (hB : MeasurableSet B) :
    μ {z | Ga σ ⊤ z ≠ ⊤ ∧ Sf σ z ∈ B} ≤ μ B := by
  calc _ ≤ μ (⋃ n : ℕ, {z | σ*(n:ℤ) ∈ Sw ⊤ z ∧ mv (σ*n) z ∈ Bk σ n ∩ B}) := by
        refine measure_mono ?_
        rintro z ⟨p,q⟩
        exact mem_iUnion.2 ⟨Gn σ z,(Gn_spec p).1.2,Sf_Bk p,q⟩
    _ ≤ ∑' n : ℕ, μ {z | σ*(n:ℤ) ∈ Sw ⊤ z ∧ mv (σ*n) z ∈ Bk σ n ∩ B} := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, μ (Bk σ n ∩ B) := tsum_le_tsum fun n => h.move _ ((meas_Bk σ n).inter hB)
    _ = μ (⋃ n : ℕ, Bk σ n ∩ B) := (measure_iUnion (fun _ _ ne => (Bk_disj σ ne).mono inter_subset_left
        inter_subset_left) fun n => (meas_Bk σ n).inter hB).symm
    _ ≤ μ B := measure_mono (iUnion_subset fun n => inter_subset_right)

lemma Ga_fin {μ : Measure Z} [IsFiniteMeasure μ] (h : Lw μ) (σ : ℤ) {e : ℝ≥0∞} (e0 : e ≠ 0) :
    ∀ᵐ z ∂μ.restrict (Ev σ e), Ga σ ⊤ z ≠ ⊤ := by
  have := ae_lt_top ((measurable_d σ).mul (measurable_GE σ ⊤)) ((kac_top h σ e).trans_lt (measure_lt_top _ _)).ne
  filter_upwards [this,ae_restrict_mem (meas_Ev σ e)] with z hz m c
  have p : d σ z ≠ 0 := fun q => e0 (le_antisymm (q ▸ m) bot_le)
  have hz' : d σ z*(Ga σ ⊤ z : ℝ≥0∞) < ⊤ := hz
  rw [c,ENat.toENNReal_top,ENNReal.mul_top p] at hz'
  exact lt_irrefl _ hz'

theorem Sf_mp {μ : Measure Z} [IsFiniteMeasure μ] (h : Lw μ) (σ : ℤ) {e : ℝ≥0∞} (e0 : e ≠ 0) :
    MeasurePreserving (Sf σ) (μ.restrict (Ev σ e)) (μ.restrict (Ev σ e)) := by
  have mE := meas_Ev σ e
  have mS := measurable_Sf σ
  have le {B : Set Z} (hB : MeasurableSet B) : μ.restrict (Ev σ e) (Sf σ ⁻¹' B) ≤ μ.restrict (Ev σ e) B := by
    rw [Measure.restrict_apply hB]
    refine le_trans (le_trans (measure_mono_ae ?_) (Measure.restrict_apply_le (Ev σ e) _)) (Sf_le h σ (hB.inter mE))
    filter_upwards [Ga_fin h σ e0,ae_restrict_mem mE,ae_restrict_of_ae (d_move h σ)] with z f m k hz
    refine ⟨f,hz,?_⟩
    show e ≤ d σ (mv _ z)
    rw [k _ (Gn_spec f).1.2]; exact m
  refine ⟨mS,Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply mS hB]
  refine le_antisymm (le hB) ?_
  have a := measure_add_measure_compl (μ := μ.restrict (Ev σ e)) (mS hB)
  have b := measure_add_measure_compl (μ := μ.restrict (Ev σ e)) hB
  have c := le hB.compl
  rw [preimage_compl] at c
  have k : μ.restrict (Ev σ e) B+μ.restrict (Ev σ e) Bᶜ ≤ μ.restrict (Ev σ e) (Sf σ ⁻¹' B)+μ.restrict (Ev σ e) Bᶜ := by
    rw [b,← a]; exact add_le_add le_rfl c
  exact (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).1 k

end Kol.Hd
