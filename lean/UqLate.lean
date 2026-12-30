import UqExch
import SrCross
import SrGrow
import SrNine

/-!
# structure/unique-or-repeated, Proposition 1(c)

The link with structure/short-returns. Its type `kz n x` of the n-cell of site 0 is the letter above the
cell followed by the first letters of the cells below it (`ps n x`); `col_ps` says that these are the first
n letters of the column of the letter above. So its next copy (`Kol.Sr.tau 1 n 1`) and its U(n,r) (`Kol.Sr.UU`)
can be read in the row above.

* `prop_one_c_tau`: in Case R, ν(τ_n > e^{δn}) → 0 for every δ > 0; `not_late`: so the hypothesis of
  Theorem R(b) of short-returns fails.
* `prop_one_c_U`: in Case R, U(n,⌈θn⌉) → 0 for every θ > 0: the hypothesis of its Corollary R(d) fails.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt
open DZ.Ray (R Agr Cy cons agr_succ fm)
open scoped Kol.Ca
open Kol.Sr (UU Once cp tau)

lemma st_start {x : ℤ → Bool} (hx : NoTri x) (k : ℤ) : st (zsh (st x+rs (hd x) k) x) = 0 := by
  have mo := strictMono_rs (noTri_hd hx) (isRS_hd hx)
  have h : InRun x (st x+rs (hd x) k) k := ⟨le_rfl,by have := mo (lt_add_one k); omega⟩
  rw [h.st_eq hx]; ring

lemma up_start {x : ℤ → Bool} (hx : NoTri x) (s : R) (k : ℤ) :
    mv k (up (x,s)) = up (mv (st x+rs (hd x) k) (x,s)) := by
  have mo := strictMono_rs (noTri_hd hx) (isRS_hd hx)
  exact (up_mv hx s ⟨le_rfl,by have := mo (lt_add_one k); omega⟩).symm

/-- The column of the letter above an n-cell, below its first n letters: the column of the start of the cell. -/
lemma col_far (n : ℕ) : ∀ (z : Z) (_ : z.1 ∈ Xs) (m : ℕ),
    (up^[n] z).2 (n+m) = (mv (tl n z.1) z).2 m := by
  induction n with
  | zero => intro z _ m; rw [zero_add]; show z.2 m = (mv 0 z).2 m; rw [mv_zero]
  | succ n ih =>
    rintro ⟨x,s⟩ hx m
    have nt := noTri_of_mem_Xs hx
    rw [Function.iterate_succ_apply,show n+1+m = n+(m+1) by omega,ih _ (DD_mem_Xs hx)]
    show (mv (tl n (DD x)) (up (x,s))).2 (m+1) = _
    rw [up_start nt]
    show cr (zsh _ x) (st (zsh _ x)) (cr x _ s) m = _
    rw [st_start nt,cr_zero]; rfl

lemma col_new (n : ℕ) {z : Z} (hx : z.1 ∈ Xs) : (up^[n+1] z).2 n = ph (n+1) z.1 := by
  obtain ⟨x,s⟩ := z
  have nt := noTri_of_mem_Xs hx
  have := col_far n (up (x,s)) (DD_mem_Xs hx) 0
  rw [add_zero] at this
  rw [Function.iterate_succ_apply,this]
  show (mv (tl n (DD x)) (up (x,s))).2 0 = _
  rw [up_start nt]
  show zsh _ x 0 = x (tl (n+1) x)
  exact congrArg x (zero_add _)

/-- The first n letters of the column above an n-cell are the first letters of its cells. -/
theorem col_ps (n : ℕ) : ∀ (z : Z) (_ : z.1 ∈ Xs), ρ n (up^[n] z).2 = ps n z.1 := by
  induction n with
  | zero => intro z _; rfl
  | succ n ih =>
    intro z hx
    rw [DZ.Ray.pre_succ,col_new n hx,Function.iterate_succ_apply,ih _ (DD_mem_Xs hx)]; rfl

lemma up_fst (n : ℕ) (z : Z) : (up^[n] z).1 = DD^[n] z.1 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,ih]; rfl

/-- The start of the cell number k. -/
lemma up_En (n : ℕ) : ∀ (z : Z) (_ : z.1 ∈ Xs) (k : ℤ), up^[n] (mv (Dk.En n z.1 k) z) = mv k (up^[n] z) := by
  induction n with
  | zero => intro z _ k; rfl
  | succ n ih =>
    rintro ⟨x,s⟩ hx k
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,← ih _ (DD_mem_Xs hx)]
    exact congrArg _ (up_start (noTri_of_mem_Xs hx) s _).symm

/-- The cell number k has the type of the cell of site 0 if and only if its letter has the n-type of site 0. -/
theorem kz_Sm (n : ℕ) {z : Z} (hx : z.1 ∈ Xs) (k : ℤ) :
    kz n (zsh (Dk.En n z.1 k) z.1) = kz n z.1 ↔ k ∈ Sm n (up^[n] z) := by
  have e := up_En n z hx k
  have a : ps n (zsh (Dk.En n z.1 k) z.1) = ρ n (mv k (up^[n] z)).2 := by
    rw [← e]; exact (col_ps n (mv _ z) (zsh_mem_Xs hx _)).symm
  have b : DD^[n] (zsh (Dk.En n z.1 k) z.1) 0 = (up^[n] z).1 k := by
    have := congrArg (fun w : Z => w.1 0) e
    simp only [up_fst] at this
    refine this.trans ?_
    show (up^[n] z).1 (0+k) = _
    rw [zero_add]
  rw [kz,kz,a,b,← col_ps n z hx,List.cons.injEq,Ca.pre_agr,← up_fst]
  exact Iff.rfl

/-! ### Returns -/

lemma Nn_ge (n C : ℕ) : nu.real {x | (C:ℝ) < tau 1 n 1 x} ≤ 1-(Nn n).real (Tn n C) := by
  have mu : Measurable up^[n] := measurable_up.iterate n
  have c := probReal_compl_eq_one_sub (μ := Nn n) (meas_Tn n C)
  rw [← c,Nn,map_measureReal_apply mu (meas_Tn n C).compl]
  have e : nu.real {x | (C:ℝ) < tau 1 n 1 x} = (nu.prod fm).real (Prod.fst ⁻¹' {x | (C:ℝ) < tau 1 n 1 x}) := by
    rw [show (Prod.fst ⁻¹' {x | (C:ℝ) < tau 1 n 1 x} : Set Z) = {x | (C:ℝ) < tau 1 n 1 x} ×ˢ univ by ext; simp,
      measureReal_prod_prod,probReal_univ,mul_one]
  rw [e]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have g : ∀ᵐ z ∂(nu.prod fm), z.1 ∈ Xs := Measure.quasiMeasurePreserving_fst.ae (ae_Xs nu_mem)
  filter_upwards [g] with z hx h k
  obtain ⟨j,hj,s⟩ := k
  obtain ⟨a,b⟩ := Finset.mem_Icc.1 hj
  have k := (kz_Sm n hx j).2 s
  have : 1 ≤ cp 1 n C z.1 := by
    refine Finset.card_pos.2 ⟨j.toNat,Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (by omega),?_⟩⟩
    rw [one_mul,Int.toNat_of_nonneg (by omega)]; exact k
  have : tau 1 n 1 z.1 ≤ C := Nat.sInf_le this
  have h : (C:ℝ) < tau 1 n 1 z.1 := h
  exact absurd h (not_lt.2 (by exact_mod_cast this))

/-- **Proposition 1(c)**, next copies. -/
theorem prop_one_c_tau (r : CR) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => nu.real {x | Real.exp (δ*n) < tau 1 n 1 x}) atTop (𝓝 0) := by
  obtain ⟨L,h1,_,h3⟩ := prop_one_b
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨C,hC⟩ := ((h3 r).eventually_const_lt (show 1-ε < 1 by linarith)).exists
  have ex : Tendsto (fun n : ℕ => Real.exp (δ*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  filter_upwards [(h1 C).eventually_const_lt hC,ex.eventually_ge_atTop (C:ℝ)] with n a b
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have : nu.real {x | Real.exp (δ*n) < tau 1 n 1 x} ≤ nu.real {x | (C:ℝ) < tau 1 n 1 x} :=
    measureReal_mono fun x h => lt_of_le_of_lt b h
  linarith [Nn_ge n C]

/-- In Case R the hypothesis of Theorem R(b) of short-returns fails. -/
theorem not_late (r : CR) : ¬Sr.Late := by
  rintro ⟨γ,c,hγ,hc,h⟩
  obtain ⟨n,a,b⟩ := (h.and_eventually ((prop_one_c_tau r hγ).eventually_lt_const hc)).exists
  exact absurd a (not_le.2 b)

/-- The r-cell of site 0 contains no other site with the n-type of site 0. -/
def Al1 (n r : ℕ) : Set Z := {z | ∀ i : ℤ, tl r z.1 ≤ i → i < th r z.1 → i ∈ Sm n z → i = 0}

lemma meas_Al1 (n r : ℕ) : MeasurableSet (Al1 n r) := by
  have a (i : ℤ) : MeasurableSet {z : Z | tl r z.1 ≤ i} :=
    measurableSet_le ((continuous_tl r).measurable.comp measurable_fst) measurable_const
  have b (i : ℤ) : MeasurableSet {z : Z | i < th r z.1} := by
    have : Measurable fun x : ℤ → Bool => th r x := measurable_th r
    exact measurableSet_lt measurable_const (this.comp measurable_fst)
  have : Al1 n r = ⋂ i : ℤ, ({z | tl r z.1 ≤ i}ᶜ ∪ ({z | i < th r z.1}ᶜ ∪ ({z | i ∈ Sm n z}ᶜ ∪ {_z | i = 0}))) := by
    ext z
    simp only [Al1,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff]
    refine forall_congr' fun i => ?_
    tauto
  rw [this]
  exact .iInter fun i => (a i).compl.union ((b i).compl.union ((meas_Sm n i).compl.union (.const _)))

lemma UU_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : UU n r ≤ Q.real {w | ∀ i, tl r w.1 ≤ i → i < th r w.1 → w ∈ Cj i → i = 0} := by
  have mu : Measurable up^[n] := measurable_up.iterate n
  have h1 : UU n r ≤ (Nn n).real (Al1 n r) := by
    have e : UU n r = (nu.prod fm).real (Prod.fst ⁻¹' {x | Once n (n+r) x}) := by
      rw [show (Prod.fst ⁻¹' {x | Once n (n+r) x} : Set Z) = {x | Once n (n+r) x} ×ˢ univ by ext; simp,
        measureReal_prod_prod,probReal_univ,mul_one,UU]
    rw [e,Nn,map_measureReal_apply mu (meas_Al1 n r)]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    have g : ∀ᵐ z ∂(nu.prod fm), z.1 ∈ Xs := Measure.quasiMeasurePreserving_fst.ae (ae_Xs nu_mem)
    filter_upwards [g] with z hx h i a b s
    rw [up_fst] at a b
    have mo := En_mono n hx
    have o := h (Dk.En n z.1 i)
      (by rw [← En_zero,Sr.En_comp]; rw [← En_zero] at a; exact mo.monotone a)
      (by rw [← En_one,Sr.En_comp]; rw [← En_one] at b; exact mo b)
      ((kz_Sm n hx i).2 s)
    rw [← En_zero,← En_one] at o
    have p := mo.le_iff_le.1 o.1
    have q := mo.lt_iff_lt.1 o.2
    omega
  refine h1.trans ?_
  have x := exchange hn (fun x s => ∀ i : ℤ, tl r x ≤ i → i < th r x → i ∈ s → i = 0) (meas_Al1 n r)
  exact x.symm.le.trans (measureReal_mono fun w h i a b c => h i a b (mem_Cj_iff.1 c n))

/-- **Proposition 1(c)**, uniqueness in cells. -/
theorem prop_one_c_U (c : CR) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ => UU n ⌈θ*n⌉₊) atTop (𝓝 0) := by
  have mE (r : ℕ) : MeasurableSet {w : Om | ∀ i, tl r w.1 ≤ i → i < th r w.1 → w ∈ Cj i → i = 0} := by
    have a (i : ℤ) : MeasurableSet {z : Om | tl r z.1 ≤ i} :=
      measurableSet_le ((continuous_tl r).measurable.comp measurable_fst) measurable_const
    have b (i : ℤ) : MeasurableSet {z : Om | i < th r z.1} :=
      measurableSet_lt measurable_const ((measurable_th r).comp measurable_fst)
    have : {w : Om | ∀ i, tl r w.1 ≤ i → i < th r w.1 → w ∈ Cj i → i = 0} =
        ⋂ i : ℤ, ({z | tl r z.1 ≤ i}ᶜ ∪ ({z | i < th r z.1}ᶜ ∪ ((Cj i)ᶜ ∪ {_z | i = 0}))) := by
      ext z
      simp only [mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff]
      refine forall_congr' fun i => ?_
      tauto
    rw [this]
    exact .iInter fun i => (a i).compl.union ((b i).compl.union ((meas_Cj i).compl.union (.const _)))
  have lim : Tendsto (fun r : ℕ => Q {w | ∀ i, tl r w.1 ≤ i → i < th r w.1 → w ∈ Cj i → i = 0}) atTop (𝓝 (Q ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty mE ?_
    filter_upwards [c,ok_ae,ae_row (ae_exhaust nu_mem)] with w a o ex
    obtain ⟨j,p,q⟩ := (a 0).1
    obtain ⟨m,h1,h2⟩ := ex (j.natAbs+1)
    filter_upwards [eventually_ge_atTop m] with r hr
    refine ⟨fun h => ?_,fun h => h.elim⟩
    have t := Sr.tile_le hr o.1
    have := h j (by omega) (by omega) q
    simp [this] at p
  rw [measure_empty] at lim
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  have cl : Tendsto (fun n : ℕ => ⌈θ*n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hθ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (lim.comp cl)
    (.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn using UU_le hn _

end Kol.Uq
