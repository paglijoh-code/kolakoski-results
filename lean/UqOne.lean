import UqTyp
import UqSup
import UqErg
import DkGrow

/-!
# structure/unique-or-repeated, Proposition 1: the zero–one law

* `Cj j`: the event that site j has the type of site 0. `carry`: moving the row to the copy carries `Q` on
  this event to `Q` on the event for −j.
* `CU`: Case U, `CR`: Case R. `cases_UR`: exactly one of them holds.
* `prop_one`: (1/h) log M_h → h_* almost surely, 0 ≤ h_* ≤ γ, and h_* = 0 if and only if Case U holds.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt
open DZ.Ray (R Agr cons)
open scoped ENNReal

/-- What holds for almost every row holds Q-almost surely. -/
lemma ae_row {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ w ∂Q, p w.1 := by
  have a : ∀ᵐ w ∂(nu.prod du), p w.1 := Measure.quasiMeasurePreserving_fst.ae h
  exact Measure.ae_smul_measure (ae_restrict_of_ae a) 2

/-- A point whose row and digits fit, now and in all rows above. -/
def Ok (w : Om) : Prop := w.1 ∈ Xs ∧ ∀ k, T^[k] w ∈ Gd

lemma ok_ae : ∀ᵐ w ∂Q, Ok w :=
  (ae_row (ae_Xs nu_mem)).and (ae_all_iff.2 fun k => (T_mp.iterate k).quasiMeasurePreserving.ae Q_ae)

lemma Ok.T {w : Om} (h : Ok w) : Ok (T w) :=
  ⟨DD_mem_Xs h.1,fun k => by rw [← Function.iterate_succ_apply]; exact h.2 _⟩

lemma Ok.pt {w : Om} (h : Ok w) (k : ℕ) : pt (Uq.T^[k] w) = up^[k] (Uq.pt w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pt_T (h.2 k),ih]

/-! ### Copies of the type of site 0 -/

/-- Site j has the type of site 0. -/
def Cj (j : ℤ) : Set Om := {w | ty (mv j (pt w)) = ty (pt w)}
/-- The row moved by j places, over the same digits. -/
def mj (j : ℤ) (w : Om) : Om := (zsh j w.1,w.2)

lemma pt_mj {j : ℤ} {w : Om} (h : w ∈ Cj j) : pt (mj j w) = mv j (pt w) :=
  Prod.ext rfl (congrArg Prod.snd h).symm

lemma mj_Gd {j : ℤ} {w : Om} (h : w ∈ Cj j) (g : w ∈ Gd) : mj j w ∈ Gd :=
  Eq.trans g (congrArg Prod.fst h).symm

lemma mj_back {j : ℤ} {w : Om} (h : w ∈ Cj j) : mj j w ∈ Cj (-j) := by
  show ty (mv (-j) (pt (mj j w))) = ty (pt (mj j w))
  rw [pt_mj h,mv_mv,add_neg_cancel,mv_zero]; exact h.symm

lemma mj_mj (j : ℤ) (w : Om) : mj (-j) (mj j w) = w := by
  refine Prod.ext ?_ rfl
  show zsh (-j) (zsh j w.1) = w.1
  rw [zsh_zsh,neg_add_cancel,zsh_zero]

lemma mj_add {i j : ℤ} {w : Om} (h : w ∈ Cj j) (g : mj j w ∈ Cj i) : w ∈ Cj (j+i) := by
  have g : ty (mv i (pt (mj j w))) = ty (pt (mj j w)) := g
  rw [pt_mj h,mv_mv] at g
  exact g.trans h

lemma measurable_ty : Measurable ty :=
  ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd

lemma measurable_mv (j : ℤ) : Measurable (mv j) := by
  have c : Measurable fun z : Z => cr z.1 j z.2 := by
    have n (n : ℕ) : Measurable fun z : (Fin n → Bool) × R => Fx.gw (List.ofFn z.1) z.2 :=
      measurable_from_prod_countable_right fun v => Fx.Au_meas (Fx.GG_le (Fx.gw_GG (List.ofFn v)))
    have m (n : ℕ) : Measurable fun z : (Fin n → Bool) × R => (Fx.gw (List.ofFn z.1))⁻¹ z.2 :=
      measurable_from_prod_countable_right fun v => Fx.Au_meas (inv_mem (Fx.GG_le (Fx.gw_GG (List.ofFn v))))
    have w (a : ℤ) (n : ℕ) : Measurable fun z : Z => ((fun i : Fin n => z.1 (a+i)),z.2) :=
      (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
    cases j with
    | ofNat k => exact (n k).comp (w 0 k)
    | negSucc k => exact (m (k+1)).comp (w _ (k+1))
  exact ((measurable_zsh j).comp measurable_fst).prodMk c

lemma meas_Cj (j : ℤ) : MeasurableSet (Cj j) :=
  measurableSet_eq_fun (measurable_ty.comp ((measurable_mv j).comp measurable_pt)) (measurable_ty.comp measurable_pt)

lemma measurable_mj (j : ℤ) : Measurable (mj j) := ((measurable_zsh j).comp measurable_fst).prodMk measurable_snd

/-- **Moving to a copy preserves Q.** -/
theorem carry (j : ℤ) {B : Set Om} (hB : MeasurableSet B) : Q (Cj j ∩ mj j ⁻¹' B) = Q (Cj (-j) ∩ B) := by
  have p : MeasurePreserving (mj j) (nu.prod du) (nu.prod du) := (mp_zsh nu_mem j).prod (MeasurePreserving.id du)
  have e : Cj j ∩ mj j ⁻¹' B ∩ Gd = mj j ⁻¹' (Cj (-j) ∩ B ∩ Gd) := by
    ext w
    constructor
    · rintro ⟨⟨a,b⟩,c⟩; exact ⟨⟨mj_back a,b⟩,mj_Gd a c⟩
    · rintro ⟨⟨a,b⟩,c⟩
      have a' := mj_back a
      have c' := mj_Gd a c
      rw [mj_mj,neg_neg] at a'
      rw [mj_mj] at c'
      exact ⟨⟨a',b⟩,c'⟩
  rw [Q,smul_apply,smul_apply,Measure.restrict_apply ((meas_Cj j).inter (measurable_mj j hB)),
    Measure.restrict_apply ((meas_Cj _).inter hB),e,
    p.measure_preimage (((meas_Cj _).inter hB).inter meas_Gd).nullMeasurableSet]

/-- Case U: almost every type occurs only once in its row. -/
def CU : Prop := ∀ᵐ w ∂Q, ∀ j ≠ 0, w ∉ Cj j
/-- Case R: almost every type occurs infinitely often on both sides. -/
def CR : Prop := ∀ᵐ w ∂Q, ∀ N : ℕ, (∃ j : ℤ, N < j ∧ w ∈ Cj j) ∧ ∃ j : ℤ, j < -N ∧ w ∈ Cj j

/-- A copy one row higher gives a copy with the same digit, on the same side. -/
lemma lift_copy {w : Om} (h : Ok w) {k : ℤ} (hk : T w ∈ Cj k) :
    ∃ j, InRun w.1 j k ∧ dig (zsh j w.1) = dig w.1 ∧ w ∈ Cj j ∧ (0 < k → 0 < j) ∧ (k < 0 → j < 0) := by
  have nt := noTri_of_mem_Xs h.1
  have hk : ty (mv k (pt (T w))) = ty (pt (T w)) := hk
  rw [pt_T (show w ∈ Gd from h.2 0)] at hk
  obtain ⟨j,r,d,e⟩ := down_site (z := pt w) nt (hk.trans (ty_us nt))
  have mo := (strictMono_rs (noTri_hd nt) (isRS_hd nt)).monotone
  have z := inRun_zero nt
  exact ⟨j,r,d,e,fun p => z.2.trans_le ((add_le_add_right (mo (by omega)) _).trans r.1),
    fun p => r.2.trans_le ((add_le_add_right (mo (by omega)) _).trans z.1)⟩

/-- There is a copy on the right. -/
def Rt : Set Om := ⋃ j : ℤ, ⋃ _ : 0 < j, Cj j
/-- There is a copy on the left. -/
def Lf : Set Om := ⋃ j : ℤ, ⋃ _ : j < 0, Cj j
lemma meas_Rt : MeasurableSet Rt := .iUnion fun j => .iUnion fun _ => meas_Cj j
lemma meas_Lf : MeasurableSet Lf := .iUnion fun j => .iUnion fun _ => meas_Cj j
lemma mem_Rt {w : Om} : w ∈ Rt ↔ ∃ j : ℤ, 0 < j ∧ w ∈ Cj j := by simp [Rt]
lemma mem_Lf {w : Om} : w ∈ Lf ↔ ∃ j : ℤ, j < 0 ∧ w ∈ Cj j := by simp [Lf]

lemma Rt_zo : Q Rt = 0 ∨ ∀ᵐ w ∂Q, w ∈ Rt := by
  rcases T_ergodic.ae_empty_or_univ_of_preimage_ae_le meas_Rt.nullMeasurableSet (by
    filter_upwards [ok_ae] with w h g
    obtain ⟨k,p,hk⟩ := mem_Rt.1 g
    obtain ⟨j,_,_,c,q,_⟩ := lift_copy h hk
    exact mem_Rt.2 ⟨j,q p,c⟩) with h | h
  · exact Or.inl (ae_eq_empty.1 h)
  · exact Or.inr (eventuallyEqSet_univ.1 h)

lemma Lf_zo : Q Lf = 0 ∨ ∀ᵐ w ∂Q, w ∈ Lf := by
  rcases T_ergodic.ae_empty_or_univ_of_preimage_ae_le meas_Lf.nullMeasurableSet (by
    filter_upwards [ok_ae] with w h g
    obtain ⟨k,p,hk⟩ := mem_Lf.1 g
    obtain ⟨j,_,_,c,_,q⟩ := lift_copy h hk
    exact mem_Lf.2 ⟨j,q p,c⟩) with h | h
  · exact Or.inl (ae_eq_empty.1 h)
  · exact Or.inr (eventuallyEqSet_univ.1 h)

lemma Cj_neg (j : ℤ) : Q (Cj j) = Q (Cj (-j)) := by
  have := carry j MeasurableSet.univ
  rwa [preimage_univ,inter_univ,inter_univ] at this

lemma Rt_Lf : Q Rt = 0 ↔ Q Lf = 0 := by
  simp only [Rt,Lf,measure_iUnion_null_iff]
  constructor
  · intro h j hj; rw [Cj_neg]; exact h (-j) (by omega)
  · intro h j hj; rw [Cj_neg]; exact h (-j) (by omega)

lemma follow {A : Set Om} (hA : MeasurableSet A) (h : ∀ᵐ w ∂Q, w ∈ A) :
    ∀ᵐ w ∂Q, ∀ j, w ∈ Cj j → mj j w ∈ A := by
  refine ae_all_iff.2 fun j => ?_
  have := carry j hA.compl
  rw [measure_mono_null inter_subset_right (show Q Aᶜ = 0 from ae_iff.1 h)] at this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with w g c
  by_contra k; exact g ⟨c,k⟩

/-- Almost surely there are infinitely many copies on each side, or there is none. -/
theorem cases_UR : (CU ∧ ¬CR) ∨ (CR ∧ ¬CU) := by
  have ex : ¬(CU ∧ CR) := by
    rintro ⟨a,b⟩
    obtain ⟨w,h,k⟩ := (Filter.Eventually.and a b).exists
    obtain ⟨j,p,c⟩ := (k 0).1
    exact h j (by rintro rfl; simp at p) c
  have : CU ∨ CR := by
    rcases Rt_zo with h | h
    · left
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h,measure_eq_zero_iff_ae_notMem.1 (Rt_Lf.1 h)] with w a b j hj c
      rcases lt_or_gt_of_ne hj with g | g
      · exact b (mem_Lf.2 ⟨j,g,c⟩)
      · exact a (mem_Rt.2 ⟨j,g,c⟩)
    · right
      have h' : ∀ᵐ w ∂Q, w ∈ Lf := Lf_zo.resolve_left fun g => by
        have r := measure_eq_zero_iff_ae_notMem.1 (Rt_Lf.2 g)
        obtain ⟨w,a,b⟩ := (h.and r).exists
        exact b a
      filter_upwards [h,h',follow meas_Rt h,follow meas_Lf h'] with w a b c d N
      constructor
      · induction N with
        | zero => obtain ⟨j,p,q⟩ := mem_Rt.1 a; exact ⟨j,by exact_mod_cast p,q⟩
        | succ N ih =>
          obtain ⟨j,p,q⟩ := ih
          obtain ⟨i,r,s⟩ := mem_Rt.1 (c j q)
          exact ⟨j+i,by push_cast; omega,mj_add q s⟩
      · induction N with
        | zero => obtain ⟨j,p,q⟩ := mem_Lf.1 b; exact ⟨j,by simpa using p,q⟩
        | succ N ih =>
          obtain ⟨j,p,q⟩ := ih
          obtain ⟨i,r,s⟩ := mem_Lf.1 (d j q)
          exact ⟨j+i,by push_cast; omega,mj_add q s⟩
  rcases this with h | h
  · exact Or.inl ⟨h,fun g => ex ⟨h,g⟩⟩
  · exact Or.inr ⟨h,fun g => ex ⟨g,h⟩⟩

/-! ### The limit -/

lemma measurable_Nc (h : ℕ) : Measurable fun p : (Bool × R) × (Bool × R) => Nc h p.1 p.2 := by
  induction h with
  | zero =>
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const measurable_const
  | succ h ih =>
    refine Finset.measurable_fun_sum _ fun d _ => ih.comp (Measurable.prodMk ?_ measurable_snd)
    have : Measurable fun X : Bool × R => us d X :=
      measurable_const.prodMk (measurable_from_prod_countable_right fun b => measurable_sp d b)
    exact this.comp measurable_fst

/-- log M_h. -/
noncomputable def al (h : ℕ) (w : Om) : ℝ := Real.log (Nc h (ty (pt w)) (ty (pt (T^[h] w))))

lemma al_eq {w : Om} (hw : Ok w) (h : ℕ) : al h w = Real.log (Mc h (pt w)) := by
  rw [al,Mc_eq hw.1,hw.pt]

lemma al_super : ∀ᵐ w ∂Q, ∀ h l, al h w+al l (T^[h] w) ≤ al (h+l) w := by
  filter_upwards [ok_ae] with w hw h l
  have hk : ∀ k, Ok (T^[k] w) := fun k => by
    induction k with
    | zero => exact hw
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.T
  rw [al_eq hw,al_eq (hk h),al_eq hw,hw.pt]
  have a : (0:ℝ) < Mc h (pt w) := by exact_mod_cast Mc_pos (z := pt w) hw.1 h
  have b : (0:ℝ) < Mc l (up^[h] (pt w)) := by exact_mod_cast Mc_pos (up_it_X (z := pt w) hw.1 h) l
  rw [← Real.log_mul a.ne' b.ne']
  exact Real.log_le_log (mul_pos a b) (by exact_mod_cast Mc_mul (z := pt w) hw.1 h l)

lemma measurable_al (h : ℕ) : Measurable (al h) :=
  Real.measurable_log.comp ((Measurable.of_discrete (f := fun n : ℕ => (n:ℝ))).comp ((measurable_Nc h).comp
    ((measurable_ty.comp measurable_pt).prodMk (measurable_ty.comp (measurable_pt.comp (measurable_T.iterate h))))))

lemma al_nonneg (h : ℕ) (w : Om) : 0 ≤ al h w := Real.log_natCast_nonneg _
lemma al_le (h : ℕ) (w : Om) : al h w ≤ Real.log 3*h := by
  rw [al]
  rcases Nat.eq_zero_or_pos (Nc h (ty (pt w)) (ty (pt (T^[h] w)))) with g | g
  · rw [g,Nat.cast_zero,Real.log_zero]
    exact mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  · rw [mul_comm,← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast g) (by exact_mod_cast Nc_le h _ _)

/-- **Proposition 1**, the limit and (a). -/
theorem prop_one : ∃ hs : ℝ, 0 ≤ hs ∧ hs ≤ gam ∧
    (∀ᵐ w ∂Q, Tendsto (fun h : ℕ => Real.log (Mc h (pt w))/h) atTop (𝓝 hs)) ∧
    (hs = 0 → CU) ∧ (0 < hs → CR) := by
  obtain ⟨U,lim,mean,U0⟩ := super_ergodic T_ergodic measurable_al al_nonneg al_le al_super
  have lim' : ∀ᵐ w ∂Q, Tendsto (fun h : ℕ => Real.log (Mc h (pt w))/h) atTop (𝓝 U) := by
    filter_upwards [lim,ok_ae] with w h g
    exact h.congr fun n => by rw [al_eq g]
  refine ⟨U,U0,?_,lim',?_,?_⟩
  · obtain ⟨w,h,g,o⟩ := (lim'.and ((ae_row growth).and ok_ae)).exists
    refine le_of_tendsto_of_tendsto' h g fun n => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have c : Mc n (pt w) ≤ (th n w.1-tl n w.1).toNat := by
      classical
      rw [← Int.card_Ico]; unfold Mc Cp; exact Finset.card_filter_le _ _
    have p := Mc_pos (z := pt w) o.1 n
    refine Real.log_le_log (by exact_mod_cast p) ?_
    show (Mc n (pt w):ℝ) ≤ ((th n w.1-tl n w.1 : ℤ):ℝ)
    have : (Mc n (pt w):ℤ) ≤ th n w.1-tl n w.1 := by omega
    exact_mod_cast this
  · intro e
    have one : ∀ᵐ w ∂Q, ∀ n, al n w = 0 := ae_all_iff.2 fun n => by
      have i : Integrable (al n) Q := .of_bound (measurable_al n).aestronglyMeasurable (Real.log 3*n)
        (ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (al_nonneg n w)]; exact al_le n w)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ae_of_all _ fun w => le_antisymm ?_ (al_nonneg _ _)
        simpa using al_le 0 w
      · have m := mean n hn
        rw [e,div_le_iff₀ (by exact_mod_cast hn),zero_mul] at m
        exact (integral_eq_zero_iff_of_nonneg (al_nonneg n) i).1 (le_antisymm m (integral_nonneg (al_nonneg n)))
    filter_upwards [one,ok_ae,ae_row (ae_exhaust nu_mem)] with w a o ex j hj c
    obtain ⟨m,h1,h2⟩ := ex (j.natAbs+1)
    have m1 : Mc m (pt w) ≤ 1 := by
      by_contra g
      have := Real.log_pos (show (1:ℝ) < Mc m (pt w) by exact_mod_cast not_le.1 g)
      rw [← al_eq o,a m] at this; exact lt_irrefl _ this
    refine hj (Finset.card_le_one.1 m1 j (mem_Cp.2 ⟨⟨?_,?_⟩,c⟩) 0 (mem_Cp.2 ⟨⟨?_,?_⟩,by rw [mv_zero]⟩))
    · show tl m w.1 ≤ j; omega
    · show j < th m w.1; omega
    · show tl m w.1 ≤ 0; omega
    · show 0 < th m w.1; omega
  · intro p
    rcases cases_UR with ⟨u,_⟩ | ⟨r,_⟩
    · exfalso
      obtain ⟨w,h,g⟩ := (lim'.and u).exists
      have : ∀ n, Mc n (pt w) ≤ 1 := fun n => Finset.card_le_one.2 fun i hi j hj => by
        have z (i) (hi : i ∈ Cp n (pt w) (ty (pt w))) : i = 0 := by
          by_contra q; exact g i q (mem_Cp.1 hi).2
        rw [z i hi,z j hj]
      have e : (fun n : ℕ => Real.log (Mc n (pt w))/n) = fun _ => 0 := funext fun n => by
        have : Real.log (Mc n (pt w)) = 0 := by
          have := this n
          interval_cases Mc n (pt w) <;> simp
        rw [this,zero_div]
      rw [e] at h
      exact p.ne (tendsto_nhds_unique tendsto_const_nhds h)
    · exact r

end Kol.Uq
