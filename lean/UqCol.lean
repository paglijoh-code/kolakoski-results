import UqLaw
import EvWord

/-!
# structure/unique-or-repeated, §1: columns from digits, and the densities (3)

* `ad d b t`: the column at the start of a run of letters b, taken to the site with digit d.
* `co e`: the column of the marked site, from the digits below it.
* `pt w`: the row with the column of its marked site. `pt_T`: `T` moves up one row.
* `Q_dens`, `nu_dens`: the two densities (3).
-/

namespace Kol.Uq
open List hiding cons
open MeasureTheory Set TT Dk FG
open TZ hiding lt tl
open DZ.Ray (R Agr Cy cons tl agr_succ eq_of_agr fm)
open Kol.Ca (eg)
open Kol.Fx (gw gw_app gw_one eg_cons eg_Au Au Au_meas Au_mp Le Wr pre_gw)
open scoped Kol.Ca

/-- From the start of a run of letters b to the site with digit d. -/
def ad (d : Fin 3) (b : Bool) : Equiv.Perm R := if d = 2 then eg b else 1
lemma ad_Au (d : Fin 3) (b : Bool) : ad d b ∈ Au := by
  unfold ad; split_ifs
  · exact eg_Au b
  · exact one_mem _

/-- The column above, from the digit d, the letter b and the column t of the marked site. -/
def sp (d : Fin 3) (b : Bool) (t : R) : R := cons b ((ad d b)⁻¹ t)

lemma sp_agr (d : Fin 3) (b : Bool) (n : ℕ) (t v : R) :
    Agr (n+1) (sp d b t) v ↔ b = v 0 ∧ Agr n t (ad d b (tl v)) := by
  rw [agr_succ]
  refine and_congr Iff.rfl ?_
  show Agr n ((ad d b)⁻¹ t) (tl v) ↔ _
  rw [← ad_Au d b n]
  exact iff_of_eq (congrArg (Agr n · _) (by rw [Equiv.Perm.inv_def,Equiv.apply_symm_apply]))

lemma sp_agr' (d : Fin 3) (b : Bool) (n : ℕ) (t t' : R) (h : Agr n t t') :
    Agr (n+1) (sp d b t) (sp d b t') :=
  agr_succ.2 ⟨rfl,((inv_mem (ad_Au d b)) n t t').2 h⟩

/-- The first letters of the column, from the first digits. -/
def ap : ℕ → De → R
  | 0, _ => fun _ => false
  | n+1, e => sp (e 0) (lt (e 1)) (ap n (sh e))

lemma ap_agr : ∀ (n k : ℕ) (e : De), Agr n (ap (n+k) e) (ap n e)
  | 0, _, _ => fun _ h => absurd h (Nat.not_lt_zero _)
  | n+1, k, e => by
    rw [show n+1+k = (n+k)+1 by omega]
    exact sp_agr' _ _ n _ _ (ap_agr n k (sh e))

/-- The column of the marked site. -/
def co (e : De) : R := fun k => ap (k+1) e k

lemma co_ap (n : ℕ) (e : De) : Agr n (co e) (ap n e) := fun k hk => by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt hk
  have := ap_agr (k+1) j e k (Nat.lt_succ_self k)
  rw [show k+j+1 = k+1+j by omega]; exact this.symm

/-- The column of the row above. -/
theorem co_eq (e : De) : co e = sp (e 0) (lt (e 1)) (co (sh e)) :=
  eq_of_agr fun n => by
    cases n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n => exact (co_ap (n+1) e).trans (sp_agr' _ _ n _ _ (co_ap n (sh e))).symm

lemma co_cn (d : Fin 3) (e : De) : co (cn d e) = sp d (lt (e 0)) (co e) := co_eq (cn d e)

lemma measurable_sp (d : Fin 3) (b : Bool) : Measurable (sp d b) := by
  refine Measurable.of_eval fun i => ?_
  cases i with
  | zero => exact measurable_const
  | succ i => exact (measurable_pi_apply i).comp (Au_meas (inv_mem (ad_Au d b)))

lemma measurable_ap (n : ℕ) : Measurable (ap n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have : Measurable fun z : (Fin 3 × Bool) × R => sp z.1.1 z.1.2 z.2 :=
      measurable_from_prod_countable_right fun z => measurable_sp z.1 z.2
    exact this.comp ((((measurable_pi_apply 0).prodMk
      ((Measurable.of_discrete (f := lt)).comp (measurable_pi_apply 1)))).prodMk (ih.comp measurable_sh))

lemma measurable_co : Measurable co :=
  Measurable.of_eval fun i => (measurable_pi_apply i).comp (measurable_ap (i+1))

/-- The row with the column of its marked site. -/
def pt (w : Om) : Z := (w.1,co w.2)
lemma measurable_pt : Measurable pt := measurable_fst.prodMk (measurable_co.comp measurable_snd)

/-- `up` in terms of the digit. -/
lemma up_eq (z : Z) : up z = (DD z.1,sp (dig z.1) (z.1 0) z.2) := by
  refine Prod.ext rfl ?_
  show cons (z.1 0) (cr z.1 (st z.1) z.2) = cons (z.1 0) ((ad (dig z.1) (z.1 0))⁻¹ z.2)
  congr 1
  rcases st_cases z.1 with ⟨p,q⟩ | ⟨p,_⟩
  · have m : cr z.1 (-1) = (eg (z.1 (-1)))⁻¹ := by
      show (gw (wd z.1 (-1) 1))⁻¹ = _
      rw [wd_one,gw_one]
    rw [ad,ite_eq_left (dig_eq_two_iff.2 p),p,m,q]
  · rw [ad,ite_eq_right fun g => by rw [dig_eq_two_iff.1 g] at p; exact absurd p (by decide),p,inv_one]
    rfl

/-- `T` moves up one row. -/
theorem pt_T {w : Om} (h : w ∈ Gd) : pt (T w) = up (pt w) := by
  rw [up_eq]
  refine Prod.ext rfl ?_
  show co (cn (dig w.1) w.2) = _
  have h : lt (w.2 0) = w.1 0 := h
  rw [co_cn,h]; rfl

/-! ### Lengths of expansions -/

lemma lt_true : ∀ d : Fin 3, lt d = true ↔ d ≠ 0 := by decide

/-- The letters above split an expansion. -/
theorem Le_split (a : Bool) (v : R) (n : ℕ) :
    Le [a] v (n+1) = ∑ d : Fin 3, if lt d = a then Le [v 0] (ad d (v 0) (tl v)) n else 0 := by
  have e : Le [a] v (n+1) = (Wf (E (v 0) [a]) (ρ n (tl v))).length := by
    conv_lhs => rw [← DZ.Ray.cons_tl v]
    show (Wf [a] (ρ (n+1) (cons (v 0) (tl v)))).length = _
    rw [Fx.pre_cons']; rfl
  rw [e,Fin.sum_univ_three]
  cases a with
  | false => simp [lt,ad,Le,Wr,E,val]
  | true =>
    have : E (v 0) [true] = [v 0]++[v 0] := rfl
    rw [this,Ev.Wf_app,length_append,← pre_gw,gw_one]
    simp [lt,ad,Le,Wr]

lemma Le_zero (a : Bool) (v : R) : Le [a] v 0 = 1 := rfl

/-- The mass of the digits below the letter a that give the column v. -/
theorem du_col (n : ℕ) : ∀ (a : Bool) (v : R),
    du.real (co ⁻¹' Cy n v ∩ bl a) = Le [a] v (n+1)/3^(n+1) := by
  have mC (n v) : MeasurableSet (co ⁻¹' Cy n v) := measurable_co (DZ.Ray.measurableSet_Cy n v)
  induction n with
  | zero =>
    intro a v
    rw [du_split ((mC _ _).inter (meas_bl a)),Le_split]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : lt d = a
    · rw [ite_eq_left h,Le_zero,show cn d ⁻¹' (co ⁻¹' Cy 0 v ∩ bl a) = univ from
        eq_univ_of_forall fun e => ⟨fun _ h => absurd h (Nat.not_lt_zero _),h⟩,probReal_univ]
      norm_num
    · rw [ite_eq_right h,show cn d ⁻¹' (co ⁻¹' Cy 0 v ∩ bl a) = ∅ from
        eq_empty_of_forall_notMem fun e he => h he.2,measureReal_empty]
      norm_num
  | succ n ih =>
    intro a v
    rw [du_split ((mC _ _).inter (meas_bl a)),Le_split]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : lt d = a
    · have : cn d ⁻¹' (co ⁻¹' Cy (n+1) v ∩ bl a) = co ⁻¹' Cy n (ad d (v 0) (tl v)) ∩ bl (v 0) := by
        ext e
        show Agr (n+1) (co (cn d e)) v ∧ lt d = a ↔ Agr n (co e) (ad d (v 0) (tl v)) ∧ lt (e 0) = v 0
        rw [co_cn,sp_agr]
        constructor
        · rintro ⟨⟨g,k⟩,_⟩; rw [g] at k; exact ⟨k,g⟩
        · rintro ⟨k,g⟩; rw [g]; exact ⟨⟨rfl,k⟩,h⟩
      rw [ite_eq_left h,this,ih,pow_succ _ (n+1)]; ring
    · rw [ite_eq_right h,show cn d ⁻¹' (co ⁻¹' Cy (n+1) v ∩ bl a) = ∅ from
        eq_empty_of_forall_notMem fun e he => h he.2,measureReal_empty]
      norm_num

/-- **(3) for Q**: the mass of rows in E whose marked column begins like v. -/
theorem Q_dens {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (n : ℕ) (v : R) :
    Q.real (pt ⁻¹' (E ×ˢ Cy n v)) = ∑ a : Bool, 2*nu.real (E ∩ at0 a)*(Le [a] v (n+1)/3^(n+1)) := by
  have : pt ⁻¹' (E ×ˢ Cy n v) = E ×ˢ (co ⁻¹' Cy n v) := rfl
  rw [this,Q_rect hE (measurable_co (DZ.Ray.measurableSet_Cy n v)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [du_col]; ring

/-! ### Dekking's law, seen from the n-cells -/

lemma measurable_up : Measurable up := by
  have : up = fun z : Z => (DD z.1,sp (dig z.1) (z.1 0) z.2) := funext up_eq
  rw [this]
  refine (measurable_DD.comp measurable_fst).prodMk ?_
  have : Measurable fun z : (Fin 3 × Bool) × R => sp z.1.1 z.1.2 z.2 :=
    measurable_from_prod_countable_right fun z => measurable_sp z.1 z.2
  exact this.comp (((measurable_dig.comp measurable_fst).prodMk
    ((measurable_pi_apply 0).comp measurable_fst)).prodMk measurable_snd)

/-- Dekking's law with fair columns, seen from the letter of Δⁿx above site 0. -/
noncomputable def Nn (n : ℕ) : Measure Z := (nu.prod fm).map up^[n]
instance (n : ℕ) : IsProbabilityMeasure (Nn n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_up.iterate n).aemeasurable).2 inferInstance

/-- **(3) for Dekking's law**: the density of (Δⁿx, the n letters below its site 0). -/
theorem nu_dens (n : ℕ) : ∀ {E : Set (ℤ → Bool)} (_ : MeasurableSet E) (v : R),
    (Nn n).real (E ×ˢ Cy n v) = ∑ a : Bool, nu.real (E ∩ at0 a)*(Le [a] v n/3^n) := by
  induction n with
  | zero =>
    intro E hE v
    have : Cy 0 v = univ := eq_univ_of_forall fun _ _ h => absurd h (Nat.not_lt_zero _)
    rw [Nn,Function.iterate_zero,Measure.map_id,this,measureReal_prod_prod,probReal_univ,
      Fintype.sum_bool,split_letter E,Le_zero,Le_zero]
    norm_num [add_comm]
  | succ n ih =>
    intro E hE v
    have mC (n v) := DZ.Ray.measurableSet_Cy n v
    have e0 : Nn (n+1) = (Nn n).map up := by
      rw [Nn,Nn,Measure.map_map measurable_up (measurable_up.iterate n),Function.iterate_succ']
    rw [e0,map_measureReal_apply measurable_up (hE.prod (mC _ _))]
    have md (d : Fin 3) : MeasurableSet {x | dig x = d} := measurable_dig (measurableSet_singleton d)
    have e : up ⁻¹' (E ×ˢ Cy (n+1) v) = ⋃ d ∈ (Finset.univ : Finset (Fin 3)),
        (at0 (v 0) ∩ {x | dig x = d} ∩ DD ⁻¹' E) ×ˢ Cy n (ad d (v 0) (tl v)) := by
      ext ⟨x,s⟩
      simp only [mem_iUnion,Finset.mem_univ,exists_prop,true_and,mem_prod,mem_preimage]
      rw [up_eq]
      show DD x ∈ E ∧ Agr (n+1) (sp (dig x) (x 0) s) v ↔ _
      rw [sp_agr]
      constructor
      · rintro ⟨h,g,k⟩; rw [g] at k; exact ⟨dig x,⟨⟨g,rfl⟩,h⟩,k⟩
      · rintro ⟨d,⟨⟨g,h1⟩,h⟩,k⟩
        have h1 : dig x = d := h1
        have g : x 0 = v 0 := g
        subst h1; rw [g]; exact ⟨h,rfl,k⟩
    rw [e,measureReal_biUnion_finset]
    rotate_left
    · intro a _ b _ h
      refine Set.disjoint_left.2 fun w h1 h2 => h ?_
      exact (Eq.symm h1.1.1.2).trans h2.1.1.2
    · exact fun d _ => (((meas_at0 _).inter (md d)).inter (measurable_DD hE)).prod (mC _ _)
    have l (d : Fin 3) : (Nn n).real ((at0 (v 0) ∩ {x | dig x = d} ∩ DD ⁻¹' E) ×ˢ Cy n (ad d (v 0) (tl v))) =
        1/3*nu.real (E ∩ at0 (lt d))*(Le [v 0] (ad d (v 0) (tl v)) n/3^n) := by
      rw [ih (((meas_at0 _).inter (md d)).inter (measurable_DD hE)),
        Finset.sum_eq_single (v 0)]
      · rw [← digit_law hE (v 0) d]; congr 2
        exact inter_eq_left.2 fun x h => h.1.1
      · intro b _ h
        have : at0 (v 0) ∩ {x | dig x = d} ∩ DD ⁻¹' E ∩ at0 b = ∅ :=
          eq_empty_of_forall_notMem fun x hx => h ((Eq.symm hx.2).trans hx.1.1.1)
        rw [this,measureReal_empty,zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun d _ => l d]
    simp only [Le_split _ v n,Fintype.sum_bool,Fin.sum_univ_three]
    simp [lt]
    ring

end Kol.Uq
