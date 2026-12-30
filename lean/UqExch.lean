import UqOne
import FxRand

/-!
# structure/unique-or-repeated, (4) and Proposition 1(b): exchange of laws

* `Sm n z`: the sites with the n-type of site 0.
* `exchange`: an event about the letters and the set `Sm n` has the same probability under Q and under
  Dekking's law seen from its n-cells (`Nn n`), for n ≥ 1.
* `prop_one_b`: the limits of ν(τ_n ≤ C).
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt
open DZ.Ray (R Agr Cy cons agr_succ fm)
open Kol.Fx (St ex rs rs_ex Au Le Wr Wr_succ Le_succ len_E)
open scoped Kol.Ca

lemma cr_Au (x : ℤ → Bool) (k : ℤ) : cr x k ∈ Au := by
  cases k with
  | ofNat n => exact Fx.GG_le (Fx.gw_GG _)
  | negSucc n => exact inv_mem (Fx.GG_le (Fx.gw_GG _))

/-! ### Exchange of the last letter -/

/-- Exchange the letter number m (from 0). -/
def fl (m : ℕ) (s : R) : R := fun k => s k ^^ decide (k = m)
lemma fl_agr (m : ℕ) (s : R) : Agr m s (fl m s) := fun k hk => by
  show _ = (s k ^^ decide (k = m)); rw [decide_eq_false (by omega),Bool.xor_false]
lemma fl_self (m : ℕ) (s : R) : fl m s m = !s m := by simp [fl]

lemma valsum_E (b c : Bool) (h : c = !b) (w : List Bool) : valsum (E b w)+valsum (E c w) = 3*valsum w := by
  subst h
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    have := ih (!b)
    rw [E,E,valsum_append,valsum_append,valsum_cons]
    rw [Bool.not_not] at this ⊢
    cases x <;> cases b <;> simp [val,List.replicate_succ,valsum_cons,show valsum [] = 0 from rfl] at this ⊢ <;> omega

/-- **(2)**: exchanging the last letter. -/
theorem Le_flip (V : List Bool) (m : ℕ) (s : R) : Le V s (m+2)+Le V (fl m s) (m+2) = 3*Le V s (m+1) := by
  have e : Wr V (fl m s) m = Wr V s m := by
    rw [Wr,Wr,Ca.pre_agr.2 (fl_agr m s).symm]
  rw [Le_succ,Le_succ,Le_succ,Wr_succ,Wr_succ,e]
  exact valsum_E _ _ (fl_self m s) _

/-- The n-type of a column is exchanged consistently. -/
lemma same_fl {e : Equiv.Perm R} (he : e ∈ Au) (m : ℕ) (s : R) :
    Agr (m+1) (e (fl m s)) (fl m s) ↔ Agr (m+1) (e s) s := by
  have snoc (a b : R) : Agr (m+1) a b ↔ Agr m a b ∧ a m = b m :=
    ⟨fun h => ⟨h.mono (Nat.le_succ m),h m (Nat.lt_succ_self m)⟩,fun ⟨h,k⟩ i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with g | rfl
      · exact h i g
      · exact k⟩
  have a : Agr m (e s) (e (fl m s)) := (he m _ _).2 (fl_agr m s)
  have b : e (fl m s) m = !e s m := by
    have : ¬Agr (m+1) (e s) (e (fl m s)) := fun h => by
      have := ((he (m+1) _ _).1 h) m (Nat.lt_succ_self m)
      rw [fl_self] at this; revert this; cases s m <;> decide
    rw [snoc] at this
    have := fun h => this ⟨a,h⟩
    revert this; cases e s m <;> cases e (fl m s) m <;> simp
  rw [snoc,snoc,b,fl_self]
  refine and_congr ⟨fun h => a.trans (h.trans (fl_agr m s).symm),fun h => a.symm.trans (h.trans (fl_agr m s))⟩ ?_
  cases e s m <;> cases s m <;> decide

/-! ### Exchange of laws -/

/-- The sites with the n-type of site 0: the same letter, and the same first n letters of the column. -/
def Sm (n : ℕ) (z : Z) : Set ℤ := {j | z.1 j = z.1 0 ∧ Agr n (cr z.1 j z.2) z.2}

lemma Sm_agr {n : ℕ} {x : ℤ → Bool} {s t : R} (h : Agr n s t) : Sm n (x,s) = Sm n (x,t) := by
  ext j
  refine and_congr Iff.rfl ?_
  have := (cr_Au x j n s t).2 h
  exact ⟨fun g => this.symm.trans (g.trans h),fun g => this.trans (g.trans h.symm)⟩

lemma Sm_fl (m : ℕ) (x : ℤ → Bool) (s : R) : Sm (m+1) (x,fl m s) = Sm (m+1) (x,s) := by
  ext j; exact and_congr Iff.rfl (same_fl (cr_Au x j) m s)

/-- **(4) Exchange of laws.** -/
theorem exchange {n : ℕ} (hn : 1 ≤ n) (P : (ℤ → Bool) → Set ℤ → Prop)
    (mE : MeasurableSet {z : Z | P z.1 (Sm n z)}) :
    Q.real (pt ⁻¹' {z | P z.1 (Sm n z)}) = (Nn n).real {z | P z.1 (Sm n z)} := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  set A := {z : Z | P z.1 (Sm (m+1) z)}
  let S : St (m+1) → Set (ℤ → Bool) := fun v => {x | (x,ex v) ∈ A}
  have mS (v) : MeasurableSet (S v) := mE.preimage (measurable_id.prodMk measurable_const)
  have mC (v : R) := DZ.Ray.measurableSet_Cy (m+1) v
  have e : A = ⋃ v ∈ (Finset.univ : Finset (St (m+1))), S v ×ˢ Cy (m+1) (ex v) := by
    ext ⟨x,s⟩
    simp only [mem_iUnion,Finset.mem_univ,exists_prop,true_and,mem_prod]
    have k (v : St (m+1)) (h : Agr (m+1) s (ex v)) : (x,s) ∈ A ↔ x ∈ S v := by
      show P x _ ↔ P x _
      rw [Sm_agr h]
    constructor
    · intro h
      have g : Agr (m+1) s (ex (rs (m+1) s)) := Fx.rs_agr.1 (rs_ex _).symm
      exact ⟨_,(k _ g).1 h,g⟩
    · rintro ⟨v,h,g⟩; exact (k v g).2 h
  have dis : (↑(Finset.univ : Finset (St (m+1))) : Set (St (m+1))).PairwiseDisjoint
      fun v => S v ×ˢ Cy (m+1) (ex v) := by
    intro v _ w _ h
    refine Set.disjoint_left.2 fun z h1 h2 => h ?_
    have : Agr (m+1) (ex v) (ex w) := h1.2.symm.trans h2.2
    rw [← rs_ex v,← rs_ex w]; exact Fx.rs_agr.2 this
  let φ : St (m+1) → St (m+1) := fun v i => v i ^^ decide ((i:ℕ) = m)
  have inv : Function.Involutive φ := fun v => funext fun i => by
    show ((v i ^^ _) ^^ _) = v i
    rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have fx (v) : Agr (m+1) (ex (φ v)) (fl m (ex v)) := by
    intro k hk
    have := congrFun (rs_ex (φ v)) ⟨k,hk⟩
    have h2 := congrFun (rs_ex v) ⟨k,hk⟩
    refine Eq.trans this ?_
    show (v ⟨k,hk⟩ ^^ decide (k = m)) = (ex v k ^^ decide (k = m))
    rw [← h2]; rfl
  have Sφ (v) : S (φ v) = S v := by
    ext x
    show P x _ ↔ P x _
    rw [Sm_agr (fx v),Sm_fl]
  have Lφ (a : Bool) (v) : Le [a] (ex (φ v)) (m+2) = Le [a] (fl m (ex v)) (m+2) := by
    rw [Le_succ,Le_succ,Wr,Wr,Ca.pre_agr.2 (fx v)]
  have m2 : MeasurableSet A := mE
  have h1 : Q.real (pt ⁻¹' A) = ∑ v, ∑ a : Bool, 2*nu.real (S v ∩ at0 a)*(Le [a] (ex v) (m+2)/3^(m+2)) := by
    conv_lhs => rw [e]
    rw [preimage_iUnion₂,measureReal_biUnion_finset
      (fun v hv w hw h => (dis hv hw h).preimage pt)
      (fun v _ => measurable_pt ((mS v).prod (mC _)))]
    exact Finset.sum_congr rfl fun v _ => Q_dens (mS v) (m+1) (ex v)
  have h2 : (Nn (m+1)).real A = ∑ v, ∑ a : Bool, nu.real (S v ∩ at0 a)*(Le [a] (ex v) (m+1)/3^(m+1)) := by
    conv_lhs => rw [e]
    rw [measureReal_biUnion_finset dis (fun v _ => (mS v).prod (mC _))]
    exact Finset.sum_congr rfl fun v _ => nu_dens (m+1) (mS v) (ex v)
  have h3 : Q.real (pt ⁻¹' A) = ∑ v, ∑ a : Bool, 2*nu.real (S v ∩ at0 a)*(Le [a] (fl m (ex v)) (m+2)/3^(m+2)) := by
    rw [h1,← Equiv.sum_comp (inv.toPerm φ)]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
    show 2*nu.real (S (φ v) ∩ at0 a)*(Le [a] (ex (φ v)) (m+2)/3^(m+2)) = _
    rw [Sφ,Lφ]
  have : Q.real (pt ⁻¹' A)+Q.real (pt ⁻¹' A) = 2*(Nn (m+1)).real A := by
    refine (congrArg₂ (· + ·) h1 h3).trans ?_
    rw [← Finset.sum_add_distrib,h2,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := Le_flip [a] m (ex v)
    have : (Le [a] (ex v) (m+2):ℝ)+Le [a] (fl m (ex v)) (m+2) = 3*Le [a] (ex v) (m+1) := by exact_mod_cast this
    rw [← mul_add,← add_div,this,pow_succ (3:ℝ) (m+1)]
    field_simp
  linarith

/-! ### Proposition 1(b) -/

lemma meas_Sm (n : ℕ) (j : ℤ) : MeasurableSet {z : Z | j ∈ Sm n z} := by
  have a : MeasurableSet {z : Z | z.1 j = z.1 0} :=
    measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst) ((measurable_pi_apply 0).comp measurable_fst)
  have b : MeasurableSet {z : Z | Agr n (cr z.1 j z.2) z.2} := by
    have : {z : Z | Agr n (cr z.1 j z.2) z.2} = ⋂ k ∈ Finset.range n, {z : Z | cr z.1 j z.2 k = z.2 k} := by
      ext z; simp [Agr]
    rw [this]
    exact Finset.measurableSet_biInter _ fun k _ => measurableSet_eq_fun
      ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_mv j))) ((measurable_pi_apply k).comp measurable_snd)
  exact a.inter b

/-- The event τ_n ≤ C: one of the next C sites has the n-type of site 0. -/
def Tn (n C : ℕ) : Set Z := {z | ∃ j ∈ Finset.Icc (1:ℤ) C, j ∈ Sm n z}
lemma meas_Tn (n C : ℕ) : MeasurableSet (Tn n C) := by
  have : Tn n C = ⋃ j ∈ Finset.Icc (1:ℤ) C, {z | j ∈ Sm n z} := by ext z; simp [Tn]
  rw [this]; exact Finset.measurableSet_biUnion _ fun j _ => meas_Sm n j

lemma mem_Cj_iff {j : ℤ} {w : Om} : w ∈ Cj j ↔ ∀ n, j ∈ Sm n (pt w) := by
  have k : zsh j w.1 0 = w.1 j := congrArg w.1 (zero_add j)
  constructor
  · intro h n
    exact ⟨k.symm.trans (congrArg Prod.fst h),fun i _ => congrFun (congrArg Prod.snd h) i⟩
  · intro h
    exact Prod.ext (k.trans (h 0).1) (DZ.Ray.eq_of_agr fun n => (h n).2)

/-- lim_n ν(τ_n ≤ C) is the probability that X₀ has a copy among the next C sites. -/
theorem tau_lim (C : ℕ) : Tendsto (fun n => (Nn n).real (Tn n C)) atTop
    (𝓝 (Q.real (⋃ j ∈ Finset.Icc (1:ℤ) C, Cj j))) := by
  have an : Antitone fun n => pt ⁻¹' Tn n C := by
    rintro n m h w ⟨j,hj,a,b⟩
    exact ⟨j,hj,a,b.mono h⟩
  have e : ⋂ n, pt ⁻¹' Tn n C = ⋃ j ∈ Finset.Icc (1:ℤ) C, Cj j := by
    ext w
    simp only [mem_iInter,mem_iUnion,exists_prop,mem_Cj_iff]
    constructor
    · intro h
      by_contra g
      push Not at g
      choose! N hN using g
      obtain ⟨j,hj,a⟩ := h ((Finset.Icc (1:ℤ) C).sup N)
      exact hN j hj ⟨a.1,a.2.mono (Finset.le_sup hj)⟩
    · rintro ⟨j,hj,h⟩ n; exact ⟨j,hj,h n⟩
  have := tendsto_measure_iInter_atTop (μ := Q) (fun n => (measurable_pt (meas_Tn n C)).nullMeasurableSet) an
    ⟨0,measure_ne_top _ _⟩
  rw [e] at this
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact exchange hn (fun _ s => ∃ j ∈ Finset.Icc (1:ℤ) C, j ∈ s) (meas_Tn n C)

/-- **Proposition 1(b).** -/
theorem prop_one_b : ∃ L : ℕ → ℝ, (∀ C, Tendsto (fun n => (Nn n).real (Tn n C)) atTop (𝓝 (L C))) ∧
    (CU → ∀ C, L C = 0) ∧ (CR → Tendsto L atTop (𝓝 1)) := by
  refine ⟨_,tau_lim,fun u C => ?_,fun r => ?_⟩
  · rw [measureReal_eq_zero_iff (measure_ne_top _ _)]
    refine measure_eq_zero_iff_ae_notMem.2 (u.mono fun w h g => ?_)
    obtain ⟨j,hj,c⟩ := mem_iUnion₂.1 g
    exact h j (by have := (Finset.mem_Icc.1 hj).1; omega) c
  · have mo : Monotone fun C : ℕ => ⋃ j ∈ Finset.Icc (1:ℤ) C, Cj j := fun C D h =>
      biUnion_subset_biUnion_left (Finset.Icc_subset_Icc_right (by exact_mod_cast h))
    have t := tendsto_measure_iUnion_atTop (μ := Q) mo
    have o : Q (⋃ C : ℕ, ⋃ j ∈ Finset.Icc (1:ℤ) C, Cj j) = 1 := by
      rw [← prob_compl_eq_zero_iff (.iUnion fun C => Finset.measurableSet_biUnion _ fun j _ => meas_Cj j)]
      refine ae_iff.1 (r.mono fun w h => ?_)
      obtain ⟨j,p,c⟩ := (h 0).1
      exact mem_iUnion.2 ⟨j.toNat,mem_iUnion₂.2 ⟨j,Finset.mem_Icc.2 ⟨by have : ((0:ℕ):ℤ) < j := p; omega,by omega⟩,c⟩⟩
    rw [o] at t
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp t

end Kol.Uq
