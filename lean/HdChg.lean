import HdOne

/-!
# measures/history-density, Appendix D, Lemma 1: change of law

* `Low n g`: g depends on the row and on the first n letters of the column.
* `Sm_low`: whether two sites have the same (n+2)-type is seen from the row and n letters of the column.
* `lemma_one`: such a function has the same law under Q and under ν seen from its (n+1)-cells (`Nn (n+1)`).
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (St ex rs rs_ex rs_agr gw Le Wr Le_succ gw_digit)
open scoped ENNReal

lemma gw_fix (V : List Bool) (s : R) (n : ℕ) : Agr n (gw V s) s ↔ ∀ i < n, (Le V s i).bodd = false := by
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [gw_digit]
  cases s i <;> cases (Le V s i).bodd <;> simp

lemma wr_eq {V : List Bool} {m : ℕ} {s t : R} (h : Agr m s t) : Wr V s m = Wr V t m := by
  rw [Wr,Wr,Kol.Ca.pre_agr.2 h]

lemma agr_last {n : ℕ} {s t : R} : Agr (n+1) s t ↔ Agr n s t ∧ s n = t n :=
  ⟨fun h => ⟨h.mono (Nat.le_succ n),h n (Nat.lt_succ_self n)⟩,fun ⟨h,k⟩ i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with g | rfl
    · exact h i g
    · exact k⟩

lemma gw_low (V : List Bool) {n N : ℕ} (hN : N ≤ n+2) {s t : R} (h : Agr n s t) :
    Agr N (gw V s) s ↔ Agr N (gw V t) t := by
  rw [gw_fix,gw_fix]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  cases i with
  | zero => rw [Fx.Le_zero,Fx.Le_zero]
  | succ i => rw [Le_succ,Le_succ,wr_eq (h.mono (by omega))]

/-- **|W_n| does not depend on the last letter.** -/
theorem Sm_low (x : ℤ → Bool) {n N : ℕ} (hN : N ≤ n+2) {s t : R} (h : Agr n s t) : Sm N (x,s) = Sm N (x,t) := by
  ext j
  refine and_congr Iff.rfl ?_
  cases j with
  | ofNat k => exact gw_low _ hN h
  | negSucc k =>
    set V := wd x (Int.negSucc k) (k+1)
    have e (u : R) : Agr N ((gw V)⁻¹ u) u ↔ Agr N (gw V u) u := by
      have := (Fx.GG_le (Fx.gw_GG V)) N ((gw V)⁻¹ u) u
      rw [← this,show gw V ((gw V)⁻¹ u) = u from (gw V).apply_symm_apply u]
      exact ⟨Agr.symm,Agr.symm⟩
    exact (e s).trans ((gw_low V hN h).trans (e t).symm)

/-! ### The two laws on events of low depth -/

lemma Cy_split (m : ℕ) (v : R) : Cy m v = Cy (m+1) v ∪ Cy (m+1) (fl m v) := by
  ext s
  constructor
  · intro h
    by_cases e : s m = v m
    · exact .inl (agr_last.2 ⟨h,e⟩)
    · refine .inr (agr_last.2 ⟨Agr.trans h (fl_agr m v),?_⟩)
      rw [fl_self]; revert e; cases s m <;> cases v m <;> simp
  · rintro (h | h)
    · exact h.mono (Nat.le_succ m)
    · exact Agr.trans (h.mono (Nat.le_succ m)) (fl_agr m v).symm

lemma box_law {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (m : ℕ) (v : R) :
    Q.real (pt ⁻¹' (E ×ˢ Cy m v)) = (Nn (m+1)).real (E ×ˢ Cy m v) := by
  have : IsFiniteMeasure (Nn (m+1)) := by unfold Nn; infer_instance
  have dj : Disjoint (E ×ˢ Cy (m+1) v) (E ×ˢ Cy (m+1) (fl m v)) := by
    refine Set.disjoint_left.2 fun z a b => ?_
    have p : z.2 m = v m := a.2 m (Nat.lt_succ_self m)
    have q : z.2 m = fl m v m := b.2 m (Nat.lt_succ_self m)
    rw [fl_self,p] at q
    revert q; cases v m <;> simp
  rw [Q_dens hE,Cy_split,prod_union,measureReal_union dj (hE.prod (DZ.Ray.measurableSet_Cy _ _)),
    nu_dens _ hE,nu_dens _ hE,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Le_succ [a] (fl m v),Le_succ [a] v,wr_eq (fl_agr m v)]
  ring

/-- g depends on the row and on the first n letters of the column. -/
def Low {α : Type*} (n : ℕ) (g : Z → α) : Prop := ∀ x s t, Agr n s t → g (x,s) = g (x,t)

lemma event_law {n : ℕ} {A : Set Z} (mA : MeasurableSet A) (l : Low n (· ∈ A)) : Q (pt ⁻¹' A) = Nn (n+1) A := by
  have : IsFiniteMeasure (Nn (n+1)) := by unfold Nn; infer_instance
  let S : St n → Set (ℤ → Bool) := fun v => {x | (x,ex v) ∈ A}
  have mS (v) : MeasurableSet (S v) := mA.preimage (measurable_id.prodMk measurable_const)
  have mC (v : R) := DZ.Ray.measurableSet_Cy n v
  have e : A = ⋃ v ∈ (Finset.univ : Finset (St n)), S v ×ˢ Cy n (ex v) := by
    ext ⟨x,s⟩
    simp only [mem_iUnion,Finset.mem_univ,exists_prop,true_and,mem_prod]
    constructor
    · intro h
      have g : Agr n s (ex (rs n s)) := rs_agr.1 (rs_ex _).symm
      exact ⟨_,(l x _ _ g).mp h,g⟩
    · rintro ⟨v,h,g⟩; exact (l x _ _ g).mpr h
  have dis : (↑(Finset.univ : Finset (St n)) : Set (St n)).PairwiseDisjoint fun v => S v ×ˢ Cy n (ex v) := by
    intro v _ w _ h
    refine Set.disjoint_left.2 fun z h1 h2 => h ?_
    have : Agr n (ex v) (ex w) := Agr.trans (Agr.symm h1.2) h2.2
    rw [← rs_ex v,← rs_ex w]; exact rs_agr.2 this
  have : Q.real (pt ⁻¹' A) = (Nn (n+1)).real A := by
    rw [e,preimage_iUnion₂,measureReal_biUnion_finset
      (fun v hv w hw h => (dis hv hw h).preimage pt)
      (fun v _ => Uq.measurable_pt ((mS v).prod (mC _))),
      measureReal_biUnion_finset dis (fun v _ => (mS v).prod (mC _))]
    exact Finset.sum_congr rfl fun v _ => box_law (mS v) n _
  exact (measureReal_eq_measureReal_iff).1 this

/-- **Lemma 1 (change of law).** -/
theorem lemma_one {α : Type*} [MeasurableSpace α] {n : ℕ} {g : Z → α} (m : Measurable g) (l : Low n g) :
    Q.map (fun w => g (pt w)) = (nu.prod fm).map fun z => g (Uq.up^[n+1] z) := by
  refine Measure.ext fun B hB => ?_
  have mu : Measurable Uq.up^[n+1] := measurable_up.iterate _
  have e1 : Q.map (fun w => g (pt w)) B = Q (pt ⁻¹' (g ⁻¹' B)) := Measure.map_apply (m.comp Uq.measurable_pt) hB
  have e2 : (nu.prod fm).map (fun z => g (Uq.up^[n+1] z)) B = (nu.prod fm) (Uq.up^[n+1] ⁻¹' (g ⁻¹' B)) :=
    Measure.map_apply (m.comp mu) hB
  rw [e1,e2]
  refine (event_law (n := n) (m hB) fun x s t h => ?_).trans (Measure.map_apply mu (m hB))
  show (g (x,s) ∈ B) = (g (x,t) ∈ B)
  rw [l x s t h]

lemma lemma_one_ae {n : ℕ} {p : Z → Prop} (m : MeasurableSet {z | p z}) (l : Low n p) (h : ∀ᵐ w ∂Q, p (pt w)) :
    ∀ᵐ z ∂(nu.prod fm), p (Uq.up^[n+1] z) := by
  have mu : Measurable Uq.up^[n+1] := measurable_up.iterate _
  have e := event_law (n := n) (A := {z | p z}ᶜ) m.compl fun x s t g => by
    show (¬ p (x,s)) = ¬ p (x,t)
    rw [l x s t g]
  rw [Nn,Measure.map_apply mu m.compl] at e
  exact ae_iff.2 (e.symm.trans (ae_iff.1 h))

end Kol.Hd
