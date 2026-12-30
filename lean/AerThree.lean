import AerTypes

/-! If the rows `Φ(β)` are closed with probability more than 2/5, almost all of them are full
(`results/measures/almost-every-row`, proof of Theorem 3(a)). -/
namespace Kol.Aer
open Kol.DZ Kol.DZ.Ray List MeasureTheory Filter Topology
open Kol.OM (Lg dv Fr)
open Kol.Ct (measurable_cons)
open scoped ENNReal

variable {β γ : R} {n m : ℕ} {c : Bool} {u v w : List Bool} {y : ℕ → Bool}

/-! ### Measurability -/

lemma measurable_Phi : Measurable Phi := by
  refine measurable_pi_iff.2 fun k => measurable_to_bool ?_
  have : (fun β => Phi β k) ⁻¹' {true} = ⋃ n, {β | n ≥ 1 ∧ (Uw n β)[k]? = some true} := by
    ext β; simp [Phi]
  rw [this]
  exact .iUnion fun n => meas_of_agr n fun {β γ} h => by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, show Uw n β = Uw n γ from Ew_congr _ _ h]

lemma meas_sg (i : ℕ) (w : List Bool) : MeasurableSet {y : R | sg y i w.length = w} :=
  meas_of_agr (i + w.length) fun {β γ} h => by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      show sg β i w.length = sg γ i w.length from sg_ext.2 fun k hk => h _ (by omega)]

lemma meas_Oy (w : List Bool) : MeasurableSet {y : R | Oy y w} := by
  have : {y : R | Oy y w} = ⋃ i, {y : R | sg y i w.length = w} := by ext; simp [Oy]
  rw [this]; exact .iUnion fun i => meas_sg i w

lemma meas_Cl : MeasurableSet {y : R | Cl y} := by
  have : {y : R | Cl y} = ⋂ w, ({y : R | Oy y w}ᶜ ∪ {y | Oy y (cw w)}) := by
    ext y; simp only [Cl, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq,
      imp_iff_not_or]
  rw [this]; exact .iInter fun w => (meas_Oy w).compl.union (meas_Oy _)

lemma meas_Fu : MeasurableSet {y : R | Fu y} := by
  have : {y : R | Fu y} = ⋂ w, ({y : R | DB.Smooth w}ᶜ ∪ {y | Oy y w}) := by
    ext y; simp only [Fu, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq,
      imp_iff_not_or]
  rw [this]; exact .iInter fun w => (MeasurableSet.const _).compl.union (meas_Oy _)

lemma meas_Lk (l : Bool × Bool → Bool) : MeasurableSet {y : R | Lk l y} := by
  have : {y : R | Lk l y} = ⋃ K, ⋂ i, {y : R | Rt K y i → l (dv (pr i y)) = false} := by
    ext y; simp [Lk]
  rw [this]
  refine .iUnion fun K => .iInter fun i => meas_of_agr (i + K) fun {β γ} h => ?_
  have a : pr i β = pr i γ := pre_agr (h.mono (by omega))
  have b : Rt K β i ↔ Rt K γ i := forall_congr' fun k => imp_congr_right fun hk => by
    rw [h _ (show i + k < i + K by omega), h k (by omega)]
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, a, b]

/-! ### Rows of a fair sequence -/

/-- What holds for almost every `β`: all `Φ(σⁱβ)` are smooth rows. -/
def Ok (β : R) : Prop := Gd β ∧ ∀ i, Row (Phi (tl^[i] β))

lemma ae_Ok : ∀ᵐ β ∂fm, Ok β := ae_Gd.and four

lemma Ok.tl (h : Ok β) : Ok (tl β) := ⟨h.1.tl, fun i => h.2 (i + 1)⟩

/-- An almost sure property also holds with a letter put in front. -/
lemma ae_cons {p : R → Prop} (h : ∀ᵐ β ∂fm, p β) (c : Bool) : ∀ᵐ β ∂fm, p (Ray.cons c β) := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null h
  have := fm_split_two h2
  rw [h3, eq_comm, mul_eq_zero, add_eq_zero] at this
  have z : fm (Ray.cons c ⁻¹' N) = 0 := by
    rcases this with t | t
    · exact absurd t (by simp)
    · cases c
      · exact t.1
      · exact t.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with β hb
  by_contra t; exact hb (h1 t)

lemma Phi_cons (h : Gd (Ray.cons c β)) : Phi (Ray.cons c β) = Ex c (Phi β) := Phi_Ex h

lemma full_tl (h : Ok β) (hf : Fu (Phi β)) : Fu (Phi (tl β)) := by
  intro w hw
  have h1 : w ∈ Lg (T (full BX)).1 := by rw [T_full]; exact mem_Lg_Xs.2 hw
  obtain ⟨c, hc⟩ := DZ.mem_Lg_T.1 h1
  have := hf _ (mem_Lg_Xs.1 hc)
  rw [Phi_Ex h.1] at this
  exact (oy_up (c := β 0) (h.2 1)).1 ⟨c, this⟩

lemma T_Phi (n : ℕ) : ∀ {β} (h : Ok β) (h' : Ok (tl^[n] β)),
    T^[n] (So (h.2 0) (smy_Phi h.1)) = So (h'.2 0) (smy_Phi h'.1) := by
  induction n with
  | zero => intro β h h'; rfl
  | succ n ih =>
    intro β h h'
    rw [Function.iterate_succ_apply]
    have : T (So (h.2 0) (smy_Phi h.1)) = So (h.tl.2 0) (smy_Phi h.tl.1) := by
      have e := Phi_Ex h.1
      have r : Row (Ex (β 0) (Phi (DZ.Ray.tl β))) := e ▸ h.2 0
      have s : Smy (Ex (β 0) (Phi (DZ.Ray.tl β))) := e ▸ smy_Phi h.1
      have k := T_So (h.tl.2 0) (smy_Phi h.tl.1) r s
      rw [← k]
      congr 1
      exact Subtype.ext (congrArg Os e)
    rw [this]; exact ih h.tl h'

/-- If type 0 comes again and again, the row is full. -/
lemma full_of_ty0 (h : Ok β) (hi : ∀ i, Ok (tl^[i] β)) (ht : ∃ᶠ n in atTop, Ty0 (Phi (tl^[n] β))) :
    Fu (Phi β) := by
  have := eq_Xs_of_tiles (Y := So (h.2 0) (smy_Phi h.1)) fun n => by
    obtain ⟨m, hm, t⟩ := (frequently_atTop.1 ht) n
    refine ⟨m, hm, one (directed_So _ _) ?_⟩
    rw [T_Phi m h (hi m)]
    have r := (hi m).2 0
    exact ⟨fun k => t.1 ((hasM_iff r (.inl rfl)).1 k), fun k => t.2.1 ((hasM_iff r (.inr (.inl rfl))).1 k),
      fun k => t.2.2 ((hasM_iff r (.inr (.inr rfl))).1 k)⟩
  intro w hw
  refine (mem_Lg_Os (h.2 0)).1 ?_
  change w ∈ Lg (So (h.2 0) (smy_Phi h.1)).1
  rw [this]; exact mem_Lg_Xs.2 hw

lemma mp_tl : MeasurePreserving (tl : R → R) fm fm :=
  ⟨Ct.measurable_tl', Measure.ext fun A hA => by
    rw [Measure.map_apply Ct.measurable_tl' hA]; exact fm_tl hA 1⟩

/-- Full with probability 0 or 1. -/
lemma full_zero_one : (∀ᵐ β ∂fm, ¬ Fu (Phi β)) ∨ ∀ᵐ β ∂fm, Fu (Phi β) := by
  have m : MeasurableSet {β | Fu (Phi β)} := measurable_Phi meas_Fu
  rcases fair_zero_one m (by filter_upwards [ae_Ok] with β h using full_tl h) with h | h
  · exact .inl (measure_eq_zero_iff_ae_notMem.1 h)
  · exact .inr ((prob_compl_eq_zero_iff m).2 h)

/-- If almost no row is full, type 0 has probability 0. -/
lemma ae_not_ty0 (h : ∀ᵐ β ∂fm, ¬ Fu (Phi β)) : ∀ᵐ β ∂fm, ¬ Ty0 (Phi β) := by
  have m : MeasurableSet {β | Ty0 (Phi β)} := measurable_Phi
    ((meas_Lk al).compl.inter ((meas_Lk th).compl.inter (meas_Lk la).compl))
  filter_upwards [mp_tl.conservative.ae_mem_imp_frequently_image_mem m.nullMeasurableSet, h, ae_Ok,
    ae_all_iff.2 (ae_iter ae_Ok)] with β a b c d t
  exact b (full_of_ty0 c d (a t))

/-- Exchanging the first letter preserves the fair law. -/
lemma fm_flip {A : Set R} (hA : MeasurableSet A) :
    fm ((fun β => Ray.cons (!β 0) (tl β)) ⁻¹' A) = fm A := by
  have := fm_twist (s := fun _ => true) measurable_const hA
  simp only [Bool.xor_true] at this; exact this

/-- What is used about almost every `β` in the last step. -/
def Gg (β : R) : Prop := Ok β ∧ (∀ c, Ok (Ray.cons c β)) ∧ (∀ c e, Ok (Ray.cons e (Ray.cons c β))) ∧
  ∀ c e, ¬ Ty0 (Phi (Ray.cons e (Ray.cons c β)))

/-- **The combinatorial half of Theorem 3(a).** -/
theorem full_of_closed (h : 2 / 5 < fm.real {β | Cl (Phi β)}) : ∀ᵐ β ∂fm, Fu (Phi β) := by
  rcases full_zero_one with h0 | h0
  swap
  · exact h0
  exfalso
  have n0 := ae_not_ty0 h0
  let A1 : Set R := {β | Lk al (Phi β) ∧ ¬ Lk la (Phi β)}
  let A2 : Set R := {β | Lk th (Phi β) ∧ ¬ Lk la (Phi β)}
  let A : Set R := {β | ¬ Lk la (Phi β)}
  let P : Set R := {β | Lk la (Phi β) ∧ ¬ Lk al (Phi β)}
  let Q : Set R := {β | Lk la (Phi β) ∧ Lk al (Phi β)}
  have mA : MeasurableSet A := measurable_Phi (meas_Lk la).compl
  have mA1 : MeasurableSet A1 := measurable_Phi ((meas_Lk al).inter (meas_Lk la).compl)
  have mA2 : MeasurableSet A2 := measurable_Phi ((meas_Lk th).inter (meas_Lk la).compl)
  have mP : MeasurableSet P := measurable_Phi ((meas_Lk la).inter (meas_Lk al).compl)
  have mQ : MeasurableSet Q := measurable_Phi ((meas_Lk la).inter (meas_Lk al))
  have ex {β : R} (h : Gd β) : Ex (β 0) (Phi (tl β)) = Phi β := (Phi_Ex h).symm
  -- closed rows
  have e1 : fm.real {β | Cl (Phi β)} = fm.real A := by
    have : fm {β | Cl (Phi β)} = fm (tl ⁻¹' A) := measure_congr (by
      filter_upwards [ae_Ok] with β hb
      have r := r_a (c := β 0) (hb.2 1) (smy_Phi hb.1.tl) (by
        rw [Function.iterate_one, ex hb.1]; exact hb.2 0) (by
        rw [Function.iterate_one, ex hb.1]; exact smy_Phi hb.1)
      rw [Function.iterate_one, ex hb.1] at r
      exact r)
    rw [measureReal_def, this, measureReal_def]
    exact congrArg _ (fm_tl mA 1)
  -- type P after type A
  have e2 : fm.real A ≤ fm.real P := by
    have : fm A ≤ fm (tl ⁻¹' P) := measure_mono_ae (by
      filter_upwards [ae_Ok, ae_iter n0 1] with β hb t a
      have ht := two_d (Y := So (hb.2 0) (smy_Phi hb.1)) fun k =>
        a ((hasM_iff (hb.2 0) (.inr (.inr rfl))).1 k)
      have := T_Phi 1 hb hb.tl
      rw [Function.iterate_one] at this
      rw [this] at ht
      have r := hb.tl.2 0
      have a1 : ¬ Lk al (Phi (tl β)) := fun k => ht.1 ((hasM_iff r (.inl rfl)).2 k)
      have a2 : ¬ Lk th (Phi (tl β)) := fun k => ht.2 ((hasM_iff r (.inr (.inl rfl))).2 k)
      exact ⟨by_contra fun k => t ⟨a1, a2, k⟩, a1⟩)
    have k : fm (tl ⁻¹' P) = fm P := fm_tl mP 1
    rw [k] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  -- the two types A1 and A2
  have e3 : fm.real A ≤ 2 * fm.real A1 := by
    have s : fm A ≤ fm (A1 ∪ A2) := measure_mono_ae (by
      filter_upwards [n0] with β t a
      by_contra k
      exact t ⟨fun q => k (.inl ⟨q, a⟩), fun q => k (.inr ⟨q, a⟩), a⟩)
    have q : fm A2 = fm A1 := by
      rw [← fm_flip mA1]
      refine measure_congr ?_
      have g : ∀ᵐ β ∂fm, Gd (Ray.cons (!β 0) (tl β)) := by
        filter_upwards [ae_Gd] with β hb N
        obtain ⟨n, hn, e⟩ := hb (N + 1)
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
        exact ⟨r + 1, by omega, e⟩
      filter_upwards [ae_Gd, g] with β hb hg
      have : Phi (Ray.cons (!β 0) (tl β)) = co (Phi β) := by
        rw [Phi_cons hg, Ex_not, ex hb]
      change β ∈ A2 ↔ Lk al (Phi (Ray.cons (!β 0) (tl β))) ∧ ¬ Lk la (Phi (Ray.cons (!β 0) (tl β)))
      rw [this, lk_co_al, lk_co_la]; rfl
    have := (ENNReal.toReal_mono (by finiteness) (s.trans (measure_union_le _ _)))
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), q] at this
    rw [two_mul]; exact this
  -- type T after type A1
  have e4 : fm.real A1 ≤ fm.real Q := by
    have : fm (tl ⁻¹' A1) ≤ fm Q := measure_mono_ae (by
      have key : ∀ᵐ β ∂fm, Lk al (Phi β) → ¬ Lk la (Phi β) → ∀ c, Lk la (Ex c (Phi β)) ∧
          Lk al (Ex c (Phi β)) := by
        have g : ∀ᵐ β ∂fm, Gg β := by
          have d1 : ∀ᵐ β ∂fm, ∀ c, Ok (Ray.cons c β) := ae_all_iff.2 fun c => ae_cons ae_Ok c
          have d2 : ∀ᵐ β ∂fm, ∀ c e, Ok (Ray.cons e (Ray.cons c β)) := ae_all_iff.2 fun c =>
            ae_all_iff.2 fun e => ae_cons (ae_cons ae_Ok e) c
          have d3 : ∀ᵐ β ∂fm, ∀ c e, ¬ Ty0 (Phi (Ray.cons e (Ray.cons c β))) :=
            ae_all_iff.2 fun c => ae_all_iff.2 fun e => ae_cons (ae_cons n0 e) c
          filter_upwards [ae_Ok, d1, d2, d3] with β a b c d using ⟨a, b, c, d⟩
        have g' : ∀ᵐ β ∂fm, ∀ i, Gg (Ray.cons i (tl β)) :=
          ae_iter (ae_all_iff.2 fun i => ae_cons g i) 1
        filter_upwards [g, g'] with β hb hg h1 h2 c
        have hc := hg (!β 0)
        have e : co (Phi β) = Phi (Ray.cons (!β 0) (tl β)) := by
          rw [Phi_cons hc.1.1, Ex_not, ex hb.1.1]
        have E1 {β : R} (h : Gg β) (c) : Ex c (Phi β) = Phi (Ray.cons c β) :=
          (Phi_cons (h.2.1 c).1).symm
        have E2 {β : R} (h : Gg β) (c e) : Ex e (Ex c (Phi β)) = Phi (Ray.cons e (Ray.cons c β)) := by
          rw [E1 h, Phi_cons (h.2.2.1 c e).1]
        have r {β : R} (h : Ok β) : Row (Phi β) ∧ Smy (Phi β) := ⟨h.2 0, smy_Phi h.1⟩
        have k := five_use (r hb.1).1 (r hb.1).2 (e ▸ (r hc.1).1) (e ▸ (r hc.1).2)
          (fun c => by rw [E1 hb]; exact r (hb.2.1 c)) (fun c => by rw [e, E1 hc]; exact r (hc.2.1 c))
          (fun c e => by rw [E2 hb]; exact r (hb.2.2.1 c e))
          (fun c e' => by rw [e, E2 hc]; exact r (hc.2.2.1 c e'))
          (fun c e => by rw [E2 hb]; exact hb.2.2.2 c e)
          (fun c e' => by rw [e, E2 hc]; exact hc.2.2.2 c e') h1 h2 c
        refine ⟨r_b (r hb.1).1 (r hb.1).2 ?_ ?_ (.inl h1), k⟩
        · rw [E1 hb]; exact (r (hb.2.1 c)).1
        · rw [E1 hb]; exact (r (hb.2.1 c)).2
      filter_upwards [ae_Ok, ae_iter key 1] with β hb k a
      have := k a.1 a.2 (β 0)
      rw [Function.iterate_one, ex hb.1] at this
      exact this)
    have k : fm (tl ⁻¹' A1) = fm A1 := fm_tl mA1 1
    rw [k] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  have dis : fm.real A + fm.real P + fm.real Q ≤ 1 := by
    have j1 : Disjoint A P := Set.disjoint_left.2 fun β a b => a b.1
    have j2 : Disjoint (A ∪ P) Q := Set.disjoint_left.2 fun β a b =>
      a.elim (fun a => a b.1) fun a => a.2 b.2
    rw [← measureReal_union j1 mP, ← measureReal_union j2 mQ]
    exact measureReal_le_one
  rw [e1] at h
  linarith

end Kol.Aer
