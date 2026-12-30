import EvRow
import AerEnt

/-!
# structure/even-spreading, Theorem 3(b): even spreading gives every smooth word

Under (E) every averaged limit law of the colours and the flips is the law of independent fair bits.
Its conditional entropy is 1, which is more than the 2/5 that the theorem of
measures/almost-every-row asks for. So almost every sequence Φ(β) contains every smooth word.
-/

namespace Kol.Ev
open Fx Finset Filter Topology MeasureTheory
open Kol.Aer (av av_shift ta Uw IsAvg Jn Vn' Vn_real Jn_real tendsto_clopen Fd Hrest T1 meas_T1)
open DZ.Ray (R tl Agr fm Cy)
open scoped Kol.Ca

/-- The box of all pairs with given first k colours and flips. -/
def Bo {k : ℕ} (b q : St k) : Set (R×R) := {x | rs k x.1 = b ∧ rs k x.2 = q}

lemma Bo_eq {k : ℕ} (b q : St k) : Bo b q = Cy k (ex b) ×ˢ Cy k (ex q) := by
  ext x
  show rs k x.1 = b ∧ rs k x.2 = q ↔ Agr k x.1 (ex b) ∧ Agr k x.2 (ex q)
  rw [← rs_agr,← rs_agr,rs_ex,rs_ex]
lemma Bo_fd {k : ℕ} (b q : St k) : Fd k (Bo b q) := fun x y h1 h2 => by
  show rs k x.1 = b ∧ rs k x.2 = q ↔ rs k y.1 = b ∧ rs k y.2 = q
  rw [rs_agr.2 h1,rs_agr.2 h2]
lemma Bo_meas {k : ℕ} (b q : St k) : MeasurableSet (Bo b q) := by
  rw [Bo_eq]; exact (meas_cy _ _).prod (meas_cy _ _)

lemma fair_box {k : ℕ} (b q : St k) : (fm.prod fm).real (Bo b q) = (1/2)^(2*k) := by
  have c : ∀ v, fm.real (Cy k v) = (1/2)^k := fun v => by
    rw [measureReal_def,DZ.Ray.fm_Cy,ENNReal.toReal_ofReal (by positivity)]
  rw [Bo_eq,measureReal_prod_prod,c,c,← pow_add,two_mul]

/-- Two laws of pairs that agree on the boxes are equal. -/
lemma ext_box {μ ν : Measure (R×R)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k (b q : St k), μ.real (Bo b q) = ν.real (Bo b q)) : μ = ν := by
  classical
  refine Aer.ext_fd fun k D hD => ?_
  let s : Finset (St k×St k) := univ.filter fun x => (ex x.1,ex x.2) ∈ D
  have e : D = ⋃ x ∈ s, Bo x.1 x.2 := by
    ext y
    simp only [s,mem_filter,mem_univ,true_and,Set.mem_iUnion]
    have key : ∀ b q : St k, y ∈ Bo b q → (y ∈ D ↔ (ex b,ex q) ∈ D) := fun b q hy =>
      hD _ _ (rs_agr.1 (by rw [hy.1,rs_ex])) (rs_agr.1 (by rw [hy.2,rs_ex]))
    exact ⟨fun hy => ⟨(rs k y.1,rs k y.2),(key _ _ ⟨rfl,rfl⟩).1 hy,rfl,rfl⟩,
      fun ⟨x,hx,hy⟩ => (key _ _ hy).2 hx⟩
  have d : Set.PairwiseDisjoint (↑s) fun x : St k×St k => Bo x.1 x.2 := fun x _ y _ hxy =>
    Set.disjoint_left.2 fun z hz hz' => hxy (Prod.ext (hz.1.symm.trans hz'.1) (hz.2.symm.trans hz'.2))
  rw [e,measureReal_biUnion_finset d fun x _ => Bo_meas _ _,
    measureReal_biUnion_finset d fun x _ => Bo_meas _ _]
  exact sum_congr rfl fun x _ => h k x.1 x.2

lemma Uw_row (n i : ℕ) (β : R) : (Uw (n-1-i) (tl^[i+1] β)) =
    W false ((ρ n β).reverse.take (n-1-i)) := by
  rw [Aer.Uw_eq]
  congr 1
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  have hj : j < n-1-i := by simpa using h1
  simp only [DZ.Ray.pre,List.getElem_take,List.getElem_reverse,List.getElem_ofFn,List.length_ofFn,
    DZ.Ray.tl_iter_apply]
  congr 1; omega

/-- The law of the first k colours and flips at depth n. -/
lemma Jn_box {k n : ℕ} (hn : k ≤ n) (b q : St k) :
    (Jn n : Measure (R×R)).real (Bo b q) = Sr.pr n (RowEv k b q) := by
  classical
  have r : Sr.pr n (RowEv k b q) = Sr.pr n fun v => RowEv k b q v.reverse := by
    rw [pr_mn,pr_mn]
    exact (mn_rev n fun v => if RowEv k b q v then 1 else 0).symm
  rw [Jn_real _ (Bo_meas b q),r,pr_fm]
  congr 1
  ext β
  show rs k β = b ∧ rs k (ta n β) = q ↔ RowEv k b q (ρ n β).reverse
  have len : (ρ n β).reverse.length = n := by rw [List.length_reverse,DZ.Ray.length_pre]
  unfold RowEv
  rw [len,List.reverse_reverse]
  refine and_congr ⟨fun h i => ?_,fun h => funext fun i => ?_⟩ ⟨fun h i => ?_,fun h => funext fun i => ?_⟩
  · rw [← h,List.getD_eq_getElem _ _ (by rw [DZ.Ray.length_pre]; omega)]
    simp [DZ.Ray.pre,rs]
  · rw [← h,List.getD_eq_getElem _ _ (by rw [DZ.Ray.length_pre]; omega)]
    simp [DZ.Ray.pre,rs]
  · rw [← h,← Uw_row]
    show _ = ta n β i
    rw [Aer.ta_eq,ite_eq_left (by omega)]
  · rw [← h,← Uw_row]
    show ta n β i = _
    rw [Aer.ta_eq,ite_eq_left (by omega)]

/-- Under (E) the only averaged limit law is the law of independent fair bits. -/
theorem avg_fair (h : EvenSpread) {Λ : ProbabilityMeasure (R×R)} (hl : IsAvg Λ) :
    (Λ : Measure (R×R)) = fm.prod fm := by
  obtain ⟨φ,h1,h2⟩ := hl
  refine ext_box fun k b q => ?_
  rw [fair_box]
  have a := tendsto_clopen h2 (Bo_fd b q).clopen
  refine tendsto_nhds_unique a ?_
  have t : Tendsto (av fun n => (Jn n : Measure (R×R)).real (Bo b q)) atTop (𝓝 ((1/2)^(2*k))) := by
    rw [← av_shifts (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) k]
    have := (av_shifts (fun n => Sr.pr_nonneg n _) (fun n => Sr.pr_le_one n _) k).2
      (theorem_three_a h k b q)
    refine this.congr fun N => ?_
    unfold av
    simp only [Jn_box (Nat.le_add_left k _)]
  exact (t.comp h1.tendsto_atTop).congr fun j => (Vn_real _ _).symm

/-- The entropy of the first flip given everything else is 1 for independent fair bits. -/
theorem Hrest_fair : Hrest (fm.prod fm) = 1 := by
  have mp : MeasurePreserving (fun x : R×R => (x.1,sK x.2)) (fm.prod fm) (fm.prod fm) :=
    (MeasurePreserving.id fm).prod (Au_mp (GG_le (by
      exact mul_mem (mul_mem (eg_GG _) (inv_mem (eg_GG _))) (eg_GG _))))
  have flip : ∀ x : R, sK x 0 = !x 0 ∧ tl (sK x) = tl x := fun x => by
    obtain ⟨c,y,rfl⟩ : ∃ c y, x = DZ.Ray.cons c y := ⟨x 0,tl x,by funext k; cases k <;> rfl⟩
    rw [s_app]; exact ⟨rfl,rfl⟩
  have half : ∀ s, MeasurableSet[Aer.Sr] s →
      (fm.prod fm).real (s ∩ T1) = 1/2*(fm.prod fm).real s := fun s hs => by
    have ms := Aer.Sr_le s hs
    obtain ⟨B,_,rfl⟩ := hs
    have e : (fun x : R×R => (x.1,sK x.2)) ⁻¹' (Aer.rest ⁻¹' B ∩ T1) = Aer.rest ⁻¹' B \ T1 := by
      ext x
      show (x.1,tl (sK x.2)) ∈ B ∧ sK x.2 0 = true ↔ (x.1,tl x.2) ∈ B ∧ ¬x.2 0 = true
      rw [(flip x.2).1,(flip x.2).2]
      cases x.2 0 <;> simp
    have a := congrArg ENNReal.toReal (mp.measure_preimage (ms.inter meas_T1).nullMeasurableSet)
    rw [e] at a
    have b : (fm.prod fm).real (Aer.rest ⁻¹' B ∩ T1)+(fm.prod fm).real (Aer.rest ⁻¹' B \ T1) =
        (fm.prod fm).real (Aer.rest ⁻¹' B) := measureReal_inter_add_sdiff meas_T1
    change (fm.prod fm).real _ = (fm.prod fm).real _ at a
    linarith
  have ce : (fun _ => (1/2:ℝ)) =ᵐ[fm.prod fm]
      (fm.prod fm)[T1.indicator (fun _ => (1:ℝ)) | Aer.Sr] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq Aer.Sr_le ((integrable_const 1).indicator meas_T1)
      (fun s _ _ => integrableOn_const) (fun s hs _ => ?_) aestronglyMeasurable_const
    rw [setIntegral_const,integral_indicator meas_T1,Measure.restrict_restrict meas_T1,
      setIntegral_const,Set.inter_comm,half s hs,smul_eq_mul,smul_eq_mul]
    ring
  unfold Hrest Aer.Hb
  have : ∫ x, Real.binEntropy (((fm.prod fm)[T1.indicator (fun _ => (1:ℝ)) | Aer.Sr]) x) ∂(fm.prod fm) =
      ∫ _, Real.log 2 ∂(fm.prod fm) := by
    refine integral_congr_ae ?_
    filter_upwards [ce] with x hx
    rw [← hx,one_div,Real.binEntropy_two_inv]
  rw [this,integral_const,probReal_univ,one_smul,div_self (Real.log_pos one_lt_two).ne']

/-- **Theorem 3(b).** Under (E) the row Φ(β) contains every smooth word, for almost every β. -/
theorem theorem_three_b (h : EvenSpread) : ∀ᵐ β ∂fm, Aer.Fu (Aer.Phi β) := by
  obtain ⟨Λ,φ,h1,h2⟩ := CompactSpace.tendsto_subseq Vn'
  have hl : IsAvg Λ := ⟨φ,h1,h2⟩
  refine Aer.three_a (Or.inr hl) ?_
  rw [avg_fair h hl,Hrest_fair]; norm_num

/-- **Theorem 3(b), second part.** Under (E) any two smooth words occur in this order in some smooth
word. -/
theorem theorem_three_c (h : EvenSpread) {u w : List Bool} (hu : DB.Smooth u) (hw : DB.Smooth w) :
    ∃ a b c, DB.Smooth (a++u++b++w++c) := Aer.three_c (theorem_three_b h) hu hw

end Kol.Ev
#print axioms Kol.Ev.theorem_three_b
#print axioms Kol.Ev.theorem_three_c
