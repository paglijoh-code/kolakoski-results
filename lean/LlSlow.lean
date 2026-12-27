import LlEven
import LlMix

/-! balanced-hull, Proposition 4 (a fast locked cycle leaves), and limit-laws, Corollary 8. -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (cpl cpl_cpl MinSub Lg Lg_Yh Lg_mono)
open Kol.FS (Ms der dc_base Freq Per law_MX flip emb emb_iter neg)
open Kol.DZ.Ray (Law_MX)

variable {μ η : Measure (ℤ → Bool)} {F : Finset (Measure (ℤ → Bool))} {φ : ℝ} {p s e L : ℕ}

lemma count_hits (m : ℕ) : (seg 0 m).count true = FS.hits [true] 0 m := by
  rw [hits_letter]
  induction m with
  | zero => simp [seg_self]
  | succ m ih =>
    rw [seg_snoc (Nat.zero_le m),count_append,ih,Finset.range_add_one,Finset.filter_insert]
    cases k m <;> simp

/-- The letter sum of a long prefix. -/
lemma prefix_sum (hf : Freq [true] φ) {r : ℝ} (r0 : 0 < r) :
    ∃ K : ℕ, ∀ M ≥ K, |(P M : ℝ)-(1+φ)*M| ≤ r*M := by
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.1 hf r r0
  refine ⟨K+1,fun M hM => ?_⟩
  have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have a := (hK M (by omega)).le
  rw [Real.dist_eq,← count_hits,div_sub' M0.ne',abs_div,abs_of_pos M0,div_le_iff₀ M0] at a
  rw [FS.P_count M]; push_cast
  convert a using 2; ring

/-- One bound for all members of a cycle. -/
lemma one_bound {Q : ℕ → ℕ → Prop} (hp : 1 ≤ p) (mono : ∀ i N N', N ≤ N' → Q i N → Q i N')
    (mod : ∀ i N, Q (i % p) N → Q i N) (h : ∀ i, ∃ N, Q i N) : ∃ N, ∀ i, Q i N := by
  choose f hf using h
  exact ⟨∑ i ∈ Finset.range p, f i,fun i => mod _ _ (mono _ _ _
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.mod_lt i hp))) (hf _))⟩

/-- (4.1): long words of the exchanged members are no factors of K. -/
lemma apart_cycle (A : Ms FC.Yh) (hp : 1 ≤ p) (per : D^[p] A = A)
    (no : ∀ i, ¬ flip (D^[i] A).1 ⊆ FC.Yh) :
    ∃ L, ∀ i, ∀ v ∈ Lg (D^[i] A).1, L ≤ v.length → ¬ Tgt.IsFactor (DZ.cw v) := by
  refine one_bound hp (fun i N N' l h v hv k => h v hv (l.trans k)) (fun i N h => ?_)
    fun i => FS.apart (D^[i] A).2.2 (no i)
  rwa [Function.IsPeriodicPt.iterate_mod_apply per] at h

/-- The image of a long word of Y in K lies in the member above Y. -/
lemma climb {Y Z : Ms FC.Yh} (d : D Z = Y)
    (hL : ∀ v ∈ Lg Z.1, L ≤ v.length → ¬ Tgt.IsFactor (DZ.cw v)) (l : s+L ≤ e)
    (h : seg s e ∈ Lg Y.1) : seg (P s) (P e) ∈ Lg Z.1 := by
  have se : s ≤ e := by omega
  have d : DD '' Z.1 = Y.1 := congrArg Subtype.val d
  rw [← d] at h
  obtain ⟨c,hc⟩ := (Lg_DD (fun x hx => (dc_base BY).noTri x (Z.2.1 hx)) Z.2.2.inv).1 h
  have hc := Lg_infix (FS.E_in_Fr c _) hc
  rw [← E_seg se]
  suffices q : c = s.bodd from q ▸ hc
  by_contra q
  refine hL _ hc ?_ ?_
  · have := FS.le_length_E c (seg s e)
    rw [length_seg] at this; omega
  · have : DZ.cw (E c (seg s e)) = E s.bodd (seg s e) := by
      rw [DZ.cw,← E_not_map]; congr 1
      revert q; cases c <;> cases s.bodd <;> simp
    rw [this,E_seg se]; exact FS.factor_seg _ _ (P_mono se)

/-- Going up the cycle. -/
lemma up_step (A : Ms FC.Yh) (hp : 1 ≤ p) (per : D^[p] A = A) (n : ℕ) :
    D (D^[(p-1)*(n+1)] A) = D^[(p-1)*n] A := by
  rw [← Function.iterate_succ_apply' D,show ((p-1)*(n+1)).succ = (p-1)*n+p by
    rw [Nat.mul_succ]; omega,Function.iterate_add_apply,per]

/-- A cycle whose members have one law each: the laws are the derivatives of one of them. -/
lemma one_each (A : Ms FC.Yh) (hp : 1 ≤ p) (per : D^[p] A = A)
    (lock : ∀ i, flip (D^[i] A).1 ≠ (D^[i] A).1) (i : ℕ) :
    ∃! ν, ν ∈ DZ.Law (D^[i] A).1 := by
  obtain ⟨c,C,val⟩ := cyc_of A hp per
  have o := C.one (fun ⟨j,s⟩ => absurd ((sym_flip _).1 (by rwa [val] at s)) (lock _)) (p*i-i)
  rwa [val,back_iter hp per] at o

lemma law_iter (A : Ms FC.Yh) (hη : η ∈ DZ.Law A.1) (i : ℕ) :
    Palm^[i] η ∈ DZ.Law (D^[i] A).1 := by
  have mη : η ∈ MX := law_MX OM.Yh_sub_Xs ⟨hη.1,hη.2.1,
    measure_mono_null (compl_subset_compl.2 A.2.1) hη.2.2⟩
  have m := MX.iterate_palm mη i
  exact ⟨m.1,m.2.1,palm_carried_iter mη A hη.2.2 i⟩

lemma law_period (A : Ms FC.Yh) (per : D^[p] A = A) (hη : η ∈ DZ.Law A.1)
    (one : ∃! ν, ν ∈ DZ.Law A.1) : Palm^[p] η = η := by
  have := law_iter A hη p
  rw [per] at this
  exact one.unique this hη

lemma mb_ge (A : Ms FC.Yh) (hη : η ∈ DZ.Law A.1) : 1 ≤ mb η := by
  have := (mb_bounds (Law_MX (Y := emb A) hη)).1
  linarith

/-- **balanced-hull, Proposition 4**, first claim: if no exchanged member lies in X_K, the mean
letters of a cycle without free step multiply to at most b^p. -/
theorem slow (hf : Freq [true] φ) (A : Ms FC.Yh) (hp : 1 ≤ p) (per : D^[p] A = A)
    (lock : ∀ i, flip (D^[i] A).1 ≠ (D^[i] A).1) (hη : η ∈ DZ.Law A.1)
    (no : ∀ i, ¬ flip (D^[i] A).1 ⊆ FC.Yh) :
    ∏ i ∈ Finset.range p, mb (Palm^[i] η) ≤ (1+φ)^p := by
  have one := one_each A hp per lock
  have pη := law_period A per hη (one 0)
  have pg (i : ℕ) : mb (Palm^[i+p] η) = mb (Palm^[i] η) := by
    rw [Function.iterate_add_apply,pη]
  obtain ⟨L,hL⟩ := apart_cycle A hp per no
  obtain ⟨w,hw,l⟩ := FS.some_word A.2.2.ne (L+3)
  obtain ⟨s,hs⟩ := Lg_Yh (Lg_mono A.2.1 hw)
  rw [l] at hs
  set e := s+(L+3)
  have stay (n : ℕ) : P^[n] s+L+3+n ≤ P^[n] e ∧
      seg (P^[n] s) (P^[n] e) ∈ Lg (D^[(p-1)*n] A).1 := by
    induction n with
    | zero => exact ⟨by change s+L+3+0 ≤ s+(L+3); omega,by rw [mul_zero]; exact hs ▸ hw⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      refine ⟨?_,climb (up_step A hp per n) (hL _) (by omega) ih.2⟩
      have sm := DZ.mem_Lg_Xs.1 (Lg_mono ((D^[(p-1)*n] A).2.1.trans OM.Yh_sub_Xs) ih.2)
      have t := DZ.two_mem sm (by rw [length_seg]; omega)
      have q := P_eq_add (show P^[n] s ≤ P^[n] e by omega)
      rw [valsum_eq,length_seg] at q
      omega
  have se (n : ℕ) : P^[n] s ≤ P^[n] e := by have := (stay n).1; omega
  have next (n : ℕ) : (P^[n+1] e : ℝ)-P^[n+1] s = valsum (seg (P^[n] s) (P^[n] e)) := by
    simp only [Function.iterate_succ_apply']
    rw [P_eq_add (se n)]; push_cast; ring
  rw [← prod_back (g := fun i => mb (Palm^[i] η)) hp pg]
  refine race (x := fun n => (P^[n] e : ℝ)-P^[n] s) (y := fun n => (P^[n] e : ℝ)) hp
    (fun i => ?_) (fun i => mb_ge _ (law_iter A hη _)) ?_ (fun k => ?_) (fun k => ?_)
    (fun r r0 => ?_) fun r r0 => ?_
  · rw [Nat.mul_add,Function.iterate_add_apply,Nat.mul_comm (p-1) p,Function.iterate_mul Palm p,
      Function.iterate_fixed pη]
  · have := ge_of_tendsto' hf (b := 0) fun M => by positivity
    linarith
  · have : (P^[k] s : ℝ) < P^[k] e := by exact_mod_cast (by have := (stay k).1; omega)
    linarith
  · have : (0 : ℝ) ≤ P^[k] s := Nat.cast_nonneg _
    linarith
  · obtain ⟨N,hN⟩ := one_bound (Q := fun i N => ∀ w ∈ Lg (D^[i] A).1, N ≤ w.length →
        |(valsum w : ℝ)-mb (Palm^[i] η)*w.length| ≤ r*w.length) hp
      (fun i N N' l h v hv k => h v hv (l.trans k))
      (fun i N h => by
        rwa [Function.IsPeriodicPt.iterate_mod_apply per,
          Function.IsPeriodicPt.iterate_mod_apply pη] at h)
      fun i => even_mean (Y := emb (D^[i] A))
        (fun ν hν => congrArg mb ((one i).unique hν (law_iter A hη i))) r0
    refine ⟨N,fun k hk => ?_⟩
    have a := hN _ _ (stay k).2 (by rw [length_seg]; have := (stay k).1; omega)
    rw [length_seg,Nat.cast_sub (se k)] at a
    change (mb (Palm^[(p-1)*k] η)-r)*((P^[k] e : ℝ)-P^[k] s) ≤ (P^[k+1] e : ℝ)-P^[k+1] s
    rw [next]
    linarith [(abs_le.1 a).1]
  · obtain ⟨K,hK⟩ := prefix_sum hf r0
    refine ⟨K,fun k hk => ?_⟩
    have a := hK (P^[k] e) (by have := (stay k).1; omega)
    change (P^[k+1] e : ℝ) ≤ (1+φ+r)*P^[k] e
    rw [Function.iterate_succ_apply']
    linarith [(abs_le.1 a).2]

/-- An exchanged member in X_K next to a locked cycle does not return, and there are infinitely many
minimal subsystems. -/
lemma leaves (B : Ms FC.Yh) (hB : Per (dc_base BY) B) (lock : flip B.1 ≠ B.1)
    (s : flip B.1 ⊆ FC.Yh) : ¬ Per (dc_base BY) (neg B s) ∧ Infinite (Ms FC.Yh) := by
  have a : ¬ Per (dc_base BY) (neg B s) := fun q => lock (FS.per_neg _ B s hB q)
  refine ⟨a,not_finite_iff_infinite.1 fun fin => a ?_⟩
  have : Finite (Ms BY.Z) := fin
  exact FS.per_of_finite BY _

lemma per_iter (A : Ms FC.Yh) (per : D^[p] A = A) (j : ℕ) : D^[p] (D^[j] A) = D^[j] A := by
  rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply,per]

/-- **balanced-hull, Proposition 4.** -/
theorem proposition_four (hf : Freq [true] φ) (A : Ms FC.Yh) (hp : 1 ≤ p) (per : D^[p] A = A)
    (lock : ∀ i, flip (D^[i] A).1 ≠ (D^[i] A).1) (hη : η ∈ DZ.Law A.1)
    (fast : (1+φ)^p < ∏ i ∈ Finset.range p, mb (Palm^[i] η)) :
    (∃ i, ∃ s : flip (D^[i] A).1 ⊆ FC.Yh, ¬ Per (dc_base BY) (neg (D^[i] A) s)) ∧
      Infinite (Ms FC.Yh) := by
  obtain ⟨i,s⟩ : ∃ i, flip (D^[i] A).1 ⊆ FC.Yh := by
    by_contra! no
    exact absurd (slow hf A hp per lock hη no) (not_le.2 fast)
  have := leaves _ ⟨p,hp,per_iter A per i⟩ (lock i) s
  exact ⟨⟨i,s,this.1⟩,this.2⟩

/-- The mean letters of a cycle without free step multiply to an algebraic integer. -/
theorem integral_cycle (A : Ms FC.Yh) (hp : 1 ≤ p) (per : D^[p] A = A)
    (lock : ∀ i, flip (D^[i] A).1 ≠ (D^[i] A).1) (hη : η ∈ DZ.Law A.1) (pη : Palm^[p] η = η) :
    IsIntegral ℤ (∏ i ∈ Finset.range p, mb (Palm^[i] η)) := by
  obtain ⟨c,C,val⟩ := cyc_of A hp per
  rw [← prod_back (g := fun i => mb (Palm^[i] η)) hp fun i => by
    rw [Function.iterate_add_apply,pη]]
  refine cycle_integral (ζ := fun i => Palm^[(p-1)*i] η) C.min
    (fun i s => lock _ ((sym_flip _).1 (by rwa [val] at s)))
    (fun i => by rw [val]; exact law_iter A hη _) (fun i => ?_) ?_
  · rw [← Function.iterate_succ_apply' Palm,show ((p-1)*(i+1)).succ = (p-1)*i+p by
      rw [Nat.mul_succ]; omega,Function.iterate_add_apply,pη]
  · rw [Nat.mul_comm (p-1) p,Function.iterate_mul,Function.iterate_fixed pη]; simp

/-- **Corollary 8**, for a member of positive mass. -/
theorem corollary_eight (hf : Freq [true] φ) (ni : ¬ IsIntegral ℤ (1+φ)) (hμ : μ ∈ PL)
    (A : Ms FC.Yh) (hp : 1 ≤ p) (per : D^[p] A = A)
    (lock : ∀ i, flip (D^[i] A).1 ≠ (D^[i] A).1) (pos : μ A.1 ≠ 0) :
    (¬ ∃ F, Comps μ F) ∧
    (∃ η, (∀ i, ∀ ν, ν ∈ DZ.Law (D^[i] A).1 ↔ ν = Palm^[i] η) ∧ Palm^[p] η = η ∧
      (1+φ)^p < ∏ i ∈ Finset.range p, mb (Palm^[i] η)) ∧
    (∃ i, ∃ s : flip (D^[i] A).1 ⊆ FC.Yh, ¬ Per (dc_base BY) (neg (D^[i] A) s)) ∧
    Infinite (Ms FC.Yh) := by
  have one := one_each A hp per lock
  obtain ⟨η,hη,u⟩ := one 0
  have pη := law_period A per hη (one 0)
  have int := integral_cycle A hp per lock hη pη
  have ne : ∏ i ∈ Finset.range p, mb (Palm^[i] η) ≠ (1+φ)^p := fun q =>
    ni (IsIntegral.of_pow hp (q ▸ int))
  have L := PL_law hμ
  have M := law_MX OM.Yh_sub_Xs L
  have := M.1
  have mA := A.2.2.closed.measurableSet
  have iA : FG.Inv A.1 := FG.Inv.mk' mA fun x => A.2.2.inv x
  have fast : (1+φ)^p < ∏ i ∈ Finset.range p, mb (Palm^[i] η) := by
    refine lt_of_le_of_ne ?_ ne.symm
    obtain ⟨x,hx,a,b,c⟩ : ∃ x, cK μ x A.1 ≠ 0 ∧ Ergodic (zsh 1) (cK μ x) ∧ cK μ x ∈ MX ∧
        ∀ p : ℕ, Palm^[p] (cK μ x) = cK μ x →
          (1+φ)^p ≤ ∏ i ∈ Finset.range p, mb (Palm^[i] (cK μ x)) := by
      by_contra! no
      refine pos ?_
      have z : ∀ᵐ x ∂μ, cK μ x A.1 = 0 := by
        filter_upwards [seven_b hf hμ,cK_ergodic M,cK_mem M] with x a b c
        by_contra q
        obtain ⟨n,h1,h2⟩ := no x q b c
        exact absurd (a n h1) (not_le.2 h2)
      rw [← bind_cK (μ := μ),Measure.bind_apply mA (cK μ).measurable.aemeasurable]
      exact (lintegral_eq_zero_iff ((cK μ).measurable_coe mA)).2 z
    have h : cK μ x = η := u _ ⟨b.1,b.2.1,(erg_or a iA).resolve_left hx⟩
    rw [h] at c
    exact c p pη
  refine ⟨fun ⟨F,c⟩ => ?_,⟨η,fun i ν => ⟨fun h => (one i).unique h (law_iter A hη i),
    fun h => h ▸ law_iter A hη i⟩,pη,fast⟩,proposition_four hf A hp per lock hη fast⟩
  obtain ⟨ξ,hξ,on⟩ := component c A pos
  have m := (c.1 ξ hξ).1
  have h : ξ = η := u _ ⟨m.1,m.2.1,on⟩
  exact ne (h ▸ seven_a hf (Or.inl hμ) c hξ (h ▸ pη))

end Kol.Ll
#print axioms Kol.Ll.proposition_four
#print axioms Kol.Ll.corollary_eight
