import LlBack

/-! limit-laws, Lemma 3.1: a locked cycle that carries mass of a row average has a complement which
carries mass and is not periodic. Also the remark of Section 1.1. -/
namespace Kol.Ll
open List Set MeasureTheory Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (cpl Dz_cpl MinSub cpl_cpl)
open Kol.FS (Ms der dc_base Freq Per law_MX flip emb emb_iter neg per_neg)

variable {μ : Measure (ℤ → Bool)} {φ : ℝ} {p : ℕ}

/-- Two different minimal subsystems with one derivative are not both periodic. -/
theorem not_both (A B : Ms FC.Yh) (ne : A ≠ B) (e : D A = D B) :
    ¬ (Per (dc_base BY) A ∧ Per (dc_base BY) B) := by
  rintro ⟨⟨m,m0,hm⟩,n,n0,hn⟩
  have a : D^[m*n] A = A := hm.mul_const n
  have b : D^[m*n] B = B := hn.const_mul m
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos m0 n0).ne'
  rw [hk,Function.iterate_succ_apply] at a b
  rw [e,b] at a
  exact ne a.symm

/-- A point has its derivative in D Y only if it lies in Y or in CY. -/
lemma twin {Y : Set (ℤ → Bool)} (sub : Y ⊆ Xs) (iY : ∀ x, zsh 1 x ∈ Y ↔ x ∈ Y) {x : ℤ → Bool}
    (hx : x ∈ Xs) (hB : x ∈ Bs) (h : Dz x ∈ DD '' Y) : x ∈ Y ∨ x ∈ flip Y := by
  obtain ⟨y,hy,e⟩ := h
  have hy' : hd y ∈ Y := (OM.inv_all iY _ _).2 hy
  have q : hd y ∈ Q (hd y 0) := ⟨sub hy',isRS_hd (noTri_of_mem_Xs (sub hy)),rfl⟩
  have r : x ∈ Q (x 0) := ⟨hx,mem_Bs_iff.1 hB,rfl⟩
  have e : Dz (hd y) = Dz x := e
  by_cases c : x 0 = hd y 0
  · left
    rw [c] at r
    rwa [← lift_unique q r e]
  · right
    have c' : (!x 0) = hd y 0 := by
      cases h1 : x 0 <;> cases h2 : hd y 0 <;> simp_all
    have r' := cpl_mem_Q r
    rw [c'] at r'
    change cpl x ∈ Y
    rwa [← lift_unique q r' (by rw [e,Dz_cpl])]

lemma real_zero_congr {S T N : Set (ℤ → Bool)} [IsFiniteMeasure μ] (h0 : μ N = 0)
    (h : ∀ x ∉ N, x ∈ S ↔ x ∈ T) : μ.real S = μ.real T := by
  refine measureReal_congr ?_
  filter_upwards [show ∀ᵐ x ∂μ, x ∉ N by rw [ae_iff]; simpa using h0] with x hx
  exact h x hx

/-- One step of (3.1), when CY' has no mass. -/
lemma step_real (h : Freq [true] φ) (hμ : μ ∈ RA) (Y : Ms FC.Yh) (z : μ (flip Y.1) = 0)
    {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    μ.real (Bs ∩ Dz ⁻¹' S ∩ Y.1) = μ.real (S ∩ (D Y).1)/(1+φ) := by
  have L := RA_law hμ
  have M := law_MX OM.Yh_sub_Xs L
  have := L.1
  have mD : MeasurableSet (D Y).1 := (D Y).2.2.closed.measurableSet
  rw [← RA_freq h hμ,measureReal_def (BD.A μ),A_cyl (hS.inter mD),← measureReal_def]
  refine real_zero_congr (N := Xsᶜ ∪ flip Y.1) (measure_union_null M.2.2 z) fun x hx => ?_
  have hX : x ∈ Xs := by by_contra c; exact hx (.inl c)
  have hf : x ∉ flip Y.1 := fun c => hx (.inr c)
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,b,x,c,DD_of_isRS (mem_Bs_iff.1 a)⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b⟩,(twin (Y.2.1.trans OM.Yh_sub_Xs) Y.2.2.inv hX a c).resolve_right hf⟩

lemma cnd_real {A : Set (ℤ → Bool)} (hA : MeasurableSet A) (S : Set (ℤ → Bool)) :
    (cnd μ A).real S = (μ.real A)⁻¹*μ.real (S ∩ A) := by
  rw [measureReal_def,cnd_apply hA,ENNReal.toReal_mul,ENNReal.toReal_inv]; rfl

lemma flip_sub (hμ : μ ∈ DZ.Law FC.Yh) (Y : Ms FC.Yh) (z : μ (flip Y.1) ≠ 0) :
    flip Y.1 ⊆ FC.Yh := by
  have m : MinSub (flip Y.1) := Y.2.2.cpl
  have ne : (flip Y.1 ∩ FC.Yh).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    exact z (measure_mono_null (show flip Y.1 ⊆ FC.Yhᶜ from fun x hx hy =>
      (eq_empty_iff_forall_notMem.1 e) x ⟨hx,hy⟩) hμ.2.2)
  have := m.min _ inter_subset_left ne (m.closed.inter OM.isClosed_Yh)
    fun x => and_congr (m.inv x) (BY.inv x)
  exact this ▸ inter_subset_right

/-- **Lemma 3.1.** -/
theorem lemma_3_1 (h : Freq [true] φ) (hi : ¬ IsIntegral ℤ (1+φ)) (hμ : μ ∈ RA) (A : Ms FC.Yh)
    (hp : 1 ≤ p) (per : D^[p] A = A) (lock : ∀ i, flip (D^[i] A).1 ≠ (D^[i] A).1)
    (pos : μ A.1 ≠ 0) : ∃ l, ∃ s : flip (D^[l] A).1 ⊆ FC.Yh,
      μ (flip (D^[l] A).1) ≠ 0 ∧ ¬ Per (dc_base BY) (neg (D^[l] A) s) := by
  by_contra no
  have L := RA_law hμ
  have M := law_MX OM.Yh_sub_Xs L
  have := L.1
  have z (l : ℕ) : μ (flip (D^[l] A).1) = 0 := by
    by_contra q
    refine no ⟨l,flip_sub L _ q,q,fun r => lock l (per_neg (dc_base BY) _ (flip_sub L _ q) ?_ r)⟩
    exact Per.iter (h := dc_base BY) ⟨p,hp,per⟩ l
  have b0 : 0 < 1+φ := by linarith [freq_nonneg h]
  have hZ : T^[p] (emb A) = emb A := by rw [emb_iter]; exact congrArg emb per
  let c := cyc (emb A) p hp hZ
  let B (i : ℕ) : Ms FC.Yh := D^[(p-1)*i] A
  have val (i : ℕ) : c.1 i = emb (B i) := emb_iter A _
  have dB (i : ℕ) : D (B (i+1)) = B i := by
    have e := c.2 i
    rw [val,val] at e
    exact Subtype.ext (congrArg (fun t : Sh BX => t.1) e)
  have mB (i : ℕ) : MeasurableSet (B i).1 := (B i).2.2.closed.measurableSet
  have s1 (i : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
      μ.real (Bs ∩ Dz ⁻¹' S ∩ (B (i+1)).1) = μ.real (S ∩ (B i).1)/(1+φ) := by
    rw [step_real h hμ _ (z _) hS,dB]
  have s2 (i : ℕ) : μ.real (Bs ∩ (B (i+1)).1) = μ.real (B i).1/(1+φ) := by
    simpa using s1 i MeasurableSet.univ
  have ps (i : ℕ) : 0 < μ.real (B i).1 := by
    induction i with
    | zero => exact ENNReal.toReal_pos (by simpa [B] using pos) (measure_ne_top _ _)
    | succ i ih =>
      exact (div_pos ih b0).trans_le ((s2 i).symm.trans_le (measureReal_mono inter_subset_right))
  let ζ (i : ℕ) := cnd μ (B i).1
  have mz (i : ℕ) : ζ i ∈ MX := cnd_mem M (inv_mem (B i)) fun e => (ps i).ne' (by
    rw [measureReal_def,e]; rfl)
  have lz (i : ℕ) : ζ i ∈ DZ.Law (c.1 i).1 := by
    rw [val]; exact ⟨(mz i).1,(mz i).2.1,cnd_compl (mB i)⟩
  have bs (i : ℕ) : (ζ (i+1)).real Bs = μ.real (B i).1/(1+φ)/μ.real (B (i+1)).1 := by
    rw [cnd_real (mB _),s2]; ring
  have st (i : ℕ) : Palm (ζ (i+1)) = ζ i := by
    have := (mz i).1
    have := (mz (i+1)).1
    have := (MX.palm_mem (mz (i+1))).1
    refine Measure.ext fun S hS => ?_
    rw [← measureReal_eq_measureReal_iff,Palm_real _ hS,bs,cnd_real (mB _),cnd_real (mB _),s1 i hS]
    have a := (ps i).ne'
    have b := (ps (i+1)).ne'
    field_simp
  have pz : ζ p = ζ 0 := by
    have e := cyc_add hp hZ 0
    rw [zero_add] at e
    have e' : (B p).1 = (B 0).1 :=
      congrArg (fun t : Sh BX => t.1) ((val p).symm.trans (e.trans (val 0)))
    change cnd μ (B p).1 = cnd μ (B 0).1
    rw [e']
  have mz' (i : ℕ) : mb (ζ i) = (1+φ)*(μ.real (B (i+1)).1/μ.real (B i).1) := by
    have e := Bs_real (mz (i+1))
    rw [st,bs] at e
    rw [← inv_inv (mb (ζ i)),← e]
    have a := (ps i).ne'
    have b := (ps (i+1)).ne'
    field_simp
  have tele (n : ℕ) : ∏ i ∈ Finset.range n, (μ.real (B (i+1)).1/μ.real (B i).1) =
      μ.real (B n).1/μ.real (B 0).1 := by
    induction n with
    | zero => rw [Finset.prod_range_zero,div_self (ps 0).ne']
    | succ n ih =>
      rw [Finset.prod_range_succ,ih]
      have a := (ps n).ne'
      have b := (ps 0).ne'
      field_simp
  have pr : ∏ i ∈ Finset.range p, mb (ζ i) = (1+φ)^p := by
    rw [Finset.prod_congr rfl fun i _ => mz' i,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_range,tele]
    have e := cyc_add hp hZ 0
    rw [zero_add] at e
    have e' : (B p).1 = (B 0).1 :=
      congrArg (fun t : Sh BX => t.1) ((val p).symm.trans (e.trans (val 0)))
    rw [e',div_self (ps 0).ne',mul_one]
  have int := cycle_integral (c := c) (p := p) (ζ := ζ) (fun i => by rw [val]; exact (B i).2.2)
    (fun i s => by
      rw [val] at s
      refine lock ((p-1)*i) (Subset.antisymm (fun x hx => ?_) fun x hx => s x hx)
      have := s _ (show cpl x ∈ _ from hx)
      rwa [cpl_cpl] at this) lz st pz
  rw [pr] at int
  exact hi (int.of_pow hp)

end Kol.Ll
#print axioms Kol.Ll.not_both
#print axioms Kol.Ll.lemma_3_1
