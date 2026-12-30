import CpSel

/-! two-copies, Section A9: Lemma L. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.DB (Smooth smooth_E)

/-- The means of Wj, one letter later: only the letter sums of the two words enter. -/
noncomputable def Wp (m : ℕ) : ℕ → List Bool → List Bool → ℝ
  | 0, A, V => if (valsum V).bodd then ((valsum A-m:ℕ):ℝ) else 0
  | j+1, A, V => if (valsum V).bodd then 0 else
      (Wp m j (E false A) (E false V)+Wp m j (E true A) (E true V))/2

lemma wp_nonneg (m j : ℕ) : ∀ A V, 0 ≤ Wp m j A V := by
  induction j with
  | zero => intro A V; rw [Wp]; split_ifs <;> positivity
  | succ j ih =>
    intro A V; rw [Wp]; split_ifs
    · exact le_rfl
    · have := ih (E false A) (E false V); have := ih (E true A) (E true V); positivity

lemma wj_succ (m j : ℕ) : ∀ A V : List Bool, V.length.bodd = false → Wj m (j+1) A V = Wp m j A V := by
  induction j with
  | zero => intro A V h; simp [Wj,Wp,h,len_E]
  | succ j ih =>
    intro A V h
    rw [Wj,h,Wp]
    by_cases o : (valsum V).bodd = true
    · rw [o]; simp [Wj,len_E,o]
    · have o : (valsum V).bodd = false := by simpa using o
      rw [ih _ _ (by rw [len_E,o]),ih _ _ (by rw [len_E,o]),o]

/-- The weighted sum of Lemma L. -/
noncomputable def Sm (K : ℕ) (m : ℕ → ℕ → ℕ) (A V : List Bool) : ℝ :=
  ∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f), (4/5)^f*(2/2.218)^g*Wp (m f g) (f+2*g) A V

variable {K : ℕ} {m : ℕ → ℕ → ℕ} {A V : List Bool}
lemma sm_term (f g : ℕ) : 0 ≤ (4/5)^f*(2/2.218)^g*Wp (m f g) (f+2*g) A V :=
  mul_nonneg (by positivity) (wp_nonneg _ _ _ _)

lemma sm_mono : Sm K m A V ≤ Sm (K+1) m A V := by
  rw [Sm,Sm,Finset.sum_range_succ _ (K+1)]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun f _ => ?_) (Finset.sum_nonneg fun g _ => sm_term _ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun g _ _ => sm_term _ _

lemma sm_zero (h : (valsum V).bodd = true) : (valsum A:ℝ)-m 0 0 ≤ Sm K m A V := by
  have a : (valsum A:ℝ)-m 0 0 ≤ (4/5)^0*(2/2.218)^0*Wp (m 0 0) (0+2*0) A V := by
    simp only [Wp,h,ite_true,pow_zero,one_mul]
    rw [sub_le_iff_le_add]; norm_cast; omega
  refine a.trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun f => ∑ g ∈ Finset.range (K+1-f),
    (4/5)^f*(2/2.218)^g*Wp (m f g) (f+2*g) A V) (fun f _ => Finset.sum_nonneg fun g _ => sm_term _ _)
    (Finset.mem_range.2 (Nat.succ_pos K)))
  exact Finset.single_le_sum (f := fun g => (4/5)^0*(2/2.218)^g*Wp (m 0 g) (0+2*g) A V)
    (fun g _ => sm_term _ _) (Finset.mem_range.2 (Nat.succ_pos K))

lemma sm_one (h : (valsum V).bodd = false) :
    4/5*((Sm K (fun f g => m (f+1) g) (E false A) (E false V)+
      Sm K (fun f g => m (f+1) g) (E true A) (E true V))/2) ≤ Sm (K+1) m A V := by
  conv_rhs => rw [Sm,Finset.sum_range_succ']
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (Finset.sum_nonneg fun g _ => sm_term _ _)
  rw [Sm,Sm,← Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum,show K+1+1-(f+1) = K+1-f by omega]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show f+1+2*g = f+2*g+1 by ring,Wp,h]
  simp only [Bool.false_eq_true,ite_false]
  ring

lemma sm_two (h : (valsum V).bodd = false) (a : Bool) (h' : (valsum (E a V)).bodd = false) :
    1/2.218*((Sm K (fun f g => m f (g+1)) (E false (E a A)) (E false (E a V))+
      Sm K (fun f g => m f (g+1)) (E true (E a A)) (E true (E a V)))/2) ≤ Sm (K+1) m A V := by
  rw [Sm,Sm,Sm,Finset.sum_range_succ _ (K+1)]
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun g _ => sm_term _ _)
  rw [← Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf => ?_
  have hf := Finset.mem_range.1 hf
  rw [show K+1+1-f = K+1-f+1 by omega,Finset.sum_range_succ']
  refine le_add_of_le_of_nonneg ?_ (sm_term _ _)
  rw [← Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have q : (Wp (m f (g+1)) (f+2*g) (E false (E a A)) (E false (E a V))+
      Wp (m f (g+1)) (f+2*g) (E true (E a A)) (E true (E a V)))/4 ≤ Wp (m f (g+1)) (f+2*(g+1)) A V := by
    rw [show f+2*(g+1) = f+2*g+1+1 by ring,Wp,h]
    simp only [Bool.false_eq_true,ite_false]
    have x : Wp (m f (g+1)) (f+2*g+1) (E a A) (E a V) =
        (Wp (m f (g+1)) (f+2*g) (E false (E a A)) (E false (E a V))+
          Wp (m f (g+1)) (f+2*g) (E true (E a A)) (E true (E a V)))/2 := by rw [Wp,h']; rfl
    have y := wp_nonneg (m f (g+1)) (f+2*g+1) (E (!a) A) (E (!a) V)
    cases a <;> simp only [Bool.not_false,Bool.not_true] at y <;> linarith
  have := mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ (4/5)^f*(2/2.218)^(g+1) by positivity)
  refine le_trans (le_of_eq ?_) this
  rw [pow_succ]; ring

lemma bodd_two {n : ℕ} : n.bodd = false ↔ 2 ∣ n := by
  have := Nat.mod_two_of_bodd n
  cases h : n.bodd <;> rw [h] at this <;> simp at this ⊢ <;> omega

/-- **The choice of the letters.** If 2^(K+1) does not divide the letter sum of V, the rule stops after at
most K rounds, and the potential survives. -/
theorem select (K : ℕ) : ∀ (m : ℕ → ℕ → ℕ) (κ : ℝ) (A V : List Bool) (p : ℝ), Ph A p → ¬ 2^(K+1) ∣ valsum V →
    (∀ f g, (m f g:ℝ) ≤ κ*(5/4)^f*2.218^g) → 5/6*p-κ ≤ Sm K m A V := by
  induction K with
  | zero =>
    intro m κ A V p h d b
    have o : (valsum V).bodd = true := by
      by_contra c; exact d (by simpa using bodd_two.1 (by simpa using c))
    have := sm_zero (K := 0) (m := m) (A := A) o
    have := ph_le h
    have := b 0 0
    simp only [pow_zero,mul_one] at this
    linarith
  | succ K ih =>
    intro m κ A V p h d b
    by_cases o : (valsum V).bodd = true
    · have := sm_zero (K := K+1) (m := m) (A := A) o
      have := ph_le h
      have := b 0 0
      simp only [pow_zero,mul_one] at this
      linarith
    have o : (valsum V).bodd = false := by simpa using o
    by_cases d' : 2^(K+1) ∣ valsum V
    · have b1 f g : ((m (f+1) g:ℕ):ℝ) ≤ κ*(5/4)*(5/4)^f*2.218^g := (b _ _).trans_eq (by ring)
      have b2 f g : ((m f (g+1):ℕ):ℝ) ≤ κ*2.218*(5/4)^f*2.218^g := (b _ _).trans_eq (by ring)
      have s := Kol.Cc.valsum_E_add V false
      simp only [Bool.not_false] at s
      by_cases u : 2^(K+1) ∣ valsum (E false V)
      · have u' : 2^(K+1) ∣ valsum (E true V) :=
          (Nat.dvd_add_right u).1 (s ▸ Dvd.dvd.mul_left d' 3)
        have t := val_two o
        have ex : ∃ a, ∀ c, ¬ 2^(K+1) ∣ valsum (E c (E a V)) := by
          have r a : 2^(K+1) ∣ valsum (E false (E a V))+valsum (E true (E a V)) := by
            have := Kol.Cc.valsum_E_add (E a V) false
            simp only [Bool.not_false] at this
            rw [this]; exact Dvd.dvd.mul_left (by cases a <;> assumption) 3
          have r' a (x : 2^(K+1) ∣ valsum (E false (E a V)) ∨ 2^(K+1) ∣ valsum (E true (E a V))) :
              2^(K+1) ∣ valsum (E false (E a V)) := by
            rcases x with x | x
            · exact x
            · exact (Nat.dvd_add_left x).1 (r a)
          by_contra c
          push Not at c
          have q a : 2^(K+1) ∣ valsum (E false (E a V)) := by
            obtain ⟨e,he⟩ := c a
            exact r' a (by cases e <;> simp [he])
          have z := t false
          have w : 2^(K+1+1) ∣ 9*valsum V := by
            rw [← z,pow_succ']; exact Nat.mul_dvd_mul_left 2 (Nat.dvd_add (q _) (q _))
          have cp : Nat.Coprime (2^(K+1+1)) 9 := Nat.Coprime.pow_left _ (by decide)
          exact d (cp.dvd_of_dvd_mul_left w)
        obtain ⟨a,ha⟩ := ex
        obtain ⟨q,hq,le⟩ := ph_two h a
        have ev : (valsum (E a V)).bodd = false := bodd_two.2 ((Dvd.intro_left (2^K) (by rw [pow_succ])).trans
          (show 2^(K+1) ∣ _ by cases a <;> assumption))
        have i1 := ih _ (κ*2.218) _ _ _ (hq false) (ha false) b2
        have i2 := ih _ (κ*2.218) _ _ _ (hq true) (ha true) b2
        refine le_trans ?_ (sm_two o a ev)
        have : 1/2.218*((5/6*q false-κ*2.218+(5/6*q true-κ*2.218))/2) ≤ 1/2.218*((Sm K (fun f g => m f (g+1))
            (E false (E a A)) (E false (E a V))+Sm K (fun f g => m f (g+1)) (E true (E a A)) (E true (E a V)))/2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        refine le_trans ?_ this
        norm_num at le ⊢; linarith
      · have u' : ¬ 2^(K+1) ∣ valsum (E true V) := fun c => u
          ((Nat.dvd_add_left c).1 (s ▸ Dvd.dvd.mul_left d' 3))
        obtain ⟨q,hq,le⟩ := ph_one h
        have i1 := ih _ (κ*(5/4)) _ _ _ (hq false) u b1
        have i2 := ih _ (κ*(5/4)) _ _ _ (hq true) u' b1
        refine le_trans ?_ (sm_one o)
        linarith
    · exact (ih m κ A V p h d' b).trans sm_mono

/-- **Lemma L for one row.** -/
theorem row_l {κ : ℝ} (hA : Smooth A) (l : 40 ≤ A.length)
    (h : V.length.bodd = true ∨ ¬ 2^(K+1) ∣ valsum V) (b : ∀ f g, (m f g:ℝ) ≤ κ*(5/4)^f*2.218^g) :
    5/54*(A.length:ℝ)-κ ≤ Wj (m 0 0) 0 A V+∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f),
      (4/5)^f*(2/2.218)^g*Wj (m f g) (f+2*g+1) A V := by
  have b0 := b 0 0
  simp only [pow_zero,mul_one] at b0
  by_cases o : V.length.bodd = true
  · refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ =>
      mul_nonneg (by positivity) (wj_nonneg _ _ _ _)))
    rw [Wj,o]
    simp only [ite_true]
    have : (A.length:ℝ) ≤ ((A.length-m 0 0:ℕ):ℝ)+m 0 0 := by norm_cast; omega
    have : (0:ℝ) ≤ A.length := Nat.cast_nonneg _
    linarith
  · have o' : V.length.bodd = false := by simpa using o
    refine le_trans ?_ (le_add_of_nonneg_left (wj_nonneg _ _ _ _))
    simp only [wj_succ _ _ _ _ o']
    have s := select K m κ A V _ (.one A hA l) (h.resolve_left o) b
    rw [Sm] at s
    refine le_trans ?_ s
    have : (A.length:ℝ) ≤ valsum A := by rw [← len_E true]; exact_mod_cast up_len true A
    linarith
end Kol.Cp
