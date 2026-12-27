import ChThm
import CxSix
import CxCentre
import FinCycle

/-! finitely-many-subsystems, Theorem 4: a cycle of minimal subsystems of X_K with a free step. -/
namespace Kol.CH
open List Set TT TZ OM FG DZ Function MeasureTheory Filter Topology
open Kol.ReturnGaps Kol.CX Kol.FS
variable {A : Ms FC.Yh} {p i n : ℕ} {Y : Set (ℤ → Bool)}

/-- The words of a minimal subsystem of X_K have positive upper Banach density in K. -/
theorem words_LP (hY : MinSub Y) (s : Y ⊆ FC.Yh) : Lg Y ⊆ LP := by
  intro w hw
  obtain ⟨μ,hμ⟩ := nonempty_law (⟨Y,hY.ne,hY.closed,hY.inv,s.trans Yh_sub_Xs⟩ : Sh BX)
  refine LP_iff.2 ⟨μ,⟨hμ.1,hμ.2.1,measure_mono_null (compl_subset_compl.2 s) hμ.2.2⟩,?_⟩
  rw [pos_iff_ne_zero]
  intro z
  have := hμ.1
  have all : μ (⋃ a : ℤ, zsh a ⁻¹' cyl w) = 0 :=
    measure_iUnion_null fun a => by rw [shift_all hμ.2.1 a (meas_cyl w),z]
  have cov : (univ : Set (ℤ → Bool)) ⊆ (⋃ a : ℤ, zsh a ⁻¹' cyl w) ∪ Yᶜ := fun x _ => by
    by_cases h : x ∈ Y
    · obtain ⟨a,ha⟩ := hY.occurs hw h
      exact Or.inl (mem_iUnion.2 ⟨a,by rw [shift_cyl]; exact ha⟩)
    · exact Or.inr h
  have := measure_mono_null cov (measure_union_null all hμ.2.2)
  rw [measure_univ] at this
  exact one_ne_zero this

/-- The number p_Y(n) of words of length n of the subshift Y. -/
noncomputable def cx (Y : Set (ℤ → Bool)) (n : ℕ) : ℕ := (wn (Lg Y) n).card

lemma back_iter {α : Type*} {f : α → α} {x : α} (q : IsPeriodicPt f p x) (hi : i < p) :
    f^[(p-1)*(i+1)] x = f^[p-1-i] x := by
  rw [show (p-1)*(i+1) = (p-1-i)+p*i by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [show i+d+1-1 = i+d by omega,show i+d-i = d by omega]; ring,
    iterate_add_apply,(q.mul_const i).eq]

lemma turn_at (q : IsPeriodicPt (der (dc_base BY)) p A) (hi : i < p) :
    turn (dc_base BY) A p (i+1) = ((der (dc_base BY))^[p-1-i] A).1 :=
  congrArg Subtype.val (back_iter q hi)

lemma turn_all (p0 : 0 < p) (q : IsPeriodicPt (der (dc_base BY)) p A) (i : ℕ) :
    ((der (dc_base BY))^[i] A).1 = turn (dc_base BY) A p (p-i%p) := by
  have h := Nat.mod_lt i p0
  rw [← q.iterate_mod_apply i,show p-i%p = (p-1-i%p)+1 by omega,turn_at q (by omega)]
  congr 3; omega

lemma turn_free (p0 : 0 < p) (q : IsPeriodicPt (der (dc_base BY)) p A) :
    fr (fun i => Lg (turn (dc_base BY) A p i)) 0 p = free A p := by
  classical
  have c := turn_cyc (dc_base BY) A p0 q
  unfold fr free
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_bij' (fun i _ => p-1-i) (fun i _ => p-1-i) (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => ?_) fun i hi => ?_
  · obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hi
    have h1 := Finset.mem_range.1 h1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),?_⟩
    rw [zero_add] at h2
    have := (c.free i).1 h2
    rwa [turn_at q h1] at this
  · obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hi
    have h1 := Finset.mem_range.1 h1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),?_⟩
    rw [zero_add]
    refine (c.free _).2 ?_
    rwa [turn_at q (by omega),show p-1-(p-1-i) = i by omega]
  · have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1; omega
  · have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1; omega

/-- Theorem 4. The cycle of A has length p and f = `free A p` free steps. -/
theorem theorem_four (p0 : 0 < p) (q : IsPeriodicPt (der (dc_base BY)) p A) (f : 1 ≤ free A p) :
    ∃ a : ℝ, 0 < a ∧
      a*Real.log (4/3) ≤ free A p/p*Real.log 2 ∧ free A p/p*Real.log 2 ≤ a*Real.log (5/3) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i n : ℕ, 1 ≤ n → c*(n : ℝ)^a ≤
        (cx ((der (dc_base BY))^[i] A).1 (n+1) : ℝ)-cx ((der (dc_base BY))^[i] A).1 n) ∧
      (∀ i, Tendsto (fun n : ℕ => Real.log (cx ((der (dc_base BY))^[i] A).1 n)/Real.log n)
        atTop (𝓝 (1+a))) ∧
      (∀ s > a, ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (cx ((der (dc_base BY))^[i] A).1 n : ℝ) ≤ C*(n : ℝ)^(1+s)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i n : ℕ, 1 ≤ n →
        c*(n : ℝ)^(1+a) ≤ cx ((der (dc_base BY))^[i] A).1 n) ∧
      a ≤ dK ∧ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^(1+a) ≤ pp n := by
  classical
  have cy := turn_cyc (dc_base BY) A p0 q
  obtain ⟨L,H⟩ := cy.chain
  have e := turn_free p0 q
  obtain ⟨j,hj⟩ : ∃ j, Free (fun i => Lg (turn (dc_base BY) A p i)) j := by
    by_contra! h
    have : fr (fun i => Lg (turn (dc_base BY) A p i)) 0 p = 0 := by
      unfold fr
      rw [Nat.count_eq_card_filter_range,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      exact fun i _ => h _
    omega
  have l1 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have f0 : (0 : ℝ) < free A p := Nat.cast_pos.2 f
  have q0 : (0 : ℝ) < p := Nat.cast_pos.2 p0
  have sz := H.size
  rw [e,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ l2,le_div_iff₀ l1] at sz
  have a0 : 0 < ex H.dict := by
    have : 0 < free A p/p*Real.log 2 := by positivity
    exact pos_of_mul_pos_left (this.trans_le sz.1) l2.le
  -- the constants are uniform, since the cycle is finite
  have unif (g : ℕ → ℕ → ℝ) (b : ℝ) (h : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^b ≤ g i n) :
      ∃ c : ℝ, 0 < c ∧ ∀ i < p+1, ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^b ≤ g i n := by
    choose c c0 hc using h
    have ne : (Finset.range (p+1)).Nonempty := ⟨0,Finset.mem_range.2 (by omega)⟩
    refine ⟨(Finset.range (p+1)).inf' ne c,(Finset.lt_inf'_iff ne).2 fun i _ => c0 i,
      fun i hi n hn => le_trans ?_ (hc i n hn)⟩
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_range.2 hi)) (by positivity)
  obtain ⟨c,c0,hc⟩ := unif (fun i n => ((wn (Lg (turn (dc_base BY) A p i)) (n+1)).card : ℝ)-
    (wn (Lg (turn (dc_base BY) A p i)) n).card) _ fun i => H.differences hj i
  obtain ⟨c',c1,hc'⟩ := unif (fun i n => ((wn (Lg (turn (dc_base BY) A p i)) n).card : ℝ)) _
    fun i => (H.theorem_four hj i).1
  have lo (n : ℕ) (hn : 1 ≤ n) : c'*(n : ℝ)^(1+ex H.dict) ≤ pp n :=
    (hc' 0 (by omega) n hn).trans (Nat.cast_le.2 (wn_mono (words_LP (cy.min 0)
      ((der (dc_base BY))^[(p-1)*0] A).2.1) n))
  refine ⟨ex H.dict,a0,sz.2,sz.1,⟨c,c0,fun i n hn => ?_⟩,fun i => ?_,fun s hs i => ?_,
    ⟨c',c1,fun i n hn => ?_⟩,?_,c',c1,lo⟩
  · rw [turn_all p0 q i]; exact hc _ (by omega) n hn
  · rw [turn_all p0 q i]; exact (H.theorem_four hj _).2.2
  · rw [turn_all p0 q i]; exact (H.theorem_four hj _).2.1 s hs
  · rw [turn_all p0 q i]; exact hc' _ (by omega) n hn
  · have := exponent_ge c1 (eventually_atTop.2 ⟨1,fun n hn => (lo n hn).trans
      (Nat.cast_le.2 (wn_mono LP_sub n))⟩)
    linarith

end Kol.CH
#print axioms Kol.CH.words_LP
#print axioms Kol.CH.theorem_four
