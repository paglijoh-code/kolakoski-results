import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Basic.Real.Basic

/-!
# structure/balanced-columns, Section 2: rows of whole numbers and an index

Public note `results/structure/balanced-columns/NOTE.md`. `L 0, L 1, …` are rows of whole numbers.
Row i is a *pivot* if it is not a rational combination of the rows before it.

* `index_le`: if each row that is not a pivot multiplies the index by at least q, then some minor of
  the pivots is at least q to the number of the other rows.
-/

namespace Kol.Bc
open Finset Submodule Module

variable {ι : Type*} [Fintype ι] {L : ℕ → ι → ℤ} {n q i : ℕ}

/-- The row with rational entries. -/
def qr (L : ℕ → ι → ℤ) (i : ℕ) : ι → ℚ := fun s => L i s

/-- Row i is not a rational combination of earlier rows. -/
def Pivot (L : ℕ → ι → ℤ) (i : ℕ) : Prop := qr L i ∉ span ℚ (qr L '' Set.Iio i)

open Classical in
/-- The pivots among the first n rows. -/
noncomputable def piv (L : ℕ → ι → ℤ) (n : ℕ) : Finset ℕ := (range n).filter (Pivot L)

/-- In each relation between the first i+1 rows, the last coefficient is divisible by q if row i is
no pivot. -/
def Mult (L : ℕ → ι → ℤ) (n q : ℕ) : Prop := ∀ i < n, ¬ Pivot L i → ∀ a : ℕ → ℤ,
  ∑ j ∈ range (i+1), a j • L j = 0 → (q : ℤ) ∣ a i

omit [Fintype ι] in
lemma mem_piv : i ∈ piv L n ↔ i < n ∧ Pivot L i := by simp [piv]

omit [Fintype ι] in
lemma relq {a : ℕ → ℤ} (h : ∑ j ∈ range n, a j • L j = 0) :
    ∑ j ∈ range n, (a j : ℚ) • qr L j = 0 := by
  funext s
  have := congrFun h s
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,qr] at this ⊢
  exact_mod_cast this

omit [Fintype ι] in
lemma piv_zero {a : ℕ → ℚ} (h : ∑ j ∈ range (i+1), a j • qr L j = 0) (p : Pivot L i) : a i = 0 := by
  by_contra ne
  apply p
  rw [sum_range_succ] at h
  have e : qr L i = (-(a i)⁻¹) • ∑ j ∈ range i, a j • qr L j := by
    rw [eq_neg_of_add_eq_zero_left h,smul_neg,neg_smul,neg_neg,smul_smul,inv_mul_cancel₀ ne,one_smul]
  rw [e]
  exact smul_mem _ _ (sum_mem fun j hj => smul_mem _ _ (subset_span ⟨j,by simpa using hj,rfl⟩))

omit [Fintype ι] in
/-- A relation with small coefficients at the rows that are no pivots is trivial. -/
lemma rel_zero (hm : Mult L n q) {a : ℕ → ℤ} (h : ∑ j ∈ range n, a j • L j = 0)
    (s : ∀ j < n, ¬ Pivot L j → |a j| < q) : ∀ j < n, a j = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have z : a n = 0 := by
      by_cases p : Pivot L n
      · exact_mod_cast piv_zero (relq h) p
      · exact Int.eq_zero_of_abs_lt_dvd (hm n (by omega) p a h) (s n (by omega) p)
    rw [sum_range_succ,z,zero_smul,add_zero] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih (fun i hi => hm i (by omega)) h (fun j hj => s j (by omega)) j hj
    · exact z

omit [Fintype ι] in
lemma piv_ind : LinearIndependent ℚ fun p : piv L n => qr L p := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let a : ℕ → ℚ := fun j => if h : j ∈ piv L n then g ⟨j,h⟩ else 0
  have ha : ∑ j ∈ range n, a j • qr L j = 0 := by
    rw [← hg]
    have : piv L n ⊆ range n := fun j hj => mem_range.mpr (mem_piv.mp hj).1
    rw [← sum_subset this fun j _ hj => by simp [a,hj],← sum_coe_sort]
    exact sum_congr rfl fun p _ => by simp [a]
  have z : ∀ m, ∑ j ∈ range m, a j • qr L j = 0 → m ≤ n → ∀ j < m, a j = 0 := by
    intro m
    induction m with
    | zero => intro _ _ j hj; omega
    | succ m ih =>
      intro h l
      have e : a m = 0 := by
        by_cases p : Pivot L m
        · exact piv_zero h p
        · exact dite_eq_right fun c => p (mem_piv.mp c).2
      rw [sum_range_succ,e,zero_smul,add_zero] at h
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact ih h (by omega) j hj
      · exact e
  intro p
  have := z n ha le_rfl p (mem_piv.mp p.2).1
  simpa [a] using this

omit [Fintype ι] in
lemma mem_span_piv : ∀ i < n, qr L i ∈ span ℚ (Set.range fun p : piv L n => qr L p) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases p : Pivot L i
    · exact subset_span ⟨⟨i,mem_piv.mpr ⟨hi,p⟩⟩,rfl⟩
    · refine span_le.mpr ?_ (not_not.mp p)
      rintro _ ⟨j,hj,rfl⟩
      exact ih j hj (lt_trans hj hi)

/-- Coordinates in which the pivots have a determinant different from 0. -/
lemma exists_col {P : Type*} [Fintype P] [DecidableEq P] {v : P → ι → ℚ}
    (h : LinearIndependent ℚ v) : ∃ c : P → ι, (Matrix.of fun p s => v p (c s)).det ≠ 0 := by
  classical
  let M : Matrix P ι ℚ := Matrix.of v
  have rk : M.rank = Fintype.card P := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact finrank_span_eq_card h
  obtain ⟨κ,a,-,sp,li⟩ := exists_linearIndependent' ℚ M.col
  have : Finite κ := li.finite
  have := Fintype.ofFinite κ
  have e : Fintype.card κ = Fintype.card P := by
    rw [← finrank_span_eq_card li,sp,← Matrix.rank_eq_finrank_span_cols,rk]
  let f := Fintype.equivOfCardEq e
  refine ⟨a ∘ f.symm,?_⟩
  have li' : LinearIndependent ℚ (fun s : P => fun p => v p (a (f.symm s))) :=
    li.comp f.symm f.symm.injective
  have u := (Matrix.linearIndependent_col_iff_isUnit
    (A := Matrix.of fun p s => v p (a (f.symm s)))).mp li'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp u).ne_zero

/-- **The index is at most a determinant**, and each other row multiplies it by at least q. -/
theorem index_le (hm : Mult L n q) : ∃ c : piv L n → ι,
    (Matrix.of fun p s : piv L n => L p (c s)).det ≠ 0 ∧
    q^(n-(piv L n).card) ≤ (Matrix.of fun p s : piv L n => L p (c s)).det.natAbs := by
  classical
  obtain ⟨c,hc⟩ := exists_col (piv_ind (L := L) (n := n))
  set A : Matrix (piv L n) (piv L n) ℤ := Matrix.of fun p s => L p (c s) with hA
  have eA : (Matrix.of fun p s : piv L n => qr L p (c s)) = A.map (Int.castRingHom ℚ) := by
    ext p s; simp [A,qr]
  have cd : ((A.det : ℤ) : ℚ) ≠ 0 := by
    have := (Int.castRingHom ℚ).map_det A
    rw [eA] at hc
    intro z; apply hc
    rw [← RingHom.mapMatrix_apply,← this]; exact z
  have dA : A.det ≠ 0 := by exact_mod_cast cd
  refine ⟨c,dA,?_⟩
  have li : LinearIndependent ℤ (fun p => A p) := Matrix.linearIndependent_rows_of_det_ne_zero dA
  let N := span ℤ (Set.range fun p => A p)
  have cardN : A.det.natAbs = Nat.card ((piv L n → ℤ) ⧸ N) := by
    rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (piv L n)) N (Basis.span li),
      Pi.basisFun_det]
    congr 2
    ext p s
    exact (congrFun (congrArg Subtype.val (Basis.span_apply li p)) s).symm
  have fin : Finite ((piv L n → ℤ) ⧸ N) := Nat.finite_of_card_ne_zero (by rw [← cardN]; simpa using dA)
  let Q := range n \ piv L n
  let pr : (ι → ℤ) → (piv L n → ℤ) := fun x s => x (c s)
  let F : (Q → Fin q) → ((piv L n → ℤ) ⧸ N) := fun f =>
    Submodule.Quotient.mk (∑ j : Q, ((f j : ℕ) : ℤ) • pr (L j))
  have inj : Function.Injective F := by
    intro f g h
    have h1 := (Submodule.Quotient.eq N).mp h
    obtain ⟨z,hz⟩ := (mem_span_range_iff_exists_fun ℤ).mp h1
    let a : ℕ → ℤ := fun j => if h : j ∈ piv L n then -z ⟨j,h⟩ else
      if h : j ∈ Q then ((f ⟨j,h⟩ : ℕ) : ℤ)-((g ⟨j,h⟩ : ℕ) : ℤ) else 0
    have sub : piv L n ⊆ range n := fun j hj => mem_range.mpr (mem_piv.mp hj).1
    have split : ∀ {V : Type _} [AddCommGroup V] (w : ℕ → V), ∑ j ∈ range n, a j • w j =
        ∑ j : Q, (((f j : ℕ) : ℤ)-((g j : ℕ) : ℤ)) • w j - ∑ p : piv L n, z p • w p := by
      intro V _ w
      rw [← sum_sdiff sub,← sum_coe_sort,← sum_coe_sort (piv L n),sub_eq_add_neg,
        ← sum_neg_distrib]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        have h2 := (mem_sdiff.mp j.2).2
        have h3 : (j : ℕ) ∈ Q := j.2
        simp [a,h2,h3]
      · exact sum_congr rfl fun p _ => by simp [a]
    have pz : pr (∑ j ∈ range n, a j • L j) = 0 := by
      have : pr (∑ j ∈ range n, a j • L j) = ∑ j ∈ range n, a j • pr (L j) := by
        funext s; simp [pr,Finset.sum_apply]
      rw [this,split fun j => pr (L j)]
      have e2 : ∑ p : piv L n, z p • pr (L p) = ∑ p, z p • A p := rfl
      rw [e2,hz,sub_eq_zero]
      simp only [sub_smul,sum_sub_distrib]
    have yz : ∑ j ∈ range n, a j • L j = 0 := by
      set y := ∑ j ∈ range n, a j • L j with hy
      have my : (fun s => (y s : ℚ)) ∈ span ℚ (Set.range fun p : piv L n => qr L p) := by
        have : (fun s => (y s : ℚ)) = ∑ j ∈ range n, (a j : ℚ) • qr L j := by
          funext s; simp [hy,qr,Finset.sum_apply]
        rw [this]
        exact sum_mem fun j hj => smul_mem _ _ (mem_span_piv j (mem_range.mp hj))
      obtain ⟨b,hb⟩ := (mem_span_range_iff_exists_fun ℚ).mp my
      have bz : b = 0 := by
        have : Matrix.vecMul b (Matrix.of fun p s : piv L n => qr L p (c s)) = 0 := by
          funext s
          have h4 := congrFun hb (c s)
          have h5 : y (c s) = 0 := congrFun pz s
          rw [Finset.sum_apply] at h4
          simp only [Matrix.vecMul,dotProduct,Matrix.of_apply,Pi.zero_apply]
          simpa [h5] using h4
        exact Matrix.eq_zero_of_vecMul_eq_zero hc this
      funext s
      have := congrFun hb s
      rw [bz] at this
      simpa using this.symm
    have z0 := rel_zero hm yz (by
      intro j hj p
      have h2 : j ∉ piv L n := fun c => p (mem_piv.mp c).2
      have h3 : j ∈ Q := mem_sdiff.mpr ⟨mem_range.mpr hj,h2⟩
      have := (f ⟨j,h3⟩).2
      have := (g ⟨j,h3⟩).2
      simp only [a,h2,h3,dite_true,dite_false]
      rw [abs_lt]; omega)
    funext j
    have h2 := (mem_sdiff.mp j.2).2
    have h3 : (j : ℕ) ∈ Q := j.2
    have := z0 j (mem_range.mp (mem_sdiff.mp j.2).1)
    simp only [a,h2,h3,dite_true,dite_false] at this
    change ((f j : ℕ) : ℤ)-((g j : ℕ) : ℤ) = 0 at this
    exact Fin.ext (by omega)
  have := Nat.card_le_card_of_injective F inj
  rw [← cardN,Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fin,
    Fintype.card_coe,card_sdiff_of_subset fun j hj => mem_range.mpr (mem_piv.mp hj).1,card_range] at this
  exact this

end Kol.Bc
#print axioms Kol.Bc.index_le
