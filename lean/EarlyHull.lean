import EarlyMain

/-! early-atoms: a level at which the seven-site covers of two far seeds are still disjoint but
have bounded total span, and constant subsequences. -/
namespace Kol.Early
open Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Desc Filter Topology
variable {a b d h k p q w A B V m : ℕ}

/-- An interval of width k has at most 2^d * k descendants d levels down. -/
lemma iter_diff (d a k : ℕ) : P^[d] (a+k) ≤ P^[d] a+2^d*k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    calc _ ≤ P (P^[d] a+2^d*k) := P_mono ih
      _ ≤ P (P^[d] a)+2*(2^d*k) := steps _ _
      _ = _ := by ring

/-- The parent map does not widen lists of at most seven sites. -/
lemma narrow (h1 : A < P^[d] (a+1)) (h2 : P^[d] b ≤ B) (h3 : B ≤ A+6) : b+1 ≤ a+7 := by
  by_contra! l
  have g := iter_mono d (show a+1+6 ≤ b by omega)
  have s := iter_spread d (a+1) 6
  omega

/-- **The common level.** Let the covers (p-3,p+4] and (q-3,q+4] of level h be disjoint. Then at
some level h-d the lists of their ancestors are disjoint, have at most seven sites each, and
have together a span of at most 14 sites, unless d = h, when they lie in the first V sites. -/
theorem common_level (pq : p+7 ≤ q) (top : q+4 ≤ P^[h] V) : ∃ d ≤ h, ∃ e w g v,
    P^[d] e ≤ p-3 ∧ p+4 ≤ P^[d] (e+w) ∧ P^[d] (e+g) ≤ q-3 ∧ q+4 ≤ P^[d] (e+g+v) ∧
    w ≤ 7 ∧ v ≤ 7 ∧ w ≤ g ∧ (d < h → g+v ≤ 14) ∧ (d = h → e+g+v ≤ V) ∧ q ≤ p+2^d*(g+v) := by
  choose a ha ha' using fun d => Kol.Weight.ancestor d (p-3)
  choose b hb hb' using fun d => Kol.Weight.ancestor d (p+3)
  choose a' ka ka' using fun d => Kol.Weight.ancestor d (q-3)
  choose b' kb kb' using fun d => Kol.Weight.ancestor d (q+3)
  have zero : b 0+1 ≤ a' 0 := by
    have r := hb 0
    have s := ka' 0
    rw [Function.iterate_zero_apply] at r s
    omega
  let d := Nat.findGreatest (fun d => b d+1 ≤ a' d) h
  have dis : b d+1 ≤ a' d := Nat.findGreatest_spec (P := fun d => b d+1 ≤ a' d) (Nat.zero_le h) zero
  have dh : d ≤ h := Nat.findGreatest_le h
  have ab : a d < b d+1 := (iter_mono d).reflect_lt
    ((ha d).trans_lt (lt_of_le_of_lt (by omega) (hb' d)))
  have ab' : a' d < b' d+1 := (iter_mono d).reflect_lt
    ((ka d).trans_lt (lt_of_le_of_lt (by omega) (kb' d)))
  have w1 := narrow (ha' d) (hb d) (by omega)
  have w2 := narrow (ka' d) (kb d) (by omega)
  have e1 : a d+(b d+1-a d) = b d+1 := by omega
  have e2 : a d+(a' d-a d) = a' d := by omega
  have e3 : a' d+(b' d+1-a' d) = b' d+1 := by omega
  refine ⟨d,dh,a d,b d+1-a d,a' d-a d,b' d+1-a' d,ha d,?_,?_,?_,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [e1]; exact hb' d
  · rw [e2]; exact ka d
  · rw [e2,e3]; exact kb' d
  · intro l
    have max : ¬ b (d+1)+1 ≤ a' (d+1) := Nat.findGreatest_is_greatest
      (P := fun d => b d+1 ≤ a' d) (Nat.lt_succ_self d) (by omega)
    have r := hb (d+1)
    have s := ka' (d+1)
    rw [Function.iterate_succ_apply] at r s
    have r := (iter_mono d).reflect_lt (r.trans_lt (hb' d))
    have s := (iter_mono d).reflect_lt ((ka d).trans_lt s)
    have m := P_mono (show a' (d+1) ≤ b (d+1) by omega)
    have o := P_next (a' (d+1))
    omega
  · intro l
    have r := kb d
    rw [l] at r ⊢
    have := (iter_mono h).reflect_lt (r.trans_lt (show q+3 < P^[h] V by omega))
    rw [← l] at this ⊢
    omega
  · have r := iter_diff d (a d) (a' d-a d+(b' d+1-a' d))
    rw [← Nat.add_assoc,e2,e3] at r
    have := ha d
    have := kb' d
    omega

/-- A sequence of naturals bounded infinitely often is constant along a subsequence. -/
lemma const_sub (f : ℕ → ℕ) (B : ℕ) (h : ∃ᶠ j in atTop, f j ≤ B) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ m ≤ B, ∀ j, f (φ j) = m := by
  by_contra! bad
  have none : ∀ m ∈ Finset.range (B+1), ∀ᶠ j in atTop, f j ≠ m := by
    intro m hm
    by_contra! g
    have g : ∃ᶠ j in atTop, f j = m := by simpa only [not_eventually,ne_eq,not_not] using g
    obtain ⟨φ,hφ,e⟩ := extraction_of_frequently_atTop g
    obtain ⟨j,hj⟩ := bad φ hφ m (by have := Finset.mem_range.mp hm; omega)
    exact hj (e j)
  obtain ⟨j,a,b⟩ := (h.and_eventually ((Filter.eventually_all_finset _).mpr none)).exists
  exact b (f j) (Finset.mem_range.mpr (by omega)) rfl

#print axioms Kol.Early.common_level
#print axioms Kol.Early.const_sub
end Kol.Early
