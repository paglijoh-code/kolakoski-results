import ParityLoss
import RowCounts

/-! parity-trimming, comparison of the exceptional parity count with the transient word count. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Filter
variable {m n x c : ℕ}

theorem compare (h : ∀ c, P (c+n)+2 ≤ P c+m) : EP n ≤ 1+F m := by
  classical
  have ch : ∀ w ∈ Exceptional n, ∃ c, seg c (c+n) = w ∧ ¬ Far 1 c (c+n) := by
    rintro w ⟨_,p,⟨c,rfl,rfl⟩,fin⟩
    exact ⟨c,rfl,exceptional_far fin⟩
  choose! f hf no using ch
  let E := (exceptional_finite n).toFinset
  have mem {w} : w ∈ E ↔ w ∈ Exceptional n := Set.Finite.mem_toFinset _
  have card : EP n = E.card := Set.ncard_eq_toFinset_card _ _
  let g : List Bool → List Bool := fun w => seg (left (f w)) (left (f w)+m)
  have one : (E.filter fun w => f w = 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro w hw v hv
    obtain ⟨hw,ew⟩ := Finset.mem_filter.mp hw
    obtain ⟨hv,ev⟩ := Finset.mem_filter.mp hv
    rw [← hf w (mem.mp hw),← hf v (mem.mp hv),ew,ev]
  have room (c : ℕ) (hc : 1 ≤ c) : right (c+n) ≤ left c+m := by
    have := h c
    have := le_P c
    unfold ReturnGaps.left ReturnGaps.right; omega
  have ord (c : ℕ) : left c ≤ right (c+n) := by
    have := P_mono (Nat.le_add_right c n)
    unfold ReturnGaps.left ReturnGaps.right; omega
  have maps : ∀ w ∈ E.filter (fun w => ¬ f w = 0), g w ∈ (FinWords m) := by
    intro w hw
    obtain ⟨hw,ew⟩ := Finset.mem_filter.mp hw
    refine ⟨⟨_,rfl⟩,?_⟩
    have nf : ¬ Far 0 (left (f w)) (left (f w)+m) := fun q =>
      no w (mem.mp hw) ((far_pad (by omega) (Nat.le_add_right _ n)).mp
        (q.sub le_rfl (ord _) (room _ (by omega))))
    unfold Far at nf
    push Not at nf
    obtain ⟨N,nf⟩ := nf
    refine ⟨N,fun x e => ?_⟩
    by_contra! l
    exact nf x l.le ⟨by rw [Nat.add_sub_cancel_left]; exact e,rfl⟩
  have inj : Set.InjOn g (E.filter fun w => ¬ f w = 0 : Set (List Bool)) := by
    intro w hw v hv e
    obtain ⟨hw,ew⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
    obtain ⟨hv,ev⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    have a : At 0 (left (f w)) (left (f w)+m) (left (f v)) :=
      ⟨by rw [Nat.add_sub_cancel_left]; exact e.symm,rfl⟩
    have a := a.sub le_rfl (ord (f w)) (room _ (by omega))
    rw [Nat.sub_self,Nat.add_zero] at a
    obtain ⟨c,c1,ec,s⟩ := unpad_at (by omega) (Nat.le_add_right _ n) a
    have := left_inj c1 (show 1 ≤ f v by omega) ec
    subst this
    have s := s.word
    rw [Nat.add_sub_cancel_left,hf v (mem.mp hv),hf w (mem.mp hw)] at s
    exact s.symm
  have two : (E.filter fun w => ¬ f w = 0).card ≤ F m := by
    rw [← Finset.card_image_of_injOn inj,← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (words_finite m (S := FinWords m) fun w hw => hw.1)
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact maps w hw
  have := Finset.card_filter_add_card_filter_not (s := E) (fun w => f w = 0)
  omega

lemma two_upper (c n : ℕ) : P (c+n) ≤ P c+2*n := by
  induction n with
  | zero => simp
  | succ n ih => have := P_next (c+n); rw [← Nat.add_assoc]; omega

theorem compare_direct (h : 2*n+2 ≤ m) : EP n ≤ 1+F m :=
  compare fun c => by have := two_upper c n; omega

theorem compare_double (n : ℕ) : EP n ≤ 1+F (2*n+2) := compare_direct le_rfl

/-- The version under an upper sum bound. -/
theorem compare_sum {a b : ℝ} (h : Sums a b) :
    ∃ n₀, ∀ n ≥ n₀, EP n ≤ 1+F (⌊b*n⌋₊+2) := by
  obtain ⟨n₀,h⟩ := h
  refine ⟨n₀,fun n hn => compare fun c => ?_⟩
  have u := (h c n hn).2
  have mono := P_mono (Nat.le_add_right c n)
  have : P (c+n)-P c ≤ ⌊b*n⌋₊ := Nat.le_floor (by rw [Nat.cast_sub mono]; exact u)
  omega

/-- A linear estimate for F along lengths m gives one for E along (m-2)/2. -/
theorem compare_linear {C : ℝ} {m : ℕ} (hm : 2 ≤ m) (h : (F m : ℝ) ≤ C*m) :
    (EP ((m-2)/2) : ℝ) ≤ 1+C*m := by
  have := compare_direct (n := (m-2)/2) (m := m) (by omega)
  have : (EP ((m-2)/2) : ℝ) ≤ 1+F m := by exact_mod_cast this
  linarith

#print axioms compare_double
#print axioms compare_sum
#print axioms compare_linear
end Kol.Pairs
