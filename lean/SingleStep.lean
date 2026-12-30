import SingleEnds
import SingleShape
import SmoothFinal
import SplitConst

/-! singleton-doubling: increments of the number of singletons
(results/returns/singleton-doubling). -/
namespace Kol.Sg
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest Kol.StripTest
open Kol.Pairs
variable {a b c x y z r t n m N L i j R : ℕ} {α β : ℕ → ℕ}

lemma valsum_d (w : List Bool) : 2*(valsum w : ℤ) = 3*w.length+Kol.d w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold Kol.d at *
    cases a <;> simp [valsum,val] at * <;> omega

/-- The all-factor density bound for the prefix sum. -/
lemma P_diff (h : a ≤ b) :
    |2*((P b:ℝ)-P a)-3*((b:ℝ)-a)| ≤ 1/10^4*((b:ℝ)-a)+2769 := by
  have e := valsum_d (seg a b)
  have l := length_seg a b
  have p := P_eq_add h
  have l' : ((seg a b).length : ℤ) = b-a := by omega
  have p' : (P b : ℤ) = P a+valsum (seg a b) := by exact_mod_cast p
  have g := Serial.block_run h
  have q : 2*((P b:ℝ)-P a)-3*((b:ℝ)-a) = (Kol.d (seg a b) : ℝ) := by
    have : 2*((P b:ℤ)-P a)-3*((b:ℤ)-a) = Kol.d (seg a b) := by linarith
    exact_mod_cast this
  rw [q]
  refine g.trans (le_of_eq ?_)
  norm_num

lemma P_ratio (h : a ≤ b) (l : 4000000 ≤ b-a) :
    1499*(b-a) ≤ 1000*(right b-left a) ∧ 1000*(right b-left a) ≤ 1501*(b-a) := by
  have g := abs_le.mp (P_diff h)
  have pm := P_mono h
  have ap := le_P a
  rw [right_eq,left_eq]
  have e : ((b-a:ℕ):ℝ) = (b:ℝ)-a := Nat.cast_sub h
  have l' : (4000000:ℝ) ≤ (b:ℝ)-a := by rw [← e]; exact_mod_cast l
  have ub : P b+1-(P a-1) ≤ P b-P a+2 := by omega
  have lb : P b-P a ≤ P b+1-(P a-1) := by omega
  have ep : ((P b-P a:ℕ):ℝ) = (P b:ℝ)-P a := Nat.cast_sub pm
  constructor
  · refine le_trans ?_ (Nat.mul_le_mul_left 1000 lb)
    have : (1499:ℝ)*((b-a:ℕ):ℝ) ≤ 1000*((P b-P a:ℕ):ℝ) := by rw [e,ep]; linarith
    exact_mod_cast this
  · refine le_trans (Nat.mul_le_mul_left 1000 ub) ?_
    have : (1000:ℝ)*(((P b-P a:ℕ):ℝ)+2) ≤ 1501*((b-a:ℕ):ℝ) := by rw [e,ep]; linarith
    exact_mod_cast this

namespace Ends
variable (E : Ends α β R)
include E

lemma step (i : ℕ) : α i < α (i+1) := E.mono (Nat.lt_succ_self i)

/-- The overlaps b_i - a_{i+1} form at most five sequences with ratio near 3/2. -/
theorem overlaps : ∃ i₀, ∀ j ≥ i₀, Widths (fun i => β i-α (i+1)) R j := by
  obtain ⟨i₁,p⟩ := E.per
  obtain ⟨i₂,g⟩ := E.gap 4000000
  refine ⟨max i₁ i₂,fun j hj => ⟨E.rpos,E.rle,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩⟩
  · have := g i (by omega); omega
  all_goals
    have q := g i (by omega)
    have := P_ratio (show α (i+1) ≤ β i by omega) (by omega)
    have r1 := (p i (by omega)).2
    have r2 := (p (i+1) (by omega)).1
    rw [show i+1+R = i+R+1 by omega] at r2
    rw [r1,r2]
    first | exact this.1 | exact this.2

/-- The same for the full widths b_i - a_i. -/
theorem widths : ∃ i₀, ∀ j ≥ i₀, Widths (fun i => β i-α i) R j := by
  obtain ⟨i₁,p⟩ := E.per
  obtain ⟨i₂,g⟩ := E.gap 4000000
  refine ⟨max i₁ i₂,fun j hj => ⟨E.rpos,E.rle,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩⟩
  · have := g i (by omega); have := E.step i; omega
  all_goals
    have q := g i (by omega)
    have := E.step i
    have := P_ratio (show α i ≤ β i by omega) (by omega)
    have r1 := (p i (by omega)).2
    have r2 := (p i (by omega)).1
    rw [r1,r2]
    first | exact this.1 | exact this.2

/-- The singleton endpoint formula. The terms with index at least M vanish. -/
theorem formula : ∃ i₀, ∀ j ≥ i₀, ∃ n₀, ∀ n ≥ n₀, Pairs.F n = U n ∧ ∃ M, ∀ m ≥ M,
    U n = α j+∑ i ∈ Finset.Ico j m, min (α (i+1)-α i) (n-1-(β i-α (i+1))) := by
  obtain ⟨i₁,h⟩ := count_of E.mono E.starts E.agree
  obtain ⟨i₂,g⟩ := E.gap 0
  refine ⟨max i₁ i₂,fun j hj => ?_⟩
  obtain ⟨n₀,h⟩ := h j (by omega)
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨e,M,h⟩ := h n hn
  refine ⟨e,M,fun m hm => ?_⟩
  rw [← e,h m hm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have := (Finset.mem_Ico.mp hi).1
  have := g i (by omega)
  congr 1
  omega

/-- The increment of the count is the number of indices with b_i-a_{i+1} < n ≤ b_i-a_i. -/
theorem increment : ∃ i₀, ∀ j ≥ i₀, ∃ n₀, ∀ n ≥ n₀, ∃ M, ∀ m ≥ M, U (n+1) = U n+
    ((Finset.Ico j m).filter fun i => β i-α (i+1) < n ∧ n ≤ β i-α i).card := by
  obtain ⟨i₁,h⟩ := E.formula
  obtain ⟨i₂,g⟩ := E.gap 0
  refine ⟨max i₁ i₂,fun j hj => ?_⟩
  obtain ⟨n₀,h⟩ := h j (by omega)
  refine ⟨n₀+1,fun n hn => ?_⟩
  obtain ⟨_,M,h1⟩ := h n (by omega)
  obtain ⟨_,M',h2⟩ := h (n+1) (by omega)
  refine ⟨max M M',fun m hm => ?_⟩
  rw [h1 m (by omega),h2 m (by omega),Finset.card_filter,Nat.add_assoc,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have := (Finset.mem_Ico.mp hi).1
  have := g i (by omega)
  have := E.step i
  split_ifs <;> omega

theorem shape : Shape U := by
  obtain ⟨i₁,h⟩ := E.increment
  obtain ⟨i₂,wu⟩ := E.overlaps
  obtain ⟨i₃,wv⟩ := E.widths
  obtain ⟨j,hj⟩ : ∃ j, j = max i₁ (max i₂ i₃) := ⟨_,rfl⟩
  obtain ⟨n₀,h⟩ := h j (by omega)
  have wu := wu j (by omega)
  have wv := wv j (by omega)
  have uv (i : ℕ) : β i-α (i+1) ≤ β i-α i := by
    have := E.step i; omega
  have com (m n : ℕ) (hm : n₀ ≤ m) (hn : n₀ ≤ n) : ∃ M, U (m+1) = U m+
      ((Finset.Ico j M).filter fun i => β i-α (i+1) < m ∧ m ≤ β i-α i).card ∧ U (n+1) = U n+
      ((Finset.Ico j M).filter fun i => β i-α (i+1) < n ∧ n ≤ β i-α i).card := by
    obtain ⟨M,h1⟩ := h m hm
    obtain ⟨M',h2⟩ := h n hn
    exact ⟨max M M',h1 _ (by omega),h2 _ (by omega)⟩
  refine ⟨⟨n₀,fun n hn => ?_⟩,⟨2*n₀+2,fun N hN => ?_⟩,⟨2*n₀+2,fun N hN => ?_⟩,
    ⟨n₀+1,fun N hN m n h1 h2 h3 h4 => ?_⟩⟩
  · obtain ⟨M,h1⟩ := h n hn
    have := h1 M le_rfl
    omega
  · obtain ⟨e,he,no⟩ := wu.six (show 1 ≤ N by omega)
    refine ⟨e,he,fun n l u => ?_⟩
    have : N ≤ 2^e*N := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨M,h1,h2⟩ := com n (n+1) (by omega) (by omega)
    have := Finset.card_le_card (s := (Finset.Ico j M).filter fun i =>
        β i-α (i+1) < n+1 ∧ n+1 ≤ β i-α i)
      (t := (Finset.Ico j M).filter fun i => β i-α (i+1) < n ∧ n ≤ β i-α i) (fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        have := no i (Finset.mem_Ico.mp hi.1).1
        have : β i-α (i+1) ≠ n := fun e => this (by rw [e]; exact ⟨l,u⟩)
        exact ⟨hi.1,by omega,by omega⟩)
    rw [show n+1+1 = n+2 by omega] at h2
    omega
  · obtain ⟨e,he,no⟩ := wv.six (show 1 ≤ N by omega)
    refine ⟨e,he,fun n l u => ?_⟩
    have : N ≤ 2^e*N := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨M,h1,h2⟩ := com n (n+1) (by omega) (by omega)
    have := Finset.card_le_card (t := (Finset.Ico j M).filter fun i =>
        β i-α (i+1) < n+1 ∧ n+1 ≤ β i-α i)
      (s := (Finset.Ico j M).filter fun i => β i-α (i+1) < n ∧ n ≤ β i-α i) (fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        have := no i (Finset.mem_Ico.mp hi.1).1
        have : β i-α i ≠ n := fun e => this (by rw [e]; exact ⟨l,u⟩)
        exact ⟨hi.1,by omega,by omega⟩)
    rw [show n+1+1 = n+2 by omega] at h2
    omega
  · obtain ⟨M,e1,e2⟩ := com m n (by omega) (by omega)
    rcases Nat.le_total m n with o | o
    · have k1 := wu.few N ((Finset.Ico j M).filter fun i => m ≤ β i-α (i+1) ∧ β i-α (i+1) < n)
        (fun i hi => by
          rw [Finset.mem_filter] at hi
          exact ⟨(Finset.mem_Ico.mp hi.1).1,by omega,by omega⟩)
      have k2 := Finset.card_le_card (s := (Finset.Ico j M).filter fun i =>
          β i-α (i+1) < n ∧ n ≤ β i-α i)
        (t := ((Finset.Ico j M).filter fun i => β i-α (i+1) < m ∧ m ≤ β i-α i) ∪
          ((Finset.Ico j M).filter fun i => m ≤ β i-α (i+1) ∧ β i-α (i+1) < n)) (fun i hi => by
          rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
          rw [Finset.mem_filter] at hi
          rcases Nat.lt_or_ge (β i-α (i+1)) m with q | q
          · exact Or.inl ⟨hi.1,q,by omega⟩
          · exact Or.inr ⟨hi.1,q,hi.2.1⟩)
      have := k2.trans (Finset.card_union_le _ _)
      omega
    · have k1 := wv.few N ((Finset.Ico j M).filter fun i => n ≤ β i-α i ∧ β i-α i < m)
        (fun i hi => by
          rw [Finset.mem_filter] at hi
          exact ⟨(Finset.mem_Ico.mp hi.1).1,by omega,by omega⟩)
      have k2 := Finset.card_le_card (s := (Finset.Ico j M).filter fun i =>
          β i-α (i+1) < n ∧ n ≤ β i-α i)
        (t := ((Finset.Ico j M).filter fun i => β i-α (i+1) < m ∧ m ≤ β i-α i) ∪
          ((Finset.Ico j M).filter fun i => n ≤ β i-α i ∧ β i-α i < m)) (fun i hi => by
          rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
          rw [Finset.mem_filter] at hi
          rcases Nat.lt_or_ge (β i-α i) m with q | q
          · exact Or.inr ⟨hi.1,hi.2.2,q⟩
          · exact Or.inl ⟨hi.1,by omega,q⟩)
      have := k2.trans (Finset.card_union_le _ _)
      omega

end Ends

/-- A recurrent tail leaves at most two words of each length that occur once. -/
theorem recurrent_two (h : TailRec) (n : ℕ) : U n ≤ 2 := by
  have sub : OneWords n ⊆ {seg 0 (0+n),seg 1 (1+n)} := by
    rintro w ⟨x,hx,un⟩
    rcases Nat.lt_or_ge x 2 with o | o
    · rcases Nat.lt_or_ge x 1 with q | q
      · obtain rfl : x = 0 := by omega
        exact Or.inl hx.symm
      · obtain rfl : x = 1 := by omega
        exact Or.inr hx.symm
    · obtain ⟨u,v,hu,uv,e⟩ := h x (x+n) o (by omega) (x+1)
      have l := congrArg List.length e
      rw [length_seg,length_seg] at l
      obtain rfl : v = u+n := by omega
      have := un u (e.trans hx)
      omega
  exact (Set.ncard_le_ncard sub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by
    rw [Set.ncard_singleton]))

#print axioms Ends.formula
#print axioms Ends.shape
#print axioms recurrent_two
end Kol.Sg
