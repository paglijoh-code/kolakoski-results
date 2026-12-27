import ReturnPads

namespace Kol.ReturnCounts
open Kol.ReturnPads Kol.ReturnGaps Kol.ReturnPower

def occurs (w : List Bool) := {x : ℕ | seg x (x+w.length) = w}
def Fset (n : ℕ) := {w : List Bool | w.length = n ∧ (occurs w).Nonempty ∧ (occurs w).Finite}
def Uset (n : ℕ) := {w : List Bool | w.length = n ∧ ∃ x, occurs w = {x}}

noncomputable def F (n : ℕ) := (Fset n).ncard
noncomputable def U (n : ℕ) := (Uset n).ncard

lemma finite_F (n : ℕ) : (Fset n).Finite := by
  apply (Set.finite_range (fun w : List.Vector Bool n => w.val)).subset
  exact fun w h => ⟨⟨w,h.1⟩,rfl⟩

lemma sub (n : ℕ) : Uset n ⊆ Fset n := by
  rintro w ⟨len,x,eq⟩
  exact ⟨len,by rw [eq]; simp,by rw [eq]; simp⟩

lemma le_counts (n : ℕ) : U n ≤ F n := Set.ncard_le_ncard (sub n) (finite_F n)

theorem lower {n m : ℕ} (uniq : ∀ x < m, UniqueAt x n) : m ≤ U n := by
  rw [← Set.ncard_Iio_nat m]
  apply Set.ncard_le_ncard_of_injOn (fun x => seg x (x+n)) _ _ ((finite_F n).subset (sub n))
  · intro x hx
    have len : (seg x (x+n)).length = n := by rw [length_seg]; omega
    refine ⟨len,x,?_⟩
    ext y
    simp only [occurs,Set.mem_ofPred_eq,len,Set.mem_singleton_iff]
    exact ⟨fun eq => uniq x hx y eq.symm,fun eq => by rw [eq]⟩
  · exact fun x hx y _ eq => (uniq x hx y eq).symm

theorem upper {i : ℕ}
    (h : ∀ x : ℕ, A (i+1) ≤ x ∨ (A i ≤ x ∧ x < A i + gain i) →
      ∃ y > x, seg x (x+sample i) = seg y (y+sample i)) :
    F (sample i) ≤ A (i+1) - gain i := by
  let S := Set.Iio (A i) ∪ Set.Ico (A i+gain i) (A (i+1))
  have fin : S.Finite := (Set.finite_Iio _).union (Set.finite_Ico _ _)
  have cover : Fset (sample i) ⊆ (fun x => seg x (x+sample i)) '' S := by
    rintro w ⟨len,ne,finite⟩
    obtain ⟨x,hx,hm⟩ := finite.exists_maximalFor id _ ne
    change seg x (x+w.length) = w at hx
    rw [len] at hx
    refine ⟨x,?_,hx⟩
    change x < A i ∨ (A i + gain i ≤ x ∧ x < A (i+1))
    by_contra bad
    obtain ⟨y,gt,eq⟩ := h x (by omega)
    have mem : y ∈ occurs w := by
      change seg y (y+w.length) = w
      rw [len,← eq,hx]
    exact gt.not_ge (hm mem gt.le)
  apply (Set.ncard_le_ncard cover (fin.image _)).trans
  apply (Set.ncard_image_le fin).trans
  apply (Set.ncard_union_le _ _).trans
  rw [Set.ncard_Iio_nat,Set.ncard_Ico_nat]
  have inc : A i < A (i+1) := by
    rw [stepA]
    exact FirstStart.left_grows (by have := lowerA i; omega)
  unfold gain
  omega

lemma width_step {a b : ℕ} (h : a ≤ b) : 4*(b-a-2) ≤ 3*(P b-P a-2) := by
  have := P_growth h
  omega

lemma gapA (i : ℕ) :
    (4/3 : ℝ)^i ≤ ((A (i+2+1) - A (i+2) - 2 : ℕ) : ℝ) := by
  induction i with
  | zero =>
    rw [pow_zero,show A (0+2+1)-A (0+2)-2 = 1 by decide +kernel]
    norm_num
  | succ i ih =>
    have ha := lowerA (i+2)
    have hb : A (i+2) ≤ A (i+2+1) := by
      rw [stepA (i+2)]
      have := FirstStart.left_grows (show 3 ≤ A (i+2) by omega)
      omega
    have h := width_step hb
    have hp := le_P (A (i+2))
    have : 4 * ((A (i+2+1)-A (i+2)-2 : ℕ) : ℝ) ≤
        3 * ((A (i+2+1+1)-A (i+2+1)-2 : ℕ) : ℝ) := by
      have e := stepA (i+2+1)
      have e' := stepA (i+2)
      unfold left at e e'
      exact_mod_cast (show 4*(A (i+2+1)-A (i+2)-2) ≤
        3*(A (i+2+1+1)-A (i+2+1)-2) by omega)
    rw [pow_succ,show i+1+2 = i+2+1 by omega]
    linarith

lemma gapD (i : ℕ) :
    (4/3 : ℝ)^i ≤ ((D (i+2) - ReturnPads.B (i+2) - 2 : ℕ) : ℝ) := by
  induction i with
  | zero =>
    rw [pow_zero,show D (0+2)-ReturnPads.B (0+2)-2 = 2 by decide +kernel]
    norm_num
  | succ i ih =>
    have hb : ReturnPads.B (i+2) ≤ D (i+2) := (rm.iterate _) (by decide : 8 ≤ 10)
    have h := width_step hb
    have : 4 * ((D (i+2)-ReturnPads.B (i+2)-2 : ℕ) : ℝ) ≤
        3 * ((D (i+2+1)-ReturnPads.B (i+2+1)-2 : ℕ) : ℝ) := by
      have e := stepD (i+2)
      have e' := stepB (i+2)
      unfold right at e e'
      exact_mod_cast (show 4*(D (i+2)-ReturnPads.B (i+2)-2) ≤
        3*(D (i+2+1)-ReturnPads.B (i+2+1)-2) by omega)
    rw [pow_succ,show i+1+2 = i+2+1 by omega]
    linarith

lemma gain_bound (i : ℕ) : (4/3 : ℝ)^i ≤ gain (i+2) := by
  unfold gain
  rw [Nat.cast_min]
  apply le_min
  · exact (gapA i).trans (by exact_mod_cast Nat.sub_le _ 2)
  · exact (gapD i).trans (by exact_mod_cast Nat.sub_le _ 2)

lemma B_growth (i : ℕ) :
    (ReturnPads.B i : ℝ) + 3 ≤ (5/3 : ℝ)^i * 11 := by
  induction i with
  | zero => rw [show ReturnPads.B 0 = 8 by rfl]; norm_num
  | succ i ih =>
    have h := FC.run_sum 0 (ReturnPads.B i)
    rw [zero_add,P_zero,Nat.sub_zero] at h
    have u : 3*(P (ReturnPads.B i) : ℝ) ≤ 5*(ReturnPads.B i : ℝ)+3 := by
      exact_mod_cast (show 3*P (ReturnPads.B i) ≤ 5*ReturnPads.B i+3 by omega)
    rw [stepB,right,pow_succ]
    push_cast
    linarith

theorem gain_power (i : ℕ) : (sample (i+2) : ℝ)^alpha ≤ 31 * gain (i+2) := by
  have b := B_growth (i+2)
  rw [pow_add] at b
  have s : (sample (i+2) : ℝ) ≤ (ReturnPads.B (i+2) : ℝ)+1 := by
    exact_mod_cast Nat.sub_le (ReturnPads.B (i+2)+1) (A (i+2))
  calc
    _ ≤ ((5/3 : ℝ)^i * 31)^alpha := by
      apply Real.rpow_le_rpow (by positivity) _ alpha_bounds.1.le
      linarith [show 0 ≤ (5/3 : ℝ)^i by positivity]
    _ = (4/3 : ℝ)^i * 31^alpha := by
      rw [Real.mul_rpow (by positivity) (by positivity),pow_id]
    _ ≤ (4/3 : ℝ)^i * 31 := by
      apply mul_le_mul_of_nonneg_left (subunit (by norm_num))
      positivity
    _ ≤ _ := by linarith [gain_bound i]

theorem lower_counts (no : ¬ Supply 3 3) :
    ∃ I, ∀ i ≥ I, A (i+1) ≤ U (sample i) ∧ U (sample i) ≤ F (sample i) := by
  obtain ⟨I,h⟩ := sampled_lower no
  exact ⟨I,fun i hi => ⟨lower (h i hi),le_counts _⟩⟩

theorem upper_counts {C : ℕ} (hp : ReturnDirection.Tight C) (s : Supply 3 3) :
    ∀ i ≥ C+10, U (sample i) ≤ F (sample i) ∧ F (sample i) ≤ A (i+1)-gain i :=
  fun _ hi => ⟨le_counts _,upper (sampled_upper hp s hi)⟩

theorem sample_table :
    (List.range 4).map (fun i => (right^[i] 5,left^[i+2] 5)) =
      [(5,8),(8,11),(13,16),(21,23)] ∧ right^[4] 5 = left^[6] 5 ∧
    A 1 - A 0 = 1 ∧ A 2 - A 1 = 2 ∧ A 3 - A 2 = 3 ∧
    D 0 - ReturnPads.B 0 = 2 ∧ D 1 - ReturnPads.B 1 = 3 := by decide +kernel

lemma gain_pos {i : ℕ} (hi : 2 ≤ i) : 0 < gain i := by
  have h := gain_bound (i-2)
  rw [Nat.sub_add_cancel hi] at h
  exact_mod_cast (lt_of_lt_of_le (by positivity) h : (0:ℝ) < gain i)

theorem criterion {C : ℕ} (hp : ReturnDirection.Tight C) (G : ℕ → ℕ)
    (between : ∀ n, U n ≤ G n ∧ G n ≤ F n) :
    Supply 3 3 ↔ ∀ I, ∃ i ≥ I, G (sample i) < A (i+1) := by
  constructor
  · intro s I
    let i := I+C+10
    have := (between (sample i)).2.trans (upper_counts hp s i (by omega)).2
    have := gain_pos (show 2 ≤ i by omega)
    have := lowerA (i+1)
    exact ⟨i,by omega,by omega⟩
  · intro h
    by_contra bad
    obtain ⟨I,hI⟩ := lower_counts bad
    obtain ⟨i,hi,hg⟩ := h I
    exact hg.not_ge ((hI i hi).1.trans (between _).1)

/-- A nonsingleton start at arbitrarily late sample levels is equivalent
to full marked supply at 3. -/
theorem nonsingleton_test {C : ℕ} (hp : ReturnDirection.Tight C) :
    Supply 3 3 ↔ ∀ I, ∃ i ≥ I, ∃ x < A (i+1), ¬ UniqueAt x (sample i) := by
  constructor
  · intro s I
    let i := I+C+10
    have inc : A i < A (i+1) := by
      rw [stepA i]
      exact FirstStart.left_grows (a := A i) (by have := lowerA i; omega)
    have pos := gain_pos (show 2 ≤ i by omega)
    obtain ⟨y,lt,eq⟩ := sampled_upper hp s (show C+10 ≤ i by omega) (A i)
      (Or.inr ⟨le_rfl,by omega⟩)
    exact ⟨i,by omega,A i,inc,fun h => lt.ne (h y eq).symm⟩
  · intro h
    by_contra no
    obtain ⟨I,u⟩ := sampled_lower no
    obtain ⟨i,l,x,lo,bad⟩ := h I
    exact bad (u i l x lo)

#print axioms gain_power
#print axioms lower_counts
#print axioms upper_counts
#print axioms criterion
#print axioms nonsingleton_test
end Kol.ReturnCounts
