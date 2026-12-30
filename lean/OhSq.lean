import OhBase

/-!
# one-height, §4: Lemma 3

`gr n` lists the words of n letters whose first four derivatives have no run of three or more
letters. Every smooth word of length n is in it. The facts of the note about short words are read
off from these lists.
-/

namespace Kol.Oh
open List

/-- The word and its first three derivatives have only runs of one or two letters. -/
def okB (w : List Bool) : Bool :=
  (List.range 4).all fun j => (DB.rl (DB.Dw^[j] w)).all (· ≤ 2)

/-- The words of length n that pass, built letter by letter. -/
def gr : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (gr n).flatMap fun w => [false::w,true::w].filter okB

lemma ok_of {w : List Bool} (h : DB.Smooth w) : okB w = true := by
  unfold okB
  rw [List.all_eq_true]; intro j _
  rw [List.all_eq_true]; intro n hn
  exact decide_eq_true (h j n hn)

lemma mem_gr : ∀ {w : List Bool}, DB.Smooth w → w ∈ gr w.length
  | [],_ => by simp [gr]
  | a::w,h => by
    rw [length_cons,gr,mem_flatMap]
    exact ⟨w,mem_gr (DB.smooth_infix ⟨[a],[],by simp⟩ h),
      mem_filter.2 ⟨by cases a <;> simp,ok_of h⟩⟩

/-- The l letters of v from the place i on (counted from 0). -/
def vw (v : List Bool) (i l : ℕ) : List Bool := (v.drop i).take l

/-- A square 121121 starts at i. -/
abbrev s1 (v : List Bool) (i : ℕ) : Prop := vw v i 6 = [false,true,false,false,true,false]
/-- A square 212212 starts at i. -/
abbrev s2 (v : List Bool) (i : ℕ) : Prop := vw v i 6 = [true,false,true,true,false,true]

variable {v : List Bool} {i j l : ℕ}

lemma vw_vw (h : j+l ≤ i) (s : ℕ) : vw (vw v s i) j l = vw v (s+j) l := by
  unfold vw; rw [drop_take,drop_drop,take_take,min_eq_left (by omega)]
lemma vw_len (h : i+l ≤ v.length) : (vw v i l).length = l := by
  unfold vw; rw [length_take,length_drop]; omega
lemma vw_smooth (h : DB.Smooth v) (i l : ℕ) : DB.Smooth (vw v i l) :=
  DB.smooth_infix ((take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix) h
lemma vw_gr (h : DB.Smooth v) (hl : i+l ≤ v.length) : vw v i l ∈ gr l := by
  have := mem_gr (vw_smooth h i l); rwa [vw_len hl] at this
lemma le_of_vw {w : List Bool} (h : vw v i l = w) (hw : w.length = l) (hl : 0 < l) :
    i+l ≤ v.length := by
  have := congrArg length h
  unfold vw at this; rw [length_take,length_drop] at this; omega

lemma three_b1 : ∀ h ∈ List.range 9, 0 < h → ∀ w ∈ gr (h+6), ¬ (s1 w 0 ∧ s1 w h) := by decide +kernel
lemma three_b2 : ∀ h ∈ List.range 9, 0 < h → ∀ w ∈ gr (h+6), ¬ (s2 w 0 ∧ s2 w h) := by decide +kernel
lemma three_c0 : ∀ w ∈ gr 15, s1 w 0 → s1 w 9 → ∀ h ∈ List.range 8, 2 ≤ h → ¬ s2 w h := by
  decide +kernel

/-- **Lemma 3(a).** -/
theorem lemma_three_a (h : DB.Smooth v) (i : ℕ) :
    vw v i 9 ≠ [false,true,false,false,true,false,false,true,false] ∧
    vw v i 9 ≠ [true,false,true,true,false,true,true,false,true] := by
  constructor <;> intro e <;>
  · have := ok_of (vw_smooth h i 9)
    rw [e] at this; revert this; decide +kernel

/-- **Lemma 3(b)**, for 121121. -/
theorem lemma_three_b1 (h : DB.Smooth v) (hi : s1 v i) (hj : s1 v j) (g : i < j) : i+9 ≤ j := by
  by_contra! k
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt g
  have b := le_of_vw hj rfl (by omega)
  refine three_b1 (t+1) (mem_range.2 (by omega)) (by omega) _
    (vw_gr h (i := i) (l := t+1+6) (by omega)) ⟨?_,?_⟩
  · unfold s1; rw [vw_vw (by omega)]; exact hi
  · unfold s1; rw [vw_vw (by omega)]; exact hj

/-- **Lemma 3(b)**, for 212212. -/
theorem lemma_three_b2 (h : DB.Smooth v) (hi : s2 v i) (hj : s2 v j) (g : i < j) : i+9 ≤ j := by
  by_contra! k
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt g
  have b := le_of_vw hj rfl (by omega)
  refine three_b2 (t+1) (mem_range.2 (by omega)) (by omega) _
    (vw_gr h (i := i) (l := t+1+6) (by omega)) ⟨?_,?_⟩
  · unfold s2; rw [vw_vw (by omega)]; exact hi
  · unfold s2; rw [vw_vw (by omega)]; exact hj

/-- **Lemma 3(c).** -/
theorem lemma_three_c (h : DB.Smooth v) (hi : s1 v i) (hj : s1 v (i+9)) (g : i+2 ≤ j)
    (g' : j ≤ i+7) : ¬ s2 v j := by
  intro k
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  have b := le_of_vw hj rfl (by omega)
  refine three_c0 _ (vw_gr h (i := i) (l := 15) (by omega)) ?_ ?_ t (mem_range.2 (by omega))
    (by omega) ?_
  · unfold s1; rw [vw_vw (by omega)]; exact hi
  · unfold s1; rw [vw_vw (by omega)]; exact hj
  · unfold s2; rw [vw_vw (by omega)]; exact k

/-- **Lemma 3(d)**: the squares 121121 that start at s charge the letters s-2, …, s+7, the squares
212212 the letters s, …, s+5; every letter j is charged by at most two squares. -/
theorem lemma_three_d (h : DB.Smooth v) (N j : ℕ) :
    ((Finset.range N).filter fun s => s1 v s ∧ s ≤ j+2 ∧ j < s+8).card+
    ((Finset.range N).filter fun s => s2 v s ∧ s ≤ j ∧ j < s+6).card ≤ 2 := by
  set A := (Finset.range N).filter fun s => s1 v s ∧ s ≤ j+2 ∧ j < s+8 with hA
  set B := (Finset.range N).filter fun s => s2 v s ∧ s ≤ j ∧ j < s+6 with hB
  have a {s : ℕ} (q : s ∈ A) := (Finset.mem_filter.1 q).2
  have b {s : ℕ} (q : s ∈ B) := (Finset.mem_filter.1 q).2
  have B1 : B.card ≤ 1 := by
    rw [Finset.card_le_one]; intro s hs t ht
    by_contra g
    have := b hs; have := b ht
    obtain g | g := Nat.lt_or_gt_of_ne g
    · have := lemma_three_b2 h (b hs).1 (b ht).1 g; omega
    · have := lemma_three_b2 h (b ht).1 (b hs).1 g; omega
  obtain e | ⟨t,ht⟩ := B.eq_empty_or_nonempty
  · rw [e,Finset.card_empty]
    by_contra g
    obtain ⟨x,hx,y,hy,z,hz,n1,n2,n3⟩ := Finset.two_lt_card.1 (show 2 < A.card by omega)
    have ax := a hx; have ay := a hy; have az := a hz
    have p1 := fun g => lemma_three_b1 h ax.1 ay.1 g
    have p2 := fun g => lemma_three_b1 h ay.1 ax.1 g
    have p3 := fun g => lemma_three_b1 h ax.1 az.1 g
    have p4 := fun g => lemma_three_b1 h az.1 ax.1 g
    have p5 := fun g => lemma_three_b1 h ay.1 az.1 g
    have p6 := fun g => lemma_three_b1 h az.1 ay.1 g
    omega
  · have : A.card ≤ 1 := by
      rw [Finset.card_le_one]
      have key {s r : ℕ} (hs : s ∈ A) (hr : r ∈ A) (g : s < r) : False := by
        have as := a hs; have ar := a hr; have bt := b ht
        have := lemma_three_b1 h as.1 ar.1 g
        obtain rfl : r = s+9 := by omega
        exact lemma_three_c h as.1 ar.1 (by omega) (by omega) bt.1
      intro s hs r hr
      by_contra g
      obtain g | g := Nat.lt_or_gt_of_ne g
      · exact key hs hr g
      · exact key hr hs g
    omega

/-- A bad triple that cannot be merged is in a square. -/
lemma bad_square1 : ∀ w ∈ gr 9, vw w 3 3 = [false,true,false] ∧ ¬ vw w 6 3 = [false,true,true] ∧
    ¬ vw w 0 3 = [true,true,false] → s1 w 3 ∨ s1 w 0 := by decide +kernel
lemma bad_square2 : ∀ w ∈ gr 9, vw w 3 3 = [true,false,true] ∧ ¬ vw w 6 3 = [true,false,false] ∧
    ¬ vw w 0 3 = [false,false,true] → s2 w 3 ∨ s2 w 0 := by decide +kernel

lemma triples : ∀ w ∈ gr 3, w ∈ [[false,false,true],[false,true,true],[true,false,false],
    [true,true,false]] ∨ w = [false,true,false] ∨ w = [true,false,true] := by decide +kernel

end Kol.Oh
#print axioms Kol.Oh.lemma_three_d
