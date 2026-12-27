import RankProg
import RankRun
import ConstProg

/-! split-rank-drop: ranks of the expansion rows through row 24. -/
namespace Kol.RD
open List Kol.OM

lemma psum_spec (W : Array Bool) (m t : ℕ) (h : m ≤ W.size) :
    psum W m t = t+valsum (W.toList.take m) := by
  induction m generalizing t with
  | zero => simp [psum]; rfl
  | succ m ih =>
    have l : m < W.toList.length := by rw [Array.length_toList]; omega
    rw [psum,ih _ (by omega),take_add_one,valsum_append,List.getElem?_eq_getElem l,getD_list,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem l]
    cases W.toList[m] <;> simp [valsum,val] <;> omega

lemma letters_seg : letters.toList = seg 0 (P (2+33100)) := CP.gen_spec 33100

lemma letters_size : letters.size = P (2+33100) := by
  have := congrArg length letters_seg
  rwa [Array.length_toList,length_seg,Nat.sub_zero] at this

lemma cuts_checked : 49577 ≤ letters.size ∧ ∀ i < 25,
    psum letters (cuts.getD i 0) 0 = cuts.getD (i+1) 0 := by
  have h := run_cuts
  unfold cutsOk at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,all_eq_true,mem_range,beq_iff_eq] at h
  exact h

lemma cuts_le : ∀ i ≤ 25, cuts.getD i 0 ≤ 49577 := by decide

/-- The cuts of the table. -/
theorem cuts_eq : ∀ i ≤ 25, Kol.u i = cuts.getD i 0
  | 0, _ => rfl
  | i+1, h => by
    have z := cuts_checked.1
    have le := cuts_le i (by omega)
    rw [← cuts_checked.2 i (by omega),psum_spec _ _ _ (by omega),letters_seg,
      PL.seg_take (by rw [← letters_size]; omega),← cuts_eq i (by omega),zero_add]
    have := P_eq_add (Nat.zero_le (Kol.u i))
    rw [P_zero,zero_add] at this
    rw [zero_add,← this]
    exact Function.iterate_succ_apply' _ _ _

lemma extract_seg {a b : ℕ} (h : b ≤ 49577) (ab : a ≤ b) :
    (letters.extract a b).toList = seg a b := by
  have z := cuts_checked.1
  rw [Array.toList_extract,letters_seg,extract_eq_take_drop,PL.seg_drop,zero_add]
  have := PL.seg_take (a := a) (t := b-a) (b := P (2+33100)) (by rw [← letters_size]; omega)
  rwa [Nat.add_sub_cancel' ab] at this

lemma seg_ne {a b : ℕ} (h : a < b) : seg a b ≠ [] :=
  length_pos_iff.1 (by rw [length_seg]; omega)

/-- A line of a computed table, for a word of K. -/
lemma line {a b k r e n0 n1 n2 n3 : ℕ} {T : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (h : b ≤ 49577)
    (ab : a < b) (run : between a b k = T) (l : T[r]? = some (e,n0,n1,n2,n3)) :
    (InB r (seg a b) ↔ e ≤ b-a) ∧ count r (seg a b) (false,false) = n0 ∧
      count r (seg a b) (true,false) = n1 ∧ count r (seg a b) (false,true) = n2 ∧
      count r (seg a b) (true,true) = n3 := by
  rw [← run] at l
  have := table_spec (extract_seg h ab.le) (seg_ne ab) l
  rwa [length_seg] at this

/-- The row I_i. -/
def Row (i : ℕ) : List Bool := seg (Kol.u i) (Kol.u (i+1))
/-- The adjacent rows I_{i-1} I_i. -/
def Two (i : ℕ) : List Bool := seg (Kol.u (i-1)) (Kol.u (i+1))

/-- Ranks plus one of the rows 0 to 20, and of the pairs of rows ending there. -/
def single : List ℕ := [0,0,1,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4,4,4]
def double : List ℕ := [0,1,1,1,1,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,4]

lemma one_spec {a b r : ℕ} (hb : b ≤ 49577) (ab : a < b)
    (h : (match r with
      | 0 => (table (letters.extract a b) 1).all fun t => decide ((letters.extract a b).size < t.1)
      | r+1 => exact r (table (letters.extract a b) (r+1)) (letters.extract a b).size) = true) :
    Rk r (seg a b) := by
  have e := extract_seg hb ab.le
  have size : (letters.extract a b).size = (seg a b).length := by rw [← e,Array.length_toList]
  rw [size] at h
  cases r with
  | zero =>
    have l : ∃ x, (table (letters.extract a b) 1)[0]? = some x := ⟨_,rfl⟩
    obtain ⟨⟨f,n0,n1,n2,n3⟩,l⟩ := l
    have t := table_spec e (seg_ne ab) l
    have := (all_eq_true.1 h) _ (mem_of_getElem? l)
    change ¬ InB 0 _
    rw [t.1]
    simpa using this
  | succ r => exact exact_spec e (seg_ne ab) h

lemma cuts_lt : ∀ i < 25, cuts.getD i 0 < cuts.getD (i+1) 0 := by decide
lemma cuts_lt2 : ∀ i < 24, cuts.getD i 0 < cuts.getD (i+1+1) 0 := by decide

/-- The rows 0 to 20 and the pairs of adjacent rows ending there. -/
theorem early : (∀ i < 21, Rk (single.getD i 0) (Row i)) ∧
    ∀ i, 1 ≤ i → i < 21 → Rk (double.getD i 0) (Two i) := by
  have h := run_small
  unfold small at h
  simp only [all_eq_true,mem_range,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  constructor
  · intro i hi
    rw [Row,cuts_eq i (by omega),cuts_eq (i+1) (by omega)]
    exact one_spec (cuts_le _ (by omega)) (cuts_lt i (by omega)) (h i hi).1
  · intro i i1 hi
    rw [Two,cuts_eq (i-1) (by omega),cuts_eq (i+1) (by omega)]
    refine one_spec (cuts_le _ (by omega)) ?_ ((h i hi).2.resolve_left (by omega))
    have := cuts_lt2 (i-1) (by omega)
    rwa [show i-1+1+1 = i+1 by omega] at this

/-- The rank is r, and the counts at threshold 3. -/
def Line (V : List Bool) (r n0 n1 n2 n3 : ℕ) : Prop := (InB r V ∧ ¬ InB (r+1) V) ∧
  count 3 V (false,false) = n0 ∧ count 3 V (true,false) = n1 ∧
  count 3 V (false,true) = n2 ∧ count 3 V (true,true) = n3

theorem cut_values : Kol.u 20 = 6526 ∧ Kol.u 21 = 9789 ∧ Kol.u 22 = 14688 ∧
    Kol.u 23 = 22029 ∧ Kol.u 24 = 33051 ∧ Kol.u 25 = 49577 :=
  ⟨cuts_eq 20 (by decide),cuts_eq 21 (by decide),cuts_eq 22 (by decide),
    cuts_eq 23 (by decide),cuts_eq 24 (by decide),cuts_eq 25 (by decide)⟩

/-- The table of the note. -/
theorem four_rows : Line (Row 21) 3 0 0 8 0 ∧ Line (Row 22) 4 0 10 126 0 ∧
    Line (Row 23) 3 0 0 0 0 ∧ Line (Row 24) 4 0 14 113 34 := by
  obtain ⟨-,c1,c2,c3,c4,c5⟩ := cut_values
  unfold Row
  simp only [Nat.reduceAdd,c1,c2,c3,c4,c5]
  have a3 := line (r := 3) (by decide) (by decide) run21 rfl
  have b3 := line (r := 3) (by decide) (by decide) run22 rfl
  have b4 := line (r := 4) (by decide) (by decide) run22 rfl
  have d3 := line (r := 3) (by decide) (by decide) run23 rfl
  have e3 := line (r := 3) (by decide) (by decide) run24 rfl
  have e4 := line (r := 4) (by decide) (by decide) run24 rfl
  exact ⟨⟨⟨a3.1.2 (by decide),no_next (Or.inr (Or.inl ⟨a3.2.2.1,a3.2.2.2.2⟩))⟩,a3.2⟩,
    ⟨⟨b4.1.2 (by decide),no_next (Or.inl ⟨b4.2.2.1,b4.2.2.2.1⟩)⟩,b3.2⟩,
    ⟨⟨d3.1.2 (by decide),no_next (Or.inl ⟨d3.2.2.1,d3.2.2.2.1⟩)⟩,d3.2⟩,
    ⟨⟨e4.1.2 (by decide),no_next (Or.inl ⟨e4.2.2.1,e4.2.2.2.1⟩)⟩,e3.2⟩⟩

/-- Zero pairs at threshold 4 in row 22, even with zero vector; none at threshold 3 in row 23. -/
theorem no_pairs : (∀ z, ¬ Pair 4 (Row 22) z) ∧ ∀ z, ¬ Pair 3 (Row 23) z := by
  obtain ⟨-,c1,c2,c3,c4,c5⟩ := cut_values
  unfold Row
  simp only [Nat.reduceAdd,c2,c3,c4]
  have a := line (r := 4) (by decide) (by decide) run22 rfl
  have b := line (r := 3) (by decide) (by decide) run23 rfl
  have gen {s : ℕ} {V : List Bool} (h : count s V (false,false) = 0 ∧ count s V (true,false) = 0 ∧
      count s V (false,true) = 0 ∧ count s V (true,true) = 0) (z : ℕ × ℕ) : ¬ Pair s V z := by
    intro p
    simp only [count_zero] at h
    obtain ⟨h0,h1,h2,h3⟩ := h
    have h0 := h0 z p
    have h1 := h1 z p
    have h2 := h2 z p
    have h3 := h3 z p
    generalize dv (slice V z.1 z.2) = v at h0 h1 h2 h3
    obtain ⟨_|_,_|_⟩ := v <;> simp_all
  exact ⟨gen a.2,gen b.2⟩

/-- The pairs of adjacent rows ending at rows 21 to 24 have rank 4. -/
theorem adjacent (i : ℕ) (h1 : 21 ≤ i) (h2 : i ≤ 24) : Rk 5 (Two i) := by
  obtain ⟨c0,c1,c2,c3,c4,c5⟩ := cut_values
  unfold Two
  obtain rfl|rfl|rfl|rfl : i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  all_goals simp only [Nat.reduceAdd,Nat.reduceSub,c0,c1,c2,c3,c4,c5]
  · have a := line (r := 4) (by decide) (by decide) run2021 rfl
    exact ⟨a.1.2 (by decide),no_next (Or.inl ⟨a.2.2.1,a.2.2.2.1⟩)⟩
  · have a := line (r := 4) (by decide) (by decide) run2122 rfl
    exact ⟨a.1.2 (by decide),no_next (Or.inl ⟨a.2.2.1,a.2.2.2.1⟩)⟩
  · have a := line (r := 4) (by decide) (by decide) run2223 rfl
    exact ⟨a.1.2 (by decide),no_next (Or.inl ⟨a.2.2.1,a.2.2.2.1⟩)⟩
  · have a := line (r := 4) (by decide) (by decide) run2324 rfl
    exact ⟨a.1.2 (by decide),no_next (Or.inl ⟨a.2.2.1,a.2.2.2.1⟩)⟩

lemma Rk.unique {V : List Bool} {r s : ℕ} (h : Rk r V) (h' : Rk s V) : r = s := by
  have key {r s : ℕ} (h : Rk r V) (h' : Rk s V) : r ≤ s := by
    by_contra! c
    obtain ⟨r,rfl⟩ : ∃ t, r = t+1 := ⟨r-1,by omega⟩
    have i := h.1.mono (by omega : s ≤ r)
    cases s with
    | zero => exact h' i
    | succ s => exact h'.2 i
  exact le_antisymm (key h h') (key h' h)

/-- Ranks plus one of all rows through 24. -/
def all1 : List ℕ := single ++ [4,5,4,5]
def all2 : List ℕ := double ++ [5,5,5,5]

theorem ranks : (∀ i < 25, Rk (all1.getD i 0) (Row i)) ∧
    ∀ i, 1 ≤ i → i < 25 → Rk (all2.getD i 0) (Two i) := by
  obtain ⟨a,b,c,d⟩ := four_rows
  constructor
  · intro i hi
    by_cases h : i < 21
    · rw [all1,getD_append _ _ _ _ (by exact h)]; exact early.1 i h
    · obtain rfl|rfl|rfl|rfl : i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
      exacts [a.1,b.1,c.1,d.1]
  · intro i i1 hi
    by_cases h : i < 21
    · rw [all2,getD_append _ _ _ _ (by exact h)]; exact early.2 i i1 h
    · have q : all2.getD i 0 = 5 := by
        obtain rfl|rfl|rfl|rfl : i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
        all_goals rfl
      rw [q]; exact adjacent i (by omega) (by omega)

/-- The first single-row decrease is from row 22 to row 23. -/
theorem first_drop : (∀ i < 22, ∀ r s, Rk r (Row i) → Rk s (Row (i+1)) → r ≤ s) ∧
    Rk 5 (Row 22) ∧ Rk 4 (Row 23) ∧ Rk 5 (Row 24) ∧
    ∀ i, 1 ≤ i → i < 24 → ∀ r s, Rk r (Two i) → Rk s (Two (i+1)) → r ≤ s := by
  refine ⟨fun i hi r s h h' => ?_,ranks.1 22 (by decide),ranks.1 23 (by decide),
    ranks.1 24 (by decide),fun i i1 hi r s h h' => ?_⟩
  · rw [h.unique (ranks.1 i (by omega)),h'.unique (ranks.1 (i+1) (by omega))]
    exact (by decide : ∀ i < 22, all1.getD i 0 ≤ all1.getD (i+1) 0) i hi
  · rw [h.unique (ranks.2 i i1 (by omega)),h'.unique (ranks.2 (i+1) (by omega) (by omega))]
    exact (by decide : ∀ i < 24, all2.getD i 0 ≤ all2.getD (i+1) 0) i hi

/-! ### The witnesses -/

lemma bodd_mod (n : ℕ) : n.bodd = decide (n%2 = 1) := by
  rw [Nat.mod_two_of_bodd]; cases n.bodd <;> rfl

lemma pair_spec {a b s i j l : ℕ} {v : Bool × Bool} (hb : b ≤ 49577) (l0 : 0 < l)
    (h : pair a b s i j l v = true) : i < j ∧ ∃ U, U.length = l ∧ InB s U ∧
      Occ U (seg a b) i ∧ Occ U (seg a b) j ∧ dv (slice (seg a b) i j) = v := by
  unfold pair at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨ij,jb⟩,eq⟩,v1⟩,v2⟩,rk⟩ := h
  have eU := extract_seg (a := a+i) (b := a+i+l) (by omega) (by omega)
  have eU' := extract_seg (a := a+j) (b := a+j+l) (by omega) (by omega)
  have eV := extract_seg (a := a+i) (b := a+j) (by omega) (by omega)
  rw [eV] at v1 v2
  have len : (seg (a+i) (a+i+l)).length = l := by rw [length_seg]; omega
  have ne : seg (a+i) (a+i+l) ≠ [] := seg_ne (by omega)
  refine ⟨ij,_,len,?_,(occ_iff ne).2 ?_,(occ_iff ne).2 ?_,?_⟩
  · split at rk
    · simp at rk
    · rename_i t q
      obtain ⟨e,n0,n1,n2,n3⟩ := t
      refine (table_spec eU ne q).1.2 ?_
      rw [← eU,Array.length_toList]
      simpa using rk
  · rw [len,PL.seg_drop,PL.seg_take (by omega)]
  · rw [len,PL.seg_drop,PL.seg_take (by omega),← eU',← eq,eU]
  · rw [slice_eq,PL.seg_drop,PL.seg_take (by omega),show a+i+(j-i) = a+j by omega,dv,bodd_mod,
      bodd_mod]
    refine Prod.ext ?_ ?_
    · rw [← v1]; exact (Bool.beq_eq_decide_eq _ _).symm
    · rw [← v2]; exact (Bool.beq_eq_decide_eq _ _).symm

/-- A common word of the given length and rank at least s, with return vector v. -/
def Wit (V : List Bool) (s i j l : ℕ) (v : Bool × Bool) : Prop :=
  i < j ∧ ∃ U, U.length = l ∧ InB s U ∧ Occ U V i ∧ Occ U V j ∧ dv (slice V i j) = v

theorem witnesses : Wit (Row 22) 3 350 6139 159 (true,false) ∧
    Wit (Row 22) 3 147 1084 206 (false,true) ∧ Wit (Row 23) 2 23 176 27 (true,false) ∧
    Wit (Row 23) 2 55 452 27 (false,true) := by
  obtain ⟨-,c1,c2,c3,c4,c5⟩ := cut_values
  unfold Row
  simp only [Nat.reduceAdd,c2,c3,c4]
  have h := run_pairs
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨p,q⟩,r⟩,s⟩ := h
  exact ⟨pair_spec (by decide) (by decide) p,pair_spec (by decide) (by decide) q,
    pair_spec (by decide) (by decide) r,pair_spec (by decide) (by decide) s⟩

/-- The two vectors in row 22 belong to odd distances, so the expansions start in opposite
colours. -/
theorem odd_distance (V : List Bool) {i j : ℕ} (h : i ≤ j) (hj : j ≤ V.length)
    (d : dv (slice V i j) = (true,false) ∨ dv (slice V i j) = (false,true)) :
    (j-i).bodd = true ∧ i.bodd ≠ j.bodd := by
  have l : (slice V i j).length = j-i := by rw [slice_eq,length_take,length_drop]; omega
  have c := count_false_add_count_true (slice V i j)
  have o : (j-i).bodd = true := by
    rw [← l,← c,Nat.bodd_add]
    unfold dv at d
    simp only [Prod.mk.injEq] at d
    rcases d with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> rfl
  refine ⟨o,fun e => ?_⟩
  have := congrArg Nat.bodd (Nat.add_sub_cancel' h)
  rw [Nat.bodd_add,o,e] at this
  revert this; cases j.bodd <;> decide

end Kol.RD
#print axioms Kol.RD.first_drop
#print axioms Kol.RD.no_pairs
#print axioms Kol.RD.witnesses
#print axioms Kol.RD.odd_distance
