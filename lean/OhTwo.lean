import OhSq

/-!
# one-height, §4: Theorem 2

The three cuttings into triples are summed at once: every place of the row is the start of one
triple. `cD i` is what the merging of a bad triple moves over the border between the triple at i and
the triple at i+3, and the sum of these terms telescopes. `ch` counts the charged letters.
-/

namespace Kol.Oh
open List Kol.Lc Kol.Lc.Cut Kol.FS

/-- The first letters at the place i. -/
noncomputable def st (v : List Bool) (y : Ray) (i : ℕ) : Ray := cr (v.take i) y

section
variable (n : ℕ) (v : List Bool) (y : Ray)

/-- Discrepancy below the first i letters. -/
noncomputable def PD (i : ℕ) : ℝ := D n (v.take i) y
/-- Length below the first i letters. -/
noncomputable def PM (i : ℕ) : ℝ := M n (v.take i) y

lemma take_vw (i l : ℕ) : v.take (i+l) = v.take i++vw v i l := take_add

lemma PD_add (i l : ℕ) : PD n v y (i+l) = PD n v y i+D n (vw v i l) (st v y i) := by
  unfold PD st; rw [take_vw,D_app]
lemma PM_add (i l : ℕ) : PM n v y (i+l) = PM n v y i+M n (vw v i l) (st v y i) := by
  unfold PM st; rw [take_vw,M_app]
lemma st_add (i l : ℕ) : st v y (i+l) = cr (vw v i l) (st v y i) := by
  unfold st; rw [take_vw,cr_append]
lemma PM_mono {i j : ℕ} (h : i ≤ j) : PM n v y i ≤ PM n v y j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [PM_add]; linarith [M_nonneg n (vw v i l) (st v y i)]
lemma PM_nonneg (i : ℕ) : 0 ≤ PM n v y i := M_nonneg _ _ _
lemma PM_le (i l : ℕ) : PM n v y (i+l) ≤ PM n v y i+l*2^n := by
  rw [PM_add]
  have a := M_le n (vw v i l) (st v y i)
  have b : ((vw v i l).length : ℝ) ≤ l := by exact_mod_cast length_take_le _ _
  have := mul_le_mul_of_nonneg_right b (show (0 : ℝ) ≤ 2^n by positivity)
  linarith
lemma PD_le (i l : ℕ) : |PD n v y (i+l)-PD n v y i| ≤ l*2^n := by
  have a := D_le_M n (vw v i l) (st v y i)
  have b := PM_le n v y i l
  rw [PM_add] at b
  rw [PD_add,add_sub_cancel_left]; linarith

/-- The triple at i is bad and is merged with the triple after it. -/
def Rt (i : ℕ) : Prop := (vw v i 3 = [false,true,false] ∧ vw v (i+3) 3 = [false,true,true]) ∨
  (vw v i 3 = [true,false,true] ∧ vw v (i+3) 3 = [true,false,false])
/-- The triple at i+3 is bad and is merged with the triple at i. -/
def Lt (i : ℕ) : Prop := ((vw v (i+3) 3 = [false,true,false] ∧ vw v i 3 = [true,true,false]) ∨
  (vw v (i+3) 3 = [true,false,true] ∧ vw v i 3 = [false,false,true])) ∧ ¬ Rt v (i+3)

open Classical in
/-- What is moved over the border between i and i+3, for a prefix sum P. -/
noncomputable def cm (P : ℕ → ℝ) (i : ℕ) : ℝ :=
  if Rt v i then P (i+6)-P (i+3) else if Lt v i then P i-P (i+3) else 0

/-- The sum for the triple at i+3, after the merging. -/
noncomputable def XX (P : ℕ → ℝ) (i : ℕ) : ℝ := P (i+6)-P (i+3)+cm v P (i+3)-cm v P i

open Classical in
/-- The letters charged by the triple at i+5. -/
noncomputable def ch (P : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if s1 v (i+5) then P (i+13)-P (i+8) else 0)+(if s1 v (i+2) then P (i+5)-P i else 0)+
  ((if s2 v (i+5) then P (i+11)-P (i+8) else 0)+if s2 v (i+2) then P (i+5)-P (i+2) else 0)
end

variable {n : ℕ} {v : List Bool} {y : Ray}

lemma PD_vw {i l : ℕ} : PD n v y (i+l)-PD n v y i = D n (vw v i l) (st v y i) := by
  rw [PD_add,add_sub_cancel_left]
lemma PM_vw {i l : ℕ} : PM n v y (i+l)-PM n v y i = M n (vw v i l) (st v y i) := by
  rw [PM_add,add_sub_cancel_left]

lemma vw_add (i a b : ℕ) : vw v i (a+b) = vw v i a++vw v (i+a) b := by
  unfold vw; rw [take_add,drop_drop]

lemma tile_step {i l : ℕ} (h : Tl 3 (vw v i l)) :
    |PD n v y (i+l)-PD n v y i| ≤ del (3+n)*(PM n v y (i+l)-PM n v y i) := by
  rw [PD_vw,PM_vw]; exact tl_bound h n _

lemma ch_nonneg (q : ℕ) : 0 ≤ ch v (PM n v y) q := by
  have h (i l : ℕ) := PM_mono n v y (Nat.le_add_right i l)
  have h1 := h (q+8) 5
  have h2 := h q 5
  have h3 := h (q+8) 3
  have h4 := h (q+2) 3
  unfold ch
  refine add_nonneg (add_nonneg ?_ ?_) (add_nonneg ?_ ?_) <;> split_ifs <;>
    first | exact le_rfl | exact sub_nonneg.2 (by assumption)

lemma vw5 {i : ℕ} (h : DB.Smooth v) (hl : i+8 < v.length) (h1 : s1 v i) : ∃ a b,
    vw v (i+3) 5 = [false,true,false,a,b] ∧ [false,a,b] ≠ [false,false,false] := by
  have e := vw_vw (v := v) (i := 6) (j := 3) (l := 3) (by omega) i
  rw [show vw v i 6 = _ from h1] at e
  have g : (vw v (i+6) 2).length = 2 := vw_len (by omega)
  have e2 := vw_add (v := v) (i+3) 3 2
  rw [← e,show i+3+3 = i+6 by omega] at e2
  obtain ⟨a,b,hab⟩ := length_eq_two.1 g
  rw [hab] at e2
  refine ⟨a,b,e2,fun c => ?_⟩
  simp only [cons.injEq,true_and,and_true] at c
  obtain ⟨rfl,rfl⟩ := c
  have := ok_of (vw_smooth h (i+3) 5)
  rw [show vw v (i+3) 5 = _ from e2] at this
  revert this; decide

lemma vw5' {i : ℕ} (h : DB.Smooth v) (h1 : s1 v (i+2)) : ∃ a b,
    vw v i 5 = [b,a,false,true,false] ∧ [false,a,b] ≠ [false,false,false] := by
  have hl := le_of_vw h1 rfl (by omega)
  have e := vw_vw (v := v) (i := 6) (j := 0) (l := 3) (by omega) (i+2)
  rw [show vw v (i+2) 6 = _ from h1] at e
  have g : (vw v i 2).length = 2 := vw_len (by omega)
  have e2 := vw_add (v := v) i 2 3
  rw [show vw v (i+2) 3 = _ from e.symm] at e2
  obtain ⟨b,a,hab⟩ := length_eq_two.1 g
  rw [hab] at e2
  refine ⟨a,b,e2,fun c => ?_⟩
  simp only [cons.injEq,true_and,and_true] at c
  obtain ⟨rfl,rfl⟩ := c
  have := ok_of (vw_smooth h i 5)
  rw [show vw v i 5 = _ from e2] at this
  revert this; decide

lemma half {i a : ℕ} {w : List Bool} (h : vw v i 6 = w) (g : a = i) : vw v a 3 = w.take 3 ∧
    vw v (a+3) 3 = w.drop 3 := by
  subst g h
  constructor
  · rw [vw,vw,take_take]; rfl
  · unfold vw; rw [drop_take,drop_drop]

/-- The inequality for one triple. -/
lemma one_triple (h : DB.Smooth v) {q : ℕ} (hq : q+14 ≤ v.length) :
    |XX v (PD n v y) (q+2)| ≤ del (3+n)*(XX v (PM n v y) (q+2)+2*ch v (PM n v y) q) := by
  have d0 := del_nonneg (3+n)
  have c0 := mul_nonneg d0 (ch_nonneg (n := n) (v := v) (y := y) q)
  have T := triples _ (vw_gr h (i := q+5) (l := 3) (by omega))
  unfold XX cm
  simp only [show q+2+6 = q+8 by omega,show q+2+3 = q+5 by omega,
    show q+5+6 = q+11 by omega]
  obtain T | T := T
  · -- a tile
    have b := tile_step (n := n) (v := v) (y := y) (i := q+5) (l := 3)
      (W_three.2 (by revert T; generalize vw v (q+5) 3 = w; revert w; simp))
    rw [show q+5+3 = q+8 by omega] at b
    have r : ¬ Rt v (q+5) := by
      rintro (⟨e,-⟩ | ⟨e,-⟩) <;> · rw [e] at T; revert T; decide
    have l : ¬ Lt v (q+2) := by
      rintro ⟨⟨e,-⟩ | ⟨e,-⟩,-⟩ <;> · rw [show q+2+3 = q+5 by omega] at e; rw [e] at T; revert T; decide
    simp only [r,l,ite_false]
    by_cases r' : Rt v (q+2)
    · have l' : ¬ Lt v (q+5) := by
        rintro ⟨⟨-,e⟩ | ⟨-,e⟩,-⟩ <;> obtain ⟨-,e'⟩ | ⟨-,e'⟩ := r' <;>
        · rw [show q+2+3 = q+5 by omega,e] at e'; exact absurd e' (by decide)
      simp only [r',l',ite_true,ite_false]
      rw [show PD n v y (q+8)-PD n v y (q+5)+0-(PD n v y (q+8)-PD n v y (q+5)) = 0 by ring,
        abs_zero]
      linarith
    · simp only [r',ite_false]
      by_cases l' : Lt v (q+5)
      · simp only [l',ite_true]
        rw [show PD n v y (q+8)-PD n v y (q+5)+(PD n v y (q+5)-PD n v y (q+8))-0 = 0 by ring,
          abs_zero]
        linarith
      · simp only [l',ite_false]
        rw [add_zero,sub_zero]; linarith
  · -- a bad triple
    have l' : ¬ Lt v (q+5) := by
      rintro ⟨⟨-,e⟩ | ⟨-,e⟩,-⟩ <;> · rw [e] at T; revert T; decide
    have r' : ¬ Rt v (q+2) := by
      rintro (⟨-,e⟩ | ⟨-,e⟩) <;> · rw [show q+2+3 = q+5 by omega] at e; rw [e] at T; revert T; decide
    simp only [l',r',ite_false]
    by_cases r : Rt v (q+5)
    · have l : ¬ Lt v (q+2) := fun g => g.2 r
      simp only [r,l,ite_true,ite_false]
      have b := tile_step (n := n) (v := v) (y := y) (i := q+5) (l := 6) (by
        rw [show 6 = 3+3 from rfl,vw_add]
        obtain ⟨e,e'⟩ | ⟨e,e'⟩ := r <;> · rw [e,e']; exact W_three.2 (by decide))
      rw [show q+5+6 = q+11 by omega] at b
      rw [show PD n v y (q+8)-PD n v y (q+5)+(PD n v y (q+11)-PD n v y (q+8))-0 =
        PD n v y (q+11)-PD n v y (q+5) by ring]
      linarith
    simp only [r,ite_false]
    by_cases l : Lt v (q+2)
    · simp only [l,ite_true]
      have b := tile_step (n := n) (v := v) (y := y) (i := q+2) (l := 6) (by
        rw [show 6 = 3+3 from rfl,vw_add]
        obtain ⟨⟨e,e'⟩ | ⟨e,e'⟩,-⟩ := l <;> · rw [e,e']; exact W_three.2 (by decide))
      rw [show q+2+6 = q+8 by omega] at b
      rw [show PD n v y (q+8)-PD n v y (q+5)+0-(PD n v y (q+2)-PD n v y (q+5)) =
        PD n v y (q+8)-PD n v y (q+2) by ring]
      linarith
    simp only [l,ite_false]
    rw [add_zero,sub_zero,add_zero,sub_zero]
    have h1 := PM_mono n v y (show q+8 ≤ q+13 by omega)
    have h2 := PM_mono n v y (show q ≤ q+5 by omega)
    have h3 := PM_mono n v y (show q+8 ≤ q+11 by omega)
    have h4 := PM_mono n v y (show q+2 ≤ q+5 by omega)
    have W := vw_gr h (i := q+2) (l := 9) (by omega)
    have w3 := vw_vw (v := v) (i := 9) (j := 3) (l := 3) (by omega) (q+2)
    have w6 := vw_vw (v := v) (i := 9) (j := 6) (l := 3) (by omega) (q+2)
    have w0 := vw_vw (v := v) (i := 9) (j := 0) (l := 3) (by omega) (q+2)
    have z3 := vw_vw (v := v) (i := 9) (j := 3) (l := 6) (by omega) (q+2)
    have z0 := vw_vw (v := v) (i := 9) (j := 0) (l := 6) (by omega) (q+2)
    rw [show q+2+3 = q+5 by omega] at w3 z3
    rw [show q+2+6 = q+5+3 by omega] at w6
    rw [show q+2+0 = q+2 by omega] at w0 z0
    have nl : ¬ ((vw v (q+5) 3 = [false,true,false] ∧ vw v (q+2) 3 = [true,true,false]) ∨
        (vw v (q+5) 3 = [true,false,true] ∧ vw v (q+2) 3 = [false,false,true])) :=
      fun g => l ⟨g,r⟩
    -- it suffices to bound by one of the four charges
    have fin {a b c : ℝ} (e1 : a ≤ del (3+n)*(b+2*c)) (e2 : c ≤ ch v (PM n v y) q) :
        a ≤ del (3+n)*(b+2*ch v (PM n v y) q) :=
      e1.trans (mul_le_mul_of_nonneg_left (by linarith) d0)
    have eD : PD n v y (q+8)-PD n v y (q+5) = D n (vw v (q+5) 3) (st v y (q+5)) := PD_vw (l := 3)
    have eM : PM n v y (q+8)-PM n v y (q+5) = M n (vw v (q+5) 3) (st v y (q+5)) := PM_vw (l := 3)
    have s8 : st v y (q+8) = cr (vw v (q+5) 3) (st v y (q+5)) := st_add v y (q+5) 3
    rw [eD,eM]
    obtain T | T := T
    · obtain S | S := bad_square1 _ W ⟨w3.trans T,fun g => r (.inl ⟨T,w6.symm.trans g⟩),
        fun g => nl (.inl ⟨T,w0.symm.trans g⟩)⟩
      · have S : s1 v (q+5) := z3.symm.trans S
        obtain ⟨a,b,e,ne⟩ := vw5 h (by omega) S
        rw [T] at s8 ⊢
        have k := lemma_two_a n (st v y (q+5)) ne
        rw [← s8,← e] at k
        refine fin k ?_
        rw [show q+5+3 = q+8 by omega,← PM_vw (l := 5)]
        unfold ch
        split_ifs <;> linarith
      · have S : s1 v (q+2) := z0.symm.trans S
        obtain ⟨a,b,e,ne⟩ := vw5' h S
        have k := lemma_two_a' n (st v y q) ne
        rw [← e,← st_add] at k
        rw [T]
        refine fin k ?_
        rw [← PM_vw (l := 5)]
        unfold ch
        split_ifs <;> linarith
    · obtain S | S := bad_square2 _ W ⟨w3.trans T,fun g => r (.inr ⟨T,w6.symm.trans g⟩),
        fun g => nl (.inr ⟨T,w0.symm.trans g⟩)⟩
      · have S : s2 v (q+5) := z3.symm.trans S
        have e := (half S rfl).2
        change vw v (q+5+3) 3 = [true,false,true] at e
        rw [T] at s8 ⊢
        have k := lemma_two_b n (st v y (q+5))
        rw [← s8] at k
        refine fin k ?_
        rw [← e,show q+5+3 = q+8 by omega,← PM_vw (l := 3)]
        unfold ch
        split_ifs <;> linarith
      · have S : s2 v (q+2) := z0.symm.trans S
        have e := (half S rfl).1
        change vw v (q+2) 3 = [true,false,true] at e
        have k := lemma_two_b' n (st v y (q+2))
        rw [T]
        rw [← e,← st_add,show q+2+3 = q+5 by omega] at k
        rw [e] at k
        refine fin k ?_
        rw [← e,← PM_vw (l := 3)]
        unfold ch
        split_ifs <;> linarith

/-! ### Sums over all places -/

lemma tele (f : ℕ → ℝ) (N : ℕ) : ∑ q ∈ Finset.range N, (f (q+3)-f q) =
    f N+f (N+1)+f (N+2)-(f 0+f 1+f 2) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,ih]; ring

lemma cm_abs (i : ℕ) : |cm v (PD n v y) i| ≤ 3*2^n := by
  have a := PD_le n v y i 3
  have b := PD_le n v y (i+3) 3
  push_cast at a b
  rw [show i+3+3 = i+6 by omega] at b
  unfold cm
  split_ifs
  · exact b
  · rw [abs_sub_comm]; exact a
  · rw [abs_zero]; positivity

lemma cm_M (i : ℕ) : cm v (PM n v y) i ≤ PM n v y (i+6)-PM n v y (i+3) ∧
    PM n v y i-PM n v y (i+3) ≤ cm v (PM n v y) i := by
  have a := PM_mono n v y (show i ≤ i+3 by omega)
  have b := PM_mono n v y (show i+3 ≤ i+6 by omega)
  unfold cm
  split_ifs <;> constructor <;> linarith

lemma sum_D {L : ℕ} (N : ℕ) (hN : N+13 = L) :
    3*|PD n v y L| ≤ |∑ q ∈ Finset.range N, XX v (PD n v y) (q+2)|+57*2^n := by
  have t1 := tele (fun q => PD n v y (q+5)) N
  have t2 := tele (fun q => cm v (PD n v y) (q+2)) N
  have e : ∑ q ∈ Finset.range N, XX v (PD n v y) (q+2) =
      ∑ q ∈ Finset.range N, (PD n v y (q+3+5)-PD n v y (q+5))+
      ∑ q ∈ Finset.range N, (cm v (PD n v y) (q+3+2)-cm v (PD n v y) (q+2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold XX
    rw [show q+2+6 = q+3+5 by omega,show q+2+3 = q+5 by omega,show q+3+2 = q+5 by omega]; ring
  rw [t1,t2] at e
  subst hN
  have z : PD n v y 0 = 0 := by unfold PD; rw [take_zero,D_nil]
  have p1 := PD_le n v y 0 5
  have p2 := PD_le n v y 0 6
  have p3 := PD_le n v y 0 7
  have p4 := PD_le n v y (N+5) 8
  have p5 := PD_le n v y (N+6) 7
  have p6 := PD_le n v y (N+7) 6
  have c1 := cm_abs (n := n) (v := v) (y := y) (N+2)
  have c2 := cm_abs (n := n) (v := v) (y := y) (N+1+2)
  have c3 := cm_abs (n := n) (v := v) (y := y) (N+2+2)
  have c4 := cm_abs (n := n) (v := v) (y := y) (0+2)
  have c5 := cm_abs (n := n) (v := v) (y := y) (1+2)
  have c6 := cm_abs (n := n) (v := v) (y := y) (2+2)
  have ab := abs_le.1 (le_refl |∑ q ∈ Finset.range N, XX v (PD n v y) (q+2)|)
  rw [z,sub_zero] at p1 p2 p3
  simp only [Nat.add_assoc,Nat.reduceAdd,abs_le,Nat.cast_ofNat] at *
  suffices |3*PD n v y (N+13)| ≤ |∑ q ∈ Finset.range N, XX v (PD n v y) (q+2)|+57*2^n by
    rwa [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
  rw [abs_le]
  constructor <;> linarith [p1.1,p1.2,p2.1,p2.2,p3.1,p3.2,p4.1,p4.2,p5.1,p5.2,p6.1,p6.2,c1.1,c1.2,
    c2.1,c2.2,c3.1,c3.2,c4.1,c4.2,c5.1,c5.2,c6.1,c6.2,ab.1,ab.2]

lemma sum_M {L : ℕ} (N : ℕ) (hN : N+13 = L) :
    ∑ q ∈ Finset.range N, XX v (PM n v y) (q+2) ≤ 3*PM n v y L := by
  have t1 := tele (fun q => PM n v y (q+5)) N
  have t2 := tele (fun q => cm v (PM n v y) (q+2)) N
  have e : ∑ q ∈ Finset.range N, XX v (PM n v y) (q+2) =
      ∑ q ∈ Finset.range N, (PM n v y (q+3+5)-PM n v y (q+5))+
      ∑ q ∈ Finset.range N, (cm v (PM n v y) (q+3+2)-cm v (PM n v y) (q+2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold XX
    rw [show q+2+6 = q+3+5 by omega,show q+2+3 = q+5 by omega,show q+3+2 = q+5 by omega]; ring
  rw [t1,t2] at e
  subst hN
  have m {a b : ℕ} (h : a ≤ b) := PM_mono n v y h
  have a1 := m (show N+8 ≤ N+13 by omega)
  have a2 := m (show N+9 ≤ N+13 by omega)
  have a3 := m (show N+10 ≤ N+13 by omega)
  have b1 := PM_nonneg n v y 2
  have b2 := PM_nonneg n v y 3
  have b3 := PM_nonneg n v y 4
  have c1 := (cm_M (n := n) (v := v) (y := y) (N+2)).1
  have c2 := (cm_M (n := n) (v := v) (y := y) (N+1+2)).1
  have c3 := (cm_M (n := n) (v := v) (y := y) (N+2+2)).1
  have c4 := (cm_M (n := n) (v := v) (y := y) (0+2)).2
  have c5 := (cm_M (n := n) (v := v) (y := y) (1+2)).2
  have c6 := (cm_M (n := n) (v := v) (y := y) (2+2)).2
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  linarith

/-- A sum over an interval of letters, written as a sum over all letters. -/
lemma as_sum (P : ℕ → ℝ) {a b L : ℕ} (h : a ≤ b) (hb : b ≤ L) :
    P b-P a = ∑ j ∈ Finset.range L, if a ≤ j ∧ j < b then P (j+1)-P j else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_Ico_sub P h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j; simp only [Finset.mem_Ico,Finset.mem_filter,Finset.mem_range]; omega

/-- **Lemma 3(d)** summed: the charges are at most twice the length. -/
lemma sum_ch (h : DB.Smooth v) (N : ℕ) (hN : N+13 = v.length) :
    ∑ q ∈ Finset.range N, ch v (PM n v y) q ≤ 2*PM n v y v.length := by
  classical
  set P := PM n v y with hP
  set L := v.length
  -- the four kinds of charges at the letter j
  let c1 (j q : ℕ) : Prop := s1 v (q+5) ∧ q+8 ≤ j ∧ j < q+13
  let c2 (j q : ℕ) : Prop := s1 v (q+2) ∧ q ≤ j ∧ j < q+5
  let c3 (j q : ℕ) : Prop := s2 v (q+5) ∧ q+8 ≤ j ∧ j < q+11
  let c4 (j q : ℕ) : Prop := s2 v (q+2) ∧ q+2 ≤ j ∧ j < q+5
  have one {p : Prop} [Decidable p] {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) :
      (if p then P b-P a else 0) =
        ∑ j ∈ Finset.range L, if p ∧ a ≤ j ∧ j < b then P (j+1)-P j else 0 := by
    by_cases hp : p
    · simp only [hp,ite_true,true_and]; exact as_sum P hab hb
    · simp only [hp,ite_false,false_and,Finset.sum_const_zero]
  have e1 : ∑ q ∈ Finset.range N, ch v P q = ∑ j ∈ Finset.range L, (P (j+1)-P j)*
      ((((Finset.range N).filter (c1 j)).card+((Finset.range N).filter (c2 j)).card+
        (((Finset.range N).filter (c3 j)).card+((Finset.range N).filter (c4 j)).card) : ℕ) : ℝ) := by
    have : ∀ q ∈ Finset.range N, ch v P q = ∑ j ∈ Finset.range L,
        ((if c1 j q then P (j+1)-P j else 0)+(if c2 j q then P (j+1)-P j else 0)+
        ((if c3 j q then P (j+1)-P j else 0)+if c4 j q then P (j+1)-P j else 0)) := by
      intro q hq
      have := Finset.mem_range.1 hq
      unfold ch
      rw [one (show q+8 ≤ q+13 by omega) (by omega),one (show q ≤ q+5 by omega) (by omega),
        one (show q+8 ≤ q+11 by omega) (by omega),one (show q+2 ≤ q+5 by omega) (by omega),
        ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl this,Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    push_cast; ring
  have cnt (j : ℕ) : ((Finset.range N).filter (c1 j)).card+((Finset.range N).filter (c2 j)).card+
      (((Finset.range N).filter (c3 j)).card+((Finset.range N).filter (c4 j)).card) ≤ 2 := by
    refine le_trans ?_ (lemma_three_d h (N+5) j)
    have join {A B T : Finset ℕ} (hA : ∀ q ∈ A, q+5 ∈ T) (hB : ∀ q ∈ B, q+2 ∈ T)
        (hAB : ∀ q ∈ A, ∀ r ∈ B, q+5 ≠ r+2) : A.card+B.card ≤ T.card := by
      rw [← Finset.card_image_of_injective A (add_left_injective 5),
        ← Finset.card_image_of_injective B (add_left_injective 2),
        ← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_union,Finset.mem_image,Finset.mem_image] at hx
        obtain ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩ := hx
        exacts [hA q hq,hB q hq]
      · rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨r,hr,e⟩ := Finset.mem_image.1 hx'
        exact hAB q hq r hr e.symm
    refine add_le_add (join ?_ ?_ ?_) (join ?_ ?_ ?_)
    all_goals simp only [Finset.mem_filter,Finset.mem_range,c1,c2,c3,c4]
    · rintro q ⟨hq,g,g'⟩; exact ⟨by omega,g,by omega⟩
    · rintro q ⟨hq,g,g'⟩; exact ⟨by omega,g,by omega⟩
    · rintro q ⟨-,-,g⟩ r ⟨-,-,g'⟩; omega
    · rintro q ⟨hq,g,g'⟩; exact ⟨by omega,g,by omega⟩
    · rintro q ⟨hq,g,g'⟩; exact ⟨by omega,g,by omega⟩
    · rintro q ⟨-,-,g⟩ r ⟨-,-,g'⟩; omega
  have z : P 0 = 0 := by rw [hP]; unfold PM; rw [take_zero,M_nil]
  have tot : P L = ∑ j ∈ Finset.range L, (P (j+1)-P j) := by
    rw [Finset.sum_range_sub,z,sub_zero]
  rw [e1,tot,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt j)
    (sub_nonneg.2 (PM_mono n v y (Nat.le_succ j)))

/-- The bound for a word of the row n levels above. -/
theorem row_bound (h : DB.Smooth v) (n : ℕ) (y : Ray) :
    3*|D n v y| ≤ 7*del (3+n)*M n v y+57*2^n := by
  have d0 := del_nonneg (3+n)
  have p : (0 : ℝ) < 2^n := by positivity
  by_cases hl : v.length < 13
  · have a := (D_le_M n v y).trans (M_le n v y)
    have : (v.length : ℝ) ≤ 13 := by exact_mod_cast hl.le
    have := mul_le_mul_of_nonneg_right this p.le
    have := mul_nonneg d0 (M_nonneg n v y)
    linarith
  obtain ⟨N,hN⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hl)
  have a := sum_D (n := n) (v := v) (y := y) N hN.symm
  have b := sum_M (n := n) (v := v) (y := y) N hN.symm
  have c := sum_ch (n := n) (y := y) h N hN.symm
  have e1 : PD n v y v.length = D n v y := by unfold PD; rw [take_length]
  have e2 : PM n v y v.length = M n v y := by unfold PM; rw [take_length]
  have s : |∑ q ∈ Finset.range N, XX v (PD n v y) (q+2)| ≤ del (3+n)*
      (∑ q ∈ Finset.range N, XX v (PM n v y) (q+2)+2*∑ q ∈ Finset.range N, ch v (PM n v y) q) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum (a := (2 : ℝ)),← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq =>
      one_triple h (by have := Finset.mem_range.1 hq; omega)
  rw [e1] at a
  rw [e2] at b c
  have := mul_le_mul_of_nonneg_left (add_le_add b (mul_le_mul_of_nonneg_left c zero_le_two)) d0
  linarith

/-- **Theorem 2 (one height).** -/
theorem theorem_two {m : ℕ} {u : List Bool} (hm : 3 ≤ m) (hu : DB.Smooth u) :
    |(d u : ℝ)| ≤ 7/3*del m*u.length+3*2^m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  have d0 := del_nonneg (3+n)
  have p : (0 : ℝ) < 2^n := by positivity
  have e : (2 : ℝ)^(3+n) = 8*2^n := by rw [pow_add]; norm_num
  rw [e]
  have q := mul_nonneg d0 (Nat.cast_nonneg (α := ℝ) u.length)
  obtain h | ⟨v,z,hv,h1,h4⟩ := above hu n
  · linarith [DZ.Ray.abs_dR u]
  · linarith [row_bound hv n z,mul_le_mul_of_nonneg_left h1 d0]

end Kol.Oh
#print axioms Kol.Oh.theorem_two
