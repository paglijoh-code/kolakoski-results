import CycVal
import CycHub
import CycCol
import CycThree
import CycSixRunA
import CycSixRunB
import CycSixRunC
import CycSixRunD
import CycSixRunE
import CycSixRunF

/-! different-means, Theorem 4: six sequences over {1,b} for b = 16(2k+1). -/
namespace Kol.Cy.Six
open Dat Finset Kol.Tw

lemma card641 : Nat.card (Fin 641) = 641 := Nat.card_fin 641

lemma cph' (x : Fin 641) : Six.cp.get (Six.cl.get x.val) = d.ph.get x.val :=
  Nat.eq_of_beq_eq_true (of_allN cph x.val x.isLt)

theorem other : ∀ i < d.c, ∃ y : ℕ, y < 641 ∧ d.ph.get y = i ∧ (Dat.z 641 d i).val ≠ y := by
  have a : ∀ i < 6, [0, 100, 199, 323, 426, 521].getD i 0 < 641 ∧ d.ph.get ([0, 100, 199, 323, 426, 521].getD i 0) = i ∧
      (Dat.z 641 d i).val ≠ [0, 100, 199, 323, 426, 521].getD i 0 := by decide +kernel
  exact fun i hi => ⟨_,a i hi⟩

theorem ok : Ok 641 d 36 :=
  ok_of (by decide) (by decide) (by decide) (by decide) kA kB kC seed other masks hubs phlt rfl

/-- The rows for b = 16+32u; true stands for b. -/
noncomputable def Yb (u : ℕ) : ℕ → ℕ → Bool :=
  Rb (d.sg (n := 641) u) 36 (Dat.z 641 d) fun x => d.big x.val

noncomputable def Y (u i : ℕ) : ℕ → ℕ := Row (d.sg (n := 641) u) (d.p u) 36 (Dat.z 641 d) i

lemma p_vl (u : ℕ) (x : Fin 641) : Dat.p d u x = vl (16+32*u) (d.big x.val) := by
  unfold Dat.p vl; rfl

lemma Yb_Y (u : ℕ) : (fun i r => vl (16+32*u) (Yb u i r)) = Y u := by
  funext i r; exact (p_vl u _).symm

/-- A cycle of six derivatives over {1,b} with the first letters b, 1, 1, 1, b, 1. -/
def Is (b : ℕ) (Y : ℕ → ℕ → ℕ) : Prop := (∀ i, Y (i+6) = Y i) ∧ (∀ i r, Y i r = 1 ∨ Y i r = b) ∧
  (∀ i, MA.IsD (Y (i+1)) (Y i)) ∧ Y 0 0 = b ∧ Y 1 0 = 1 ∧ Y 2 0 = 1 ∧ Y 3 0 = 1 ∧ Y 4 0 = b ∧
  Y 5 0 = 1

lemma is_Y (u : ℕ) : Is (16+32*u) (Y u) := by
  have e : ∀ i, Y u i 0 = d.p u (Dat.z 641 d i) := row_zero (ok.cyc u)
  refine ⟨fun i => row_of ?_,fun i r => Dat.p_two u _,(ok.cyc u).der,?_,?_,?_,?_,?_,?_⟩
  · unfold Dat.z
    rw [show (i+6)%d.c = i%d.c from Nat.add_mod_right i 6]
  all_goals rw [e]; rfl

lemma per6 {b : ℕ} {Y Y' : ℕ → ℕ → ℕ} (h : Is b Y) (h' : Is b Y') : ∀ i, Y i 0 = Y' i 0
  | 0 => h.2.2.2.1.trans h'.2.2.2.1.symm
  | 1 => h.2.2.2.2.1.trans h'.2.2.2.2.1.symm
  | 2 => h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1.symm
  | 3 => h.2.2.2.2.2.2.1.trans h'.2.2.2.2.2.2.1.symm
  | 4 => h.2.2.2.2.2.2.2.1.trans h'.2.2.2.2.2.2.2.1.symm
  | 5 => h.2.2.2.2.2.2.2.2.trans h'.2.2.2.2.2.2.2.2.symm
  | i+6 => by rw [h.1,h'.1]; exact per6 h h' i

theorem unique {b : ℕ} {Y Y' : ℕ → ℕ → ℕ} (h : Is b Y) (h' : Is b Y') : Y = Y' :=
  cycle_unique (by decide) h.1 h'.1 h.2.2.1 h'.2.2.1 h.2.1 h'.2.1 (per6 h h')

variable {u : ℕ} {f0 f1 f2 f3 f4 f5 : ℝ}

/-- f₁ < f₄ < f₅ < f₀ < 1/2 < f₃ < f₂ for all u. -/
theorem order (F0 : Fr 641 d u 36 0 f0) (F1 : Fr 641 d u 36 1 f1) (F2 : Fr 641 d u 36 2 f2)
    (F3 : Fr 641 d u 36 3 f3) (F4 : Fr 641 d u 36 4 f4) (F5 : Fr 641 d u 36 5 f5) :
    f1 < f4 ∧ f4 < f5 ∧ f5 < f0 ∧ f0 < 1/2 ∧ 1/2 < f3 ∧ f3 < f2 := by
  obtain ⟨a,b⟩ := sepr_iff sml or14
  obtain ⟨c,e⟩ := sepr_iff sml or45
  obtain ⟨a',b'⟩ := sepr_iff sml or50
  obtain ⟨c',e'⟩ := sepr_iff sml or03
  obtain ⟨a2,b2⟩ := sepr_iff sml or32
  have z := ok.lo cls sml cph' F0 c'
  have w := ok.up cls sml cph' F3 e'
  refine ⟨lt_of_sep (ok.lo cls sml cph' F1 a) (ok.up cls sml cph' F4 b),
    lt_of_sep (ok.lo cls sml cph' F4 c) (ok.up cls sml cph' F5 e),
    lt_of_sep (ok.lo cls sml cph' F5 a') (ok.up cls sml cph' F0 b'),?_,?_,
    lt_of_sep (ok.lo cls sml cph' F3 a2) (ok.up cls sml cph' F2 b2)⟩
  · norm_num [ev] at z; linarith
  · norm_num [ev] at w; linarith

/-! Part (c). -/

/-- The marks: 1 for the symbols below which the run does not return. -/
def mk (x : Fin 641) : ℕ := Six.qn.get (Six.cl.get x.val)

lemma mk_iff (x : Fin 641) : mk x = 0 ∨ mk x = 1 ∧ d.big x.val = true ∧
    (d.ph.get x.val = 1 ∨ d.ph.get x.val = 4) := by
  have a := of_allN mark x.val x.isLt
  unfold mk
  cases e : Nat.beq (Six.qn.get (Six.cl.get x.val)) 0 with
  | true => exact Or.inl (Nat.eq_of_beq_eq_true e)
  | false =>
    rw [e,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true (d.big _),Bool.or_eq_true] at a
    exact Or.inr ⟨Nat.eq_of_beq_eq_true a.1,a.2.1,a.2.2.imp Nat.eq_of_beq_eq_true
      Nat.eq_of_beq_eq_true⟩

variable (u) in
lemma ret_iff {i s : ℕ} (t : Yb u i s = true) (k : ℕ) :
    col (16+32*u) (sh (i+1) (Yb u)) (dn (16+32*u) (Yb u i) (s+1)) k =
      col (16+32*u) (sh (i+1) (Yb u)) (dn (16+32*u) (Yb u i) s) k ↔
    ¬ (k = 8 ∧ mk (xi (d.sg u) 36 (Dat.z 641 d) i s) = 1) := by
  have C := ok.cyc u
  unfold Yb
  rw [col_run C (p_vl u) (head_fst kA kB u),col_run C (p_vl u) (head_fst kA kB u),eq_comm]
  exact diff kA kB fper kF kO (C.adj i s) t k

variable (u) in
lemma ret_mk {i s : ℕ} (t : Yb u i s = true) : Ret (16+32*u) (Yb u) i s ↔
    mk (xi (d.sg u) 36 (Dat.z 641 d) i s) = 0 := by
  unfold Ret
  rw [funext_iff]
  constructor
  · intro q
    have a := (ret_iff u t 8).mp (q 8)
    rcases mk_iff (xi (d.sg u) 36 (Dat.z 641 d) i s) with c | c
    · exact c
    · exact absurd ⟨rfl,c.1⟩ a
  · intro q k
    exact (ret_iff u t k).mpr fun r => by omega

variable (u) in
lemma ph_xi (i s : ℕ) : d.ph.get (xi (d.sg u) 36 (Dat.z 641 d) i s).val = i%6 :=
  (mem_filter.mp ((ok.cyc u).xi_mem i s)).2

/-! Shares. -/

lemma ib_isb (u : ℕ) : (ib (d.p u) (d.a+d.t*u) : Fin 641 → ℝ) = fun x => (isb d x : ℝ) := by
  funext x
  have e : d.a+d.t*u ≠ 1 := by change 16+32*u ≠ 1; omega
  unfold ib isb Dat.p
  cases d.big x.val <;> simp [e.symm]

lemma isb_01 (x : Fin 641) : (0:ℝ) ≤ isb d x ∧ (isb d x : ℝ) ≤ 1 := by
  unfold isb; split <;> norm_num

lemma mk_01 (x : Fin 641) : (0:ℝ) ≤ mk x ∧ (mk x : ℝ) ≤ 1 := by
  rcases mk_iff x with e | e
  · rw [e]; norm_num
  · rw [e.1]; norm_num

/-- A mark that occurs in the phase i has a positive mean. -/
lemma mean_pos {i : ℕ} {g : ℝ} (G : Mean (d.sg u) 36 (A 641 d) i (fun x => (mk x : ℝ)) g)
    (x0 : Fin 641) (h0 : d.ph.get x0.val = i%d.c) (m0 : mk x0 = 1) : 0 < g := by
  obtain ⟨l,h⟩ := (ok.cyc u).avg i fun x => (mk x : ℝ)
  have a : ∀ x ∈ A 641 d i, x0 ∈ W (d.sg u) 36 x := fun x hx =>
    ok.all u x x0 ((mem_filter.mp hx).2.trans h0.symm)
  have hx0 : x0 ∈ A 641 d i := mem_filter.mpr ⟨mem_univ _,h0⟩
  have l0 : 0 < l := (List.length_pos_of_mem (a x0 hx0)).trans_le (h.len 0 x0 hx0)
  have l1 : (0:ℝ) < l := by exact_mod_cast l0
  refine lt_of_lt_of_le (one_div_pos.mpr l1) (h.ge_of G 1 fun x hx => ?_)
  rw [Nat.mul_one]
  have c : (W (d.sg u) 36 x).length ≤ l := h.len 0 x hx
  have c' : ((W (d.sg u) 36 x).length : ℝ) ≤ l := by exact_mod_cast c
  have e : (1:ℝ) ≤ ((W (d.sg u) 36 x).map fun x => (mk x : ℝ)).sum := by
    refine List.single_le_sum (fun y hy => ?_) 1 (List.mem_map.mpr ⟨x0,a x hx,by rw [m0]; norm_num⟩)
    obtain ⟨z,-,rfl⟩ := List.mem_map.mp hy
    exact (mk_01 z).1
  rw [one_div_mul_eq_div]
  exact ((div_le_one l1).mpr c').trans e

open Classical in
/-- Among the letters b of the row i the share of those below which the run does not return is s,
uniformly in the place of the window: these are the runs of length b of the row i+1. -/
def Share (b : ℕ) (X : ℕ → ℕ → Bool) (i : ℕ) (s : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a,
  |(((range n).filter fun j => X i (a+j) = true ∧ ¬ Ret b X i (a+j)).card : ℝ)-
    s*((range n).filter fun j => X i (a+j) = true).card| ≤
      ε*((range n).filter fun j => X i (a+j) = true).card

lemma share_of {i : ℕ} {f g : ℝ} (F : Fr 641 d u 36 i f) (f0 : 0 < f) (g0 : 0 < g)
    (G : Mean (d.sg u) 36 (A 641 d) i (fun x => (mk x : ℝ)) g) :
    Share (16+32*u) (Yb u) i (g/f) := by
  classical
  intro ε he
  unfold Fr at F
  rw [ib_isb] at F
  have s0 : 0 < g/f := div_pos g0 f0
  let δ := min (f/2) (ε*(f/2)/(1+g/f))
  have d1 : δ ≤ f/2 := min_le_left _ _
  have d2 : δ*(1+g/f) ≤ ε*(f/2) := by
    rw [← le_div_iff₀ (by linarith)]; exact min_le_right _ _
  have d0 : 0 < δ := lt_min (by linarith) (by positivity)
  obtain ⟨N,hN⟩ := (ok.cyc u).window F isb_01 d0
  obtain ⟨M,hM⟩ := (ok.cyc u).window G mk_01 d0
  refine ⟨max N M,fun n hn a => ?_⟩
  have x := abs_le.mp (hN n (le_of_max_le_left hn) a)
  have y := abs_le.mp (hM n (le_of_max_le_right hn) a)
  have ex : (((range n).filter fun j => Yb u i (a+j) = true).card : ℝ) =
      ∑ j ∈ range n, (isb d (xi (d.sg u) 36 (Dat.z 641 d) i (a+j)) : ℝ) := by
    rw [card_filter,Nat.cast_sum]; rfl
  have ey : (((range n).filter fun j => Yb u i (a+j) = true ∧
      ¬ Ret (16+32*u) (Yb u) i (a+j)).card : ℝ) =
      ∑ j ∈ range n, (mk (xi (d.sg u) 36 (Dat.z 641 d) i (a+j)) : ℝ) := by
    rw [card_filter,Nat.cast_sum]
    refine sum_congr rfl fun j _ => congrArg _ ?_
    rcases mk_iff (xi (d.sg u) 36 (Dat.z 641 d) i (a+j)) with c | c
    · rw [c]
      exact ite_eq_right fun q => q.2 ((ret_mk u q.1).mpr c)
    · rw [c.1]
      refine ite_eq_left ⟨c.2.1,fun q => ?_⟩
      have := (ret_mk u c.2.1).mp q
      omega
  rw [ex,ey]
  generalize ∑ j ∈ range n, (isb d (xi (d.sg u) 36 (Dat.z 641 d) i (a+j)) : ℝ) = V at x ⊢
  generalize ∑ j ∈ range n, (mk (xi (d.sg u) 36 (Dat.z 641 d) i (a+j)) : ℝ) = U at y ⊢
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have v : f/2*n ≤ V := by nlinarith [mul_le_mul_of_nonneg_right d1 n0]
  have w : δ*(1+g/f)*n ≤ ε*V :=
    (mul_le_mul_of_nonneg_right d2 n0).trans (by nlinarith)
  have r : g/f*(f*n) = g*n := by field_simp
  have p1 := mul_le_mul_of_nonneg_left x.1 s0.le
  have p2 := mul_le_mul_of_nonneg_left x.2 s0.le
  rw [mul_sub,r] at p1 p2
  rw [abs_le]
  constructor <;> nlinarith

/-- The values for b = 16. -/
theorem value {f1 f4 g1 g4 : ℝ} (F1 : Fr 641 d 0 36 1 f1) (F4 : Fr 641 d 0 36 4 f4)
    (G1 : Mean (d.sg 0) 36 (A 641 d) 1 (fun x => (mk x : ℝ)) g1)
    (G4 : Mean (d.sg 0) 36 (A 641 d) 4 (fun x => (mk x : ℝ)) g4) :
    (0.0014905 < g1/f1 ∧ g1/f1 < 0.0014915) ∧ 0.0003515 < g4/f4 ∧ g4/f4 < 0.0003525 := by
  have h := val
  have k := valq
  rw [both_eq] at h
  rw [qgo_eq,qgo_eq] at k
  have h := of_allN h
  have k := of_allN k
  simp only [btw,Bool.and_eq_true] at h k
  have a1 := ok.gt_at cls 1 47805000 100000000 (by decide) cph' F1 fun c hc e => by
    have := (h c hc).1
    rw [e,show Nat.beq (1%d.c) 1 = true from rfl,Bool.cond_true,Bool.and_eq_true] at this
    exact Nat.blt_eq.mp this.1
  have a2 := ok.lt_at cls 1 47806000 100000000 (by decide) cph' F1 fun c hc e => by
    have := (h c hc).1
    rw [e,show Nat.beq (1%d.c) 1 = true from rfl,Bool.cond_true,Bool.and_eq_true] at this
    exact Nat.blt_eq.mp this.2
  have b1 := ok.gt_at cls 1 47908000 100000000 (by decide) cph' F4 fun c hc e => by
    have := (h c hc).2
    rw [e,show Nat.beq (4%d.c) 4 = true from rfl,Bool.cond_true,Bool.and_eq_true] at this
    exact Nat.blt_eq.mp this.1
  have b2 := ok.lt_at cls 1 47909000 100000000 (by decide) cph' F4 fun c hc e => by
    have := (h c hc).2
    rw [e,show Nat.beq (4%d.c) 4 = true from rfl,Bool.cond_true,Bool.and_eq_true] at this
    exact Nat.blt_eq.mp this.2
  have c1 := ok.share_gt cls 1 71258 100000000 (by decide) cph' (g := mk) (fun _ => rfl) G1
    fun c hc e => by
      have := (k c hc).1
      rw [e,show Nat.beq (1%d.c) 1 = true from rfl,Bool.cond_true,Bool.and_eq_true] at this
      exact (Nat.blt_eq.mp this.1).le
  have c2 := ok.share_lt cls 1 71267 100000000 (by decide) cph' (g := mk) (fun _ => rfl) G1
    fun c hc e => by
      have := (k c hc).1
      rw [e,show Nat.beq (1%d.c) 1 = true from rfl,Bool.cond_true,Bool.and_eq_true] at this
      exact (Nat.blt_eq.mp this.2).le
  have e1 := ok.share_gt cls 1 16856 100000000 (by decide) cph' (g := mk) (fun _ => rfl) G4
    fun c hc e => by
      have := (k c hc).2
      rw [e,show Nat.beq (4%d.c) 4 = true from rfl,Bool.cond_true,Bool.and_eq_true] at this
      exact (Nat.blt_eq.mp this.1).le
  have e2 := ok.share_lt cls 1 16869 100000000 (by decide) cph' (g := mk) (fun _ => rfl) G4
    fun c hc e => by
      have := (k c hc).2
      rw [e,show Nat.beq (4%d.c) 4 = true from rfl,Bool.cond_true,Bool.and_eq_true] at this
      exact (Nat.blt_eq.mp this.2).le
  norm_num at a1 a2 b1 b2 c1 c2 e1 e2
  have p1 : 0 < f1 := by linarith
  have p4 : 0 < f4 := by linarith
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [lt_div_iff₀ p1]; linarith
  · rw [div_lt_iff₀ p1]; linarith
  · rw [lt_div_iff₀ p4]; linarith
  · rw [div_lt_iff₀ p4]; linarith

/-- The frequencies are positive. -/
lemma fr_pos {i : ℕ} {f : ℝ} (F : Fr 641 d u 36 i f) (x0 : Fin 641)
    (h0 : d.ph.get x0.val = i%d.c) (m0 : mk x0 = 1) {g : ℝ}
    (G : Mean (d.sg u) 36 (A 641 d) i (fun x => (mk x : ℝ)) g) : 0 < f := by
  refine (mean_pos G x0 h0 m0).trans_le ?_
  obtain ⟨l,h⟩ := (ok.cyc u).avg i (ib (d.p u) (d.a+d.t*u))
  by_contra c
  obtain ⟨N,hN⟩ := (ok.cyc u).window F ib_01 (show 0 < (g-f)/3 by linarith)
  obtain ⟨M,hM⟩ := (ok.cyc u).window G mk_01 (show 0 < (g-f)/3 by linarith)
  have x := (abs_le.mp (hN (max N M+1) (by omega) 0)).2
  have y := (abs_le.mp (hM (max N M+1) (by omega) 0)).1
  have z := sum_le_sum fun j (_ : j ∈ range (max N M+1)) =>
    show (mk (xi (d.sg u) 36 (Dat.z 641 d) i (0+j)) : ℝ) ≤
      ib (d.p u) (d.a+d.t*u) (xi (d.sg u) 36 (Dat.z 641 d) i (0+j)) by
    rw [ib_isb]
    show (mk _ : ℝ) ≤ (isb d (xi (d.sg u) 36 (Dat.z 641 d) i (0+j)) : ℝ)
    rcases mk_iff (xi (d.sg u) 36 (Dat.z 641 d) i (0+j)) with e | e
    · rw [e]; exact_mod_cast Nat.zero_le _
    · unfold isb; rw [e.1,e.2.1]; norm_num
  have n0 : (0:ℝ) < (max N M+1 : ℕ) := by positivity
  nlinarith

end Six

open Kol.Cy.Six Kol.Tw in
/-- **Theorem 4.** Rows are indexed by ℕ with period 6; X tells where the letter b = 16(2k+1)
stands. `Ret b X i s`: the run of the row i+1 below the letter s of the row i returns. -/
theorem theorem_four (k : ℕ) : ∃ X : ℕ → ℕ → Bool,
    Six.Is (16*(2*k+1)) (fun i r => vl (16*(2*k+1)) (X i r)) ∧
    (∀ Y', Six.Is (16*(2*k+1)) Y' → Y' = fun i r => vl (16*(2*k+1)) (X i r)) ∧
    (∀ i, MA.Smooth (16*(2*k+1)) (fun r => vl (16*(2*k+1)) (X i r)) ∧
      MA.Morphic (fun r => vl (16*(2*k+1)) (X i r))) ∧
    (∃ f : ℕ → ℝ, (∀ i < 6, MA.UFreq (16*(2*k+1)) (fun r => vl (16*(2*k+1)) (X i r)) (f i)) ∧
      f 1 < f 4 ∧ f 4 < f 5 ∧ f 5 < f 0 ∧ f 0 < 1/2 ∧ 1/2 < f 3 ∧ f 3 < f 2) ∧
    Tower (16*(2*k+1)) X ∧
    ((types (16*(2*k+1)) X).Finite ∧ (types (16*(2*k+1)) X).ncard ≤ 641) ∧
    (∀ i s, i%6 ≠ 1 → i%6 ≠ 4 → X i s = true → Ret (16*(2*k+1)) X i s) ∧
    (∃ s1 s4 : ℝ, 0 < s1 ∧ 0 < s4 ∧ Share (16*(2*k+1)) X 1 s1 ∧ Share (16*(2*k+1)) X 4 s4 ∧
      (k = 0 → (0.0014905 < s1 ∧ s1 < 0.0014915) ∧ 0.0003515 < s4 ∧ s4 < 0.0003525)) ∧
    ∀ i s, X i s = true → ¬ Ret (16*(2*k+1)) X i s → ∀ j,
      (col (16*(2*k+1)) (sh (i+1) X) (dn (16*(2*k+1)) (X i) (s+1)) j ≠
        col (16*(2*k+1)) (sh (i+1) X) (dn (16*(2*k+1)) (X i) s) j ↔ j = 8) := by
  rw [show 16*(2*k+1) = 16+32*k by ring]
  have C := ok.cyc k
  refine ⟨Yb k,?_,?_,?_,?_,tower C (by omega) (p_vl k),?_,?_,?_,?_⟩
  · rw [Yb_Y]; exact is_Y k
  · intro Y' h; rw [Yb_Y]; exact Six.unique h (is_Y k)
  · intro i
    rw [congrFun (Yb_Y k) i]
    exact ⟨C.smooth (fun x => Dat.p_two k x) i,C.morphic i⟩
  · choose f F using ok.fr k
    refine ⟨f,fun i _ => ?_,Six.order (F 0) (F 1) (F 2) (F 3) (F 4) (F 5)⟩
    rw [congrFun (Yb_Y k) i]
    exact C.ufreq (F i)
  · have a := types_fin C (p_vl k) (Dat.head_fst kA kB k)
    rw [card641] at a
    exact a
  · intro i s h1 h4 t
    rw [ret_mk k t]
    rcases mk_iff (xi (d.sg k) 36 (Dat.z 641 d) i s) with c | c
    · exact c
    · rw [ph_xi] at c; exact absurd c.2.2 (by omega)
  · obtain ⟨f1,F1⟩ := ok.fr k 1
    obtain ⟨f4,F4⟩ := ok.fr k 4
    obtain ⟨g1,G1⟩ := C.mean_ex 1 fun x => (mk x : ℝ)
    obtain ⟨g4,G4⟩ := C.mean_ex 4 fun x => (mk x : ℝ)
    have p1 := mean_pos G1 ⟨194,by decide⟩ mark1.2 mark1.1
    have p4 := mean_pos G4 ⟨495,by decide⟩ mark4.2 mark4.1
    have q1 := fr_pos F1 ⟨194,by decide⟩ mark1.2 mark1.1 G1
    have q4 := fr_pos F4 ⟨495,by decide⟩ mark4.2 mark4.1 G4
    refine ⟨g1/f1,g4/f4,div_pos p1 q1,div_pos p4 q4,share_of F1 q1 p1 G1,share_of F4 q4 p4 G4,
      fun e => ?_⟩
    subst e
    exact value F1 F4 G1 G4
  · intro i s t r j
    rw [ret_mk k t] at r
    rw [ne_eq,ret_iff k t,not_not]
    have := mk_iff (xi (d.sg k) 36 (Dat.z 641 d) i s)
    constructor
    · exact fun q => q.1
    · exact fun q => ⟨q,by omega⟩

#print axioms theorem_four
end Kol.Cy
