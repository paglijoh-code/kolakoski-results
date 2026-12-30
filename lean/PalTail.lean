import PalRecord
import KolakoskiCore.DZCentre

/-! parity-palindromes, §§2 and 3: the row at the centre has a complemented tail of K. -/
namespace Kol.PP
open TT Set Forced

variable {x y : ℤ → Bool} {p q : ℤ → ℤ}

/-- Reflection about 0. -/
def mir (x : ℤ → Bool) : ℤ → Bool := fun j => x (-j)

lemma mir_mir (x : ℤ → Bool) : mir (mir x) = x := by funext j; simp [mir]

lemma mir_mem (hx : x ∈ Xs) : mir x ∈ Xs := by
  have := zsh_mem_Xs (DZ.Ray.rf_mem_Xs hx) (-1)
  convert this using 1
  funext j
  simp only [mir, zsh_apply, DZ.Ray.rf]
  congr 1; ring

lemma Ev.mir (h : Ev x p) : Ev (mir x) (fun i => -p (-i)) where
  mono i j l := by have := h.mono (show -j < -i by omega); dsimp only; omega
  mem i := by simp [PP.mir,h.mem]
  all j hj := by
    obtain ⟨i,e⟩ := h.all _ hj
    exact ⟨-i,by rw [neg_neg]; omega⟩

lemma Ev.ext (h : Ev x p) (h' : Ev y p) : x = y := by
  funext j
  obtain ⟨i,i1,i2⟩ := h.floor j
  exact agree h h' rfl rfl i1 i2.le

/-- The middle 1 1 2 2 1, symmetric outside. -/
structure CA (w : ℤ → Bool) : Prop where
  mem : w ∈ Xs
  a2 : w (-2) = false
  a1 : w (-1) = false
  b0 : w 0 = true
  b1 : w 1 = true
  b2 : w 2 = false
  sym : ∀ j : ℕ, 2 ≤ j → w j = w (-j)

variable {w : ℤ → Bool}

lemma CA.w3 (h : CA w) : w 3 = true := by
  have := noTri_of_mem_Xs h.mem (-3)
  rw [show (-3:ℤ)+1 = -2 by rfl,show (-3:ℤ)+2 = -1 by rfl,h.a2,h.a1] at this
  have s := h.sym 3 (by omega)
  rw [show ((3:ℕ):ℤ) = 3 by rfl] at s
  rw [s]
  simpa using this

lemma CA.rs0 (h : CA w) : IsRS w 0 := by
  rw [IsRS,zero_sub,h.a1,h.b0]; decide

lemma CA.runs (h : CA w) : rs w 1 = 2 ∧ rs w 2 = 3 ∧ rs w (-1) = -2 ∧ Dz w 0 = true ∧
    Dz w 1 = false ∧ Dz w (-1) = true := by
  have N := noTri_of_mem_Xs h.mem
  have d0 : Dz w 0 = true := by rw [Dz,rs_zero,zero_add,h.b0,h.b1]; rfl
  have r1 : rs w 1 = 2 := by
    have := rs_succ_eq N h.rs0 0
    rw [d0] at this; simpa [val] using this
  have d1 : Dz w 1 = false := by
    rw [Dz,r1,h.b2,show (2:ℤ)+1 = 3 by rfl,h.w3]; rfl
  have r2 : rs w 2 = 3 := by
    have := rs_succ_eq N h.rs0 1
    rw [d1,r1] at this; simpa [val] using this
  have b := before N h.rs0 0
  rw [rs_zero,zero_sub,zero_sub,h.a1,h.a2] at b
  exact ⟨r1,r2,by simpa using b.2,d0,d1,by simpa using b.1⟩

lemma CA.mirr (h : CA w) (j : ℕ) (hj : 2 ≤ j) : 3 ≤ rs w j ∧ rs w j = 1-rs w (1-j) ∧
    Dz w j = Dz w (-j) := by
  have N := noTri_of_mem_Xs h.mem
  obtain ⟨r1,r2,r3,-⟩ := h.runs
  have D (j : ℤ) (l : 3 ≤ rs w j) (e : rs w j = 1-rs w (1-j)) : Dz w j = Dz w (-j) ∧
      rs w (j+1) = 1-rs w (-j) := by
    have b := before N h.rs0 (1-j)
    have a := rs_succ_eq N h.rs0 j
    have s0 := h.sym (rs w j).toNat (by omega)
    have s1 := h.sym (rs w j+1).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at s0 s1
    rw [show 1-j-1 = -j by ring,show rs w (1-j) = 1-rs w j by omega,
      show 1-rs w j-2 = -(rs w j+1) by ring,show 1-rs w j-1 = -rs w j by ring,← s0,← s1] at b
    have d : Dz w j = Dz w (-j) := by
      rw [b.1,Dz]; exact decide_eq_decide.2 eq_comm
    refine ⟨d,?_⟩
    rw [a,b.2,Dz]
    by_cases z : w (rs w j) = w (rs w j+1)
    · simp [z,val]; ring
    · rw [ite_eq_right fun q => z q.symm]; simp [z,val]; ring
  induction j, hj using Nat.le_induction with
  | base =>
    have e : rs w (2:ℕ) = 1-rs w (1-(2:ℕ)) := by
      rw [show ((2:ℕ):ℤ) = 2 by rfl,show (1:ℤ)-2 = -1 by rfl,r2,r3]; rfl
    have l : 3 ≤ rs w (2:ℕ) := by rw [show ((2:ℕ):ℤ) = 2 by rfl,r2]
    exact ⟨l,e,(D _ l e).1⟩
  | succ j hj ih =>
    have z := (D j ih.1 ih.2.1).2
    have e : rs w ((j+1:ℕ):ℤ) = 1-rs w (1-((j+1:ℕ):ℤ)) := by
      rw [show ((j+1:ℕ):ℤ) = j+1 by push_cast; rfl,show 1-((j:ℤ)+1) = -j by ring]; exact z
    have l : 3 ≤ rs w ((j+1:ℕ):ℤ) := by
      have := rs_lt_succ N h.rs0 j; push_cast; omega
    exact ⟨l,e,(D _ l e).1⟩

/-- The derivative, reflected, is of the same kind. -/
lemma CA.next (h : CA w) : CA (mir (Dz w)) := by
  have M := Dz_mem_Xs h.mem h.rs0
  obtain ⟨-,-,-,d0,d1,dm⟩ := h.runs
  have d2 : Dz w (-2) = false := by
    have := noTri_of_mem_Xs M (-2)
    rw [show (-2:ℤ)+1 = -1 by rfl,show (-2:ℤ)+2 = 0 by rfl,dm,d0] at this
    simpa using this
  have e := (h.mirr 2 le_rfl).2.2
  rw [show ((2:ℕ):ℤ) = 2 by rfl,d2] at e
  exact ⟨mir_mem M,by simpa [mir] using e,by simpa [mir] using d1,by simpa [mir] using d0,
    by simpa [mir] using dm,by simpa [mir] using d2,fun j hj => by
      simpa [mir] using (h.mirr j hj).2.2.symm⟩

/-- **The common tail** after the centre is that of K. -/
theorem CA.tail : ∀ (n : ℕ) {w : ℤ → Bool}, CA w → ∀ j : ℕ, 3 ≤ j → j ≤ n → w j = k (j-1) := by
  intro n
  induction n with
  | zero => intro w _ j h1 h2; omega
  | succ n ih =>
    intro w h j h1 h2
    have N := noTri_of_mem_Xs h.mem
    obtain ⟨r1,r2,-⟩ := h.runs
    rcases h1.eq_or_lt with z | z
    · subst z
      exact h.w3.trans (by decide)
    have D (i : ℕ) (i1 : 3 ≤ i) (i2 : i ≤ n) : Dz w i = k (i-1) := by
      have := ih h.next i i1 i2
      rw [mir,← (h.mirr i (by omega)).2.2] at this
      exact this
    have R (i : ℕ) (i1 : 2 ≤ i) (i2 : i ≤ n) : rs w ((i+1:ℕ):ℤ) = P i+1 := by
      induction i, i1 using Nat.le_induction with
      | base =>
        have a := rs_succ_eq N h.rs0 2
        have d := (h.next).a2
        rw [mir,neg_neg] at d
        rw [d,r2] at a
        rw [show ((2+1:ℕ):ℤ) = 2+1 by rfl,a]
        decide
      | succ i i1 ih' =>
        have a := rs_succ_eq N h.rs0 ((i+1:ℕ):ℤ)
        rw [D (i+1) (by omega) i2,ih' (by omega),add_tsub_cancel_right] at a
        rw [show ((i+1+1:ℕ):ℤ) = ((i+1:ℕ):ℤ)+1 by push_cast; ring,a,P_succ]
        push_cast; ring
    -- the run which covers j
    obtain ⟨i,i1,i2,i3⟩ : ∃ i, 2 ≤ i ∧ P i ≤ j-1 ∧ j-1 < P (i+1) := by
      have := Nat.findGreatest_spec (P := fun i => P i ≤ j-1) (n := j) (m := 2) (by omega)
        (show P 2 ≤ j-1 by rw [show P 2 = 3 by decide]; omega)
      refine ⟨Nat.findGreatest (fun i => P i ≤ j-1) j,
        Nat.le_findGreatest (by omega) (show P 2 ≤ j-1 by rw [show P 2 = 3 by decide]; omega),this,?_⟩
      by_contra c
      have a := le_P (Nat.findGreatest (fun i => P i ≤ j-1) j+1)
      have := Nat.le_findGreatest (P := fun i => P i ≤ j-1) (n := j)
        (m := Nat.findGreatest (fun i => P i ≤ j-1) j+1) (by omega) (by omega)
      omega
    have iP : i < P i := PR.P_gt i1
    have r := R i i1 (by omega)
    have l := letter_rs N h.rs0 (i+1)
    rw [r,h.b0] at l
    have v := val_le (k i)
    have kk := k_P i
    have dd := D (i+1) (by omega) (by omega)
    rw [Dz,r,add_tsub_cancel_right] at dd
    have ps := P_succ i
    have l0 : w ((P i:ℤ)+1) = k (P i) := by rw [l,kk]; simp
    by_cases e : j-1 = P i
    · rw [e,← l0]; congr 1; omega
    · have e1 : j-1 = P i+1 := by omega
      have k2 : k i = true := by
        by_contra c
        rw [Bool.not_eq_true] at c
        rw [c] at ps; simp [val] at ps; omega
      rw [k2,decide_eq_true_eq] at dd
      have kn : k (P i+1) = k (P i) := by
        have q := (DZ.Ray.rs_Kz_nat i)
        have := (FG.rs_Dz_nat i).2
        rw [Dz,q,k2,decide_eq_true_eq,show ((P i:ℕ):ℤ)+1 = ((P i+1:ℕ):ℤ) by push_cast; rfl] at this
        exact this.symm
      rw [e1,kn,← l0,dd]; congr 1; omega

#print axioms CA.tail
end Kol.PP
