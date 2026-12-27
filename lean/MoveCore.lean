import HistCount

/-! moving-cuts: steps, codes and the action of steps on histories. -/
namespace Kol.Move
open List Function Kol.Hist
variable {x y a b i j m n p N : ℕ} {d : Fin 3} {w v : List (Fin 3)}

/-- One step: 0, 1, 2 stand for the displacement -1, 0, 1 from the prefix sum. -/
def Q (d : Fin 3) (x : ℕ) : ℕ := P x+d.val-1
/-- The steps of a word in the listed order. -/
def Qs : List (Fin 3) → ℕ → ℕ
  | [], x => x
  | d :: w, x => Qs w (Q d x)

lemma Qs_append (v w : List (Fin 3)) (x : ℕ) : Qs (v++w) x = Qs w (Qs v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons d v ih => exact ih _

lemma P_ge (h : 3 ≤ x) : x+2 ≤ P x := by
  have a := SQ.P_add_ge h
  have b : P 3 = 5 := by decide +kernel
  omega

lemma Q_gt (h : 3 ≤ x) (d : Fin 3) : x < Q d x := by
  have := P_ge h; unfold Q; omega

lemma Qs_ge (h : 3 ≤ x) (w : List (Fin 3)) : x+w.length ≤ Qs w x := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons d w ih =>
    have a := Q_gt h d
    have b := ih (x := Q d x) (by omega)
    rw [length_cons]; unfold Qs; omega

/-- The step keeps exactly the information of the history beyond the first bit. -/
lemma undo (hx : 1 ≤ x) (hy : 1 ≤ y) (e : x.bodd = y.bodd) (d : Fin 3) (n : ℕ) :
    phs n (Q d x) = phs n (Q d y) ↔ phs (n+1) x = phs (n+1) y := by
  have r : phs (n+1) x = phs (n+1) y ↔ phs n (P x) = phs n (P y) := by
    rw [phs_succ,phs_succ,List.cons.injEq]; exact ⟨And.right,fun h => ⟨e,h⟩⟩
  rw [r]
  have px : x ≤ P x := le_P x
  have py : y ≤ P y := le_P y
  have l : k (P x) = k (P y) := by rw [k_P,k_P,e]
  have l' : k (P x-1) = k (P y-1) := by
    rw [FC.k_P_pred' hx,FC.k_P_pred' hy]
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,Nat.bodd_succ,Nat.bodd_succ] at e
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact Bool.not_inj e
  fin_cases d
  · have := Dek.phs_step_iff (m := n) l'
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at this
    exact this.symm
  · exact Iff.rfl
  · exact Dek.phs_step_iff (m := n) l

lemma bodd_of_phs (h : phs (n+1) x = phs (n+1) y) : x.bodd = y.bodd := by
  rw [phs_succ,phs_succ,List.cons.injEq] at h; exact h.1

lemma phs_le (h : phs n x = phs n y) (l : m ≤ n) : phs m x = phs m y :=
  (phs_iff m).2 fun j hj => (phs_iff n).1 h j (by omega)

/-- Along a word of steps a common history loses one bit per step. -/
lemma push (hx : 3 ≤ x) (hy : 3 ≤ y) (w : List (Fin 3)) (n : ℕ)
    (h : phs (n+w.length) x = phs (n+w.length) y) : phs n (Qs w x) = phs n (Qs w y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons d w ih =>
    rw [length_cons,← Nat.add_assoc] at h
    exact ih (Q_gt hx d |>.le.trans' hx) (Q_gt hy d |>.le.trans' hy)
      ((undo (by omega) (by omega) (bodd_of_phs h) d _).2 h)

/-- Conversely the lost bits are the only new information. -/
lemma pull (hx : 3 ≤ x) (hy : 3 ≤ y) (w : List (Fin 3)) (n : ℕ)
    (f : phs w.length x = phs w.length y) (h : phs n (Qs w x) = phs n (Qs w y)) :
    phs (n+w.length) x = phs (n+w.length) y := by
  induction w generalizing x y with
  | nil => exact h
  | cons d w ih =>
    rw [length_cons] at f ⊢
    rw [← Nat.add_assoc]
    have e := bodd_of_phs f
    exact (undo (by omega) (by omega) e d _).1 (ih (Q_gt hx d |>.le.trans' hx)
      (Q_gt hy d |>.le.trans' hy) ((undo (by omega) (by omega) e d _).2 f) h)

/-- Crossing a letter backwards on bit strings. -/
def bk : ℕ → Bool → List Bool → List Bool
  | 0, _, l => l
  | _+1, _, [] => []
  | n+1, c, b :: u => (!b) :: (if c then bk n (!b) (bk n (!b) u) else bk n (!b) u)

lemma bk_cr (n : ℕ) (c : Bool) (l : List Bool) : bk n c (Dek.cr n c l) = l := by
  induction n generalizing c l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons b u => cases c <;> simp [bk,ih]

/-- The step on bit strings: drop the first bit b, then cross back a letter 2-b, stay, or cross
a letter 1+b. -/
def g (d : Fin 3) : List Bool → List Bool
  | [] => []
  | b :: s => match d with
    | 0 => bk s.length (!b) s
    | 1 => s
    | 2 => Dek.cr s.length b s
def gs : List (Fin 3) → List Bool → List Bool
  | [], s => s
  | d :: w, s => gs w (g d s)

lemma gs_append (v w : List (Fin 3)) (s : List Bool) : gs (v++w) s = gs w (gs v s) := by
  induction v generalizing s with
  | nil => rfl
  | cons d v ih => exact ih _

lemma g_phs (hx : 1 ≤ x) (d : Fin 3) (n : ℕ) : g d (phs (n+1) x) = phs n (Q d x) := by
  rw [phs_succ]
  have px : x ≤ P x := le_P x
  fin_cases d
  · change bk (phs n (P x)).length (!x.bodd) (phs n (P x)) = phs n (P x-1)
    have h := Dek.cr_phs n (P x-1)
    rw [Nat.sub_add_cancel (by omega),FC.k_P_pred' hx] at h
    have e : (x-1).bodd = !x.bodd := by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.bodd_succ,Bool.not_not]
    rw [e] at h
    rw [← h,Dek.length_cr,length_phs,bk_cr]
  · rfl
  · change Dek.cr (phs n (P x)).length x.bodd (phs n (P x)) = phs n (P x+1)
    rw [length_phs,← Dek.cr_phs,k_P]

/-- The action on strings is the action on the histories of cuts. -/
theorem gs_phs (hx : 3 ≤ x) (w : List (Fin 3)) (n : ℕ) :
    gs w (phs (n+w.length) x) = phs n (Qs w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [length_cons,← Nat.add_assoc,gs,g_phs (by omega)]
    exact ih ((Q_gt hx d).le.trans' hx)

/-- The window: the six letters before the cut and the six after it. -/
def win (x : ℕ) : Fin 12 → Bool := fun i => k (x-6+i.val)
/-- One recorded triple. -/
abbrev Tag := Bool × (Fin 12 → Bool) × Fin 3
def code : List (Fin 3) → ℕ → List Tag
  | [], _ => []
  | d :: w, x => (x.bodd,win x,d) :: code w (Q d x)

lemma length_code (w : List (Fin 3)) (x : ℕ) : (code w x).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih => exact congrArg Nat.succ (ih _)

lemma code_append (v w : List (Fin 3)) (x : ℕ) : code (v++w) x = code v x++code w (Qs v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons d v ih => exact congrArg (_ :: ·) (ih _)

/-- A code records its steps, its first window and as many history bits as steps. -/
theorem code_inj (hx : 3 ≤ x) (hy : 3 ≤ y) (h : code w x = code v y) :
    w = v ∧ phs w.length x = phs w.length y ∧ (w ≠ [] → win x = win y) := by
  induction w generalizing x y v with
  | nil =>
    have := congrArg length h
    rw [length_code,length_code] at this
    exact ⟨(length_eq_zero_iff.1 this.symm).symm,rfl,fun h => (h rfl).elim⟩
  | cons d w ih =>
    cases v with
    | nil => exact absurd h (by simp [code])
    | cons d' v =>
      unfold code at h
      rw [List.cons.injEq,Prod.mk.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨a,b,rfl⟩,c⟩ := h
      obtain ⟨rfl,e,-⟩ := ih ((Q_gt hx d).le.trans' hx) ((Q_gt hy d).le.trans' hy) c
      exact ⟨rfl,(undo (by omega) (by omega) a d _).1 e,fun _ => b⟩

/-- Codes realised arbitrarily late. -/
def L : Set (List Tag) := {c | ∀ N, ∃ x ≥ N, ∃ w, code w x = c}

/-- L is closed under factors. -/
lemma L_infix {c c' : List Tag} (h : c <:+: c') (hc : c' ∈ L) : c ∈ L := by
  obtain ⟨s,t,rfl⟩ := h
  intro N
  obtain ⟨x,hx,w,e⟩ := hc (max N 3)
  have l := congrArg length e
  rw [length_code,length_append,length_append] at l
  rw [← take_append_drop s.length w,← take_append_drop c.length (w.drop s.length),
    code_append,code_append,← List.append_assoc] at e
  have e1 := append_inj e (by
    rw [length_append,length_append,length_code,length_code,length_take,length_take,length_drop]
    omega)
  have e2 := append_inj e1.1 (by rw [length_code,length_take]; omega)
  have := Qs_ge (by omega : 3 ≤ x) (w.take s.length)
  exact ⟨_,by omega,_,e2.2⟩

/-- All sufficiently late codes of bounded length belong to L. -/
lemma late_codes (H : ℕ) : ∃ A, ∀ x ≥ A, ∀ w : List (Fin 3), w.length ≤ H → code w x ∈ L := by
  have fin : {c : List Tag | c.length ≤ H}.Finite := List.finite_length_le _ _
  have ex : ∀ c : List Tag, ∃ A, c ∉ L → ∀ x ≥ A, ∀ w, code w x ≠ c := by
    intro c
    by_cases h : c ∈ L
    · exact ⟨0,fun g => (g h).elim⟩
    · unfold L at h
      rw [Set.mem_ofPred_eq] at h
      push Not at h
      obtain ⟨N,hN⟩ := h
      exact ⟨N,fun _ => hN⟩
  choose f hf using ex
  obtain ⟨B,hB⟩ := (fin.image f).bddAbove
  refine ⟨B,fun x hx w hw => ?_⟩
  by_contra h
  exact hf _ h x ((hB ⟨_,by rw [Set.mem_ofPred_eq,length_code]; exact hw,rfl⟩).trans hx) w rfl

end Kol.Move
#print axioms Kol.Move.gs_phs
#print axioms Kol.Move.code_inj
#print axioms Kol.Move.late_codes
