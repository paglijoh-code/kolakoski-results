import OhCor
import OhNative

/-!
# one-height, §6: what a run of the program means
-/

namespace Kol.Oh
open List Kol.Lc Kol.Lc.Cut Kol.FS

variable {n : ℕ} {t : Tb}

/-- The number of the first n letters of y. -/
def idx : ℕ → Ray → ℕ
  | 0,_ => 0
  | n+1,y => (if y 0 then 2^n else 0)+idx n (tl y)

lemma idx_lt : ∀ n y, idx n y < 2^n
  | 0,_ => Nat.one_pos
  | n+1,y => by
    have := idx_lt n (tl y)
    unfold idx; rw [pow_succ]; split_ifs <;> omega

lemma idx_co (n : ℕ) (i : Bool) (u : Ray) :
    idx (n+1) (co i u) = (if i then 2^n else 0)+idx n u := rfl

lemma idx_sur : ∀ n i, i < 2^n → ∃ y, idx n y = i
  | 0,i,h => ⟨fun _ => true,by rw [pow_zero] at h; unfold idx; omega⟩
  | n+1,i,h => by
    rw [pow_succ] at h
    by_cases g : i < 2^n
    · obtain ⟨u,rfl⟩ := idx_sur n i g
      exact ⟨co false u,by rw [idx_co]; simp⟩
    · obtain ⟨u,hu⟩ := idx_sur n (i-2^n) (by omega)
      exact ⟨co true u,by rw [idx_co,hu,ite_eq_left rfl]; omega⟩

lemma idx_f (n : ℕ) (u : Ray) : idx (n+1) (co false u) = idx n u := by rw [idx_co]; simp
lemma idx_t (n : ℕ) (u : Ray) : idx (n+1) (co true u) = 2^n+idx n u := by rw [idx_co]; simp

/-- The code of a word. -/
def code (w : List Bool) : ℕ := w.length*67108864+w.count true

lemma code_app (u v : List Bool) : code (u++v) = code u+code v := by
  unfold code; rw [length_append,count_append]; ring

/-- The arrays hold what they should. -/
structure Ok (n : ℕ) (t : Tb) : Prop where
  s : ∀ y, at' t.s (idx n y) = code (Ex n [false] y)
  l : ∀ y, at' t.l (idx n y) = code (Ex n [true] y)
  a : ∀ y, at' t.a (idx n y) = idx n (Lc.g false y)
  b : ∀ y, at' t.b (idx n y) = idx n (Lc.g true y)

lemma at_mk {N i : ℕ} (f : ℕ → ℕ) (h : i < N) : at' (mk N f) i = f i := by
  unfold at' mk
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left h]; rfl

/-- The program's formula for the next word below a 2. -/
def nx (n : ℕ) (t : Tb) (i : ℕ) : ℕ := if i < 2^n then at' t.s i+at' t.s (at' t.a i)
    else at' t.l (i-2^n)+at' t.l (at' t.b (i-2^n))

lemma nx_ok (h : Ok n t) (y : Ray) : nx n t (idx (n+1) y) = code (ex (n+1) y) := by
  rw [← co_tl y]
  have := idx_lt n (tl y)
  unfold nx
  cases y 0
  · rw [idx_f,ite_eq_left this,h.a,h.s,h.s,← code_app]
    exact congrArg code (Ex_append n [false] [false] (tl y)).symm
  · rw [idx_t,ite_eq_right (by omega),Nat.add_sub_cancel_left,h.b,h.l,h.l,← code_app,
      ex_t]

lemma up_ok (h : Ok n t) : Ok (n+1) (up (2^n) t) := by
  have lt (y : Ray) : idx (n+1) y < 2^n+2^n := by have := idx_lt (n+1) y; rw [pow_succ] at this; omega
  constructor <;> intro y
  · refine (at_mk _ (lt y)).trans ?_
    rw [← co_tl y]
    have := idx_lt n (tl y)
    cases y 0
    · rw [idx_f,ite_eq_left this,h.s]; rfl
    · rw [idx_t,ite_eq_right (by omega),Nat.add_sub_cancel_left,h.l]; rfl
  · exact (at_mk _ (lt y)).trans (nx_ok h y)
  · refine (at_mk _ (lt y)).trans ?_
    rw [← co_tl y,g_co]
    have := idx_lt n (tl y)
    cases y 0
    · rw [idx_f,ite_eq_left this,h.a]; exact (Nat.add_comm _ _).trans (idx_t n _).symm
    · rw [idx_t,ite_eq_right (by omega),Nat.add_sub_cancel_left,h.b]; exact (idx_f n _).symm
  · refine (at_mk _ (lt y)).trans ?_
    rw [← co_tl y,g_co]
    have := idx_lt n (tl y)
    cases y 0
    · rw [idx_f,ite_eq_left this,h.a,h.a]; exact (Nat.add_comm _ _).trans (idx_t n _).symm
    · rw [idx_t,ite_eq_right (by omega),Nat.add_sub_cancel_left,h.b,h.b]; exact (idx_f n _).symm

lemma code_f : code [false] = 67108864 := by unfold code; simp
lemma code_t : code [true] = 67108865 := by unfold code; simp

lemma tab_ok : ∀ n, Ok n (tab n)
  | 0 => ⟨fun _ => code_f.symm,fun _ => code_t.symm,fun _ => rfl,fun _ => rfl⟩
  | n+1 => up_ok (tab_ok n)

lemma all_iff (f : ℕ → Bool) : ∀ n, all f n = true → ∀ i < n, f i = true
  | 0,_,i,hi => by omega
  | n+1,h,i,hi => by
    unfold all at h
    split_ifs at h with g
    obtain rfl | hi := (show i = n ∨ i < n by omega)
    · exact g
    · exact all_iff f n h i hi

lemma decode {w : List Bool} (h : w.length < 67108864) :
    code w/67108864 = w.length ∧ code w%67108864 = w.count true := by
  have := count_le_length (a := true) (l := w)
  unfold code; omega

/-- **A run of the program gives δ_{n+1}.** -/
theorem del_of_test {n p q w : ℕ} (hn : n < 25) (hq : 0 < q) (hp : p ≤ q)
    (h : test n p q w = true) : del (n+1) = p/q := by
  have ok := tab_ok n
  unfold test at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have two : 2^(n+1) = 2^n+2^n := by rw [pow_succ]; ring
  have small (y : Ray) : (ex (n+1) y).length < 67108864 :=
    (len_le (n+1) true y).trans_lt
      ((Nat.pow_le_pow_right two_pos (show n+1 ≤ 25 by omega)).trans_lt (by norm_num))
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have ds (y : Ray) : (d (ex (n+1) y) : ℝ) = 2*(ex (n+1) y).count true-(ex (n+1) y).length := by
    have := DZ.count_add (ex (n+1) y)
    have : d (ex (n+1) y) = 2*((ex (n+1) y).count true : ℤ)-(ex (n+1) y).length := by
      unfold d; omega
    rw [this]; push_cast; ring
  apply le_antisymm
  · refine del_le fun y => ?_
    have a := all_iff _ _ h1 (idx (n+1) y) (two ▸ idx_lt (n+1) y)
    change good p q (nx n (tab n) (idx (n+1) y)) = true at a
    rw [nx_ok ok] at a
    unfold good at a
    simp only [(decode (small y)).1,(decode (small y)).2,Bool.and_eq_true,Nat.ble_eq] at a
    have a1 : (2*(ex (n+1) y).count true*q : ℝ) ≤ (p+q)*(ex (n+1) y).length := by
      exact_mod_cast a.1
    have a2 : ((q-p)*(ex (n+1) y).length : ℝ) ≤ 2*(ex (n+1) y).count true*q := by
      rw [← Nat.cast_sub hp]; exact_mod_cast a.2
    unfold psi
    rw [abs_div,Nat.abs_cast,div_le_div_iff₀ (ex_pos _ y) q0,ds]
    rw [show ∀ a : ℝ, |a| * q = |a * q| from fun a => by rw [abs_mul,abs_of_pos q0],abs_le]
    constructor <;> linarith
  · obtain ⟨y,hy⟩ := idx_sur (n+1) w (two ▸ Nat.le_of_ble_eq_true h2)
    change Nat.beq (2*(nx n (tab n) w%67108864)*q) ((p+q)*(nx n (tab n) w/67108864)) = true at h3
    rw [← hy,nx_ok ok,(decode (small y)).1,(decode (small y)).2] at h3
    have h3 := Nat.eq_of_beq_eq_true h3
    have e : (2*(ex (n+1) y).count true*q : ℝ) = (p+q)*(ex (n+1) y).length := by exact_mod_cast h3
    refine le_trans ?_ ((le_abs_self _).trans (psi_del (n+1) y))
    unfold psi
    rw [div_le_div_iff₀ q0 (ex_pos _ y),ds]; linarith

/-- δ₃ = 1/3, checked by the kernel. -/
theorem del_three : del 3 = 1/3 := by
  have := del_of_test (n := 2) (p := 1) (q := 3) (w := 0) (by omega) (by omega) (by omega)
    (by decide +kernel)
  simpa using this

end Kol.Oh
#print axioms Kol.Oh.del_three
