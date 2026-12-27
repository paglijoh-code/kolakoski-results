import LcBase
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Data.Int.Bitwise

/-! local-comparison, §4.1: smooth towers, masses, rays at cuts, the mirror image. -/
namespace Kol.Lc
open List Kol.FS

/-- A smooth tower: rows R i (i ∈ ℤ) over {1,2} such that R i is the sequence of run lengths of
R (i+1). The run of R (i+1) that belongs to the letter z of R i is [p i z, p i (z+1)). -/
structure Tower where
  R : ℤ → ℤ → Bool
  p : ℤ → ℤ → ℤ
  step : ∀ i z, p i (z+1) = p i z+val (R i z)
  letter : ∀ i z w, p i z ≤ w → w < p i (z+1) → R (i+1) w = (R (i+1) (p i 0) ^^ z.bodd)

/-- The word of m letters from the cut a on. -/
def wo (r : ℤ → Bool) : ℤ → ℕ → List Bool
  | _,0 => []
  | a,m+1 => r a :: wo r (a+1) m

lemma length_wo (r : ℤ → Bool) (m : ℕ) : ∀ a, (wo r a m).length = m := by
  induction m with
  | zero => intro a; rfl
  | succ m ih => intro a; rw [wo,length_cons,ih]

lemma wo_add (r : ℤ → Bool) (m n : ℕ) : ∀ a, wo r a (m+n) = wo r a m++wo r (a+m) n := by
  induction m with
  | zero => intro a; simp [wo]
  | succ m ih =>
    intro a
    rw [show m+1+n = m+n+1 by omega,wo,wo,ih,cons_append]
    congr 3; push_cast; ring

namespace Tower
variable (T : Tower) {i a b c d s t u z w : ℤ} {n m : ℕ}

lemma val_bd (x : Bool) : (1 : ℤ) ≤ val x ∧ (val x : ℤ) ≤ 2 := by cases x <;> simp [val]

lemma lt (i z : ℤ) : T.p i z < T.p i (z+1) := by rw [T.step]; have := (val_bd (T.R i z)).1; omega
lemma mono (i : ℤ) : StrictMono (T.p i) := strictMono_int_of_lt_succ (T.lt i)

lemma first (i z : ℤ) : T.R (i+1) (T.p i z) = (T.R (i+1) (T.p i 0) ^^ z.bodd) :=
  T.letter i z _ le_rfl (T.lt i z)

lemma next (i z : ℤ) : T.R (i+1) (T.p i (z+1)) = !T.R (i+1) (T.p i z) := by
  rw [T.first,T.first i z,Int.bodd_add]; simp

lemma last (i z : ℤ) : T.R (i+1) (T.p i z-1) = !T.R (i+1) (T.p i z) := by
  have h := T.lt i (z-1)
  have e := T.next i (z-1)
  rw [sub_add_cancel] at h e
  have a := T.letter i (z-1) (T.p i z-1) (by omega) (by rw [sub_add_cancel]; omega)
  rw [e,Bool.not_not,a,T.first i (z-1)]

lemma cover (i w : ℤ) : ∃ z, T.p i z ≤ w ∧ w < T.p i (z+1) := by
  induction w using Int.induction_on with
  | zero => exact go 0
  | succ w _ => exact go _
  | pred w _ => exact go _
where
  go (w : ℤ) : ∃ z, T.p i z ≤ w ∧ w < T.p i (z+1) := by
    have up (m : ℕ) : T.p i 0+m ≤ T.p i m := by
      induction m with
      | zero => simp
      | succ m ih => have := T.lt i m; push_cast; omega
    have dn (m : ℕ) : T.p i (-m) ≤ T.p i 0-m := by
      induction m with
      | zero => simp
      | succ m ih =>
        have := T.lt i (-((m+1 : ℕ) : ℤ))
        rw [show -((m+1 : ℕ) : ℤ)+1 = -(m : ℤ) by push_cast; ring] at this
        push_cast at this ⊢; omega
    obtain ⟨z,h1,h2⟩ := Int.exists_greatest_of_bdd (P := fun z => T.p i z ≤ w)
      ⟨((w-T.p i 0).toNat+1 : ℕ),fun z hz => by
        by_contra q
        have a := up ((w-T.p i 0).toNat+1)
        have b := (T.mono i).monotone (show (((w-T.p i 0).toNat+1 : ℕ) : ℤ) ≤ z by omega)
        push_cast at a b; omega⟩
      ⟨-((T.p i 0-w).toNat : ℕ),by have := dn (T.p i 0-w).toNat; omega⟩
    refine ⟨z,h1,?_⟩
    by_contra q
    have := h2 (z+1) (by omega)
    omega

/-- No three equal letters in a row. -/
lemma no_three (i w : ℤ) : ¬(T.R i w = T.R i (w+1) ∧ T.R i (w+1) = T.R i (w+2)) := by
  obtain ⟨i,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by ring⟩
  rintro ⟨h1,h2⟩
  obtain ⟨z,q1,q2⟩ := T.cover i w
  have s := T.step i z
  have v := val_bd (T.R i z)
  have l := T.last i (z+1)
  rcases (show T.p i (z+1) = w+1 ∨ T.p i (z+1) = w+2 by omega) with e | e
  · rw [e,add_sub_cancel_right,h1] at l
    cases q : T.R (i+1) (w+1) <;> simp [q] at l
  · rw [e,show w+2-1 = w+1 by ring,h2] at l
    cases q : T.R (i+1) (w+2) <;> simp [q] at l

lemma has_two (i w : ℤ) : T.R i w = true ∨ T.R i (w+1) = true ∨ T.R i (w+2) = true := by
  have := T.no_three i w
  cases h1 : T.R i w <;> cases h2 : T.R i (w+1) <;> cases h3 : T.R i (w+2) <;> simp_all

/-- The cut below, n rows down. -/
def pos : ℕ → ℤ → ℤ → ℤ
  | 0,_,z => z
  | n+1,i,z => pos n (i+1) (T.p i z)

/-- The mass at height n of the block of the letters [a,b) of R i. -/
def M (n : ℕ) (i a b : ℤ) : ℤ := T.pos n i b-T.pos n i a

lemma pos_mono (n : ℕ) : ∀ i, StrictMono (T.pos n i) := by
  induction n with
  | zero => intro i; exact strictMono_id
  | succ n ih => intro i; exact (ih (i+1)).comp (T.mono i)

lemma pos_add (d n : ℕ) : ∀ i z, T.pos (d+n) i z = T.pos n (i+d) (T.pos d i z) := by
  induction d with
  | zero => intro i z; simp [pos]
  | succ d ih =>
    intro i z
    rw [show d+1+n = d+n+1 by omega]
    change T.pos (d+n) (i+1) (T.p i z) = T.pos n (i+(d+1 : ℕ)) (T.pos d (i+1) (T.p i z))
    rw [ih,show i+1+(d : ℤ) = i+(d+1 : ℕ) by push_cast; ring]

lemma M_add (n : ℕ) (i a b c : ℤ) : T.M n i a c = T.M n i a b+T.M n i b c := by
  unfold M; ring
lemma M_mono (h : a ≤ b) (h' : c ≤ d) : T.M n i b c ≤ T.M n i a d := by
  have := (T.pos_mono n i).monotone h
  have := (T.pos_mono n i).monotone h'
  unfold M; omega
lemma M_nonneg (h : a ≤ b) : 0 ≤ T.M n i a b := by
  have := (T.pos_mono n i).monotone h
  unfold M; omega
lemma one_le (n : ℕ) (i s : ℤ) : 1 ≤ T.M n i s (s+1) := by
  have := (T.pos_mono n i) (show s < s+1 by omega)
  unfold M; omega

/-- The rays of first letters to the right of a cut. -/
def rayF : ℕ → ℤ → ℤ → Bool
  | 0,i,a => T.R (i+1) (T.p i a)
  | j+1,i,a => rayF j (i+1) (T.p i a)
def ray (i a : ℤ) : Ray := fun j => T.rayF j i a

lemma E_wo (i : ℤ) (m : ℕ) : ∀ a, E (T.R (i+1) (T.p i a)) (wo (T.R i) a m) =
    wo (T.R (i+1)) (T.p i a) (T.p i (a+m)-T.p i a).toNat := by
  induction m with
  | zero => intro a; simp [wo]
  | succ m ih =>
    intro a
    change replicate (val (T.R i a)) _++E (!T.R (i+1) (T.p i a)) (wo (T.R i) (a+1) m) = _
    rw [← T.next,ih]
    have s := T.step i a
    have e : (T.p i (a+(m+1 : ℕ))-T.p i a).toNat =
        val (T.R i a)+(T.p i (a+1+m)-T.p i (a+1)).toNat := by
      have := (T.mono i).monotone (show a+1 ≤ a+1+m by omega)
      rw [show a+((m+1 : ℕ) : ℤ) = a+1+m by push_cast; ring]; omega
    rw [e,wo_add,← s]
    congr 1
    have l := fun w => T.letter i a w
    rw [← T.first] at l
    cases h : T.R i a
    · rfl
    · have := l (T.p i a+1) (by omega) (by rw [s,h]; simp [val])
      change [_,_] = [_,_]
      rw [this]

/-- The mass of a block is the length of the expansion of its word. -/
theorem ell_right (n : ℕ) : ∀ i a (m : ℕ),
    (ell n (wo (T.R i) a m) (T.ray i a) : ℤ) = T.M n i a (a+m) := by
  induction n with
  | zero => intro i a m; change ((wo _ _ _).length : ℤ) = a+m-a; rw [length_wo]; ring
  | succ n ih =>
    intro i a m
    change (ell n (E (T.R (i+1) (T.p i a)) (wo (T.R i) a m)) (T.ray (i+1) (T.p i a)) : ℤ) = _
    rw [T.E_wo,ih]
    have := (T.mono i).monotone (show a ≤ a+m by omega)
    rw [show T.p i a+((T.p i (a+m)-T.p i a).toNat : ℤ) = T.p i (a+m) by omega]
    rfl

/-- The tower read backwards. -/
def mirror : Tower where
  R i z := T.R i (-1-z)
  p i z := -T.p i (-z)
  step i z := by
    have := T.step i (-1-z)
    rw [show -1-z+1 = -z by ring] at this
    rw [show -(z+1) = -1-z by ring]; omega
  letter i z w h1 h2 := by
    have a := T.letter i (-1-z) (-1-w) (by rw [show -(z+1) = -1-z by ring] at h2; omega)
      (by rw [show -1-z+1 = -z by ring]; omega)
    have b := T.last i 0
    rw [a]
    rw [neg_zero,show -1- -T.p i 0 = T.p i 0-1 by ring,b,sub_eq_add_neg,Int.bodd_add,Int.bodd_neg,Int.bodd_neg]
    cases T.R (i+1) (T.p i 0) <;> cases z.bodd <;> rfl

lemma pos_mirror (n : ℕ) : ∀ i z, T.mirror.pos n i z = -T.pos n i (-z) := by
  induction n with
  | zero => intro i z; simp [pos]
  | succ n ih =>
    intro i z
    change T.mirror.pos n (i+1) (-T.p i (-z)) = _
    rw [ih,neg_neg]; rfl
lemma M_mirror (n : ℕ) (i a b : ℤ) : T.mirror.M n i a b = T.M n i (-b) (-a) := by
  unfold M; rw [pos_mirror,pos_mirror]; ring
lemma ray_mirror (i z : ℤ) : T.mirror.ray i z = C (T.ray i (-z)) := by
  funext j
  change T.mirror.rayF j i z = !T.rayF j i (-z)
  induction j generalizing i z with
  | zero =>
    change T.R (i+1) (-1- -T.p i (-z)) = !T.R (i+1) (T.p i (-z))
    rw [show -1- -T.p i (-z) = T.p i (-z)-1 by ring,T.last]
  | succ j ih =>
    change T.mirror.rayF j (i+1) (-T.p i (-z)) = !T.rayF j (i+1) (T.p i (-z))
    rw [ih,neg_neg]

/-! ### One letter, and one against three -/

lemma one_right (n : ℕ) (i s : ℤ) : T.M n i s (s+1) = ell n [T.R i s] (T.ray i s) := by
  have := T.ell_right n i s 1
  rw [← Nat.cast_one,← this]; rfl
lemma one_left (n : ℕ) (i s : ℤ) : T.M n i s (s+1) = ell n [T.R i s] (C (T.ray i (s+1))) := by
  have := T.mirror.one_right n i (-(s+1))
  rw [M_mirror,ray_mirror,neg_neg,show -(-(s+1)+1) = s by ring] at this
  rw [this]
  change ((ell n [T.R i (-1- -(s+1))] _ : ℕ) : ℤ) = _
  rw [show -1- -(s+1) = s by ring]
lemma le_right (n : ℕ) (i s : ℤ) : T.M n i s (s+1) ≤ Lx n (T.ray i s) := by
  rw [one_right]; exact_mod_cast le_two n _ _
lemma le_left (n : ℕ) (i s : ℤ) : T.M n i s (s+1) ≤ Lx n (C (T.ray i (s+1))) := by
  rw [one_left]; exact_mod_cast le_two n _ _
lemma three (n : ℕ) (i s : ℤ) : (Lx n (T.ray i s) : ℤ) ≤ T.M n i s (s+3) := by
  have := T.ell_right n i s 3
  rw [show s+3 = s+(3 : ℕ) by norm_num,← this]
  have q := three_letters n (T.ray i s) (T.R i s) (T.R i (s+1)) (T.R i (s+2)) (T.has_two i s)
  have e : wo (T.R i) s 3 = [T.R i s,T.R i (s+1),T.R i (s+2)] := by
    simp only [wo]; rw [show s+1+1 = s+2 by ring]
  rw [e]; exact_mod_cast q

/-! ### Growth -/

lemma M_one (i a : ℤ) (m : ℕ) (h : 3 ≤ m) : (m : ℤ)+1 ≤ T.M 1 i a (a+m) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  change _ ≤ T.p i _-T.p i a
  have s1 := T.step i a
  have s2 := T.step i (a+1)
  have s3 := T.step i (a+1+1)
  have v1 := val_bd (T.R i a)
  have v2 := val_bd (T.R i (a+1))
  have v3 := val_bd (T.R i (a+1+1))
  have base : T.p i a+4 ≤ T.p i (a+1+1+1) := by
    rcases T.has_two i a with h | h | h
    · rw [h] at s1; simp only [val_true] at s1; omega
    · rw [h] at s2; simp only [val_true] at s2; omega
    · rw [show a+2 = a+1+1 by ring] at h
      rw [h] at s3; simp only [val_true] at s3; omega
  have more (m : ℕ) : T.p i (a+1+1+1)+m ≤ T.p i (a+1+1+1+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := T.lt i (a+1+1+1+m)
      rw [add_assoc (a+1+1+1) (m : ℤ) 1] at this; push_cast; omega
  have := more m
  rw [show a+((3+m : ℕ) : ℤ) = a+1+1+1+m by push_cast; ring]; push_cast; omega

lemma M_low (d : ℕ) : ∀ i a b, a+3 ≤ b → b-a+d ≤ T.M d i a b := by
  induction d with
  | zero => intro i a b _; change _ ≤ b-a; simp
  | succ d ih =>
    intro i a b h
    have o := T.M_one i a (b-a).toNat (by omega)
    rw [show a+((b-a).toNat : ℤ) = b by omega] at o
    change _ ≤ T.p i b-T.p i a at o
    have := ih (i+1) (T.p i a) (T.p i b) (by omega)
    change _ ≤ T.M d (i+1) (T.p i a) (T.p i b)
    push_cast; omega

lemma M_high (d : ℕ) : ∀ i a b, a ≤ b → T.M d i a b ≤ 2^d*(b-a) := by
  induction d with
  | zero => intro i a b _; change b-a ≤ _; simp
  | succ d ih =>
    intro i a b h
    have o (m : ℕ) : T.p i (a+m)-T.p i a ≤ 2*m := by
      induction m with
      | zero => simp
      | succ m ih =>
        have := T.step i (a+m)
        have := (val_bd (T.R i (a+m))).2
        push_cast; rw [← add_assoc]; omega
    have o := o (b-a).toNat
    rw [show a+((b-a).toNat : ℤ) = b by omega] at o
    refine (ih (i+1) (T.p i a) (T.p i b) ((T.mono i).monotone h)).trans ?_
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

/-- A letter 2 has many descendants. -/
lemma two_low (d : ℕ) (h : T.R i t = true) : (d : ℤ)+3 ≤ T.M (3+d) i t (t+1) := by
  have key : 3 ≤ T.M 3 i t (t+1) := by
    have s := T.step i t
    rw [h] at s; simp only [val_true] at s
    set u := T.p i t with hu
    have s1 := T.step (i+1) u
    have s2 := T.step (i+1) (u+1)
    have v1 := val_bd (T.R (i+1) u)
    have v2 := val_bd (T.R (i+1) (u+1))
    change 3 ≤ T.p (i+1+1) (T.p (i+1) (T.p i (t+1)))-T.p (i+1+1) (T.p (i+1) u)
    rw [s,show u+((2 : ℕ) : ℤ) = u+1+1 by push_cast; ring]
    by_cases q : T.p (i+1) (u+1+1) = T.p (i+1) u+1+1
    · have n := T.next (i+1) u
      rw [show T.p (i+1) (u+1) = T.p (i+1) u+1 by omega] at n
      have a1 := T.step (i+1+1) (T.p (i+1) u)
      have a2 := T.step (i+1+1) (T.p (i+1) u+1)
      rw [q]
      rw [n] at a2
      cases e : T.R (i+1+1) (T.p (i+1) u) <;> rw [e] at a1 a2 <;>
        simp only [val_true,val_false,Bool.not_true,Bool.not_false] at a1 a2 <;> omega
    · have a (z : ℤ) : T.p (i+1+1) z+1 ≤ T.p (i+1+1) (z+1) := T.lt _ _
      have b := (T.mono (i+1+1)).monotone (show T.p (i+1) u+1+1+1 ≤ T.p (i+1) (u+1+1) by omega)
      have := a (T.p (i+1) u); have := a (T.p (i+1) u+1); have := a (T.p (i+1) u+1+1)
      omega
  have e : T.M (3+d) i t (t+1) = T.M d (i+(3 : ℕ)) (T.pos 3 i t) (T.pos 3 i (t+1)) := by
    unfold M; rw [T.pos_add,T.pos_add]
  have k' : 3 ≤ T.pos 3 i (t+1)-T.pos 3 i t := key
  have := T.M_low d (i+(3 : ℕ)) (T.pos 3 i t) (T.pos 3 i (t+1)) (by omega)
  rw [e]; omega

/-- A block of m letters, each of mass at most X. -/
lemma M_sum {X : ℤ} (n : ℕ) (i a : ℤ) (m : ℕ)
    (h : ∀ s, a ≤ s → s < a+m → T.M n i s (s+1) ≤ X) : T.M n i a (a+m) ≤ m*X := by
  induction m with
  | zero => simp [M]
  | succ m ih =>
    have a1 := ih fun s h1 h2 => h s h1 (by push_cast; omega)
    have a2 := h (a+m) (by omega) (by push_cast; omega)
    have := T.M_add n i a (a+m) (a+m+1)
    push_cast; rw [← add_assoc,this]; linarith

end Tower
end Kol.Lc
#print axioms Kol.Lc.Tower.ell_right
#print axioms Kol.Lc.Tower.two_low
