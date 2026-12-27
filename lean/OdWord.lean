import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! odometer-dichotomy, Section 3: crossing maps over any two letters with odd sum.

A letter is a Bool and `v` gives its value, so `v false = a` and `v true = b`. `X c w` is the
word with run lengths w and first letter c, and `g w s` is the state s carried across w. -/
namespace Kol.Od
open List
variable (v : Bool → ℕ)

/-- The word with run lengths w and first letter c. -/
def X (c : Bool) : List Bool → List Bool
  | [] => []
  | x :: w => replicate (v x) c ++ X (!c) w

/-- The sum of the letters. -/
def S (w : List Bool) : ℕ := (w.map v).sum

/-- The state s after crossing the word w. -/
def g : List Bool → List Bool → List Bool
  | _, [] => []
  | w, c :: s => (c ^^ w.length.bodd) :: g (X v c w) s

variable {v}
@[simp] lemma X_nil (c : Bool) : X v c [] = [] := rfl
@[simp] lemma X_cons (c x : Bool) (w : List Bool) :
    X v c (x :: w) = replicate (v x) c ++ X v (!c) w := rfl
@[simp] lemma S_nil : S v [] = 0 := rfl
@[simp] lemma S_cons (x : Bool) (w : List Bool) : S v (x :: w) = v x+S v w := by simp [S]
@[simp] lemma S_append (u w : List Bool) : S v (u++w) = S v u+S v w := by simp [S]

lemma length_X (c : Bool) (w : List Bool) : (X v c w).length = S v w := by
  induction w generalizing c with
  | nil => rfl
  | cons x w ih => simp [ih]

lemma X_append (c : Bool) (u w : List Bool) :
    X v c (u++w) = X v c u ++ X v (c ^^ u.length.bodd) w := by
  induction u generalizing c with
  | nil => simp
  | cons x u ih =>
    rw [cons_append,X_cons,X_cons,ih,append_assoc,length_cons,Nat.bodd_succ]
    congr 3; cases c <;> cases u.length.bodd <;> rfl

lemma X_not (c : Bool) (w : List Bool) : X v (!c) w = (X v c w).map (!·) := by
  induction w generalizing c with
  | nil => rfl
  | cons x w ih => simp only [X_cons,map_append,map_replicate,ih]

@[simp] lemma length_g (w s : List Bool) : (g v w s).length = s.length := by
  induction s generalizing w with
  | nil => rfl
  | cons c s ih => simp [g,ih]

lemma g_append (u w s : List Bool) : g v (u++w) s = g v w (g v u s) := by
  induction s generalizing u w with
  | nil => rfl
  | cons c s ih =>
    simp only [g,X_append,ih,length_append,Nat.bodd_add]
    congr 1; cases c <;> cases u.length.bodd <;> cases w.length.bodd <;> rfl

@[simp] lemma g_nil (s : List Bool) : g v [] s = s := by
  induction s with
  | nil => rfl
  | cons c s ih => simp [g,ih]

lemma g_inj (w : List Bool) {s t : List Bool} (h : g v w s = g v w t) : s = t := by
  induction s generalizing w t with
  | nil => cases t with
    | nil => rfl
    | cons d t => simp [g] at h
  | cons c s ih => cases t with
    | nil => simp [g] at h
    | cons d t =>
      simp only [g,cons.injEq] at h
      obtain rfl : c = d := by
        have := h.1; revert this
        cases c <;> cases d <;> cases w.length.bodd <;> simp
      rw [ih _ h.2]

/-- The first entries of a state move by themselves. -/
lemma g_take (w s : List Bool) (j : ℕ) : (g v w s).take j = g v w (s.take j) := by
  induction s generalizing w j with
  | nil => simp [g]
  | cons c s ih => cases j with
    | zero => rfl
    | succ j => simp [g,ih]

variable (v) in
/-- Crossing w moves no state of depth k. -/
def Fixes (k : ℕ) (w : List Bool) : Prop := ∀ s : List Bool, s.length = k → g v w s = s

/-- Fact (4). -/
lemma fixes_succ (k : ℕ) (w : List Bool) :
    Fixes v (k+1) w ↔ w.length.bodd = false ∧ ∀ c, Fixes v k (X v c w) := by
  constructor
  · intro h
    have a : ∀ c (s : List Bool), s.length = k → (c ^^ w.length.bodd) = c ∧ g v (X v c w) s = s :=
      fun c s hs => by simpa [g] using h (c :: s) (by simp [hs])
    refine ⟨?_,fun c s hs => (a c s hs).2⟩
    simpa using (a false (replicate k false) (by simp)).1
  · rintro ⟨a,b⟩ s hs
    cases s with
    | nil => simp at hs
    | cons c s => simp only [g,a,Bool.xor_false,b c s (by simpa using hs)]

variable (v) in
/-- The sums of the letters at the odd and at the even places. -/
def oe : List Bool → ℤ × ℤ
  | [] => (0,0)
  | x :: w => ((v x : ℤ)+(oe w).2,(oe w).1)

lemma oe_sum (w : List Bool) : (S v w : ℤ) = (oe v w).1+(oe v w).2 := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [S_cons,oe]; push_cast; rw [ih]; ring

lemma S_rep (n : ℕ) (c : Bool) : S v (replicate n c) = n*v c := by simp [S]

lemma S_X (c : Bool) (w : List Bool) :
    (S v (X v c w) : ℤ) = v c*(oe v w).1+v (!c)*(oe v w).2 := by
  induction w generalizing c with
  | nil => simp [oe]
  | cons x w ih =>
    simp only [X_cons,S_append,S_rep,oe]; push_cast; rw [ih,Bool.not_not]; ring

lemma S_both (w : List Bool) (c : Bool) :
    (S v (X v c w)+S v (X v (!c) w) : ℤ) = (v false+v true)*S v w := by
  rw [S_X,S_X,oe_sum,Bool.not_not]; cases c <;> simp <;> ring

lemma oe_not (w : List Bool) : (oe v w).1+(oe v (w.map (!·))).1 =
      (v false+v true)*((w.length+1)/2 : ℕ) ∧
    (oe v w).2+(oe v (w.map (!·))).2 = (v false+v true)*(w.length/2 : ℕ) := by
  induction w with
  | nil => simp [oe]
  | cons x w ih =>
    simp only [oe,map_cons,length_cons]
    refine ⟨?_,ih.1⟩
    rw [show (w.length+1+1)/2 = w.length/2+1 by omega]
    push_cast
    have := ih.2
    push_cast at this
    have e : (v x+v (!x) : ℤ) = v false+v true := by cases x <;> simp [add_comm]
    linear_combination this+e

lemma cop (h : Odd (v false+v true)) (k : ℕ) :
    IsCoprime ((2:ℤ)^k) ((v false : ℤ)+v true) := by
  refine IsCoprime.pow_left ?_
  obtain ⟨m,hm⟩ := h
  exact ⟨-m,1,by have : ((v false : ℤ)+v true) = 2*m+1 := by exact_mod_cast hm
                 rw [this]; ring⟩

lemma cop' (h : Odd (v false+v true)) (k : ℕ) :
    IsCoprime ((2:ℤ)^k) ((v false : ℤ)-v true) := by
  refine IsCoprime.pow_left ?_
  obtain ⟨m,hm⟩ := h
  exact ⟨-(m-v true),1,by have : ((v false : ℤ)+v true) = 2*m+1 := by exact_mod_cast hm
                          linear_combination this⟩

/-- **Lemma 4**: a word that moves no state of depth 2k has sum divisible by 2^k. -/
theorem lemma_four (h : Odd (v false+v true)) (k : ℕ) :
    ∀ w, Fixes v (2*k) w → (2:ℤ)^k ∣ S v w := by
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    have one : ∀ u, Fixes v (2*k+1) u → (2:ℤ)^k ∣ (oe v u).1 ∧ (2:ℤ)^k ∣ (oe v u).2 := by
      intro u hu
      have q := ((fixes_succ _ _).1 hu).2
      have a := ih _ (q false)
      have b := ih _ (q true)
      rw [S_X] at a b
      simp only [Bool.not_false,Bool.not_true] at a b
      constructor
      · refine (cop h k).dvd_of_dvd_mul_left ((cop' h k).dvd_of_dvd_mul_left ?_)
        have := (a.mul_left (v false)).sub (b.mul_left (v true))
        convert this using 1; ring
      · refine (cop h k).dvd_of_dvd_mul_left ((cop' h k).dvd_of_dvd_mul_left ?_)
        have := (b.mul_left (v false)).sub (a.mul_left (v true))
        convert this using 1; ring
    intro w hw
    have q := ((fixes_succ (2*k+1) w).1 hw).2
    obtain ⟨_,a2⟩ := one _ (q false)
    obtain ⟨_,b2⟩ := one _ (q true)
    have ev := ((fixes_succ _ _).1 (q false)).1
    have n := oe_not (v := v) (X v false w)
    rw [← X_not,Bool.not_false] at n
    have l : ((X v false w).length+1)/2 = (X v false w).length/2 := by
      have := Nat.mod_two_of_bodd (X v false w).length
      rw [ev] at this; simp at this; omega
    rw [l] at n
    have s := S_both (v := v) w false
    rw [Bool.not_false,oe_sum,oe_sum] at s
    refine (cop h (k+1)).dvd_of_dvd_mul_left ?_
    obtain ⟨x,hx⟩ := a2
    obtain ⟨y,hy⟩ := b2
    exact ⟨x+y,by rw [← s,pow_succ]; linear_combination n.1-n.2+2*hx+2*hy⟩

/-! ### Corollary 5 -/

/-- The states of depth k. -/
abbrev St (k : ℕ) := List.Vector Bool k

variable (v) in
/-- Crossing a word, as a permutation of the states of depth k. -/
noncomputable def gp (k : ℕ) (w : List Bool) : Equiv.Perm (St k) :=
  Equiv.ofBijective (fun s => ⟨g v w s.1,by rw [length_g]; exact s.2⟩)
    (Finite.injective_iff_bijective.1 fun s t h =>
      Subtype.ext (g_inj w (congrArg Subtype.val h)))

lemma gp_val (k : ℕ) (w : List Bool) (s : St k) : (gp v k w s).1 = g v w s.1 := rfl

lemma gp_append (k : ℕ) (u w : List Bool) : gp v k (u++w) = gp v k w*gp v k u := by
  ext1 s; exact Subtype.ext (g_append u w s.1)
lemma gp_nil (k : ℕ) : gp v k [] = 1 := by ext1 s; exact Subtype.ext (g_nil s.1)

lemma gp_fixes {k : ℕ} {w : List Bool} (h : gp v k w = 1) : Fixes v k w := fun s hs => by
  have := congrArg (fun p : Equiv.Perm (St k) => (p ⟨s,hs⟩).1) h
  exact this

variable (v) in
/-- The group generated by the two crossing maps of depth k. -/
noncomputable def G (k : ℕ) : Subgroup (Equiv.Perm (St k)) :=
  Subgroup.closure (Set.range fun c : Bool => gp v k [c])

lemma gp_mem (k : ℕ) (w : List Bool) : gp v k w ∈ G v k := by
  induction w with
  | nil => rw [gp_nil]; exact one_mem _
  | cons c w ih =>
    rw [show c :: w = [c]++w from rfl,gp_append]
    exact mul_mem ih (Subgroup.subset_closure ⟨c,rfl⟩)

lemma gp_inv (k : ℕ) (w : List Bool) : ∃ u, gp v k u = (gp v k w)⁻¹ := by
  have a : ∀ n : ℕ, ∃ u, gp v k u = gp v k w^n := fun n => by
    induction n with
    | zero => exact ⟨[],by rw [gp_nil,pow_zero]⟩
    | succ n ih => obtain ⟨u,hu⟩ := ih; exact ⟨w++u,by rw [gp_append,hu,pow_succ]⟩
  obtain ⟨u,hu⟩ := a (orderOf (gp v k w)-1)
  refine ⟨u,hu.trans (eq_inv_of_mul_eq_one_left ?_)⟩
  rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos _),pow_orderOf_eq_one]

/-- Every element of the group is the crossing map of a word. -/
lemma exists_word (k : ℕ) {p : Equiv.Perm (St k)} (hp : p ∈ G v k) : ∃ w, gp v k w = p := by
  induction hp using Subgroup.closure_induction with
  | mem x hx => obtain ⟨c,rfl⟩ := hx; exact ⟨[c],rfl⟩
  | one => exact ⟨[],gp_nil k⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx; obtain ⟨w,rfl⟩ := hy; exact ⟨w++u,gp_append k w u⟩
  | inv x _ hx => obtain ⟨u,rfl⟩ := hx; exact gp_inv k u

lemma sum_eq (h : Odd (v false+v true)) (k : ℕ) {w w' : List Bool}
    (e : gp v (2*k) w = gp v (2*k) w') : (S v w : ZMod (2^k)) = S v w' := by
  obtain ⟨u,hu⟩ := gp_inv (v := v) (2*k) w
  have z : ∀ x, gp v (2*k) x = gp v (2*k) w → (S v x : ZMod (2^k))+S v u = 0 := fun x hx => by
    have a := lemma_four h k (x++u) (gp_fixes (by rw [gp_append,hu,hx,inv_mul_cancel]))
    rw [← Nat.cast_add,← S_append]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (by exact_mod_cast a)
  exact add_right_cancel ((z w rfl).trans (z w' e.symm).symm)

/-- **Corollary 5**: a homomorphism from the group of depth 2k to ℤ/2^k that sends the crossing
map of each letter to the letter. -/
theorem corollary_five (h : Odd (v false+v true)) (k : ℕ) :
    ∃ l : G v (2*k) →* Multiplicative (ZMod (2^k)),
      ∀ w, l ⟨gp v (2*k) w,gp_mem _ w⟩ = Multiplicative.ofAdd (S v w : ZMod (2^k)) := by
  choose f hf using fun p : G v (2*k) => exists_word (2*k) p.2
  refine ⟨MonoidHom.mk' (fun p => Multiplicative.ofAdd (S v (f p) : ZMod (2^k))) fun p q => ?_,
    fun w => congrArg Multiplicative.ofAdd (sum_eq h k (hf _))⟩
  rw [← ofAdd_add,add_comm,← Nat.cast_add,← S_append]
  refine congrArg _ (sum_eq h k ?_)
  rw [gp_append,hf,hf,hf]; rfl

#print axioms lemma_four
#print axioms corollary_five
end Kol.Od
