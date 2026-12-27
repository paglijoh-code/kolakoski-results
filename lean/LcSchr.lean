import LcBase

/-!
# local-comparison, Lemma 8: short paths in the graphs of g₁ and g₂

* `Lt`, `Wo`: letters g₁, g₂ and their inverses, and words in them; `ap w` is the action on rays.
* `sec`, `ep`, `de`: the action below a first letter, and the two parities of a word.
* `Pa s t a b k y z`: a path of cost k from y to z whose steps are s (cost a) and t (cost b), in
  either direction.
* `flip_at`: with one word of each type, any bit of any ray can be changed at cost O(2^(L/2)).
-/

namespace Kol.Lc.Schr
open List

/-- A letter: (c, false) is the map g c, and (c, true) its inverse. -/
abbrev Le := Bool × Bool
abbrev Wo := List Le

def le1 (l : Le) (y : Ray) : Ray := if l.2 then C (g l.1 (C y)) else g l.1 y
def ap : Wo → Ray → Ray
  | [],y => y
  | l::w,y => le1 l (ap w y)

lemma ap_append (u v : Wo) (y : Ray) : ap (u++v) y = ap u (ap v y) := by
  induction u with
  | nil => rfl
  | cons l u ih => exact congrArg (le1 l) ih

/-- The parity of the number of letters: does the word change the first letter? -/
def ep : Wo → Bool
  | [] => false
  | _::w => !ep w
/-- The parity of the number of letters g₁, g₁⁻¹. -/
def de : Wo → Bool
  | [] => false
  | l::w => (!l.1) ^^ de w

/-- The action of one letter below the first letter b. -/
def se1 : Le → Bool → Wo
  | (false,false),b => [(b,false)]
  | (true,false),b => [(b,false),(b,false)]
  | (false,true),b => [(!b,true)]
  | (true,true),b => [(!b,true),(!b,true)]

def sec : Wo → Bool → Wo
  | [],_ => []
  | l::w,b => se1 l (b ^^ ep w)++sec w b

lemma ep_append (u v : Wo) : ep (u++v) = (ep u ^^ ep v) := by
  induction u with
  | nil => simp [ep]
  | cons l u ih => simp [ep,ih]
lemma de_append (u v : Wo) : de (u++v) = (de u ^^ de v) := by
  induction u with
  | nil => simp [de]
  | cons l u ih => simp [de,ih]

lemma le1_co (l : Le) (b : Bool) (u : Ray) : le1 l (co b u) = co (!b) (ap (se1 l b) u) := by
  obtain ⟨c,i⟩ := l
  cases i <;> cases c <;> cases b <;> simp [le1,se1,ap]

lemma ap_co (w : Wo) (b : Bool) (u : Ray) : ap w (co b u) = co (b ^^ ep w) (ap (sec w b) u) := by
  induction w with
  | nil => simp [ap,ep,sec]
  | cons l w ih =>
    change le1 l _ = _
    rw [ih,le1_co,sec,ap_append]
    congr 1
    cases b <;> cases h : ep w <;> simp [ep,h]

lemma ep_se1 (l : Le) (b : Bool) : ep (se1 l b) = !l.1 := by
  obtain ⟨c,i⟩ := l
  cases i <;> cases c <;> cases b <;> rfl
lemma de_se1 (l : Le) : (de (se1 l false) ^^ de (se1 l true)) = !l.1 := by
  obtain ⟨c,i⟩ := l
  cases i <;> cases c <;> rfl

lemma ep_sec (w : Wo) (b : Bool) : ep (sec w b) = de w := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [sec,ep_append,ih,ep_se1,de]

lemma de_sec (w : Wo) : (de (sec w false) ^^ de (sec w true)) = de w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [sec,sec,de_append,de_append,de,← ih,← de_se1 l]
    cases ep w <;> cases h1 : de (se1 l false) <;> cases h2 : de (se1 l true) <;>
      cases de (sec w false) <;> cases de (sec w true) <;> simp [h1,h2]

/-- Equal first n letters. -/
def Ag (n : ℕ) (x y : Ray) : Prop := ∀ i < n, x i = y i

lemma Ag.symm {n : ℕ} {x y : Ray} (h : Ag n x y) : Ag n y x := fun i hi => (h i hi).symm
lemma Ag.trans {n : ℕ} {x y z : Ray} (h : Ag n x y) (h' : Ag n y z) : Ag n x z :=
  fun i hi => (h i hi).trans (h' i hi)
lemma Ag.mono {n m : ℕ} {x y : Ray} (h : Ag n x y) (l : m ≤ n) : Ag m x y :=
  fun i hi => h i (hi.trans_le l)
lemma Ag.succ {n : ℕ} {x y : Ray} (h : Ag n x y) (e : x n = y n) : Ag (n+1) x y := fun i hi => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | q
  · exact h i q
  · rw [q]; exact e
lemma Ag.co {n : ℕ} {x y : Ray} (h : Ag n x y) (b : Bool) : Ag (n+1) (co b x) (co b y) :=
  fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact h i (by omega)

lemma ag_ap (w : Wo) {n : ℕ} {x y : Ray} (h : Ag n x y) : Ag n (ap w x) (ap w y) := by
  induction w with
  | nil => exact h
  | cons l w ih =>
    change Ag n (le1 l _) (le1 l _)
    unfold le1
    split
    · intro i hi
      have := g_congr (c := l.1) (n := n) (x := C (ap w x)) (y := C (ap w y))
        (fun j hj => congrArg (!·) (ih j hj)) i hi
      exact congrArg (!·) this
    · exact g_congr ih

/-- The inverse word. -/
def iv : Wo → Wo
  | [] => []
  | l::w => iv w++[(l.1,!l.2)]

lemma le1_iv (l : Le) (y : Ray) : le1 (l.1,!l.2) (le1 l y) = y := by
  obtain ⟨c,i⟩ := l
  cases i
  · simp [le1]
  · simp [le1]

lemma iv_ap (w : Wo) (y : Ray) : ap (iv w) (ap w y) = y := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [iv,ap_append]
    change ap (iv w) (le1 _ (le1 l (ap w y))) = y
    rw [le1_iv,ih]

lemma iv_iv (w : Wo) : iv (iv w) = w := by
  have a (u : Wo) (l : Le) : iv (u++[l]) = (l.1,!l.2)::iv u := by
    induction u with
    | nil => rfl
    | cons m u ih => rw [cons_append,iv,ih,iv]; rfl
  induction w with
  | nil => rfl
  | cons l w ih => rw [iv,a,ih]; simp

lemma ap_iv (w : Wo) (y : Ray) : ap w (ap (iv w) y) = y := by
  have := iv_ap (iv w) y
  rwa [iv_iv] at this

/-- Paths with steps s and t of costs a and b. -/
inductive Pa (s t : Ray → Ray) (a b : ℕ) : ℕ → Ray → Ray → Prop
  | nil (y) : Pa s t a b 0 y y
  | s {k y z} : Pa s t a b k y z → Pa s t a b (k+a) y (s z)
  | si {k y z} : Pa s t a b k y (s z) → Pa s t a b (k+a) y z
  | t {k y z} : Pa s t a b k y z → Pa s t a b (k+b) y (t z)
  | ti {k y z} : Pa s t a b k y (t z) → Pa s t a b (k+b) y z

variable {s t : Ray → Ray} {a b k l : ℕ} {x y z : Ray}

lemma Pa.trans (h : Pa s t a b k x y) (h' : Pa s t a b l y z) : Pa s t a b (k+l) x z := by
  induction h' with
  | nil => exact h
  | s _ ih => rw [← add_assoc]; exact (ih h).s
  | si _ ih => rw [← add_assoc]; exact (ih h).si
  | t _ ih => rw [← add_assoc]; exact (ih h).t
  | ti _ ih => rw [← add_assoc]; exact (ih h).ti

lemma Pa.symm (h : Pa s t a b k x y) : Pa s t a b k y x := by
  induction h with
  | nil => exact .nil _
  | s _ ih =>
    rename_i k y z _
    have := (Pa.si (.nil (s z)) : Pa s t a b (0+a) (s z) z).trans ih
    rwa [zero_add,add_comm] at this
  | si _ ih =>
    rename_i k y z _
    have := (Pa.s (.nil z) : Pa s t a b (0+a) z (s z)).trans ih
    rwa [zero_add,add_comm] at this
  | t _ ih =>
    rename_i k y z _
    have := (Pa.ti (.nil (t z)) : Pa s t a b (0+b) (t z) z).trans ih
    rwa [zero_add,add_comm] at this
  | ti _ ih =>
    rename_i k y z _
    have := (Pa.t (.nil z) : Pa s t a b (0+b) z (t z)).trans ih
    rwa [zero_add,add_comm] at this

/-- Replace every step by a path. -/
lemma Pa.map {s' t' : Ray → Ray} {a' b' : ℕ} (φ : Ray → Ray)
    (hs : ∀ y, Pa s' t' a' b' a (φ y) (φ (s y))) (ht : ∀ y, Pa s' t' a' b' b (φ y) (φ (t y)))
    (h : Pa s t a b k x y) : Pa s' t' a' b' k (φ x) (φ y) := by
  induction h with
  | nil => exact .nil _
  | s _ ih => exact ih.trans (hs _)
  | si _ ih => exact ih.trans (hs _).symm
  | t _ ih => exact ih.trans (ht _)
  | ti _ ih => exact ih.trans (ht _).symm

/-- The cost of changing the bit at place L. -/
def Fc : ℕ → ℕ → ℕ → ℕ
  | 0,a,_ => a
  | L+1,a,b => 2*a+Fc L b (2*a)

/-- **Power flips.** s changes the first letter and t does not, both of odd type. Then the letter
at place L of any ray can be changed, with the letters before it kept. -/
theorem flip_at (L : ℕ) : ∀ (s t : Wo) (a b : ℕ) (z : Ray), ep s = true → de s = true →
    ep t = false → de t = true →
    ∃ k ≤ Fc L a b, ∃ z', Pa (ap s) (ap t) a b k z z' ∧ Ag L z z' ∧ z' L = !z L := by
  induction L with
  | zero =>
    intro s t a b z h1 _ _ _
    refine ⟨0+a,by rw [zero_add]; exact le_rfl,ap s z,.s (.nil z),fun i hi => absurd hi (Nat.not_lt_zero _),?_⟩
    rw [← co_tl z,ap_co,h1]; simp [co]
  | succ L ih =>
    intro s t a b z h1 h2 h3 h4
    obtain ⟨r,hr⟩ : ∃ r, de (sec t r) = true := by
      have := de_sec t
      rw [h4] at this
      cases h : de (sec t false)
      · exact ⟨true,by simpa [h] using this⟩
      · exact ⟨false,h⟩
    have e0 : ep (s++s) = false := by rw [ep_append,h1]; rfl
    have d0 : de (s++s) = false := by rw [de_append,h2]; rfl
    -- the section of s² at r
    have key : ∀ y : Ray, y 0 = r → ∃ k ≤ Fc L b (2*a), ∃ z',
        Pa (ap s) (ap t) a b k y z' ∧ Ag (L+1) y z' ∧ z' (L+1) = !y (L+1) := by
      intro y hy
      have es : sec (s++s) r = sec s (r ^^ ep s)++sec s r := by
        have a (u v : Wo) (b : Bool) : sec (u++v) b = sec u (b ^^ ep v)++sec v b := by
          induction u with
          | nil => rfl
          | cons l u ih =>
            rw [cons_append,sec,sec,ih,ep_append,append_assoc]
            cases b <;> cases ep u <;> cases ep v <;> rfl
        exact a s s r
      have d1 : de (sec (s++s) r) = true := by
        have := de_sec s
        rw [h2] at this
        rw [es,de_append,h1]
        cases r
        · change (de (sec s true) ^^ de (sec s false)) = true
          rw [Bool.xor_comm]; exact this
        · exact this
      obtain ⟨k,hk,z',p,ag,ne⟩ := ih (sec t r) (sec (s++s) r) b (2*a) (tl y)
        (by rw [ep_sec,h4]) hr (by rw [ep_sec,d0]) d1
      have ey : co r (tl y) = y := by rw [← hy]; exact co_tl y
      refine ⟨k,hk,co r z',?_,?_,?_⟩
      · have := p.map (s' := ap s) (t' := ap t) (a' := a) (b' := b) (co r) (fun u => ?_)
          (fun u => ?_)
        · rwa [ey] at this
        · have e : co r (ap (sec t r) u) = ap t (co r u) := by rw [ap_co,h3]; simp
          rw [e]
          have := (Pa.t (.nil (co r u)) : Pa (ap s) (ap t) a b (0+b) _ _)
          rwa [zero_add] at this
        · have e : co r (ap (sec (s++s) r) u) = ap s (ap s (co r u)) := by
            rw [← ap_append,ap_co,e0]; simp
          rw [e]
          have := (Pa.s (Pa.s (.nil (co r u))) : Pa (ap s) (ap t) a b (0+a+a) _ _)
          rwa [zero_add,← two_mul] at this
      · have := ag.co r
        rwa [ey] at this
      · exact ne
    by_cases q : z 0 = r
    · obtain ⟨k,hk,z',h⟩ := key z q
      exact ⟨k,hk.trans (Nat.le_add_left _ _),z',h⟩
    · have q' : ap s z 0 = r := by
        rw [← co_tl z,ap_co,h1]
        change (z 0 ^^ true) = r
        revert q; cases z 0 <;> cases r <;> simp
      obtain ⟨k,hk,z',p,ag,ne⟩ := key _ q'
      refine ⟨0+a+k+a,by rw [Fc]; omega,ap (iv s) z',?_,?_,?_⟩
      · refine Pa.si ?_
        rw [ap_iv]
        exact (Pa.s (.nil z)).trans p
      · have := ag_ap (iv s) ag
        rwa [iv_ap] at this
      · by_contra n
        have n' : z (L+1) = ap (iv s) z' (L+1) := by
          revert n; cases z (L+1) <;> cases ap (iv s) z' (L+1) <;> simp
        have w := ag_ap (iv s) ag
        rw [iv_ap] at w
        have := ag_ap s (w.succ n') (L+1) (Nat.lt_succ_self _)
        rw [ap_iv,ne] at this
        revert this; cases ap s z (L+1) <;> simp

end Kol.Lc.Schr
