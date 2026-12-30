import Mathlib

/-!
# relatives/two-adic, §§1 and 3: columns, crossing maps and transitivity

Public note `results/relatives/two-adic/NOTE.md`. The alphabet is {1,b}. A letter is a `Bool`:
`true` is b and `false` is 1. A finite column is a list of letters.

* `vl b c`: the number that the letter c stands for. `xp b i w`: the word E_i(w).
* `It b w v`: the word W_k, k = |v|, obtained from w by expanding with the digits v.
* `cr b w y`: the column after crossing the word w from the column y. `cr_cons_one` is (1).
* `lemma_one`: **Lemma 1**. `trans`: the core of **Lemma 2**.
-/

namespace Kol.Tw
open List

/-- The number that a letter stands for. -/
def vl (b : ℕ) (c : Bool) : ℕ := if c then b else 1

/-- E_i(w): runs with the lengths w₁, w₂, … and alternating letters, the first run of letters i. -/
def xp (b : ℕ) : Bool → List Bool → List Bool
  | _,[] => []
  | i,c::w => replicate (vl b c) i++xp b (!i) w

/-- W_k for w = W₀ and the digits v = y₀…y_{k−1}. -/
def It (b : ℕ) : List Bool → List Bool → List Bool
  | w,[] => w
  | w,i::v => It b (xp b i w) v

/-- The column after crossing the word w. -/
def cr (b : ℕ) : List Bool → List Bool → List Bool
  | _,[] => []
  | w,i::u => (i ^^ w.length.bodd)::cr b (xp b i w) u

variable {b : ℕ}

lemma xp_app (x y : List Bool) : ∀ i, xp b i (x++y) = xp b i x++xp b (i ^^ x.length.bodd) y := by
  induction x with
  | nil => intro i; simp [xp]
  | cons c x ih =>
    intro i
    rw [cons_append,xp,xp,ih,append_assoc,length_cons,Nat.bodd_succ]
    cases i <;> cases x.length.bodd <;> rfl

lemma xp_not (w : List Bool) : ∀ i, xp b (!i) w = (xp b i w).map not := by
  induction w with
  | nil => intro i; rfl
  | cons c w ih => intro i; rw [xp,xp,map_append,ih,map_replicate]

@[simp] lemma length_cr (w y : List Bool) : (cr b w y).length = y.length := by
  induction y generalizing w with
  | nil => rfl
  | cons i u ih => simp [cr,ih]

lemma cr_nil (y : List Bool) : cr b [] y = y := by
  induction y with
  | nil => rfl
  | cons i u ih => simp [cr,xp,ih]

lemma cr_app (x y u : List Bool) : cr b (x++y) u = cr b y (cr b x u) := by
  induction u generalizing x y with
  | nil => rfl
  | cons i u ih =>
    simp only [cr]
    rw [xp_app,ih,length_append,Nat.bodd_add]
    cases i <;> cases x.length.bodd <;> cases y.length.bodd <;> rfl

lemma cr_rep (c : Bool) (n : ℕ) (u : List Bool) : cr b (replicate n c) u = (cr b [c])^[n] u := by
  induction n generalizing u with
  | zero => exact cr_nil u
  | succ n ih =>
    rw [Function.iterate_succ_apply,← ih,← cr_app]; rfl

/-- **(1)**: g_c(iu) = i′·g_i^c(u). -/
theorem cr_cons_one (c i : Bool) (u : List Bool) :
    cr b [c] (i::u) = (!i)::(cr b [i])^[vl b c] u := by
  rw [← cr_rep]; simp [cr,xp]

lemma It_append (w u v : List Bool) : It b w (u++v) = It b (It b w u) v := by
  induction u generalizing w with
  | nil => rfl
  | cons i u ih => exact ih _

/-- **Lemma 1**: the digits v are changed by the parities of W₀, W₁, …; below v one crosses W_k. -/
theorem cr_append (w v u : List Bool) : cr b w (v++u) = cr b w v++cr b (It b w v) u := by
  induction v generalizing w with
  | nil => rfl
  | cons i v ih => simp [cr,ih,It]

/-- **Lemma 1**: the digit after v changes if and only if |W_k| is odd, k = |v|. -/
theorem lemma_one (w v u : List Bool) (i : Bool) :
    (cr b w (v++i::u)).getD v.length false = (i ^^ (It b w v).length.bodd) := by
  rw [cr_append]
  have h : (cr b w v).length = v.length := length_cr _ _
  rw [getD_append_right _ _ _ _ h.le,h,Nat.sub_self]; rfl

lemma It_app (x y v : List Bool) : It b (x++y) v = It b x v++It b y (cr b x v) := by
  induction v generalizing x y with
  | nil => rfl
  | cons i v ih => simp only [It,cr]; rw [xp_app,ih]

/-! ## Parities -/

/-- The parity of the number of ones. -/
def o (w : List Bool) : Bool := (w.count false).bodd
/-- The parity of the number of letters b. -/
def t (w : List Bool) : Bool := (w.count true).bodd

lemma o_app (x y : List Bool) : o (x++y) = (o x ^^ o y) := by simp [o,Nat.bodd_add]
lemma t_app (x y : List Bool) : t (x++y) = (t x ^^ t y) := by simp [t,Nat.bodd_add]
lemma len_ot (w : List Bool) : w.length.bodd = (o w ^^ t w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [length_cons,Nat.bodd_succ,ih,← singleton_append,o_app,t_app]
    cases c <;> simp [o,t]
lemma o_map (w : List Bool) : o (w.map not) = t w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [map_cons,← singleton_append,o_app,ih,← singleton_append (l := w),t_app]
    cases c <;> simp [o,t]
lemma t_map (w : List Bool) : t (w.map not) = o w := by
  have := o_map (w.map not); simpa [Function.comp_def] using this.symm

/-- (2): |E_i(W)| ≡ #W. -/
lemma len_xp (hb : b.bodd = false) (w : List Bool) : ∀ i, (xp b i w).length.bodd = o w := by
  induction w with
  | nil => intro i; rfl
  | cons c w ih =>
    intro i
    rw [xp,length_append,Nat.bodd_add,ih,length_replicate,← singleton_append,o_app]
    cases c <;> simp [o,vl,hb]

/-- Two words whose vectors span 𝔽₂². -/
def Span (x y : List Bool) : Prop := ((o x && t y) ^^ (t x && o y)) = true

/-- The words that are products of words of S. -/
inductive Mon (S : Set (List Bool)) : List Bool → Prop
  | nil : Mon S []
  | cons {a w} : a ∈ S → Mon S w → Mon S (a++w)

variable {S S' : Set (List Bool)}
lemma Mon.of {a : List Bool} (h : a ∈ S) : Mon S a := by simpa using Mon.cons h Mon.nil
lemma Mon.app {x y : List Bool} (h : Mon S x) (k : Mon S y) : Mon S (x++y) := by
  induction h with
  | nil => exact k
  | cons ha _ ih => rw [append_assoc]; exact Mon.cons ha ih
lemma Mon.mono {w : List Bool} (h : ∀ a ∈ S, Mon S' a) (k : Mon S w) : Mon S' w := by
  induction k with
  | nil => exact Mon.nil
  | cons ha _ ih => exact (h _ ha).app ih

/-- Lift of products through a string v that all generators fix. -/
lemma Mon.lift {v : List Bool} {W : List Bool}
    (h : Mon {a | ∃ x, Mon S x ∧ cr b x v = v ∧ It b x v = a} W) :
    ∃ x, Mon S x ∧ cr b x v = v ∧ It b x v = W := by
  induction h with
  | nil =>
    refine ⟨[],Mon.nil,cr_nil v,?_⟩
    induction v with
    | nil => rfl
    | cons i v ih => exact ih
  | cons ha _ ih =>
    obtain ⟨x,mx,fx,rfl⟩ := ha
    obtain ⟨y,my,fy,rfl⟩ := ih
    exact ⟨x++y,mx.app my,by rw [cr_app,fx,fy],by rw [It_app,fx]⟩

lemma span_basis {x y : List Bool} (h : Span x y) : ∃ X Y, Mon {x,y} X ∧ Mon {x,y} Y ∧
    o X = true ∧ t X = false ∧ o Y = false ∧ t Y = true := by
  have mx : Mon {x,y} x := .of (by simp)
  have my : Mon {x,y} y := .of (by simp)
  have mz := mx.app my
  have oz := o_app x y
  have tz := t_app x y
  unfold Span at h
  rcases a1 : o x with _ | _ <;> rcases a2 : t x with _ | _ <;> rcases a3 : o y with _ | _ <;>
    rcases a4 : t y with _ | _ <;> rw [a1,a2,a3,a4] at h <;> rw [a1,a3] at oz <;>
    rw [a2,a4] at tz <;> first
    | exact absurd h (by decide)
    | exact ⟨x,y,mx,my,a1,a2,a3,a4⟩
    | exact ⟨y,x,my,mx,a3,a4,a1,a2⟩
    | exact ⟨x,_,mx,mz,a1,a2,oz,tz⟩
    | exact ⟨y,_,my,mz,a3,a4,oz,tz⟩
    | exact ⟨_,y,mz,my,oz,tz,a3,a4⟩
    | exact ⟨_,x,mz,mx,oz,tz,a1,a2⟩

/-- The core of **Lemma 2** (T), (S): products of two words whose vectors span 𝔽₂² lead from each
column of length m to each other one. -/
theorem trans (hb : b.bodd = false) : ∀ (u u' : List Bool), u.length = u'.length →
    ∀ x y, Span x y → ∃ w, Mon {x,y} w ∧ cr b w u = u'
  | [],[],_,_,_,_ => ⟨[],.nil,rfl⟩
  | [],_::_,h,_,_,_ => by simp at h
  | _::_,[],h,_,_,_ => by simp at h
  | i::u,j::u',h,x,y,s => by
    obtain ⟨X,Y,mX,mY,oX,tX,oY,tY⟩ := span_basis s
    have key : ∀ i u, u.length = u'.length → ∃ w, Mon {x,y} w ∧ cr b w (i::u) = i::u' := by
      intro i u h
      have lX : X.length.bodd = true := by rw [len_ot,oX,tX]; rfl
      have lY : Y.length.bodd = true := by rw [len_ot,oY,tY]; rfl
      have fX : cr b (X++X) [i] = [i] := by simp [cr,Nat.bodd_add]
      have fY : cr b (X++Y) [i] = [i] := by simp [cr,Nat.bodd_add,lX,lY]
      have q : (o (xp b i X) ^^ t (xp b i X)) = true := by rw [← len_ot,len_xp hb,oX]
      have e1 : It b (X++X) [i] = xp b i X++(xp b i X).map not := by
        change xp b i (X++X) = _
        rw [xp_app,lX,Bool.xor_true,xp_not]
      have sp : Span (It b (X++X) [i]) (It b (X++Y) [i]) := by
        have l : (It b (X++Y) [i]).length.bodd = true := by
          change (xp b i (X++Y)).length.bodd = true
          rw [len_xp hb,o_app,oX,oY]; rfl
        rw [len_ot] at l
        unfold Span
        rw [e1,o_app,t_app,o_map,t_map,Bool.xor_comm (t (xp b i X)),q]
        revert l
        cases o (It b (X++Y) [i]) <;> cases t (It b (X++Y) [i]) <;> decide
      obtain ⟨w,mw,ew⟩ := trans hb u u' h _ _ sp
      obtain ⟨z,mz,fz,rfl⟩ := Mon.lift (S := {x,y}) (b := b) (v := [i]) (mw.mono (by
        rintro a (rfl | rfl)
        · exact .of ⟨_,mX.app mX,fX,rfl⟩
        · exact .of ⟨_,mX.app mY,fY,rfl⟩))
      refine ⟨z,mz,?_⟩
      rw [← singleton_append,cr_append,fz,ew]; rfl
    have h' : u.length = u'.length := by simpa using h
    by_cases e : i = j
    · subst e; exact key i u h'
    · have lX : X.length.bodd = true := by rw [len_ot,oX,tX]; rfl
      obtain ⟨w,mw,ew⟩ := key (i ^^ X.length.bodd) (cr b (xp b i X) u) (by rw [length_cr]; exact h')
      refine ⟨X++w,mX.app mw,?_⟩
      rw [cr_app]
      change cr b w ((i ^^ X.length.bodd)::cr b (xp b i X) u) = _
      rw [ew,lX]
      revert e; cases i <;> cases j <;> simp

/-- **Lemma 2(T)**. -/
theorem lemma_two_T (hb : b.bodd = false) (u u' : List Bool) (h : u.length = u'.length) :
    ∃ w, cr b w u = u' := by
  obtain ⟨w,_,e⟩ := trans hb u u' h [false] [true] (by rfl)
  exact ⟨w,e⟩

/-- **Lemma 2(S)**, for a set S of words. -/
theorem lemma_two_S (hb : b.bodd = false) {v x y : List Bool} (mx : Mon S x) (my : Mon S y)
    (fx : cr b x v = v) (fy : cr b y v = v) (s : Span (It b x v) (It b y v)) {u u' : List Bool}
    (h : u.length = u'.length) : ∃ w, Mon S w ∧ cr b w (v++u) = v++u' := by
  obtain ⟨w,mw,ew⟩ := trans hb u u' h _ _ s
  obtain ⟨z,mz,fz,rfl⟩ := Mon.lift (S := S) (b := b) (v := v) (mw.mono (by
    rintro a (rfl | rfl)
    · exact .of ⟨_,mx,fx,rfl⟩
    · exact .of ⟨_,my,fy,rfl⟩))
  exact ⟨z,mz,by rw [cr_append,fz,ew]⟩

/-- **Lemma 2(D)**, for words: the first digit changes with |W|, the second with the number of
ones. -/
theorem lemma_two_D (hb : b.bodd = false) (w : List Bool) (p q : Bool) :
    cr b w [p,q] = [p ^^ (o w ^^ t w),q ^^ o w] := by
  simp only [cr]; rw [len_xp hb,len_ot]

/-! ## The order of a crossing -/

/-- Crossing a word 2^j times brings back each column of at most 2j digits. -/
lemma period (hb : b.bodd = false) (j : ℕ) : ∀ (w y : List Bool), y.length ≤ 2*j →
    (cr b w)^[2^j] y = y := by
  induction j with
  | zero => intro w y h; obtain rfl : y = [] := length_eq_zero_iff.1 (by omega); rfl
  | succ j ih =>
    intro w y h
    have two : ∀ z, (cr b w)^[2] z = cr b (w++w) z := fun z => (cr_app w w z).symm
    match y,h with
    | [],_ =>
      have : ∀ n, (cr b w)^[n] [] = [] := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply]; exact ih
      exact this _
    | [i],_ =>
      rw [pow_succ,mul_comm,Function.iterate_mul]
      have e : (cr b w)^[2] [i] = [i] := by rw [two]; simp [cr,Nat.bodd_add]
      exact Function.iterate_fixed e _
    | i::k::u,h =>
      rw [pow_succ,mul_comm,Function.iterate_mul]
      have f : cr b (w++w) [i,k] = [i,k] := by
        rw [lemma_two_D hb]; simp [o_app,t_app]
      have e : ∀ z, (cr b w)^[2] (i::k::z) = i::k::cr b (It b (w++w) [i,k]) z := fun z => by
        rw [two]
        change cr b (w++w) ([i,k]++z) = _
        rw [cr_append,f]; rfl
      have it : ∀ n z, ((cr b w)^[2])^[n] (i::k::z) =
          i::k::(cr b (It b (w++w) [i,k]))^[n] z := fun n => by
        induction n with
        | zero => intro z; rfl
        | succ n ih => intro z; rw [Function.iterate_succ_apply,e,ih]; rfl
      rw [it,ih _ _ (by simp at h; omega)]

lemma iter_mod (hb : b.bodd = false) {j : ℕ} {y : List Bool} (h : y.length ≤ 2*j) (w : List Bool)
    (r : ℕ) : (cr b w)^[r] y = (cr b w)^[r%2^j] y :=
  (Function.IsPeriodicPt.iterate_mod_apply (period hb j w y h) r).symm

/-- The same map with reduced exponents, for computations. -/
def fg (b : ℕ) : ℕ → Bool → List Bool → List Bool
  | 0,_,_ => []
  | _+1,_,[] => []
  | n+1,c,i::u => (!i)::(fg b n i)^[vl b c%2^((u.length+1)/2)] u

lemma fg_len (n : ℕ) : ∀ c u, u.length = n → (fg b n c u).length = n := by
  induction n with
  | zero => intro c u _; rfl
  | succ n ih =>
    intro c u h
    match u,h with
    | i::u,h =>
      rw [fg,length_cons]
      have : ∀ r (z : List Bool), z.length = n → ((fg b n i)^[r] z).length = n := fun r => by
        induction r with
        | zero => intro z hz; exact hz
        | succ r ir => intro z hz; rw [Function.iterate_succ_apply]; exact ir _ (ih _ _ hz)
      rw [this _ _ (by simpa using h)]

lemma cr_fg (hb : b.bodd = false) (n : ℕ) : ∀ c u, u.length = n → cr b [c] u = fg b n c u := by
  induction n with
  | zero => intro c u h; rw [length_eq_zero_iff.1 h]; rfl
  | succ n ih =>
    intro c u h
    match u,h with
    | i::u,h =>
      have hu : u.length = n := by simpa using h
      rw [cr_cons_one,fg,iter_mod hb (j := (u.length+1)/2) (by omega)]
      congr 1
      generalize vl b c%2^((u.length+1)/2) = r
      clear h
      induction r generalizing u with
      | zero => rfl
      | succ r ir =>
        rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih _ _ hu]
        exact ir _ (fg_len _ _ _ hu)

/-- On columns of at most 2j+1 digits the crossing maps depend only on b mod 2^j. -/
lemma cr_congr {b b' j : ℕ} (hb : b.bodd = false) (hb' : b'.bodd = false) (h : b%2^j = b'%2^j)
    (n : ℕ) : ∀ c u, u.length = n → n ≤ 2*j+1 → cr b [c] u = cr b' [c] u := by
  induction n with
  | zero => intro c u hu _; rw [length_eq_zero_iff.1 hu]; rfl
  | succ n ih =>
    intro c u hu hn
    match u,hu with
    | i::u,hu =>
      have l : u.length = n := by simpa using hu
      have e : vl b c%2^j = vl b' c%2^j := by
        cases c
        · rfl
        · exact h
      rw [cr_cons_one,cr_cons_one,iter_mod hb (j := j) (by omega),e,
        iter_mod hb' (r := vl b' c) (j := j) (by omega)]
      congr 1
      generalize vl b' c%2^j = r
      clear hu
      induction r generalizing u with
      | zero => rfl
      | succ r ir =>
        rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih _ _ l (by omega)]
        exact ir _ (by rw [length_cr]; exact l)

end Kol.Tw
