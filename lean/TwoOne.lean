import TwoInf

/-!
# relatives/two-adic, §§4 and 5: Theorem 1(a) and (b)

By `cr_congr` and `period` the crossings of 1^b, b and b^b act on the first 2j digits as they do for
the number β = b mod 2^j. So Theorem 1(a) needs β = 2 only (four digits), and Theorem 1(b) needs
β = 4 and β = 12 (eight digits). These finite tables are evaluated by the kernel.
-/

namespace Kol.Tw
open List

variable {b : ℕ}

lemma iter_congr {b β j : ℕ} (hb : b.bodd = false) (hβ : β.bodd = false) (h : b%2^j = β%2^j)
    (c : Bool) (r : ℕ) : ∀ u : List Bool, u.length ≤ 2*j+1 →
      (cr b [c])^[r] u = (cr β [c])^[r] u := by
  induction r with
  | zero => intro u _; rfl
  | succ r ih =>
    intro u l
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,cr_congr hb hβ h _ c u rfl l]
    exact ih _ (by rw [length_cr]; exact l)

/-- Crossing a full run depends only on b mod 2^j. -/
lemma red {b β j : ℕ} (hb : b.bodd = false) (hβ : β.bodd = false) (h : b%2^j = β%2^j)
    (c : Bool) (u : List Bool) (l : u.length ≤ 2*j) :
    cr b (replicate b c) u = cr β (replicate β c) u := by
  rw [cr_rep,cr_rep,iter_mod hb l,iter_mod hβ l,h]
  exact iter_congr hb hβ h c _ u (by omega)

/-- The columns of length n. -/
def al : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (al n).map (cons false)++(al n).map (cons true)

lemma mem_al (n : ℕ) : ∀ u : List Bool, u.length = n → u ∈ al n := by
  induction n with
  | zero => intro u h; simp [al,length_eq_zero_iff.1 h]
  | succ n ih =>
    intro u h
    match u,h with
    | i::u,h =>
      have := ih u (by simpa using h)
      cases i <;> simp [al,this]

/-- The digits p, q that the section of a word gives from 11 determine its vector. -/
def sp (p q p' q' : Bool) : Bool := (q && (p' ^^ q')) ^^ ((p ^^ q) && q')

lemma vec_of (hb : b.bodd = false) {w v : List Bool} {p q : Bool}
    (h : cr b w (v++[false,false]) = v++[p,q]) :
    cr b w v = v ∧ o (It b w v) = q ∧ t (It b w v) = (p ^^ q) := by
  rw [cr_append,lemma_two_D hb] at h
  obtain ⟨h1,h2⟩ := append_inj h (length_cr _ _)
  simp only [Bool.false_xor,cons.injEq,and_true] at h2
  refine ⟨h1,h2.2,?_⟩
  rw [← h2.1,← h2.2]; cases o (It b w v) <;> cases t (It b w v) <;> rfl

/-- If two crossings in H fix v with vectors that span, all columns that begin with v are in one
orbit. -/
lemma same_below (hb : b.bodd = false) {x y v : List Bool} {p q p' q' : Bool}
    (mx : Mon (A b) x) (my : Mon (A b) y)
    (hx : cr b x (v++[false,false]) = v++[p,q]) (hy : cr b y (v++[false,false]) = v++[p',q'])
    (s : sp p q p' q' = true) {u u' : List Bool} (h : u.length = u'.length) :
    Same b (v++u) (v++u') := by
  obtain ⟨fx,ox,tx⟩ := vec_of hb hx
  obtain ⟨fy,oy,ty⟩ := vec_of hb hy
  exact lemma_two_S hb mx my fx fy (by unfold Span; rw [ox,tx,oy,ty]; exact s) h

/-- The digit y_k of a finite column. -/
def dg (k : ℕ) (u : List Bool) : Bool := u.getD k false

lemma dg_take {k m : ℕ} (h : k < m) (u : List Bool) : dg k (u.take m) = dg k u := by
  simp [dg,List.getD,h]

lemma shape2 : ∀ {u : List Bool}, 2 ≤ u.length → ∃ p q s, u = p::q::s
  | p::q::s,_ => ⟨p,q,s,rfl⟩

lemma shape6 : ∀ {u : List Bool}, 6 ≤ u.length →
    ∃ a b c d e f s, u = a::b::c::d::e::f::s
  | a::b::c::d::e::f::s,_ => ⟨a,b,c,d,e,f,s,rfl⟩

/-! ## Theorem 1(a) -/

lemma bodd_of (h : b%2 = 0) : b.bodd = false := by
  have := Nat.mod_two_of_bodd b
  rw [h] at this
  revert this; cases b.bodd <;> simp

/-- The finite table for b = 2. -/
def tabA : Bool :=
  (al 4).all (fun u => fst u (cr 2 (replicate 2 false) u) 2 &&
    fst u (cr 2 (replicate 2 true) u) 3) &&
  (al 2).all fun v =>
    let x := cr 2 (replicate 2 false) (v++[false,false])
    let y := cr 2 (replicate 2 true) (v++[false,false])
    (dg 1 (cr 2 (replicate 2 false) v) == dg 1 v) && (dg 1 (cr 2 [true] v) == dg 1 v) &&
    (dg 0 (cr 2 [true] v) == !dg 0 v) && (x == v++[dg 2 x,dg 3 x]) && (y == v++[dg 2 y,dg 3 y]) &&
    sp (dg 2 x) (dg 3 x) (dg 2 y) (dg 3 y)

lemma tabA_true : tabA = true := by decide +kernel

lemma mod4 (h : b%4 = 2) : b%2^2 = 2%2^2 := h
lemma even4 (h : b%4 = 2) : b.bodd = false := bodd_of (by omega)

/-- **Theorem 1(a)**, the runs: if b ≡ 2 mod 4, crossing 1^b changes every infinite column, first
in y₂, and crossing b^b changes every infinite column, first in y₃. -/
theorem one_a_first (h : b%4 = 2) (y : ℕ → Bool) :
    First b (replicate b false) y 2 ∧ First b (replicate b true) y 3 := by
  have T := tabA_true
  simp only [tabA,Bool.and_eq_true,List.all_eq_true] at T
  have := T.1 (pr 4 y) (mem_al _ _ (length_pr _ _))
  constructor
  · refine first_of (n := 4) (by omega) ?_
    rw [red (even4 h) rfl (mod4 h) _ _ (by simp)]; exact this.1
  · refine first_of (n := 4) (by omega) ?_
    rw [red (even4 h) rfl (mod4 h) _ _ (by simp)]; exact this.2

/-- **Theorem 1(a)**, the orbits: for n ≥ 2 they are given by the digit y₁. -/
theorem one_a_same (h : b%4 = 2) {n : ℕ} (hn : 2 ≤ n) (u v : List Bool) (hu : u.length = n)
    (hv : v.length = n) : Same b u v ↔ dg 1 u = dg 1 v := by
  have hb := even4 h
  have T := tabA_true
  simp only [tabA,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at T
  have T2 := fun v h => T.2 v (mem_al 2 v h)
  have r1 : ∀ v : List Bool, v.length ≤ 4 → cr b (ones b) v = cr 2 (replicate 2 false) v :=
    fun v l => red hb rfl (mod4 h) false v l
  have r2 : ∀ v : List Bool, v.length ≤ 4 → cr b [true] v = cr 2 [true] v :=
    fun v l => cr_congr hb rfl (mod4 h) _ true v rfl (by omega)
  constructor
  · intro s
    refine (s.inv (f := dg 1) (n := n) (fun u l => ?_) (fun u l => ?_) hu).symm
    · have l2 : (u.take 2).length = 2 := by rw [length_take]; omega
      rw [← dg_take (m := 2) (by omega),cr_take,r1 _ (by omega),(T2 _ l2).1.1.1.1.1,
        dg_take (by omega)]
    · have l2 : (u.take 2).length = 2 := by rw [length_take]; omega
      rw [← dg_take (m := 2) (by omega),cr_take,r2 _ (by omega),(T2 _ l2).1.1.1.1.2,
        dg_take (by omega)]
  · intro e
    have key : ∀ p q (s s' : List Bool), s.length = s'.length → Same b (p::q::s) (p::q::s') := by
      intro p q s s' l
      have := T2 [p,q] rfl
      refine same_below hb (v := [p,q]) mon_ones mon_bb ?_ ?_ this.2 l
      · rw [r1 _ (by simp)]; exact this.1.1.2
      · have : cr b [true,true] ([p,q]++[false,false]) =
            cr 2 (replicate 2 true) ([p,q]++[false,false]) := by
          change cr b (replicate 2 true) _ = _
          rw [cr_rep,cr_rep]
          exact iter_congr hb rfl (mod4 h) true 2 _ (by simp)
        rw [this]; exact (T2 [p,q] rfl).1.2
    obtain ⟨p,q,s,rfl⟩ := shape2 (hu.symm ▸ hn)
    obtain ⟨p',q',s',rfl⟩ := shape2 (hv.symm ▸ hn)
    · have l : s.length = s'.length := by simp at hu hv; omega
      obtain rfl : q = q' := e
      by_cases hp : p = p'
      · subst hp; exact key _ _ _ _ l
      · have z : cr b [true] (p::q::s) = p'::q::cr b (It b [true] [p,q]) s := by
          rw [show p::q::s = [p,q]++s from rfl,cr_append,r2 _ (by simp)]
          have a := (T2 [p,q] rfl).1.1.1.1.2
          have c := (T2 [p,q] rfl).1.1.1.2
          have d : (cr 2 [true] [p,q]).length = 2 := length_cr _ _
          match cr 2 [true] [p,q],a,c,d with
          | [i,j],a,c,_ =>
            have a : j = q := a
            have c : i = !p := c
            rw [a,c]
            have : (!p) = p' := by revert hp; cases p <;> cases p' <;> simp
            rw [this]; rfl
        refine Same.trans ⟨_,mon_b,z⟩ (key _ _ _ _ (by rw [length_cr]; exact l))

/-- **Theorem 1(a)**, their number. -/
theorem one_a_orbits (h : b%4 = 2) {n : ℕ} (hn : 2 ≤ n) : orbits b n = 2 := by
  rw [orbits_eq (even4 h) (dg 1) (one_a_same h hn)]
  have : dg 1 '' {u : List Bool | u.length = n} = {false,true} := by
    ext c
    constructor
    · intro _; cases c <;> simp
    · intro _
      exact ⟨replicate n c,length_replicate,by simp [dg,List.getD,show 1 < n by omega]⟩
  rw [this,Set.ncard_pair (by decide)]

/-! ## Theorem 1(b) -/

/-- Crossing r letters c, computed with reduced exponents. -/
def cf (b : ℕ) (c : Bool) (r : ℕ) (u : List Bool) : List Bool := (fg b u.length c)^[r] u

lemma cf_eq (hb : b.bodd = false) (c : Bool) (r : ℕ) (u : List Bool) :
    cr b (replicate r c) u = cf b c r u := by
  unfold cf
  rw [cr_rep]
  have : ∀ (n : ℕ) (u : List Bool), u.length = n → (cr b [c])^[r] u = (fg b n c)^[r] u := by
    intro n
    induction r with
    | zero => intro u _; rfl
    | succ r ih =>
      intro u l
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,cr_fg hb _ _ _ l]
      exact ih _ (fg_len _ _ _ l)
  exact this _ _ rfl

/-- What H preserves on the first six digits: y₁, y₂, y₃, and for y₁ ≠ y₂ the digit y₅ if y₂ ≠ y₃,
the sum of y₄ and y₅ if y₂ = y₃. -/
def Inv (u : List Bool) : Bool × Bool × Bool × Bool :=
  (dg 1 u,dg 2 u,dg 3 u,
    if dg 1 u = dg 2 u then false else if dg 2 u = dg 3 u then dg 4 u ^^ dg 5 u else dg 5 u)

lemma Inv_take (u : List Bool) : Inv (u.take 6) = Inv u := by
  simp only [Inv,dg_take (show 1 < 6 by omega),dg_take (show 2 < 6 by omega),
    dg_take (show 3 < 6 by omega),dg_take (show 4 < 6 by omega),dg_take (show 5 < 6 by omega)]

/-- The first digit that crossing 1^b changes. -/
def tab7 (β : ℕ) : Bool :=
  (al 7).all fun u => fst u (cf β false β u) (if dg 0 u = dg 1 u then 4 else 6)
/-- What the two generators do on six digits. -/
def tab6 (β : ℕ) : Bool :=
  (al 6).all fun u => (Inv (cf β false β u) == Inv u) && (Inv (cf β true 1 u) == Inv u) &&
    (dg 0 (cf β true 1 u) == !dg 0 u)
/-- The vectors at the strings of four digits with y₀ = y₁ = y₂. -/
def tab4 (β : ℕ) : Bool :=
  (al 4).all fun v => (dg 1 v != dg 0 v) || (dg 2 v != dg 0 v) ||
    let x := cf β false β (v++[false,false])
    let y := cf β true 2 (v++[false,false])
    (x == v++[dg 4 x,dg 5 x]) && (y == v++[dg 4 y,dg 5 y]) &&
    sp (dg 4 x) (dg 5 x) (dg 4 y) (dg 5 y)
/-- The vectors at the strings of six digits with y₀ = y₁ ≠ y₂. -/
def tab8 (β : ℕ) : Bool :=
  (al 6).all fun v => (dg 1 v != dg 0 v) || (dg 2 v == dg 0 v) ||
    let x := cf β true 2 (v++[false,false])
    let y := cf β true 1 (cf β false β (cf β true 1 (v++[false,false])))
    (x == v++[dg 6 x,dg 7 x]) && (y == v++[dg 6 y,dg 7 y]) &&
    sp (dg 6 x) (dg 7 x) (dg 6 y) (dg 7 y)

lemma tabB4 : tab7 4 = true ∧ tab6 4 = true ∧ tab4 4 = true ∧ tab8 4 = true := by decide +kernel
lemma tabB12 : tab7 12 = true ∧ tab6 12 = true ∧ tab4 12 = true ∧ tab8 12 = true := by
  decide +kernel

/-- The tables hold for every b ≡ 4 mod 8 through β = b mod 16. -/
lemma tabB (h : b%8 = 4) : ∃ β : ℕ, β.bodd = false ∧ b%2^4 = β%2^4 ∧
    tab7 β = true ∧ tab6 β = true ∧ tab4 β = true ∧ tab8 β = true := by
  rcases (by omega : b%16 = 4 ∨ b%16 = 12) with e | e
  · exact ⟨4,rfl,e,tabB4⟩
  · exact ⟨12,rfl,e,tabB12⟩

lemma even8 (h : b%8 = 4) : b.bodd = false := bodd_of (by omega)

/-- **Theorem 1(b)**, the run 1^b: if b ≡ 4 mod 8, crossing it changes every infinite column, first
in y₄ if y₀ = y₁ and first in y₆ if y₀ ≠ y₁. -/
theorem one_b_first (h : b%8 = 4) (y : ℕ → Bool) :
    First b (replicate b false) y (if y 0 = y 1 then 4 else 6) := by
  obtain ⟨β,hβ,e,T,_⟩ := tabB h
  simp only [tab7,List.all_eq_true] at T
  have := T (pr 7 y) (mem_al _ _ (length_pr _ _))
  refine first_of (n := 7) (by split <;> omega) ?_
  rw [red (even8 h) hβ e _ _ (by simp),cf_eq hβ]
  rwa [show dg 0 (pr 7 y) = y 0 from pr_get (by omega) y,
    show dg 1 (pr 7 y) = y 1 from pr_get (by omega) y] at this

/-- **Theorem 1(b)**, the orbits: for n ≥ 6 they are given by y₁, y₂, y₃ and, if y₁ ≠ y₂, by y₅ if
y₂ ≠ y₃ and by whether y₄ = y₅ if y₂ = y₃. -/
theorem one_b_same (h : b%8 = 4) {n : ℕ} (hn : 6 ≤ n) (u v : List Bool) (hu : u.length = n)
    (hv : v.length = n) : Same b u v ↔ Inv u = Inv v := by
  have hb := even8 h
  obtain ⟨β,hβ,e,T7,T6,T4,T8⟩ := tabB h
  have r1 : ∀ v : List Bool, v.length ≤ 8 → cr b (ones b) v = cf β false β v :=
    fun v l => (red hb hβ e false v l).trans (cf_eq hβ _ _ _)
  have r2 : ∀ (r : ℕ) (v : List Bool), v.length ≤ 8 → cr b (replicate r true) v = cf β true r v :=
    fun r v l => by
      rw [← cf_eq hβ,cr_rep,cr_rep]; exact iter_congr hb hβ e true r v (by omega)
  have r3 : ∀ v : List Bool, v.length ≤ 8 → cr b [true] v = cf β true 1 v := r2 1
  simp only [tab6,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at T6
  have T6 := fun v h => T6 v (mem_al 6 v h)
  have fwd : ∀ u v : List Bool, u.length = n → Same b u v → Inv u = Inv v := by
    intro u v hu s
    refine (s.inv (f := Inv) (n := n) (fun u l => ?_) (fun u l => ?_) hu).symm
    · have l2 : (u.take 6).length = 6 := by rw [length_take]; omega
      rw [← Inv_take,cr_take,r1 _ (by omega),(T6 _ l2).1.1,Inv_take]
    · have l2 : (u.take 6).length = 6 := by rw [length_take]; omega
      rw [← Inv_take,cr_take,r3 _ (by omega),(T6 _ l2).1.2,Inv_take]
  refine ⟨fwd u v hu,fun I => ?_⟩
  -- columns with y₀ = y₁
  have diag : ∀ u : List Bool, u.length = n → ∃ u', Same b u u' ∧ dg 0 u' = dg 1 u' := by
    intro u hu
    by_cases p : dg 0 u = dg 1 u
    · exact ⟨u,.refl _,p⟩
    · have s : Same b u (cr b [true] u) := ⟨_,mon_b,rfl⟩
      refine ⟨_,s,?_⟩
      have l2 : (u.take 6).length = 6 := by rw [length_take]; omega
      have i := congrArg Prod.fst (fwd _ _ hu s)
      change dg 1 u = dg 1 (cr b [true] u) at i
      rw [← i,← dg_take (m := 6) (by omega),cr_take,r3 _ (by omega),(T6 _ l2).2,
        dg_take (by omega)]
      revert p; cases dg 0 u <;> cases dg 1 u <;> simp
  have main : ∀ u v : List Bool, u.length = n → v.length = n → dg 0 u = dg 1 u → dg 0 v = dg 1 v →
      Inv u = Inv v → Same b u v := by
    intro u v hu hv du dv I
    obtain ⟨y0,y1,y2,y3,y4,y5,s,rfl⟩ := shape6 (hu.symm ▸ hn)
    obtain ⟨z0,z1,z2,z3,z4,z5,s',rfl⟩ := shape6 (hv.symm ▸ hn)
    · have l : s.length = s'.length := by simp at hu hv; omega
      obtain rfl : y0 = y1 := du
      obtain rfl : z0 = z1 := dv
      simp only [Inv,Prod.mk.injEq] at I
      obtain ⟨i1,i2,i3,i4⟩ := I
      obtain rfl : y0 = z0 := i1
      obtain rfl : y2 = z2 := i2
      obtain rfl : y3 = z3 := i3
      by_cases q : y0 = y2
      · subst q
        simp only [tab4,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
          bne_iff_ne] at T4
        have := (T4 [y0,y0,y0,y3] (mem_al 4 _ rfl)).resolve_left (by simp [dg])
        refine same_below hb (v := [y0,y0,y0,y3]) (u := y4::y5::s) (u' := z4::z5::s')
          mon_ones mon_bb ?_ ?_ this.2 (by simp [l])
        · rw [r1 _ (by simp)]; exact this.1.1
        · rw [show [true,true] = replicate 2 true from rfl,r2 _ _ (by simp)]; exact this.1.2
      · simp only [tab8,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
          bne_iff_ne] at T8
        have six : ∀ (y4 y5 : Bool) (s s' : List Bool), s.length = s'.length →
            Same b (y0::y0::y2::y3::y4::y5::s) (y0::y0::y2::y3::y4::y5::s') := by
          intro y4 y5 s s' l
          have := (T8 [y0,y0,y2,y3,y4,y5] (mem_al 6 _ rfl)).resolve_left (by
            simpa [dg] using fun e => q e.symm)
          refine same_below hb (v := [y0,y0,y2,y3,y4,y5]) (y := [true]++(ones b++[true]))
            mon_bb (mon_b.app (mon_ones.app mon_b)) ?_ ?_ this.2 l
          · rw [show [true,true] = replicate 2 true from rfl,r2 _ _ (by simp)]; exact this.1.1
          · rw [cr_app,cr_app,r3 _ (by simp),r1 _ (by simp),r3 _ (by simp)]
            exact this.1.2
        by_cases g : y4 = z4
        · subst g
          have i5 : y5 = z5 := by
            simp only [dg,getD_cons_succ,getD_cons_zero,q,ite_false] at i4
            split at i4
            · simpa using i4
            · exact i4
          subst i5
          exact six _ _ _ _ l
        · -- one crossing of 1^b changes y₄
          have st : Same b (y0::y0::y2::y3::y4::y5::s)
              (cr b (ones b) (y0::y0::y2::y3::y4::y5::s)) := ⟨_,mon_ones,rfl⟩
          simp only [tab7,List.all_eq_true] at T7
          have f := T7 [y0,y0,y2,y3,y4,y5,false] (mem_al 7 _ rfl)
          rw [ite_eq_left (by rfl)] at f
          have I' := fwd _ _ hu st
          rw [show y0::y0::y2::y3::y4::y5::s = [y0,y0,y2,y3,y4,y5]++s from rfl,cr_append] at I' st
          have f' : fst [y0,y0,y2,y3,y4,y5,false]
              (cr b (ones b) [y0,y0,y2,y3,y4,y5]++
                cr b (It b (ones b) [y0,y0,y2,y3,y4,y5]) [false]) 4 = true := by
            rw [← cr_append,r1 _ (by simp)]; exact f
          have d : (cr b (ones b) [y0,y0,y2,y3,y4,y5]).length = 6 := length_cr _ _
          match cr b (ones b) [y0,y0,y2,y3,y4,y5],d,f',I',st with
          | [a0,a1,a2,a3,a4,a5],_,f',I',st =>
            simp only [fst,List.range_succ,List.range_zero] at f'
            simp only [nil_append,cons_append,all_cons,all_nil,getD_cons_succ,getD_cons_zero,
              Bool.and_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at f'
            obtain ⟨⟨rfl,rfl,rfl,rfl⟩,f4⟩ := f'
            obtain rfl : a4 = z4 := by
              revert f4 g; cases a4 <;> cases y4 <;> cases z4 <;> simp
            refine st.trans ?_
            have i5 : a5 = z5 := by
              have I' := (congrArg (fun x => x.2.2.2) I').symm.trans i4
              simp only [Inv,cons_append,nil_append,dg,getD_cons_succ,getD_cons_zero,q,
                ite_false] at I'
              split at I'
              · simpa using I'
              · exact I'
            subst i5
            exact six _ _ _ _ ((length_cr _ _).trans l)
  obtain ⟨u',su,du⟩ := diag u hu
  obtain ⟨v',sv,dv⟩ := diag v hv
  exact su.trans ((main u' v' (su.length.trans hu) (sv.length.trans hv) du dv
    ((fwd _ _ hu su).symm.trans (I.trans (fwd _ _ hv sv)))).trans (sv.symm hb))

/-- The values of `Inv`. -/
def vals : Finset (Bool × Bool × Bool × Bool) :=
  Finset.univ.filter fun x => x.1 = x.2.1 → x.2.2.2 = false

/-- **Theorem 1(b)**, the number of orbits. -/
theorem one_b_orbits (h : b%8 = 4) {n : ℕ} (hn : 6 ≤ n) : orbits b n = 12 := by
  rw [orbits_eq (even8 h) Inv (one_b_same h hn)]
  have : Inv '' {u : List Bool | u.length = n} = (vals : Set _) := by
    ext ⟨a,c,d,e⟩
    simp only [Set.mem_image,vals,Finset.coe_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,_,e⟩
      simp only [Inv,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,_,rfl⟩ := e
      intro q
      change dg 1 u = dg 2 u at q
      simp [q]
    · intro q
      change a = c → e = false at q
      refine ⟨false::a::c::d::false::e::replicate (n-6) false,by simp; omega,?_⟩
      simp only [Inv,dg,getD_cons_succ,getD_cons_zero,Prod.mk.injEq,true_and]
      split
      · next g => exact (q g).symm
      · split <;> simp
  rw [this,Set.ncard_coe_finset]; decide

/-- Below the digit y₅ the crossings of 1^b and b connect everything, if 8 does not divide b. -/
theorem same_six (hb : b.bodd = false) (h8 : ¬ 8 ∣ b) (v u u' : List Bool) (hv : v.length = 6)
    (h : u.length = u'.length) : Same b (v++u) (v++u') := by
  have hb2 : b%2 = 0 := by rw [Nat.mod_two_of_bodd,hb]; rfl
  rcases (by omega : b%4 = 2 ∨ b%8 = 4) with g | g
  · refine (one_a_same g (n := 6+u.length) (by omega) _ _ (by simp [hv]) (by simp [hv,h])).2 ?_
    rw [← dg_take (m := 6) (by omega) (v++u),← dg_take (m := 6) (by omega) (v++u'),← hv,take_left,
      take_left]
  · refine (one_b_same g (n := 6+u.length) (by omega) _ _ (by simp [hv]) (by simp [hv,h])).2 ?_
    rw [← Inv_take,← Inv_take (v++u'),← hv,take_left,take_left]

/-- Crossing 1^b changes every infinite column within the first seven digits if 8 does not
divide b. -/
theorem ones_first (hb : b.bodd = false) (h8 : ¬ 8 ∣ b) (y : ℕ → Bool) :
    ∃ m ≤ 6, First b (replicate b false) y m := by
  have hb2 : b%2 = 0 := by rw [Nat.mod_two_of_bodd,hb]; rfl
  rcases (by omega : b%4 = 2 ∨ b%8 = 4) with g | g
  · exact ⟨2,by omega,(one_a_first g y).1⟩
  · exact ⟨_,by split <;> omega,one_b_first g y⟩

end Kol.Tw
