import TwoType

/-!
# relatives/two-adic, §7: Lemma 4 and Theorem 2(i) "only if", (ii), (iii)

* `Lset j R`: the columns (7), β₁β₁…β_jβ_j·tt′·a·R. `lemma_four`: **Lemma 4**.
* `two_i_only`, `two_ii`, `two_iii`: **Theorem 2**.
-/

namespace Kol.Tw
open List Function

variable {b : ℕ} {Θ : Set (Bool × (ℕ → Bool))}

/-- Every column has the form iu. -/
lemma ex_co (y : ℕ → Bool) : ∃ i u, y = co i u := ⟨_,_,(co_eta y).symm⟩

namespace Returning

/-- Crossing b in a returning set changes only the first digit. -/
lemma flip (h : Returning b Θ) {i : Bool} {u : ℕ → Bool} (m : (true,co i u) ∈ Θ) :
    G b true (co i u) = co (!i) u := by rw [g_t,h.ret i u m]

lemma fst (h : Returning b Θ) {c i : Bool} {u : ℕ → Bool} (hb : 2 ≤ b) (m : (c,co i u) ∈ Θ) :
    (i,u) ∈ Θ := h.closed c i u m 0 (by cases c <;> simp [vl]; omega)

/-- The set A: the columns s with (b,1s) ∈ Θ. Below a type of b lies an element of A. -/
lemma toA (h : Returning b Θ) (hb : 2 ≤ b) {i : Bool} {u : ℕ → Bool} (m : (true,co i u) ∈ Θ) :
    (true,co false u) ∈ Θ ∨ ∃ v, (true,co false v) ∈ Θ ∧ ∃ j, u = co j v := by
  cases i
  · exact .inl m
  · obtain ⟨j,v,rfl⟩ := ex_co u
    have a := h.fst hb m
    have c := h.closed _ _ _ m 1 (by simp [vl]; omega)
    rw [iterate_one,h.flip a] at c
    right
    cases j
    · exact ⟨v,a,_,rfl⟩
    · exact ⟨v,c,_,rfl⟩

lemma exA (h : Returning b Θ) (hb : 2 ≤ b) : ∃ s, (true,co false s) ∈ Θ := by
  obtain ⟨y,hy⟩ := h.has
  obtain ⟨i,u,rfl⟩ := ex_co y
  rcases h.toA hb hy with a | ⟨v,a,_⟩
  · exact ⟨_,a⟩
  · exact ⟨_,a⟩

end Returning

/-- **Theorem 2(i)**, "only if": a returning set exists only if 8 | b. -/
theorem two_i_only (hb : b.bodd = false) (h2 : 2 ≤ b) (h : Returning b Θ) : 8 ∣ b := by
  by_contra h8
  obtain ⟨s,hs⟩ := h.exA h2
  obtain ⟨m,_,f⟩ := ones_first hb h8 s
  exact f.ne (by rw [cri_rep]; exact h.ret _ _ hs)

/-- The columns (7): j pairs of equal letters, a pair of different letters, one letter, then R. -/
def Lset : ℕ → (ℕ → Bool) → Set (ℕ → Bool)
  | 0,R => {x | ∃ t a, x = co t (co (!t) (co a R))}
  | j+1,R => {x | ∃ β, ∃ y ∈ Lset j R, x = co β (co β y)}

/-- All types (1, g₁^k(w)) are in Θ. -/
def Wt (b : ℕ) (Θ : Set (Bool × (ℕ → Bool))) (w : ℕ → Bool) : Prop :=
  ∀ k, (false,(G b false)^[k] w) ∈ Θ

lemma Wt.self {w : ℕ → Bool} (h : Wt b Θ w) : (false,w) ∈ Θ := h 0
lemma Wt.next {w : ℕ → Bool} (h : Wt b Θ w) : Wt b Θ (G b false w) := fun k => by
  rw [← iterate_succ_apply]; exact h (k+1)

/-- **Lemma 4**, first statement. -/
lemma wt_of (h : Returning b Θ) (h2 : 2 ≤ b) {s : ℕ → Bool} (hs : (true,co false s) ∈ Θ) :
    Wt b Θ s ∧ IsPeriodicPt (G b false) b s := by
  have p : IsPeriodicPt (G b false) b s := h.ret _ _ hs
  refine ⟨fun k => ?_,p⟩
  rw [← p.iterate_mod_apply]
  exact h.closed _ _ _ hs _ (Nat.mod_lt _ (by omega))

/-- The orbit under g₁. -/
def orb (b : ℕ) (w : ℕ → Bool) : Set (ℕ → Bool) := {x | ∃ k, (G b false)^[k] w = x}

lemma orb_next {w : ℕ → Bool} {N : ℕ} (hN : 0 < N) (p : IsPeriodicPt (G b false) N w) :
    orb b (G b false w) = orb b w := by
  ext x
  constructor
  · rintro ⟨k,rfl⟩; exact ⟨k+1,rfl⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k+(N-1),?_⟩
    rw [← iterate_succ_apply,show (k+(N-1)).succ = k+N by omega,iterate_add_apply,p.eq]

/-- A column that begins with a pair of different letters. -/
lemma four_zero (h : Returning b Θ) (h2 : 2 ≤ b) {a : Bool} {R : ℕ → Bool}
    (w : Wt b Θ (co false (co true (co a R)))) :
    orb b (co false (co true (co a R))) = Lset 0 R ∧
      minimalPeriod (G b false) (co false (co true (co a R))) = 4 := by
  have s1 : ∀ a, Wt b Θ (co false (co true (co a R))) →
      G b false (co false (co true (co a R))) = co true (co false (co (!a) R)) := fun a w => by
    rw [g_ft,h.flip (h.fst h2 (h.fst h2 w.self))]
  have s2 : ∀ a, Wt b Θ (co true (co false (co a R))) →
      G b false (co true (co false (co a R))) = co false (co true (co a R)) := fun a w => by
    rw [g_tf,h.ret _ _ (h.fst h2 w.self)]
  have e1 := s1 a w
  have w1 := w.next; rw [e1] at w1
  have e2 := s2 _ w1
  have w2 := w1.next; rw [e2] at w2
  have e3 := s1 _ w2
  have w3 := w2.next; rw [e3,Bool.not_not] at w3
  have e4 := s2 _ w3
  rw [Bool.not_not] at e3
  have i2 : (G b false)^[2] (co false (co true (co a R))) = co false (co true (co (!a) R)) := by
    change G b false (G b false _) = _; rw [e1,e2]
  have i3 : (G b false)^[3] (co false (co true (co a R))) = co true (co false (co a R)) := by
    change G b false (G b false (G b false _)) = _; rw [e1,e2,e3]
  have i4 : IsPeriodicPt (G b false) 4 (co false (co true (co a R))) := by
    change G b false (G b false (G b false (G b false _))) = _; rw [e1,e2,e3,e4]
  constructor
  · ext x
    constructor
    · rintro ⟨k,rfl⟩
      rw [← i4.iterate_mod_apply]
      have := Nat.mod_lt k (show 0 < 4 by omega)
      interval_cases k%4
      · exact ⟨false,a,rfl⟩
      · exact ⟨true,!a,e1⟩
      · exact ⟨false,!a,i2⟩
      · exact ⟨true,a,i3⟩
    · rintro ⟨t,c,rfl⟩
      by_cases q : c = a
      · subst q
        cases t
        · exact ⟨0,rfl⟩
        · exact ⟨3,i3⟩
      · obtain rfl : c = !a := by revert q; cases c <;> cases a <;> simp
        cases t
        · exact ⟨2,i2⟩
        · exact ⟨1,e1⟩
  · have d := i4.minimalPeriod_dvd
    have n2 : ¬ minimalPeriod (G b false) (co false (co true (co a R))) ∣ 2 := by
      rw [← isPeriodicPt_iff_minimalPeriod_dvd]
      intro p
      have := i2.symm.trans p.eq
      have := congrFun this 2
      revert this; cases a <;> simp [co]
    have := Nat.le_of_dvd (by omega) d
    interval_cases minimalPeriod (G b false) (co false (co true (co a R))) <;> omega

/-- A column that begins with 11: the orbit doubles. -/
lemma four_succ (h : Returning b Θ) (h2 : 2 ≤ b) {u : ℕ → Bool}
    (w : Wt b Θ (co false (co false u))) : Wt b Θ u ∧
      (∀ k, (G b false)^[2*k] (co false (co false u)) = co false (co false ((G b false)^[k] u))) ∧
      ∀ k, (G b false)^[2*k+1] (co false (co false u)) =
        co true (co true ((G b false)^[k+1] u)) := by
  have go : ∀ k, (G b false)^[2*k] (co false (co false u)) =
      co false (co false ((G b false)^[k] u)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have a : (G b false)^[2*k+1] (co false (co false u)) =
          co true (co true ((G b false)^[k+1] u)) := by
        rw [iterate_succ_apply',ih,g_ff,← iterate_succ_apply' (f := G b false)]
      have m := w (2*k+1)
      rw [a] at m
      rw [show 2*(k+1) = 2*k+1+1 by ring,iterate_succ_apply',a,g_tt,h.ret _ _ (h.fst h2 m)]
  refine ⟨fun k => ?_,go,fun k => ?_⟩
  · have := w (2*k)
    rw [go] at this
    exact h.fst h2 (h.fst h2 this)
  · rw [iterate_succ_apply',go,g_ff,← iterate_succ_apply' (f := G b false)]

/-- **Lemma 4**, (7): the orbit of w under g₁ is a set `Lset j R`, and its size is 4·2^j. -/
lemma four_main (h : Returning b Θ) (h2 : 2 ≤ b) (N : ℕ) : ∀ w, Wt b Θ w → 0 < N →
    minimalPeriod (G b false) w = N → ∃ j R, orb b w = Lset j R ∧ N = 4*2^j := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    -- the first letter may be taken to be 1
    have main : ∀ x, Wt b Θ (co false x) → 0 < N → minimalPeriod (G b false) (co false x) = N →
        ∃ j R, orb b (co false x) = Lset j R ∧ N = 4*2^j := by
      intro x w hN hp
      obtain ⟨c,u,rfl⟩ := ex_co x
      cases c
      · obtain ⟨wu,ev,od⟩ := four_succ h h2 w
        have per : minimalPeriod (G b false) (co false (co false u)) =
            2*minimalPeriod (G b false) u := by
          have key : ∀ m, IsPeriodicPt (G b false) m (co false (co false u)) ↔
              ∃ k, m = 2*k ∧ IsPeriodicPt (G b false) k u := by
            intro m
            constructor
            · intro p
              obtain ⟨k,hk | hk⟩ := Nat.even_or_odd' m
              · subst hk
                refine ⟨k,rfl,?_⟩
                have := (ev k).symm.trans p.eq
                exact (co_inj (co_inj this).2).2
              · subst hk
                have := (od k).symm.trans p.eq
                exact absurd (co_inj this).1 (by decide)
            · rintro ⟨k,rfl,p⟩
              exact (ev k).trans (by rw [p.eq])
          apply Nat.dvd_antisymm
          · exact ((key _).2 ⟨_,rfl,isPeriodicPt_minimalPeriod _ _⟩).minimalPeriod_dvd
          · obtain ⟨k,e,p⟩ := (key _).1 (isPeriodicPt_minimalPeriod _ _)
            rw [e]; exact Nat.mul_dvd_mul_left 2 p.minimalPeriod_dvd
        rw [hp] at per
        obtain ⟨j,R,o,e⟩ := ih _ (by omega) u wu (by omega) rfl
        refine ⟨j+1,R,?_,by rw [per,e]; ring⟩
        have pu : IsPeriodicPt (G b false) (minimalPeriod (G b false) u) u :=
          isPeriodicPt_minimalPeriod _ _
        have ps : 0 < minimalPeriod (G b false) u := by omega
        ext x
        constructor
        · rintro ⟨k,rfl⟩
          obtain ⟨k,hk | hk⟩ := Nat.even_or_odd' k
          · subst hk; exact ⟨false,_,o ▸ ⟨k,rfl⟩,ev k⟩
          · subst hk; exact ⟨true,_,o ▸ ⟨k+1,rfl⟩,od k⟩
        · rintro ⟨β,y,hy,rfl⟩
          rw [← o] at hy
          cases β
          · obtain ⟨k,rfl⟩ := hy; exact ⟨2*k,ev k⟩
          · rw [← orb_next ps pu] at hy
            obtain ⟨k,rfl⟩ := hy; exact ⟨2*k+1,od k⟩
      · obtain ⟨a,R,rfl⟩ := ex_co u
        obtain ⟨o,e⟩ := four_zero h h2 w
        exact ⟨0,R,o,by rw [← hp,e]; rfl⟩
    intro w hw hN hp
    obtain ⟨c,x,rfl⟩ := ex_co w
    cases c
    · exact main x hw hN hp
    · have p : IsPeriodicPt (G b false) N (co true x) := hp ▸ isPeriodicPt_minimalPeriod _ _
      have q := minimalPeriod_apply (mk_mem_periodicPts hN p)
      have hw' := hw.next
      rw [← orb_next hN p]
      rw [hp] at q
      have e : G b false (co true x) = co false ((G b true)^[1] x) := cri_co _ _ _
      rw [e] at q hw' ⊢
      exact main _ hw' hN q

/-- **Lemma 4**: for s ∈ A all types (1, g₁^k(s)) are in Θ; for some j and R the orbit of s under g₁
is the set (7), its size 4·2^j divides b. -/
theorem lemma_four (h : Returning b Θ) (h2 : 2 ≤ b) {s : ℕ → Bool} (hs : (true,co false s) ∈ Θ) :
    (∀ k, (false,(G b false)^[k] s) ∈ Θ) ∧ ∃ j R, s ∈ Lset j R ∧ orb b s = Lset j R ∧
      minimalPeriod (G b false) s = 4*2^j ∧ 4*2^j ∣ b := by
  obtain ⟨w,p⟩ := wt_of h h2 hs
  have pos := p.minimalPeriod_pos (by omega)
  obtain ⟨j,R,o,e⟩ := four_main h h2 _ s w pos rfl
  exact ⟨w,j,R,o ▸ ⟨0,rfl⟩,o,e,e ▸ p.minimalPeriod_dvd⟩

/-- (8): if the rest of an element of A is R, then aR ∈ A for both letters a. -/
lemma eight (h : Returning b Θ) (h2 : 2 ≤ b) {j : ℕ} {R : ℕ → Bool}
    (w : ∀ x ∈ Lset j R, (false,x) ∈ Θ) (a : Bool) : (true,co false (co a R)) ∈ Θ := by
  induction j with
  | zero => exact h.fst h2 (w (co true (co false (co a R))) ⟨true,a,rfl⟩)
  | succ j ih =>
    exact ih fun x hx => h.fst h2 (h.fst h2 (w (co false (co false x)) ⟨false,x,hx,rfl⟩))

lemma orb_mem {s x : ℕ → Bool} (w : ∀ k, (false,(G b false)^[k] s) ∈ Θ) (hx : x ∈ orb b s) :
    (false,x) ∈ Θ := by obtain ⟨k,rfl⟩ := hx; exact w k

/-- A second proof of (i), "only if": 8 divides b. (It does not use that b is even.) -/
theorem two_i_second (h2 : 2 ≤ b) (h : Returning b Θ) : 8 ∣ b := by
  obtain ⟨s,hs⟩ := h.exA h2
  obtain ⟨w,j,R,_,o,_,_⟩ := lemma_four h h2 hs
  have q := eight h h2 (fun x hx => orb_mem w (o ▸ hx)) (R 0)
  obtain ⟨_,j,R',m,_,_,d⟩ := lemma_four h h2 q
  match j,m,d with
  | 0,⟨t,a,e⟩,_ =>
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [co] at e0 e1
    rw [e0] at e1; revert e1; cases t <;> simp
  | j+1,_,d => exact (Dvd.intro (2^j) (by ring)).trans d

/-- The rest of a column from the digit n on. -/
def dr (n : ℕ) (y : ℕ → Bool) : ℕ → Bool := fun k => y (k+n)

lemma dr_two (R : ℕ → Bool) : R = co (R 0) (co (R 1) (dr 2 R)) := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rfl

section sixteen
variable (h : Returning b Θ) (h2 : 2 ≤ b) (h16 : ¬ 16 ∣ b)
include h h2 h16

/-- For 16 ∤ b an element of A begins with at most one pair of equal letters. -/
lemma le_one {s : ℕ → Bool} (hs : (true,co false s) ∈ Θ) : ∃ j R, j ≤ 1 ∧ s ∈ Lset j R ∧
    ∀ x ∈ Lset j R, (false,x) ∈ Θ := by
  obtain ⟨w,j,R,m,o,_,d⟩ := lemma_four h h2 hs
  refine ⟨j,R,?_,m,fun x hx => orb_mem w (o ▸ hx)⟩
  by_contra q
  obtain ⟨i,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
  exact h16 ((Dvd.intro (2^i) (by ring)).trans d)

/-- One pair of equal letters: the next pair is a pair of different letters. -/
lemma one_pair {c : Bool} {x : ℕ → Bool} (hs : (true,co false (co c (co c x))) ∈ Θ) :
    x 0 ≠ x 1 ∧ ∀ y ∈ Lset 1 (dr 3 x), (false,y) ∈ Θ := by
  obtain ⟨j,R,hj,m,w⟩ := le_one h h2 h16 hs
  match j,hj,m,w with
  | 0,_,⟨t,a,e⟩,_ =>
    obtain ⟨rfl,e⟩ := co_inj e
    obtain ⟨e,_⟩ := co_inj e
    revert e; cases c <;> simp
  | 1,_,⟨β,y,⟨t,a,e'⟩,e⟩,w =>
    have e := (co_inj (co_inj e).2).2
    subst e' e
    exact ⟨by cases t <;> simp [co],w⟩

/-- What (8) gives for a rest R. -/
lemma rest {R : ℕ → Bool} (q : ∀ a, (true,co false (co a R)) ∈ Θ) :
    R 1 ≠ R 2 ∧ R 4 ≠ R 5 ∧ ∀ a, (true,co false (co a (dr 2 R))) ∈ Θ := by
  have q0 := q (R 0)
  have q1 := q (!R 0)
  have eR : R = co (R 0) (dr 1 R) := by
    funext n; cases n <;> rfl
  rw [eR] at q0
  obtain ⟨p1,w⟩ := one_pair h h2 h16 q0
  refine ⟨p1,?_,fun a => ?_⟩
  · have m := w (co true (co true (co false (co true (co true (dr 3 (dr 1 R)))))))
      ⟨true,_,⟨false,true,rfl⟩,rfl⟩
    have := h.fst h2 (h.fst h2 m)
    exact (one_pair h h2 h16 this).1
  · obtain ⟨j,R',hj,m,w⟩ := le_one h h2 h16 q1
    match j,hj,m,w with
    | 0,_,⟨t,c,e⟩,w =>
      have e := (co_inj (co_inj ((congrArg (co (!R 0)) (dr_two R)).symm.trans e)).2).2
      have e := (co_inj e).2
      rw [e]; exact eight h h2 w a
    | 1,_,⟨β,y,_,e⟩,_ =>
      obtain ⟨e0,e⟩ := co_inj ((congrArg (co (!R 0)) (dr_two R)).symm.trans e)
      have := (co_inj e).1
      rw [← e0] at this
      revert this; cases R 0 <;> simp

lemma alt {R : ℕ → Bool} (q : ∀ a, (true,co false (co a R)) ∈ Θ) (k : ℕ) :
    R (2*k+1) ≠ R (2*k+2) ∧ R (2*k+4) ≠ R (2*k+5) := by
  induction k generalizing R with
  | zero => have := rest h h2 h16 q; exact ⟨this.1,this.2.1⟩
  | succ k ih => exact ih (rest h h2 h16 q).2.2

/-- The letters of an element of A alternate from some place on. -/
lemma altA {s : ℕ → Bool} (hs : (true,co false s) ∈ Θ) : ∃ N, ∀ n ≥ N, s n ≠ s (n+1) := by
  obtain ⟨j,R,hj,m,w⟩ := le_one h h2 h16 hs
  have a := alt h h2 h16 (eight h h2 w)
  have aR : ∀ n ≥ 3, R n ≠ R (n+1) := by
    intro n hn
    obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' n
    · have := (a (k-2)).2
      rwa [show 2*(k-2)+4 = 2*k by omega,show 2*(k-2)+5 = 2*k+1 by omega] at this
    · exact (a k).1
  match j,hj,m with
  | 0,_,⟨t,c,e⟩ =>
    refine ⟨6,fun n hn => ?_⟩
    obtain ⟨i,rfl⟩ : ∃ i, n = i+3 := ⟨n-3,by omega⟩
    rw [e]; exact aR i (by omega)
  | 1,_,⟨β,y,⟨t,c,e'⟩,e⟩ =>
    refine ⟨8,fun n hn => ?_⟩
    obtain ⟨i,rfl⟩ : ∃ i, n = i+5 := ⟨n-5,by omega⟩
    rw [e,e']; exact aR i (by omega)

end sixteen

lemma tail_co {i : Bool} {u : ℕ → Bool} (h : ∃ N, ∀ n ≥ N, u n ≠ u (n+1)) :
    ∃ N, ∀ n ≥ N, co i u n ≠ co i u (n+1) := by
  obtain ⟨N,h⟩ := h
  refine ⟨N+1,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  exact h m (by omega)

/-- **Theorem 2(ii)**: if 16 ∤ b (and then 8 | b by (i)), every column of a returning set ends in
1,b,1,b,…, except that the type (1,111…) may occur. -/
theorem two_ii (h2 : 2 ≤ b) (h16 : ¬ 16 ∣ b) (h : Returning b Θ) (d : Bool) (y : ℕ → Bool)
    (m : (d,y) ∈ Θ) (ne : (d,y) ≠ (false,fun _ => false)) : ∃ N, ∀ n ≥ N, y n ≠ y (n+1) := by
  have B : ∀ y, (true,y) ∈ Θ → ∃ N, ∀ n ≥ N, y n ≠ y (n+1) := by
    intro y m
    obtain ⟨i,u,rfl⟩ := ex_co y
    refine tail_co ?_
    rcases h.toA h2 m with a | ⟨v,a,j,rfl⟩
    · exact altA h h2 h16 a
    · exact tail_co (altA h h2 h16 a)
  cases d
  · have : ∃ n, y n = true := by
      by_contra q
      push Not at q
      exact ne (Prod.ext rfl (funext fun n => by simpa using q n))
    obtain ⟨n,hn⟩ := this
    clear ne
    induction n generalizing y with
    | zero =>
      obtain ⟨i,u,rfl⟩ := ex_co y
      obtain rfl : i = true := hn
      exact tail_co (B _ (h.fst h2 m))
    | succ n ih =>
      obtain ⟨i,u,rfl⟩ := ex_co y
      cases i
      · exact tail_co (ih u (h.fst h2 m) hn)
      · exact tail_co (B _ (h.fst h2 m))
  · exact B y m

/-- **Theorem 2(iii)**: the types of a sequence κ with 𝒟(κ) = κ are never a returning set. -/
theorem two_iii (h2 : 2 ≤ b) {κ : ℕ → Bool} (hκ : D b κ κ) :
    ¬ Returning b (types b fun _ => κ) := by
  intro h
  have m : (true,fun _ => true) ∈ types b fun _ => κ := by
    by_cases e : κ 0 = true
    · refine ⟨0,0,Prod.ext e.symm (funext fun k => ?_)⟩
      have c : ∀ k, cut b (sh 0 fun _ => κ) 0 k = 0 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [cut,ih]; rfl
      change true = κ (cut b _ 0 (k+1))
      rw [c,e]
    · have e : κ 0 = false := by simpa using e
      have s1 : MA.Su (fun j => vl b (κ j)) 1 = 1 := by simp [MA.Su,e,vl]
      have k1 : κ 1 = true := by
        have := (hκ 0).2.2
        rw [zero_add,s1] at this
        change κ 1 ≠ κ 0 at this
        rw [e] at this; simpa using this
      refine ⟨0,1,Prod.ext k1.symm (funext fun k => ?_)⟩
      have c : ∀ k, cut b (sh 0 fun _ => κ) 1 k = 1 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [cut,ih]; exact s1
      change true = κ (cut b _ 1 (k+1))
      rw [c,k1]
  have e : (fun _ => true : ℕ → Bool) = co true fun _ => true := by
    funext n; cases n <;> rfl
  rw [e] at m
  have a := h.closed _ _ _ m 1 (by simp [vl]; omega)
  have a0 := h.fst h2 m
  rw [e] at a0
  rw [iterate_one,e,h.flip a0] at a
  obtain ⟨_,j,R,ms,_⟩ := lemma_four h h2 a
  clear a a0 e m
  have : ∀ j, (fun _ => true : ℕ → Bool) ∉ Lset j R := by
    intro j
    induction j with
    | zero =>
      rintro ⟨t,a,e⟩
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp only [co] at e0 e1
      rw [← e0] at e1; exact absurd e1 (by decide)
    | succ j ih =>
      rintro ⟨β,y,hy,e⟩
      have : y = fun _ => true := by
        funext n; exact (congrFun e (n+2)).symm
      exact ih (this ▸ hy)
  exact this j ms

end Kol.Tw
