import OaSt

/-!
# relatives/odd-alphabet-complexity, §7: the lengths of the vertices as a four-coordinate system

For odd a < b put m = (a+b)/2, δ = (b−a)/2 and Z(s) = |s|+2 for the vertex with choices s.
With r+η = m, r²η = δ² and (r−1)C = 2(δ−1), the vector
(Z(pqt), Z(qt), Z(t), Z(pqt)−ηZ(qt)−rηZ(t)−C) moves by the maps `step` of the sign word (`link`).

* `Odds.sys`: the lengths satisfy the hypotheses of `Sys`, with Z the function `zz`.
-/

namespace Kol.Oa
open List

variable {a b : ℕ}

noncomputable def ZZ (a b : ℕ) (s : List Bool) : ℝ := ln a b s+2
noncomputable def dl (a b : ℕ) : ℝ := ((b : ℝ)-a)/2

/-- The sign word of a string of choices: consecutive choices are compared, the newest is dropped. -/
def sg : List Bool → List Bool
  | _::p::q::s => (p ^^ q)::sg (p::q::s)
  | _ => []

lemma sg_any (x y : Bool) (s) : sg (x::s) = sg (y::s) := by
  rcases s with _ | ⟨p,_ | ⟨q,s⟩⟩ <;> rfl

lemma sg_len (p q : Bool) (t) : (sg (p::q::t)).length = t.length := by
  induction t generalizing p q with
  | nil => rfl
  | cons r t ih => rw [sg,length_cons,ih,length_cons]

lemma sg_surj (u : List Bool) : ∃ q t, ∀ p, sg (p::q::t) = u := by
  induction u with
  | nil => exact ⟨true,[],fun _ => rfl⟩
  | cons e u ih =>
    obtain ⟨q,t,h⟩ := ih
    refine ⟨e ^^ q,q::t,fun p => ?_⟩
    rw [sg,h]; cases e <;> cases q <;> rfl

lemma ZZ_rec (ha : Odd a) (hb : Odd b) (x p q : Bool) (s) : ZZ a b (x::p::q::s) =
    mm a b*ZZ a b (p::q::s)-dl a b^2*ZZ a b s+ei (p ^^ q)*(2*dl a b^2)*ZZ a b s-2*(dl a b-1) := by
  have r : (4*(ln a b (x::p::q::s) : ℝ)) = 2*(a+b)*ln a b (p::q::s)+8*a-
      ((eps p*eps q : ℤ) : ℝ)*((b : ℝ)-a)^2*(ln a b s+2) := by
    exact_mod_cast recursion ha hb x p q s
  have e : ((eps p*eps q : ℤ) : ℝ) = 1-2*ei (p ^^ q) := by
    cases p <;> cases q <;> norm_num [eps,ei]
  rw [e] at r
  unfold ZZ mm dl
  linear_combination r/4

lemma params (h : Odds a b) : ∃ r η C : ℝ, 1 ≤ r ∧ 0 < η ∧ η ≤ 1 ∧ r+η = mm a b ∧ r^2*η = dl a b^2 ∧
    0 ≤ C ∧ C ≤ 2 ∧ (r-1)*C = 2*(dl a b-1) ∧ (a = 1 → η = 1 ∧ C = 2) ∧ (3 ≤ a → 3 ≤ r) := by
  obtain ⟨i,hi⟩ := h.oa
  obtain ⟨j,hj⟩ := h.ob
  have lt := h.lt
  have d1 : 1 ≤ dl a b := by
    have : (a : ℝ)+2 ≤ b := by exact_mod_cast (by omega : a+2 ≤ b)
    unfold dl; linarith
  have md : mm a b = a+dl a b := by unfold mm dl; ring
  rcases Nat.lt_or_ge a 3 with a3 | a3
  · have a1 : a = 1 := by omega
    refine ⟨dl a b,1,2,d1,one_pos,le_rfl,?_,by ring,by norm_num,le_rfl,by ring,
      fun _ => ⟨rfl,rfl⟩,fun _ => by omega⟩
    rw [md,a1]; push_cast; ring
  have a3' : (3 : ℝ) ≤ a := by exact_mod_cast a3
  set m := mm a b
  set δ := dl a b
  have ivt := intermediate_value_Icc' (show m-1 ≤ m by linarith)
    (show ContinuousOn (fun x : ℝ => x^2*(m-x)) (Set.Icc (m-1) m) by fun_prop)
  obtain ⟨r,⟨r1,r2⟩,re⟩ := ivt (show δ^2 ∈ Set.Icc _ _ from
    ⟨by simp only [sub_self,mul_zero]; positivity,by nlinarith⟩)
  simp only at re
  have r3 : 3 ≤ r := by linarith
  have rp : 0 < r-1 := by linarith
  have η0 : 0 < m-r := by
    by_contra n
    have : r^2*(m-r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 n)
    nlinarith
  refine ⟨r,m-r,2*(δ-1)/(r-1),by linarith,η0,by linarith,by ring,re,
    div_nonneg (by linarith) rp.le,?_,by field_simp,fun q => by omega,fun _ => r3⟩
  rw [div_le_iff₀ rp]; linarith

noncomputable def vec (a b : ℕ) (r η C : ℝ) (p q : Bool) (t : List Bool) : V4 :=
  ⟨ZZ a b (p::q::t),ZZ a b (q::t),ZZ a b t,ZZ a b (p::q::t)-η*ZZ a b (q::t)-r*η*ZZ a b t-C⟩

/-- The first vector. -/
noncomputable def al0 (a b : ℕ) (r η C : ℝ) : V4 := vec a b r η C true true []

lemma vec_nil (r η C : ℝ) (p q) : vec a b r η C p q [] = al0 a b r η C := by
  have e1 : ZZ a b [p,q] = ZZ a b [true,true] := by unfold ZZ; rw [ln_two,ln_two]
  have e2 : ZZ a b [q] = ZZ a b [true] := by unfold ZZ; rw [ln_any q true]
  unfold al0 vec; rw [e1,e2]

lemma link (h : Odds a b) {r η C : ℝ} (h1 : r+η = mm a b) (h2 : r^2*η = dl a b^2)
    (h3 : (r-1)*C = 2*(dl a b-1)) (p q : Bool) (t : List Bool) :
    act r η C (2*dl a b^2) (sg (p::q::t)) (al0 a b r η C) = vec a b r η C p q t := by
  induction t generalizing p q with
  | nil => rw [vec_nil]; rfl
  | cons q' t ih =>
    rw [sg,act,ih]
    have e := ZZ_rec h.oa h.ob p q q' t
    ext
    · simp only [step,vec]
      rw [e]
      linear_combination ZZ a b (q::q'::t)*h1-ZZ a b t*h2-h3
    · rfl
    · rfl
    · simp only [step,vec]
      rw [e]
      linear_combination ZZ a b (q::q'::t)*h1-ZZ a b t*h2-h3

lemma ZZ_le (h : a < b) (x : Bool) (s) : ZZ a b (x::s) ≤ b*ZZ a b s ∧
    a*ZZ a b s+2 ≤ ZZ a b (x::s) := by
  obtain ⟨p,q⟩ := ln_le h x s
  have p' : (ln a b (x::s) : ℝ) ≤ 2*a+b*ln a b s := by exact_mod_cast p
  have q' : 2*(a : ℝ)+a*ln a b s ≤ ln a b (x::s) := by exact_mod_cast q
  have : (a : ℝ)+1 ≤ b := by exact_mod_cast h
  unfold ZZ
  constructor <;> linarith

lemma ZZ_two (s) : 2 ≤ ZZ a b s := by unfold ZZ; linarith [Nat.cast_nonneg (α := ℝ) (ln a b s)]

lemma al0_val (r η C : ℝ) : (al0 a b r η C).x = 2*a+2*a*mm a b+2 ∧ (al0 a b r η C).y = 2*a+2 ∧
    (al0 a b r η C).z = 2 := by
  have l1 : ln a b [true] = 2*a := by rw [ln_cons]; simp [rn,su]
  have l0 : ln a b [] = 0 := rfl
  refine ⟨?_,?_,?_⟩
  · change ZZ a b [true,true] = _
    rw [ZZ,ln_two]; unfold mm; push_cast; ring
  · change ZZ a b [true] = _
    rw [ZZ,l1]; push_cast; ring
  · change ZZ a b [] = _
    rw [ZZ,l0]; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- The system of the lengths; `zz` is Z at any string of choices with the given sign word. -/
theorem Odds.sys (h : Odds a b) : ∃ (R Q Z : List Bool → ℝ) (c K c1 L B : ℝ),
    Sys R Q Z c K c1 L B ∧ ∀ p q t, Z (sg (p::q::t)) = ZZ a b (p::q::t) := by
  obtain ⟨r,η,C,r1,η0,η1,e1,e2,C0,C2,e3,c1,c3⟩ := params h
  have LK := link h e1 e2 e3
  obtain ⟨vx,vy,vz⟩ := al0_val (a := a) (b := b) r η C
  set α := al0 a b r η C with α0
  have a1 : (1 : ℝ) ≤ a := h.a1
  have ab : (a : ℝ)+1 ≤ b := by exact_mod_cast h.lt
  have b0 : (0 : ℝ) < b := by linarith
  have d1 : 1 ≤ dl a b := by
    obtain ⟨i,hi⟩ := h.oa
    obtain ⟨j,hj⟩ := h.ob
    have lt := h.lt
    have : (a : ℝ)+2 ≤ b := by exact_mod_cast (by omega : a+2 ≤ b)
    unfold dl; linarith
  have md : mm a b = a+dl a b := by unfold mm dl; ring
  have hα : α.h = α.x-η*α.y-r*η*α.z-C := rfl
  have rη : r*η ≤ dl a b := by
    have : (r*η)^2 ≤ dl a b^2 := by
      rw [← e2,mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    exact le_of_sq_le_sq this (by linarith)
  set D := 2*dl a b^2
  have D0 : 0 < D := by positivity
  set A := fun u => act r η C D u α
  have rep (u) : ∃ q t, ∀ p, A u = vec a b r η C p q t := by
    obtain ⟨q,t,e⟩ := sg_surj u
    exact ⟨q,t,fun p => by rw [← LK,e]⟩
  have hs (e u) : (A (e::u)).h = r*(A u).h+ei e*D*(A u).z := rfl
  have xs (e u) : (A (e::u)).x = η*(A u).x+r*η*(A u).y+(A (e::u)).h+C := by
    change _+_+_+_+_ = _+_+(_+_)+_; ring
  have xy (u) : (A u).y ≤ (A u).x ∧ (A u).x ≤ b*(A u).y ∧ a*(A u).y+2 ≤ (A u).x := by
    obtain ⟨q,t,e⟩ := rep u
    rw [e true]
    have l := ZZ_le h.lt true (q::t); have := ZZ_two (a := a) (b := b) (q::t)
    simp only [vec]
    refine ⟨?_,l.1,l.2⟩
    nlinarith
  have yz (u) : (A u).z ≤ (A u).y ∧ (A u).y ≤ b*(A u).z ∧ 2 ≤ (A u).z := by
    obtain ⟨q,t,e⟩ := rep u
    rw [e true]
    have l := ZZ_le h.lt q t; have z := ZZ_two (a := a) (b := b) t
    simp only [vec]
    refine ⟨?_,l.1,z⟩
    nlinarith
  have case : (a = 1 ∧ η = 1 ∧ C = 2 ∧ α.h = 0) ∨ (3 ≤ r ∧ (3 : ℝ) ≤ a ∧ 1 ≤ α.h) := by
    rcases Nat.lt_or_ge a 3 with a3 | a3
    · have a1 : a = 1 := by obtain ⟨i,hi⟩ := h.oa; omega
      obtain ⟨q1,q2⟩ := c1 a1
      refine Or.inl ⟨a1,q1,q2,?_⟩
      have a1' : (a : ℝ) = 1 := by exact_mod_cast a1
      rw [hα,vx,vy,vz,q1,q2]
      rw [q1] at e1
      linear_combination (2*mm a b)*a1'-2*e1
    · have a3' : (3 : ℝ) ≤ a := by exact_mod_cast a3
      refine Or.inr ⟨c3 a3,a3',?_⟩
      rw [hα,vx,vy,vz,md]
      nlinarith
  have h0 : 0 ≤ α.h := by rcases case with c | c <;> linarith [c.2.2]
  have hn (u) : α.h ≤ (A u).h := by
    induction u with
    | nil => exact le_rfl
    | cons e u ih =>
      rw [hs]
      have := mul_nonneg (mul_nonneg (ei_nn e) D0.le) (by linarith [(yz u).2.2] : 0 ≤ (A u).z)
      nlinarith
  have hq : ∃ n : ℝ, 0 < n ∧ ∀ u, n*(A u).x*α.h ≤ (A u).h := by
    rcases case with ⟨-,-,-,c⟩ | ⟨r3,a3,h1⟩
    · exact ⟨1,one_pos,fun u => by rw [c,mul_zero,← c]; exact hn u⟩
    set N := 9+α.x+r*α.y
    have y0 : 0 ≤ α.y := by rw [vy]; linarith
    have x0 : 0 ≤ α.x := y0.trans (xy []).1
    have ry : 0 ≤ r*α.y := by positivity
    have N9 : 9 ≤ N := by linarith
    have inv (u) : (A u).x ≤ N*(A u).h ∧ r*(A u).y ≤ N*(A u).h := by
      induction u with
      | nil =>
        have : N*1 ≤ N*α.h := mul_le_mul_of_nonneg_left h1 (by linarith)
        exact ⟨by change α.x ≤ N*α.h; linarith,by change r*α.y ≤ N*α.h; linarith⟩
      | cons e u ih =>
        have k := mul_nonneg (mul_nonneg (ei_nn e) D0.le) (by linarith [(yz u).2.2] : 0 ≤ (A u).z)
        have H := hs e u
        have H1 := h1.trans (hn (e::u))
        have r0 : 0 < r := by linarith
        have g : r*(A u).h ≤ (A (e::u)).h := by linarith
        have g' := mul_le_mul_of_nonneg_left g (show 0 ≤ N by linarith)
        have i1 := mul_le_mul_of_nonneg_left ih.1 r0.le
        constructor
        · rw [xs]
          have t1 : 3*(A u).x ≤ N*(A (e::u)).h := by
            have : 0 ≤ (A u).x := by linarith [(yz u).2.2,(yz u).1,(xy u).1]
            have := mul_le_mul_of_nonneg_right r3 this
            linarith
          have t2 : 3*(r*(A u).y) ≤ N*(A (e::u)).h := by
            have : 0 ≤ r*(A u).y := mul_nonneg r0.le (by linarith [(yz u).2.2,(yz u).1])
            have := mul_le_mul_of_nonneg_right r3 this
            have := mul_le_mul_of_nonneg_left ih.2 r0.le
            linarith
          have x0 : 0 ≤ (A u).x := by linarith [(yz u).2.2,(yz u).1,(xy u).1]
          have y0 : 0 ≤ r*(A u).y := mul_nonneg r0.le (by linarith [(yz u).2.2,(yz u).1])
          have s1 : η*(A u).x ≤ (A u).x := mul_le_of_le_one_left x0 η1
          have s2 : r*η*(A u).y ≤ r*(A u).y := by
            have := mul_le_of_le_one_left y0 η1; linarith
          have n9 := mul_le_mul_of_nonneg_right N9 (by linarith : 0 ≤ (A (e::u)).h)
          linarith
        · change r*(A u).x ≤ _; linarith
    refine ⟨1/(N*α.h),by positivity,fun u => ?_⟩
    have := (inv u).1
    rw [show 1/(N*α.h)*(A u).x*α.h = (A u).x/N by field_simp,div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨n,n0,hq⟩ := hq
  have x1 : 2 ≤ α.x := le_trans (show (2 : ℝ) ≤ α.y by rw [vy]; linarith) (xy []).1
  have b1 : (1 : ℝ) ≤ b := by linarith
  set c' := min n (1/(b^2*α.x))
  have cp : 0 < c' := by positivity
  have cn : c' ≤ n := min_le_left _ _
  have cx : c'*(b^2*α.x) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have L1 : (1 : ℝ) < 1+1/b := by have : 0 < 1/(b : ℝ) := by positivity
                                  linarith
  have par (t g : ℝ) (t1 : 1 ≤ t) (t2 : t ≤ 2) (g0 : 0 ≤ g) (g2 : g ≤ 2)
      (cmp : t+C ≤ η*t+r*η*t+r*g) (gh : g ≤ α.h) : Par r η C D α b (1+1/b) t g c' := by
    refine ⟨r1,η0,C0,D0,t1,t2,g0,g2,cmp,?_,b1,L1,cp,?_,?_,fun u => ⟨(xy u).1,(xy u).2.1⟩,
      fun u => ⟨(yz u).1,(yz u).2.1⟩,?_,?_⟩
    · refine ⟨by simp only; linarith,?_,?_,gh⟩
      · simp only; rw [vy]; linarith
      · simp only; rw [vz]; exact t2
    · intro e u
      change (1+1/b)*(A u).x ≤ (A (e::u)).x
      have x0 : 0 ≤ (A u).x := by linarith [(yz u).2.2,(yz u).1,(xy u).1]
      have iy : 1/(b : ℝ)*(A u).x ≤ (A u).y := by
        rw [one_div_mul_eq_div,div_le_iff₀ b0]; linarith [(xy u).2.1]
      rcases case with ⟨-,q1,-,-⟩ | ⟨-,a3,-⟩
      · rw [xs,q1]
        have := h0.trans (hn (e::u))
        have y0 : 0 ≤ (A u).y := by linarith [(yz u).2.2,(yz u).1]
        have := mul_le_mul_of_nonneg_right r1 y0
        linarith
      · have := (xy (e::u)).2.2
        change a*(A u).x+2 ≤ _ at this
        have := (xy u).1
        nlinarith
    · intro e u; exact (xy (e::u)).2.1
    · intro u
      refine ⟨h0.trans (hn u),?_⟩
      obtain ⟨q,t,e⟩ := rep u
      change (A u).h ≤ (A u).x
      rw [e true]
      simp only [vec]
      have z1 := ZZ_two (a := a) (b := b) (q::t); have z2 := ZZ_two (a := a) (b := b) t
      have := mul_nonneg η0.le (by linarith : 0 ≤ ZZ a b (q::t))
      have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ r) η0.le) (by linarith : 0 ≤ ZZ a b t)
      linarith
    · intro u
      have x0 : 0 ≤ (A u).x := by linarith [(yz u).2.2,(yz u).1,(xy u).1]
      have g1 : c'*α.x*b^2*(A u).x ≤ (A u).x := by
        have := mul_le_mul_of_nonneg_right cx x0
        linarith
      have g2 : c'*α.x*(A u).x ≤ (A u).z := by
        have k : (A u).x ≤ b^2*(A u).z := by
          have := mul_le_mul_of_nonneg_left (yz u).2.1 b0.le
          linarith [(xy u).2.1]
        have : b^2*(c'*α.x*(A u).x) ≤ b^2*(A u).z := by linarith
        exact le_of_mul_le_mul_left this (by positivity)
      have cu : 0 ≤ c'*(A u).x := mul_nonneg cp.le x0
      refine ⟨?_,?_,?_,?_⟩
      · change c'*(A u).x*α.x ≤ (A u).x
        linarith [(yz u).1,(xy u).1]
      · change c'*(A u).x*α.y ≤ (A u).y
        have := mul_le_mul_of_nonneg_left (show α.y ≤ α.x from (xy []).1) cu
        linarith [(yz u).1]
      · change c'*(A u).x*α.z ≤ (A u).z
        have := mul_le_mul_of_nonneg_left (show α.z ≤ α.x from (yz []).1.trans (xy []).1) cu
        linarith
      · change c'*(A u).x*α.h ≤ (A u).h
        refine le_trans ?_ (hq u)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cn x0) h0
  have fin : ∃ t g, Par r η C D α b (1+1/b) t g c' := by
    rcases case with ⟨-,q1,q2,q3⟩ | ⟨r3,-,h1⟩
    · exact ⟨2,0,par 2 0 one_le_two le_rfl le_rfl zero_le_two (by rw [q1,q2]; linarith) h0⟩
    · refine ⟨1,1,par 1 1 le_rfl one_le_two zero_le_one one_le_two ?_ h1⟩
      have := mul_nonneg (by linarith : 0 ≤ r) η0.le
      linarith
  obtain ⟨t,g,P⟩ := fin
  obtain ⟨c,c1,S⟩ := P.sys
  exact ⟨_,_,_,c,_,c1,_,_,S,fun p q t => by rw [LK]; rfl⟩

end Kol.Oa
#print axioms Kol.Oa.Odds.sys
