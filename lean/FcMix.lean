import FcChain

/-! results/structure/finite-covers: X_{p,p+1} is chain mixing and has no clopen sets that are
invariant under a power of the shift, apart from the trivial ones; Proposition 2, and the remark on
X_{1,3}. -/
namespace Kol.Fc
open Set

/-- Hypothesis (i) of Theorem 3. -/
def NoClopen {Y : Type*} [TopologicalSpace Y] (S : Y ≃ₜ Y) : Prop :=
  ∀ k, 1 ≤ k → ∀ A : Set Y, IsClopen A → (S^[k])⁻¹' A = A → A = ∅ ∨ A = univ

lemma Ch.map {E F : Type*} {R : E → E → Prop} {R' : F → F → Prop} {T : E → E} {T' : F → F}
    (f : E → F) (h : ∀ a b, R (T a) b → R' (T' (f a)) (f b)) {k : ℕ} {y y' : E}
    (c : Ch R T k y y') : Ch R' T' k (f y) (f y') := by
  obtain ⟨k1,s,rfl,rfl,h2⟩ := c
  exact ⟨k1,fun j => f (s j),rfl,rfl,fun j hj => h _ _ (h2 j hj)⟩

section
variable {p : ℕ} (hp : 1 ≤ p)
include hp

/-- Window chains of every large length join any two points of X_{p,p+1}. -/
lemma mix_win (N : ℕ) : ∃ L, ∀ l ≥ L, ∀ x y : X p (p+1),
    Ch ((rowBas (X p (p+1))).E N) (Sx p (p+1)) l x y := by
  let φ : Wd p (p+1) (0+1) → Equiv.Perm Unit := fun _ => 1
  have ss (v w : Wd p (p+1) 0 × Unit) : v = w :=
    Prod.ext (Subtype.ext (funext fun i => i.elim0)) rfl
  obtain ⟨⟨x0,h0⟩⟩ := X_nonempty hp (show p < p+1 by omega)
  let z0 : X p (p+1) × Unit := (⟨x0,h0⟩,())
  have one : (Gp φ).per (vt 0 z0) = 1 := by
    obtain ⟨e,h1,h2⟩ := vt_step φ z0
    have d := Gr.Dir.cons (G := Gp φ) e (.nil _)
    rw [ss ((Gp φ).t e) ((Gp φ).o e)] at d
    have := Gr.per_dvd (.refl _) d
    rw [h1] at this
    exact Nat.dvd_one.1 this
  obtain ⟨κ,-,h⟩ := win_large hp φ (vt 0 z0)
  obtain ⟨L,hL⟩ := h N (by omega)
  have all (z : X p (p+1) × Unit) : z ∈ CK φ (vt 0 z0) := by
    rw [CK,mem_ofPred_eq,ss (vt 0 z) (vt 0 z0)]; exact .refl _
  refine ⟨L,fun l hl x y => ?_⟩
  have c := hL l hl (x,()) (y,()) (all _) (all _) (congrArg κ (ss _ _))
  rw [one,mul_one] at c
  exact c.map Prod.fst fun a b g => g.1

/-- **X_{p,p+1} is chain mixing**, for every metric of its topology. -/
theorem chain_mixing (M : MetricSpace (X p (p+1)))
    (hM : M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    ∀ ε > 0, ∃ L, ∀ l ≥ L, ∀ x y, Ch (near M ε) (Sx p (p+1)) l x y := by
  intro ε e0
  have := X_compact hp (show p < p+1 by omega)
  obtain ⟨N,hN⟩ := (bridge (rowBas (X p (p+1))) M hM).1 ε e0
  obtain ⟨L,hL⟩ := mix_win hp N
  exact ⟨L,fun l hl x y => (hL l hl x y).mono hN⟩

/-- **X_{p,p+1} satisfies (i)**. -/
theorem no_clopen : NoClopen (Sx p (p+1)) := by
  classical
  intro k k1 A hA inv
  have := X_compact hp (show p < p+1 by omega)
  set S := Sx p (p+1)
  have per (j : ℕ) (x : X p (p+1)) : S^[j+k] x ∈ A ↔ S^[j] x ∈ A := by
    rw [Nat.add_comm j k,Function.iterate_add_apply]
    exact Set.ext_iff.1 inv (S^[j] x)
  have pers (m j : ℕ) (x : X p (p+1)) : S^[j+m*k] x ∈ A ↔ S^[j] x ∈ A := by
    induction m with
    | zero => simp
    | succ m ih => rw [show j+(m+1)*k = j+m*k+k by ring,per,ih]
  -- a window that decides the k sets
  have c (j : ℕ) : Continuous fun x : X p (p+1) => decide (S^[j] x ∈ A) := by
    have a : Continuous fun x : X p (p+1) => decide (x ∈ A) := by
      refine (IsLocallyConstant.iff_continuous _).1
        (IsLocallyConstant.iff_isOpen_fiber.2 fun b => ?_)
      cases b
      · have e : (fun x : X p (p+1) => decide (x ∈ A))⁻¹' {false} = Aᶜ := by ext; simp
        change IsOpen ((fun x : X p (p+1) => decide (x ∈ A))⁻¹' {false})
        rw [e]; exact hA.compl.isOpen
      · have e : (fun x : X p (p+1) => decide (x ∈ A))⁻¹' {true} = A := by ext; simp
        change IsOpen ((fun x : X p (p+1) => decide (x ∈ A))⁻¹' {true})
        rw [e]; exact hA.isOpen
    exact a.comp (S.continuous.iterate j)
  obtain ⟨N,hN⟩ := (rowBas (X p (p+1))).unif
    (continuous_pi fun j : Fin k => c j)
  have hN' (j : ℕ) (x y : X p (p+1)) (e : (rowBas (X p (p+1))).E N x y) :
      S^[j] x ∈ A ↔ S^[j] y ∈ A := by
    have g := congrFun (hN x y e) ⟨j%k,Nat.mod_lt _ k1⟩
    have h := pers (j/k) (j%k)
    rw [Nat.mod_add_div' j k] at h
    rw [h,h]
    simpa using g
  obtain ⟨L,hL⟩ := mix_win hp N
  rcases A.eq_empty_or_nonempty with g | ⟨x,hx⟩
  · exact .inl g
  refine .inr (eq_univ_of_forall fun y => ?_)
  obtain ⟨-,s,s0,s1,hs⟩ := hL (L*k) (Nat.le_mul_of_pos_right L k1) x y
  have run (i : ℕ) : i ≤ L*k → ∀ j, S^[j] (s i) ∈ A ↔ S^[j+i] x ∈ A := by
    induction i with
    | zero => intro _ j; rw [s0]; rfl
    | succ i ih =>
      intro hi j
      rw [← hN' j _ _ (hs i (by omega)),← Function.iterate_succ_apply,ih (by omega)]
      rw [show j.succ+i = j+(i+1) by omega]
  have := (run (L*k) le_rfl 0).2 (by rw [pers]; exact hx)
  rwa [s1] at this
end

/-! ### The offset of the site 0 in its run -/

section
variable {p q : ℕ} (hp : 1 ≤ p) (hq : p < q)

open Classical in
/-- The number of sites before 0 in the run of 0. -/
noncomputable def off (x : X p q) : ℕ :=
  if h : ∃ j : ℕ, x.1 (-(j:ℤ)-1) ≠ x.1 (-(j:ℤ)) then Nat.find h else 0

lemma off_eq {x : X p q} {j : ℕ} (h : x.1 (-(j:ℤ)-1) ≠ x.1 (-(j:ℤ)))
    (g : ∀ i : ℕ, i < j → x.1 (-(i:ℤ)-1) = x.1 (-(i:ℤ))) : off x = j := by
  classical
  have e : ∃ j : ℕ, x.1 (-(j:ℤ)-1) ≠ x.1 (-(j:ℤ)) := ⟨j,h⟩
  rw [off,dite_eq_left e,Nat.find_eq_iff]
  exact ⟨h,fun i hi => by simpa using g i hi⟩

include hp hq in
lemma off_spec (x : X p q) : off x < q ∧ x.1 (-(off x:ℤ)-1) ≠ x.1 (-(off x:ℤ)) ∧
    ∀ i : ℕ, i ≤ off x → x.1 (-(i:ℤ)) = x.1 0 := by
  have e : ∃ j : ℕ, j < q ∧ x.1 (-(j:ℤ)-1) ≠ x.1 (-(j:ℤ)) := by
    by_contra g
    push Not at g
    have k (i : ℕ) : i ≤ q → x.1 (-(i:ℤ)) = x.1 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        intro h
        rw [← ih (by omega),← g i (by omega)]
        exact congrArg x.1 (by push_cast; ring)
    have := stretch_le hp hq x.2 (a := -q) (b := 1) (by omega) fun t t1 t2 => by
      obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -t by omega)
      rw [show t = -(i:ℤ) by omega,k i (by omega),k q le_rfl]
    omega
  obtain ⟨j,⟨h1,h2⟩,h3⟩ : ∃ j : ℕ, (j < q ∧ x.1 (-(j:ℤ)-1) ≠ x.1 (-(j:ℤ))) ∧
      ∀ i : ℕ, i < j → x.1 (-(i:ℤ)-1) = x.1 (-(i:ℤ)) := by
    classical
    refine ⟨Nat.find e,Nat.find_spec e,fun i hi => ?_⟩
    have a := Nat.find_min e hi
    have b := (Nat.find_spec e).1
    by_contra g
    exact a ⟨by omega,g⟩
  rw [off_eq h2 h3]
  refine ⟨h1,h2,fun i => ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    rw [← ih (by omega),← h3 i (by omega)]
    exact congrArg x.1 (by push_cast; ring)

include hp hq in
/-- The offset depends on finitely many letters. -/
lemma off_loc {x y : X p q} (h : (rowBas (X p q)).E (q+1) x y) : off x = off y := by
  obtain ⟨h1,h2,h3⟩ := off_spec hp hq y
  have e (i : ℤ) (i1 : -q ≤ i) (i2 : i ≤ 0) : x.1 i = y.1 i :=
    h i (by push_cast; omega) (by push_cast; omega)
  refine off_eq ?_ fun i hi => ?_
  · rw [e _ (by omega) (by omega),e _ (by omega) (by omega)]; exact h2
  · rw [e _ (by omega) (by omega),e _ (by omega) (by omega),h3 i (by omega),← h3 (i+1) (by omega)]
    exact congrArg y.1 (by push_cast; ring)

include hp hq in
/-- One step: the offset grows by one, or a run of length p or q ends. -/
lemma off_step (x : X p q) : (x.1 1 = x.1 0 ∧ off (Sx p q x) = off x+1) ∨
    (x.1 1 ≠ x.1 0 ∧ off (Sx p q x) = 0 ∧ (off x+1 = p ∨ off x+1 = q)) := by
  obtain ⟨h1,h2,h3⟩ := off_spec hp hq x
  have S (t : ℤ) : (Sx p q x).1 t = x.1 (t+1) := rfl
  by_cases g : x.1 1 = x.1 0
  · refine .inl ⟨g,off_eq ?_ fun i hi => ?_⟩
    · rw [S,S,show -((off x+1 : ℕ):ℤ)-1+1 = -(off x:ℤ)-1 by push_cast; ring,
        show -((off x+1 : ℕ):ℤ)+1 = -(off x:ℤ) by push_cast; ring]
      exact h2
    · rw [S,S,show -(i:ℤ)-1+1 = -(i:ℤ) by ring,h3 i (by omega)]
      rcases i with _ | i
      · simpa using g.symm
      · rw [show -((i+1 : ℕ):ℤ)+1 = -(i:ℤ) by push_cast; ring,h3 i (by omega)]
  · refine .inr ⟨g,off_eq ?_ fun i hi => by omega,?_⟩
    · rw [S,S]; simpa using Ne.symm g
    · have r := full_run hp hq x.2 (a := -(off x:ℤ)) (b := 1) (by omega) (fun t t1 t2 => by
        obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -t by omega)
        rw [show t = -(i:ℤ) by omega,h3 i (by omega),h3 _ le_rfl]) h2
        (by rw [h3 _ le_rfl]; exact g)
      omega

/-! ### Proposition 2 -/

/-- The labels of Proposition 2: +1 for the letter p and -1 for the letter q. -/
def lab2 (p q : ℕ) (v : Wd p q (0+1)) : Equiv.Perm (ZMod (q-p)) :=
  Equiv.addRight (if v.1 0 then -1 else 1)

/-- The phase c(x). -/
noncomputable def cph (x : X p q) : ZMod (q-p) := if x.1 0 then p-off x else off x

include hp hq in
lemma cph_step (x : X p q) : cph (Sx p q x) = cph x+if x.1 0 then -1 else 1 := by
  have S : (Sx p q x).1 0 = x.1 1 := rfl
  have pq : ((q : ℕ) : ZMod (q-p)) = p := by
    have : ((p+(q-p) : ℕ) : ZMod (q-p)) = p := by rw [Nat.cast_add,ZMod.natCast_self,add_zero]
    rwa [show p+(q-p) = q by omega] at this
  rw [cph,cph,S]
  rcases off_step hp hq x with ⟨a,b⟩ | ⟨a,b,c⟩
  · rw [a,b]
    cases x.1 0
    · simp
    · simp; ring
  · have c : (off x : ZMod (q-p))+1 = p := by
      rcases c with c | c
      · have e := congrArg (Nat.cast (R := ZMod (q-p))) c
        rwa [Nat.cast_add,Nat.cast_one] at e
      · have e := congrArg (Nat.cast (R := ZMod (q-p))) c
        rwa [Nat.cast_add,Nat.cast_one,pq] at e
    rw [b]
    have a : x.1 1 = !x.1 0 := by revert a; cases x.1 1 <;> cases x.1 0 <;> simp
    rw [a]
    cases x.1 0
    · simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
      rw [c]; simp
    · simp only [Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
      rw [← c]; simp

/-- The invariant i-c(x). -/
noncomputable def Jp (z : X p q × ZMod (q-p)) : ZMod (q-p) := z.2-cph z.1

include hp hq in
lemma Jp_inv (z : X p q × ZMod (q-p)) : Jp (Tp (lab2 p q) z) = Jp z := by
  have : (Tp (lab2 p q) z).2 = z.2+if z.1.1 0 then -1 else 1 := by
    simp only [Tp_apply,lab2,win,Equiv.coe_addRight]
    rfl
  rw [Jp,Jp,this,Tp_apply]
  dsimp only
  rw [cph_step hp hq]
  ring

include hp hq in
lemma Jp_loc {z w : X p q × ZMod (q-p)} (h : (BX p q (ZMod (q-p))).E (q+1) z w) : Jp z = Jp w := by
  have a := off_loc hp hq h.1
  have b := h.1 0 (by omega) (by push_cast; omega)
  rw [Jp,Jp,cph,cph,a,b,h.2]

include hp hq in
/-- Chain recurrence of covers holds for all p < q. -/
theorem recurrent {n : ℕ} {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
    (φ : Wd p q (n+1) → Equiv.Perm I) (M : MetricSpace (X p q × I))
    (hM : M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd)
    (z : X p q × I) : ∀ ε > 0, ∃ k, Ch (near M ε) (Tp φ) k z z := by
  intro ε e0
  have := X_compact hp hq
  obtain ⟨N,hN⟩ := (bridge (BX p q I) M hM).1 ε e0
  have h : max N n+n ≤ max N n+max N n := by omega
  obtain ⟨k,d⟩ := Gam_rec hp hq φ _ _ h (eN (max N n) z)
  rw [eN_o] at d
  exact ⟨k+1,((star φ h k z z).2 d).mono fun a b g =>
    hN _ _ ((BX p q I).anti _ _ _ _ (le_max_left _ _) g)⟩

include hp in
/-- **Proposition 2.** For q ≥ p+2 and d = q-p the graph Γ_φ has one component, every point is chain
recurrent, but there are d points no two of which are joined by ε-chains, for a suitable ε. -/
theorem prop2 (hq : p+2 ≤ q) (M : MetricSpace (X p q × ZMod (q-p)))
    (hM : M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd) :
    (∀ v w, (Gp (lab2 p q)).Weak v w) ∧
    (∀ z, ∀ ε > 0, ∃ k, Ch (near M ε) (Tp (lab2 p q)) k z z) ∧
    ∃ c : ZMod (q-p) → X p q × ZMod (q-p), ∃ ε > 0, ∀ a b, a ≠ b →
      ¬ ∃ k, Ch (near M ε) (Tp (lab2 p q)) k (c a) (c b) := by
  have hq' : p < q := by omega
  have ne : NeZero (q-p) := ⟨by omega⟩
  have := X_compact hp hq'
  refine ⟨?_,recurrent hp hq' _ M hM,?_⟩
  · obtain ⟨x,hx,h0⟩ := X_at hp hq' false 0
    have ss (v w : Wd p q 0) : v = w := Subtype.ext (funext fun i => i.elim0)
    have step (v : Wd p q 0) (i : ZMod (q-p)) : (Gp (lab2 p q)).Weak (v,i) (v,i+1) := by
      obtain ⟨e,h1,h2⟩ := vt_step (lab2 p q) (⟨x,hx⟩,i)
      have := Gr.Weak.edge (Gp (lab2 p q)) e
      rw [h1,h2] at this
      convert this using 1
      · exact Prod.ext (ss _ _) rfl
      · refine Prod.ext (ss _ _) ?_
        simp [vt,Tp_apply,lab2,win,h0]
    have steps (v : Wd p q 0) (i : ZMod (q-p)) (n : ℕ) :
        (Gp (lab2 p q)).Weak (v,i) (v,i+n) := by
      induction n with
      | zero => simpa using Gr.Weak.refl _
      | succ n ih =>
        have := ih.trans (step v _)
        rwa [add_assoc,← Nat.cast_succ] at this
    rintro ⟨v,i⟩ ⟨w,j⟩
    obtain rfl := ss v w
    have := steps v i (j-i).val
    rwa [ZMod.natCast_zmod_val,add_sub_cancel] at this
  · obtain ⟨ε,e0,he⟩ := (bridge (BX p q (ZMod (q-p))) M hM).2 (q+1)
    obtain ⟨x⟩ := X_nonempty hp hq'
    refine ⟨fun a => (x,a+cph x),ε,e0,fun a b ab => ?_⟩
    rintro ⟨k,-,s,h0,h1,h2⟩
    have run (i : ℕ) : i ≤ k → Jp (s i) = a := by
      induction i with
      | zero => intro _; rw [h0]; simp [Jp]
      | succ i ih =>
        intro h
        rw [← Jp_loc hp hq' (he _ _ (h2 i (by omega))),Jp_inv hp hq',ih (by omega)]
    have := run k le_rfl
    rw [h1] at this
    simp only [Jp,add_sub_cancel_right] at this
    exact ab this.symm

/-! ### Two odd run lengths -/

/-- The letter at 0, changed if the offset is odd. -/
noncomputable def sgn (x : X p q) : Bool := x.1 0 ^^ (off x).bodd

include hp hq in
lemma sgn_step (op : p.bodd = true) (oq : q.bodd = true) (x : X p q) :
    sgn (Sx p q x) = !sgn x := by
  have S : (Sx p q x).1 0 = x.1 1 := rfl
  rw [sgn,sgn,S]
  rcases off_step hp hq x with ⟨a,b⟩ | ⟨a,b,c⟩
  · rw [a,b,Nat.bodd_succ]; cases x.1 0 <;> cases (off x).bodd <;> rfl
  · have : (off x).bodd = false := by
      have : (off x+1).bodd = true := by rcases c with c | c <;> rw [c] <;> assumption
      rw [Nat.bodd_succ] at this
      simpa using this
    rw [b,this]
    revert a; cases x.1 1 <;> cases x.1 0 <;> simp

include hp hq in
/-- **Section 7**: if p and q are odd, for example for X_{1,3}, then the shift has a factor of
order 2, and (i) fails. -/
theorem odd_fails (op : p.bodd = true) (oq : q.bodd = true) :
    (∃ c : X p q → ZMod 2, Continuous c ∧ ∀ x, c (Sx p q x) = c x+1) ∧ ¬ NoClopen (Sx p q) := by
  have lc : Continuous (sgn : X p q → Bool) :=
    (rowBas (X p q)).cont (N := q+1) fun x y e => by
      rw [sgn,sgn,off_loc hp hq e,e 0 (by omega) (by push_cast; omega)]
  constructor
  · refine ⟨fun x => if sgn x then 1 else 0,
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ZMod 2) else 0)).comp lc,
      fun x => ?_⟩
    dsimp only
    rw [sgn_step hp hq op oq]
    cases sgn x <;> decide
  · intro h
    have g := h 2 (by omega) {x | sgn x = true} ((isClopen_discrete {true}).preimage lc) (by
      ext x
      change sgn (Sx p q (Sx p q x)) = true ↔ sgn x = true
      rw [sgn_step hp hq op oq,sgn_step hp hq op oq,Bool.not_not])
    obtain ⟨x⟩ := X_nonempty hp hq
    have st := sgn_step hp hq op oq x
    rcases g with g | g
    · have a : x ∉ {x : X p q | sgn x = true} := by rw [g]; exact id
      have b : Sx p q x ∉ {x : X p q | sgn x = true} := by rw [g]; exact id
      rw [mem_ofPred_eq] at a b
      rw [st] at b
      revert a b; cases sgn x <;> simp
    · have a : x ∈ {x : X p q | sgn x = true} := by rw [g]; trivial
      have b : Sx p q x ∈ {x : X p q | sgn x = true} := by rw [g]; trivial
      rw [mem_ofPred_eq] at a b
      rw [st,a] at b
      exact absurd b (by decide)

end
end Kol.Fc
#print axioms Kol.Fc.chain_mixing
#print axioms Kol.Fc.no_clopen
#print axioms Kol.Fc.prop2
#print axioms Kol.Fc.odd_fails
