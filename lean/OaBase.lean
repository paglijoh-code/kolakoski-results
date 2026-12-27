import KolakoskiCore.DensityBound

/-!
# relatives/odd-alphabet-complexity, §§1–3: smooth words over {a,b}, the tree, the recursion

Public note `results/relatives/odd-alphabet-complexity/NOTE.md`. A letter is a `Bool`:
`true` is b and `false` is a.

* `Dv a b w v`: w is derivable and v is its finite derivative. `Sm a b w`: w is smooth.
  `pn a b n`: the number of smooth words of length n.
* `P a b q w`: the word with run lengths a, w₁, …, w_n, a whose last run has letter q.
* `nd a b s`: the vertex of the tree with the choices s, newest first. `Tr a b`: the tree.
* `recursion`: **Lemma 1**, multiplied by 4 to stay in the integers.
-/

namespace Kol.Oa
open List

/-- The letters. -/
def vl (a b : ℕ) (x : Bool) : ℕ := if x then b else a
/-- What is left of an end run. -/
def cut (a p : ℕ) : List Bool := if p ≤ a then [] else [true]

/-- v is the finite derivative of w. -/
inductive Dv (a b : ℕ) : List Bool → List Bool → Prop
  | nil : Dv a b [] []
  | one {w : List Bool} {p : ℕ} : DB.rl w = [p] → p ≤ b → Dv a b w (cut a p)
  | more {w u : List Bool} {p r : ℕ} : DB.rl w = p::(u.map (vl a b)++[r]) → p ≤ b → r ≤ b →
      Dv a b w (cut a p++u++cut a r)

/-- w can be derived down to the empty word. -/
inductive Sm (a b : ℕ) : List Bool → Prop
  | nil : Sm a b []
  | step {w v : List Bool} : Dv a b w v → Sm a b v → Sm a b w

/-- The number of smooth words of length n. -/
noncomputable def pn (a b n : ℕ) : ℕ := {w : List Bool | w.length = n ∧ Sm a b w}.ncard

/-- The word with the given run lengths whose first letter is q. -/
def wr : Bool → List ℕ → List Bool
  | _,[] => []
  | q,r::l => replicate r q++wr (!q) l

/-- The run lengths a, u, a. -/
def rr (a b : ℕ) (u : List Bool) : List ℕ := a::(u.map (vl a b)++[a])
/-- P read from the right. -/
def Q (a b : ℕ) (q : Bool) (u : List Bool) : List Bool := wr q (rr a b u)
def P (a b : ℕ) (q : Bool) (w : List Bool) : List Bool := (Q a b q w.reverse).reverse

/-- The vertices, and the same words read from the right. -/
def nd (a b : ℕ) : List Bool → List Bool
  | [] => []
  | q::s => P a b q (nd a b s)
def rn (a b : ℕ) : List Bool → List Bool
  | [] => []
  | q::s => Q a b q (rn a b s)
/-- The tree of bispecial words. -/
def Tr (a b : ℕ) : Set (List Bool) := Set.range (nd a b)
/-- The length of a vertex. -/
def ln (a b : ℕ) (s : List Bool) : ℕ := (nd a b s).length

variable {a b : ℕ}

lemma nd_eq (s : List Bool) : nd a b s = (rn a b s).reverse := by
  induction s with
  | nil => rfl
  | cons q s ih => rw [nd,ih,P,reverse_reverse]; rfl
lemma ln_eq (s : List Bool) : ln a b s = (rn a b s).length := by rw [ln,nd_eq,length_reverse]

/-! ### Runs -/

lemma wr_head (q : Bool) : ∀ l : List ℕ, (∀ r ∈ l, 1 ≤ r) → (wr q l).head? ≠ some (!q)
  | [],_ => by simp [wr]
  | 0::_,h => absurd (h 0 (by simp)) (by omega)
  | (r+1)::l,_ => by cases q <;> simp [wr,replicate_succ]

lemma rl_wr (q : Bool) (l : List ℕ) (h : ∀ r ∈ l, 1 ≤ r) : DB.rl (wr q l) = l := by
  induction l generalizing q with
  | nil => rfl
  | cons r l ih =>
    have h' : ∀ r ∈ l, 1 ≤ r := fun r hr => h r (mem_cons_of_mem _ hr)
    have := wr_head (!q) l h'
    rw [Bool.not_not] at this
    rw [wr,DB.rl_rep_append q _ this r (h r mem_cons_self),ih _ h']

lemma vl_pos (ha : 1 ≤ a) (hb : a < b) (x : Bool) : 1 ≤ vl a b x := by cases x <;> simp [vl] <;> omega
lemma vl_inj (h : a < b) : Function.Injective (vl a b) := by
  intro x y e
  cases x <;> cases y <;> simp_all [vl]

lemma rr_pos (ha : 1 ≤ a) (hb : a < b) (u : List Bool) : ∀ r ∈ rr a b u, 1 ≤ r := by
  intro r hr
  simp only [rr,mem_cons,mem_append,mem_map,not_mem_nil,or_false] at hr
  rcases hr with rfl | ⟨x,-,rfl⟩ | rfl
  · exact ha
  · exact vl_pos ha hb x
  · exact ha

/-- Q determines the letter and the word. -/
lemma Q_inj (ha : 1 ≤ a) (hb : a < b) {q q' : Bool} {u u' : List Bool} (h : Q a b q u = Q a b q' u') :
    q = q' ∧ u = u' := by
  have e := congrArg DB.rl h
  rw [Q,Q,rl_wr _ _ (rr_pos ha hb u),rl_wr _ _ (rr_pos ha hb u')] at e
  simp only [rr,cons.injEq,true_and,append_cancel_right_eq] at e
  refine ⟨?_,(vl_inj hb).list_map e⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' ha
  have := congrArg head? h
  simpa [Q,rr,wr,replicate_succ] using this

lemma rn_inj (ha : 1 ≤ a) (hb : a < b) : ∀ s t : List Bool, s.length = t.length → rn a b s = rn a b t → s = t
  | [],[],_,_ => rfl
  | q::s,q'::t,l,h => by
    obtain ⟨rfl,e⟩ := Q_inj ha hb h
    rw [rn_inj ha hb s t (by simpa using l) e]
  | [],_::_,l,_ => by simp at l
  | _::_,[],l,_ => by simp at l

/-- The derivative undoes P. -/
lemma Dv_P (ha : 1 ≤ a) (hb : a < b) (q : Bool) (w : List Bool) : Dv a b (P a b q w) w := by
  have e : DB.rl (P a b q w) = a::(w.map (vl a b)++[a]) := by
    rw [P,DB.rl_reverse,Q,rl_wr _ _ (rr_pos ha hb _)]
    simp [rr]
  have := Dv.more e hb.le hb.le
  simpa [cut] using this

/-- Every vertex is smooth. -/
theorem smooth_nd (ha : 1 ≤ a) (hb : a < b) (s : List Bool) : Sm a b (nd a b s) := by
  induction s with
  | nil => exact .nil
  | cons q s ih => exact .step (Dv_P ha hb q _) ih

/-! ### Lengths and signed sums -/

lemma length_wr (q : Bool) (l : List ℕ) : (wr q l).length = l.sum := by
  induction l generalizing q with
  | nil => rfl
  | cons r l ih => simp [wr,ih]

def su (a b : ℕ) (u : List Bool) : ℕ := (u.map (vl a b)).sum

lemma ln_cons (q : Bool) (s : List Bool) : ln a b (q::s) = 2*a+su a b (rn a b s) := by
  rw [ln_eq,rn,Q,length_wr]; simp [rr,su]; omega

/-- Number of b minus number of a. -/
def sc : List Bool → ℤ
  | [] => 0
  | x::u => eps x+sc u
/-- The alternating sums. -/
def aN : List ℕ → ℤ
  | [] => 0
  | r::l => r-aN l
def al (a b : ℕ) (u : List Bool) : ℤ := aN (u.map (vl a b))

lemma two_su (u : List Bool) : 2*(su a b u : ℤ) = (a+b)*u.length+((b : ℤ)-a)*sc u := by
  induction u with
  | nil => simp [su,sc]
  | cons x u ih =>
    have : (su a b (x::u) : ℤ) = vl a b x+su a b u := by simp [su]
    rw [this,mul_add,ih,length_cons,sc]
    cases x <;> simp [vl,eps] <;> ring

lemma sc_rep (r : ℕ) (q : Bool) (u : List Bool) : sc (replicate r q++u) = r*eps q+sc u := by
  induction r with
  | zero => simp
  | succ r ih => rw [replicate_succ,cons_append,sc,ih]; push_cast; ring

lemma sc_wr (q : Bool) (l : List ℕ) : sc (wr q l) = eps q*aN l := by
  induction l generalizing q with
  | nil => simp [wr,sc,aN]
  | cons r l ih => rw [wr,sc_rep,ih,aN,eps_not]; ring

lemma aN_snoc (l : List ℕ) (r : ℕ) : aN (l++[r]) = aN l+(if l.length.bodd then -(r : ℤ) else r) := by
  induction l with
  | nil => simp [aN]
  | cons x l ih =>
    rw [cons_append,aN,ih,aN,length_cons,Nat.bodd_succ]
    cases l.length.bodd <;> simp <;> ring

/-- **Step 1.** -/
lemma step_one (q : Bool) (u : List Bool) (h : u.length.bodd = false) :
    2*(su a b (Q a b q u) : ℤ) = (a+b)*(Q a b q u).length-((b : ℤ)-a)*eps q*al a b u := by
  rw [two_su,Q,sc_wr,rr,aN,aN_snoc,length_map,h]
  simp only [Bool.false_eq_true,ite_false]
  unfold al; ring

lemma al_rep (r : ℕ) (q : Bool) (u : List Bool) : al a b (replicate r q++u) =
    if r.bodd then vl a b q-al a b u else al a b u := by
  induction r with
  | zero => simp
  | succ r ih =>
    have : al a b (q::(replicate r q++u)) = vl a b q-al a b (replicate r q++u) := rfl
    rw [replicate_succ,cons_append,this,ih,Nat.bodd_succ]
    cases r.bodd <;> simp

/-- **Step 2.** -/
lemma al_wr (l : List ℕ) (h : ∀ r ∈ l, r.bodd = true) : ∀ q, 2*al a b (wr q l) =
    if l.length.bodd then (l.length+1)*(vl a b q : ℤ)-(l.length-1)*vl a b (!q)
    else l.length*((vl a b q : ℤ)-vl a b (!q)) := by
  induction l with
  | nil => intro q; simp [wr,al,aN]
  | cons r l ih =>
    intro q
    rw [wr,al_rep,h r mem_cons_self,ite_eq_left rfl,mul_sub,
      ih (fun r hr => h r (mem_cons_of_mem _ hr)),length_cons,Nat.bodd_succ,Bool.not_not]
    cases l.length.bodd <;> simp <;> ring

lemma bodd_of_odd (ha : Odd a) : a.bodd = true := by
  obtain ⟨k,rfl⟩ := ha; simp [Nat.bodd_two]

lemma rr_odd (ha : Odd a) (hb : Odd b) (u : List Bool) : ∀ r ∈ rr a b u, r.bodd = true := by
  intro r hr
  simp only [rr,mem_cons,mem_append,mem_map,not_mem_nil,or_false] at hr
  rcases hr with rfl | ⟨x,-,rfl⟩ | rfl
  · exact bodd_of_odd ha
  · cases x
    · exact bodd_of_odd ha
    · exact bodd_of_odd hb
  · exact bodd_of_odd ha

lemma sum_bodd (l : List ℕ) (h : ∀ r ∈ l, r.bodd = true) : l.sum.bodd = l.length.bodd := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [sum_cons,Nat.bodd_add,h r mem_cons_self,ih fun r hr => h r (mem_cons_of_mem _ hr),
      length_cons,Nat.bodd_succ]
    simp

/-- All lengths are even. -/
lemma rn_even (ha : Odd a) (hb : Odd b) (s : List Bool) : (rn a b s).length.bodd = false := by
  induction s with
  | nil => simp [rn]
  | cons q s ih =>
    rw [rn,Q,length_wr,sum_bodd _ (rr_odd ha hb _)]
    simp [rr,ih]

/-- **Lemma 1**, times 4. The newest choice x does not matter. -/
theorem recursion (ha : Odd a) (hb : Odd b) (x p q : Bool) (s : List Bool) :
    4*(ln a b (x::p::q::s) : ℤ) = 2*(a+b)*ln a b (p::q::s)+8*a-
      eps p*eps q*((b : ℤ)-a)^2*(ln a b s+2) := by
  have h1 := step_one (a := a) (b := b) p (rn a b (q::s)) (rn_even ha hb _)
  have h2 := al_wr (a := a) (b := b) (rr a b (rn a b s)) (rr_odd ha hb _) q
  have e : (rr a b (rn a b s)).length = (rn a b s).length+2 := by simp [rr]
  rw [e] at h2
  have ev : ((rn a b s).length+2).bodd = false := by simp [rn_even ha hb s]
  rw [ev] at h2
  simp only [Bool.false_eq_true,ite_false] at h2
  change 2*al a b (rn a b (q::s)) = _ at h2
  have d : (vl a b q : ℤ)-vl a b (!q) = ((b : ℤ)-a)*eps q := by cases q <;> simp [vl,eps]
  rw [d] at h2
  rw [ln_cons,ln_eq (p::q::s),ln_eq s]
  change 2*(su a b (rn a b (p::q::s)) : ℤ) = _*((rn a b (p::q::s)).length : ℤ)-_ at h1
  push_cast at h2 ⊢
  linear_combination 2*h1-((b : ℤ)-a)*eps p*h2

/-- The length does not depend on the newest choice. -/
lemma ln_any (x y : Bool) (s : List Bool) : ln a b (x::s) = ln a b (y::s) := by
  rw [ln_cons,ln_cons]

lemma su_le (h : a < b) (u : List Bool) : a*u.length ≤ su a b u ∧ su a b u ≤ b*u.length := by
  induction u with
  | nil => simp [su]
  | cons x u ih =>
    have : su a b (x::u) = vl a b x+su a b u := by simp [su]
    rw [this,length_cons,mul_add,mul_add]
    cases x <;> simp only [vl,ite_true,Bool.false_eq_true,ite_false] <;> constructor <;> omega

/-- One generation multiplies the length by at most b. -/
lemma ln_le (h : a < b) (x : Bool) (s : List Bool) : ln a b (x::s) ≤ 2*a+b*ln a b s ∧
    2*a+a*ln a b s ≤ ln a b (x::s) := by
  have := su_le h (rn a b s)
  rw [ln_cons,ln_eq s]; omega

/-- The second generation. -/
lemma ln_two (p q : Bool) : ln a b [p,q] = 2*a+a*(a+b) := by
  have h1 := step_one (a := a) (b := b) q [] rfl
  rw [ln_cons]
  change _ = _*((rn a b [q]).length : ℤ)-_*al a b [] at h1
  have l1 : ln a b [q] = 2*a := by rw [ln_cons]; simp [rn,su]
  rw [ln_eq] at l1
  rw [l1] at h1
  change 2*(su a b (rn a b [q]) : ℤ) = _ at h1
  have : al a b [] = 0 := rfl
  rw [this] at h1
  push_cast at h1
  have : (su a b (rn a b [q]) : ℤ) = a*(a+b) := by linarith
  have : su a b (rn a b [q]) = a*(a+b) := by exact_mod_cast this
  omega

end Kol.Oa
#print axioms Kol.Oa.recursion
#print axioms Kol.Oa.smooth_nd
#print axioms Kol.Oa.ln_two
