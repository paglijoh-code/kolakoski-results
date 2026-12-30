import PasWord
import BcRem

/-!
# density/passage-complete, §§1–3: the machine, the passage test, Theorem 1(a) and (b)

Public note `results/density/passage-complete/NOTE.md`. A state is the list of the initial letters
of the levels, top level first. `Oa.Ex a b x s` is the bottom row over the input x, and
`Oa.sh a b x s` is the state after x.

* `DD r x s`, `LL r x s`: Σ_{j≤r} D(X_j) and Σ_{j≤r} |X_j|, the sums over the lowest r levels.
* `cost r g β x s`: the cost c_β, where the sign σ is `eps g`.
* `Live`, `Closes`: live words, and the passage test. `Adm r g`: the β for which the cost is
  bounded above over all smooth words, for r levels. `bt r g`: β_{r,σ}. `bs`: β*.
* `theorem_one_a`, `theorem_one_b`: **Theorem 1(a), (b)**.
* `bs_inf`, `bs_upper`, `bs_lower`: β* in terms of |D(w)|/|w|.
-/

namespace Kol.Pas
open List Kol.Oa Kol.Bc

/-- The sum of D(X_j) over the lowest r levels. -/
def DD (a b r : ℕ) : List Bool → List Bool → ℤ
  | _,[] => 0
  | x,q::s => (if s.length < r then sc (ex a b q x) else 0)+DD a b r (ex a b q x) s

/-- The sum of |X_j| over the lowest r levels. -/
def LL (a b r : ℕ) : List Bool → List Bool → ℕ
  | _,[] => 0
  | x,q::s => (if s.length < r then (ex a b q x).length else 0)+LL a b r (ex a b q x) s

/-- The cost of the input x from the state s. -/
noncomputable def cost (a b r : ℕ) (g : Bool) (β : ℝ) (x s : List Bool) : ℝ :=
  (eps g*DD a b r x s : ℤ)-β*LL a b r x s

/-- A live word from the state s. -/
def Live (a b r : ℕ) (g : Bool) (β : ℝ) (s x : List Bool) : Prop :=
  Sm a b x ∧ ∀ p, p <+: x → p ≠ [] → 0 < cost a b r g β p s

/-- The passage test with d levels and r counted rows closes at β. -/
def Closes (a b d r : ℕ) (g : Bool) (β : ℝ) : Prop :=
  ∀ s : List Bool, s.length = d → {x | Live a b r g β s x}.Finite

/-- The β for which the cost of r levels is bounded above over all smooth words. -/
def Adm (a b r : ℕ) (g : Bool) : Set ℝ :=
  {β | ∃ C : ℝ, ∀ s : List Bool, s.length = r → ∀ x, Sm a b x → cost a b r g β x s ≤ C}

/-- The constant β_{r,σ}. -/
noncomputable def bt (a b r : ℕ) (g : Bool) : ℝ := sInf (Adm a b r g)

/-- The constant β*. -/
noncomputable def bs (a b : ℕ) : ℝ := bt a b 1 true

variable {a b r d : ℕ} {g : Bool} {β : ℝ}

lemma DD_app (x y s : List Bool) : DD a b r (x++y) s = DD a b r x s+DD a b r y (sh a b x s) := by
  induction s generalizing x y with
  | nil => rfl
  | cons q s ih =>
    simp only [DD,sh,ex_app,ih,sh_length,sc_append]
    split_ifs <;> ring

lemma LL_app (x y s : List Bool) : LL a b r (x++y) s = LL a b r x s+LL a b r y (sh a b x s) := by
  induction s generalizing x y with
  | nil => rfl
  | cons q s ih =>
    simp only [LL,sh,ex_app,ih,sh_length,length_append]
    split_ifs <;> ring

lemma cost_app (x y s : List Bool) :
    cost a b r g β (x++y) s = cost a b r g β x s+cost a b r g β y (sh a b x s) := by
  unfold cost; rw [DD_app,LL_app]; push_cast; ring

lemma DD_nil (s : List Bool) : DD a b r [] s = 0 := by
  induction s with
  | nil => rfl
  | cons q s ih => simp [DD,ex,wr,sc,ih]
lemma LL_nil (s : List Bool) : LL a b r [] s = 0 := by
  induction s with
  | nil => rfl
  | cons q s ih => simp [LL,ex,wr,ih]
lemma cost_nil (s : List Bool) : cost a b r g β [] s = 0 := by simp [cost,DD_nil,LL_nil]

/-- The levels above the counted ones only prepare the input. -/
lemma DD_top (u : List Bool) : ∀ (x v : List Bool), r ≤ v.length →
    DD a b r x (u++v) = DD a b r (Ex a b x u) v := by
  induction u with
  | nil => exact fun _ _ _ => rfl
  | cons q u ih =>
    intro x v h
    rw [cons_append,DD,ite_eq_right (by simp; omega),zero_add,ih _ _ h]; rfl
lemma LL_top (u : List Bool) : ∀ (x v : List Bool), r ≤ v.length →
    LL a b r x (u++v) = LL a b r (Ex a b x u) v := by
  induction u with
  | nil => exact fun _ _ _ => rfl
  | cons q u ih =>
    intro x v h
    rw [cons_append,LL,ite_eq_right (by simp; omega),zero_add,ih _ _ h]; rfl
lemma cost_top (x u v : List Bool) (h : r ≤ v.length) :
    cost a b r g β x (u++v) = cost a b r g β (Ex a b x u) v := by
  unfold cost; rw [DD_top _ _ _ h,LL_top _ _ _ h]

lemma ex_len (ha : 1 ≤ a) (hb : a < b) (q : Bool) (x : List Bool) :
    x.length ≤ (ex a b q x).length ∧ (ex a b q x).length ≤ b*x.length := by
  rw [length_ex]; exact ⟨len_su ha hb x,(su_le hb x).2⟩

/-- Each counted row is at least as long as the input. -/
lemma LL_ge (ha : 1 ≤ a) (hb : a < b) (s : List Bool) : ∀ x : List Bool,
    min r s.length*x.length ≤ LL a b r x s := by
  induction s with
  | nil => simp
  | cons q s ih =>
    intro x
    have h := ih (ex a b q x)
    have l := (ex_len ha hb q x).1
    have m := Nat.mul_le_mul_left (min r s.length) l
    rw [LL]
    split_ifs with c
    · rw [show min r (q::s).length = min r s.length+1 by simp; omega,add_mul,one_mul]; omega
    · rw [show min r (q::s).length = min r s.length by simp; omega]; omega

lemma LL_ge' (ha : 1 ≤ a) (hb : a < b) {s : List Bool} (h : r ≤ s.length) (x : List Bool) :
    r*x.length ≤ LL a b r x s := by
  have := LL_ge (r := r) ha hb s x; rwa [min_eq_left h] at this

/-- S_n = 1 + b + … + b^(n−1). -/
def Sg (b n : ℕ) : ℕ := ∑ i ∈ Finset.range n, b^i

lemma Sg_succ (b n : ℕ) : Sg b (n+1) = 1+b*Sg b n := by
  unfold Sg; rw [Finset.sum_range_succ',Finset.mul_sum,pow_zero,add_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ => by ring

lemma LL_le (ha : 1 ≤ a) (hb : a < b) (s : List Bool) : ∀ x : List Bool,
    LL a b r x s ≤ b*Sg b s.length*x.length := by
  induction s with
  | nil => intro x; simp [LL]
  | cons q s ih =>
    intro x
    have h := ih (ex a b q x)
    have l := (ex_len ha hb q x).2
    have m := Nat.mul_le_mul_left (b*Sg b s.length) l
    have e : b*Sg b (q::s).length*x.length = b*x.length+b*Sg b s.length*(b*x.length) := by
      rw [length_cons,Sg_succ]; ring
    rw [LL,e]
    split_ifs <;> omega

lemma sc_le (w : List Bool) : |sc w| ≤ w.length := by
  induction w with
  | nil => simp [sc]
  | cons x w ih =>
    rw [sc,length_cons]
    refine (abs_add_le _ _).trans ?_
    have : |eps x| = 1 := by cases x <;> rfl
    rw [this]; push_cast; linarith

lemma DD_le (s : List Bool) : ∀ x : List Bool, |DD a b r x s| ≤ LL a b r x s := by
  induction s with
  | nil => intro x; simp [DD,LL]
  | cons q s ih =>
    intro x
    have h := ih (ex a b q x)
    have l := sc_le (ex a b q x)
    rw [DD,LL]
    refine (abs_add_le _ _).trans ?_
    split_ifs
    · push_cast; linarith
    · simpa using h

lemma eps_abs (x : ℤ) : |eps g*x| = |x| := by
  rw [abs_mul,show |eps g| = 1 by cases g <;> rfl,one_mul]

/-- The cost of a short word is small. -/
lemma cost_abs (ha : 1 ≤ a) (hb : a < b) (x s : List Bool) :
    |cost a b r g β x s| ≤ (1+|β|)*(b*Sg b s.length*x.length : ℕ) := by
  have h1 : |((eps g*DD a b r x s : ℤ) : ℝ)| ≤ LL a b r x s := by
    have := DD_le (a := a) (b := b) (r := r) s x
    rw [← eps_abs (g := g)] at this
    exact_mod_cast this
  have h2 : (LL a b r x s : ℝ) ≤ (b*Sg b s.length*x.length : ℕ) := by
    exact_mod_cast LL_le (r := r) ha hb s x
  unfold cost
  refine (abs_sub _ _).trans ?_
  rw [abs_mul β,Nat.abs_cast]
  have := abs_nonneg β
  nlinarith

lemma sc_flip (q : Bool) (x : List Bool) : sc (ex a b (!q) x) = -sc (ex a b q x) := by
  unfold ex; rw [sc_wr,sc_wr,eps_not]; ring

/-- The initial letters can be chosen such that no counted row has a negative share in the cost. -/
lemma choose (n : ℕ) : ∀ x : List Bool, ∃ s : List Bool, s.length = n ∧
    0 ≤ eps g*DD a b r x s := by
  induction n with
  | zero => exact fun x => ⟨[],rfl,by simp [DD]⟩
  | succ n ih =>
    intro x
    obtain ⟨q,hq⟩ : ∃ q, 0 ≤ eps g*sc (ex a b q x) := by
      by_cases h : 0 ≤ eps g*sc (ex a b true x)
      · exact ⟨_,h⟩
      · exact ⟨!true,by rw [sc_flip]; linarith⟩
    obtain ⟨s,hs,h⟩ := ih (ex a b q x)
    refine ⟨q::s,by simp [hs],?_⟩
    rw [DD,mul_add]
    split_ifs
    · linarith
    · simpa using h

/-- There are smooth words of every length. -/
lemma sm_long (ha : 1 ≤ a) (hb : a < b) (n : ℕ) : ∃ w, Sm a b w ∧ w.length = n := by
  have h : n ≤ (nd a b (replicate n true)).length := by
    change n ≤ ln a b _
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [replicate_succ,ln_cons]
      have := len_su ha hb (rn a b (replicate n true))
      rw [← ln_eq] at this; omega
  exact ⟨_,sm_infix hb (smooth_nd ha hb (replicate n true)) (take_prefix n _).isInfix,
    by rw [length_take,min_eq_left h]⟩

lemma adm_nn (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : β ∈ Adm a b r g) : 0 ≤ β := by
  by_contra c
  push Not at c
  obtain ⟨C,hC⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(-β))
  obtain ⟨x,hx,l⟩ := sm_long ha hb n
  obtain ⟨s,hs,h⟩ := choose (a := a) (b := b) (r := r) (g := g) r x
  have h1 := hC s hs x hx
  have h2 : (n : ℝ) ≤ LL a b r x s := by
    have := LL_ge' ha hb hs.ge x
    rw [l] at this
    exact_mod_cast (Nat.le_mul_of_pos_left n hr).trans this
  have h3 : (0 : ℝ) ≤ (eps g*DD a b r x s : ℤ) := by exact_mod_cast h
  rw [div_lt_iff₀ (by linarith)] at hn
  unfold cost at h1
  nlinarith

lemma adm_mono {β' : ℝ} (h : β ∈ Adm a b r g) (hh : β ≤ β') : β' ∈ Adm a b r g := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun s hs x hx => le_trans ?_ (hC s hs x hx)⟩
  unfold cost
  have := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (LL a b r x s))
  linarith

lemma adm_one : (1 : ℝ) ∈ Adm a b r g := by
  refine ⟨0,fun s _ x _ => ?_⟩
  have := DD_le (a := a) (b := b) (r := r) s x
  rw [← eps_abs (g := g)] at this
  have h : ((eps g*DD a b r x s : ℤ) : ℝ) ≤ LL a b r x s := by exact_mod_cast (le_abs_self _).trans this
  unfold cost; linarith

lemma adm_bdd (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) : BddBelow (Adm a b r g) :=
  ⟨0,fun _ h => adm_nn ha hb hr h⟩

lemma adm_of_gt (h : bt a b r g < β) : β ∈ Adm a b r g := by
  obtain ⟨c,h1,h2⟩ := exists_lt_of_csInf_lt ⟨1,adm_one⟩ h
  exact adm_mono h1 h2.le

lemma bt_le (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : β ∈ Adm a b r g) : bt a b r g ≤ β :=
  csInf_le (adm_bdd ha hb hr) h

lemma bt_nn (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) : 0 ≤ bt a b r g :=
  le_csInf ⟨1,adm_one⟩ fun _ h => adm_nn ha hb hr h

lemma cost_one (q : Bool) (x : List Bool) : cost a b 1 g β x [q] =
    (eps g*sc (ex a b q x) : ℤ)-β*(ex a b q x).length := by simp [cost,DD,LL]

/-- One row, in terms of all smooth words. -/
lemma adm_iff (ha : 1 ≤ a) (hb : a < b) : β ∈ Adm a b 1 g ↔
    ∃ C : ℝ, ∀ w, Sm a b w → |(sc w : ℝ)| ≤ β*w.length+C := by
  constructor
  · intro h
    have β0 := adm_nn ha hb le_rfl h
    obtain ⟨C,hC⟩ := h
    refine ⟨C+2*b,fun w hw => ?_⟩
    obtain ⟨q,x,p,t,hx,rfl,hp,ht⟩ := peel_one hb hw
    have k (q) : ((eps g*sc (ex a b q x) : ℤ) : ℝ)-β*(ex a b q x).length ≤ C := by
      rw [← cost_one]; exact hC [q] rfl x hx
    have k1 := k q
    have k2 := k (!q)
    rw [sc_flip,length_ex,← length_ex q] at k2
    have m : |(sc (ex a b q x) : ℝ)| ≤ β*(ex a b q x).length+C := by
      push_cast at k1 k2
      rw [abs_le]
      cases g <;> simp only [eps] at k1 k2 <;> norm_num at k1 k2 <;> constructor <;> linarith
    have p1 : |(sc p : ℝ)| ≤ b := by exact_mod_cast (sc_le p).trans (by exact_mod_cast hp)
    have t1 : |(sc t : ℝ)| ≤ b := by exact_mod_cast (sc_le t).trans (by exact_mod_cast ht)
    rw [sc_append,sc_append,length_append,length_append]
    push_cast
    have n1 := mul_nonneg β0 (Nat.cast_nonneg (α := ℝ) p.length)
    have n2 := mul_nonneg β0 (Nat.cast_nonneg (α := ℝ) t.length)
    rw [abs_le] at *
    constructor <;> linarith [m.1,m.2,p1.1,p1.2,t1.1,t1.2]
  · rintro ⟨C,hC⟩
    refine ⟨C,fun s hs x hx => ?_⟩
    obtain ⟨q,rfl⟩ := length_eq_one_iff.1 hs
    rw [cost_one]
    have := hC _ (sm_ex ha hb q hx)
    have h : ((eps g*sc (ex a b q x) : ℤ) : ℝ) ≤ |(sc (ex a b q x) : ℝ)| := by
      exact_mod_cast (le_abs_self _).trans (eps_abs (g := g) _).le
    linarith

/-- The two signs give the same constant for one row. -/
theorem bt_one (ha : 1 ≤ a) (hb : a < b) : bt a b 1 g = bs a b := by
  unfold bs bt; congr 1; ext β; rw [adm_iff ha hb,adm_iff ha hb]

/-- β* is the infimum of all β with |D(w)| ≤ β|w| + C for all smooth words. -/
theorem bs_inf (ha : 1 ≤ a) (hb : a < b) : bs a b =
    sInf {β : ℝ | ∃ C : ℝ, ∀ w, Sm a b w → |(sc w : ℝ)| ≤ β*w.length+C} := by
  unfold bs bt; congr 1; ext β; exact adm_iff ha hb

lemma sm_bound (ha : 1 ≤ a) (hb : a < b) (h : bs a b < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, Sm a b w → |(sc w : ℝ)| ≤ β*w.length+C := by
  obtain ⟨C,hC⟩ := (adm_iff ha hb).1 (adm_of_gt h)
  exact ⟨C,by simpa [sc] using hC [] .nil,hC⟩

/-- β* is the limsup of |D(w)|/|w|: no larger value stays … -/
theorem bs_upper (ha : 1 ≤ a) (hb : a < b) (h : bs a b < β) :
    ∃ N : ℕ, ∀ w, Sm a b w → N ≤ w.length → |(sc w : ℝ)|/w.length < β := by
  obtain ⟨c,h1,h2⟩ := exists_between h
  obtain ⟨C,-,hC⟩ := sm_bound ha hb h1
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(β-c))
  refine ⟨N+1,fun w hw l => ?_⟩
  have l' : (N : ℝ)+1 ≤ w.length := by exact_mod_cast l
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [div_lt_iff₀ (by linarith)]
  rw [div_lt_iff₀ (by linarith)] at hN
  have := hC w hw
  nlinarith

/-- … and every smaller value is exceeded by arbitrarily long smooth words. -/
theorem bs_lower (ha : 1 ≤ a) (hb : a < b) (h : β < bs a b) (N : ℕ) :
    ∃ w, Sm a b w ∧ N ≤ w.length ∧ β < |(sc w : ℝ)|/w.length := by
  by_contra c
  push Not at c
  refine h.not_ge (bt_le ha hb le_rfl ((adm_iff ha hb).2 ⟨(1+|β|)*N,fun w hw => ?_⟩))
  have s : |(sc w : ℝ)| ≤ w.length := by exact_mod_cast sc_le w
  have b1 := neg_abs_le β
  have b2 := abs_nonneg β
  have w0 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rcases le_or_gt N w.length with l | l
  · rcases w0.eq_or_lt with z | z
    · rw [← z] at s ⊢; nlinarith
    · have := c w hw l
      rw [div_le_iff₀ z] at this
      nlinarith
  · have : (w.length : ℝ) ≤ N := by exact_mod_cast l.le
    nlinarith

lemma Sg_pos (hr : 1 ≤ r) : 1 ≤ Sg b r := by
  obtain ⟨r,rfl⟩ : ∃ m, r = m+1 := ⟨r-1,by omega⟩
  rw [Sg_succ]; omega

/-- From r rows to one row, with the factor S_r. -/
lemma adm_down (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : β ∈ Adm a b r g) :
    β*Sg b r ∈ Adm a b 1 true := by
  refine (adm_iff ha hb).2 ?_
  have β0 := adm_nn ha hb hr h
  obtain ⟨C,hC⟩ := h
  refine ⟨C+2*b,fun w hw => ?_⟩
  obtain ⟨q,x,p,t,hx,rfl,hp,ht⟩ := peel_one hb hw
  obtain ⟨r,rfl⟩ : ∃ m, r = m+1 := ⟨r-1,by omega⟩
  obtain ⟨q',hq',lq⟩ : ∃ q', eps g*sc (ex a b q' x) = |sc (ex a b q x)| ∧
      (ex a b q' x).length = (ex a b q x).length := by
    rcases abs_choice (sc (ex a b q x)) with e | e <;> cases g
    · exact ⟨!q,by rw [sc_flip,e]; simp [eps],by rw [length_ex,length_ex]⟩
    · exact ⟨q,by rw [e]; simp [eps],rfl⟩
    · exact ⟨q,by rw [e]; simp [eps],rfl⟩
    · exact ⟨!q,by rw [sc_flip,e]; simp [eps],by rw [length_ex,length_ex]⟩
  obtain ⟨s,hs,h⟩ := choose (a := a) (b := b) (r := r+1) (g := g) r (ex a b q' x)
  have h1 := hC (q'::s) (by simp [hs]) x hx
  have h2 := LL_le (r := r+1) ha hb s (ex a b q' x)
  unfold cost at h1
  rw [DD,LL,ite_eq_left (by omega),ite_eq_left (by omega),mul_add,hq'] at h1
  rw [hs,lq] at h2
  rw [lq] at h1
  have h3 : (LL a b (r+1) (ex a b q' x) s : ℝ) ≤ b*Sg b r*(ex a b q x).length := by exact_mod_cast h2
  have h4 : (0 : ℝ) ≤ (eps g*DD a b (r+1) (ex a b q' x) s : ℤ) := by exact_mod_cast h
  have h5 := mul_le_mul_of_nonneg_left h3 β0
  have p1 : |(sc p : ℝ)| ≤ b := by exact_mod_cast (sc_le p).trans (by exact_mod_cast hp)
  have t1 : |(sc t : ℝ)| ≤ b := by exact_mod_cast (sc_le t).trans (by exact_mod_cast ht)
  have n1 : 0 ≤ β*Sg b (r+1)*p.length := by positivity
  have n2 : 0 ≤ β*Sg b (r+1)*t.length := by positivity
  have m : |(sc (ex a b q x) : ℝ)| ≤ β*Sg b (r+1)*(ex a b q x).length+C := by
    rw [Sg_succ]; push_cast at h1 h4 ⊢; nlinarith
  rw [sc_append,sc_append,length_append,length_append]
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [m.1,m.2,p1.1,p1.2,t1.1,t1.2]

/-- **Theorem 1(a)**. -/
theorem theorem_one_a (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) :
    bs a b/Sg b r ≤ bt a b r g ∧ bt a b r g ≤ bs a b := by
  have S0 : (0 : ℝ) < Sg b r := by exact_mod_cast Sg_pos (b := b) hr
  constructor
  · refine le_csInf ⟨1,adm_one⟩ fun β h => ?_
    rw [div_le_iff₀ S0]
    exact bt_le ha hb le_rfl (adm_down ha hb hr h)
  · refine le_csInf ⟨1,adm_one⟩ fun β h => ?_
    refine bt_le ha hb hr ?_
    obtain ⟨C,hC⟩ := (adm_iff ha hb).1 h
    have C0 : 0 ≤ C := by simpa [sc] using hC [] .nil
    have k (s : List Bool) : ∀ x, Sm a b x → cost a b r g β x s ≤ C*s.length := by
      induction s with
      | nil => intro x _; simp [cost,DD,LL]
      | cons q s ih =>
        intro x hx
        have hx' := sm_ex ha hb q hx
        have h1 := ih _ hx'
        have h2 := hC _ hx'
        have h : ((eps g*sc (ex a b q x) : ℤ) : ℝ) ≤ |(sc (ex a b q x) : ℝ)| := by
          exact_mod_cast (le_abs_self _).trans (eps_abs (g := g) _).le
        unfold cost at h1 ⊢
        rw [DD,LL,length_cons]
        push_cast at h h1 ⊢
        split_ifs
        · linarith
        · simp only [zero_add]; linarith
    exact ⟨C*r,fun s hs x hx => by have := k s x hx; rwa [hs] at this⟩

/-- More levels do not change the condition. -/
lemma adm_levels (ha : 1 ≤ a) (hb : a < b) (h : r ≤ d) : β ∈ Adm a b r g ↔
    ∃ C : ℝ, ∀ s : List Bool, s.length = d → ∀ x, Sm a b x → cost a b r g β x s ≤ C := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun s hs x hx => ?_⟩
    have l : (s.drop (d-r)).length = r := by rw [length_drop,hs]; omega
    rw [← take_append_drop (d-r) s,cost_top _ _ _ l.ge]
    exact hC _ l _ (sm_Ex ha hb _ hx)
  · rintro ⟨C,hC⟩
    obtain ⟨B,hB⟩ := lemma_one_c (a := a) hb (d-r)
    refine ⟨C+2*((1+|β|)*(b*Sg b r*B : ℕ)),fun v hv w hw => ?_⟩
    obtain ⟨x,s,p,t,hx,hs,rfl,hp,ht⟩ := hB w hw
    have sm (y s : List Bool) (hs : s.length = r) (hy : y.length ≤ B) :
        cost a b r g β y s ≤ (1+|β|)*(b*Sg b r*B : ℕ) := by
      refine (le_abs_self _).trans ((cost_abs ha hb y s).trans ?_)
      rw [hs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast Nat.mul_le_mul_left _ hy
    rw [cost_app,cost_app]
    have h1 := sm p v hv hp
    have h2 := sm t (sh a b (Ex a b x s) (sh a b p v)) (by rw [sh_length,sh_length,hv]) ht
    have l : (sh a b p v).length = r := by rw [sh_length,hv]
    have h3 := hC (s++sh a b p v) (by rw [length_append,hs,l]; omega) x hx
    rw [cost_top _ _ _ l.ge] at h3
    linarith

/-- **Theorem 1(b)**: if the test closes at β, then β ≥ β_{r,σ}. This is the passage lemma. -/
theorem adm_of_closes (ha : 1 ≤ a) (hb : a < b) (h : r ≤ d) (c : Closes a b d r g β) :
    β ∈ Adm a b r g := by
  rw [adm_levels ha hb h]
  have fin : (⋃ s ∈ {s : List Bool | s.length = d},(fun x => cost a b r g β x s) ''
      {x | Live a b r g β s x}).Finite :=
    (List.finite_length_eq Bool d).biUnion fun s hs => (c s hs).image _
  obtain ⟨B,hB⟩ := fin.bddAbove
  refine ⟨B,fun s hs x => ?_⟩
  induction n : x.length using Nat.strong_induction_on generalizing s x with
  | _ n ih =>
    intro hx
    by_cases l : Live a b r g β s x
    · exact hB (Set.mem_biUnion (x := s) hs ⟨x,l,rfl⟩)
    · have : ∃ p, p <+: x ∧ p ≠ [] ∧ cost a b r g β p s ≤ 0 := by
        by_contra no; push Not at no; exact l ⟨hx,no⟩
      obtain ⟨p,⟨t,rfl⟩,p0,hp⟩ := this
      have := length_pos_iff.2 p0
      have k := ih t.length (by rw [← n,length_append]; omega) (sh a b p s)
        (by rw [sh_length]; exact hs) t rfl (sm_infix hb hx (suffix_append p t).isInfix)
      rw [cost_app]; linarith

/-- **Theorem 1(b)**: the test closes for every β > β_{r,σ}. -/
theorem closes_of_gt (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d) (c : bt a b r g < β) :
    Closes a b d r g β := by
  obtain ⟨c1,h1,h2⟩ := exists_between c
  obtain ⟨C,hC⟩ := (adm_levels ha hb h).1 (adm_of_gt h1)
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(β-c1))
  intro s hs
  refine (List.finite_length_le Bool N).subset fun x hx => ?_
  rcases eq_or_ne x [] with rfl | x0
  · exact Nat.zero_le _
  have k := hx.2 x (prefix_refl _) x0
  have k1 := hC s hs x hx.1
  have k2 : (x.length : ℝ) ≤ LL a b r x s := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ hr).trans (LL_ge' ha hb (h.trans hs.ge) x)
  rw [div_lt_iff₀ (by linarith)] at hN
  unfold cost at k k1
  by_contra no
  have no' : (N : ℝ) ≤ x.length := by
    have : ¬ x.length ≤ N := no
    exact_mod_cast (not_le.1 this).le
  nlinarith

/-- **Theorem 1(b)**. -/
theorem theorem_one_b (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d) :
    (∀ β > bt a b r g, Closes a b d r g β) ∧ ∀ β < bt a b r g, ¬Closes a b d r g β :=
  ⟨fun _ => closes_of_gt ha hb hr h,fun _ l c => l.not_ge (bt_le ha hb hr (adm_of_closes ha hb h c))⟩

#print axioms theorem_one_a
#print axioms theorem_one_b
#print axioms bs_lower
end Kol.Pas
