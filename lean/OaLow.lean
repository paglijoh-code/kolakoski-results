import OaBase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalities

/-!
# relatives/odd-alphabet-complexity, §4: many short words in the tree

* `bt k`: the 2^k strings of k choices. `NN a b s`: the length of the vertex s, plus c.
* `Kap a b κ`: every κ_k of the note is at least κ.
* `many`: at least half of the words of generation k+2 have |w| + c ≤ 4·N₂·θ^k (estimate (3)).
* `PI a b n`: the sum of max(0, n − |w| − 1) over the tree. `PI_low`: its lower bound.
-/

namespace Kol.Oa
open List

noncomputable def mm (a b : ℕ) : ℝ := (a+b)/2
noncomputable def cc (a b : ℕ) : ℝ := 2*a/(mm a b-1)
noncomputable def NN (a b : ℕ) (s : List Bool) : ℝ := ln a b s+cc a b
/-- κ_{k+2} for the string s of the first k choices and the choices q, p after it. -/
noncomputable def kp (a b : ℕ) (p q : Bool) (s : List Bool) : ℝ :=
  (((b : ℝ)-a)/2)^2*(ln a b s+2)/(mm a b*NN a b (p::q::s))
def Kap (a b : ℕ) (κ : ℝ) : Prop := ∀ p q s, κ ≤ kp a b p q s
noncomputable def th (a b : ℕ) (κ : ℝ) : ℝ := mm a b*(1+√(1-κ^2))/2

/-- Odd letters a < b. -/
structure Odds (a b : ℕ) : Prop where
  oa : Odd a
  ob : Odd b
  lt : a < b

variable {a b : ℕ} {κ : ℝ}

namespace Odds
variable (h : Odds a b)
include h
lemma one : 1 ≤ a := h.oa.pos
lemma two : a+2 ≤ b := by
  obtain ⟨i,hi⟩ := h.oa
  obtain ⟨j,hj⟩ := h.ob
  have := h.lt; omega
lemma m2 : 2 ≤ mm a b := by
  have : (1 : ℝ) ≤ a := by exact_mod_cast h.one
  have : (a : ℝ)+2 ≤ b := by exact_mod_cast h.two
  unfold mm; linarith
lemma am : (a : ℝ)+1 ≤ mm a b := by
  have : (a : ℝ)+2 ≤ b := by exact_mod_cast h.two
  unfold mm; linarith
lemma a1 : (1 : ℝ) ≤ a := by exact_mod_cast h.one
lemma cpos : 0 < cc a b := by
  have := h.m2; have := h.a1
  unfold cc; exact div_pos (by linarith) (by linarith)
lemma c2 : cc a b ≤ 2 := by
  have := h.am; have := h.m2
  unfold cc; rw [div_le_iff₀ (by linarith)]; linarith
lemma cm : mm a b*cc a b = 2*a+cc a b := by
  have := h.m2
  have : mm a b-1 ≠ 0 := by linarith
  have : cc a b*(mm a b-1) = 2*a := div_mul_cancel₀ _ this
  linarith
lemma Npos (s : List Bool) : 0 < NN a b s := by
  have := h.cpos
  have : (0 : ℝ) ≤ ln a b s := by positivity
  unfold NN; linarith

/-- (2) of the note. -/
lemma prod (x p q : Bool) (s : List Bool) :
    NN a b (x::p::q::s) = mm a b*NN a b (p::q::s)*(1-(eps p*eps q : ℤ)*kp a b p q s) := by
  have r : 4*(ln a b (x::p::q::s) : ℝ) = 2*(a+b)*ln a b (p::q::s)+8*a-
      ((eps p*eps q : ℤ) : ℝ)*((b : ℝ)-a)^2*(ln a b s+2) := by
    exact_mod_cast recursion h.oa h.ob x p q s
  have m0 := h.m2
  have n0 := h.Npos (p::q::s)
  have k : mm a b*NN a b (p::q::s)*kp a b p q s = (((b : ℝ)-a)/2)^2*(ln a b s+2) := by
    unfold kp; rw [mul_div_cancel₀]; exact (mul_pos (by linarith) n0).ne'
  have c := h.cm
  have e : mm a b*NN a b (p::q::s)*(1-((eps p*eps q : ℤ) : ℝ)*kp a b p q s) =
    mm a b*NN a b (p::q::s)-((eps p*eps q : ℤ) : ℝ)*(mm a b*NN a b (p::q::s)*kp a b p q s) := by ring
  rw [e,k]
  unfold NN
  rw [mul_add,c]
  have m : mm a b*ln a b (p::q::s) = (a+b)/2*ln a b (p::q::s) := rfl
  rw [m]
  linear_combination r/4

omit h in
lemma kp_any (p p' q : Bool) (s : List Bool) : kp a b p q s = kp a b p' q s := by
  unfold kp NN; rw [ln_any p p']
omit h in
lemma N_any (p p' : Bool) (s : List Bool) : NN a b (p::s) = NN a b (p'::s) := by
  unfold NN; rw [ln_any p p']

lemma kp_nn (p q : Bool) (s : List Bool) : 0 ≤ kp a b p q s := by
  have := h.m2; have := h.Npos (p::q::s)
  unfold kp; positivity
lemma kp_lt (p q : Bool) (s : List Bool) : kp a b p q s < 1 := by
  have e := h.prod true q q s
  have n := h.Npos (true::q::q::s)
  rw [show eps q*eps q = 1 by cases q <;> rfl,Int.cast_one,one_mul] at e
  rw [e] at n
  have := h.m2; have := h.Npos (q::q::s)
  have := pos_of_mul_pos_right n (by positivity)
  rw [Odds.kp_any p q]; linarith

/-- κ₀ of the note works for every odd alphabet. -/
lemma kap : Kap a b (((b : ℝ)-a)^2/(4*mm a b*(b+1)^2)) := by
  intro p q s
  have l1 := (ln_le h.lt q s).1
  have l2 := (ln_le h.lt p (q::s)).1
  have ab := h.two
  have m0 := h.m2
  have np := h.Npos (p::q::s)
  have k1 : ln a b (q::s)+2 ≤ (b+1)*(ln a b s+2) := by nlinarith
  have k2 : ln a b (p::q::s)+2 ≤ (b+1)*(ln a b (q::s)+2) := by nlinarith
  have k3 : ln a b (p::q::s)+2 ≤ (b+1)*((b+1)*(ln a b s+2)) := k2.trans (Nat.mul_le_mul_left _ k1)
  have k4 : (ln a b (p::q::s) : ℝ)+2 ≤ (b+1)*((b+1)*(ln a b s+2)) := by exact_mod_cast k3
  have c := h.c2
  have k5 : NN a b (p::q::s) ≤ (b+1)^2*(ln a b s+2) := by unfold NN; nlinarith
  unfold kp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ ((b : ℝ)-a)^2*mm a b := by positivity
  have := mul_le_mul_of_nonneg_left k5 this
  linarith

lemma kap_pos : 0 < ((b : ℝ)-a)^2/(4*mm a b*(b+1)^2) := by
  have := h.m2
  have : (a : ℝ) < b := by exact_mod_cast h.lt
  have : 0 < (b : ℝ)-a := by linarith
  positivity

lemma lt_one (k : Kap a b κ) : κ < 1 := (k true true []).trans_lt (h.kp_lt _ _ _)

lemma s_pos (k0 : 0 < κ) (k : Kap a b κ) : 0 < √(1-κ^2) := by
  have := h.lt_one k
  exact Real.sqrt_pos.2 (by nlinarith)
lemma th_one (k0 : 0 < κ) (k : Kap a b κ) : 1 < th a b κ := by
  have := h.s_pos k0 k; have := h.m2
  unfold th; nlinarith
lemma th_lt (k0 : 0 < κ) : th a b κ < mm a b := by
  have : √(1-κ^2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith [pow_pos k0 2]
  have := h.m2
  unfold th; nlinarith

lemma N_two (p q : Bool) : NN a b [p,q] = cc a b*mm a b^2 := by
  have e := ln_two (a := a) (b := b) p q
  have c := h.cm
  have e' : (ln a b [p,q] : ℝ) = 2*a+a*(a+b) := by exact_mod_cast e
  unfold NN
  rw [e',show cc a b*mm a b^2 = mm a b*(mm a b*cc a b) by ring,c,mul_add]
  have : mm a b*(2*a) = (a+b)/2*(2*a) := rfl
  linear_combination -c-this
end Odds

/-- The mean of the two square roots. -/
lemma roots {x : ℝ} (k0 : 0 < κ) (h : κ ≤ x) (x1 : x < 1) :
    √(1+x)+√(1-x) ≤ 2*√((1+√(1-κ^2))/2) := by
  have s1 := Real.sq_sqrt (show 0 ≤ 1+x by linarith)
  have s2 := Real.sq_sqrt (show 0 ≤ 1-x by linarith)
  have s3 : √(1+x)*√(1-x) = √(1-x^2) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  have s4 : √(1-x^2) ≤ √(1-κ^2) := Real.sqrt_le_sqrt (by nlinarith)
  have s5 : 0 ≤ √(1-κ^2) := Real.sqrt_nonneg _
  have s6 := Real.sq_sqrt (show 0 ≤ (1+√(1-κ^2))/2 by linarith)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,s6]
  nlinarith
where
  le_of_sq_le_sq {x y : ℝ} (h : x^2 ≤ y^2) (hy : 0 ≤ y) : x ≤ y := by
    exact (abs_le_of_sq_le_sq' h hy).2

/-! ### Strings of choices -/

/-- The strings of k choices. -/
def bt : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k+1 => (bt k).image (cons true) ∪ (bt k).image (cons false)

lemma mem_bt (k : ℕ) (s : List Bool) : s ∈ bt k ↔ s.length = k := by
  induction k generalizing s with
  | zero => simp [bt]
  | succ k ih =>
    rcases s with _ | ⟨x,s⟩
    · simp [bt]
    · cases x <;> simp [bt,ih]

lemma sum_bt {M : Type*} [AddCommMonoid M] (k : ℕ) (f : List Bool → M) :
    ∑ s ∈ bt (k+1), f s = ∑ s ∈ bt k, (f (true::s)+f (false::s)) := by
  rw [bt,Finset.sum_union,Finset.sum_image,Finset.sum_image,Finset.sum_add_distrib]
  · exact fun _ _ _ _ e => (cons.inj e).2
  · exact fun _ _ _ _ e => (cons.inj e).2
  · rw [Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨u,-,rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v,-,e⟩ := Finset.mem_image.1 h2
    simp at e

lemma card_bt (k : ℕ) : (bt k).card = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.card_eq_sum_ones,sum_bt,Finset.sum_const,ih,smul_eq_mul,pow_succ]

/-- One step of the square roots. -/
lemma Odds.step (h : Odds a b) (k0 : 0 < κ) (k : Kap a b κ) (q : Bool) (s : List Bool) :
    √(NN a b (true::true::q::s))+√(NN a b (false::true::q::s))+
      (√(NN a b (true::false::q::s))+√(NN a b (false::false::q::s))) ≤
    2*√(th a b κ)*(√(NN a b (true::q::s))+√(NN a b (false::q::s))) := by
  have m0 := h.m2
  set X := NN a b (true::q::s) with X0
  have Xp : 0 < X := h.Npos _
  have e1 : NN a b (false::q::s) = X := Odds.N_any _ _ _
  set x := kp a b true q s with x0
  have e2 : kp a b false q s = x := Odds.kp_any _ _ _ _
  have x1 : x < 1 := h.kp_lt _ _ _
  have r := roots k0 (k true q s) x1
  have mX : 0 ≤ mm a b*X := by positivity
  have pt : √(th a b κ*X) = √(mm a b*X)*√((1+√(1-κ^2))/2) := by
    rw [← Real.sqrt_mul mX]; congr 1; unfold th; ring
  have key : √(mm a b*X)*√(1+x)+√(mm a b*X)*√(1-x) ≤ 2*√(th a b κ*X) := by
    rw [pt,← mul_add]
    calc _ ≤ √(mm a b*X)*(2*√((1+√(1-κ^2))/2)) := mul_le_mul_of_nonneg_left r (Real.sqrt_nonneg _)
      _ = _ := by ring
  rw [← Real.sqrt_mul mX,← Real.sqrt_mul mX] at key
  have t0 : 0 ≤ th a b κ := (zero_lt_one.trans (h.th_one k0 k)).le
  rw [Real.sqrt_mul t0] at key
  rw [h.prod,h.prod,h.prod,h.prod,e1,e2,← X0,← x0]
  have o : (1 : ℝ)-((-1 : ℤ) : ℝ)*x = 1+x := by push_cast; ring
  have o' : (1 : ℝ)-((1 : ℤ) : ℝ)*x = 1-x := by push_cast; ring
  cases q
  · rw [show eps true*eps false = -1 from rfl,show eps false*eps false = 1 from rfl,o,o']; linarith
  · rw [show eps true*eps true = 1 from rfl,show eps false*eps true = -1 from rfl,o,o']; linarith

lemma Odds.sum_le (h : Odds a b) (k0 : 0 < κ) (k : Kap a b κ) (j : ℕ) :
    ∑ s ∈ bt (j+2), √(NN a b s) ≤ 4*√(cc a b*mm a b^2)*(2*√(th a b κ))^j := by
  induction j with
  | zero =>
    rw [sum_bt,sum_bt]
    simp only [bt,Finset.sum_singleton,h.N_two]
    linarith
  | succ j ih =>
    have : ∑ s ∈ bt (j+1+2), √(NN a b s) ≤ 2*√(th a b κ)*∑ s ∈ bt (j+2), √(NN a b s) := by
      rw [sum_bt,sum_bt,sum_bt (j+1),sum_bt,sum_bt,Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have a1 := h.step k0 k true s
      have a2 := h.step k0 k false s
      linarith
    calc _ ≤ _ := this
      _ ≤ 2*√(th a b κ)*(4*√(cc a b*mm a b^2)*(2*√(th a b κ))^j) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- **(3) of the note.** -/
theorem Odds.many (h : Odds a b) (k0 : 0 < κ) (k : Kap a b κ) (j : ℕ) :
    2*2^j ≤ ((bt (j+2)).filter fun s => NN a b s ≤ 4*(cc a b*mm a b^2)*th a b κ^j).card := by
  set Y := cc a b*mm a b^2 with Y0
  have Yp : 0 < Y := by have := h.cpos; have := h.m2; positivity
  have tp : 0 < th a b κ := zero_lt_one.trans (h.th_one k0 k)
  set Z := 2*√Y*√(th a b κ)^j with Z0
  have Zp : 0 < Z := by have := Real.sqrt_pos.2 Yp; have := Real.sqrt_pos.2 tp; positivity
  have Z2 : Z^2 = 4*Y*th a b κ^j := by
    rw [Z0,mul_pow,mul_pow,Real.sq_sqrt Yp.le,← pow_mul,mul_comm j,pow_mul,Real.sq_sqrt tp.le]; ring
  have tot := h.sum_le k0 k j
  rw [← Y0,show 4*√Y*(2*√(th a b κ))^j = 2*2^j*Z by rw [Z0,mul_pow]; ring] at tot
  set F := (bt (j+2)).filter fun s => NN a b s ≤ 4*Y*th a b κ^j
  set H := (bt (j+2)).filter fun s => ¬NN a b s ≤ 4*Y*th a b κ^j
  have cd : F.card+H.card = 4*2^j := by
    rw [Finset.card_filter_add_card_filter_not,card_bt]; ring
  have hs : H.card*Z ≤ ∑ s ∈ bt (j+2), √(NN a b s) := by
    calc H.card*Z = ∑ s ∈ H, Z := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ s ∈ H, √(NN a b s) := by
        refine Finset.sum_le_sum fun s hs => Real.le_sqrt_of_sq_le ?_
        rw [Z2]; exact (not_le.1 (Finset.mem_filter.1 hs).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Real.sqrt_nonneg _
  have : (H.card : ℝ) ≤ 2*2^j := le_of_mul_le_mul_right (hs.trans tot) Zp
  have : H.card ≤ 2*2^j := by exact_mod_cast this
  omega

/-! ### The sum over the tree -/

/-- Π(n) of the note. -/
noncomputable def PI (a b n : ℕ) : ℕ := ∑ᶠ w ∈ Tr a b, (n-w.length-1)

lemma PI_ge (ha : 1 ≤ a) (hb : a < b) (n k : ℕ) (F : Finset (List Bool)) (hF : F ⊆ bt k) :
    ∑ s ∈ F, (n-ln a b s-1) ≤ PI a b n := by
  classical
  have fin : (Tr a b ∩ Function.support fun w : List Bool => n-w.length-1).Finite := by
    refine (List.finite_length_lt Bool n).subset fun w hw => ?_
    have : n-w.length-1 ≠ 0 := hw.2
    change w.length < n; omega
  rw [PI,← finsum_mem_inter_support,finsum_mem_eq_finite_toFinset_sum _ fin]
  have inj : Set.InjOn (nd a b) F := by
    intro s hs t ht e
    refine rn_inj ha hb s t ?_ (reverse_injective (by rw [← nd_eq,← nd_eq,e]))
    rw [(mem_bt k s).1 (hF hs),(mem_bt k t).1 (hF ht)]
  have : ∑ s ∈ F, (n-ln a b s-1) = ∑ w ∈ F.image (nd a b), (n-w.length-1) := by
    rw [Finset.sum_image inj]; rfl
  rw [this]
  refine Finset.sum_le_sum_of_ne_zero fun w hw h0 => ?_
  obtain ⟨s,-,rfl⟩ := Finset.mem_image.1 hw
  exact fin.mem_toFinset.2 ⟨⟨s,rfl⟩,h0⟩

/-- **Counting.** -/
theorem Odds.PI_low (h : Odds a b) (k0 : 0 < κ) (k : Kap a b κ) {n : ℕ}
    (hn : 8*(cc a b*mm a b^2) ≤ n) :
    ((n : ℝ)/(8*(cc a b*mm a b^2)))^(Real.log 2/Real.log (th a b κ))*(n/2+cc a b-1) ≤ PI a b n := by
  set Y := cc a b*mm a b^2 with Y0
  have cp := h.cpos
  have Yp : 0 < Y := by have := h.m2; positivity
  have t1 := h.th_one k0 k
  set θ := th a b κ
  have lθ : 0 < Real.log θ := Real.log_pos t1
  have x1 : 1 ≤ (n : ℝ)/(8*Y) := by rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨j,j1,j2⟩ := exists_nat_pow_near x1 t1
  have two : (2 : ℝ) = θ^(Real.log 2/Real.log θ) := by
    rw [Real.rpow_def_of_pos (by linarith),mul_div_cancel₀ _ lθ.ne',Real.exp_log two_pos]
  have up : ((n : ℝ)/(8*Y))^(Real.log 2/Real.log θ) ≤ 2*2^j := by
    have l2 := Real.log_pos one_lt_two
    calc _ ≤ (θ^(j+1))^(Real.log 2/Real.log θ) :=
          Real.rpow_le_rpow (by linarith) j2.le (by positivity)
      _ = (θ^(Real.log 2/Real.log θ))^(j+1) := by
          rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith),mul_comm,Real.rpow_mul (by linarith),
            Real.rpow_natCast]
      _ = _ := by rw [← two,pow_succ]; ring
  rw [le_div_iff₀ (by positivity)] at j1
  have mn := h.many k0 k j
  set F := (bt (j+2)).filter fun s => NN a b s ≤ 4*(cc a b*mm a b^2)*th a b κ^j
  have low := PI_ge h.one h.lt n (j+2) F (Finset.filter_subset _ _)
  have each (s) (hs : s ∈ F) : (n : ℝ)/2+cc a b-1 ≤ ((n-ln a b s-1 : ℕ) : ℝ) := by
    have q : NN a b s ≤ 4*Y*θ^j := (Finset.mem_filter.1 hs).2
    have : (n : ℝ) ≤ ((n-ln a b s-1 : ℕ) : ℝ)+ln a b s+1 := by
      have : n ≤ (n-ln a b s-1)+ln a b s+1 := by omega
      exact_mod_cast this
    unfold NN at q
    linarith
  have low' : (F.card : ℝ)*(n/2+cc a b-1) ≤ PI a b n := by
    calc _ = ∑ s ∈ F, ((n : ℝ)/2+cc a b-1) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ s ∈ F, ((n-ln a b s-1 : ℕ) : ℝ) := Finset.sum_le_sum each
      _ ≤ _ := by exact_mod_cast low
  have Y1 : 1 ≤ Y := by
    have m0 := h.m2
    have c := h.cm
    have := h.a1
    rw [Y0,show cc a b*mm a b^2 = mm a b*(mm a b*cc a b) by ring,c]
    nlinarith
  have pos : 0 ≤ (n : ℝ)/2+cc a b-1 := by linarith
  have mn' : (2*2^j : ℝ) ≤ F.card := by exact_mod_cast mn
  exact (mul_le_mul_of_nonneg_right (up.trans mn') pos).trans low'

end Kol.Oa
#print axioms Kol.Oa.Odds.PI_low
