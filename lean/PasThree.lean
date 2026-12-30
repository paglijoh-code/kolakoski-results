import PasK
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# density/passage-complete, Proposition 4: the alphabet {1,3}

Public note `results/density/passage-complete/NOTE.md`. Definitions in `PasCost.lean`.

* `formula_two`: formula (2), exactly.
* `Nn q n`: the length of the row under the input 3 and n levels with alternating initial letters,
  the last of them q. `golden`: |Nn q (n+1) − φ·Nn (!q) n| is bounded, which is (3).
* `bs_three`, `bt_minus`, `bt_plus_two`, `prop_four`: **Proposition 4**.
* `freq_three`, `freq_sharp`: no letter has an upper frequency above √5/(√5+1), and this is sharp
  for long smooth words.
* `sign_matters`: two counted rows and β = 0.33.
-/

namespace Kol.Pas
open List Kol.Oa Kol.Bc Filter Topology

variable {r n₀ : ℕ} {g : Bool} {β : ℝ}

private lemma r1 : 1 ≤ 1 := le_rfl
private lemma r3 : 1 < 3 := by norm_num

/-- The parity of a length, as 0 or 1. -/
def od (n : ℕ) : ℤ := (n%2 : ℕ)

lemma od_le (n : ℕ) : 0 ≤ od n ∧ od n ≤ 1 := by unfold od; omega
lemma od_succ (n : ℕ) : od (n+1) = 1-od n := by unfold od; omega

/-- **Formula (2)**. -/
theorem formula_two (z : List Bool) : ∀ c e : Bool, sc (ex 1 3 c (ex 1 3 e z)) =
    2*eps c*od z.length+eps c*eps e*z.length := by
  induction z with
  | nil => intro c e; simp [ex,wr,sc,od]
  | cons x z ih =>
    intro c e
    have s : ex 1 3 e (x::z) = replicate (vl 1 3 x) e++ex 1 3 (!e) z := by simp [ex,wr]
    have b : (e ^^ [x].length.bodd) = !e := by rw [length_singleton]; cases e <;> rfl
    have b' : (c ^^ (replicate (vl 1 3 x) e).length.bodd) = !c := by
      rw [length_replicate]; cases x <;> cases c <;> rfl
    have t : sc (ex 1 3 c (replicate (vl 1 3 x) e)) = eps c*(2+eps e) := by
      cases x <;> cases c <;> cases e <;> decide
    rw [s,ex_app,sc_append,b',ih,t,length_cons,od_succ,eps_not,eps_not]
    push_cast; ring

lemma len_three (q : Bool) (x : List Bool) : ((ex 1 3 q x).length : ℤ) = 2*x.length+sc x := by
  have := two_su (a := 1) (b := 3) x
  rw [← length_ex q] at this; push_cast at this; linarith

lemma eps_sq (c : Bool) : eps c*eps c = 1 := by cases c <;> rfl
lemma eps_one (c : Bool) : |(eps c : ℝ)| = 1 := by cases c <;> simp [eps]

/-! ### The upper bound -/

lemma bs_half : bs 1 3 ≤ 1/2 := by
  have := bt_le r1 r3 r1 (share (g := true) r1 r3)
  norm_num at this ⊢; exact this

/-- |x| ≤ |E(x)|/t + C for smooth x, if 2 − t > β*. -/
lemma shrink {t : ℝ} (h : bs 1 3 < 2-t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q x, Sm 1 3 x →
    t*x.length ≤ (ex 1 3 q x).length+C := by
  obtain ⟨C,C0,hC⟩ := sm_bound r1 r3 h
  refine ⟨C,C0,fun q x hx => ?_⟩
  have h1 := (abs_le.1 (hC x hx)).1
  have h2 : ((ex 1 3 q x).length : ℝ) = 2*x.length+sc x := by exact_mod_cast len_three q x
  rw [h2]; linarith

lemma sc_two (c e : Bool) (z : List Bool) : |(sc (ex 1 3 c (ex 1 3 e z)) : ℝ)| ≤ z.length+2 := by
  have h : |sc (ex 1 3 c (ex 1 3 e z))| ≤ (z.length : ℤ)+2 := by
    rw [formula_two]
    have := od_le z.length
    have l : (0 : ℤ) ≤ z.length := Nat.cast_nonneg _
    rw [abs_le]
    cases c <;> cases e <;> simp only [eps,ite_true,Bool.false_eq_true,ite_false] <;>
      constructor <;> linarith [this.1,this.2]
  exact_mod_cast h

lemma step_up {t : ℝ} (t0 : 0 < t) (h : bs 1 3 < 2-t) : bs 1 3 ≤ 1/t^2 := by
  obtain ⟨C,C0,hC⟩ := shrink h
  refine bt_le r1 r3 r1 ((adm_levels r1 r3 one_le_two).2 ⟨C/t^2+C/t+2,fun s hs z hz => ?_⟩)
  obtain ⟨e,c,rfl⟩ := length_eq_two.1 hs
  rw [show [e,c] = [e]++[c] from rfl,cost_top (r := 1) z [e] [c] le_rfl,cost_one]
  change _-_*((ex 1 3 c (ex 1 3 e z)).length : ℝ) ≤ _
  have h1 := hC e z hz
  have h2 := hC c _ (sm_ex r1 r3 e hz)
  have h3 := sc_two c e z
  have h4 : ((eps true*sc (ex 1 3 c (ex 1 3 e z)) : ℤ) : ℝ) ≤ z.length+2 := by
    simpa [eps] using (le_abs_self _).trans h3
  have h5 : (z.length : ℝ) ≤ 1/t^2*(ex 1 3 c (ex 1 3 e z)).length+(C/t^2+C/t) := by
    have : t^2*(z.length : ℝ) ≤ (ex 1 3 c (ex 1 3 e z)).length+C+t*C := by nlinarith
    have e1 : 1/t^2*((ex 1 3 c (ex 1 3 e z)).length : ℝ)+(C/t^2+C/t) =
      ((ex 1 3 c (ex 1 3 e z)).length+C+t*C)/t^2 := by field_simp; ring
    rw [e1,le_div_iff₀ (by positivity)]; linarith
  change ((eps true*sc (ex 1 3 c (ex 1 3 e z)) : ℤ) : ℝ)-_ ≤ _
  linarith

lemma five : 2.236 < √5 ∧ √5 < 2.237 ∧ √5*√5 = 5 := by
  refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num),(Real.sqrt_lt' (by norm_num)).2 (by norm_num),
    Real.mul_self_sqrt (by norm_num)⟩

/-- β* ≤ 1/φ². -/
lemma bs_up : bs 1 3 ≤ (3-√5)/2 := by
  obtain ⟨s1,s2,s3⟩ := five
  have h := bs_half
  set b := bs 1 3 with hb
  have key : b ≤ 1/(2-b)^2 := by
    have T : Tendsto (fun t : ℝ => 1/t^2) (𝓝[<] (2-b)) (𝓝 (1/(2-b)^2)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      exact continuousAt_const.div (continuousAt_id.pow 2) (pow_pos (by linarith) 2).ne'
    refine ge_of_tendsto T ?_
    have : ∀ᶠ t in 𝓝[<] (2-b), 0 < t :=
      nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 2-b by linarith))
    filter_upwards [this,self_mem_nhdsWithin] with t t0 ht
    have ht' : t < 2-b := ht
    exact step_up t0 (by rw [← hb]; linarith)
  rw [le_div_iff₀ (by nlinarith)] at key
  by_contra no
  push Not at no
  have f : 0 < (1-b)*((b-(3-√5)/2)*((3+√5)/2-b)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  nlinarith

/-! ### Alternating initial letters -/

/-- n levels with alternating initial letters, the last of them q. -/
def Tq : Bool → ℕ → List Bool
  | _,0 => []
  | q,n+1 => Tq (!q) n++[q]

/-- The row under the input 3 and these levels, and its length. -/
def Rw (q : Bool) (n : ℕ) : List Bool := Ex 1 3 [true] (Tq q n)
def Nn (q : Bool) (n : ℕ) : ℕ := (Rw q n).length

lemma Tq_length (q : Bool) (n : ℕ) : (Tq q n).length = n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [Tq,length_append,ih]; rfl

lemma Rw_succ (q : Bool) (n : ℕ) : Rw q (n+1) = ex 1 3 q (Rw (!q) n) := by
  rw [Rw,Tq,Ex_snoc]; rfl

lemma three_sm : Sm 1 3 [true] := (sm_one (by norm_num) r1 (p := 1) (by decide)).2 (by norm_num)

lemma Rw_sm (q : Bool) (n : ℕ) : Sm 1 3 (Rw q n) := sm_Ex r1 r3 _ three_sm

lemma odd_ex (q : Bool) (x : List Bool) : od (ex 1 3 q x).length = od x.length := by
  have h := len_three q x
  have k : ∀ x : List Bool, od x.length = (x.length : ℤ)%2 := fun x => by unfold od; omega
  have p : ∀ x : List Bool, ∃ m : ℤ, (x.length : ℤ)+sc x = 2*m := by
    intro x
    induction x with
    | nil => exact ⟨0,rfl⟩
    | cons c x ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨if c then m+1 else m,?_⟩
      cases c <;> simp [sc,eps] <;> linarith
  obtain ⟨m,hm⟩ := p x
  rw [k,k,h]; omega

lemma Nn_od (q : Bool) (n : ℕ) : od (Nn q n) = 1 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => unfold Nn at ih ⊢; rw [Rw_succ,odd_ex,ih]

lemma sc_Rw (q : Bool) (n : ℕ) : sc (Rw q (n+2)) = 2*eps q-Nn q n := by
  have o := Nn_od q n
  rw [Rw_succ,Rw_succ,Bool.not_not,formula_two,eps_not]
  change _*od (Nn q n)+_*(Nn q n : ℤ) = _
  rw [o]; linear_combination -(Nn q n : ℤ)*eps_sq q

lemma Nn_succ (q : Bool) (n : ℕ) : (Nn q (n+1) : ℤ) = 2*Nn (!q) n+sc (Rw (!q) n) := by
  unfold Nn; rw [Rw_succ,len_three]

/-- The Fibonacci relation, up to a bounded error. -/
lemma fib (q : Bool) (n : ℕ) :
    |(Nn q (n+2) : ℤ)-Nn (!q) (n+1)-Nn q n+eps q| ≤ 4 := by
  induction n generalizing q with
  | zero => cases q <;> decide
  | succ n ih =>
    have h := ih (!q)
    have e := Nn_succ q (n+2)
    rw [sc_Rw] at e
    rw [Bool.not_not,eps_not] at h
    rw [eps_not] at e
    rw [show n+1+2 = n+2+1 by ring,e]
    refine le_trans (le_of_eq ?_) h
    congr 1; ring

lemma fib' (q : Bool) (n : ℕ) : |(Nn q (n+2) : ℝ)-Nn (!q) (n+1)-Nn q n| ≤ 5 := by
  have h : |(Nn q (n+2) : ℤ)-Nn (!q) (n+1)-Nn q n| ≤ 5 := by
    have := fib q n
    rw [abs_le] at *
    cases q <;> simp only [eps,ite_true,Bool.false_eq_true,ite_false] at this <;>
      constructor <;> linarith [this.1,this.2]
  exact_mod_cast h

lemma grow (n : ℕ) : ∀ q, n+7 ≤ Nn q (n+3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · intro q; cases q <;> decide
    · intro q; cases q <;> decide
    · intro q
      have h1 := ih (n+1) (by omega) (!q)
      have h2 := ih n (by omega) q
      have f := (abs_le.1 (fib' q (n+3))).1
      have f' : (Nn (!q) (n+1+3) : ℝ)+Nn q (n+3) ≤ Nn q (n+1+1+3)+5 := by
        rw [show n+1+1+3 = n+3+2 by ring,show n+1+3 = n+3+1 by ring]; linarith
      have : Nn (!q) (n+1+3)+Nn q (n+3) ≤ Nn q (n+1+1+3)+5 := by exact_mod_cast f'
      omega

lemma grow' (q : Bool) (n : ℕ) : (n : ℝ) ≤ Nn q n := by
  have : n ≤ Nn q n := by
    rcases n with _ | _ | _ | n
    · exact Nat.zero_le _
    · cases q <;> decide
    · cases q <;> decide
    · have : n+7 ≤ Nn q (n+1+1+1) := grow n q
      omega
  exact_mod_cast this

/-- **(3)**: the ratios of the lengths tend to φ, with a bounded error. -/
theorem golden (q : Bool) (n : ℕ) : |(Nn q (n+1) : ℝ)-(1+√5)/2*Nn (!q) n| ≤ 14 := by
  obtain ⟨s1,s2,s3⟩ := five
  induction n generalizing q with
  | zero =>
    have h : ∀ q, Nn q 0 = 1 ∧ Nn q 1 = 3 := by decide
    rw [(h q).2,(h (!q)).1,abs_le]; push_cast; constructor <;> linarith
  | succ n ih =>
    have h := ih (!q)
    have f := fib' q n
    rw [Bool.not_not] at h
    set H := (Nn (!q) (n+1) : ℝ)-(1+√5)/2*Nn q n with hH
    set F := (Nn q (n+2) : ℝ)-Nn (!q) (n+1)-Nn q n with hF
    have e : (Nn q (n+1+1) : ℝ)-(1+√5)/2*Nn (!q) (n+1) = F-(√5-1)/2*H := by
      rw [hF,hH]; linear_combination (-(Nn q n : ℝ)/4)*s3
    rw [e]
    have a : |(√5-1)/2*H| ≤ 0.6185*14 := by
      rw [abs_mul,abs_of_pos (by linarith)]
      exact mul_le_mul (by linarith) h (abs_nonneg _) (by norm_num)
    refine (abs_sub _ _).trans ?_
    linarith

/-- Two steps. -/
lemma golden_two (q : Bool) (n : ℕ) : |(Nn q (n+2) : ℝ)-(3+√5)/2*Nn q n| ≤ 40 := by
  obtain ⟨s1,s2,s3⟩ := five
  have h1 := abs_le.1 (golden (!q) n)
  have h2 := abs_le.1 (fib' q n)
  rw [Bool.not_not] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

/-! ### The lower bound -/

lemma DD_snoc {a b : ℕ} (q : Bool) (s : List Bool) : ∀ x : List Bool,
    DD a b (r+1) x (s++[q]) = DD a b r x s+sc (Ex a b x (s++[q])) := by
  induction s with
  | nil => intro x; simp [DD,Ex]
  | cons p s ih =>
    intro x
    rw [cons_append,DD,DD,ih,length_append,length_singleton,Ex]
    simp only [Nat.add_lt_add_iff_right]; ring
lemma LL_snoc {a b : ℕ} (q : Bool) (s : List Bool) : ∀ x : List Bool,
    LL a b (r+1) x (s++[q]) = LL a b r x s+(Ex a b x (s++[q])).length := by
  induction s with
  | nil => intro x; simp [LL,Ex]
  | cons p s ih =>
    intro x
    rw [cons_append,LL,LL,ih,length_append,length_singleton,Ex]
    simp only [Nat.add_lt_add_iff_right]; ring

lemma DD_zero {a b : ℕ} (s : List Bool) : ∀ x, DD a b 0 x s = 0 := by
  induction s with
  | nil => exact fun _ => rfl
  | cons q s ih => intro x; simp [DD,ih]
lemma LL_zero {a b : ℕ} (s : List Bool) : ∀ x, LL a b 0 x s = 0 := by
  induction s with
  | nil => exact fun _ => rfl
  | cons q s ih => intro x; simp [LL,ih]

/-- The bound for the costs does not depend on the number of levels. -/
lemma adm_tower {a b : ℕ} (ha : 1 ≤ a) (hb : a < b) (h : β ∈ Adm a b r g) : ∃ C : ℝ,
    ∀ s : List Bool, r ≤ s.length → ∀ x, Sm a b x → cost a b r g β x s ≤ C := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun s hs x hx => ?_⟩
  have l : (s.drop (s.length-r)).length = r := by rw [length_drop]; omega
  rw [← take_append_drop (s.length-r) s,cost_top _ _ _ l.ge]
  exact hC _ l _ (sm_Ex ha hb _ hx)

/-- With alternating initial letters, each row has the share −1/φ². -/
lemma row_cost (q : Bool) (n : ℕ) :
    (3-√5)/2*(Nn q (n+2) : ℝ)-18 ≤ -(sc (Rw q (n+2)) : ℝ) := by
  obtain ⟨s1,s2,s3⟩ := five
  have h := (abs_le.1 (golden_two q n)).2
  have e : (sc (Rw q (n+2)) : ℝ) = 2*eps q-Nn q n := by exact_mod_cast sc_Rw q n
  have o := abs_le.1 (eps_one q).le
  rw [e]
  have m := mul_le_mul_of_nonneg_left h (show 0 ≤ (3-√5)/2 by linarith)
  have z : (3-√5)/2*((3+√5)/2*(Nn q n : ℝ)) = Nn q n := by linear_combination (-(Nn q n : ℝ)/4)*s3
  linarith [o.1,o.2]

lemma low_minus (hr : 1 ≤ r) (h : β ∈ Adm 1 3 r false) : (3-√5)/2 ≤ β := by
  by_contra no
  push Not at no
  obtain ⟨C,hC⟩ := adm_tower r1 r3 h
  set δ := (3-√5)/2-β with hδ
  have δ0 : 0 < δ := by linarith
  have low (r : ℕ) : ∀ (q : Bool) (n : ℕ),
      r*(δ*n-18) ≤ cost 1 3 r false β [true] (Tq q (n+1+r)) := by
    induction r with
    | zero => intro q n; simp [cost,DD_zero,LL_zero]
    | succ r ih =>
      intro q n
      have i := ih (!q) n
      have c := row_cost q (n+r)
      have m := grow' q (n+r+2)
      unfold cost at i ⊢
      rw [show n+1+(r+1) = n+1+r+1 by ring,Tq,DD_snoc,LL_snoc,
        ← show Tq q (n+1+r+1) = Tq (!q) (n+1+r)++[q] from rfl]
      change _ ≤ ((eps false*(_+sc (Rw q (n+1+r+1))) : ℤ) : ℝ)-β*((_+Nn q (n+1+r+1) : ℕ) : ℝ)
      rw [show n+1+r+1 = n+r+2 by ring]
      have m' : (n : ℝ) ≤ Nn q (n+r+2) := by
        refine le_trans ?_ m; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
      have m2 := mul_le_mul_of_nonneg_left m' δ0.le
      have m3 : δ*(Nn q (n+r+2) : ℝ) = (3-√5)/2*Nn q (n+r+2)-β*Nn q (n+r+2) := by rw [hδ]; ring
      simp only [eps,Bool.false_eq_true,ite_false] at i ⊢
      push_cast at i ⊢
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((|C|+18)/δ)
  rw [div_lt_iff₀ δ0] at hn
  have h1 := low r true n
  have h2 := hC (Tq true (n+1+r)) (by rw [Tq_length]; omega) _ three_sm
  have h3 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 := le_abs_self C
  have h5 := abs_nonneg C
  nlinarith

/-- **Proposition 4**: β* = 1/φ² = (3 − √5)/2. -/
theorem bs_three : bs 1 3 = (3-√5)/2 := by
  refine le_antisymm bs_up ?_
  rw [← bt_one (g := false) r1 r3]
  exact le_csInf ⟨1,adm_one⟩ fun _ h => low_minus r1 h

/-- **Proposition 4**: β_{r,−} = 1/φ² for every r. -/
theorem bt_minus (hr : 1 ≤ r) : bt 1 3 r false = (3-√5)/2 :=
  le_antisymm ((theorem_one_a r1 r3 hr).2.trans_eq bs_three)
    (le_csInf ⟨1,adm_one⟩ fun _ h => low_minus hr h)

/-! ### Two rows, σ = +1 -/

lemma cost_two (c e : Bool) (x : List Bool) : cost 1 3 2 true β x [e,c] =
    (sc (ex 1 3 e x)+sc (ex 1 3 c (ex 1 3 e x)) : ℝ)-
      β*((ex 1 3 e x).length+(ex 1 3 c (ex 1 3 e x)).length) := by
  simp [cost,DD,LL,eps]

lemma two_up (h : 2/(9-√5) < β) (h1 : β ≤ 1) : β ∈ Adm 1 3 2 true := by
  obtain ⟨s1,s2,s3⟩ := five
  rw [div_lt_iff₀ (by linarith)] at h
  have β0 : 0 < β := by nlinarith
  obtain ⟨t,t1,t2,t3⟩ : ∃ t : ℝ, 1 < t ∧ t < (1+√5)/2 ∧ t+1-β ≤ 3*β*t^2 := by
    have T : Tendsto (fun t : ℝ => 3*β*t^2-(t+1-β)) (𝓝[<] ((1+√5)/2))
        (𝓝 (3*β*((1+√5)/2)^2-((1+√5)/2+1-β))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) _)
    have p : 0 < 3*β*((1+√5)/2)^2-((1+√5)/2+1-β) := by
      have e : 3*β*((1+√5)/2)^2-((1+√5)/2+1-β) = (3+√5)/4*(β*(9-√5)-2) := by
        linear_combination (β)*s3
      rw [e]; exact mul_pos (by linarith) (by linarith)
    have a1 := T.eventually (lt_mem_nhds p)
    have a2 : ∀ᶠ t in 𝓝[<] ((1+√5)/2), 1 < t :=
      nhdsWithin_le_nhds (lt_mem_nhds (show (1 : ℝ) < (1+√5)/2 by linarith))
    obtain ⟨t,b1,b2,b3⟩ := (a1.and (a2.and self_mem_nhdsWithin)).exists
    exact ⟨t,b2,b3,by linarith⟩
  obtain ⟨C,C0,hC⟩ := shrink (t := t) (by rw [bs_three]; linarith)
  refine (adm_levels r1 r3 (show 2 ≤ 3 by norm_num)).2 ⟨4+2*C+2*C+3*C,fun s hs z hz => ?_⟩
  obtain ⟨e₃,e,c,rfl⟩ := length_eq_three.1 hs
  rw [show [e₃,e,c] = [e₃]++[e,c] from rfl,cost_top (r := 2) z [e₃] [e,c] le_rfl,cost_two]
  change (sc (ex 1 3 e (ex 1 3 e₃ z))+sc (ex 1 3 c (ex 1 3 e (ex 1 3 e₃ z))) : ℝ)-β*
    ((ex 1 3 e (ex 1 3 e₃ z)).length+(ex 1 3 c (ex 1 3 e (ex 1 3 e₃ z))).length) ≤ _
  have k1 := hC e₃ z hz
  have k2 := hC e _ (sm_ex r1 r3 e₃ hz)
  have d1 := (abs_le.1 (sc_two c e (ex 1 3 e₃ z))).2
  have d2 := (abs_le.1 (sc_two e e₃ z)).2
  have l1 : ((ex 1 3 c (ex 1 3 e (ex 1 3 e₃ z))).length : ℝ) =
      2*(ex 1 3 e (ex 1 3 e₃ z)).length+sc (ex 1 3 e (ex 1 3 e₃ z)) := by
    exact_mod_cast len_three c (ex 1 3 e (ex 1 3 e₃ z))
  rw [l1]
  generalize ((ex 1 3 e (ex 1 3 e₃ z)).length : ℝ) = n2 at *
  generalize (sc (ex 1 3 c (ex 1 3 e (ex 1 3 e₃ z))) : ℝ) = D1 at *
  generalize (sc (ex 1 3 e (ex 1 3 e₃ z)) : ℝ) = D2 at *
  have n30 : (0 : ℝ) ≤ (ex 1 3 e₃ z).length := Nat.cast_nonneg _
  have n40 : (0 : ℝ) ≤ z.length := Nat.cast_nonneg _
  generalize ((ex 1 3 e₃ z).length : ℝ) = n3 at *
  generalize (z.length : ℝ) = n4 at *
  -- n₃ + (1−β) n₄ ≤ 3β n₂ + C
  have u1 := mul_le_mul_of_nonneg_left d2 (show 0 ≤ 1-β by linarith)
  have u2 : t*(n3+(1-β)*n4) ≤ t*(3*β*n2+4*C) := by
    have v1 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 1-β by linarith)
    have v2 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 3*β*t by positivity)
    have v3 := mul_le_mul_of_nonneg_right t3 n30
    have v4 : (1-β)*C ≤ C := by nlinarith
    have v5 : 3*β*t*C ≤ 3*t*C := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 3*t*C by positivity); linarith
    have v6 : C ≤ t*C := by nlinarith
    nlinarith
  have u3 := le_of_mul_le_mul_left u2 (by linarith)
  nlinarith

lemma two_low (h : β ∈ Adm 1 3 2 true) : 2/(9-√5) ≤ β := by
  obtain ⟨s1,s2,s3⟩ := five
  by_contra no
  push Not at no
  have β0 := adm_nn r1 r3 one_le_two h
  rw [lt_div_iff₀ (by linarith)] at no
  obtain ⟨C,hC⟩ := h
  have β1 : β ≤ 1 := by nlinarith
  set κ := (1+√5)/2*((3+√5)/2)/2*(2-β*(9-√5)) with hκ
  have κ0 : 0 < κ := by
    have : 0 < 2-β*(9-√5) := by linarith
    positivity
  have low (n : ℕ) : κ*n-1000 ≤ C := by
    have k := hC [true,true] rfl (Rw true (n+2)) (Rw_sm _ _)
    rw [cost_two] at k
    have e1 : (sc (ex 1 3 true (ex 1 3 true (Rw true (n+2)))) : ℝ) = 2+Nn true (n+2) := by
      have o := Nn_od true (n+2)
      have := formula_two (Rw true (n+2)) true true
      change _ = _*od (Nn true (n+2))+_*(Nn true (n+2) : ℤ) at this
      rw [o] at this
      simp only [eps,ite_true,mul_one,one_mul] at this
      exact_mod_cast this
    have e2 : (sc (ex 1 3 true (Rw true (n+2))) : ℝ) = 2+Nn false (n+1) := by
      have o := Nn_od false (n+1)
      have := formula_two (Rw false (n+1)) true true
      rw [← show Rw true (n+2) = ex 1 3 true (Rw false (n+1)) from Rw_succ true (n+1)] at this
      change _ = _*od (Nn false (n+1))+_*(Nn false (n+1) : ℤ) at this
      rw [o] at this
      simp only [eps,ite_true,mul_one,one_mul] at this
      exact_mod_cast this
    have e3 : ((ex 1 3 true (Rw true (n+2))).length : ℝ) = 2*Nn true (n+2)+(2-Nn true n) := by
      have := len_three true (Rw true (n+2))
      rw [sc_Rw] at this
      simp only [eps,ite_true,mul_one] at this
      unfold Nn at this ⊢
      exact_mod_cast this
    have e4 : ((ex 1 3 true (ex 1 3 true (Rw true (n+2)))).length : ℝ) =
        2*(ex 1 3 true (Rw true (n+2))).length+sc (ex 1 3 true (Rw true (n+2))) := by
      exact_mod_cast len_three true (ex 1 3 true (Rw true (n+2)))
    rw [e4,e1,e2,e3] at k
    have g1 := abs_le.1 (golden false n)
    have g2 := abs_le.1 (golden_two true n)
    have g3 := grow' true n
    rw [Bool.not_false] at g1
    generalize (Nn true (n+2) : ℝ) = n3 at *
    generalize (Nn false (n+1) : ℝ) = n4 at *
    generalize (Nn true n : ℝ) = n5 at *
    have m := mul_le_mul_of_nonneg_left g3 κ0.le
    have w : κ*n5 = (3+√5)/2*n5+(1-β)*((1+√5)/2*n5)-3*β*(2*((3+√5)/2*n5)-n5) := by
      rw [hκ]; linear_combination (n5*(2+β*√5-5*β)/8)*s3
    have x1 := mul_le_mul_of_nonneg_left g1.1 (show 0 ≤ 1-β by linarith)
    have x2 := mul_le_mul_of_nonneg_left g2.2 (show 0 ≤ 6*β by linarith)
    nlinarith [g2.1]
  obtain ⟨n,hn⟩ := exists_nat_gt ((C+1000)/κ)
  rw [div_lt_iff₀ κ0] at hn
  linarith [low n]

/-- **Proposition 4**: β_{2,+} = 2/(9 − √5). -/
theorem bt_plus_two : bt 1 3 2 true = 2/(9-√5) := by
  obtain ⟨s1,s2,s3⟩ := five
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun β h => ?_)
    (le_csInf ⟨1,adm_one⟩ fun _ h => two_low h)
  rcases le_or_gt β 1 with l | l
  · exact bt_le r1 r3 one_le_two (two_up h l)
  · exact (bt_le r1 r3 one_le_two adm_one).trans l.le

/-- **Proposition 4**. -/
theorem prop_four : bs 1 3 = 1/Real.goldenRatio^2 ∧ bs 1 3 = (3-√5)/2 ∧
    (∀ r, 1 ≤ r → bt 1 3 r false = 1/Real.goldenRatio^2) ∧ bt 1 3 2 true = 2/(9-√5) := by
  obtain ⟨s1,s2,s3⟩ := five
  have e : (3-√5)/2 = 1/Real.goldenRatio^2 := by
    have : 0 < Real.goldenRatio^2 := by positivity
    rw [eq_div_iff this.ne',Real.goldenRatio]
    linear_combination ((1-√5)/8)*s3
  exact ⟨bs_three.trans e,bs_three,fun r h => (bt_minus h).trans e,bt_plus_two⟩

/-- Two counted rows and β = 0.33: the test closes for σ = +1 and not for σ = −1. -/
theorem sign_matters (h : 2 ≤ n₀) : Closes 1 3 n₀ 2 true 0.33 ∧ ¬Closes 1 3 n₀ 2 false 0.33 := by
  obtain ⟨s1,s2,s3⟩ := five
  constructor
  · refine closes_of_gt r1 r3 one_le_two h ?_
    rw [bt_plus_two,div_lt_iff₀ (by linarith)]; norm_num; linarith
  · refine (theorem_one_b r1 r3 one_le_two h).2 _ ?_
    rw [bt_minus one_le_two]; norm_num; linarith

/-! ### Frequencies -/

lemma sc_count (c : Bool) (w : List Bool) : 2*(w.count c : ℤ) = w.length+eps c*sc w := by
  induction w with
  | nil => simp [sc]
  | cons x w ih =>
    rw [sc,count_cons,length_cons]
    cases c <;> cases x <;> simp [eps] at ih ⊢ <;> linarith

/-- No letter has a frequency above √5/(√5+1) in long smooth words over {1,3}. -/
theorem freq_three {F : ℝ} (h : √5/(√5+1) < F) : ∃ N : ℕ, ∀ w, Sm 1 3 w → N ≤ w.length →
    ∀ c, (w.count c : ℝ) ≤ F*w.length := by
  obtain ⟨s1,s2,s3⟩ := five
  rw [div_lt_iff₀ (by linarith)] at h
  obtain ⟨N,hN⟩ := bs_upper r1 r3 (β := 2*F-1) (by rw [bs_three]; nlinarith)
  refine ⟨N+1,fun w hw l c => ?_⟩
  have p : (0 : ℝ) < w.length := by exact_mod_cast (by omega : 0 < w.length)
  have k := hN w hw (by omega)
  rw [div_lt_iff₀ p] at k
  have e : 2*(w.count c : ℝ) = w.length+eps c*sc w := by exact_mod_cast sc_count c w
  have m : (eps c : ℝ)*sc w ≤ |(sc w : ℝ)| := by
    refine (le_abs_self _).trans (le_of_eq ?_); rw [abs_mul,eps_one,one_mul]
  linarith

/-- The bound is sharp for long smooth words. -/
theorem freq_sharp {F : ℝ} (h : F < √5/(√5+1)) (N : ℕ) : ∃ w c, Sm 1 3 w ∧ N ≤ w.length ∧
    F*w.length < w.count c := by
  obtain ⟨s1,s2,s3⟩ := five
  rw [lt_div_iff₀ (by linarith)] at h
  obtain ⟨w,hw,l,k⟩ := bs_lower r1 r3 (β := 2*F-1) (by rw [bs_three]; nlinarith) (N+1)
  have p : (0 : ℝ) < w.length := by exact_mod_cast (by omega : 0 < w.length)
  rw [lt_div_iff₀ p] at k
  obtain ⟨c,hc⟩ : ∃ c : Bool, (eps c : ℝ)*sc w = |(sc w : ℝ)| := by
    rcases abs_choice (sc w : ℝ) with e | e
    · exact ⟨true,by rw [e]; simp [eps]⟩
    · exact ⟨false,by rw [e]; simp [eps]⟩
  have e : 2*(w.count c : ℝ) = w.length+eps c*sc w := by exact_mod_cast sc_count c w
  exact ⟨w,c,hw,by omega,by linarith⟩

#print axioms prop_four
#print axioms sign_matters
#print axioms freq_three
#print axioms freq_sharp
end Kol.Pas
