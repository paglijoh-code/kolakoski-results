import PasLimit
import BcK
import KolakoskiCore.RangeK
import KolakoskiCore.DensityBound

/-!
# density/passage-complete, Proposition 3(c) and §6: what the test says about K

Public note `results/density/passage-complete/NOTE.md`. Definitions in `PasCost.lean`.

* `share`: |D| is at most (b−a)/(b+a) of the length, up to a constant, for all smooth words.
* `sm_pre`: all prefixes of K are smooth.
* `prop_three_c`: **Proposition 3(c)**: over {1,2} the test never closes at β = 0.
* `kappa_adm`, `kappa_closes`, `kappa_le`: **§6**: κ ≤ max(β_{r,+}, β_{r,−}) ≤ β*, and a test that
  closes at β for both signs proves κ ≤ β. Here κ is the limsup of |#2 − #1|/N for K.
-/

namespace Kol.Pas
open List Kol.Oa Kol.Bc

variable {a b r n₀ : ℕ} {g : Bool} {β : ℝ}

lemma share_ex (ha : 1 ≤ a) (hb : a < b) (n : ℕ) : ∀ (q : Bool) (y : List Bool), y.length = n →
    (a+b : ℤ)*|sc (ex a b q y)| ≤ ((b : ℤ)-a)*(ex a b q y).length+(a+b)*b := by
  have hb' : (a : ℤ) < b := by exact_mod_cast hb
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have e1 (q : Bool) (x : ℤ) : |eps q*x| = |x| := eps_abs x
  have v (c : Bool) : (a : ℤ) ≤ vl a b c ∧ (vl a b c : ℤ) ≤ b := by
    cases c
    · exact ⟨le_rfl,hb'.le⟩
    · exact ⟨hb'.le,le_rfl⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q y hy
    rcases y with _ | ⟨c,_ | ⟨e,y⟩⟩
    · simp [ex,wr,sc]; positivity
    · rw [ex_one,Bc.sc_rep,mul_comm (_ : ℤ) (eps q),e1,abs_of_nonneg (by positivity),length_replicate]
      obtain ⟨h1,h2⟩ := v c
      nlinarith
    · have i := ih y.length (by simp at hy; omega) q y rfl
      have s : ex a b q (c::e::y) = replicate (vl a b c) q++(replicate (vl a b e) (!q)++ex a b q y) := by
        simp [ex,wr]
      rw [s,sc_append,sc_append,Bc.sc_rep,Bc.sc_rep,eps_not,length_append,length_append,
        length_replicate,length_replicate]
      have k : |(vl a b c : ℤ)*eps q+((vl a b e : ℤ)*-eps q+sc (ex a b q y))| ≤
          |(vl a b c : ℤ)-vl a b e|+|sc (ex a b q y)| := by
        rw [show (vl a b c : ℤ)*eps q+((vl a b e : ℤ)*-eps q+sc (ex a b q y)) =
          eps q*((vl a b c : ℤ)-vl a b e)+sc (ex a b q y) by ring]
        exact (abs_add_le _ _).trans (by rw [e1])
      have m : (a+b : ℤ)*|(vl a b c : ℤ)-vl a b e| ≤ ((b : ℤ)-a)*(vl a b c+vl a b e) := by
        cases c <;> cases e <;> simp only [vl,ite_true,Bool.false_eq_true,ite_false,sub_self,abs_zero,mul_zero]
        · nlinarith
        · rw [abs_sub_comm,abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
        · nlinarith
      push_cast
      nlinarith

/-- |D(w)| ≤ (b−a)/(b+a)·|w| + C for all smooth words. -/
theorem share (ha : 1 ≤ a) (hb : a < b) : ((b : ℝ)-a)/(b+a) ∈ Adm a b 1 g := by
  have a0 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have b0 : (a : ℝ) < b := by exact_mod_cast hb
  refine ⟨b,fun s hs x _ => ?_⟩
  obtain ⟨q,rfl⟩ := length_eq_one_iff.1 hs
  rw [cost_one]
  have h := share_ex ha hb _ q x rfl
  rw [← eps_abs (g := g)] at h
  have h' : ((a : ℝ)+b)*|((eps g*sc (ex a b q x) : ℤ) : ℝ)| ≤
      ((b : ℝ)-a)*(ex a b q x).length+(a+b)*b := by exact_mod_cast h
  have l := le_abs_self ((eps g*sc (ex a b q x) : ℤ) : ℝ)
  have p : (0 : ℝ) < b+a := by linarith
  rw [sub_le_iff_le_add,div_mul_eq_mul_div,add_div' _ _ _ p.ne',le_div_iff₀ p]
  nlinarith

/-- All levels are counted. -/
lemma DD_sum (x : List Bool) (s : List Bool) (h : s.length ≤ r) :
    DD a b r x s = ∑ j ∈ Finset.range s.length, sc (Ex a b x (s.take (j+1))) := by
  induction s generalizing x with
  | nil => rfl
  | cons q s ih =>
    rw [length_cons] at h
    rw [DD,ite_eq_left (by omega),ih _ (by omega),length_cons,Finset.sum_range_succ',add_comm]
    rfl
lemma LL_sum (x : List Bool) (s : List Bool) (h : s.length ≤ r) :
    LL a b r x s = ∑ j ∈ Finset.range s.length, (Ex a b x (s.take (j+1))).length := by
  induction s generalizing x with
  | nil => rfl
  | cons q s ih =>
    rw [length_cons] at h
    rw [LL,ite_eq_left (by omega),ih _ (by omega),length_cons,Finset.sum_range_succ',add_comm]
    rfl

/-! ### K -/

/-- All prefixes of K are smooth. -/
theorem sm_pre (n : ℕ) : Sm 1 2 (pre n) := by
  have two : Sm 1 2 (pre 2) := by
    have h : Sm 1 2 (Ex 1 2 [Kol.k 1] ((fz 4 1).1.take 4)) :=
      sm_Ex le_rfl one_lt_two _ ((sm_one one_le_two le_rfl (p := 1) (by decide)).2 one_le_two)
    rw [Ex_edge le_rfl] at h
    exact sm_infix one_lt_two h (by decide +kernel)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n 2 with l | l
    · rw [pre_take l]; exact sm_infix one_lt_two two (take_prefix _ _).isInfix
    · have g : ∀ x, 2 ≤ x → x+1 ≤ P x := by
        intro x hx
        induction x, hx using Nat.le_induction with
        | base => decide
        | succ x _ i => rw [P_succ]; have := val_pos (Kol.k x); omega
      have h := g (n-1) (by omega)
      rw [pre_take (show n ≤ P (n-1) by omega),← E_pre,← ex_K]
      exact sm_infix one_lt_two (sm_ex le_rfl one_lt_two _ (ih (n-1) (by omega)))
        (take_prefix _ _).isInfix

lemma ht_K (n : ℕ) : RG.D n = d (pre n) := by
  unfold RG.D
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RG.ht,Finset.sum_range_succ,← RG.ht,ih,pre_succ,← sc_K,← sc_K,sc_append]
    cases Kol.k n <;> simp [sc,eps,RG.sgn]

/-- **Proposition 3(c)**. -/
theorem prop_three_c (hr : 1 ≤ r) (h : r ≤ n₀) : ¬Closes 1 2 n₀ r g 0 := by
  intro c
  have := adm_down le_rfl one_lt_two hr (adm_of_closes le_rfl one_lt_two h c)
  rw [zero_mul,adm_iff le_rfl one_lt_two] at this
  obtain ⟨C,hC⟩ := this
  obtain ⟨B,hB⟩ := exists_nat_gt C
  obtain ⟨n,hn⟩ := RG.K_unbounded B
  have h1 := hC _ (sm_pre n)
  rw [sc_K,← ht_K] at h1
  have h2 : (B : ℝ) < |(RG.D n : ℝ)| := by exact_mod_cast hn
  linarith

/-- P(n) ≥ 4n/3 − C. -/
lemma P_big : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4/3*(n : ℝ)-C ≤ P n := by
  obtain ⟨C,hC⟩ := (adm_iff (g := true) le_rfl one_lt_two).1 (share le_rfl one_lt_two)
  refine ⟨|C|,abs_nonneg C,fun n => ?_⟩
  have h := (abs_le.1 (hC _ (sm_pre n))).1
  have l := two_su (a := 1) (b := 2) (pre n)
  have e : (ex 1 2 false (pre n)).length = P n := by rw [ex_K,E_pre,Kol.length_pre]
  rw [length_ex] at e
  rw [e,Kol.length_pre] at l
  rw [Kol.length_pre] at h
  have l' : 2*(P n : ℝ) = 3*n+sc (pre n) := by
    have : 2*(P n : ℤ) = 3*n+sc (pre n) := by push_cast at l; linarith
    exact_mod_cast this
  have := le_abs_self C
  norm_num at h
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have a0 := abs_nonneg C
  linarith

/-- The r rows above which K stands on itself: the sums telescope. -/
lemma tele (r x : ℕ) : DD 1 2 r (seg x (P x)) (phs r x) = d (pre (P^[r+1] x))-d (pre (P x)) ∧
    (LL 1 2 r (seg x (P x)) (phs r x) : ℤ) = (P^[r+1] x : ℤ)-P x := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (le_P x)
  have row (j : ℕ) (hj : j < r) : Ex 1 2 (seg x (P x)) ((phs r x).take (j+1)) =
      seg (P^[j+1] x) (P^[j+2] x) := by
    have := Ex_seg (h := r) (j := j+1) hj x n
    rw [← hn] at this
    exact this.trans (by rw [← Function.iterate_succ_apply])
  have mo (j : ℕ) : P^[j+1] x ≤ P^[j+2] x := by
    rw [Function.iterate_succ_apply' P (j+1)]; exact le_P _
  constructor
  · rw [DD_sum _ _ (length_phs r x).le,length_phs]
    have t : ∑ j ∈ Finset.range r, (d (pre (P^[j+2] x))-d (pre (P^[j+1] x))) =
      d (pre (P^[r+1] x))-d (pre (P x)) := Finset.sum_range_sub (fun j => d (pre (P^[j+1] x))) r
    rw [← t]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [row j (Finset.mem_range.1 hj),sc_K,DB.d_seg (mo j)]
  · rw [LL_sum _ _ (length_phs r x).le,length_phs,Nat.cast_sum]
    have t : ∑ j ∈ Finset.range r, ((P^[j+2] x : ℤ)-P^[j+1] x) = (P^[r+1] x : ℤ)-P x :=
      Finset.sum_range_sub (fun j => (P^[j+1] x : ℤ)) r
    rw [← t]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [row j (Finset.mem_range.1 hj),length_seg]
    have := mo j; omega

lemma P_next (n x : ℕ) : P^[n] (x+1) ≤ P^[n] x+2^n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have h := P_mono (ih x)
    have g (y m : ℕ) : P (y+m) ≤ P y+2*m := by
      induction m with
      | zero => simp
      | succ m im =>
        rw [← Nat.add_assoc,P_succ]
        have : val (Kol.k (y+m)) ≤ 2 := by cases Kol.k (y+m) <;> simp [val]
        omega
    have := g (P^[n] x) (2^n)
    rw [pow_succ]; omega

/-- One sign: σD(N) − βN grows more slowly than εN. -/
lemma side (hr : 1 ≤ r) (h : β ∈ Adm 1 2 r g) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, ((eps g*d (pre n) : ℤ) : ℝ)-β*n ≤ ε*n+C := by
  have β0 := adm_nn le_rfl one_lt_two hr h
  obtain ⟨C,hC⟩ := h
  obtain ⟨A,A0,hA⟩ := P_big
  set F : ℕ → ℝ := fun n => ((eps g*d (pre n) : ℤ) : ℝ)-β*n with hF
  have F1 (n m : ℕ) : F (n+m) ≤ F n+m := by
    simp only [hF]
    have e := DB.d_seg (Nat.le_add_right n m)
    have l := sc_le (seg n (n+m))
    rw [sc_K,e,length_seg,Nat.add_sub_cancel_left,← eps_abs (g := g)] at l
    have l' : ((eps g*(d (pre (n+m))-d (pre n)) : ℤ) : ℝ) ≤ m := by exact_mod_cast (le_abs_self _).trans l
    push_cast at l' ⊢
    have := mul_nonneg β0 (Nat.cast_nonneg (α := ℝ) m)
    linarith
  have F0 (n : ℕ) : F n ≤ n := by
    have := F1 0 n
    have z : F 0 = 0 := by simp [hF,show pre 0 = [] from rfl,d]
    rwa [z,zero_add,zero_add] at this
  have st (x : ℕ) : F (P^[r+1] x) ≤ F (P x)+C := by
    obtain ⟨t1,t2⟩ := tele r x
    have sm : Sm 1 2 (seg x (P x)) := sm_infix one_lt_two (sm_pre (P x))
      ⟨pre x,[],by rw [append_nil,pre_append_seg (le_P x)]⟩
    have := hC (phs r x) (length_phs r x) _ sm
    unfold cost at this
    have t2' : (LL 1 2 r (seg x (P x)) (phs r x) : ℝ) = (P^[r+1] x : ℝ)-P x := by exact_mod_cast t2
    rw [t1,t2'] at this
    simp only [hF]
    push_cast at this ⊢
    linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (max (4*A) (4*(|C|+2^(r+1)+ε*A)/ε))
  refine ⟨M,fun n => ?_⟩
  change F n ≤ _
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases le_or_gt n M with l | l
    · have : (n : ℝ) ≤ M := by exact_mod_cast l
      have := F0 n
      have := mul_nonneg he.le n0
      linarith
    · have l' : (M : ℝ) < n := by exact_mod_cast l
      obtain ⟨x,h1,h2⟩ : ∃ x, P^[r+1] x ≤ n ∧ n < P^[r+1] (x+1) := by
        have ex : ∃ x, n < P^[r+1] x := ⟨n+1,le_P_iter _ _⟩
        classical
        have h0 : Nat.find ex ≠ 0 := by
          intro z
          have := Nat.find_spec ex
          rw [z,Function.iterate_fixed P_zero] at this; omega
        refine ⟨Nat.find ex-1,not_lt.1 (Nat.find_min ex (by omega)),?_⟩
        rw [Nat.sub_add_cancel (by omega)]; exact Nat.find_spec ex
      have h3 := P_next (r+1) x
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h1
      have m1 : (m : ℝ) ≤ 2^(r+1) := by exact_mod_cast (by omega : m ≤ 2^(r+1))
      have q1 : P (P x) ≤ n := by
        obtain ⟨r,rfl⟩ : ∃ t, r = t+1 := ⟨r-1,by omega⟩
        refine le_trans ?_ h1
        rw [Function.iterate_add_apply P r 2]; exact le_P_iter r _
      have q2 := hA (P x)
      have q3 : (P (P x) : ℝ) ≤ n := by exact_mod_cast q1
      have hM1 := (le_max_left _ _).trans_lt hM
      have hM2 := (le_max_right _ _).trans_lt hM
      rw [div_lt_iff₀ he] at hM2
      have lt : P x < n := by
        have : (P x : ℝ) < n := by linarith
        exact_mod_cast this
      have i := ih _ lt
      have j := st x
      have t := F1 (P^[r+1] x) m
      rw [← hm] at t
      have := le_abs_self C
      have w := mul_le_mul_of_nonneg_left (show (P x : ℝ) ≤ 3/4*(n+A) by linarith) he.le
      nlinarith

/-- **§6**: κ ≤ β, if the costs of r rows are bounded above at β for both signs. -/
theorem kappa_adm (hr : 1 ≤ r) (h : ∀ g, β ∈ Adm 1 2 r g) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → |(d (pre n) : ℝ)| ≤ (β+ε)*n := by
  obtain ⟨C,hC⟩ := side hr (h true) (half_pos he)
  obtain ⟨C',hC'⟩ := side hr (h false) (half_pos he)
  obtain ⟨N,hN⟩ := exists_nat_gt (max C C'/(ε/2))
  refine ⟨N,fun n hn => ?_⟩
  have n1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ (half_pos he)] at hN
  have c1 := (le_max_left C C').trans_lt hN
  have c2 := (le_max_right C C').trans_lt hN
  have h1 := hC n
  have h2 := hC' n
  simp only [eps] at h1 h2
  push_cast at h1 h2
  norm_num at h1 h2
  rw [abs_le]
  constructor <;> nlinarith

/-- **§6**: a test over {1,2} that closes at β for both signs proves κ ≤ β. -/
theorem kappa_closes (hr : 1 ≤ r) (h : r ≤ n₀) (c : ∀ g, Closes 1 2 n₀ r g β) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → |(d (pre n) : ℝ)| ≤ (β+ε)*n :=
  kappa_adm hr (fun g => adm_of_closes le_rfl one_lt_two h (c g)) he

/-- **§6**: κ ≤ max(β_{r,+}, β_{r,−}) ≤ β*. -/
theorem kappa_le (hr : 1 ≤ r) : (∀ β > max (bt 1 2 r true) (bt 1 2 r false),
      ∃ N : ℕ, ∀ n, N ≤ n → |(d (pre n) : ℝ)| ≤ β*n) ∧
    max (bt 1 2 r true) (bt 1 2 r false) ≤ bs 1 2 := by
  refine ⟨fun β h => ?_,max_le (theorem_one_a le_rfl one_lt_two hr).2
    (theorem_one_a le_rfl one_lt_two hr).2⟩
  obtain ⟨c,h1,h2⟩ := exists_between h
  obtain ⟨N,hN⟩ := kappa_adm hr (β := c) (fun g => adm_of_gt (by
    cases g
    · exact (le_max_right _ _).trans_lt h1
    · exact (le_max_left _ _).trans_lt h1)) (sub_pos.2 h2)
  exact ⟨N,fun n hn => (hN n hn).trans (by rw [add_sub_cancel])⟩

#print axioms prop_three_c
#print axioms kappa_closes
#print axioms kappa_le
end Kol.Pas
