import BcProp
import StripCount
import FinUni

/-!
# structure/balanced-columns: phases along long stretches of K

Public note `results/structure/balanced-columns/NOTE.md`. In K the phase of k digits of the cut x is
`phs k x`, and the k-start that belongs to it is the cut P^k(x).

* `RunsIn k V`: K has arbitrarily long stretches all of whose phases of k digits lie in V.
* `len_le`: **(3)**, ℓ_j ≤ 2·(5/3)^j.
* `four_K`: the bound (4) for such a set V, if 2 has the uniform frequency 1/2.
* `prop_four_K`: Proposition 4 for such a set V.
No law is used: the circulation is a limit of the counts along the stretches.
-/

namespace Kol.Bc
open Finset Oa Filter Topology
open Kol.FS (UFreq)

variable {k : ℕ}

lemma ex_K (q : Bool) (x : List Bool) : ex 1 2 q x = E q x := by
  induction x generalizing q with
  | nil => rfl
  | cons c x ih =>
    have := ih (!q)
    simp only [ex] at this
    simp only [ex,List.map_cons,wr,E,this]
    rfl

lemma Ex_K (x s : List Bool) : Ex 1 2 x s = Wf x s := by
  induction s generalizing x with
  | nil => rfl
  | cons q s ih => rw [Ex,Wf,ex_K,ih]

lemma sh_K (x s : List Bool) : sh 1 2 x s = Bf x s := by
  induction s generalizing x with
  | nil => rfl
  | cons q s ih => rw [sh,Bf,ex_K,ih]

lemma sc_K (x : List Bool) : sc x = d x := by
  induction x with
  | nil => rfl
  | cons c x ih => rw [sc,ih]; cases c <;> simp [d,eps] <;> ring

/-- The phase of k digits. -/
def fz (k x : ℕ) : List.Vector Bool k := ⟨phs k x,length_phs k x⟩

lemma wn_K (u n : ℕ) : wn (fun i => Kol.k (u+i)) n = seg u (u+n) := by
  induction n with
  | zero => simp [wn,seg_self]
  | succ n ih => rw [wn_succ,ih,← Nat.add_assoc,seg_snoc (Nat.le_add_right _ _)]

lemma ph_K (h u i : ℕ) : ph 1 2 (fun i => Kol.k (u+i)) (fz h u) i = fz h (u+i) := by
  apply Subtype.ext
  change sh 1 2 (wn (fun i => Kol.k (u+i)) i) (phs h u) = phs h (u+i)
  rw [wn_K,sh_K,Bf_seg h (Nat.le_add_right _ _)]

lemma Ex_seg {h j : ℕ} (hj : j ≤ h) (u n : ℕ) :
    Ex 1 2 (seg u (u+n)) ((fz h u).1.take j) = seg (P^[j] u) (P^[j] (u+n)) := by
  change Ex 1 2 _ ((phs h u).take j) = _
  rw [take_phs hj,Ex_K,Wf_seg j (Nat.le_add_right _ _)]

/-- ℓ_j along K. -/
lemma Ex_edge {h j : ℕ} (hj : j ≤ h) (x : ℕ) :
    Ex 1 2 [Kol.k x] ((fz h x).1.take j) = seg (P^[j] x) (P^[j] (x+1)) := by
  rw [← seg_single]; exact Ex_seg hj x 1

lemma el_K {h j : ℕ} (hj : j ≤ h) (x : ℕ) :
    el 1 2 j (fz h x,Kol.k x) = P^[j] (x+1)-P^[j] x := by
  rw [el,Ex_edge hj,length_seg]

/-- Arbitrarily long stretches of K have all their phases in V. -/
def RunsIn (k : ℕ) (V : Finset (List Bool)) : Prop := ∀ M, ∃ u, ∀ t < M, phs k (u+t) ∈ V

/-! ### Mean lengths -/

lemma P_count (a n : ℕ) : P (a+n) = P a+(n+(seg a (a+n)).count true) := by
  rw [P_eq_add (Nat.le_add_right a n),valsum_eq,length_seg]; simp

lemma P_mean (h : UFreq (1/2)) {a b : ℕ → ℕ} (ab : ∀ n, a n ≤ b n)
    (t : Tendsto (fun n => b n-a n) atTop atTop) :
    Tendsto (fun n => ((P (b n)-P (a n) : ℕ) : ℝ)/(b n-a n : ℕ)) atTop (𝓝 (3/2)) := by
  rw [Metric.tendsto_atTop]
  intro r hr
  obtain ⟨N,hN⟩ := h (r/2) (by positivity)
  obtain ⟨n₀,h0⟩ := eventually_atTop.mp (t.eventually_ge_atTop (max N 1))
  refine ⟨n₀,fun n hn => ?_⟩
  have g := h0 n hn
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (ab n)
  have e : b n-a n = m := by omega
  rw [e] at g ⊢
  have q := hN m ((le_max_left _ _).trans g) (a n)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans g
  rw [hm,P_count,Nat.add_sub_cancel_left,Real.dist_eq]
  push_cast
  rw [add_div,div_self (by positivity)]
  refine lt_of_le_of_lt ?_ (half_lt_self hr)
  convert q using 2
  ring

lemma iter_mean (h : UFreq (1/2)) (u : ℕ → ℕ) (j : ℕ) :
    Tendsto (fun n : ℕ => ((P^[j] (u n+n)-P^[j] (u n) : ℕ) : ℝ)/n) atTop (𝓝 ((3/2)^j)) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Nat.add_sub_cancel_left,pow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by positivity)).symm
  | succ j ih =>
    have big : ∀ n, n ≤ P^[j] (u n+n)-P^[j] (u n) := by
      intro n
      have : P^[j] (u n)+n ≤ P^[j] (u n+n) := by
        have := (RO.P_strictMono.iterate j).add_le_nat n (u n)
        rwa [Nat.add_comm,Nat.add_comm (u n)]
      omega
    have t := P_mean h (fun n => P_iter_mono j (Nat.le_add_right (u n) n))
      (tendsto_atTop_mono big tendsto_id)
    have := t.mul ih
    rw [← pow_succ'] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have b : (0 : ℝ) < (P^[j] (u n+n)-P^[j] (u n) : ℕ) := by exact_mod_cast hn.trans (big n)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    field_simp

/-! ### Lengths of tiles -/

lemma five_step (a n : ℕ) : 3*P (a+n) ≤ 3*P a+5*n+2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have s0 := P_succ a
    have v0 := val_le_two (Kol.k a)
    rcases n with _ | _ | _ | n
    · simp
    · rw [Nat.zero_add,s0]; omega
    · have s1 := P_succ (a+1)
      have v1 := val_le_two (Kol.k (a+1))
      change 3*P (a+1+1) ≤ _
      omega
    · have i := ih n (by omega)
      have a1 := P_succ (a+n); have a2 := P_succ (a+n+1); have a3 : P (a+n+2+1) = P (a+n+1+1)+_ := P_succ (a+n+2)
      have z := FC.no_222 (a+n)
      have : val (Kol.k (a+n))+val (Kol.k (a+n+1))+val (Kol.k (a+n+2)) ≤ 5 := by
        revert z
        cases Kol.k (a+n) <;> cases Kol.k (a+n+1) <;> cases Kol.k (a+n+2) <;> simp
      change 3*P (a+n+2+1) ≤ _
      omega

/-- **(3)**: ℓ_j ≤ 2·(5/3)^j. -/
theorem len_le (j x : ℕ) : ((P^[j] (x+1)-P^[j] x : ℕ) : ℝ)+1 ≤ 2*(5/3)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have m := P_iter_mono j (Nat.le_succ x)
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le m
    rw [Nat.succ_eq_add_one] at hn
    rw [hn,Nat.add_sub_cancel_left] at ih
    rw [hn]
    have s : 3*(P (P^[j] x+n)-P (P^[j] x)+1) ≤ 5*(n+1) := by
      have := five_step (P^[j] x) n
      omega
    have s' : 3*(((P (P^[j] x+n)-P (P^[j] x) : ℕ) : ℝ)+1) ≤ 5*(n+1) := by exact_mod_cast s
    rw [pow_succ]
    linarith

/-- With frequency 1/2 the lengths are at most B·(3/2+ε)^j. -/
lemma len_freq (h : UFreq (1/2)) {ε : ℝ} (e0 : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j x, ((P^[j] (x+1)-P^[j] x : ℕ) : ℝ) ≤ B*(3/2+ε)^j := by
  obtain ⟨N,hN⟩ := h ε e0
  refine ⟨2*N+1,by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)],fun j x => ?_⟩
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  induction j with
  | zero => simp only [Function.iterate_zero,id_eq,Nat.add_sub_cancel_left,pow_zero]; push_cast; linarith
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (P_iter_mono j (Nat.le_succ x))
    rw [Nat.succ_eq_add_one] at hn
    rw [hn,Nat.add_sub_cancel_left] at ih
    rw [hn,P_count,Nat.add_sub_cancel_left]
    have p1 : (1 : ℝ) ≤ (3/2+ε)^(j+1) := one_le_pow₀ (by linarith)
    rcases Nat.lt_or_ge n (N+1) with l | l
    · have c : (seg (P^[j] x) (P^[j] x+n)).count true ≤ n := by
        have := List.count_le_length (a := true) (l := seg (P^[j] x) (P^[j] x+n))
        rwa [length_seg,Nat.add_sub_cancel_left] at this
      have c' : ((n+(seg (P^[j] x) (P^[j] x+n)).count true : ℕ) : ℝ) ≤ 2*N := by
        exact_mod_cast (show n+(seg (P^[j] x) (P^[j] x+n)).count true ≤ 2*N by omega)
      nlinarith
    · have q := (abs_le.mp (hN n (by omega) (P^[j] x))).2
      have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have q' : ((seg (P^[j] x) (P^[j] x+n)).count true : ℝ) ≤ (1/2+ε)*n := by
        rw [← div_le_iff₀ n0]; linarith
      push_cast
      calc (n : ℝ)+(seg (P^[j] x) (P^[j] x+n)).count true ≤ (3/2+ε)*n := by linarith
        _ ≤ (3/2+ε)*((2*N+1)*(3/2+ε)^j) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring

/-! ### The circulation along the stretches -/

open Classical in
/-- The types of tiles that occur in K with a phase in V. -/
noncomputable def Eg (k : ℕ) (V : Finset (List Bool)) : Finset (Ed k) :=
  univ.filter fun e => e.1.1 ∈ V ∧ ∃ x, e = (fz k x,Kol.k x)

/-- V as a set of vertices. -/
def Vt (k : ℕ) (V : Finset (List Bool)) : Finset (List.Vector Bool k) := univ.filter fun t => t.1 ∈ V

lemma Vt_card {V : Finset (List Bool)} (hV : ∀ w ∈ V, w.length = k) : (Vt k V).card = V.card := by
  refine card_bij (fun t _ => t.1) (fun t ht => (mem_filter.mp ht).2) (fun _ _ _ _ e => Subtype.ext e) ?_
  intro w hw
  exact ⟨⟨w,hV w hw⟩,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩

lemma circ_K (h : UFreq (1/2)) {V : Finset (List Bool)} (r : RunsIn k V) :
    ∃ x ∈ Circ (gk 1 2 k) (Eg k V), (∀ e, 0 ≤ x e) ∧
      ∀ j ≤ k, ∑ e, x e*el 1 2 j e = (3/2 : ℝ)^j := by
  classical
  choose u hu using r
  refine circ_win (fun n i => Kol.k (u n+i)) (fun n => fz k (u n)) (M := id) tendsto_id
    (fun n i hi => ?_) fun j hj => ?_
  · rw [ph_K]
    exact mem_filter.mpr ⟨mem_univ _,hu n i hi,u n+i,rfl⟩
  · refine (iter_mean h u j).congr fun n => ?_
    rw [id_eq,wn_K,Ex_seg hj,length_seg]

/-- **The bound (4) along K**. The numbers B and α depend only on ε. -/
theorem four_K (h : UFreq (1/2)) {ε : ℝ} (e0 : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k (V : Finset (List Bool)), (∀ w ∈ V, w.length = k) → RunsIn k V →
      V.card = 2^k ∨ (k : ℝ)+1 ≤ (1+Real.logb 2 (B*V.card^2))*
        ((1+Real.logb 2 (3/2+ε))^V.card-1)/Real.logb 2 (3/2+ε) := by
  classical
  obtain ⟨B,B1,hB⟩ := len_freq h e0
  refine ⟨B,B1,fun k V hV r => ?_⟩
  obtain ⟨x,hx,p,hl⟩ := circ_K h r
  by_cases c : Vt k V = univ
  · left; rw [← Vt_card hV,c,card_univ,card_vector,Fintype.card_bool]
  right
  rw [← Vt_card hV]
  refine prop_three (E := Eg k V) (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1⟩) c
    hx p hl B1 (Real.logb_pos (by norm_num) (by linarith)) fun e he j hj => ?_
  obtain ⟨-,-,y,rfl⟩ := mem_filter.mp he
  rw [el_K hj,Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
    Real.rpow_natCast]
  exact hB j y

/-- **Proposition 4 along K.** -/
theorem prop_four_K (h : UFreq (1/2)) {V : Finset (List Bool)} (hV : ∀ w ∈ V, w.length = k)
    (r : RunsIn k V) {G : ℝ} (G0 : 0 ≤ G)
    (hG : ∀ x, phs k x ∈ V → ∀ j < k, |(d (seg (P^[j] x) (P^[j] (x+1))) : ℝ)| ≤ G) :
    (k : ℝ) ≤ V.card*Real.logb 2 (6*V.card^2*(1+G)) := by
  classical
  obtain ⟨x,hx,p,hl⟩ := circ_K h r
  have := prop_four (a := 1) (b := 2) le_rfl (by norm_num) (by decide)
    (E := Eg k V) (V := Vt k V) (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1⟩)
    hx p (by norm_num at hl ⊢; exact hl) G0 fun e he j hj => ?_
  · rw [Vt_card hV] at this; norm_num at this ⊢; exact this
  · obtain ⟨-,m,y,rfl⟩ := mem_filter.mp he
    rw [Ex_edge hj.le,sc_K]
    exact hG y m j hj

end Kol.Bc
#print axioms Kol.Bc.len_le
#print axioms Kol.Bc.four_K
#print axioms Kol.Bc.prop_four_K
