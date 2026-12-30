import RmTwo

/-! structure/rate-and-morphicity, §7: Corollary 2, Proposition 5 and Theorem 1. -/
namespace Kol.Rm
open Finset Filter Topology Kol.Lc.Cut
open Kol.Tr (Pc dd gg)
open Kol.Hist (Col)
variable {h n p q j : ℕ} {m δ : ℝ}

/-- If K contains every smooth word, K has no parity lock. -/
theorem no_lock (hD : Tgt.Dekking) (h : ℕ) : ¬ PL.Lock h := by
  intro lk
  have lk := lk.mono (Nat.le_succ h)
  have w0 : seg 0 (h+1) ≠ [] := by
    intro e; have := congrArg List.length e; rw [length_seg] at this; simp at this
  obtain ⟨b,s1⟩ := CX.smooth_ext (DB.smooth_seg 0 (h+1))
  obtain ⟨a,s2⟩ := Dk.smooth_extl s1
  have occ (c : Bool) : ∃ r, r.bodd = !c ∧ seg r (r+(h+1)) = seg 0 (h+1) := by
    obtain ⟨s,hs⟩ := hD _ (Op.smooth_E s2 c)
    obtain ⟨r,_,r1,r2⟩ := Op.parents_in (c := a) (c' := b) w0 hs
    rw [length_seg] at r2
    exact ⟨r,r1,r2⟩
  obtain ⟨r,r1,r2⟩ := occ true
  obtain ⟨s,q1,q2⟩ := occ false
  have := lk r s (r2.trans q2.symm)
  rw [r1,q1] at this; cases this

theorem not_morphic (hD : Tgt.Dekking) : ¬ PL.Morphic k := fun hK => by
  obtain ⟨h,lk⟩ := Mor.morphic_iff.1 hK
  exact no_lock hD h lk

/-- **Corollary 2.** -/
theorem corollary_two (hF : CondF) (hD : Tgt.Dekking) : Tendsto DB.q atTop (𝓝 (1/2)) := by
  obtain ⟨φ,h1,h2⟩ := Op.theorem_one (Op.condA_of_F hF)
  rw [h2.2 (not_morphic hD)] at h1; exact h1

/-! ### Proposition 5 -/

lemma it_sub (j : ℕ) {x y : ℕ} (h : x ≤ y) : P^[j] y ≤ P^[j] x+2^j*(y-x) := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have a := P_sub_le ((Tr.it_le j).2 h)
    have : 2^(j+1)*(y-x) = 2*(2^j*(y-x)) := by ring
    omega

lemma gg_whole (m1 : |m| ≤ 1) (d0 : 0 ≤ δ) (H : ∀ v, Pc v → |Tr.F j v-m| ≤ δ) : ∀ r p : ℕ,
    |gg m (P^[j] (p+r))-gg m (P^[j] p)| ≤ δ*((P^[j] (p+r):ℕ)-(P^[j] p:ℕ):ℝ)+2*2^j := by
  have piece (v : ℕ × ℕ) (hv : Pc v) :
      |gg m (P^[j] v.2)-gg m (P^[j] v.1)| ≤ δ*((P^[j] v.2:ℕ)-(P^[j] v.1:ℕ):ℝ) := by
    have e : gg m (P^[j] v.2)-gg m (P^[j] v.1) = (Tr.F j v-m)*Tr.L j v := by
      rw [sub_mul,Tr.FL hv]; unfold gg Tr.D Tr.L; ring
    rw [e,abs_mul,abs_of_pos (show 0 < Tr.L j v by linarith [Tr.L_pos hv j])]
    exact mul_le_mul_of_nonneg_right (H v hv) (by linarith [Tr.L_pos hv j])
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro p
    have step (i : ℕ) (hi : 0 < i) (ir : i ≤ r) (hv : Pc (p,p+i)) :
        |gg m (P^[j] (p+r))-gg m (P^[j] p)| ≤ δ*((P^[j] (p+r):ℕ)-(P^[j] p:ℕ):ℝ)+2*2^j := by
      have a := ih (r-i) (by omega) (p+i)
      rw [show p+i+(r-i) = p+r by omega] at a
      have b := piece _ hv
      dsimp only at b
      have := abs_sub_le (gg m (P^[j] (p+r))) (gg m (P^[j] (p+i))) (gg m (P^[j] p))
      linarith
    by_cases r0 : r = 0
    · subst r0; simp
    by_cases c : k p = true
    · exact step 1 one_pos (by omega) (.inl ⟨rfl,c⟩)
    by_cases r1 : r = 1
    · subst r1
      have l := (Tr.it_le j).2 (Nat.le_succ p)
      have a := Tr.gg_seg m1 l
      have b := it_sub j (Nat.le_succ p)
      have b' : ((P^[j] (p+1):ℕ):ℝ) ≤ (P^[j] p:ℕ)+2^j := by
        exact_mod_cast b.trans (by simp)
      have l' : ((P^[j] p:ℕ):ℝ) ≤ (P^[j] (p+1):ℕ) := Nat.cast_le.2 l
      have := mul_nonneg d0 (sub_nonneg.2 l')
      linarith
    · exact step 2 two_pos (by omega) (.inr ⟨rfl,fun g => c g.1⟩)

lemma cov (j a : ℕ) : ∃ p, P^[j] p ≤ a ∧ a < P^[j] (p+1) := by
  have z : P^[j] 0 = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply]; exact ih
  induction a with
  | zero =>
    have l : P^[j] 0 < P^[j] (0+1) := (Tr.it_lt j).2 (Nat.lt_succ_self 0)
    exact ⟨0,z.le,by omega⟩
  | succ a ih =>
    obtain ⟨p,h1,h2⟩ := ih
    by_cases c : a+1 < P^[j] (p+1)
    · exact ⟨p,by omega,c⟩
    · exact ⟨p+1,by omega,by
        have l : P^[j] (p+1) < P^[j] (p+1+1) := (Tr.it_lt j).2 (Nat.lt_succ_self (p+1))
        omega⟩

lemma gg_any (m1 : |m| ≤ 1) (d0 : 0 ≤ δ) (d2 : δ ≤ 2) (H : ∀ v, Pc v → |Tr.F j v-m| ≤ δ) (a n : ℕ) :
    |gg m (a+n)-gg m a| ≤ δ*n+8*2^j := by
  obtain ⟨p,p1,p2⟩ := cov j a
  obtain ⟨q,q1,q2⟩ := cov j (a+n)
  have pq : p ≤ q := Nat.lt_succ_iff.1 ((Tr.it_lt j).1 (show P^[j] p < P^[j] (q+1) by omega))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le pq
  have w := gg_whole m1 d0 H r p
  have e (x : ℕ) : P^[j] (x+1) ≤ P^[j] x+2^j := (it_sub j (Nat.le_succ x)).trans (by simp)
  have ep := e p
  have eq := e (p+r)
  have ca : (a:ℝ) ≤ (P^[j] p:ℕ)+2^j := by exact_mod_cast p2.le.trans ep
  have cb : ((a+n:ℕ):ℝ) ≤ (P^[j] (p+r):ℕ)+2^j := by exact_mod_cast q2.le.trans eq
  have q1' : ((P^[j] (p+r):ℕ):ℝ) ≤ (a+n:ℕ) := Nat.cast_le.2 q1
  have a1 := Tr.gg_seg m1 p1
  have b1 := Tr.gg_seg m1 q1
  have t1 := abs_sub_le (gg m (a+n)) (gg m (P^[j] (p+r))) (gg m a)
  have t2 := abs_sub_le (gg m (P^[j] (p+r))) (gg m (P^[j] p)) (gg m a)
  rw [abs_sub_comm (gg m (P^[j] p))] at t2
  have two : (0:ℝ) < 2^j := by positivity
  have s1 := mul_le_mul_of_nonneg_left (show ((P^[j] (p+r):ℕ):ℝ)-(P^[j] p:ℕ) ≤ n+2^j by
    push_cast at q1' ⊢; linarith) d0
  have s2 := mul_le_mul_of_nonneg_right d2 two.le
  linarith

lemma lin {x y C : ℝ} (h : ∀ n : ℕ, x*n ≤ y*n+C) : x ≤ y := by
  by_contra c
  push Not at c
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(x-y))
  have := (div_lt_iff₀ (sub_pos.2 c)).1 hn
  linarith [h n]

lemma count_dd (a n : ℕ) (n0 : 1 ≤ n) (m : ℝ) :
    ((seg a (a+n)).count true:ℝ)/n-(1+m)/2 = (gg m (a+n)-gg m a)/(2*n) := by
  have h1 := Tr.dd_seg (Nat.le_add_right a n)
  have h2 := DZ.count_add (seg a (a+n))
  rw [length_seg,Nat.add_sub_cancel_left] at h2
  have h2' : ((seg a (a+n)).count true:ℝ)+(seg a (a+n)).count false = n := by exact_mod_cast h2
  have h3 : (d (seg a (a+n)):ℝ) = (seg a (a+n)).count true-(seg a (a+n)).count false := by
    unfold d; push_cast; ring
  have n0' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold gg; push_cast
  field_simp
  linarith

/-- **Proposition 5**, for finitely many columns. -/
theorem five_cols (hE : Ez) (ho : Tendsto om atTop (𝓝 0)) (fin : (Set.range PL.col).Finite) :
    ∃ m, Tendsto mr atTop (𝓝 m) ∧ FS.UFreq ((1+m)/2) := by
  have near : ∀ δ > 0, δ ≤ 2 → ∃ J, ∀ j ≥ J, ∀ a n : ℕ, |gg (mr j) (a+n)-gg (mr j) a| ≤ δ*n+8*2^j := by
    intro δ d0 d2
    obtain ⟨J1,h1⟩ := six_four_fin ho fin (half_pos d0)
    have e := hE.eta
    have s : Tendsto (fun n => Lc.Cut.eta (n+2)+3*Lc.Cut.eta (n+1)+2*Lc.Cut.eta n) atTop (𝓝 0) := by
      simpa using (((tendsto_add_atTop_iff_nat 2).2 e).add
        (((tendsto_add_atTop_iff_nat 1).2 e).const_mul 3)).add (e.const_mul 2)
    obtain ⟨J2,h2⟩ := eventually_atTop.1 (s.eventually (gt_mem_nhds (half_pos d0)))
    refine ⟨max J1 J2,fun j hj => gg_any (abs_psi _ _) d0.le d2 fun v hv => ?_⟩
    have a := Op.part_near hv j
    have b := h1 j (le_of_max_le_left hj) v.1 ⟨v.1,rfl⟩
    have c := h2 j (le_of_max_le_right hj)
    have := abs_sub_le (Tr.F j v) (psi j (Col v.1)) (mr j)
    linarith
  have close : ∀ δ > 0, δ ≤ 2 → ∃ J, ∀ i ≥ J, ∀ j ≥ J, |mr i-mr j| ≤ 2*δ := by
    intro δ d0 d2
    obtain ⟨J,hJ⟩ := near δ d0 d2
    refine ⟨J,fun i hi j hj => lin (C := 8*2^i+8*2^j) fun n => ?_⟩
    have a := hJ i hi 0 n
    have b := hJ j hj 0 n
    have e : (mr i-mr j)*n = (gg (mr j) (0+n)-gg (mr j) 0)-(gg (mr i) (0+n)-gg (mr i) 0) := by
      unfold gg; push_cast; ring
    have := abs_sub (gg (mr j) (0+n)-gg (mr j) 0) (gg (mr i) (0+n)-gg (mr i) 0)
    rw [← e,abs_mul,Nat.abs_cast] at this
    linarith
  obtain ⟨m,hm⟩ := cauchySeq_tendsto_of_complete (u := mr) (Metric.cauchySeq_iff'.2 fun ε e0 => by
    obtain ⟨J,hJ⟩ := close (min (ε/4) 2) (by positivity) (min_le_right _ _)
    refine ⟨J,fun n hn => ?_⟩
    rw [Real.dist_eq]
    have := hJ n hn J le_rfl
    linarith [min_le_left (ε/4) 2])
  refine ⟨m,hm,fun r r0 => ?_⟩
  set δ := min (r/2) 2 with hδ
  have d0 : 0 < δ := by positivity
  have dr : δ ≤ r/2 := min_le_left _ _
  obtain ⟨J1,h1⟩ := near δ d0 (min_le_right _ _)
  obtain ⟨J2,h2⟩ := close δ d0 (min_le_right _ _)
  set j := max J1 J2
  have lim : |m-mr j| ≤ 2*δ := le_of_tendsto ((hm.sub_const (mr j)).abs)
    (eventually_atTop.2 ⟨J2,fun i hi => h2 i hi j (le_max_right _ _)⟩)
  obtain ⟨N,hN⟩ := exists_nat_ge (8*2^j/δ)
  refine ⟨N+1,fun n hn a => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [count_dd a n (by omega),abs_div,abs_of_pos (show (0:ℝ) < 2*n by positivity),
    div_le_iff₀ (by positivity)]
  have b := h1 j (le_max_left _ _) a n
  have e : gg m (a+n)-gg m a = (gg (mr j) (a+n)-gg (mr j) a)-(m-mr j)*n := by unfold gg; push_cast; ring
  have t := abs_sub (gg (mr j) (a+n)-gg (mr j) a) ((m-mr j)*n)
  rw [← e,abs_mul,Nat.abs_cast] at t
  have u := (div_le_iff₀ d0).1 (hN.trans (Nat.cast_le.2 (show N ≤ n by omega)))
  have v := mul_le_mul_of_nonneg_right lim n0.le
  have w := mul_le_mul_of_nonneg_right dr n0.le
  linarith

lemma om_of (hE : Ez) : Tendsto om atTop (𝓝 0) := by
  have e := hE.eta
  refine squeeze_zero om_nonneg six_two ?_
  have := (((e.const_mul 5).add (((tendsto_add_atTop_iff_nat 1).2 e).const_mul 5))).add
    (((tendsto_add_atTop_iff_nat 2).2 e).const_mul 2)
  simp only [mul_zero,add_zero] at this
  exact this

/-- **Proposition 5.** -/
theorem prop_five (hE : Ez) (hK : PL.Morphic k) : ∃ φ : ℝ, FS.UFreq φ ∧ Irrational φ := by
  obtain ⟨m,_,u⟩ := five_cols hE (om_of hE) (Mor.columns_iff.1 hK)
  have i := (FS.lock_frequency u (Mor.morphic_iff.1 hK)).2.2
  exact ⟨_,u,by simpa using i.ratCast_sub (1:ℚ) |>.neg⟩

lemma CondF.ez (hF : CondF) : Ez := (Op.of_tail hF).zero Lc.Cut.ee_nonneg

/-- **Theorem 1.** -/
theorem theorem_one (hF : CondF) : (∃ φ : ℝ, Tendsto DB.q atTop (𝓝 φ) ∧ (φ = 1/2 ↔ ¬ PL.Morphic k)) ∧
    (PL.Morphic k → ∃ φ : ℝ, FS.UFreq φ ∧ Irrational φ) :=
  ⟨Op.theorem_one (Op.condA_of_F hF),prop_five hF.ez⟩

end Kol.Rm
