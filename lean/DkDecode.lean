import DkGrow

/-! dekking-law, Lemma 6.2 (a window determines the address of its middle) and Lemma 6.3 (neighbouring
tiles). -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open scoped ENNReal
variable {x y : ℤ → Bool} {η : Law}

/-- The left end of the k-th h-tile to the right of the one that contains 0. -/
def En : ℕ → (ℤ → Bool) → ℤ → ℤ
  | 0,_,k => k
  | h+1,x,k => st x+rs (hd x) (En h (DD x) k)

lemma En_zero (h : ℕ) (x : ℤ → Bool) : En h x 0 = tl h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [En,ih]; rfl
lemma En_one (h : ℕ) (x : ℤ → Bool) : En h x 1 = th h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [En,ih]; rfl
lemma En_mono (h : ℕ) (hx : x ∈ Xs) : StrictMono (En h x) := by
  induction h generalizing x with
  | zero => exact fun _ _ k => k
  | succ h ih =>
    have hN := noTri_of_mem_Xs hx
    intro i j ij
    have := strictMono_rs (noTri_hd hN) (isRS_hd hN) (ih (DD_mem_Xs hx) ij)
    unfold En; omega
lemma En_add (h : ℕ) (hx : x ∈ Xs) (k : ℤ) (n : ℕ) : En h x k+n ≤ En h x (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := En_mono h hx (show k+n < k+(n+1:ℕ) by omega)
    push_cast at *; omega
lemma En_zsh (h : ℕ) (hx : x ∈ Xs) {z i : ℤ} (hz : En h x i ≤ z ∧ z < En h x (i+1)) (k : ℤ) :
    En h (zsh z x) k = En h x (i+k)-z := by
  induction h generalizing x z with
  | zero => unfold En at *; omega
  | succ h ih =>
    have hN := noTri_of_mem_Xs hx
    obtain ⟨j,hj⟩ := exists_inRun hN z
    have sm := strictMono_rs (noTri_hd hN) (isRS_hd hN)
    have a : En h (DD x) i ≤ j := by
      by_contra! g
      have := sm.monotone (show j+1 ≤ En h (DD x) i by omega)
      have := hj.2; unfold En at hz; omega
    have b : j < En h (DD x) (i+1) := by
      by_contra! g
      have := sm.monotone g
      have := hj.1; unfold En at hz; omega
    unfold En
    rw [hj.st_eq hN,hj.hd_eq hN,hj.DD_eq hN,ih (DD_mem_Xs hx) ⟨a,b⟩,
      rs_shift (noTri_hd hN) (isRS_hd hN),add_sub_cancel]
    ring
lemma measurable_En (h : ℕ) (k : ℤ) : Measurable fun x => En h x k := by
  induction h with
  | zero => exact measurable_const
  | succ h ih => exact measurable_st.add (measurable_at (F := fun p x => rs (hd x) p)
      (fun p => (measurable_rs p).comp measurable_hd) (ih.comp measurable_DD))

/-! ### Decoding -/
lemma rs_up {u v : ℤ → Bool} (hu : NoTri u) (hv : NoTri v) (u0 : IsRS u 0) (v0 : IsRS v 0) {c d : ℤ}
    (hc : c ≤ 0) (h : ∀ z, c ≤ z → z ≤ d → u z = v z) (k : ℕ) (hk : rs u k ≤ d) : rs v k = rs u k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have l := rs_lt_succ hu u0 k
    push_cast at *
    have n := rs_nonneg hu u0 k
    rw [rs_succ hv v0,rs_succ hu u0,ih (by omega),nxt,nxt,h _ (by omega) (by omega),
      h _ (by omega) (by omega)]
lemma rs_down {u v : ℤ → Bool} (hu : NoTri u) (hv : NoTri v) (u0 : IsRS u 0) (v0 : IsRS v 0) {c d : ℤ}
    (hd : -1 ≤ d) (h : ∀ z, c ≤ z → z ≤ d → u z = v z) (k : ℕ) (hk : c+1 ≤ rs u (-(k:ℤ))) :
    rs v (-(k:ℤ)) = rs u (-(k:ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : -((k+1:ℕ):ℤ) = -(k:ℤ)-1 := by push_cast; ring
    rw [e] at hk ⊢
    have l := rs_lt_succ hu u0 (-(k:ℤ)-1)
    rw [sub_add_cancel] at l
    have n : rs u (-(k:ℤ)) ≤ 0 := by
      have := (strictMono_rs hu u0).monotone (show -(k:ℤ) ≤ 0 by omega)
      rwa [rs_zero] at this
    rw [rs_pred hv v0,rs_pred hu u0,ih (by omega),prv,prv,h _ (by omega) (by omega),
      h _ (by omega) (by omega)]
lemma rs_same {u v : ℤ → Bool} (hu : NoTri u) (hv : NoTri v) (u0 : IsRS u 0) (v0 : IsRS v 0) {c d : ℤ}
    (hc : c ≤ 0) (hd : -1 ≤ d) (h : ∀ z, c ≤ z → z ≤ d → u z = v z) (k : ℤ) (a : c+1 ≤ rs u k)
    (b : rs u k+1 ≤ d) : Dz u k = Dz v k := by
  have e : rs v k = rs u k := by
    rcases Int.eq_nat_or_neg k with ⟨n,rfl | rfl⟩
    · exact rs_up hu hv u0 v0 hc h n (by omega)
    · exact rs_down hu hv u0 v0 hd h n a
  unfold Dz
  rw [e,h _ (by omega) (by omega),h _ (by omega) (by omega)]

/-- Three runs hold four letters. -/
lemma rs_three (hx : x ∈ Xs) (k : ℤ) : rs (hd x) k+4 ≤ rs (hd x) (k+3) := by
  have hN := noTri_of_mem_Xs hx
  have e := rs_succ_eq (noTri_hd hN) (isRS_hd hN)
  have t := noTri_of_mem_Xs (DD_mem_Xs hx) k
  have a := e k; have b := e (k+1); have c := e (k+2)
  rw [add_assoc] at b c
  change ¬ (Dz (hd x) k = Dz (hd x) (k+1) ∧ Dz (hd x) (k+1) = Dz (hd x) (k+2)) at t
  norm_num at b c
  rw [c,b,a]
  revert t
  cases Dz (hd x) k <;> cases Dz (hd x) (k+1) <;> cases Dz (hd x) (k+2) <;> simp [val] <;> omega

lemma decode_step (hx : x ∈ Xs) (hy : y ∈ Xs) {p q p' q' : ℤ} (h : ∀ z, p+4 ≤ z → z ≤ q-4 → x z = y z)
    (hp : InRun x p p') (hq : InRun x q q') (a : p'+4 ≤ 0) (b : 0 ≤ q'-4) :
    x 0 = y 0 ∧ st x = st y ∧ ∀ k, p'+4 ≤ k → k ≤ q'-4 → DD x k = DD y k := by
  have hN := noTri_of_mem_Xs hx
  have hM := noTri_of_mem_Xs hy
  have sm := (strictMono_rs (noTri_hd hN) (isRS_hd hN)).monotone
  have lo {k : ℤ} (hk : p'+4 ≤ k) : p+5 ≤ st x+rs (hd x) k := by
    have := rs_three hx (p'+1)
    have := sm (show p'+1+3 ≤ k by omega)
    have := hp.2; omega
  have up {k : ℤ} (hk : k ≤ q'-4) : st x+rs (hd x) k+1 ≤ q-4 := by
    have := rs_three hx (q'-3)
    rw [sub_add_cancel] at this
    have := sm (show k+1 ≤ q'-3 by omega)
    have := rs_lt_succ (noTri_hd hN) (isRS_hd hN) k
    have := hq.1; omega
  have l0 := lo a
  have u0 := up b
  rw [rs_zero] at l0 u0
  have s0 : -1 ≤ st x ∧ st x ≤ 0 := by rcases st_cases x with k | k <;> omega
  have e0 : x 0 = y 0 := h 0 (by omega) (by omega)
  have es : st x = st y := by unfold st; rw [e0,h (-1) (by omega) (by omega)]
  refine ⟨e0,es,fun k k1 k2 => ?_⟩
  have := lo k1
  have := up k2
  refine rs_same (noTri_hd hN) (noTri_hd hM) (isRS_hd hN) (isRS_hd hM) (c := p+4-st x) (d := q-4-st x)
    (by omega) (by omega) (fun z z1 z2 => ?_) k (by omega) (by omega)
  change x _ = y _
  rw [← es]; exact h _ (by omega) (by omega)

/-- **Lemma 6.2.** Here p lies left of three tiles that precede the tile of 0, and q right of three tiles
that follow it. -/
theorem decode (h : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) {p q : ℤ}
    (e : ∀ z, p+4 ≤ z → z ≤ q-4 → x z = y z) (hp : p < En h x (-3)) (hq : En h x 4 ≤ q) :
    x 0 = y 0 ∧ addr h x = addr h y := by
  induction h generalizing x y p q with
  | zero =>
    unfold En at hp hq
    exact ⟨e 0 (by omega) (by omega),funext fun i => i.elim0⟩
  | succ h ih =>
    have hN := noTri_of_mem_Xs hx
    have sm := strictMono_rs (noTri_hd hN) (isRS_hd hN)
    obtain ⟨p',hp'⟩ := exists_inRun hN p
    obtain ⟨q',hq'⟩ := exists_inRun hN q
    unfold En at hp hq
    have a : p' < En h (DD x) (-3) := by
      by_contra! g
      have := sm.monotone g
      have := hp'.1; omega
    have b : En h (DD x) 4 ≤ q' := by
      by_contra! g
      have := sm.monotone (show q'+1 ≤ En h (DD x) 4 by omega)
      have := hq'.2; omega
    have dx := DD_mem_Xs hx
    have a' := En_add h dx (-3) 3
    have b' := En_add h dx 1 3
    norm_num at a' b'
    rw [En_zero] at a'; rw [En_one] at b'
    have := tl_nonpos h dx
    have := th_pos h dx
    obtain ⟨e0,es,k⟩ := decode_step hx hy e hp' hq' (by omega) (by omega)
    obtain ⟨d0,dd⟩ := ih dx (DD_mem_Xs hy) k a b
    refine ⟨e0,?_⟩
    rw [addr_succ,addr_succ,dd,dig_eq_of hN (noTri_of_mem_Xs hy) es d0]

/-- The version of the note: x and y agree on [p,q]. -/
theorem decode' (h : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) {p q : ℤ}
    (e : ∀ z, p ≤ z → z ≤ q → x z = y z) (hp : p < En h x (-3)) (hq : En h x 4 ≤ q) :
    x 0 = y 0 ∧ addr h x = addr h y :=
  decode h hx hy (fun z a b => e z (by omega) (by omega)) hp hq

/-! ### Neighbours -/
/-- The length of the i-th h-tile to the right. -/
def gp (h : ℕ) (i : ℤ) (x : ℤ → Bool) : ℤ := En h x (i+1)-En h x i
lemma measurable_gp (h : ℕ) (i : ℤ) : Measurable (gp h i) := (measurable_En h _).sub (measurable_En h _)
lemma gp_pos (h : ℕ) (i : ℤ) (hx : x ∈ Xs) : 0 < gp h i x :=
  sub_pos.2 (En_mono h hx (lt_add_one i))
lemma ln_gp (h : ℕ) (x : ℤ → Bool) : ln h x = (gp h 0 x : ℝ) := by
  unfold ln gp; rw [zero_add,En_zero,En_one]

/-- **Lemma 6.3.** -/
theorem neighbour (hη : η ∈ MX) (h : ℕ) (i : ℤ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    η.real {x | ln h x ≤ a ∧ t < gp h i x} ≤ a/t := by
  classical
  have := hη.1
  set S : Set (ℤ → Bool) := {x | ln h x ≤ a ∧ t < gp h i x} with hS
  have mS : MeasurableSet S := (measurableSet_le (measurable_ln h) measurable_const).inter
    (measurableSet_lt measurable_const (g := fun x => ((gp h i x : ℤ) : ℝ))
      ((measurable_from_top (f := fun k : ℤ => (k:ℝ))).comp (measurable_gp h i)))
  let F (x : ℤ → Bool) (z : ℤ) : ℝ≥0∞ :=
    if x ∈ S ∧ En h x i ≤ z ∧ z < En h x (i+1) then (((gp h i x).toNat : ℕ) : ℝ≥0∞)⁻¹ else 0
  have mF (z : ℤ) : Measurable fun x => F x z := by
    refine Measurable.ite (mS.inter ((measurableSet_le (measurable_En h i) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_En h _)))) ?_ measurable_const
    exact (measurable_from_top (f := fun k : ℤ => (((k.toNat : ℕ) : ℝ≥0∞)⁻¹))).comp (measurable_gp h i)
  have out (x) (hx : x ∈ Xs) (xs : x ∈ S) : ∑' z, F x z = 1 := by
    have g := gp_pos h i hx
    rw [tsum_eq_sum (s := Finset.Ico (En h x i) (En h x (i+1))) (fun z hz => ite_eq_right fun k =>
      hz (Finset.mem_Ico.2 k.2)),Finset.sum_congr rfl fun z hz => ite_eq_left ⟨xs,Finset.mem_Ico.1 hz⟩,
      Finset.sum_const,Int.card_Ico,nsmul_eq_mul]
    change ((gp h i x).toNat : ℝ≥0∞)*_ = 1
    exact ENNReal.mul_inv_cancel (by simp; omega) (by simp)
  have inn (x) (hx : x ∈ Xs) : ∑' z, F (zsh (-z) x) z ≤ ENNReal.ofReal (a/t) := by
    have key (z : ℤ) (k : zsh (-z) x ∈ S ∧ En h (zsh (-z) x) i ≤ z ∧ z < En h (zsh (-z) x) (i+1)) :
        (En h x (-i) ≤ -z ∧ -z < En h x (-i+1)) ∧ (gp h (-i) x : ℝ) ≤ a := by
      have hy := zsh_mem_Xs hx (-z)
      have e := En_zsh h hy k.2
      rw [zsh_zsh,add_neg_cancel,zsh_zero] at e
      have e0 := e (-i); have e1 := e (-i+1)
      rw [add_neg_cancel] at e0
      rw [← add_assoc,add_neg_cancel,zero_add] at e1
      have p := tl_nonpos_th_pos h hy
      rw [← En_zero,← En_one] at p
      refine ⟨by omega,?_⟩
      have q := k.1.1
      rw [ln_gp] at q
      refine le_trans (le_of_eq ?_) q
      unfold gp; rw [e0,e1]; push_cast; ring
    have bd (z : ℤ) : F (zsh (-z) x) z ≤ if (En h x (-i) ≤ -z ∧ -z < En h x (-i+1)) ∧
        (gp h (-i) x : ℝ) ≤ a then (ENNReal.ofReal t)⁻¹ else 0 := by
      by_cases k : zsh (-z) x ∈ S ∧ En h (zsh (-z) x) i ≤ z ∧ z < En h (zsh (-z) x) (i+1)
      · rw [ite_eq_left (key z k)]
        change (if _ then _ else _) ≤ _
        rw [ite_eq_left k,ENNReal.inv_le_inv,← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        have q := k.1.2
        have : ((gp h i (zsh (-z) x)).toNat : ℤ) = gp h i (zsh (-z) x) :=
          Int.toNat_of_nonneg (gp_pos h i (zsh_mem_Xs hx _)).le
        have : ((gp h i (zsh (-z) x)).toNat : ℝ) = gp h i (zsh (-z) x) := by exact_mod_cast this
        rw [this]; exact q.le
      · change (if _ then _ else _) ≤ _
        rw [ite_eq_right k]; exact zero_le
    refine (tsum_le_tsum bd).trans ?_
    by_cases g : (gp h (-i) x : ℝ) ≤ a
    swap
    · simp [g]
    simp only [g,and_true]
    rw [tsum_eq_sum (s := Finset.Ioc (-En h x (-i+1)) (-En h x (-i))) (fun z hz => ite_eq_right fun k =>
      hz (Finset.mem_Ioc.2 (by omega)))]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal t)⁻¹ fun z _ => ?_).trans ?_
    · split_ifs
      · exact le_rfl
      · exact zero_le
    rw [Int.card_Ioc,nsmul_eq_mul,← ENNReal.ofReal_inv_of_pos ht,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),div_eq_mul_inv]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 ht.le))
    have e : (-En h x (-i)- -En h x (-i+1)).toNat = (gp h (-i) x).toNat := by
      congr 1; unfold gp; ring
    have : ((gp h (-i) x).toNat : ℤ) = gp h (-i) x := Int.toNat_of_nonneg (gp_pos h _ hx).le
    have : ((gp h (-i) x).toNat : ℝ) = gp h (-i) x := by exact_mod_cast this
    rw [e,this]; exact g
  have main : η S ≤ ENNReal.ofReal (a/t) := by
    calc η S = ∫⁻ x, S.indicator 1 x ∂η := (lintegral_indicator_one mS).symm
      _ ≤ ∫⁻ x, ∑' z, F x z ∂η := by
        refine lintegral_mono_ae ((ae_Xs hη).mono fun x hx => ?_)
        by_cases k : x ∈ S
        · rw [indicator_of_mem k,out x hx k]; exact le_rfl
        · rw [indicator_of_notMem k]; exact zero_le
      _ = ∑' z, ∫⁻ x, F x z ∂η := lintegral_tsum fun z => (mF z).aemeasurable
      _ = ∑' z, ∫⁻ x, F (zsh (-z) x) z ∂η :=
        tsum_congr fun z => ((mp_zsh hη (-z)).lintegral_comp (mF z)).symm
      _ = ∫⁻ x, ∑' z, F (zsh (-z) x) z ∂η :=
        (lintegral_tsum fun z => ((mF z).comp (mp_zsh hη (-z)).measurable).aemeasurable).symm
      _ ≤ ∫⁻ _, ENNReal.ofReal (a/t) ∂η := lintegral_mono_ae ((ae_Xs hη).mono inn)
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg ha ht.le) main

end Kol.Dk
#print axioms Kol.Dk.decode'
#print axioms Kol.Dk.neighbour
