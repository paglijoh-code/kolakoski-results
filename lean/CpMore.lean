import CpTwo
import CpThree

/-! two-copies: Lemma D, the error of a guess, copies of copies, and the exchange of letters. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl)

/-- The probability that the j-th length ℓ_j is the first odd one, for independent fair first letters. -/
noncomputable def Pj : ℕ → List Bool → ℝ
  | 0, V => if V.length.bodd then 1 else 0
  | j+1, V => if V.length.bodd then 0 else (Pj j (E false V)+Pj j (E true V))/2

lemma pj_nonneg (j : ℕ) : ∀ V, 0 ≤ Pj j V := by
  induction j with
  | zero => intro V; rw [Pj]; split_ifs <;> norm_num
  | succ j ih =>
    intro V; rw [Pj]; split_ifs
    · exact le_rfl
    · linarith [ih (E false V),ih (E true V)]

/-- **Lemma D.** If 2^(k+1) does not divide the letter sum of V, then Σ_{j ≤ 2k+1} 2^⌊j/2⌋ Pr(J = j) ≥ 1. -/
theorem lemma_d (k : ℕ) : ∀ V : List Bool, ¬ 2^(k+1) ∣ valsum V →
    1 ≤ ∑ j ∈ Finset.range (2*k+2), (2:ℝ)^(j/2)*Pj j V := by
  have pos (n : ℕ) (V : List Bool) (j : ℕ) (h : j < n) :
      (2:ℝ)^(j/2)*Pj j V ≤ ∑ j ∈ Finset.range n, (2:ℝ)^(j/2)*Pj j V :=
    Finset.single_le_sum (f := fun j => (2:ℝ)^(j/2)*Pj j V)
      (fun j _ => mul_nonneg (by positivity) (pj_nonneg _ _)) (Finset.mem_range.2 h)
  have odd0 (n : ℕ) (V : List Bool) (hn : 2 ≤ n) (h : V.length.bodd = true ∨ (valsum V).bodd = true) :
      1 ≤ ∑ j ∈ Finset.range n, (2:ℝ)^(j/2)*Pj j V := by
    by_cases o : V.length.bodd = true
    · exact le_trans (by simp [Pj,o]) (pos n V 0 (by omega))
    · exact le_trans (by simp [Pj,o,len_E,h.resolve_left o]) (pos n V 1 (by omega))
  induction k with
  | zero =>
    intro V d
    refine odd0 _ V le_rfl (Or.inr ?_)
    by_contra c; exact d (by simpa using bodd_two.1 (by simpa using c))
  | succ k ih =>
    intro V d
    by_cases o : V.length.bodd = true ∨ (valsum V).bodd = true
    · exact odd0 _ V (by omega) o
    push Not at o
    have o1 : V.length.bodd = false := by simpa using o.1
    have o2 : (valsum V).bodd = false := by simpa using o.2
    have good b : 1 ≤ ∑ j ∈ Finset.range (2*k+2), (2:ℝ)^(j/2)*(Pj j (E b (E false V))+Pj j (E b (E true V))) := by
      simp only [mul_add,Finset.sum_add_distrib]
      have t := val_two o2 b
      have n a : 0 ≤ ∑ j ∈ Finset.range (2*k+2), (2:ℝ)^(j/2)*Pj j (E b (E a V)) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (pj_nonneg _ _)
      by_cases x : 2^(k+1) ∣ valsum (E b (E false V))
      · by_cases y : 2^(k+1) ∣ valsum (E b (E true V))
        · have w : 2^(k+1+1) ∣ 9*valsum V := by
            rw [← t,pow_succ']; exact Nat.mul_dvd_mul_left 2 (Nat.dvd_add x y)
          exact absurd ((Nat.Coprime.pow_left (k+1+1) (by decide : Nat.Coprime 2 9)).dvd_of_dvd_mul_left w) d
        · linarith [ih _ y,n false]
      · linarith [ih _ x,n true]
    have st j : (2:ℝ)^((j+2)/2)*Pj (j+2) V = ((2:ℝ)^(j/2)*(Pj j (E false (E false V))+Pj j (E false (E true V)))+
        (2:ℝ)^(j/2)*(Pj j (E true (E false V))+Pj j (E true (E true V))))/2 := by
      rw [show (j+2)/2 = j/2+1 by omega,Pj,o1,Pj,Pj,len_E,len_E,o2]
      simp only [Bool.false_eq_true,ite_false,pow_succ]; ring
    rw [show 2*(k+1)+2 = 2*k+2+2 by ring,Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [show ∀ j, j+1+1 = j+2 from fun _ => rfl,st]
    have e : ∑ j ∈ Finset.range (2*k+2), ((2:ℝ)^(j/2)*(Pj j (E false (E false V))+Pj j (E false (E true V)))+
        (2:ℝ)^(j/2)*(Pj j (E true (E false V))+Pj j (E true (E true V))))/2 =
        (∑ j ∈ Finset.range (2*k+2), (2:ℝ)^(j/2)*(Pj j (E false (E false V))+Pj j (E false (E true V)))+
          ∑ j ∈ Finset.range (2*k+2), (2:ℝ)^(j/2)*(Pj j (E true (E false V))+Pj j (E true (E true V))))/2 := by
      rw [← Finset.sum_div,Finset.sum_add_distrib]
    rw [e]
    have u0 := mul_nonneg (show (0:ℝ) ≤ 2^(0/2) by positivity) (pj_nonneg 0 V)
    have u1 := mul_nonneg (show (0:ℝ) ≤ 2^((0+1)/2) by positivity) (pj_nonneg (0+1) V)
    linarith [good false,good true]

/-- **What the bound excludes.** Let r be a rule for the index (it changes at almost every step), and let g
be a guess that takes equal values at the copies of x₀…x_{n−1}. Then o(n) is at most twice the probability of
an error. -/
theorem guess {r g : (ℤ → Bool) → Bool} (hr : Measurable r) (hg : Measurable g)
    (r1 : ∀ᵐ x ∂nu, r (zsh 1 x) = !r x) (n : ℕ)
    (g1 : ∀ k, ∀ᵐ x ∂nu, g (zsh (tm (pw n) k x) x) = g x) : om n ≤ 2*nu.real {x | g x ≠ r x} := by
  have := MX.prob nu_mem
  have mE : MeasurableSet {x | g x ≠ r x} := (measurableSet_eq_fun hg hr).compl
  have all : ∀ᵐ x ∂nu, ∀ j : ℕ, r (zsh j x) = (r x ^^ j.bodd) := by
    have s : ∀ᵐ x ∂nu, ∀ j : ℕ, r (zsh 1 (zsh j x)) = !r (zsh j x) :=
      ae_all_iff.2 fun j => (mp_zsh nu_mem j).quasiMeasurePreserving.ae r1
    filter_upwards [s] with x h j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : zsh ((j+1:ℕ):ℤ) x = zsh 1 (zsh j x) := by
        funext i; simp only [zsh]; congr 1; push_cast; ring
      rw [e,h,ih,Nat.bodd_succ]; cases r x <;> cases j.bodd <;> rfl
  have b (k : ℕ) : nu.real (Od pI (pw n) k) ≤ 2*nu.real {x | g x ≠ r x} := by
    have mp := rk_mp (cl_pw n) nu_mem (fun _ => k)
    have le : (Od pI (pw n) k : Set _) ≤ᵐ[nu] ({x | g x ≠ r x} ∪ Rk (pw n) (fun _ => k) ⁻¹' {x | g x ≠ r x} : Set _) := by
      filter_upwards [all,g1 k] with x a q (o : lb pI (tm (pw n) k x) x = true)
      rw [lb_index] at o
      have z := a (tm (pw n) k x)
      rw [o] at z
      by_cases c : g x = r x
      · refine Or.inr (show g (zsh _ x) ≠ r (zsh _ x) from ?_)
        rw [q,z,c]; cases r x <;> simp
      · exact Or.inl c
    have := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae le)).trans (measureReal_union_le _ _)
    have e : nu.real (Rk (pw n) (fun _ => k) ⁻¹' {x | g x ≠ r x}) = nu.real {x | g x ≠ r x} :=
      congrArg ENNReal.toReal (mp.measure_preimage mE.nullMeasurableSet)
    rw [e] at this
    change nu.real _ ≤ _ at this
    linarith
  refine le_of_tendsto (am_oo (cl_pw n)) (Eventually.of_forall fun K => ?_)
  rw [Am]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (mul_nonneg (by norm_num) measureReal_nonneg) ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => b k).trans (le_of_eq ?_)
  rw [Finset.card_range,nsmul_eq_mul,mul_comm]

/-- Every such guess is wrong with probability at least ½·n^(−1.021), for all large n. -/
theorem guess_a : ∀ᶠ n : ℕ in atTop, ∀ r g : (ℤ → Bool) → Bool, Measurable r → Measurable g →
    (∀ᵐ x ∂nu, r (zsh 1 x) = !r x) → (∀ k, ∀ᵐ x ∂nu, g (zsh (tm (pw n) k x) x) = g x) →
    (n:ℝ)^(-1.021:ℝ)/2 ≤ nu.real {x | g x ≠ r x} := by
  filter_upwards [two_a] with n h r g hr hg r1 g1
  linarith [guess hr hg r1 n g1]

/-- Every such guess is wrong with probability at least ½·n^(−0.475), for infinitely many n. -/
theorem guess_b : ∃ᶠ n : ℕ in atTop, ∀ r g : (ℤ → Bool) → Bool, Measurable r → Measurable g →
    (∀ᵐ x ∂nu, r (zsh 1 x) = !r x) → (∀ k, ∀ᵐ x ∂nu, g (zsh (tm (pw n) k x) x) = g x) →
    (n:ℝ)^(-0.475:ℝ)/2 ≤ nu.real {x | g x ≠ r x} := by
  refine two_b'.mono fun n h r g hr hg r1 g1 => ?_
  linarith [guess hr hg r1 n g1]

/-- **Remark in A2.** The distance t_{k+l} − t_k has the law of t_l. -/
theorem copy_law {c : (ℤ → Bool) → List Bool} (hc : Cl c) (k l : ℕ) (s : Set ℕ) :
    nu.real {x | tm c (k+l) x-tm c k x ∈ s} = nu.real {x | tm c l x ∈ s} := by
  have mp := rk_mp hc nu_mem (fun _ => k)
  have m : MeasurableSet {x | tm c l x ∈ s} := measurable_tm hc l (show MeasurableSet s from trivial)
  refine Eq.trans ?_ (congrArg ENNReal.toReal (mp.measure_preimage m.nullMeasurableSet))
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [ae_rc hc nu_mem] with x h
  change (tm c (k+l) x-tm c k x ∈ s) ↔ tm c l (zsh (tm c k x) x) ∈ s
  rw [tm_add h k l,Nat.add_sub_cancel_left]

/-- **A6, the exchange of letters.** The differences (1,0) and (1,1) of the labels have the same probability. -/
theorem exchange (n k : ℕ) : nu.real {x | zl (tm (pw n) k x) x = (true,false)} =
    nu.real {x | zl (tm (pw n) k x) x = (true,true)} := by
  have wc (x : ℤ → Bool) (a : ℤ) (l : ℕ) : wd (cpl x) a l = (wd x a l).map (!·) := by
    simp only [wd,List.map_ofFn]; rfl
  have sc (e : ℤ) (x : ℤ → Bool) : zsh e (cpl x) = cpl (zsh e x) := rfl
  have nc (x : ℤ → Bool) : tm (pw n) k (cpl x) = tm (pw n) k x := by
    rw [tm,tm]
    congr 1; funext j
    simp only [sc,pw,wc]
    exact propext ((List.map_injective_iff.2 (fun a b => by cases a <;> cases b <;> simp)).eq_iff)
  have lc (j : ℕ) (x : ℤ → Bool) : (ls j (cpl x)).bodd = (j.bodd ^^ (ls j x).bodd) := by
    have a : ls j (cpl x)+ls j x = 3*j := by
      rw [ls,ls,← Finset.sum_add_distrib,Finset.sum_congr rfl fun i _ =>
        show val (cpl x (i:ℕ))+val (x (i:ℕ)) = 3 by change val (!x (i:ℕ))+val (x (i:ℕ)) = 3; cases x (i:ℕ) <;> rfl]
      rw [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm]
    have := congrArg Nat.bodd a
    rw [Nat.bodd_add,Nat.bodd_mul] at this
    revert this
    cases (ls j (cpl x)).bodd <;> cases (ls j x).bodd <;> cases j.bodd <;> simp
  have m : MeasurableSet {x | zl (tm (pw n) k x) x = (true,false)} := by
    have : {x | zl (tm (pw n) k x) x = (true,false)} = Od pI (pw n) k ∩ (Od pS (pw n) k)ᶜ := by
      ext x
      change zl _ x = _ ↔ lb pI _ x = true ∧ ¬ lb pS _ x = true
      rw [zl_lb]; simp
    rw [this]; exact (meas_od _ (cl_pw n) k).inter (meas_od _ (cl_pw n) k).compl
  conv_lhs => rw [← nu_cpl]
  rw [map_measureReal_apply measurable_cpl m]
  congr 1; ext x
  change zl (tm (pw n) k (cpl x)) (cpl x) = _ ↔ zl _ x = _
  rw [nc,zl,zl,lc]
  cases (tm (pw n) k x).bodd <;> cases (ls (tm (pw n) k x) x).bodd <;> simp
end Kol.Cp
