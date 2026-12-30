import XbGibbs

/-! exact-birth, Step 4: Gibbs' inequality with the guess of Step 3. -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Kol.Sr Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool}

/-- log L_n, cut off outside the possible values, so that it is bounded everywhere. -/
noncomputable def cl (n : ℕ) (x : ℤ → Bool) : ℝ := Real.log (max 1 (min (ln n x) (2^(n+1))))

lemma cl_eq (n : ℕ) (hx : x ∈ Xs) : cl n x = Real.log (ln n x) := by
  have a := one_le_ln n hx
  have b : ln n x ≤ 2^(n+1) := by
    rw [ln_eq n hx]
    have := Sr.Lty_two (kz n x)
    rw [length_kz] at this; exact_mod_cast this
  rw [cl,min_eq_left b,max_eq_right a]

lemma cl_meas (n : ℕ) : Measurable (cl n) :=
  (measurable_const.max ((measurable_ln n).min measurable_const)).log

lemma cl_bdd (n : ℕ) (x : ℤ → Bool) : |cl n x| ≤ Real.log (2^(n+1)) := by
  have q : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
  have a : 0 ≤ cl n x := Real.log_nonneg (le_max_left _ _)
  rw [abs_of_nonneg a]
  exact Real.log_le_log (by positivity) (max_le q (min_le_right _ _))

lemma cl_cpl (n : ℕ) (x : ℤ → Bool) : cl n (cpl x) = cl n x := by rw [cl,Es.ln_cpl]; rfl

lemma cl_int (n : ℕ) : ∫ x, cl n x ∂nu = Es.el n := by
  refine integral_congr_ae ?_
  filter_upwards [ae_Xs nu_mem] with x hx
  exact cl_eq n hx

lemma take_low (m e : ℕ) (x : ℤ → Bool) :
    (kz (m+e+12) x).take 13 = kz 12 (DD^[m+e] x) := Es.kz_take (m+e) 12 x
lemma take_mid (m e : ℕ) (x : ℤ → Bool) :
    (kz (m+e+12) x).take (e+12+1) = kz (e+12) (DD^[m] x) := by
  rw [show m+e+12 = m+(e+12) by ring]; exact Es.kz_take m (e+12) x
lemma Ix_mid (m e : ℕ) (x : ℤ → Bool) : Ix (m+e) 12 x = Ix e 12 (DD^[m] x) := by
  rw [Ix,Ix,add_comm m e,Function.iterate_add_apply]

/-- The guess is good inside the window, and never very bad. -/
lemma gs_in {m e : ℕ} {T : Set (List Bool)} {a η : ℝ} (h0 : 0 < η) (h1 : η < 1) (hx : x ∈ Xs)
    (hT : kz m x ∈ T) :
    (0 < gs m e T a η (Ix (m+e) 12 x) (KK m (m+e+12) x)) ∧
    (Win m e a x → -Real.log (gs m e T a η (Ix (m+e) 12 x) (KK m (m+e+12) x)) ≤
      -Real.log (1-η)+Rc (DD^[m+e] x)) ∧
    -Real.log (gs m e T a η (Ix (m+e) 12 x) (KK m (m+e+12) x)) ≤ -Real.log η+13*Real.log 2 := by
  have hw := Es.it_Xs' (m+e) hx
  have li : Ix (m+e) 12 x < Lty (kz 12 (DD^[m+e] x)) := (tc_eq 12 hw).2
  have l2 := Sr.Lty_two (kz 12 (DD^[m+e] x))
  rw [length_kz] at l2
  have e1 : gs m e T a η (Ix (m+e) 12 x) (KK m (m+e+12) x) =
      g1 (MM (kz 12 (DD^[m+e] x))) (Lty (kz 12 (DD^[m+e] x)))
        (i0 m (m+e) 12 a (KK m (m+e+12) x)) η (Ix (m+e) 12 x) := by
    have k1 : (KK m (m+e+12) x).1.1 ∈ T := hT
    have k2 : (KK m (m+e+12) x).2.take 13 = kz 12 (DD^[m+e] x) := take_low m e x
    rw [gs,ite_eq_left k1,k2,ite_eq_left li]
  rw [e1]
  set n := Lty (kz 12 (DD^[m+e] x)) with hn
  set M := MM (kz 12 (DD^[m+e] x)) with hM
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have η1 : 0 < 1-η := by linarith
  have low : η/n ≤ g1 M n (i0 m (m+e) 12 a (KK m (m+e+12) x)) η (Ix (m+e) 12 x) := by
    unfold g1
    have : 0 ≤ (1-η)*((if i0 m (m+e) 12 a (KK m (m+e+12) x) ≤ Ix (m+e) 12 x ∧
      Ix (m+e) 12 x < i0 m (m+e) 12 a (KK m (m+e+12) x)+M then (nr n M (Ix (m+e) 12 x):ℝ)
        else 0)/n) := by split_ifs <;> positivity
    linarith
  have p := div_pos h0 n0
  refine ⟨p.trans_le low,fun w => ?_,?_⟩
  · have r0 : (0:ℝ) < nr n M (Ix (m+e) 12 x) := by exact_mod_cast nr_pos (M := M) li
    have q : (1-η)*((nr n M (Ix (m+e) 12 x):ℝ)/n) ≤
        g1 M n (i0 m (m+e) 12 a (KK m (m+e+12) x)) η (Ix (m+e) 12 x) := by
      have w' : i0 m (m+e) 12 a (KK m (m+e+12) x) ≤ Ix (m+e) 12 x ∧
        Ix (m+e) 12 x < i0 m (m+e) 12 a (KK m (m+e+12) x)+M := w
      rw [g1,ite_eq_left w']; linarith
    have := Real.log_le_log (by positivity) q
    rw [Real.log_mul η1.ne' (by positivity),Real.log_div r0.ne' n0.ne'] at this
    have r : Rc (DD^[m+e] x) = Real.log n-Real.log (nr n M (Ix (m+e) 12 x)) :=
      Real.log_div n0.ne' r0.ne'
    rw [r]; linarith
  · have q := Real.log_le_log p low
    rw [Real.log_div h0.ne' n0.ne'] at q
    have t : Real.log n ≤ Real.log (2^13) := Real.log_le_log n0 (by exact_mod_cast l2)
    rw [Real.log_pow] at t; push_cast at t; linarith

lemma gs_out {m e : ℕ} {T : Set (List Bool)} {a η : ℝ} (hx : x ∈ Xs) (hT : kz m x ∉ T) :
    (0 < gs m e T a η (Ix (m+e) 12 x) (KK m (m+e+12) x)) ∧
    -Real.log (gs m e T a η (Ix (m+e) 12 x) (KK m (m+e+12) x)) =
      cl (e+12) (DD^[m] x)-cl e (DD^[m] x) := by
  have hy := Es.it_Xs' m hx
  have e1 : gs m e T a η (Ix (m+e) 12 x) (KK m (m+e+12) x) =
      ln e (DD^[m] x)/ln (e+12) (DD^[m] x) := by
    have k1 : (KK m (m+e+12) x).1.1 ∉ T := hT
    have k2 : (KK m (m+e+12) x).2.take (e+12+1) = kz (e+12) (DD^[m] x) := take_mid m e x
    rw [gs,ite_eq_right k1,k2,Ix_mid,qr_self e 12 hy]
  have p1 := ln_pos e hy
  have p2 := ln_pos (e+12) hy
  rw [e1,cl_eq _ hy,cl_eq _ hy,Real.log_div p1.ne' p2.ne']
  exact ⟨div_pos p1 p2,by ring⟩

lemma Win_meas (m e : ℕ) (a : ℝ) : MeasurableSet {x | ¬Win m e a x} := by
  have f := (fm_Ix (m+e) 12).pair (fm_KK m (m+e+12))
  have := f.set {q | ¬(i0 m (m+e) 12 a q.2 ≤ q.1 ∧ q.1 < i0 m (m+e) 12 a q.2+MM (q.2.2.take 13))}
  convert this using 1
  ext x
  change ¬Win m e a x ↔ ¬(_ ∧ Ix (m+e) 12 x < _+MM ((kz (m+e+12) x).take 13))
  rw [take_low]; rfl

lemma Rc_nonneg (hx : x ∈ Xs) : 0 ≤ Rc x := by
  have li := (tc_eq 12 hx).2
  have a := nr_pos (M := MM (kz 12 x)) li
  refine Real.log_nonneg ((one_le_div (by exact_mod_cast a)).2 ?_)
  exact_mod_cast nr_le _ _ _

/-- **Steps 3 and 4.** T is any set of types of the m-cell; outside the window the guess costs a
constant. -/
theorem gibbs_step (m e : ℕ) (T : Set (List Bool)) (a : ℝ) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    BB m (m+e+12)-BB m (m+e) ≤
      nu.real {x | kz m x ∈ T}*(12*Real.log (3/2)-Real.log 2/50-Real.log (1-η))+
      nu.real {x | kz m x ∈ T ∧ ¬Win m e a x}*(-Real.log η+13*Real.log 2)+
      (1-nu.real {x | kz m x ∈ T})*(Es.el (e+12)-Es.el e) := by
  have := MX.prob nu_mem
  have mT : MeasurableSet {x | kz m x ∈ T} := (fm_kz m).set T
  have mW : MeasurableSet {x | kz m x ∈ T ∧ ¬Win m e a x} := mT.inter (Win_meas m e a)
  rw [BB_last 12 (Nat.le_add_right m e)]
  have pos : ∀ᵐ x ∂nu, 0 < gs m e T a η (Ix (m+e) 12 x) (KK m (m+e+12) x) := by
    filter_upwards [ae_Xs nu_mem] with x hx
    by_cases h : kz m x ∈ T
    · exact (gs_in h0 h1 hx h).1
    · exact (gs_out hx h).1
  refine (cond_gibbs (fm_Ix (m+e) 12) (fm_KK m (m+e+12)) (s := gs m e T a η)
    (fun i j => gs_nonneg h0.le h1.le i j) (S := Finset.range (2^(12+1)))
    (fun x => Finset.mem_range.2 (tc_lt 12 _)) (gs_sum h0.le h1.le) pos).trans ?_
  let F1 : (ℤ → Bool) → ℝ := fun y => -Real.log (1-η)+Rc (DD^[e] y)
  let F2 : (ℤ → Bool) → ℝ := fun y => cl (e+12) y-cl e y
  have mF1 : Measurable F1 := measurable_const.add (Rc_meas.comp (measurable_DD.iterate e))
  have mF2 : Measurable F2 := (cl_meas _).sub (cl_meas _)
  obtain ⟨C,hC⟩ := Rc_bdd
  have b1 (y) : |F1 y| ≤ |-Real.log (1-η)|+C := (abs_add_le _ _).trans (add_le_add_right (hC _) _)
  have b2 (y) : |F2 y| ≤ Real.log (2^(e+12+1))+Real.log (2^(e+1)) :=
    (abs_sub _ _).trans (add_le_add (cl_bdd _ y) (cl_bdd _ y))
  have ci (e : ℕ) (y : ℤ → Bool) : Rc (DD^[e] (cpl y)) = Rc (DD^[e] y) := by
    cases e with
    | zero => exact Rc_cpl y
    | succ e => rw [Es.it_cpl]
  have c1 (y) : F1 (cpl y) = F1 y := by change _+_ = _+_; rw [ci]
  have c2 (y) : F2 (cpl y) = F2 y := by change _-_ = _-_; rw [cl_cpl,cl_cpl]
  have m1 := mF1.comp (measurable_DD.iterate m)
  have m2 := mF2.comp (measurable_DD.iterate m)
  have i1 : Integrable (fun x => F1 (DD^[m] x)) nu :=
    .of_bound m1.aestronglyMeasurable _ (.of_forall fun x => b1 _)
  have i2 : Integrable (fun x => F2 (DD^[m] x)) nu :=
    .of_bound m2.aestronglyMeasurable _ (.of_forall fun x => b2 _)
  let L := -Real.log η+13*Real.log 2
  have hL : 0 ≤ L := by
    have := Real.log_neg h0 h1
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    change 0 ≤ _+_; linarith
  let A := {x | kz m x ∈ T}
  let W := {x | kz m x ∈ T ∧ ¬Win m e a x}
  have j1 : Integrable (A.indicator fun x => F1 (DD^[m] x)) nu := i1.indicator mT
  have j2 : Integrable (Aᶜ.indicator fun x => F2 (DD^[m] x)) nu := i2.indicator mT.compl
  have j3 : Integrable (W.indicator fun _ => L) nu := (integrable_const L).indicator mW
  have le : ∫ x, -Real.log (gs m e T a η (Ix (m+e) 12 x) (KK m (m+e+12) x)) ∂nu ≤
      ∫ x, (A.indicator (fun x => F1 (DD^[m] x)) x+W.indicator (fun _ => L) x)+
        Aᶜ.indicator (fun x => F2 (DD^[m] x)) x ∂nu := by
    refine integral_mono_ae (((fm_Ix (m+e) 12).pair (fm_KK m (m+e+12))).integrable
      fun q => -Real.log (gs m e T a η q.1 q.2)) ((j1.add j3).add j2) ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    change -Real.log (gs m e T a η (Ix (m+e) 12 x) (KK m (m+e+12) x)) ≤ _
    have it : DD^[e] (DD^[m] x) = DD^[m+e] x := by rw [← Function.iterate_add_apply,add_comm]
    by_cases h : kz m x ∈ T
    · have g := gs_in (e := e) (a := a) h0 h1 hx h
      have q1 : A.indicator (fun x => F1 (DD^[m] x)) x = -Real.log (1-η)+Rc (DD^[m+e] x) := by
        rw [indicator_of_mem (s := A) h]; change _+Rc (DD^[e] (DD^[m] x)) = _; rw [it]
      have q2 : Aᶜ.indicator (fun x => F2 (DD^[m] x)) x = 0 :=
        indicator_of_notMem (s := Aᶜ) (fun q => q h) _
      rw [q1,q2,add_zero]
      by_cases w : Win m e a x
      · rw [indicator_of_notMem (s := W) (fun q => q.2 w),add_zero]; exact g.2.1 w
      · rw [indicator_of_mem (s := W) ⟨h,w⟩]
        have r := Rc_nonneg (Es.it_Xs' (m+e) hx)
        have l : Real.log (1-η) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
        have := g.2.2
        change _ ≤ _+(-Real.log η+13*Real.log 2); linarith
    · have g := gs_out (e := e) (a := a) (η := η) hx h
      rw [indicator_of_notMem (s := A) h,indicator_of_notMem (s := W) (fun q => h q.1),
        indicator_of_mem (s := Aᶜ) h,g.2]
      simp [F2]
  refine le.trans ?_
  have k1 : ∫ x, A.indicator (fun x => F1 (DD^[m] x)) x ∂nu ≤
      nu.real A*(12*Real.log (3/2)-Real.log 2/50-Real.log (1-η)) := by
    rw [integral_indicator mT]
    refine (int_indep m T mF1 ⟨_,b1⟩ c1).trans_le (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
    have ir : Integrable (fun y => Rc (DD^[e] y)) nu :=
      .of_bound (Rc_meas.comp (measurable_DD.iterate e)).aestronglyMeasurable C (.of_forall fun x => hC _)
    change ∫ y, -Real.log (1-η)+Rc (DD^[e] y) ∂nu ≤ _
    rw [integral_add (integrable_const _) ir,iter_mean e Rc_meas ⟨C,hC⟩ Rc_cpl]
    have := Rc_mean
    simp only [integral_const,probReal_univ,one_smul]; linarith
  have k2 : ∫ x, Aᶜ.indicator (fun x => F2 (DD^[m] x)) x ∂nu =
      (1-nu.real A)*(Es.el (e+12)-Es.el e) := by
    rw [integral_indicator mT.compl]
    refine (int_indep m Tᶜ mF2 ⟨_,b2⟩ c2).trans ?_
    have z : nu.real {x | kz m x ∈ Tᶜ} = 1-nu.real A := probReal_compl_eq_one_sub mT
    have cb (n : ℕ) : Integrable (cl n) nu :=
      .of_bound (cl_meas n).aestronglyMeasurable _ (.of_forall (cl_bdd n))
    rw [z]; congr 1
    change ∫ y, cl (e+12) y-cl e y ∂nu = _
    rw [integral_sub (cb _) (cb _),cl_int,cl_int]
  have k3 : ∫ x, W.indicator (fun _ => L) x ∂nu = nu.real W*L := by
    rw [integral_indicator_const _ mW,smul_eq_mul]
  have j13 : Integrable (fun x => A.indicator (fun x => F1 (DD^[m] x)) x+W.indicator (fun _ => L) x) nu :=
    j1.add j3
  rw [integral_add j13 j2,integral_add j1 j3,k2,k3]
  change _ ≤ nu.real A*_+nu.real W*L+(1-nu.real A)*_
  linarith

end Kol.Xb
#print axioms Kol.Xb.gibbs_step
