import FLThree
import FLWord

/-! free-levels, Lemma 4: the letter band.

For an ergodic law ξ on X with e_j = mb (Palm^[j] ξ), |2 mb ξ − 3| ≤ 1/(2 e₁) − 1/(e₁ e₂ e₃).
Hence every law on X has letter frequencies between 0.4766 and 0.5234. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl Fx wd_Fx)
variable {ξ η : Law}

/-- The points with the right letter frequency. -/
def Typ (η : Law) : Set (ℤ → Bool) :=
  {x | x ∈ Xs ∧ Tendsto (fun n : ℕ => ((TT.wd x 0 n).count true : ℝ)/n) atTop (𝓝 (freq η))}

lemma count_wd (x : ℤ → Bool) (n : ℕ) : ((TT.wd x 0 n).count true : ℝ) =
    ∑ k ∈ Finset.range n, {x : ℤ → Bool | x 0 = true}.indicator (fun _ => (1:ℝ)) ((zsh 1)^[k] x) := by
  induction n with
  | zero => simp [TT.wd]
  | succ n ih =>
    rw [wd_succ,List.count_append,Nat.cast_add,ih,Finset.sum_range_succ]
    congr 1
    rw [zsh_one_iterate]
    have : zsh (n:ℤ) x 0 = x n := by simp [zsh_apply]
    rw [zero_add]
    cases h : x (n:ℤ)
    · have m : zsh (n:ℤ) x ∉ {x : ℤ → Bool | x 0 = true} := by
        change ¬zsh (n:ℤ) x 0 = true
        rw [this,h]; exact Bool.false_ne_true
      rw [indicator_of_notMem m]; simp
    · have m : zsh (n:ℤ) x ∈ {x : ℤ → Bool | x 0 = true} := this.trans h
      rw [indicator_of_mem m]; simp

lemma typ_ae (h : Gd η) : ∀ᵐ x ∂η, x ∈ Typ η := by
  have := MX.prob h.1
  have m := measurableSet_letter true
  have b := h.2.ae_tendsto_birkhoffAverage
    ((integrable_const (1:ℝ)).indicator m)
  filter_upwards [ae_Xs h.1,b] with x x1 x2
  refine ⟨x1,?_⟩
  rw [integral_indicator_const _ m,smul_eq_mul,mul_one] at x2
  refine x2.congr fun n => ?_
  rw [count_wd,div_eq_inv_mul]; rfl

/-- An almost sure property of the derivative, read at the run starts. -/
lemma pull_ae (h : Gd η) {p : (ℤ → Bool) → Prop} (hp : ∀ᵐ y ∂Palm η, p y) :
    ∀ᵐ x ∂η, x ∈ Bs → p (Dz x) := by
  rw [palm_eq_map] at hp
  exact (base_ae h.1).1 (ae_of_ae_map measurable_Dz.aemeasurable hp)

/-- One point whose first three derivatives are typical. -/
lemma four_points (h : Gd ξ) : ∃ x, (x ∈ Bs ∧ x ∈ Typ ξ) ∧ (Dz x ∈ Bs ∧ Dz x ∈ Typ (Palm ξ)) ∧
    (Dz (Dz x) ∈ Bs ∧ Dz (Dz x) ∈ Typ (Palm (Palm ξ))) ∧
      Dz (Dz (Dz x)) ∈ Typ (Palm (Palm (Palm ξ))) := by
  have := MX.prob h.1
  have a3 := pull_ae h.palm.palm (typ_ae h.palm.palm.palm)
  have a2 := pull_ae h.palm ((typ_ae h.palm.palm).and a3)
  have a1 := pull_ae h ((typ_ae h.palm).and a2)
  have pos : ξ (Aset 3) ≠ 0 := fun z => by
    have e := DZ.Ray.Aset_prod h.1 3
    rw [measureReal_def,z,ENNReal.toReal_zero] at e
    refine (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_)) e.symm
    have := (mb_bounds (MX.iterate_palm h.1 (j+1))).1
    exact ne_of_gt (by linarith)
  obtain ⟨x,hx,x0,x1⟩ : ∃ x ∈ Aset 3, x ∈ Typ ξ ∧ (x ∈ Bs → (Dz x ∈ Typ (Palm ξ) ∧
      (Dz x ∈ Bs → (Dz (Dz x) ∈ Typ (Palm (Palm ξ)) ∧
        (Dz (Dz x) ∈ Bs → Dz (Dz (Dz x)) ∈ Typ (Palm (Palm (Palm ξ)))))))) := by
    by_contra! g
    refine pos (measure_mono_null (fun x hx => ?_) (ae_iff.1 ((typ_ae h).and a1)))
    exact fun k => absurd k (by push Not; exact g x hx)
  obtain ⟨b0,b1,b2,_⟩ : x ∈ Bs ∧ Dz x ∈ Bs ∧ Dz (Dz x) ∈ Bs ∧ True :=
    ⟨hx.1,hx.2.1,hx.2.2.1,trivial⟩
  exact ⟨x,⟨b0,x0⟩,⟨b1,(x1 b0).1⟩,⟨b2,((x1 b0).2 b1).1⟩,((x1 b0).2 b1).2 b2⟩

/-- The expansion of an initial word of the derivative is an initial word. -/
lemma init_word {x : ℤ → Bool} (hx : x ∈ Xs) (h0 : x ∈ Bs) (n : ℕ) :
    TT.wd x 0 (valsum (TT.wd (Dz x) 0 n)) = E (x 0) (TT.wd (Dz x) 0 n) := by
  have e := TT.wd_rs (noTri_of_mem_Xs hx) h0 n
  have l := congrArg List.length e
  rw [length_wd,length_E] at l
  rwa [l] at e

/-- The ratio of the lengths of an expansion. -/
lemma ratio {y : ℤ → Bool} (hy : y ∈ Typ η) :
    Tendsto (fun n : ℕ => (valsum (TT.wd y 0 n) : ℝ)/n) atTop (𝓝 (mb η)) := by
  have a : Tendsto (fun n : ℕ => 1+((TT.wd y 0 n).count true : ℝ)/n) atTop (𝓝 (mb η)) :=
    hy.2.const_add 1
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n:ℝ) ≠ 0 := by positivity
  rw [valsum_eq,length_wd]
  push_cast
  field_simp

lemma grow (y : ℤ → Bool) : Tendsto (fun n : ℕ => valsum (TT.wd y 0 n)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_id
  rw [valsum_eq,length_wd]; exact Nat.le_add_right _ _

/-- **Lemma 4, the inequality.** -/
theorem band_ineq (h : Gd ξ) : |2*mb ξ-3| ≤ 1/(2*mb (Palm ξ)) -
    1/(mb (Palm ξ)*mb (Palm (Palm ξ))*mb (Palm (Palm (Palm ξ)))) := by
  obtain ⟨x,⟨b0,t0⟩,⟨b1,t1⟩,⟨b2,t2⟩,t3⟩ := four_points h
  let W : ℕ → ℕ := fun n => valsum (TT.wd (Dz (Dz (Dz x))) 0 n)
  let Y : ℕ → ℕ := fun n => valsum (TT.wd (Dz (Dz x)) 0 (W n))
  let N : ℕ → ℕ := fun n => valsum (TT.wd (Dz x) 0 (Y n))
  have gW : Tendsto W atTop atTop := grow _
  have gY : Tendsto Y atTop atTop := (grow _).comp gW
  have gN : Tendsto N atTop atTop := (grow _).comp gY
  have r3 : Tendsto (fun n => (W n : ℝ)/n) atTop _ := ratio t3
  have r2 : Tendsto (fun n => (Y n : ℝ)/W n) atTop _ := (ratio t2).comp gW
  have r1 : Tendsto (fun n => (N n : ℝ)/Y n) atTop _ := (ratio t1).comp gY
  have r0 : Tendsto (fun n => ((TT.wd x 0 (N n)).count true : ℝ)/N n) atTop _ := t0.2.comp gN
  have p1 := (mb_bounds h.palm.1).1
  have p2 := (mb_bounds h.palm.palm.1).1
  have p3 := (mb_bounds h.palm.palm.palm.1).1
  set e1 := mb (Palm ξ)
  set e2 := mb (Palm (Palm ξ))
  set e3 := mb (Palm (Palm (Palm ξ)))
  have word : ∀ n, |2*(2*((TT.wd x 0 (N n)).count true : ℝ)-N n)| ≤ Y n-2*n+5 := fun n => by
    have w3 := init_word t2.1 b2 n
    have w2 := init_word t1.1 b1 (W n)
    have w1 := init_word t0.1 b0 (Y n)
    change TT.wd (Dz (Dz x)) 0 (W n) = _ at w3
    change TT.wd (Dz x) 0 (Y n) = _ at w2
    change TT.wd x 0 (N n) = _ at w1
    have nt : IG.NoTriple (TT.wd (Dz (Dz (Dz x))) 0 n) :=
      CX.smooth_nt _ (DZ.mem_Lg_Xs.1 (OM.wd_mem_Lg t3.1 0 n))
    have k := word_band nt (x 0) (Dz x 0) (Dz (Dz x) 0)
    rw [← w3,← w2,← w1,length_wd,length_wd] at k
    have dd : (d (TT.wd x 0 (N n)) : ℤ) = 2*(TT.wd x 0 (N n)).count true-N n := by
      have := List.count_true_add_count_false (TT.wd x 0 (N n))
      rw [length_wd] at this
      unfold d; omega
    rw [dd] at k
    exact_mod_cast k
  have nz : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < W n ∧ 0 < Y n ∧ 0 < N n :=
    (eventually_gt_atTop 0).and ((gW.eventually_gt_atTop 0).and
      ((gY.eventually_gt_atTop 0).and (gN.eventually_gt_atTop 0)))
  have left : Tendsto (fun n => |2*(2*(((TT.wd x 0 (N n)).count true : ℝ)/N n)-1)|) atTop
      (𝓝 |2*(2*freq ξ-1)|) := (((r0.const_mul 2).sub_const 1).const_mul 2).abs
  have i1 := r1.inv₀ (by positivity)
  have i2 := r2.inv₀ (by positivity)
  have i3 := r3.inv₀ (by positivity)
  have z : Tendsto (fun n => (5:ℝ)/N n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp gN)
  have right := (i1.sub (((i1.mul i2).mul i3).const_mul 2)).add z
  have fin := le_of_tendsto_of_tendsto left right (by
    filter_upwards [nz] with n hn
    obtain ⟨n0,n1,n2,n3⟩ := hn
    have q0 : (0:ℝ) < n := by exact_mod_cast n0
    have q1 : (0:ℝ) < W n := by exact_mod_cast n1
    have q2 : (0:ℝ) < Y n := by exact_mod_cast n2
    have q3 : (0:ℝ) < N n := by exact_mod_cast n3
    have k := word n
    have l : 2*(2*(((TT.wd x 0 (N n)).count true : ℝ)/N n)-1) =
        2*(2*((TT.wd x 0 (N n)).count true : ℝ)-N n)/N n := by field_simp
    rw [l,abs_div,abs_of_pos q3,div_le_iff₀ q3]
    refine k.trans (le_of_eq ?_)
    field_simp)
  have s : 2*mb ξ-3 = 2*freq ξ-1 := by unfold mb; ring
  rw [s]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at fin
  have t : e1⁻¹-2*(e1⁻¹*e2⁻¹*e3⁻¹)+0 = 2*(1/(2*e1)-1/(e1*e2*e3)) := by field_simp; ring
  rw [t] at fin
  linarith

#print axioms band_ineq
end Kol.FL
