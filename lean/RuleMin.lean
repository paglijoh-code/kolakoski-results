import RuleTile

/-! rule-modulo-eight, Corollary 3: the rotation number takes every value of its parity with mass
at least 1/88. -/
namespace Kol.Ru
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Eb Set MeasureTheory Filter Topology
variable {η : Law}

lemma stp_val (v : ZMod (2^3)) (b : Bool) : (2*vz 3 b-v).val = stp v.val b := by
  revert v b; decide

lemma st_orbit {m : (ℤ → Bool) → ZMod (2^3)} {y : ℤ → Bool}
    (h : ∀ j : ℕ, m (zsh 1 (zsh j y)) = 2*vz 3 (zsh j y 0)-m (zsh j y)) (n : ℕ) :
    st (m y).val (wd y 0 n) = (m (zsh n y)).val := by
  induction n with
  | zero => simp [st,zsh_zero]
  | succ n ih =>
    have := h n
    rw [wd_succ,st_append,ih]
    rw [show zsh ((n+1:ℕ):ℤ) y = zsh 1 (zsh n y) by
      funext z; simp only [zsh_apply]; congr 1; push_cast; ring,this,stp_val]
    simp [st]

lemma cnt_orbit {m : (ℤ → Bool) → ZMod (2^3)} {y : ℤ → Bool}
    (h : ∀ j : ℕ, m (zsh 1 (zsh j y)) = 2*vz 3 (zsh j y 0)-m (zsh j y)) (r : ZMod (2^3)) (n : ℕ) :
    (cnt r.val (m y).val (wd y 0 n) : ℝ) =
      ∑ j ∈ Finset.range n, (m ⁻¹' {r}).indicator 1 (zsh (j+1:ℕ) y) := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have e := st_orbit h (n+1)
    rw [wd_succ,st_append,st_orbit h n] at e
    rw [wd_succ,cnt_append,Nat.cast_add,ih,Finset.sum_range_succ,st_orbit h n]
    congr 1
    simp only [st] at e
    simp only [cnt,e,indicator,mem_preimage,mem_singleton_iff,Pi.one_apply,
      (ZMod.val_injective _).eq_iff]
    split <;> simp

/-- The parity of the residue is constant. -/
lemma parity (g : Gd η) {m : (ℤ → Bool) → ZMod (2^3)} (hm : Measurable m)
    (h : ∀ᵐ y ∂η, m (zsh 1 y) = 2*vz 3 (y 0)-m y) :
    ∃ e < 2, ∀ᵐ y ∂η, (m y).val%2 = e := by
  obtain ⟨c,hc⟩ := inv_const g.2 (g := fun y => decide ((m y).val%2 = 1))
    ((measurable_of_countable fun v : ZMod (2^3) => decide (v.val%2 = 1)).comp hm) (by
      filter_upwards [h] with y hy
      rw [hy,stp_val,stp_two (ZMod.val_lt (m y))])
  refine ⟨if c then 1 else 0,by split <;> omega,?_⟩
  filter_upwards [hc] with y hy
  cases c <;> simp at hy ⊢ <;> omega

/-- The masses of the residues. -/
theorem min_mass (g : Gd η) {m : (ℤ → Bool) → ZMod (2^3)} (hm : Measurable m)
    (h : ∀ᵐ y ∂η, m (zsh 1 y) = 2*vz 3 (y 0)-m y) :
    ∃ e < 2, (∀ᵐ y ∂η, (m y).val%2 = e) ∧
      ∀ r : ZMod (2^3), r.val%2 = e → 1/88 ≤ η.real {y | m y = r} := by
  have := MX.prob g.1
  obtain ⟨e,he,hp⟩ := parity g hm h
  refine ⟨e,he,hp,fun r hr => ?_⟩
  have orb : ∀ᵐ y ∂η, ∀ j : ℕ, m (zsh 1 (zsh j y)) = 2*vz 3 (zsh j y 0)-m (zsh j y) :=
    ae_all_iff.2 fun j => (mp_zsh g.1 j).quasiMeasurePreserving.ae h
  have ms : MeasurableSet (m ⁻¹' {r}) := hm (measurableSet_singleton r)
  have int (j : ℕ) : Integrable (fun y => (m ⁻¹' {r}).indicator (1 : (ℤ → Bool) → ℝ)
      (zsh (j+1:ℕ) y)) η :=
    (mp_zsh g.1 _).integrable_comp_of_integrable ((integrable_const (1:ℝ)).indicator ms)
  have val (j : ℕ) : ∫ y, (m ⁻¹' {r}).indicator (1 : (ℤ → Bool) → ℝ) (zsh (j+1:ℕ) y) ∂η =
      η.real {y | m y = r} := by
    have a := (mp_zsh g.1 (j+1:ℕ)).measureReal_preimage ms.nullMeasurableSet
    rw [show (fun y => (m ⁻¹' {r}).indicator (1 : (ℤ → Bool) → ℝ) (zsh (j+1:ℕ) y)) =
      (zsh (j+1:ℕ) ⁻¹' (m ⁻¹' {r})).indicator 1 from rfl,
      integral_indicator_one ((mp_zsh g.1 _).measurable ms),a]; rfl
  have key (n : ℕ) : (n:ℝ) ≤ 88*(n*η.real {y | m y = r})+16500 := by
    have i := integral_mono_ae (μ := η) (integrable_const (n:ℝ))
      (((integrable_finsetSum (Finset.range n) fun j _ => int j).const_mul 88).add
        (integrable_const (16500:ℝ))) (by
        filter_upwards [orb,hp,ae_Xs g.1] with y a b c
        have k := smooth_count (c 0 n) (ZMod.val_lt (m y)) (ZMod.val_lt r) (hr.trans b.symm)
        rw [length_wd] at k
        have k' : (n:ℝ) ≤ 88*(cnt r.val (m y).val (wd y 0 n):ℝ)+16500 := by exact_mod_cast k
        rw [cnt_orbit a] at k'
        exact k')
    simp only [Pi.add_apply] at i
    rw [integral_add ((integrable_finsetSum _ fun j _ => int j).const_mul 88)
      (integrable_const _),integral_const_mul,integral_finsetSum _ fun j _ => int j] at i
    simp only [val] at i
    simpa using i
  by_contra lt
  push Not at lt
  obtain ⟨n,hn⟩ := exists_nat_gt (16500/(1-88*η.real {y | m y = r}))
  have p : 0 < 1-88*η.real {y | m y = r} := by linarith
  rw [div_lt_iff₀ p] at hn
  linarith [key n]

/-- **Corollary 3**: if ν is not ergodic, a.e. free component has a measurable m : → ℤ/8 that is
the rotation number D of every Mackey pair, has constant parity, and takes each of the four values
of this parity with mass at least 1/88. -/
theorem corollary_three (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, ¬ Locked (Kp ω) →
    ∃ m : (ℤ → Bool) → ZMod (2^3), Measurable m ∧
      (∀ᵐ y ∂Kp ω, m (zsh 1 y) = 2*vz 3 (y 0)-m y) ∧
      (∀ H φ, Mackey gl (Kp ω) H φ → ∀ᵐ y ∂Kp ω, ∀ h ∈ H, ∀ D : ZMod (2^3),
        pd 6 (φ y*h*(φ y)⁻¹) = DihedralGroup.sr D → D = m y) ∧
      ∃ e < 2, (∀ᵐ y ∂Kp ω, (m y).val%2 = e) ∧
        ∀ r : ZMod (2^3), r.val%2 = e → 1/88 ≤ (Kp ω).real {y | m y = r} := by
  filter_upwards [residue hn,kp_good] with ω a g f
  obtain ⟨m,hm,s,k⟩ := a f
  exact ⟨m,hm,s,k,min_mass g hm s⟩

end Kol.Ru
#print axioms Kol.Ru.corollary_three
