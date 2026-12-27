import OdMain
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! odometer-dichotomy over {1,2}: Theorem 1(ii)(b) and Corollary 2 in terms of eigenvalues. -/
namespace Kol.Od
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl)
variable {ξ : Law}

/-- c is an eigenvalue of the shift under ξ. -/
def Eig (ξ : Law) (c : ℂ) : Prop := ∃ g : (ℤ → Bool) → ℂ, Measurable g ∧
  ¬(∀ᵐ x ∂ξ, g x = 0) ∧ ∀ᵐ x ∂ξ, g (zsh 1 x) = c*g x

/-- exp(2πi/2^k). -/
noncomputable def root (k : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/(2^k : ℕ))

lemma root_one : root 1 = -1 := by
  unfold root
  rw [show 2*(Real.pi:ℂ)*Complex.I/((2^1 : ℕ):ℂ) = Real.pi*Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

lemma eig_of_clock [IsProbabilityMeasure ξ] {k : ℕ} {f : (ℤ → Bool) → ZMod (2^k)}
    (hf : Measurable f) (h : ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1) : Eig ξ (root k) := by
  refine ⟨fun x => ZMod.stdAddChar (f x),
    (measurable_of_countable fun c : ZMod (2^k) => (ZMod.stdAddChar c : ℂ)).comp hf,?_,?_⟩
  · intro z
    obtain ⟨x,e⟩ := z.exists
    have e : (ZMod.stdAddChar (f x) : ℂ) = 0 := e
    rw [ZMod.stdAddChar_apply] at e
    exact Circle.coe_ne_zero _ e
  · filter_upwards [h] with x e
    have a := ZMod.stdAddChar_coe (N := 2^k) 1
    rw [Int.cast_one,Int.cast_one,mul_one] at a
    rw [e,AddChar.map_add_eq_mul,a,mul_comm]; rfl

/-- The eigenvalue -1 is a lock. -/
lemma lock_of_eig (h : Gd ξ) (e : Eig ξ (-1)) : Locked ξ := by
  obtain ⟨g,mg,nz,hg⟩ := e
  have m0 : Measurable fun x => decide (g x = 0) :=
    measurable_to_bool (by
      have : (fun x => decide (g x = 0)) ⁻¹' {true} = g ⁻¹' {0} := by ext x; simp
      rw [this]; exact mg (measurableSet_singleton 0))
  obtain ⟨c,hc⟩ := inv_const h.2 m0 (by filter_upwards [hg] with x e; rw [e]; simp)
  have nz' : ∀ᵐ x ∂ξ, g x ≠ 0 := by
    cases c
    · filter_upwards [hc] with x e; exact of_decide_eq_false e
    · exact absurd (by filter_upwards [hc] with x e; exact of_decide_eq_true e) nz
  refine locked_iff.2 ⟨fun x => decide (0 < (g x).re ∨ (g x).re = 0 ∧ 0 < (g x).im),
    measurable_to_bool ?_,?_⟩
  · have : (fun x => decide (0 < (g x).re ∨ (g x).re = 0 ∧ 0 < (g x).im)) ⁻¹' {true} =
        {x | 0 < (g x).re} ∪ ({x | (g x).re = 0} ∩ {x | 0 < (g x).im}) := by ext x; simp
    rw [this]
    have r : Measurable fun x => (g x).re := Complex.measurable_re.comp mg
    have i : Measurable fun x => (g x).im := Complex.measurable_im.comp mg
    exact (measurableSet_lt measurable_const r).union
      ((measurableSet_eq_fun r measurable_const).inter (measurableSet_lt measurable_const i))
  · filter_upwards [hg,nz'] with x e n
    change _ = (true ^^ _)
    rw [e,neg_one_mul,Complex.neg_re,Complex.neg_im,Bool.true_xor,← decide_not]
    refine decide_eq_decide.2 ?_
    have n' : ¬((g x).re = 0 ∧ (g x).im = 0) := fun q => n (Complex.ext q.1 q.2)
    rcases lt_trichotomy (g x).re 0 with a | a | a
    · exact ⟨fun _ q => q.elim (fun b => lt_asymm a b) fun b => a.ne b.1,
        fun _ => .inl (neg_pos.2 a)⟩
    · have b : (g x).im ≠ 0 := fun b => n' ⟨a,b⟩
      simp only [a,neg_zero,lt_irrefl,false_or,true_and,neg_pos,not_lt]
      exact ⟨le_of_lt,fun q => lt_of_le_of_ne q b⟩
    · refine ⟨fun q => ?_,fun q => absurd (.inl a) q⟩
      rcases q with q | q
      · linarith
      · linarith [q.1]

/-- Statement (ii) with (b) as in the note: exp(2πi/2^k) is an eigenvalue. -/
def StE : Prop := ∀ μ, Gd μ → ∀ k,
  (∃ F : St k → (ℤ → Bool) → St k, (∀ s, Measurable (F s)) ∧
    ∀ᵐ y ∂μ, (∀ s, F s (zsh 1 y) = gp val k [y 0] (F s y)) ∧
      Function.Bijective fun s => F s y) ∧
  Eig μ (root k) ∧
  (∃ f : (ℤ → Bool) → ZMod (2^k), Measurable f ∧
    ∀ᵐ x ∂μ, (if x 0 = true then 1 else 0) = f (zsh 1 x)-f x)

/-- **Theorem 1**, with eigenvalues. -/
theorem theorem_one : Xor StI StE := by
  rcases dichotomy with ⟨i,_⟩ | ⟨t,n⟩
  · refine .inl ⟨i,fun t => ?_⟩
    obtain ⟨μ,g,e⟩ := i
    have a := (t _ g.palm 1).2.1
    rw [root_one] at a
    exact (lemma1_3 g.1 g.2).1 e (lock_of_eig g.palm a)
  · refine .inr ⟨fun μ g k => ?_,n⟩
    have := MX.prob g.1
    obtain ⟨a,⟨f,mf,hf⟩,c⟩ := t μ g k
    exact ⟨a,eig_of_clock mf hf,c⟩

/-- **Corollary 2**, first part: a missing eigenvalue gives (i). -/
theorem missing (g : Gd ξ) {k : ℕ} (h : ¬Eig ξ (root k)) : StI := by
  have := MX.prob g.1
  exact corollary_two_a g k fun ⟨_,mf,hf⟩ => h (eig_of_clock mf hf)

/-- A law whose only eigenvalue is 1 (weak mixing) gives (i). -/
theorem weak_mixing (g : Gd ξ) (h : ∀ c, Eig ξ c → c = 1) : StI := by
  refine missing g (k := 1) fun e => ?_
  have := h _ e
  rw [root_one] at this
  norm_num at this

/-- A law for which the square of the shift is ergodic gives (i). -/
theorem totally_ergodic (g : Gd ξ) (h : Ergodic (zsh 2) ξ) : StI := by
  have := MX.prob g.1
  refine missing g (k := 1) fun e => ?_
  rw [root_one] at e
  obtain ⟨q,mq,hq⟩ := locked_iff.1 (lock_of_eig g e)
  have a : ∀ᵐ x ∂ξ, q (zsh 1 (zsh 1 x)) = (true ^^ q (zsh 1 x)) :=
    (mp_zsh g.1 1).quasiMeasurePreserving.ae hq
  obtain ⟨c,hc⟩ := inv_const h mq (by
    filter_upwards [hq,a] with x b d
    have b : q (zsh 1 x) = (true ^^ q x) := b
    rw [← one_one,d,b,Bool.true_xor,Bool.true_xor,Bool.not_not])
  have b := (mp_zsh g.1 1).quasiMeasurePreserving.ae hc
  obtain ⟨x,x1,x2,x3⟩ := (hc.and (b.and hq)).exists
  have x3 : q (zsh 1 x) = (true ^^ q x) := x3
  rw [x2,x1] at x3
  cases c <;> simp at x3

#print axioms theorem_one
#print axioms missing
#print axioms weak_mixing
#print axioms totally_ergodic
end Kol.Od
