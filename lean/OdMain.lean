import OdSec
import OdAtom
import Foundations.Dynamics.Ergodic.Birkhoff

/-! odometer-dichotomy over {1,2}: Theorem 1, with the odometer and the frequency 1/2, and
Corollary 2. -/
namespace Kol.Od
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl)
variable {ξ θ : Law}

/-- Statement (i). -/
def StI : Prop := ∃ μ, Gd μ ∧ μ.map cpl = μ

/-- Statement (ii): the 2^k sections with all states as values, the eigenvalue exp(2πi/2^k) as a
function that grows by 1 mod 2^k, and the letters 2 as a coboundary mod 2^k. -/
def StII : Prop := ∀ μ, Gd μ → ∀ k,
  (∃ F : St k → (ℤ → Bool) → St k, (∀ s, Measurable (F s)) ∧
    ∀ᵐ y ∂μ, (∀ s, F s (zsh 1 y) = gp val k [y 0] (F s y)) ∧
      Function.Bijective fun s => F s y) ∧
  (∃ f : (ℤ → Bool) → ZMod (2^k), Measurable f ∧ ∀ᵐ x ∂μ, f (zsh 1 x) = f x+1) ∧
  (∃ f : (ℤ → Bool) → ZMod (2^k), Measurable f ∧
    ∀ᵐ x ∂μ, (if x 0 = true then 1 else 0) = f (zsh 1 x)-f x)

theorem two_of_H (h : H) : StII := by
  intro μ hμ k
  obtain ⟨P,mP,hP⟩ := proposition_six h k μ hμ
  obtain ⟨f,mf,hf⟩ := clock h k hμ
  obtain ⟨u,mu,hu⟩ := lemma_seven h k hμ
  refine ⟨⟨fun s y => P y s,fun s => (measurable_of_countable fun p : Equiv.Perm (St k) => p s).comp mP,
    ?_⟩,⟨f,mf,hf⟩,fun x => u x-f x,(measurable_of_countable fun p : ZMod (2^k) × ZMod (2^k) =>
      p.1-p.2).comp (mu.prodMk mf),?_⟩
  · filter_upwards [hP] with y e
    exact ⟨fun s => by rw [e]; rfl,(P y).bijective⟩
  · filter_upwards [hf,hu] with x a b
    rw [a,b]
    cases x 0 <;> simp [val]; ring

/-- A function that grows by 1 mod 2 is a lock. -/
lemma lock_of_clock {f : (ℤ → Bool) → ZMod (2^1)} (hf : Measurable f)
    (h : ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1) : Locked ξ := by
  refine locked_iff.2 ⟨fun x => decide (f x = 1),
    (measurable_of_countable fun c : ZMod (2^1) => decide (c = 1)).comp hf,?_⟩
  filter_upwards [h] with x e
  rw [e]
  have : ∀ c : ZMod (2^1), decide (c+1 = 1) = (true ^^ decide (c = 1)) := by decide
  exact this _

/-- **Theorem 1**: exactly one of the two statements is true. -/
theorem dichotomy : Xor StI StII := by
  by_cases h : H
  · refine .inr ⟨two_of_H h,?_⟩
    rintro ⟨μ,g,e⟩; exact h μ g e
  · refine .inl ⟨?_,?_⟩
    · unfold H at h; push Not at h; exact h
    · intro t
      apply h
      intro μ g e
      obtain ⟨f,mf,hf⟩ := (t _ g.palm 1).2.1
      exact (lemma1_3 g.1 g.2).1 e (lock_of_clock mf hf)

lemma ergodic_back (h : Gd ξ) : Ergodic (zsh (-1)) ξ := by
  refine ⟨mp_zsh h.1 (-1),⟨fun s hs e => h.2.aeconst_set hs ?_⟩⟩
  have : zsh 1 ⁻¹' (zsh (-1) ⁻¹' s) = s := by
    ext x; change zsh (-1) (zsh 1 x) ∈ s ↔ x ∈ s; rw [back_one]
  have a := (mp_zsh h.1 1).quasiMeasurePreserving.preimage_ae_eq e
  rw [this] at a; exact a.symm

/-- In case (i) both letters have frequency 1/2 at almost every point, to the right and to the
left. -/
theorem half_frequency (h : Gd ξ) (e : ξ.map cpl = ξ) : ∀ᵐ x ∂ξ, ∀ s : ℤ, s = 1 ∨ s = -1 →
    Tendsto (fun n : ℕ => birkhoffAverage ℝ (zsh s)
      ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) n x) atTop (𝓝 (1/2)) := by
  have := MX.prob h.1
  have m := measurableSet_letter true
  have f : ∫ x, ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) x ∂ξ = 1/2 := by
    rw [integral_indicator_const _ m,smul_eq_mul,mul_one]
    have a := mb_cpl h.1
    rw [e] at a; unfold mb freq at a; linarith
  have i : Integrable ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) ξ :=
    (integrable_const _).indicator m
  filter_upwards [h.2.ae_tendsto_birkhoffAverage i,(ergodic_back h).ae_tendsto_birkhoffAverage i]
    with x a b s hs
  rw [f] at a b
  rcases hs with rfl | rfl
  · exact a
  · exact b

/-- **The odometer.** In case (ii) there are functions f k that grow by 1 mod 2^k and fit together,
so they form one map to the 2-adic integers; each f k takes its values with equal mass 2^-k. -/
theorem odometer (h : H) (hξ : Gd ξ) : ∃ f : ∀ k : ℕ, (ℤ → Bool) → ZMod (2^k),
    (∀ k, Measurable (f k)) ∧
    (∀ᵐ x ∂ξ, ∀ k, f k (zsh 1 x) = f k x+1) ∧
    (∀ᵐ x ∂ξ, ∀ k, ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k)) (f (k+1) x) = f k x) ∧
    ∀ k c, ξ.real {x | f k x = c} = 1/2^k := by
  have := MX.prob hξ.1
  let T := fun k => {f : (ℤ → Bool) → ZMod (2^k) // Measurable f ∧
    ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1}
  let ca := fun k => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k))
  have step : ∀ k (f : T k), ∃ g : T (k+1), ∀ᵐ x ∂ξ, ca k (g.1 x) = f.1 x := by
    intro k ⟨f,mf,hf⟩
    obtain ⟨g,mg,hg⟩ := clock h (k+1) hξ
    have md : Measurable fun x => f x-ca k (g x) := (measurable_of_countable
      fun p : ZMod (2^k) × ZMod (2^(k+1)) => p.1-ca k p.2).comp (mf.prodMk mg)
    obtain ⟨c,hc⟩ := hξ.2.ae_eq_const_of_ae_eq_comp₀ md.nullMeasurable (by
      filter_upwards [hf,hg] with x a b
      change f (zsh 1 x)-ca k (g (zsh 1 x)) = f x-ca k (g x)
      rw [a,b,map_add,map_one]; ring)
    obtain ⟨d,hd⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 (Nat.le_succ k)) c
    refine ⟨⟨fun x => g x+d,(measurable_of_countable (·+d)).comp mg,?_⟩,?_⟩
    · filter_upwards [hg] with x a
      rw [a]; ring
    · filter_upwards [hc] with x a
      have a : f x-ca k (g x) = c := a
      change ca k (g x+d) = f x
      rw [map_add]
      have hd : ca k d = c := hd
      rw [hd,← a]; ring
  choose nx hnx using step
  let f0 : T 0 := ⟨fun _ => 0,measurable_const,.of_forall fun _ => Subsingleton.elim (α := ZMod 1) _ _⟩
  let F : ∀ k, T k := fun k => Nat.rec f0 nx k
  refine ⟨fun k => (F k).1,fun k => (F k).2.1,ae_all_iff.2 fun k => (F k).2.2,
    ae_all_iff.2 fun k => hnx k (F k),fun k c => ?_⟩
  suffices key : ∀ f : (ℤ → Bool) → ZMod (2^k), Measurable f → (∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1) →
      ∀ c, ξ.real {x | f x = c} = 1/2^k from key _ (F k).2.1 (F k).2.2 c
  intro f mf hf c
  have ms : ∀ c, MeasurableSet {x | f x = c} := fun c => mf (measurableSet_singleton c)
  have s : ∀ c, ξ.real {x | f x = c+1} = ξ.real {x | f x = c} := by
    intro c
    have a : ξ (zsh 1 ⁻¹' {x | f x = c+1}) = ξ {x | f x = c+1} :=
      (mp_zsh hξ.1 1).measure_preimage (ms _).nullMeasurableSet
    unfold Measure.real
    rw [← a]
    congr 1
    refine measure_congr ?_
    filter_upwards [hf] with x b
    change f (zsh 1 x) = c+1 ↔ f x = c
    rw [b]; exact add_left_inj 1
  have s' : ∀ n : ℕ, ξ.real {x | f x = (n : ZMod (2^k))} = ξ.real {x | f x = 0} := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ,s,ih]
  have s2 : ∀ c, ξ.real {x | f x = c} = ξ.real {x | f x = 0} := fun c => by
    have := s' c.val
    rwa [ZMod.natCast_zmod_val] at this
  have t : ∑ c : ZMod (2^k), ξ.real {x | f x = c} = 1 := by
    have := sum_measureReal_preimage_singleton (μ := ξ) (f := f) Finset.univ
      fun c _ => ms c
    rw [Finset.coe_univ,preimage_univ,probReal_univ] at this
    exact this
  rw [Finset.sum_congr rfl fun c _ => s2 c,Finset.sum_const,Finset.card_univ,ZMod.card,
    nsmul_eq_mul] at t
  rw [s2 c]
  push_cast at t
  field_simp
  linarith

/-- **Corollary 2**, first part: an ergodic law without one of the eigenvalues gives (i). -/
theorem corollary_two_a (hξ : Gd ξ) (k : ℕ) (h : ¬∃ f : (ℤ → Bool) → ZMod (2^k),
    Measurable f ∧ ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1) : StI := by
  by_contra n
  exact h (clock (fun μ g e => n ⟨μ,g,e⟩) k hξ)

/-- **Corollary 2**, second part: in case (ii) there are uncountably many ergodic laws. -/
theorem corollary_two_b (h : {η : Law | Gd η}.Countable) : StI := by
  by_contra n
  refine uncountable_laws (fun e => n ⟨nu,⟨nu_mem,e⟩,nu_cpl⟩) h

#print axioms dichotomy
#print axioms half_frequency
#print axioms odometer
#print axioms corollary_two_a
#print axioms corollary_two_b
end Kol.Od
