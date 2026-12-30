import EbSeven

/-! equal-types-phases, Section 6, "Classes modulo 4".

`Cz θ f` says that f : X → ℤ/4 has the class 0 for the law θ. `Wq θ` is w = 0. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Od Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {ξ η θ : Law}

/-- f is of the form h(Sy) − h(y) modulo 4. -/
def Cz (θ : Law) (f : (ℤ → Bool) → ZMod (2^2)) : Prop :=
  ∃ h : (ℤ → Bool) → ZMod (2^2), Measurable h ∧ ∀ᵐ y ∂θ, h (zsh 1 y) = h y+f y

lemma mz {α : Type*} [MeasurableSpace α] {f g : α → ZMod (2^2)} (F : ZMod (2^2) → ZMod (2^2) → ZMod (2^2))
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => F (f x) (g x) :=
  (measurable_of_countable (fun p : ZMod (2^2) × ZMod (2^2) => F p.1 p.2)).comp (hf.prodMk hg)
lemma mzb {α : Type*} [MeasurableSpace α] {f g : α → Bool} (F : Bool → Bool → ZMod (2^2))
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => F (f x) (g x) :=
  (measurable_of_countable (fun p : Bool × Bool => F p.1 p.2)).comp (hf.prodMk hg)

lemma Cz.add {f g : (ℤ → Bool) → ZMod (2^2)} (a : Cz θ f) (b : Cz θ g) : Cz θ fun y => f y+g y := by
  obtain ⟨h,mh,e⟩ := a
  obtain ⟨k,mk,d⟩ := b
  refine ⟨fun y => h y+k y,mz (fun a b => a+b) mh mk,?_⟩
  filter_upwards [e,d] with y e d
  rw [e,d]; ring

lemma Cz.neg {f : (ℤ → Bool) → ZMod (2^2)} (a : Cz θ f) : Cz θ fun y => -f y := by
  obtain ⟨h,mh,e⟩ := a
  refine ⟨fun y => -h y,mz (fun a _ => -a) mh mh,?_⟩
  filter_upwards [e] with y e
  rw [e]; ring

lemma Cz.congr {f g : (ℤ → Bool) → ZMod (2^2)} (a : Cz θ f) (h : ∀ᵐ y ∂θ, f y = g y) : Cz θ g := by
  obtain ⟨k,mk,e⟩ := a
  refine ⟨k,mk,?_⟩
  filter_upwards [e,h] with y e h
  rw [e,h]

lemma Cz.cpl {f : (ℤ → Bool) → ZMod (2^2)} (a : Cz (η.map cpl) f) : Cz η fun y => f (cpl y) := by
  obtain ⟨h,mh,e⟩ := a
  refine ⟨fun y => h (Kol.OM.cpl y),mh.comp measurable_cpl',?_⟩
  exact ae_of_ae_map measurable_cpl'.aemeasurable e

/-- Twice a coboundary modulo 2. -/
lemma cz_double {φ : (ℤ → Bool) → Bool} (a : Cob θ φ) : Cz θ fun y => 2*kp (φ y) := by
  obtain ⟨g,mg,e⟩ := a
  refine ⟨fun y => 2*kp (g y),mzb (fun a _ => 2*kp a) mg mg,?_⟩
  filter_upwards [e] with y e
  rw [e]
  generalize g y = a
  generalize φ y = b
  revert a b; decide

/-- The sign of a Boolean, −1 for `true`. -/
def sn (b : Bool) : ZMod (2^2) := if b then -1 else 1

/-- An alternating sign has the class 0. -/
lemma cz_alt {p : (ℤ → Bool) → Bool} (mp : Measurable p) (a : ∀ᵐ y ∂θ, p (zsh 1 y) = !p y) :
    Cz θ fun y => sn (p y) := by
  refine ⟨fun y => kp (p y),mzb (fun a _ => kp a) mp mp,?_⟩
  filter_upwards [a] with y a
  rw [a]
  generalize p y = b
  revert b; decide

/-- The number of sites of the run, modulo 4. -/
def vq (b : Bool) : ZMod (2^2) := if b then 2 else 1
lemma vq_eq (b : Bool) : (val b : ZMod (2^2)) = vq b := by cases b <;> decide

/-- w = 0: the letter y₀ has the class 0 modulo 4. -/
def Wq (θ : Law) : Prop := Cz θ fun y => vq (y 0)

lemma two_alt (he : Ergodic (zsh 1) θ) {p r : (ℤ → Bool) → Bool} (mp : Measurable p) (mr : Measurable r)
    (a : ∀ᵐ y ∂θ, p (zsh 1 y) = !p y) (b : ∀ᵐ y ∂θ, r (zsh 1 y) = !r y) : ∃ c, ∀ᵐ y ∂θ, r y = (c ^^ p y) := by
  obtain ⟨c,h⟩ := inv_const he (g := fun y => r y ^^ p y) (meas_xor mr mp) (by
    filter_upwards [a,b] with y a b
    rw [a,b]; cases p y <;> cases r y <;> rfl)
  refine ⟨c,?_⟩
  filter_upwards [h] with y h
  rw [← h]; cases p y <;> cases r y <;> rfl

/-- A class that vanishes for a lift: the sums over the runs have the class 0. -/
lemma cz_runs (k : Gd ξ) {q : (ℤ → Bool) → Bool} (mq : Measurable q)
    (q1 : ∀ᵐ x ∂mB ξ, x 0 = q (Dz x)) (q2 : ∀ᵐ y ∂Palm ξ, q (zsh 1 y) = !q y)
    {F : (ℤ → Bool) → ZMod (2^2)} (mF : Measurable F) (h : Cz ξ F) :
    Cz (Palm ξ) fun y => F (lf (q y) y)+(if y 0 = true then F (zsh 1 (lf (q y) y)) else 0) := by
  obtain ⟨h,mh,e⟩ := h
  have mS : ∀ {F : (ℤ → Bool) → ZMod (2^2)}, Measurable F → Measurable fun y => F (lf (q y) y) := fun hF =>
    hF.comp (measurable_sec mq)
  have mI : Measurable fun y : ℤ → Bool => if y 0 = true then F (zsh 1 (lf (q y) y)) else 0 :=
    Measurable.ite (measurableSet_letter true) (mS (mF.comp (measurable_zsh 1))) measurable_const
  refine ⟨fun y => h (lf (q y) y),mS mh,?_⟩
  have s : ∀ᵐ x ∂mB ξ, h (fr x) = h x+(F x+if x 0 = x 1 then F (zsh 1 x) else 0) := by
    refine (base_ae k.1).2 ?_
    filter_upwards [ae_all_zsh k.1 e] with x a hB
    have b0 := a 0
    have b1 := a 1
    rw [zsh_zero] at b0
    rw [zsh_zsh] at b1
    rw [fr_eq]
    by_cases c : x 0 = x 1
    · rw [ite_eq_left c,ite_eq_left c,← add_assoc,← b0]; exact b1
    · rw [ite_eq_right c,ite_eq_right c,add_zero]; exact b0
  have p : ∀ᵐ y ∂Palm ξ, h (fr (lf (q y) y)) =
      h (lf (q y) y)+(F (lf (q y) y)+if y 0 = true then F (zsh 1 (lf (q y) y)) else 0) := by
    refine (palm_ae (m_eq (mS (mh.comp measurable_fr)) (mz (fun a b => a+b) (mS mh)
      (mz (fun a b => a+b) (mS mF) mI)))).2 ?_
    filter_upwards [s,q1,ae_Q k.1] with x a b c
    rw [← b,lf_Dz c]
    refine Eq.trans a ?_
    rw [Dz_zero]
    by_cases u : x 0 = x 1 <;> simp [u]
  filter_upwards [p,q2,ae_Xs k.palm.1] with y a b hy
  rw [b,← fr_lf hy]; exact a

/-- A clock moves by y₀ from one run start to the next. -/
lemma cz_step (k : Gd ξ) {a : (ℤ → Bool) → ZMod (2^2)} (e : ∀ᵐ x ∂ξ, a (zsh 1 x) = a x+1) :
    ∀ᵐ x ∂mB ξ, a (fr x) = a x+vq (Dz x 0) := by
  refine (base_ae k.1).2 ?_
  filter_upwards [ae_all_zsh k.1 e] with x h hB
  have b0 := h 0
  have b1 := h 1
  rw [zsh_zero] at b0
  rw [zsh_zsh] at b1
  rw [fr_eq,Dz_zero]
  by_cases c : x 0 = x 1
  · rw [ite_eq_left c]
    refine (b1.trans (congrArg (·+1) b0)).trans ?_
    rw [add_assoc]; simp only [c,decide_true]; rfl
  · rw [ite_eq_right c,b0]; simp only [c,decide_false]; rfl

/-- **(i)**: the lift of a locked law has the eigenvalue i if and only if w = 0. -/
theorem class_i (k : Gd ξ) (L : Locked (Palm ξ)) : Ck ξ 2 ↔ Wq (Palm ξ) := by
  constructor
  · intro h
    obtain ⟨q,mq,q1,q2⟩ := lock_letter k.1 k.2 L
    refine (cz_runs k mq q1 q2 (F := fun _ => 1) measurable_const h).congr (.of_forall fun y => ?_)
    cases y 0 <;> decide
  · rintro ⟨h,mh,e⟩
    refine clock_base k.1 (G := fun x => h (Dz x)) (mh.comp measurable_Dz) ?_
    have e' := (palm_ae (m_eq (mh.comp (measurable_zsh 1)) (mz (fun a b => a+b) mh
      ((measurable_of_countable vq).comp (measurable_pi_apply 0))))).1 e
    filter_upwards [e',ae_Q k.1] with x a c
    rw [(fr_spec c).2,vq_eq]; exact a

/-- A law of type A2: its lift does not have the eigenvalue i. -/
theorem class_A2 (k : Gd ξ) (t : TypeA true (Palm ξ)) : ¬ Ck ξ 2 := by
  rintro ⟨a,ma,e⟩
  have L : ¬ Locked (Palm ξ) := fun h => t.1 (locked_iff.1 h)
  have mu : ∀ c, Measurable fun y => a (lf c y) := fun c => ma.comp (measurable_lf c)
  have s := cz_step k e
  have r := (half k.1 k.2 L (m_eq (ma.comp measurable_fr) (mz (fun a b => a+b) ma
    ((measurable_of_countable vq).comp ((measurable_pi_apply 0).comp measurable_Dz))))).1 s
  have r' : ∀ᵐ y ∂Palm ξ, ∀ c, a (lf (!c) (zsh 1 y)) = a (lf c y)+vq (y 0) := by
    filter_upwards [r,ae_Xs k.palm.1] with y r hy c
    have t : a (fr (lf c y)) = a (lf c y)+vq (Dz (lf c y) 0) := r c
    rwa [fr_lf hy,Dz_lf hy] at t
  let lo : ZMod (2^2) → Bool := fun z => z.val.bodd
  let hi : ZMod (2^2) → Bool := fun z => decide (2 ≤ z.val)
  have key : ∀ (u v u' v' : ZMod (2^2)) (b : Bool), v' = u+vq b → u' = v+vq b →
      lo (v'-u') = lo (v-u) ∧ (lo (v-u) = true → hi (v'-u') = !hi (v-u)) ∧
        (lo (v-u) = false → lo u' = ((b == false) ^^ lo u)) := by
    rintro u v u' v' b rfl rfl
    revert u v b; decide
  have mD := mz (fun a b => a-b) (mu true) (mu false)
  obtain ⟨c,hc⟩ := inv_const k.palm.2 (g := fun y => lo (a (lf true y)-a (lf false y)))
    ((measurable_of_countable lo).comp mD) (by
      filter_upwards [r'] with y r
      exact (key _ _ _ _ _ (r false) (r true)).1)
  cases c
  · refine t.2.2 ⟨fun y => lo (a (lf false y)),(measurable_of_countable lo).comp (mu false),?_⟩
    filter_upwards [r',hc] with y r c
    exact (key _ _ _ _ _ (r false) (r true)).2.2 c
  · refine t.1 ⟨fun y => hi (a (lf true y)-a (lf false y)),(measurable_of_countable hi).comp mD,?_⟩
    filter_upwards [r',hc] with y r c
    exact ((key _ _ _ _ _ (r false) (r true)).2.1 c).trans (Bool.true_xor _).symm

#print axioms class_i
#print axioms class_A2
end Kol.Eb
