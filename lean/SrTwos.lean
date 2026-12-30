import OdMain
import DkBack

/-! short-returns, Section 3: runs 22 and balanced laws.

`dd` marks the places where the letter 2 is followed by the letter 2. `Cob η φ` says that φ has a
transfer on η. `Low θ` says that θ and all its repeated lifts are locked. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl Dz_cpl)
open Kol.Od
variable {ξ θ : Law}

/-- All repeated lifts of θ, θ itself included, are locked. -/
def Low (θ : Law) : Prop := ∀ k η, Gd η → Palm^[k] η = θ → Locked η

lemma Low.locked (h : Low θ) (g : Gd θ) : Locked θ := h 0 θ g rfl
lemma Low.lift (h : Low (Palm ξ)) : Low ξ := fun k η g e =>
  h (k+1) η g (by rw [Function.iterate_succ_apply',e])

/-- [OD, Proposition 6] for a law all of whose repeated lifts are locked. -/
theorem low_six (k : ℕ) : ∀ θ, Gd θ → Low θ → ∃ P, Sec θ k P := by
  induction k with
  | zero =>
    exact fun θ _ _ => ⟨fun _ => 1,measurable_const,.of_forall fun y => Subsingleton.elim _ _⟩
  | succ k ih =>
    intro θ hθ h
    have lk := h.locked hθ
    obtain ⟨ξ,hξ,he,rfl⟩ := exists_ergodic_lift hθ.1 hθ.2
    obtain ⟨q,hq,h1,h2⟩ := lock_letter hξ he lk
    have hq' : Measurable fun y => !q y := meas_not hq
    have h1' : ∀ᵐ x ∂mB (ξ.map cpl), x 0 = !q (Dz x) := by
      refine (base_ae (DZ.Ray.cpl_MX hξ)).2 ?_
      have m : MeasurableSet {x : ℤ → Bool | x ∈ Bs → x 0 = !q (Dz x)} := by
        have : {x : ℤ → Bool | x ∈ Bs → x 0 = !q (Dz x)} =
            Bsᶜ ∪ {x | x 0 = !q (Dz x)} := by ext x; exact imp_iff_not_or
        rw [this]
        exact measurableSet_Bs.compl.union (meas_eq (meas_at 0) (hq'.comp measurable_Dz))
      refine (ae_map_iff measurable_cpl'.aemeasurable m).2 ?_
      filter_upwards [(base_ae hξ).1 h1] with x a b
      have b' : x ∈ Bs := by
        rw [mem_Bs_iff] at b ⊢; exact isRS_cpl.1 b
      rw [Dz_cpl,← a b']; rfl
    obtain ⟨P0,p0⟩ := ih ξ ⟨hξ,he⟩ h.lift
    obtain ⟨P1,p1⟩ := ih _ (Gd.cpl ⟨hξ,he⟩)
      (Low.lift (by rwa [DZ.Ray.palm_cpl hξ]))
    have a0 := lift_sec hξ hq h1 p0
    have a1 := lift_sec (DZ.Ray.cpl_MX hξ) hq' h1' p1
    rw [DZ.Ray.palm_cpl hξ] at a1
    let R : (ℤ → Bool) → Bool → Equiv.Perm (St k) := fun y c =>
      if c = true then P1 (lf (!q y) y) else P0 (lf (q y) y)
    refine ⟨fun y => glue k (q y) (R y),?_,?_⟩
    · exact (measurable_of_countable
        fun p : Bool × (Equiv.Perm (St k) × Equiv.Perm (St k)) =>
          glue k p.1 (fun c => if c = true then p.2.1 else p.2.2)).comp
        (hq.prodMk ((p1.1.comp (measurable_sec hq')).prodMk (p0.1.comp (measurable_sec hq))))
    · filter_upwards [a0,a1,h2] with y a0 a1 e
      ext1 s
      rw [Equiv.Perm.mul_apply,glue_val,glue_val,gp_cons,e]
      congr 1
      · rw [show [y 0].length.bodd = true by simp]
        cases s.head <;> cases q y <;> rfl
      · cases hs : s.head
        · have r : R (zsh 1 y) false = P0 (lf (!q y) (zsh 1 y)) := by simp [R,e]
          have r' : R y false = P0 (lf (q y) y) := rfl
          rw [r,r',a0,Bool.false_xor]; rfl
        · have r : R (zsh 1 y) true = P1 (lf (!!q y) (zsh 1 y)) := by simp [R,e]
          have r' : R y true = P1 (lf (!q y) y) := rfl
          rw [r,r',a1,Bool.true_xor]; rfl

/-- **Lemma A**: the letters are a coboundary mod 2^k. -/
theorem lemma_A (hθ : Gd θ) (h : Low θ) (k : ℕ) : ∃ u : (ℤ → Bool) → ZMod (2^k),
    Measurable u ∧ ∀ᵐ y ∂θ, u (zsh 1 y) = u y+val (y 0) := by
  classical
  obtain ⟨P,mP,hP⟩ := low_six (2*k) θ hθ h
  have odd : Odd (val false+val true) := by decide
  obtain ⟨l,hl⟩ := corollary_five odd k
  have := MX.prob hθ.1
  have c : ∀ p : Equiv.Perm (St (2*k)), ∃ c, ∀ᵐ y ∂θ, decide (P y*p⁻¹ ∈ G val (2*k)) = c :=
    fun p => inv_const hθ.2
      ((measurable_of_countable fun r => decide (r*p⁻¹ ∈ G val (2*k))).comp mP) (by
        filter_upwards [hP] with y e
        rw [e,mul_assoc]
        exact decide_eq_decide.2 (Subgroup.mul_mem_cancel_left _ (gp_mem _ _)))
  choose c hc using c
  obtain ⟨p,hp⟩ : ∃ p, c p = true := by
    by_contra! n
    obtain ⟨y,hy⟩ := (ae_all_iff.2 hc).exists
    have := hy (P y)
    rw [mul_inv_cancel,Bool.eq_false_of_ne_true (n _)] at this
    exact of_decide_eq_false this (one_mem _)
  let L : Equiv.Perm (St (2*k)) → ZMod (2^k) := fun r =>
    if g : r*p⁻¹ ∈ G val (2*k) then Multiplicative.toAdd (l ⟨_,g⟩) else 0
  refine ⟨fun y => L (P y),(measurable_of_countable L).comp mP,?_⟩
  filter_upwards [hP,hc p] with y e a
  rw [hp] at a
  have a := of_decide_eq_true a
  have b : gp val (2*k) [y 0]*P y*p⁻¹ ∈ G val (2*k) := by
    rw [mul_assoc]; exact mul_mem (gp_mem _ _) a
  have s : (⟨_,b⟩ : G val (2*k)) = ⟨_,gp_mem _ [y 0]⟩*⟨_,a⟩ := Subtype.ext (mul_assoc _ _ _)
  simp only [L]
  rw [e,dite_eq_left b,dite_eq_left a,s,map_mul,hl,toAdd_mul,add_comm]
  simp [S]

/-- The letter 2 at 0 and at 1. -/
def dd (x : ℤ → Bool) : Bool := x 0 && x 1
/-- The letter 1 at 0 and at 1. -/
def d1 (x : ℤ → Bool) : Bool := !x 0 && !x 1

lemma measurable_dd : Measurable dd := meas_and (meas_at 0) (meas_at 1)
lemma measurable_d1 : Measurable d1 := meas_and (meas_not (meas_at 0)) (meas_not (meas_at 1))

/-- The function G of Step 3. -/
def Gq (a : ZMod (2^2)) (c : Bool) : Bool := decide (a = 2 ∨ a = 3) ^^ (decide (a = 1 ∨ a = 3) && !c)

lemma Gq_step : ∀ (a : ZMod (2^2)) (c : Bool), Gq (a+1) (!c) = (c ^^ Gq a c) := by
  unfold Gq; decide

/-- Steps 3 and 4: a phase mod 4 on the derivative and a transfer of the letter 2. -/
theorem dd_of_phase (hξ : ξ ∈ MX) {f : (ℤ → Bool) → ZMod (2^2)} (hf : Measurable f)
    (h : ∀ᵐ y ∂Palm ξ, f (zsh 1 y) = f y+1) (t : Cob ξ (chi true)) : Cob ξ dd := by
  obtain ⟨T,mT,eT⟩ := (cob_base hξ (measurable_chi true)).1 t
  refine (cob_base hξ measurable_dd).2 ⟨fun x => Gq (f (Dz x)) (x 0) ^^ T x,
    meas_xor ((measurable_of_countable fun p : ZMod (2^2) × Bool => Gq p.1 p.2).comp
      ((hf.comp measurable_Dz).prodMk (meas_at 0))) mT,?_⟩
  have m : MeasurableSet {y | f (zsh 1 y) = f y+1} :=
    meas_eq (hf.comp (measurable_zsh 1)) ((measurable_of_countable (·+1)).comp hf)
  filter_upwards [(palm_ae m).1 h,ae_Q hξ,eT] with x a b c
  have s := fr_spec b
  have l : fr x 0 = !x 0 := s.1.2.2
  have n := noTri_of_mem_Xs b.1 0
  norm_num at n
  change (Gq (f (Dz (fr x))) (fr x 0) ^^ T (fr x)) = _
  rw [c,s.2,a,l,Gq_step]
  unfold col chi dd
  rw [Dz_zero,show zsh 1 x 0 = x 1 from rfl,show zsh 1 x 1 = x 2 from rfl]
  revert n
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases Gq (f (Dz x)) _ <;> cases T x <;> decide

/-- **Lemma B.** -/
theorem lemma_B (g : Gd ξ) (h : Low (Palm (Palm ξ))) : Cob ξ dd := by
  obtain ⟨u,mu,hu⟩ := lemma_A g.palm.palm h 2
  obtain ⟨f,mf,hf⟩ := tower g.palm.1 mu hu
  have l : Low ξ := h.lift.lift
  obtain ⟨v,mv,hv⟩ := lemma_A g l 1
  have a : Cob ξ (chi false) := by
    refine ⟨fun x => decide (v x = 1),(measurable_of_countable fun z => decide (z = 1)).comp mv,?_⟩
    filter_upwards [hv] with y e
    rw [e]
    unfold chi
    generalize v y = z
    revert z
    cases y 0 <;> simp only [val] <;> decide
  exact dd_of_phase g.1 mf hf ((flip_chi (locked_iff.1 (l.locked g)) false).2 a)

/-- The two characters differ from the constant one by a coboundary. -/
lemma dd_d1 (a : Cob ξ dd) (b : Cob ξ d1) : Cob ξ neg := by
  have c : Cob ξ fun x => x 0 ^^ x 1 := ⟨fun x => x 0,meas_at 0,.of_forall fun x => by
    change x 1 = ((x 0 ^^ x 1) ^^ x 0); cases x 0 <;> cases x 1 <;> rfl⟩
  refine ((a.add b).add c).congr fun x => ?_
  unfold dd d1 neg
  cases x 0 <;> cases x 1 <;> rfl

lemma dd_cpl : Cob (ξ.map cpl) dd ↔ Cob ξ d1 := cob_cpl measurable_dd

/-- On a free law or on its exchange, d has no transfer. -/
lemma free_dd (h : ¬ Locked ξ) : ¬ Cob ξ dd ∨ ¬ Cob (ξ.map cpl) dd := by
  rw [dd_cpl]
  by_contra! n
  exact h (locked_iff.2 (dd_d1 n.1 n.2))

/-- **Proposition 4.** -/
theorem proposition_four : (∃ μ, Gd μ ∧ μ.map cpl = μ) ↔ ∃ μ, Gd μ ∧ ¬ Cob μ dd := by
  constructor
  · rintro ⟨μ,g,e⟩
    rcases free_dd ((lemma1_3 g.1 g.2).1 e) with h | h
    exacts [⟨_,g.palm,h⟩,⟨_,g.palm.cpl,h⟩]
  · rintro ⟨μ,g,n⟩
    by_contra k
    have h : Od.H := fun η a b => k ⟨η,a,b⟩
    exact n (lemma_B g fun _ _ a _ => h.locked a)

#print axioms lemma_A
#print axioms proposition_four
end Kol.Sr
