import OdWord
import FLMass

/-! odometer-dichotomy over {1,2}: Proposition 6, Lemma 7 and the odometer.

`H` says that no ergodic law on X is invariant under the exchange of the letters. A permutation
valued map P with P (Sy) = g(y₀) P(y) is the same as a family of 2^k sections of depth k whose
values at each place are the 2^k states: the section with number s is y ↦ P y s. -/
namespace Kol.Od
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl Dz_cpl)
variable {ξ θ : Law}

/-- No ergodic law is invariant under the exchange of the letters. -/
def H : Prop := ∀ η, Gd η → η.map cpl ≠ η

instance (k : ℕ) : MeasurableSpace (St k) := ⊤
instance (k : ℕ) : DiscreteMeasurableSpace (St k) := ⟨fun _ => trivial⟩
instance (k : ℕ) : MeasurableSpace (Equiv.Perm (St k)) := ⊤
instance (k : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (St k)) := ⟨fun _ => trivial⟩
instance (k : ℕ) : MeasurableSpace (ZMod (2^k)) := ⊤
instance (k : ℕ) : DiscreteMeasurableSpace (ZMod (2^k)) := ⟨fun _ => trivial⟩
instance (k : ℕ) : NeZero (2^k : ℕ) := ⟨by positivity⟩
instance (k : ℕ) : Countable (Equiv.Perm (St k)) := Finite.to_countable

lemma meas_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [DiscreteMeasurableSpace β] {f g : α → β} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x = g x} :=
  (hf.prodMk hg) (Set.to_countable {p : β × β | p.1 = p.2}).measurableSet

lemma X_E (c : Bool) (w : List Bool) : X val c w = Kol.E c w := by
  induction w generalizing c with
  | nil => rfl
  | cons x w ih => rw [X_cons,ih]; rfl

/-- The maps of all 2^k sections of depth k. -/
def Sec (θ : Law) (k : ℕ) (P : (ℤ → Bool) → Equiv.Perm (St k)) : Prop :=
  Measurable P ∧ ∀ᵐ y ∂θ, P (zsh 1 y) = gp val k [y 0]*P y

/-- A section of the lower row, read along the upper row. -/
lemma lift_sec (hξ : ξ ∈ MX) {q : (ℤ → Bool) → Bool} (hq : Measurable q)
    (h : ∀ᵐ x ∂mB ξ, x 0 = q (Dz x)) {k : ℕ} {P : (ℤ → Bool) → Equiv.Perm (St k)}
    (hP : Sec ξ k P) : ∀ᵐ y ∂Palm ξ,
      P (lf (!q y) (zsh 1 y)) = gp val k (X val (q y) [y 0])*P (lf (q y) y) := by
  have m1 : Measurable fun y => P (lf (!q y) (zsh 1 y)) := by
    have a : ∀ c, Measurable fun y => P (lf c (zsh 1 y)) := fun c =>
      hP.1.comp ((measurable_lf c).comp (measurable_zsh 1))
    have : (fun y => P (lf (!q y) (zsh 1 y))) = fun y =>
        if q y = true then P (lf false (zsh 1 y)) else P (lf true (zsh 1 y)) := by
      funext y; cases q y <;> rfl
    rw [this]
    exact (a false).ite (hq (measurableSet_singleton true)) (a true)
  have m2 : Measurable fun y => gp val k (X val (q y) [y 0])*P (lf (q y) y) :=
    (measurable_of_countable fun p : (Bool × Bool) × Equiv.Perm (St k) =>
      gp val k (X val p.1.1 [p.1.2])*p.2).comp
        ((hq.prodMk (meas_at 0)).prodMk (hP.1.comp (measurable_sec hq)))
  refine (palm_ae (meas_eq m1 m2)).2 ?_
  have a := (base_ae hξ).2 ((ae_all_zsh hξ hP.2).mono fun _ a _ => a)
  have X1 : ∀ᵐ x ∂mB ξ, x ∈ Xs := (base_ae hξ).2 ((ae_Xs hξ).mono fun _ a _ => a)
  filter_upwards [a,h,ae_Q hξ,X1] with x a e hQ hx
  have l : lf (q (Dz x)) (Dz x) = x := by rw [← e]; exact lf_Dz hQ
  have y1 : Dz x ∈ Xs := Dz_mem_Xs hx hQ.2.1
  rw [← fr_lf y1,l,fr_eq,← e,Dz_zero]
  have a0 := a 0
  rw [zsh_zero] at a0
  by_cases g : x 0 = x 1
  · have a1 := a 1
    rw [one_one,a0,← mul_assoc,← gp_append] at a1
    rw [ite_eq_left g,a1,decide_eq_true g]
    have : zsh 1 x 0 = x 0 := g.symm
    rw [this]; rfl
  · rw [ite_eq_right g,a0,decide_eq_false g]; rfl

/-- The state of depth k+1 with a given first entry. -/
def cs (k : ℕ) : St (k+1) ≃ Bool × St k where
  toFun s := (s.head,s.tail)
  invFun p := p.1 ::ᵥ p.2
  left_inv s := List.Vector.cons_head_tail s
  right_inv p := by simp

/-- Adding a bit. -/
def fl (b : Bool) : Equiv.Perm Bool where
  toFun c := c ^^ b
  invFun c := c ^^ b
  left_inv c := by cases c <;> cases b <;> rfl
  right_inv c := by cases c <;> cases b <;> rfl

/-- The first entry moves by b, the others by a map that depends on the first. -/
def glue (k : ℕ) (b : Bool) (R : Bool → Equiv.Perm (St k)) : Equiv.Perm (St (k+1)) :=
  (cs k).trans ((Equiv.prodShear (fl b) R).trans (cs k).symm)

lemma glue_val (k : ℕ) (b : Bool) (R : Bool → Equiv.Perm (St k)) (s : St (k+1)) :
    glue k b R s = (s.head ^^ b) ::ᵥ R s.head s.tail := rfl

lemma gp_cons (k : ℕ) (w : List Bool) (c : Bool) (s : St k) :
    gp val (k+1) w (c ::ᵥ s) = (c ^^ w.length.bodd) ::ᵥ gp val k (X val c w) s := rfl

lemma H.locked (h : H) (hθ : Gd θ) : Locked θ := by
  obtain ⟨ξ,hξ,he,rfl⟩ := exists_ergodic_lift hθ.1 hθ.2
  by_contra n
  exact h ξ ⟨hξ,he⟩ ((lemma1_3 hξ he).2 n)

/-- **Proposition 6** over {1,2}. -/
theorem proposition_six (h : H) (k : ℕ) : ∀ θ, Gd θ → ∃ P, Sec θ k P := by
  induction k with
  | zero =>
    exact fun θ _ => ⟨fun _ => 1,measurable_const,.of_forall fun y => Subsingleton.elim _ _⟩
  | succ k ih =>
    intro θ hθ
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
    obtain ⟨P0,p0⟩ := ih ξ ⟨hξ,he⟩
    obtain ⟨P1,p1⟩ := ih _ (Gd.cpl ⟨hξ,he⟩)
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

/-- **Lemma 7** over {1,2}: the letters are a coboundary mod 2^k. -/
theorem lemma_seven (h : H) (k : ℕ) (hθ : Gd θ) : ∃ u : (ℤ → Bool) → ZMod (2^k),
    Measurable u ∧ ∀ᵐ y ∂θ, u (zsh 1 y) = u y+val (y 0) := by
  classical
  obtain ⟨P,mP,hP⟩ := proposition_six h (2*k) θ hθ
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

/-- The step of the tower: a function on the run starts that grows by the length of each run gives
a function on X that grows by 1. -/
lemma tower (hξ : ξ ∈ MX) {k : ℕ} {u : (ℤ → Bool) → ZMod (2^k)} (hu : Measurable u)
    (h : ∀ᵐ y ∂Palm ξ, u (zsh 1 y) = u y+val (y 0)) :
    ∃ f : (ℤ → Bool) → ZMod (2^k), Measurable f ∧ ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1 := by
  let G : (ℤ → Bool) → ZMod (2^k) := fun x => u (Dz x)
  have hG : Measurable G := hu.comp measurable_Dz
  have h0 : ∀ᵐ x ∂mB ξ, G (fr x) = G x+val (Dz x 0) := by
    have m : MeasurableSet {y | u (zsh 1 y) = u y+val (y 0)} :=
      meas_eq (hu.comp (measurable_zsh 1)) ((measurable_of_countable
        fun p : ZMod (2^k) × Bool => p.1+(val p.2 : ZMod (2^k))).comp (hu.prodMk (meas_at 0)))
    filter_upwards [(palm_ae m).1 h,ae_Q hξ] with x a b
    change u (Dz (fr x)) = _
    rw [(fr_spec b).2]; exact a
  have h := (base_ae hξ).1 h0
  refine ⟨fun x => if x (-1) = x 0 then G (zsh (-1) x)+1 else G x,
    Measurable.ite (measurableSet_two (· = ·) (-1) 0)
      ((measurable_of_countable (·+1)).comp (hG.comp (measurable_zsh _))) hG,?_⟩
  filter_upwards [h,(mp_zsh hξ (-1)).quasiMeasurePreserving.ae h,ae_Xs hξ] with x a b hx
  have hN := noTri_of_mem_Xs hx
  have n1 := hN (-1)
  have n2 := hN (-2)
  norm_num at n1 n2
  have e0 : zsh 1 x (-1) = x 0 := rfl
  have e1 : zsh 1 x 0 = x 1 := rfl
  rw [e0,e1,back_one]
  by_cases h1 : x 0 = x 1
  · have h2 : ¬ x (-1) = x 0 := fun h => n1 h h1
    rw [ite_eq_left h1,ite_eq_right h2]
  · rw [ite_eq_right h1]
    by_cases h2 : x (-1) = x 0
    · rw [ite_eq_left h2]
      have o : zsh (-1) x 0 = zsh (-1) x 1 := h2
      have c := b (mem_Bs_iff.2 fun h => n2 h h2)
      rw [fr_eq,ite_eq_left o,two_back',Dz_zero,decide_eq_true o] at c
      rw [c,add_assoc]
      congr 1
      simp only [val,ite_true]; norm_num
    · rw [ite_eq_right h2]
      have c := a (mem_Bs_iff.2 h2)
      rw [fr_eq,ite_eq_right h1,Dz_zero,decide_eq_false h1] at c
      rw [c]; simp [val]

/-- (6): a function that grows by 1 mod 2^k. -/
theorem clock (h : H) (k : ℕ) (hξ : Gd ξ) : ∃ f : (ℤ → Bool) → ZMod (2^k),
    Measurable f ∧ ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1 := by
  obtain ⟨u,hu,e⟩ := lemma_seven h k hξ.palm
  exact tower hξ.1 hu e

#print axioms proposition_six
#print axioms clock
end Kol.Od
