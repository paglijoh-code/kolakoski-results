import EvTop

/-!
# structure/even-spreading, Proposition 8 and identity (12)

The two rules σP = (P, Q) and Q = σ(σP)² determine P = A and Q = B. The real pair satisfies
A₀|_{2x} = A₀|_{1x′}·A₀|_{1x} with x′ = (A₀|₁)⁻¹(A₀|₂)x.
-/

namespace Kol.Ev
open Fx
open DZ.Ray (R tl Agr cons eq_of_agr)

/-- σ: change the first colour. -/
def sgm : Au := ga GS.s

lemma sgm_app (c : Bool) (u : R) : sgm.1 (cons c u) = cons (!c) u := by
  have h1 : p sgm = true := by
    have := p_sg 1
    rw [mul_one,map_one] at this; exact this
  have h2 : sc c sgm = 1 := by
    have := sc_sg c 1
    rw [mul_one,map_one,sc_one] at this; exact this
  rw [app,h1,h2]; cases c <;> rfl

lemma sgm_p (g : Au) : p (sgm*g) = !p g := by
  have h1 : p sgm = true := by
    have := p_sg 1
    rw [mul_one,map_one] at this; exact this
  rw [p_mul,h1]; cases p g <;> rfl

lemma sgm_sc (c : Bool) (g : Au) : sc c (sgm*g) = sc c g := by
  have h2 : ∀ c, sc c sgm = 1 := fun c => by
    have := sc_sg c 1
    rw [mul_one,map_one,sc_one] at this; exact this
  rw [sc_mul,h2,one_mul]

/-- The two rules (3) for a pair (P, Q): σP = (P, Q) and Q = σ(σP)². -/
def Rules (P Q : Au) : Prop :=
  (∀ c u, (sgm*P).1 (cons c u) = cons c ((if c then Q else P).1 u)) ∧ Q = sgm*(sgm*P)^2

lemma Rules.sec {P Q : Au} (h : Rules P Q) : p P = true ∧ p Q = true ∧
    (∀ c, sc c P = if c then Q else P) ∧ ∀ c, sc c Q = (if c then Q else P)^2 := by
  have a := fun c => of_app (h.1 c)
  have p0 : p (sgm*P) = false := by
    have := (a false).1
    revert this; cases p (sgm*P) <;> decide
  refine ⟨?_,?_,fun c => ?_,fun c => ?_⟩
  · rw [sgm_p] at p0; revert p0; cases p P <;> decide
  · rw [h.2,sgm_p,pow_two,p_mul,p0]; rfl
  · rw [← sgm_sc]; exact (a c).2
  · have := congrArg (sc c) h.2
    rw [this,sgm_sc,pow_two,sc_mul,p0,Bool.xor_false,(a c).2,pow_two]

/-- A and B satisfy the two rules. -/
theorem rules_AB : Rules (eA false) (eA true) := by
  have s := fun c => (eA_sec false c)
  have a : ∀ c u, (sgm*eA false).1 (cons c u) = cons c ((if c then eA true else eA false).1 u) := by
    intro c u
    rw [app,sgm_p,sgm_sc,(s c).1,(s c).2]
    cases c <;> simp [val]
  refine ⟨a,?_⟩
  have b := fun c => of_app (a c)
  have p0 : p (sgm*eA false) = false := by rw [sgm_p,(s false).1]; rfl
  refine ext_app ?_ fun c => ?_
  · rw [sgm_p,pow_two,p_mul,p0,(eA_sec true false).1]; rfl
  · rw [sgm_sc,pow_two,sc_mul,p0,Bool.xor_false,(b c).2,(eA_sec true c).2]
    cases c <;> simp [val,pow_two]

/-- **Proposition 8.** If P, Q are automorphisms of the tree with σP = (P, Q) and Q = σ(σP)², then
P = A and Q = B. -/
theorem prop_eight {P Q : Au} (h : Rules P Q) : P = eA false ∧ Q = eA true := by
  obtain ⟨a1,a2,a3,a4⟩ := h.sec
  obtain ⟨b1,b2,b3,b4⟩ := rules_AB.sec
  have key : ∀ n, Near n P (eA false) ∧ Near n Q (eA true) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ k hk => absurd hk (by omega),fun _ k hk => absurd hk (by omega)⟩
    | succ n ih =>
      have c1 : ∀ c : Bool, Near n (if c then Q else P) (if c then eA true else eA false) := fun c => by
        cases c
        · exact ih.1
        · exact ih.2
      refine ⟨Near.of_sec (a1.trans b1.symm) fun c => ?_,Near.of_sec (a2.trans b2.symm) fun c => ?_⟩
      · rw [a3,b3]; exact c1 c
      · rw [a4,b4,pow_two,pow_two]; exact (c1 c).mul (c1 c)
  exact ⟨Subtype.ext (Equiv.ext fun u => eq_of_agr fun n => (key n).1 u),
    Subtype.ext (Equiv.ext fun u => eq_of_agr fun n => (key n).2 u)⟩

/-- A₀ = σA. -/
def Az : Au := sgm*eA false

lemma Az_sec : p Az = false ∧ ∀ c, sc c Az = eA c := by
  have b := fun c => of_app (rules_AB.1 c)
  refine ⟨by rw [Az,sgm_p,(eA_sec false false).1]; rfl,fun c => ?_⟩
  rw [Az,(b c).2]; cases c <;> rfl

/-- x′ = A₀x. -/
lemma Az_quot : (sc false Az)⁻¹*sc true Az = Az := by
  rw [Az_sec.2,Az_sec.2,inv_mul_eq_iff_eq_mul]
  have a := rules_AB.2
  have q : sgm*sgm = 1 := ext_app (by rw [sgm_p]; rfl) fun c => by rw [sgm_sc,sc_one]; simpa [sc_one] using sgm_sc c 1
  have e : sgm*Az = eA false := by rw [Az,← mul_assoc,q,one_mul]
  rw [← e,mul_assoc,← pow_two]; exact a

/-- **Identity (12).** For non-empty x and x′ = (A₀|₁)⁻¹(A₀|₂)x: A₀|_{2x} = A₀|_{1x′}·A₀|_{1x}. -/
theorem identity_twelve {x : List Bool} (hx : x ≠ []) :
    sv (true::x) Az = sv (false::gl ((sc false Az)⁻¹*sc true Az) x) Az*sv (false::x) Az := by
  rw [Az_quot]
  have a : ∀ z : List Bool, z ≠ [] → sv (false::z) Az = sv z Az := fun z hz => by
    obtain ⟨c,w,rfl⟩ := List.exists_cons_of_ne_nil hz
    show sv w (sc c (sc false Az)) = sv w (sc c Az)
    rw [Az_sec.2 false]
    show _ = sv w (sc c (sgm*eA false))
    rw [sgm_sc]
  have n : gl Az x ≠ [] := by
    rw [← List.length_pos_iff,gl_length]; exact List.length_pos_iff.2 hx
  rw [a _ n,a _ hx,← sv_mul]
  obtain ⟨c,w,rfl⟩ := List.exists_cons_of_ne_nil hx
  show sv w (sc c (sc true Az)) = sv w (sc c (Az*Az))
  rw [Az_sec.2 true,rules_AB.2,sgm_sc,pow_two]; rfl

end Kol.Ev
#print axioms Kol.Ev.prop_eight
#print axioms Kol.Ev.rules_AB
#print axioms Kol.Ev.identity_twelve
