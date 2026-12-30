import FcCyc

/-! results/structure/finite-covers, Section 5, second part: minimal distal factors (Theorem 3).
Furstenberg's theorem is not proved here. It enters as the explicit hypothesis `Furstenberg`. -/
namespace Kol.Fc
open Set MeasureTheory

/-- Minimal: the only closed invariant sets are ∅ and the whole space. -/
def Min {Z : Type*} [TopologicalSpace Z] (R : Z ≃ₜ Z) : Prop :=
  ∀ C : Set Z, IsClosed C → (∀ z, R z ∈ C ↔ z ∈ C) → C = ∅ ∨ C = univ

/-- Distal: the distances of the points Rⁿz, Rⁿz', n ∈ ℤ, have a positive lower bound if z ≠ z'. -/
def Distal {Z : Type*} [MetricSpace Z] (R : Z ≃ₜ Z) : Prop :=
  ∀ z z', z ≠ z' → ∃ δ > 0, ∀ n : ℤ, δ ≤ dist ((R^n) z) ((R^n) z')

/-- **The quoted theorem** (Furstenberg, The structure of distal flows, 1963, together with the fact
that characters separate the points of a compact abelian group): a minimal distal homeomorphism of a
compact metric space with more than one point has a nonconstant continuous eigenfunction. -/
def Furstenberg.{u} : Prop :=
  ∀ (Z : Type u) [MetricSpace Z] [CompactSpace Z] [Nontrivial Z] (R : Z ≃ₜ Z), Min R → Distal R →
    ∃ (g : Z → ℂ) (l : ℂ), Continuous g ∧ (∀ z, g (R z) = l*g z) ∧ ∃ z z', g z ≠ g z'

lemma semi {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {S : A ≃ₜ A} {R : B ≃ₜ B}
    {q : A → B} (h : ∀ z, q (S z) = R (q z)) (n : ℤ) (z : A) : q ((S^n) z) = (R^n) (q z) := by
  have nat (n : ℕ) (z : A) : q ((S^n) z) = (R^n) (q z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ',Homeomorph.mul_apply,Homeomorph.mul_apply,h,ih]
  obtain ⟨m,rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast,zpow_natCast]; exact nat m z
  · apply (R^m).injective
    rw [← nat,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,← Homeomorph.mul_apply,
      ← Homeomorph.mul_apply,mul_inv_cancel,mul_inv_cancel]
    rfl

section
variable {Z : Type*} [TopologicalSpace Z] {R : Z ≃ₜ Z}

lemma Min.const {A : Type*} [TopologicalSpace A] [T1Space A] (h : Min R) {g : Z → A}
    (hg : Continuous g) (e : ∀ z, g (R z) = g z) (z z' : Z) : g z = g z' := by
  have := h (g⁻¹' {g z'}) (isClosed_singleton.preimage hg) fun w => by
    change g (R w) = g z' ↔ g w = g z'
    rw [e]
  rcases this with a | a
  · have : z' ∈ g⁻¹' {g z'} := rfl
    rw [a] at this; exact this.elim
  · have : z ∈ g⁻¹' {g z'} := by rw [a]; trivial
    exact this

/-- An eigenfunction that is not 0 has no zeros in a minimal system. -/
lemma Min.no_zero (h : Min R) {f : Z → ℂ} (hf : Continuous f) (f0 : ∃ z, f z ≠ 0) {l : ℂ}
    (e : ∀ z, f (R z) = l*f z) (z : Z) : f z ≠ 0 := by
  obtain ⟨w,hw⟩ := f0
  have l0 : l ≠ 0 := by
    rintro rfl
    have := e (R.symm w)
    rw [Homeomorph.apply_symm_apply,zero_mul] at this
    exact hw this
  have := h (f⁻¹' {0}) (isClosed_singleton.preimage hf) fun w => by
    change f (R w) = 0 ↔ f w = 0
    rw [e,mul_eq_zero,or_iff_right l0]
  rcases this with a | a
  · intro g
    have : z ∈ f⁻¹' {0} := g
    rw [a] at this; exact this
  · have : w ∈ f⁻¹' {0} := by rw [a]; trivial
    exact absurd this hw

lemma roots_fin {k : ℕ} (k1 : 1 ≤ k) (a : ℂ) : Finite {x : ℂ | x^k = a} := by
  classical
  refine ((Polynomial.nthRoots k a).toFinset.finite_toSet.subset fun x hx => ?_).to_subtype
  rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_nthRoots k1]
  exact hx

/-- An eigenfunction whose eigenvalue has order k gives the cycle of order k. -/
lemma Min.cyc (h : Min R) {f : Z → ℂ} (hf : Continuous f) (f0 : ∀ z, f z ≠ 0) {l : ℂ}
    (e : ∀ z, f (R z) = l*f z) (k1 : 1 ≤ orderOf l) : Cyc R (orderOf l) := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, orderOf l = k := ⟨_,rfl⟩
  rw [hk] at k1 ⊢
  rcases isEmpty_or_nonempty Z with g | ⟨⟨w⟩⟩
  · exact ⟨fun _ => 0,continuous_const,fun z => g.elim z⟩
  have p (z : Z) : f z^k = f w^k := h.const (g := fun z => f z^k) (hf.pow k) (fun z => by
    rw [e,mul_pow,← hk,pow_orderOf_eq_one,one_mul]) z w
  let F : Set ℂ := {x | x^k = f w^k}
  have hF (z : Z) : f z ∈ F := p z
  have : Finite F := roots_fin k1 _
  have l0 : l ≠ 0 := by
    intro g
    have := e w
    rw [g,zero_mul] at this
    exact f0 _ this
  let u := Units.mk0 l l0
  obtain ⟨c,hc⟩ := orb (Equiv.mulLeft u) k fun x n g => by
    rw [Equiv.zpow_mulLeft,Equiv.coe_mulLeft] at g
    have g1 : u^n = 1 := mul_eq_right.1 g
    have a : orderOf u = k := by rw [← hk,← orderOf_units]; rfl
    rw [← a]
    exact orderOf_dvd_iff_zpow_eq_one.2 g1
  let fF : Z → F := fun z => ⟨f z,hF z⟩
  have cF : Continuous fF := hf.subtype_mk _
  let cc : ℂ → ZMod k := fun x => if g : x = 0 then 0 else c (Units.mk0 x g)
  refine ⟨fun z => cc (f z),
    (continuous_of_discreteTopology (f := fun x : F => cc x.1)).comp cF,fun z => ?_⟩
  simp only [cc,dite_eq_right (f0 _)]
  rw [← hc]
  congr 1
  ext
  simp [e,u]
end

/-! ### The cyclic part -/

section
variable {Z : Type*} [TopologicalSpace Z] {R : Z ≃ₜ Z} {r : ℕ} {c : Z → ZMod r}

lemma c_pow (h : ∀ z, c (R z) = c z+1) (n : ℕ) (z : Z) : c ((R^n) z) = c z+n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Homeomorph.mul_apply,h,ih,Nat.cast_succ,add_assoc]

/-- The part Z₀ = {c = 0}. -/
abbrev Z0 (c : Z → ZMod r) := {z // c z = 0}

/-- R^r on Z₀. -/
def R0 (h : ∀ z, c (R z) = c z+1) : Z0 c ≃ₜ Z0 c := (R^r).subtype fun z => by
  rw [c_pow h]; simp

lemma R0_val (h : ∀ z, c (R z) = c z+1) (z : Z0 c) : (R0 h z).1 = (R^r) z.1 := rfl

variable [NeZero r]

/-- z ↦ R^{-j} z for z ∈ R^j Z₀. -/
def back (h : ∀ z, c (R z) = c z+1) (z : Z) : Z0 c := ⟨(R^(c z).val).symm z,by
  have := c_pow h (c z).val ((R^(c z).val).symm z)
  rw [Homeomorph.apply_symm_apply,ZMod.natCast_zmod_val] at this
  simpa using this⟩

lemma back_spec (h : ∀ z, c (R z) = c z+1) (z : Z) : (R^(c z).val) (back h z).1 = z :=
  Homeomorph.apply_symm_apply _ _

lemma back_zero (h : ∀ z, c (R z) = c z+1) (z : Z0 c) : back h z.1 = z := by
  have := back_spec h z.1
  rw [z.2,ZMod.val_zero,pow_zero] at this
  exact Subtype.ext this

lemma back_cont (hc : Continuous c) (h : ∀ z, c (R z) = c z+1) : Continuous (back h) := by
  refine Continuous.subtype_mk (f := fun z => (R^(c z).val).symm z) ?_ _
  refine continuous_iff_continuousAt.2 fun z => ?_
  refine (R^(c z).val).symm.continuous.continuousAt.congr ?_
  filter_upwards [((isOpen_discrete {c z}).preimage hc).mem_nhds rfl] with w hw
  have : c w = c z := hw
  rw [this]

lemma back_step (h : ∀ z, c (R z) = c z+1) (z : Z) :
    ((c (R z)).val = (c z).val+1 ∧ back h (R z) = back h z) ∨
    ((c (R z)).val = 0 ∧ (c z).val+1 = r ∧ back h (R z) = R0 h (back h z)) := by
  have a : (c (R z)).val = ((c z).val+1)%r := by
    rw [h,← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one]
  have b := ZMod.val_lt (c z)
  have s := back_spec h z
  have t := back_spec h (R z)
  rcases Nat.lt_or_ge ((c z).val+1) r with g | g
  · rw [Nat.mod_eq_of_lt g] at a
    refine .inl ⟨a,Subtype.ext ((R^((c z).val+1)).injective ?_)⟩
    rw [a] at t
    rw [t,pow_succ',Homeomorph.mul_apply,s]
  · have g : (c z).val+1 = r := by omega
    rw [g,Nat.mod_self] at a
    refine .inr ⟨a,g,Subtype.ext ?_⟩
    rw [a,pow_zero] at t
    rw [R0_val]
    have : (R^r) (back h z).1 = R ((R^(c z).val) (back h z).1) := by
      rw [← Homeomorph.mul_apply,← pow_succ',g]
    rw [this,s]
    exact t

/-- (Z₀,R^r) is minimal. -/
lemma Min.part (m : Min R) (hc : Continuous c) (h : ∀ z, c (R z) = c z+1) : Min (R0 h) := by
  intro W hW inv
  have := m (back h⁻¹' W) (hW.preimage (back_cont hc h)) fun z => by
    change back h (R z) ∈ W ↔ back h z ∈ W
    rcases back_step h z with ⟨-,a⟩ | ⟨-,-,a⟩
    · rw [a]
    · rw [a,inv]
  rcases this with a | a
  · refine .inl (eq_empty_of_forall_notMem fun z hz => ?_)
    have : z.1 ∈ back h⁻¹' W := by change back h z.1 ∈ W; rwa [back_zero]
    rw [a] at this; exact this
  · refine .inr (eq_univ_of_forall fun z => ?_)
    have : z.1 ∈ back h⁻¹' W := by rw [a]; trivial
    change back h z.1 ∈ W at this
    rwa [back_zero] at this
end

lemma Distal.part {Z : Type*} [MetricSpace Z] {R : Z ≃ₜ Z} {r : ℕ} {c : Z → ZMod r} (d : Distal R)
    (h : ∀ z, c (R z) = c z+1) : Distal (R0 h) := by
  intro z z' ne
  obtain ⟨δ,d0,hd⟩ := d z.1 z'.1 fun e => ne (Subtype.ext e)
  refine ⟨δ,d0,fun n => ?_⟩
  have a (z : Z0 c) : ((R0 h^n) z).1 = (R^((r:ℤ)*n)) z.1 := by
    rw [zpow_mul,zpow_natCast]
    exact semi (q := Subtype.val) (S := R0 h) (R := R^r) (fun _ => rfl) n z
  change δ ≤ dist ((R0 h^n) z).1 ((R0 h^n) z').1
  rw [a,a]
  exact hd _

/-- A minimal distal system all of whose eigenvalues are roots of unity, and whose cyclic factors
have bounded orders, is a cycle. -/
theorem distal_cycle.{u} (furst : Furstenberg.{u}) {Z : Type u} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] {R : Z ≃ₜ Z} (m : Min R) (d : Distal R)
    (root : ∀ (f : Z → ℂ) (l : ℂ), Continuous f → (∀ z, f z ≠ 0) → (∀ z, f (R z) = l*f z) →
      ∃ k, 1 ≤ k ∧ l^k = 1) {M : ℕ} (M1 : 1 ≤ M) (bd : ∀ k, Cyc R k → k ∣ M) :
    ∃ r, 1 ≤ r ∧ r ∣ M ∧ ∃ e : Z ≃ₜ ZMod r, ∀ z, e (R z) = e z+1 := by
  obtain ⟨r,r1,rM,hr⟩ := orders M1 bd
  have nz : NeZero r := ⟨by omega⟩
  obtain ⟨c,hc,h⟩ := (hr r).2 dvd_rfl
  have cl : IsClosed {z | c z = 0} := (isClosed_discrete {(0 : ZMod r)}).preimage hc
  have : CompactSpace (Z0 c) := isCompact_iff_compactSpace.1 cl.isCompact
  have one : Subsingleton (Z0 c) := by
    by_contra g
    have : Nontrivial (Z0 c) := not_subsingleton_iff_nontrivial.1 g
    obtain ⟨g,k,g1,g2,z1,z2,g3⟩ := furst (Z0 c) (R0 h) (m.part hc h) (d.part h)
    obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq k (Nat.pos_of_ne_zero nz.out)
    let f (z : Z) : ℂ := l^(c z).val*g (back h z)
    have f1 : Continuous f :=
      ((continuous_of_discreteTopology (f := fun j : ZMod r => l^j.val)).comp hc).mul
        (g1.comp (back_cont hc h))
    have f2 (z : Z) : f (R z) = l*f z := by
      simp only [f]
      rcases back_step h z with ⟨a,b⟩ | ⟨a,b,e⟩
      · rw [a,b,pow_succ]; ring
      · have t : l^r = l^(c z).val*l := by rw [← pow_succ,b]
        rw [a,e,g2,← hl,t]; ring
    have f3 (z : Z0 c) : f z.1 = g z := by
      simp only [f]
      rw [z.2,back_zero,ZMod.val_zero,pow_zero,one_mul]
    have f4 : ∃ z, f z ≠ 0 := by
      by_contra q
      push Not at q
      exact g3 (by rw [← f3,← f3,q,q])
    have f5 := m.no_zero f1 f4 f2
    obtain ⟨n,n1,hn⟩ := root f l f1 f5 f2
    have a := (hr _).1 (m.cyc f1 f5 f2 (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n,n1,hn⟩)))
    have b : k = 1 := by rw [← hl]; exact orderOf_dvd_iff_pow_eq_one.1 a
    exact g3 ((m.part hc h).const g1 (fun z => by rw [g2,b,one_mul]) z1 z2)
  refine ⟨r,r1,rM,?_⟩
  have inj : Function.Injective c := fun z z' e => by
    rw [← back_spec h z,← back_spec h z',e,Subsingleton.elim (back h z) (back h z')]
  have sur : Function.Surjective c := fun j => by
    obtain ⟨z⟩ := ‹Nonempty Z›
    refine ⟨(R^(j-c z).val) z,?_⟩
    rw [c_pow h,ZMod.natCast_zmod_val]; ring
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective c ⟨inj,sur⟩) hc,h⟩

section
variable {Y I : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace I] [DiscreteTopology I] [Finite I] [Nonempty I]

/-- **Theorem 3**, given Furstenberg's theorem. Let S be a homeomorphism of a zero-dimensional
compact space Y with (i) and (ii), and T(y,i) = (S^d y, φ(y) i) on Y × I. Then every minimal distal
factor (Z,R) of T is a cycle, of an order that divides the number of sheets. -/
theorem thm3.{u} (furst : Furstenberg.{u}) [ZeroDimensionalSpace (Y × I)] {S : Y ≃ₜ Y}
    (h1 : NoClopen S) (h2 : RatLaw S) {d : ℕ} (d1 : 1 ≤ d) {φ : Y → Equiv.Perm I}
    (h : IsLocallyConstant φ) {Z : Type u} [MetricSpace Z] [CompactSpace Z] {R : Z ≃ₜ Z}
    (m : Min R) (dis : Distal R) {π : Y × I → Z} (hπ : Continuous π)
    (e : ∀ z, π (cov (S^d) φ h z) = R (π z)) :
    ∃ r, 1 ≤ r ∧ r ∣ Nat.card I ∧ ∃ e : Z ≃ₜ ZMod r, ∀ z, e (R z) = e z+1 := by
  obtain ⟨ν,n1,n2,n3⟩ := h2
  have ne : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have : Nonempty Z := ⟨π (Classical.arbitrary _)⟩
  have inv (n : ℕ) : MeasurePreserving (S^n) ν ν := by
    induction n with
    | zero => exact .id ν
    | succ n ih => rw [pow_succ']; exact n2.comp ih
  refine distal_cycle furst m dis (fun f l f1 f2 f3 => ?_) Nat.card_pos fun k hk =>
    order_dvd h1 d1 h (hk.map hπ e)
  exact eigen_root (inv d) n3 h (f := fun z => f (π z)) (f1.comp hπ) (fun z => f2 _)
    fun z => by rw [e,f3]
end

/-! ### The shifts X_{p,p+1} -/

section
variable {p q : ℕ} (hp : 1 ≤ p)
include hp

lemma X_zero (hq : p < q) (I : Type*) [TopologicalSpace I] [DiscreteTopology I] :
    ZeroDimensionalSpace (X p q × I) := by
  have := X_compact hp hq
  infer_instance

/-- **X_{p,p+1} satisfies (i) and (ii).** -/
theorem X_hyp : NoClopen (Sx p (p+1)) ∧ RatLaw (Sx p (p+1)) :=
  ⟨no_clopen hp,law hp (by omega),law_prob hp (by omega),law_inv hp (by omega),
    fun _ hA => (law_clopen hp (by omega) hA).1⟩
end

end Kol.Fc
#print axioms Kol.Fc.distal_cycle
#print axioms Kol.Fc.thm3
#print axioms Kol.Fc.X_hyp
