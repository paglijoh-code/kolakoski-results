import FcDist

/-! results/structure/finite-covers, Section 6: the orders of the cycles that are factors
(Theorem 4). -/
namespace Kol.Fc
open Set MeasureTheory

/-! ### Return to a level -/

lemma val_succ {k : ℕ} [NeZero k] (x : ZMod k) : (x+1).val ≡ x.val+1 [MOD k] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    Nat.cast_one]

section
variable {Z : Type*} [TopologicalSpace Z] {R : Z ≃ₜ Z} {r : ℕ} [NeZero r] {c : Z → ZMod r}

/-- A cycle of order k for R^r on a level gives one of order rk for R. -/
lemma Cyc.up (hc : Continuous c) (h : ∀ z, c (R z) = c z+1) {k : ℕ} (k1 : 1 ≤ k)
    (g : Cyc (R0 h) k) : Cyc R (r*k) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨e,e1,e2⟩ := g
  refine ⟨fun z => (((c z).val+r*(e (back h z)).val : ℕ) : ZMod (r*k)),
    (continuous_of_discreteTopology (f := fun x : ZMod r × ZMod k =>
      ((x.1.val+r*x.2.val : ℕ) : ZMod (r*k)))).comp (hc.prodMk (e1.comp (back_cont hc h))),
    fun z => ?_⟩
  dsimp only
  rw [← Nat.cast_one,← Nat.cast_add,ZMod.natCast_eq_natCast_iff]
  rcases back_step h z with ⟨a,b⟩ | ⟨a,b,d⟩
  · rw [a,b]
    exact congrArg (· % (r*k)) (by ring)
  · rw [a,d,e2]
    have t : (c z).val+r*(e (back h z)).val+1 = 0+r*((e (back h z)).val+1) := by
      rw [mul_add]; omega
    rw [t,zero_add,zero_add]
    exact (val_succ _).mul_left' r

/-- And conversely. -/
lemma Cyc.down (h : ∀ z, c (R z) = c z+1) {k : ℕ} (k1 : 1 ≤ k) (g : Cyc R (r*k)) :
    Cyc (R0 h) k := by
  have r0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have : NeZero (r*k) := ⟨(Nat.mul_pos r0 k1).ne'⟩
  obtain ⟨e,e1,e2⟩ := g
  refine ⟨fun z => (((e z.1).val/r : ℕ) : ZMod k),
    (continuous_of_discreteTopology (f := fun x : ZMod (r*k) => ((x.val/r : ℕ) : ZMod k))).comp
      (e1.comp continuous_subtype_val),fun z => ?_⟩
  dsimp only
  have a : (e (R0 h z).1).val = ((e z.1).val+r)%(r*k) := by
    rw [R0_val,c_pow e2,← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val]
  rw [a,Nat.mod_mul_right_div_self,Nat.add_div_right _ r0,ZMod.natCast_mod,Nat.cast_succ]
end

/-! ### The suspension ψ -/

/-- The permutation (i,0) ↦ (gi,1), (i,j) ↦ (i,j+1) for j ≠ 0. -/
def psi {I : Type*} (d : ℕ) (g : Equiv.Perm I) : Equiv.Perm (I × ZMod d) where
  toFun x := (if x.2 = 0 then g x.1 else x.1,x.2+1)
  invFun x := (if x.2-1 = 0 then g.symm x.1 else x.1,x.2-1)
  left_inv x := by
    rcases x with ⟨i,j⟩
    by_cases h : j = 0 <;> simp [h]
  right_inv x := by
    rcases x with ⟨i,j⟩
    by_cases h : j-1 = 0
    · have e : j = 1 := sub_eq_zero.1 h
      subst e; simp
    · simp [h]

section
variable {Y I : Type*} [TopologicalSpace Y] [TopologicalSpace I] [DiscreteTopology I]
  {S : Y ≃ₜ Y} {φ : Y → Equiv.Perm I} (h : IsLocallyConstant φ) (d : ℕ)

omit [TopologicalSpace I] [DiscreteTopology I] in
lemma psi_lc {φ : Y → Equiv.Perm I} (h : IsLocallyConstant φ) :
    IsLocallyConstant fun y => psi d (φ y) := h.comp (psi d)

/-- The cover T_ψ of S. -/
abbrev Tpsi (S : Y ≃ₜ Y) : Y × (I × ZMod d) ≃ₜ Y × (I × ZMod d) :=
  cov S (fun y => psi d (φ y)) (psi_lc d h)

lemma lev (z : Y × (I × ZMod d)) : (Tpsi h d S z).2.2 = z.2.2+1 := rfl

lemma psi_pow (y : Y) (i : I) (n : ℕ) (hn : n+1 ≤ d) :
    (Tpsi h d S)^[n+1] (y,(i,0)) = (S^[n+1] y,(φ y i,((n+1:ℕ) : ZMod d))) := by
  induction n with
  | zero =>
    change (S y,((if (0:ZMod d) = 0 then φ y i else i),(0:ZMod d)+1)) = _
    rw [ite_eq_left rfl]; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply' S (n+1) y]
    have ne : ((n+1:ℕ) : ZMod d) ≠ 0 := fun e => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e)
      omega
    change (_,((if ((n+1:ℕ) : ZMod d) = 0 then _ else φ y i),((n+1:ℕ) : ZMod d)+1)) = _
    rw [ite_eq_right ne,Nat.cast_succ (n+1)]

lemma psi_ret (d1 : 1 ≤ d) (y : Y) (i : I) :
    ((Tpsi h d S)^d) (y,(i,0)) = ((S^d) y,(φ y i,0)) := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
  rw [hpow,hpow,psi_pow h (n+1) y i n le_rfl,ZMod.natCast_self]

/-- T is the return map of T_ψ to the level 0. -/
lemma cyc_ret (d1 : 1 ≤ d) (k : ℕ) :
    Cyc (cov (S^d) φ h) k ↔ Cyc (R0 (R := Tpsi h d S) (c := fun z => z.2.2) (lev h d)) k := by
  constructor
  · intro g
    refine g.map (π := fun z => (z.1.1,z.1.2.1)) (by fun_prop) fun z => ?_
    obtain ⟨⟨y,i,j⟩,e⟩ := z
    have e : j = 0 := e
    subst e
    have a := psi_ret (S := S) h d d1 y i
    dsimp only
    rw [R0_val,a]; rfl
  · intro g
    refine g.map (π := fun z => ⟨(z.1,(z.2,0)),rfl⟩) (by fun_prop) fun z => Subtype.ext ?_
    exact (psi_ret (S := S) h d d1 z.1 z.2).symm

/-- **r(ψ,1) = d·r(φ,d)**, for all S and φ: if the orders for T are the divisors of r and those for
T_ψ are the divisors of r', then r' = dr. -/
theorem order_psi (d1 : 1 ≤ d) {r r' : ℕ} (r1 : 1 ≤ r) (r1' : 1 ≤ r')
    (hr : ∀ k, Cyc (cov (S^d) φ h) k ↔ k ∣ r) (hr' : ∀ k, Cyc (Tpsi h d S) k ↔ k ∣ r') :
    r' = d*r := by
  have : NeZero d := ⟨by omega⟩
  have lc : Continuous fun z : Y × (I × ZMod d) => z.2.2 := by fun_prop
  have a : d ∣ r' := (hr' d).1 ⟨_,lc,lev h d⟩
  obtain ⟨s,rfl⟩ := a
  have s1 : 1 ≤ s := Nat.pos_of_mul_pos_left r1'
  have b := (hr s).1 ((cyc_ret h d d1 s).2 (((hr' _).2 dvd_rfl).down (lev h d) s1))
  have e := (hr' _).1 (((cyc_ret h d d1 r).1 ((hr r).2 dvd_rfl)).up lc (lev h d) r1)
  exact Nat.dvd_antisymm (Nat.mul_dvd_mul_left d b) e
end

/-! ### Constant labels -/

section
variable {Y I : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y] [TopologicalSpace I]
  [DiscreteTopology I] [Nonempty I]

/-- For a constant label π all of whose cycles have length k the orders are the divisors of k. -/
theorem order_const {S : Y ≃ₜ Y} (hS : NoClopen S) {d : ℕ} (d1 : 1 ≤ d) (π : Equiv.Perm I) {k : ℕ}
    (k1 : 1 ≤ k) (hπ : ∀ i (n : ℤ), (π^n) i = i ↔ (k:ℤ) ∣ n) (l : ℕ) :
    Cyc (cov (S^d) (fun _ => π) (IsLocallyConstant.const π)) l ↔ l ∣ k := by
  have : NeZero k := ⟨by omega⟩
  constructor
  · intro g
    obtain ⟨i⟩ := ‹Nonempty I›
    have p (n m : ℕ) (e : n ≡ m [MOD k]) : (π^n) i = (π^m) i := by
      have a := (hπ i ((n:ℤ)-m)).2 (Nat.modEq_iff_dvd.1 e.symm)
      have b : (π^(n:ℤ)) i = (π^(m:ℤ)) ((π^((n:ℤ)-m)) i) := by
        rw [← Equiv.Perm.mul_apply,← zpow_add]; congr 2; ring
      rw [a] at b
      simpa using b
    have := order_dvd (I := ZMod k) hS d1 (φ := fun _ => Equiv.addRight 1)
      (IsLocallyConstant.const _) (k := l)
      (g.map (π := fun z => (z.1,(π^z.2.val) i))
        (continuous_fst.prodMk ((continuous_of_discreteTopology
          (f := fun j : ZMod k => (π^j.val) i)).comp continuous_snd)) fun z => by
        change ((S^d) z.1,(π^(z.2+1).val) i) = ((S^d) z.1,π ((π^z.2.val) i))
        rw [p _ _ (val_succ z.2),pow_succ',Equiv.Perm.mul_apply])
    rwa [Nat.card_eq_fintype_card,ZMod.card] at this
  · intro g
    obtain ⟨u,hu⟩ := orb π k fun x n e => (hπ x n).1 e
    exact Cyc.dvd ⟨fun z => u z.2,continuous_of_discreteTopology.comp continuous_snd,
      fun z => hu z.2⟩ g

/-- Every divisor k of m occurs. -/
theorem order_all {S : Y ≃ₜ Y} (hS : NoClopen S) {d : ℕ} (d1 : 1 ≤ d) {m k : ℕ} (m1 : 1 ≤ m)
    (hk : k ∣ m) : ∃ π : Equiv.Perm (Fin m), ∀ l,
      Cyc (cov (S^d) (fun _ => π) (IsLocallyConstant.const π)) l ↔ l ∣ k := by
  obtain ⟨a,rfl⟩ := hk
  have k1 : 1 ≤ k := Nat.pos_of_mul_pos_right m1
  have a1 : 1 ≤ a := Nat.pos_of_mul_pos_left m1
  have : NeZero k := ⟨by omega⟩
  have : NeZero a := ⟨by omega⟩
  have : Nonempty (Fin (k*a)) := ⟨⟨0,m1⟩⟩
  have e : ZMod k × ZMod a ≃ Fin (k*a) := Fintype.equivFinOfCardEq (by simp [ZMod.card])
  refine ⟨e.permCongrHom (Equiv.addRight (1,0)),fun l =>
    order_const hS d1 _ k1 (fun i n => ?_) l⟩
  rw [← map_zpow]
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective i
  have : (e.permCongrHom (Equiv.addRight ((1,0) : ZMod k × ZMod a)^n)) (e (x,y)) =
      e ((Equiv.addRight ((1,0) : ZMod k × ZMod a)^n) (x,y)) := by
    change e ((Equiv.addRight ((1,0) : ZMod k × ZMod a)^n) (e.symm (e (x,y)))) = _
    rw [Equiv.symm_apply_apply]
  rw [this,e.injective.eq_iff,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp
end

/-! ### The case d = 1: periods of components -/

lemma Ch.count {E : Type*} [TopologicalSpace E] {T : E ≃ₜ E} {A : E → E → Prop} {k : ℕ}
    {c : E → ZMod k} (h : ∀ y, c (T y) = c y+1) (g : ∀ a b, A a b → c a = c b) :
    ∀ (l : ℕ), 1 ≤ l → ∀ y y', Ch A T l y y' → c y' = c y+l := by
  intro l l1
  induction l,l1 using Nat.le_induction with
  | base =>
    intro y y' e
    rw [← g _ _ (ch_one.1 e),h,Nat.cast_one]
  | succ l l1 ih =>
    intro y y' e
    obtain ⟨z,a,b⟩ := (ch_succ l1).1 e
    rw [ih _ _ b,← g _ _ a,h]
    push_cast; ring

section
variable {p n : ℕ} (hp : 1 ≤ p) {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
  (φ : Wd p (p+1) (n+1) → Equiv.Perm I)
include hp

/-- The cycle of order k is a factor of T_φ if and only if k divides the periods of all components
of Γ_φ. -/
theorem cyc_periods (k : ℕ) : Cyc (Tp φ) k ↔ ∀ v, k ∣ (Gp φ).per v := by
  classical
  have := cpt hp (I := I)
  constructor
  · rintro ⟨c,c1,c2⟩ v
    obtain ⟨z,rfl⟩ := vt_surj v
    obtain ⟨N,hN⟩ := (BX p (p+1) I).unif c1
    have hh : max N n+n ≤ max N n+max N n := by omega
    rw [← win_period hp φ hh z,Nat.dvd_setGcd_iff]
    intro l hl
    have l1 : 1 ≤ l := ((star' φ hh l z z).1 hl).1
    have := Ch.count c2 (fun a b e => hN a b ((BX p (p+1) I).anti _ _ _ _ (le_max_left _ _) e))
      l l1 z z hl
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by simpa using this)
  · intro h
    have R : (Gp φ).Rec := Gam_rec hp (by omega) φ n 0 (by omega)
    let s : Setoid (Wd p (p+1) n × I) := ⟨(Gp φ).Weak,.refl,.symm,.trans⟩
    let ρ (v : Wd p (p+1) n × I) := (Quotient.mk s v).out
    have hρ (v) : (Gp φ).Weak (ρ v) v := Quotient.exact (s := s) (Quotient.out_eq _)
    choose κ hκ using fun v => (Gp φ).exists_pot R v
    let F (r u : Wd p (p+1) n × I) : ZMod k := ZMod.castHom (h r) (ZMod k) (κ r u)
    refine ⟨fun z => F (ρ (vt n z)) (vt n z),
      (continuous_of_discreteTopology (f := fun u => F (ρ u) u)).comp vt_cont,fun z => ?_⟩
    obtain ⟨e,e1,e2⟩ := vt_step φ z
    dsimp only
    rw [← e1,← e2]
    have a : ρ ((Gp φ).t e) = ρ ((Gp φ).o e) :=
      congrArg Quotient.out (Quotient.sound (s := s) (Gr.Weak.edge (Gp φ) e).symm)
    rw [a]
    simp only [F]
    rw [hκ _ e (hρ _),map_add,map_one]

variable [Nonempty I]

/-- **Theorem 4.** For X = X_{p,p+1} and T(x,i) = (S^d x, φ(x[0,n])i) the cycles that are factors of
T are those of order dividing a number r, which divides m. The number dr is the gcd of the periods of
the components of Γ_ψ. (For d = 1 see also `thm4_one`.) -/
theorem thm4 {d : ℕ} (d1 : 1 ≤ d) : ∃ r, 1 ≤ r ∧ r ∣ Nat.card I ∧
    (∀ k, Cyc (cov (Sx p (p+1)^d) (fun x => φ (win x 0 (n+1))) (lab_lc φ)) k ↔ k ∣ r) ∧
    Nat.setGcd (range (Gp fun w => psi d (φ w)).per) = d*r := by
  have : NeZero d := ⟨by omega⟩
  have := X_compact hp (show p < p+1 by omega)
  have := X_nonempty hp (show p < p+1 by omega)
  obtain ⟨r,r1,r2,r3⟩ := orders Nat.card_pos fun k hk =>
    order_dvd (no_clopen hp) d1 (lab_lc φ) hk
  refine ⟨r,r1,r2,r3,?_⟩
  have g (k : ℕ) : Cyc (Tp fun w => psi d (φ w)) k ↔
      k ∣ Nat.setGcd (range (Gp fun w => psi d (φ w)).per) := by
    rw [cyc_periods hp,Nat.dvd_setGcd_iff]
    exact forall_mem_range.symm
  refine order_psi (lab_lc φ) d d1 r1 (Nat.pos_of_ne_zero fun e => ?_) r3 g
  have := cpt hp (I := I × ZMod d)
  exact cyc_zero ((g 0).2 (by rw [e]))

/-- **Theorem 4** for d = 1: r(φ,1) is the gcd of the periods of all components of Γ_φ. -/
theorem thm4_one : Nat.setGcd (range (Gp φ).per) ∣ Nat.card I ∧
    ∀ k, Cyc (Tp φ) k ↔ k ∣ Nat.setGcd (range (Gp φ).per) := by
  have g (k : ℕ) : Cyc (Tp φ) k ↔ k ∣ Nat.setGcd (range (Gp φ).per) := by
    rw [cyc_periods hp,Nat.dvd_setGcd_iff]
    exact forall_mem_range.symm
  refine ⟨?_,g⟩
  have := X_compact hp (show p < p+1 by omega)
  have := X_nonempty hp (show p < p+1 by omega)
  have a := (g _).2 dvd_rfl
  refine order_dvd (no_clopen hp) le_rfl (lab_lc φ) (φ := fun x => φ (win x 0 (n+1))) ?_
  rw [pow_one]
  exact a

/-- **Every divisor k of m is r(φ,d) for some φ.** -/
theorem thm4_all {d m k : ℕ} (d1 : 1 ≤ d) (m1 : 1 ≤ m) (hk : k ∣ m) (n : ℕ) :
    ∃ φ : Wd p (p+1) (n+1) → Equiv.Perm (Fin m), ∀ l,
      Cyc (cov (Sx p (p+1)^d) (fun x => φ (win x 0 (n+1))) (lab_lc φ)) l ↔ l ∣ k := by
  have := X_compact hp (show p < p+1 by omega)
  have := X_nonempty hp (show p < p+1 by omega)
  obtain ⟨π,h⟩ := order_all (no_clopen hp) d1 m1 hk
  exact ⟨fun _ => π,h⟩

/-- **The minimal distal factors of T are exactly the cycles of order dividing r(φ,d)**: the first
direction, given Furstenberg's theorem. -/
theorem distal_X.{u} (furst : Furstenberg.{u}) {d : ℕ} (d1 : 1 ≤ d) {Z : Type u} [MetricSpace Z]
    [CompactSpace Z] {R : Z ≃ₜ Z} (m : Min R) (dis : Distal R) {π : X p (p+1) × I → Z}
    (hπ : Continuous π)
    (e : ∀ z, π (cov (Sx p (p+1)^d) (fun x => φ (win x 0 (n+1))) (lab_lc φ) z) = R (π z)) :
    ∃ k, 1 ≤ k ∧ Cyc (cov (Sx p (p+1)^d) (fun x => φ (win x 0 (n+1))) (lab_lc φ)) k ∧
      ∃ e : Z ≃ₜ ZMod k, ∀ z, e (R z) = e z+1 := by
  have := X_compact hp (show p < p+1 by omega)
  have := X_zero hp (show p < p+1 by omega) I
  obtain ⟨k,k1,-,g,hg⟩ := thm3 furst (X_hyp hp).1 (X_hyp hp).2 d1 (lab_lc φ) m dis hπ e
  exact ⟨k,k1,Cyc.map ⟨g,g.continuous,hg⟩ hπ e,g,hg⟩

omit [Finite I] [Nonempty I] [DiscreteTopology I] [TopologicalSpace I] in
/-- **m = 1**: no power S^d has a minimal distal factor with more than one point. -/
theorem no_distal.{u} (furst : Furstenberg.{u}) {d : ℕ} (d1 : 1 ≤ d) {Z : Type u} [MetricSpace Z]
    [CompactSpace Z] {R : Z ≃ₜ Z} (m : Min R) (dis : Distal R) {π : X p (p+1) → Z}
    (hπ : Continuous π) (e : ∀ x, π ((Sx p (p+1)^d) x) = R (π x)) : Subsingleton Z := by
  have := X_compact hp (show p < p+1 by omega)
  have := X_zero hp (show p < p+1 by omega) Unit
  obtain ⟨k,-,k2,g,-⟩ := thm3 (I := Unit) furst (X_hyp hp).1 (X_hyp hp).2 d1
    (φ := fun _ => 1) (IsLocallyConstant.const _) m dis (π := fun z => π z.1)
    (hπ.comp continuous_fst) fun z => e z.1
  rw [Nat.card_unique,Nat.dvd_one] at k2
  subst k2
  exact g.injective.subsingleton
end

/-! ### Cycles are minimal and distal -/

/-- The rotation of the cycle. -/
def rot (k : ℕ) : ZMod k ≃ₜ ZMod k := Homeomorph.addRight 1

/-- The other direction: a cycle is minimal, it is distal for every metric, and a map with
c∘T = c+1 is onto. -/
theorem cycle_ok {k : ℕ} (k1 : 1 ≤ k) : Min (rot k) ∧
    (∀ (M : MetricSpace (ZMod k)), M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ZMod k)) →
      ∀ x y : ZMod k, x ≠ y → ∃ δ > 0, ∀ n : ℤ, δ ≤ M.dist ((rot k^n) x) ((rot k^n) y)) ∧
    ∀ {E : Type*} [TopologicalSpace E] [Nonempty E] {T : E ≃ₜ E} {c : E → ZMod k},
      (∀ y, c (T y) = c y+1) → Function.Surjective c := by
  classical
  have : NeZero k := ⟨by omega⟩
  refine ⟨fun C _ h => ?_,fun M _ x y ne => ?_,fun {E} _ _ T c h j => ?_⟩
  · rcases C.eq_empty_or_nonempty with g | ⟨x,hx⟩
    · exact .inl g
    · refine .inr (eq_univ_of_forall fun y => ?_)
      have a (n : ℕ) : x+n ∈ C := by
        induction n with
        | zero => simpa using hx
        | succ n ih => rw [Nat.cast_succ,← add_assoc]; exact (h _).2 ih
      have := a (y-x).val
      rwa [ZMod.natCast_zmod_val,add_sub_cancel] at this
  · let A : Finset (ZMod k × ZMod k) := Finset.univ.filter fun a => a.1 ≠ a.2
    obtain ⟨a,ha,hm⟩ := A.exists_min_image (fun a => M.dist a.1 a.2) ⟨(x,y),by simp [A,ne]⟩
    refine ⟨M.dist a.1 a.2,?_,fun n => hm ((rot k^n) x,(rot k^n) y) (by simp [A,ne])⟩
    exact @dist_pos _ M _ _ |>.2 (by simpa [A] using ha)
  · obtain ⟨y⟩ := ‹Nonempty E›
    refine ⟨(T^(j-c y).val) y,?_⟩
    rw [c_pow h,ZMod.natCast_zmod_val]; ring

end Kol.Fc
#print axioms Kol.Fc.thm4
#print axioms Kol.Fc.thm4_one
#print axioms Kol.Fc.thm4_all
#print axioms Kol.Fc.distal_X
#print axioms Kol.Fc.no_distal
#print axioms Kol.Fc.cycle_ok
