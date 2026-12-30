import FcLang

/-! results/structure/finite-covers, Section 4: covers with finitely many sheets, ε-chains, the
translation of chains into walks, and Theorem 1. -/
namespace Kol.Fc
open Set

/-! ### Graphs: loops with a prescribed first edge -/

namespace Gr
variable {V E : Type*} {G : Gr V E} {v : V}

lemma per_loops (R : G.Rec) (e : E) :
    Nat.setGcd {k | 1 ≤ k ∧ G.Dir (k-1) (G.t e) (G.o e)} = G.per (G.o e) := by
  apply Nat.dvd_antisymm
  · rw [per,Nat.dvd_setGcd_iff]
    rintro n ⟨w,hw,c⟩
    obtain ⟨a,ha⟩ := hw.dir R
    obtain ⟨b,hb⟩ := hw.symm.dir R
    obtain ⟨m,hm⟩ := R e
    set g := Nat.setGcd {k | 1 ≤ k ∧ G.Dir (k-1) (G.t e) (G.o e)}
    have h1 : g ∣ m+(a+b)+1 := Nat.setGcd_dvd_of_mem ⟨by omega,hm.append (ha.append hb)⟩
    have h2 : g ∣ m+(a+n+b)+1 :=
      Nat.setGcd_dvd_of_mem ⟨by omega,hm.append ((ha.append c).append hb)⟩
    rw [show m+(a+n+b)+1 = m+(a+b)+1+n by ring] at h2
    exact (Nat.dvd_add_right h1).1 h2
  · rw [Nat.dvd_setGcd_iff]
    rintro k ⟨h1,h2⟩
    have := per_dvd (Weak.refl _) (Dir.cons e h2)
    rwa [Nat.sub_add_cancel h1] at this

lemma per_pos (R : G.Rec) (e : E) : 0 < G.per (G.o e) := by
  obtain ⟨m,hm⟩ := R e
  exact Nat.pos_of_dvd_of_pos (per_dvd (Weak.refl _) (Dir.cons e hm)) (Nat.succ_pos _)

lemma all_large' [Finite V] (R : G.Rec) {k : ℕ} (hk : k = G.per v) {κ : V → ZMod k}
    (hκ : G.Pot v κ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ u w, G.Weak v u → G.Weak v w → κ w = κ u+n → G.Dir n u w := by
  subst hk
  exact all_large R hκ

end Gr

/-! ### Covers and chains -/

section
variable {Y I : Type*} [TopologicalSpace Y] [TopologicalSpace I] [DiscreteTopology I]

lemma cov_aux {φ : Y → Equiv.Perm I} (h : IsLocallyConstant φ) {f : Y × I → Y}
    (hf : Continuous f) (g : Equiv.Perm I → Equiv.Perm I) :
    Continuous fun z : Y × I => g (φ (f z)) z.2 := by
  let _ : TopologicalSpace (Equiv.Perm I) := ⊥
  have : DiscreteTopology (Equiv.Perm I) := ⟨rfl⟩
  have a : Continuous fun z : Equiv.Perm I × I => g z.1 z.2 := continuous_of_discreteTopology
  exact a.comp ((h.continuous.comp hf).prodMk continuous_snd)

/-- The cover (y,i) ↦ (S y, φ(y) i) of a homeomorphism S with sheets I. -/
def cov (S : Y ≃ₜ Y) (φ : Y → Equiv.Perm I) (h : IsLocallyConstant φ) : Y × I ≃ₜ Y × I where
  toFun z := (S z.1,φ z.1 z.2)
  invFun z := (S.symm z.1,(φ (S.symm z.1))⁻¹ z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := (S.continuous.comp continuous_fst).prodMk (cov_aux h continuous_fst id)
  continuous_invFun := (S.symm.continuous.comp continuous_fst).prodMk
    (cov_aux h (S.symm.continuous.comp continuous_fst) fun a => a⁻¹)
end

/-- A chain of length k ≥ 1 from y to y': y = y₀, …, y_k = y' with R(T y_j, y_{j+1}) for j < k. -/
def Ch {E : Type*} (R : E → E → Prop) (T : E → E) (k : ℕ) (y y' : E) : Prop :=
  1 ≤ k ∧ ∃ s : ℕ → E, s 0 = y ∧ s k = y' ∧ ∀ j < k, R (T (s j)) (s (j+1))

/-- Two points are closer than ε for the metric M. -/
def near {E : Type*} (M : MetricSpace E) (ε : ℝ) (y y' : E) : Prop := M.dist y y' < ε

lemma Ch.mono {E : Type*} {R R' : E → E → Prop} {T : E → E} {k : ℕ} {y y' : E}
    (h : ∀ a b, R a b → R' a b) (c : Ch R T k y y') : Ch R' T k y y' := by
  obtain ⟨k1,s,h0,h1,h2⟩ := c
  exact ⟨k1,s,h0,h1,fun j hj => h _ _ (h2 j hj)⟩

lemma ch_one {E : Type*} {R : E → E → Prop} {T : E → E} {y y' : E} :
    Ch R T 1 y y' ↔ R (T y) y' := by
  constructor
  · rintro ⟨-,s,rfl,rfl,h⟩
    exact h 0 (by omega)
  · intro h
    refine ⟨le_rfl,fun j => if j = 0 then y else y',by simp,by simp,fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simpa using h

lemma ch_succ {E : Type*} {R : E → E → Prop} {T : E → E} {y y' : E} {k : ℕ} (hk : 1 ≤ k) :
    Ch R T (k+1) y y' ↔ ∃ z, R (T y) z ∧ Ch R T k z y' := by
  constructor
  · rintro ⟨-,s,rfl,rfl,h⟩
    exact ⟨s 1,h 0 (by omega),hk,fun j => s (j+1),rfl,rfl,fun j hj => h (j+1) (by omega)⟩
  · rintro ⟨z,h,-,s,rfl,rfl,g⟩
    refine ⟨by omega,fun j => Nat.casesOn j y s,rfl,rfl,fun j hj => ?_⟩
    rcases j with _ | j
    · exact h
    · exact g j (by omega)

/-- On a compact space, distances of a metric of the topology and the relations of `Bas` bound each
other. -/
lemma bridge {Y : Type*} [t : TopologicalSpace Y] [CompactSpace Y] (B : Bas Y) (M : MetricSpace Y)
    (hM : M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t) :
    (∀ ε > 0, ∃ N, ∀ x y, B.E N x y → near M ε x y) ∧
      ∀ N, ∃ ε > 0, ∀ x y, near M ε x y → B.E N x y := by
  subst hM
  constructor
  · intro ε h
    obtain ⟨N,hN⟩ := B.cover (fun x => Metric.ball x (ε/2))
      fun x => Metric.ball_mem_nhds x (half_pos h)
    refine ⟨N,fun x y e => ?_⟩
    obtain ⟨z,hz⟩ := hN x
    have a := Metric.mem_ball.1 (hz x (B.refl _ _))
    have b := Metric.mem_ball'.1 (hz y e)
    have c := dist_triangle x z y
    change dist x y < ε
    linarith
  · intro N
    obtain ⟨δ,h,hδ⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set Y)) isCompact_univ
      (c := fun x => {y | B.E N x y}) (fun x => B.op N x)
      fun x _ => mem_iUnion.2 ⟨x,B.refl _ _⟩
    refine ⟨δ,h,fun x y e => ?_⟩
    obtain ⟨z,hz⟩ := hδ x (mem_univ x)
    have a : B.E N z x := hz (Metric.mem_ball_self h)
    have b : B.E N z y := hz (Metric.mem_ball'.2 e)
    exact B.trans _ _ _ _ (B.symm _ _ _ a) b

/-! ### Covers of X and walks -/

section
variable {p q n : ℕ} {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

omit [TopologicalSpace I] [DiscreteTopology I] in
lemma lab_lc (φ : Wd p q (n+1) → Equiv.Perm I) :
    IsLocallyConstant fun x : X p q => φ (win x 0 (n+1)) :=
  ((IsLocallyConstant.iff_continuous _).2 (win_cont 0 (n+1))).comp φ

/-- T_φ(x,i) = (Sx, φ(x[0,n+1)) i). -/
def Tp (φ : Wd p q (n+1) → Equiv.Perm I) : X p q × I ≃ₜ X p q × I :=
  cov (Sx p q) (fun x => φ (win x 0 (n+1))) (lab_lc φ)

/-- Γ_φ. -/
abbrev Gp (φ : Wd p q (n+1) → Equiv.Perm I) : Gr (Wd p q n × I) (Wd p q (n+1) × I) :=
  Gam φ n 0 (by omega)

/-- The vertex (x[0,n),i) of Γ_φ. -/
def vt (n : ℕ) (z : X p q × I) : Wd p q n × I := (win z.1 0 n,z.2)

/-- (N,N)-closeness: the same letters on [-N,N) and the same sheet. -/
def BX (p q : ℕ) (I : Type*) [TopologicalSpace I] [DiscreteTopology I] : Bas (X p q × I) :=
  (rowBas (X p q)).prod I

def vN (N : ℕ) (z : X p q × I) : Wd p q (N+N) × I := (win z.1 (-N) (N+N),z.2)
def eN (N : ℕ) (z : X p q × I) : Wd p q (N+N+1) × I := (win z.1 (-N) (N+N+1),z.2)

lemma vN_iff {N : ℕ} {z w : X p q × I} : vN N z = vN N w ↔ (BX p q I).E N z w := by
  rw [vN,vN,Prod.ext_iff]
  refine and_congr ?_ Iff.rfl
  dsimp only
  rw [win_iff]
  constructor
  · intro h i h1 h2
    obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i+N by omega)
    have := h j (by omega)
    rwa [show -(N:ℤ)+j = i by omega] at this
  · intro h i hi
    exact h _ (by omega) (by omega)

variable (φ : Wd p q (n+1) → Equiv.Perm I) {N : ℕ}

omit [TopologicalSpace I] [DiscreteTopology I] in
lemma eN_o (h : N+n ≤ N+N) (z : X p q × I) : (Gam φ (N+N) N h).o (eN N z) = vN N z :=
  Prod.ext (o_win _ _ _) rfl

lemma Tp_apply (z : X p q × I) : Tp φ z = (Sx p q z.1,φ (win z.1 0 (n+1)) z.2) := rfl

lemma win_Sx (x : X p q) (a : ℤ) (N : ℕ) : win (Sx p q x) a N = win x (a+1) N := by
  simpa using sh_iter 1 x a N

lemma eN_t (h : N+n ≤ N+N) (z : X p q × I) :
    (Gam φ (N+N) N h).t (eN N z) = vN N (Tp φ z) := by
  refine Prod.ext ?_ ?_
  · refine (t_win z.1 _ _).trans ?_
    rw [vN,Tp_apply]; exact (win_Sx _ _ _).symm
  · change φ (res (n+1) N _ (win z.1 (-N) (N+N+1))) z.2 = φ (win z.1 0 (n+1)) z.2
    rw [res_win,neg_add_cancel]

omit [TopologicalSpace I] [DiscreteTopology I] in
lemma eN_surj (N : ℕ) : Function.Surjective (eN N : X p q × I → _) := fun e => by
  obtain ⟨x,hx⟩ := exists_win e.1 (-N)
  exact ⟨(x,e.2),Prod.ext hx rfl⟩

/-- **(∗)** Chains of length k+1 from z to w are walks of length k+1 that start with the edge of z,
that is, walks of length k from the end of this edge to the vertex of w. -/
theorem star (h : N+n ≤ N+N) (k : ℕ) : ∀ z w : X p q × I,
    Ch ((BX p q I).E N) (Tp φ) (k+1) z w ↔
      (Gam φ (N+N) N h).Dir k ((Gam φ (N+N) N h).t (eN N z)) (vN N w) := by
  induction k with
  | zero =>
    intro z w
    rw [ch_one,← vN_iff,eN_t]
    constructor
    · intro g; rw [g]; exact .nil _
    · intro g
      generalize vN N (Tp φ z) = a at g ⊢
      generalize vN N w = b at g ⊢
      cases g; rfl
  | succ k ih =>
    intro z w
    rw [ch_succ (by omega)]
    constructor
    · rintro ⟨y,h1,h2⟩
      have := Gr.Dir.cons _ ((ih y w).1 h2)
      rwa [eN_o,← vN_iff.2 h1,← eN_t φ h] at this
    · generalize hu : (Gam φ (N+N) N h).t (eN N z) = u
      intro g
      cases g with
      | cons e g =>
        obtain ⟨y,rfl⟩ := eN_surj N e
        refine ⟨y,vN_iff.1 ?_,(ih y w).2 g⟩
        rw [← eN_t φ h,hu,eN_o]

lemma star' (h : N+n ≤ N+N) (k : ℕ) (z w : X p q × I) :
    Ch ((BX p q I).E N) (Tp φ) k z w ↔ 1 ≤ k ∧
      (Gam φ (N+N) N h).Dir (k-1) ((Gam φ (N+N) N h).t (eN N z)) (vN N w) := by
  rcases k with _ | k
  · simp [Ch]
  · rw [star φ h]; simp

omit [TopologicalSpace I] [DiscreteTopology I] in
lemma vt_vN (h : N+n ≤ N+N) (z : X p q × I) : (res n N h (vN N z).1,(vN N z).2) = vt n z := by
  simp only [vN,vt,res_win,neg_add_cancel]

/-- T_φ moves along an edge of Γ_φ. -/
lemma vt_step (z : X p q × I) : ∃ e, (Gp φ).o e = vt n z ∧ (Gp φ).t e = vt n (Tp φ z) := by
  refine ⟨(win z.1 0 (n+1),z.2),Prod.ext (o_win _ _ _) rfl,Prod.ext ?_ ?_⟩
  · exact (t_win _ _ _).trans (win_Sx _ _ _).symm
  · change φ (res (n+1) 0 _ (win z.1 0 (n+1))) z.2 = _
    rw [res_id]; rfl

omit [TopologicalSpace I] [DiscreteTopology I] in
lemma vt_surj : Function.Surjective (vt n : X p q × I → _) := fun v => by
  obtain ⟨x,hx⟩ := exists_win v.1 0
  exact ⟨(x,v.2),Prod.ext hx rfl⟩

omit [DiscreteTopology I] in
lemma vt_cont : Continuous (vt n : X p q × I → _) :=
  ((win_cont 0 n).comp continuous_fst).prodMk continuous_snd

end

/-! ### Theorem 1 -/

section
variable {p n : ℕ} (hp : 1 ≤ p) {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
  (φ : Wd p (p+1) (n+1) → Equiv.Perm I) (M : MetricSpace (X p (p+1) × I))
  (hM : M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd)

omit [DiscreteTopology I] in
include hp in
lemma cpt : CompactSpace (X p (p+1) × I) := by
  have := X_compact hp (show p < p+1 by omega)
  infer_instance

omit [TopologicalSpace I] [DiscreteTopology I] in
include hp in
/-- **Theorem 1(a)**, the graph: weak components of Γ_φ are strongly connected. -/
theorem thm1_graph {v w : Wd p (p+1) n × I} (h : (Gp φ).Weak v w) : ∃ k, (Gp φ).Dir k v w :=
  h.dir (Gam_rec hp (by omega) φ _ _ _)

include hp in
/-- Window chains join exactly the points over one component. -/
lemma win_chain {N : ℕ} (h : N+n ≤ N+N) (z w : X p (p+1) × I) :
    (∃ k, Ch ((BX p (p+1) I).E N) (Tp φ) k z w) ↔ (Gp φ).Weak (vt n z) (vt n w) := by
  have R := Gam_rec hp (show p < p+1 by omega) φ (N+N) N h
  have g := (Gam_same hp φ (N+N) N h).1 (vN N z).1 (vN N w).1 (vN N z).2 (vN N w).2
  rw [vt_vN,vt_vN] at g
  rw [← g]
  constructor
  · rintro ⟨k,c⟩
    obtain ⟨-,d⟩ := (star' φ h k z w).1 c
    have := Gr.Weak.edge (Gam φ (N+N) N h) (eN N z)
    rw [eN_o] at this
    exact this.trans d.weak
  · intro c
    have := Gr.Weak.edge (Gam φ (N+N) N h) (eN N z)
    rw [eN_o] at this
    obtain ⟨k,d⟩ := (this.symm.trans c).dir R
    exact ⟨k+1,(star φ h k z w).2 d⟩

include hp hM in
/-- **Theorem 1(b)**: ε-chains for every ε exist from z to w if and only if the vertices of z and w
lie in one component of Γ_φ. In particular they then exist both ways. -/
theorem thm1_chain (z w : X p (p+1) × I) :
    (∀ ε > 0, ∃ k, Ch (near M ε) (Tp φ) k z w) ↔ (Gp φ).Weak (vt n z) (vt n w) := by
  have := cpt (I := I) hp
  obtain ⟨b1,b2⟩ := bridge (BX p (p+1) I) M hM
  constructor
  · intro h
    obtain ⟨ε,e0,he⟩ := b2 n
    obtain ⟨k,c⟩ := h ε e0
    exact (win_chain hp φ le_rfl z w).1 ⟨k,c.mono he⟩
  · intro h ε e0
    obtain ⟨N,hN⟩ := b1 ε e0
    obtain ⟨k,c⟩ := (win_chain hp φ (show max N n+n ≤ max N n+max N n by omega) z w).2 h
    exact ⟨k,c.mono fun a b g => hN _ _ ((BX p (p+1) I).anti _ _ _ _ (le_max_left _ _) g)⟩

include hp hM in
/-- **Theorem 1(a)**: every point is chain recurrent. -/
theorem thm1_recurrent (z : X p (p+1) × I) : ∀ ε > 0, ∃ k, Ch (near M ε) (Tp φ) k z z :=
  (thm1_chain hp φ M hM z z).2 (.refl _)

/-- C_𝒦, for the component 𝒦 of v. -/
def CK (v : Wd p (p+1) n × I) : Set (X p (p+1) × I) := {z | (Gp φ).Weak v (vt n z)}

omit [Finite I] in
/-- **Theorem 1(b)**: the sets C_𝒦 are clopen, not empty, invariant, and distinct for distinct
components. -/
theorem thm1_CK (v w : Wd p (p+1) n × I) : IsClopen (CK φ v) ∧ (CK φ v).Nonempty ∧
    (∀ z, Tp φ z ∈ CK φ v ↔ z ∈ CK φ v) ∧ (CK φ v = CK φ w ↔ (Gp φ).Weak v w) := by
  have ne (v : Wd p (p+1) n × I) : ∃ z, vt n z = v := vt_surj v
  refine ⟨(isClopen_discrete {u | (Gp φ).Weak v u}).preimage vt_cont,?_,fun z => ?_,?_,?_⟩
  · obtain ⟨z,hz⟩ := ne v
    exact ⟨z,by rw [CK,mem_ofPred_eq,hz]; exact .refl _⟩
  · obtain ⟨e,h1,h2⟩ := vt_step φ z
    have := Gr.Weak.edge (Gp φ) e
    rw [h1,h2] at this
    exact ⟨fun h => h.trans this.symm,fun h => h.trans this⟩
  · intro h
    obtain ⟨z,hz⟩ := ne w
    have a : z ∈ CK φ w := by rw [CK,mem_ofPred_eq,hz]; exact .refl _
    rw [← h,CK,mem_ofPred_eq,hz] at a
    exact a
  · intro h
    ext z
    exact ⟨fun g => h.symm.trans g,fun g => h.trans g⟩

include hp in
lemma win_period {N : ℕ} (h : N+n ≤ N+N) (z : X p (p+1) × I) :
    Nat.setGcd {k | Ch ((BX p (p+1) I).E N) (Tp φ) k z z} = (Gp φ).per (vt n z) := by
  have R := Gam_rec hp (show p < p+1 by omega) φ (N+N) N h
  have g := (Gam_same hp φ (N+N) N h).2 (vN N z).1 (vN N z).2
  rw [vt_vN] at g
  have l := Gr.per_loops R (eN N z)
  rw [eN_o] at l
  rw [← g]
  refine Eq.trans ?_ l
  congr 1
  ext k
  exact star' φ h k z z

include hp hM in
/-- **Theorem 1(c)**: the period of the chain component of z is the period of the component of Γ_φ:
for all small ε it is the gcd of the lengths of the ε-chains from z to z. -/
theorem thm1_period (z : X p (p+1) × I) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
    Nat.setGcd {k | Ch (near M ε) (Tp φ) k z z} = (Gp φ).per (vt n z) := by
  have := cpt (I := I) hp
  obtain ⟨b1,b2⟩ := bridge (BX p (p+1) I) M hM
  obtain ⟨ε₀,e0,he⟩ := b2 n
  refine ⟨ε₀,e0,fun ε e1 e2 => ?_⟩
  obtain ⟨N,hN⟩ := b1 ε e1
  apply Nat.dvd_antisymm
  · rw [← win_period hp φ (show max N n+n ≤ max N n+max N n by omega) z,Nat.dvd_setGcd_iff]
    intro k c
    exact Nat.setGcd_dvd_of_mem (Ch.mono (fun a b g =>
      hN _ _ ((BX p (p+1) I).anti _ _ _ _ (le_max_left _ _) g)) c)
  · rw [← win_period hp φ (le_refl (n+n)) z,Nat.dvd_setGcd_iff]
    intro k c
    exact Nat.setGcd_dvd_of_mem (Ch.mono (fun a b g => he a b (lt_of_lt_of_le g e2)) c)

omit [TopologicalSpace I] [DiscreteTopology I] [Finite I] in
/-- A potential of Γ_φ gives one of every Γ_{N,N}. -/
lemma pot_pull [Finite I] (hp : 1 ≤ p) {N k : ℕ} (h : N+n ≤ N+N) {κ : Wd p (p+1) n × I → ZMod k}
    {v : Wd p (p+1) (N+N) × I} (hκ : (Gp φ).Pot (res n N h v.1,v.2) κ) :
    (Gam φ (N+N) N h).Pot v fun u => κ (res n N h u.1,u.2) := by
  intro e he
  have g := (Gam_same hp φ (N+N) N h).1 v.1 ((Gam φ (N+N) N h).o e).1 v.2 ((Gam φ (N+N) N h).o e).2
  have a := hκ (res (n+1) N (by omega) e.1,e.2)
  have o : (Gp φ).o (res (n+1) N (by omega) e.1,e.2) =
      (res n N h ((Gam φ (N+N) N h).o e).1,((Gam φ (N+N) N h).o e).2) := by
    refine Prod.ext ?_ rfl
    simp only [Gam,Gr.lift,Rz,res_res,add_zero,zero_add]
  have t : (Gp φ).t (res (n+1) N (by omega) e.1,e.2) =
      (res n N h ((Gam φ (N+N) N h).t e).1,((Gam φ (N+N) N h).t e).2) := by
    refine Prod.ext ?_ ?_
    · simp only [Gam,Gr.lift,Rz,res_res,add_comm N 1]
    · simp only [Gam,Gr.lift,res_id]
  rw [o,t] at a
  exact a (g.1 he)

include hp in
lemma win_large (v : Wd p (p+1) n × I) : ∃ κ : Wd p (p+1) n × I → ZMod ((Gp φ).per v),
    (Gp φ).Pot v κ ∧ ∀ N (_ : N+n ≤ N+N), ∃ L, ∀ l ≥ L, ∀ z w, z ∈ CK φ v → w ∈ CK φ v →
      κ (vt n z) = κ (vt n w) →
        Ch ((BX p (p+1) I).E N) (Tp φ) (l*(Gp φ).per v) z w := by
  have R0 := Gam_rec hp (show p < p+1 by omega) φ n 0 (by omega)
  obtain ⟨κ,hκ⟩ := Gr.exists_pot R0 v
  refine ⟨κ,hκ,fun N h => ?_⟩
  have R := Gam_rec hp (show p < p+1 by omega) φ (N+N) N h
  obtain ⟨a,rfl⟩ := vt_surj v
  have hv := vt_vN h a
  have pos : 0 < (Gp φ).per (vt n a) := by
    obtain ⟨e,h1,-⟩ := vt_step φ a
    rw [← h1]
    exact Gr.per_pos R0 e
  obtain ⟨L,hL⟩ := Gr.all_large' R (v := vN N a)
    (((Gam_same hp φ (N+N) N h).2 _ _).trans (congrArg (Gp φ).per hv)).symm (pot_pull φ hp h (by rw [hv]; exact hκ))
  refine ⟨L+1,fun l hl z w hz hw e => (star' φ h _ z w).2 ?_⟩
  have big : L+1 ≤ l*(Gp φ).per (vt n a) := hl.trans (Nat.le_mul_of_pos_right l pos)
  refine ⟨by omega,?_⟩
  have W (y : X p (p+1) × I) (hy : y ∈ CK φ (vt n a)) :
      (Gam φ (N+N) N h).Weak (vN N a) (vN N y) := by
    refine ((Gam_same hp φ (N+N) N h).1 _ _ _ _).2 ?_
    change (Gp φ).Weak (res n N h (vN N a).1,(vN N a).2) (res n N h (vN N y).1,(vN N y).2)
    rw [hv,vt_vN]; exact hy
  have hz' := ((thm1_CK φ (vt n a) (vt n a)).2.2.1 z).2 hz
  rw [eN_t]
  refine hL _ (by omega) _ _ (W _ hz') (W _ hw) ?_
  simp only [vt_vN]
  obtain ⟨d,h1,h2⟩ := vt_step φ z
  have s := hκ d (by rw [h1]; exact hz)
  rw [h1,h2] at s
  have c : ((1+(l*(Gp φ).per (vt n a)-1) : ℕ) : ZMod ((Gp φ).per (vt n a))) = 0 := by
    rw [show 1+(l*(Gp φ).per (vt n a)-1) = l*(Gp φ).per (vt n a) by omega]
    simp
  rw [Nat.cast_add,Nat.cast_one] at c
  rw [s,← e,add_assoc,c,add_zero]

include hp hM in
/-- **Theorem 1(c)**: there is a continuous κ on C_𝒦 with values in ℤ/k, k the period, that grows by
1 under T_φ, and points with the same value are joined by ε-chains of the length lk for all
large l. -/
theorem thm1_kappa (v : Wd p (p+1) n × I) : ∃ κ : X p (p+1) × I → ZMod ((Gp φ).per v),
    Continuous κ ∧ (∀ z ∈ CK φ v, κ (Tp φ z) = κ z+1) ∧
      ∀ ε > 0, ∃ L, ∀ l ≥ L, ∀ z ∈ CK φ v, ∀ w ∈ CK φ v, κ z = κ w →
        Ch (near M ε) (Tp φ) (l*(Gp φ).per v) z w := by
  have := cpt (I := I) hp
  obtain ⟨b1,-⟩ := bridge (BX p (p+1) I) M hM
  obtain ⟨κ,h1,h2⟩ := win_large hp φ v
  refine ⟨fun z => κ (vt n z),continuous_of_discreteTopology.comp vt_cont,fun z hz => ?_,
    fun ε e0 => ?_⟩
  · obtain ⟨d,o,t⟩ := vt_step φ z
    have s := h1 d (by rw [o]; exact hz)
    rwa [o,t] at s
  · obtain ⟨N,hN⟩ := b1 ε e0
    obtain ⟨L,hL⟩ := h2 (max N n) (by omega)
    exact ⟨L,fun l hl z hz w hw e => (hL l hl z w hz hw e).mono fun a b g =>
      hN _ _ ((BX p (p+1) I).anti _ _ _ _ (le_max_left _ _) g)⟩
end

end Kol.Fc
#print axioms Kol.Fc.thm1_chain
#print axioms Kol.Fc.thm1_CK
#print axioms Kol.Fc.thm1_period
#print axioms Kol.Fc.thm1_kappa
