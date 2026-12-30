import FxBase
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# structure/fixed-columns, §3: the spectral gap

Two permutations A, B of a finite set that exchange two classes of size K, such that BA⁻¹ and its
conjugate A(BA⁻¹)A⁻¹ join any two points of a class. Then the random walk with steps A, B gets close
to the uniform law on a class, at an explicit rate.
-/

namespace Kol.Fx
open Finset

/-! ### A Poincaré inequality -/

section poinc
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- |φ(a) − φ(b)| as a function of the edge {a,b}. -/
def wt (φ : X → ℝ) : Sym2 X → ℝ := Sym2.lift ⟨fun a b => |φ a-φ b|,fun _ _ => abs_sub_comm _ _⟩

omit [Fintype X] [DecidableEq X] in
lemma walk_sum {G : SimpleGraph X} (φ : X → ℝ) {u v : X} (p : G.Walk u v) :
    |φ u-φ v| ≤ (p.edges.map (wt φ)).sum := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.edges_cons,List.map_cons,List.sum_cons]
    have : wt φ s(a,b) = |φ a-φ b| := rfl
    rw [this]
    exact (abs_sub_le _ (φ b) _).trans (by linarith)

/-- The graph with the edges z – yz and z – y′z. -/
def gr (y y' : Equiv.Perm X) : SimpleGraph X := SimpleGraph.fromRel fun a b => b = y a ∨ b = y' a

omit [Fintype X] [DecidableEq X] in
lemma gr_reach (y y' : Equiv.Perm X) {h : Equiv.Perm X} (hh : h ∈ Subgroup.closure {y,y'}) :
    ∀ z, (gr y y').Reachable z (h z) := by
  have st : ∀ g : Equiv.Perm X, g = y ∨ g = y' → ∀ z, (gr y y').Reachable z (g z) := fun g hg z => by
    by_cases q : z = g z
    · rw [← q]
    · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨q,Or.inl ?_⟩)
      rcases hg with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  induction hh using Subgroup.closure_induction with
  | mem g hg => exact st g hg
  | one => exact fun z => SimpleGraph.Reachable.refl _
  | mul a b _ _ ha hb => exact fun z => (hb z).trans (ha (b z))
  | inv a _ ha =>
    intro z
    have := (ha (a⁻¹ z)).symm
    rwa [show a (a⁻¹ z) = z from a.apply_symm_apply z] at this

/-- The energy of φ. -/
def en (y y' : Equiv.Perm X) (φ : X → ℝ) : ℝ := ∑ z, ((φ (y z)-φ z)^2+(φ (y' z)-φ z)^2)

lemma edge_sum (y y' : Equiv.Perm X) (φ : X → ℝ) {u v : X} (h : (gr y y').Reachable u v) :
    (φ u-φ v)^2 ≤ Fintype.card X*en y y' φ := by
  obtain ⟨p⟩ := h
  have hp := p.bypass_isPath
  set q := p.bypass
  have a := walk_sum φ q
  have nd := hp.edges_nodup
  rw [← List.sum_toFinset _ nd] at a
  have b := sq_sum_le_card_mul_sum_sq (s := q.edges.toFinset) (f := wt φ)
  have l : (#q.edges.toFinset : ℝ) ≤ Fintype.card X := by
    rw [List.toFinset_card_of_nodup nd,SimpleGraph.Walk.length_edges]
    exact_mod_cast hp.length_lt.le
  have c : ∑ e ∈ q.edges.toFinset, wt φ e^2 ≤ en y y' φ := by
    have sub : q.edges.toFinset ⊆ univ.image (fun z => s(z,y z)) ∪ univ.image (fun z => s(z,y' z)) := by
      intro e he
      have he := q.edges_subset_edgeSet (List.mem_toFinset.1 he)
      induction e using Sym2.ind with
      | _ a b =>
        have := ((SimpleGraph.fromRel_adj _ _ _).1 ((SimpleGraph.mem_edgeSet _).1 he)).2
        rw [mem_union,mem_image,mem_image]
        rcases this with (r | r) | (r | r)
        · exact Or.inl ⟨a,mem_univ _,by rw [r]⟩
        · exact Or.inr ⟨a,mem_univ _,by rw [r]⟩
        · exact Or.inl ⟨b,mem_univ _,by rw [r]; exact Sym2.eq_swap⟩
        · exact Or.inr ⟨b,mem_univ _,by rw [r]; exact Sym2.eq_swap⟩
    have im : ∀ g : Equiv.Perm X, ∑ e ∈ univ.image (fun z => s(z,g z)), wt φ e^2 ≤
        ∑ z, (φ (g z)-φ z)^2 := fun g => by
      refine (sum_image_le_of_nonneg fun _ _ => sq_nonneg _).trans (le_of_eq ?_)
      refine sum_congr rfl fun z _ => ?_
      show |φ z-φ (g z)|^2 = _
      rw [sq_abs]; ring
    refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans ?_
    have := sum_union_inter (s₁ := univ.image (fun z => s(z,y z)))
      (s₂ := univ.image (fun z => s(z,y' z))) (f := fun e => wt φ e^2)
    have nn : 0 ≤ ∑ e ∈ univ.image (fun z => s(z,y z)) ∩ univ.image (fun z => s(z,y' z)),
      wt φ e^2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [en,sum_add_distrib]
    linarith [im y,im y']
  have s0 : 0 ≤ ∑ e ∈ q.edges.toFinset, wt φ e^2 := sum_nonneg fun _ _ => sq_nonneg _
  calc (φ u-φ v)^2 = |φ u-φ v|^2 := (sq_abs _).symm
    _ ≤ (∑ e ∈ q.edges.toFinset, wt φ e)^2 := by gcongr
    _ ≤ _ := b
    _ ≤ _ := mul_le_mul l c s0 (Nat.cast_nonneg _)

/-- If y and y′ join any two points, then Σφ² ≤ ½K²·(energy of φ) for functions φ with sum 0. -/
theorem poincare (y y' : Equiv.Perm X) (hc : ∀ z w, ∃ h ∈ Subgroup.closure {y,y'}, h z = w)
    (φ : X → ℝ) (h0 : ∑ z, φ z = 0) : ∑ z, φ z^2 ≤ (Fintype.card X:ℝ)^2/2*en y y' φ := by
  rcases isEmpty_or_nonempty X with e | e
  · simp [en]
  have K : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have a : ∑ z, ∑ w, (φ z-φ w)^2 ≤ ∑ _z : X, ∑ _w : X, (Fintype.card X*en y y' φ:ℝ) :=
    sum_le_sum fun z _ => sum_le_sum fun w _ => by
      obtain ⟨h,hh,e⟩ := hc z w
      have := gr_reach y y' hh z
      rw [e] at this
      exact edge_sum y y' φ this
  have b : ∑ z, ∑ w, (φ z-φ w)^2 = 2*Fintype.card X*∑ z, φ z^2 := by
    have : ∀ z, ∑ w, (φ z-φ w)^2 = Fintype.card X*φ z^2+∑ w, φ w^2 := fun z => by
      have : ∀ w, (φ z-φ w)^2 = φ z^2-2*φ z*φ w+φ w^2 := fun w => by ring
      simp only [this]
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,h0,sum_const,card_univ,nsmul_eq_mul]; ring
    simp only [this]
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]; ring
  rw [b,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at a
  refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 2*Fintype.card X by positivity)
  refine a.trans (le_of_eq ?_); ring
end poinc

/-! ### The walk -/

section walk
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- One step of the walk, on functions. -/
noncomputable def TT (A B : Equiv.Perm Ω) (φ : Ω → ℝ) (z : Ω) : ℝ := (φ (A z)+φ (B z))/2

/-- The hypotheses: A and B exchange the classes c = 0, 1, and BA⁻¹ and A(BA⁻¹)A⁻¹ join any two points
of a class. -/
structure Ok (A B : Equiv.Perm Ω) (c : Ω → Bool) : Prop where
  hA : ∀ z, c (A z) = !c z
  hB : ∀ z, c (B z) = !c z
  conn : ∀ z w, c z = c w → ∃ h ∈ Subgroup.closure {B*A⁻¹,A*(B*A⁻¹)*A⁻¹}, h z = w

/-- The number of points with c = b. -/
def cd (c : Ω → Bool) (b : Bool) : ℕ := #(univ.filter fun z => c z = b)

variable {A B : Equiv.Perm Ω} {c : Ω → Bool}

omit [DecidableEq Ω] in
lemma cd_eq (h : Ok A B c) (b : Bool) : cd c b = cd c false := by
  have : ∀ b, cd c b ≤ cd c (!b) := fun b => by
    refine card_le_card_of_injOn A (fun z hz => ?_) A.injective.injOn
    rw [mem_coe,mem_filter] at hz ⊢
    exact ⟨mem_univ _,by rw [h.hA,hz.2]⟩
  cases b
  · rfl
  · exact le_antisymm (this true) (this false)

omit [Fintype Ω] [DecidableEq Ω] in
lemma y_keep (h : Ok A B c) {g : Equiv.Perm Ω}
    (hg : g ∈ Subgroup.closure {B*A⁻¹,A*(B*A⁻¹)*A⁻¹}) : ∀ z, c (g z) = c z := by
  have i : ∀ z, c (A⁻¹ z) = !c z := fun z => by
    have := h.hA (A⁻¹ z)
    rw [show A (A⁻¹ z) = z from A.apply_symm_apply z] at this
    rw [this,Bool.not_not]
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · intro z
      show c (B (A⁻¹ z)) = _
      rw [h.hB,i,Bool.not_not]
    · intro z
      show c (A (B (A⁻¹ (A⁻¹ z)))) = _
      rw [h.hA,h.hB,i,i]; simp
  | one => exact fun z => rfl
  | mul a b _ _ ha hb => exact fun z => (ha (b z)).trans (hb z)
  | inv a _ ha =>
    intro z
    have := ha (a⁻¹ z)
    rw [show a (a⁻¹ z) = z from a.apply_symm_apply z] at this
    exact this.symm

/-- The Poincaré inequality on both classes. -/
lemma poinc_two (h : Ok A B c) (φ : Ω → ℝ) (h0 : ∀ b, ∑ z with c z = b, φ z = 0) :
    ∑ z, φ z^2 ≤ (cd c false:ℝ)^2/2*en (B*A⁻¹) (A*(B*A⁻¹)*A⁻¹) φ := by
  set y := B*A⁻¹
  set y' := A*y*A⁻¹
  have ky : ∀ z, c (y z) = c z := y_keep h (Subgroup.subset_closure (Or.inl rfl))
  have ky' : ∀ z, c (y' z) = c z := y_keep h (Subgroup.subset_closure (Or.inr rfl))
  have one : ∀ b, ∑ z with c z = b, φ z^2 ≤ (cd c false:ℝ)^2/2*
      ∑ z with c z = b, ((φ (y z)-φ z)^2+(φ (y' z)-φ z)^2) := fun b => by
    let yb : Equiv.Perm {z // c z = b} := y.subtypePerm fun z => by rw [ky]
    let yb' : Equiv.Perm {z // c z = b} := y'.subtypePerm fun z => by rw [ky']
    have lift : ∀ g ∈ Subgroup.closure {y,y'}, ∃ g' ∈ Subgroup.closure {yb,yb'},
        ∀ z, (g' z).1 = g z.1 := fun g hg => by
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with rfl | rfl
        · exact ⟨yb,Subgroup.subset_closure (Or.inl rfl),fun z => rfl⟩
        · exact ⟨yb',Subgroup.subset_closure (Or.inr rfl),fun z => rfl⟩
      | one => exact ⟨1,one_mem _,fun z => rfl⟩
      | mul a b _ _ ha hb =>
        obtain ⟨a',ma,ea⟩ := ha
        obtain ⟨b',mb,eb⟩ := hb
        exact ⟨a'*b',mul_mem ma mb,fun z => by
          show (a' (b' z)).1 = a (b z.1); rw [ea,eb]⟩
      | inv a _ ha =>
        obtain ⟨a',ma,ea⟩ := ha
        refine ⟨a'⁻¹,inv_mem ma,fun z => ?_⟩
        have := ea (a'⁻¹ z)
        rw [show a' (a'⁻¹ z) = z from a'.apply_symm_apply z] at this
        rw [this]; exact (a.symm_apply_apply _).symm
    have p := poincare yb yb' (fun z w => by
      obtain ⟨g,hg,e⟩ := h.conn z.1 w.1 (z.2.trans w.2.symm)
      obtain ⟨g',hg',e'⟩ := lift g hg
      exact ⟨g',hg',Subtype.ext ((e' z).trans e)⟩) (fun z => φ z.1) (by
        rw [← h0 b]
        exact (sum_subtype _ (fun z => by simp) φ).symm)
    have k : Fintype.card {z // c z = b} = cd c false := by
      rw [← cd_eq h b,Fintype.card_subtype]; rfl
    rw [k] at p
    have l := sum_subtype (univ.filter fun z => c z = b) (p := fun z => c z = b)
      (F := inferInstance) (fun z => by simp) fun z => φ z^2
    have r := sum_subtype (univ.filter fun z => c z = b) (p := fun z => c z = b)
      (F := inferInstance) (fun z => by simp) fun z => ((φ (y z)-φ z)^2+(φ (y' z)-φ z)^2)
    rw [l,r]; exact p
  have sp : ∀ f : Ω → ℝ, ∑ z, f z = ∑ z with c z = true, f z+∑ z with c z = false, f z := fun f => by
    rw [← sum_filter_add_sum_filter_not univ (fun z => c z = true) f]
    simp only [Bool.not_eq_true]
  rw [en,sp,sp fun z => ((φ (y z)-φ z)^2+(φ (y' z)-φ z)^2),mul_add]
  exact add_le_add (one true) (one false)

/-- **The gap**: ‖T²φ‖² ≤ (1 − 1/(8K²))‖φ‖² if φ has sum 0 on each class. -/
theorem gap (h : Ok A B c) (φ : Ω → ℝ) (h0 : ∀ b, ∑ z with c z = b, φ z = 0) :
    ∑ z, TT A B (TT A B φ) z^2 ≤ (1-1/(8*(cd c false:ℝ)^2))*∑ z, φ z^2 := by
  have sh : ∀ (g : Equiv.Perm Ω) (f : Ω → ℝ), ∑ z, f (g z) = ∑ z, f z := fun g f =>
    Equiv.sum_comp g f
  set y := B*A⁻¹ with hy
  set y' := A*y*A⁻¹ with hy'
  have yA : ∀ z, y (A z) = B z := fun z => by
    show B (A⁻¹ (A z)) = _; rw [show A⁻¹ (A z) = z from A.symm_apply_apply z]
  have yA' : ∀ z, y' (A (A z)) = A (B z) := fun z => by
    show A (y (A⁻¹ (A (A z)))) = _
    rw [show A⁻¹ (A (A z)) = A z from A.symm_apply_apply _,yA]
  have d1 : ∑ z, (φ (B (A z))-φ (A (A z)))^2 = ∑ z, (φ (y z)-φ z)^2 := by
    rw [← sh A fun z => (φ (y z)-φ z)^2,← sh A fun z => (φ (y (A z))-φ (A z))^2]
    exact sum_congr rfl fun z _ => by rw [yA]
  have d2 : ∑ z, (φ (B (B z))-φ (A (B z)))^2 = ∑ z, (φ (y z)-φ z)^2 := by
    rw [← sh A fun z => (φ (y z)-φ z)^2,← sh B fun z => (φ (y (A z))-φ (A z))^2]
    exact sum_congr rfl fun z _ => by rw [yA]
  have d3 : ∑ z, (φ (A (B z))-φ (A (A z)))^2 = ∑ z, (φ (y' z)-φ z)^2 := by
    rw [← sh A fun z => (φ (y' z)-φ z)^2,← sh A fun z => (φ (y' (A z))-φ (A z))^2]
    exact sum_congr rfl fun z _ => by rw [yA']
  have pw : ∀ a b c d : ℝ, ((a+b)/2+(c+d)/2)^2/4 ≤ (a^2+b^2+c^2+d^2)/4-
      (2*(b-a)^2+2*(d-c)^2+2*(c-a)^2)/32 := fun a b c d => by
    nlinarith [sq_nonneg (a-b+c-d),sq_nonneg (a-d),sq_nonneg (b-c),sq_nonneg (b-d)]
  have tot : ∑ z, TT A B (TT A B φ) z^2 ≤ ∑ z, φ z^2-en y y' φ/16 := by
    have : ∀ z, TT A B (TT A B φ) z^2 ≤ (φ (A (A z))^2+φ (B (A z))^2+φ (A (B z))^2+
        φ (B (B z))^2)/4-(2*(φ (B (A z))-φ (A (A z)))^2+2*(φ (B (B z))-φ (A (B z)))^2+
        2*(φ (A (B z))-φ (A (A z)))^2)/32 := fun z => by
      refine le_trans (le_of_eq ?_) (pw _ _ _ _)
      simp only [TT]; ring
    refine (sum_le_sum fun z _ => this z).trans ?_
    rw [sum_sub_distrib,← sum_div,← sum_div]
    simp only [sum_add_distrib,← mul_sum]
    rw [d1,d2,d3,sh A fun z => φ (A z)^2,sh A fun z => φ z^2,sh A fun z => φ (B z)^2,
      sh B fun z => φ z^2,sh B fun z => φ (A z)^2,sh A fun z => φ z^2,sh B fun z => φ (B z)^2,
      sh B fun z => φ z^2,en,sum_add_distrib]
    have : 0 ≤ ∑ z, (φ (y z)-φ z)^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have p := poinc_two h φ h0
  rcases (Nat.zero_le (cd c false)).eq_or_lt with k | k
  · rw [← k] at p ⊢
    have e0 : 0 ≤ en y y' φ := sum_nonneg fun _ _ => by positivity
    norm_num; linarith
  · have k : (0:ℝ) < cd c false := by exact_mod_cast k
    have : 1/(8*(cd c false:ℝ)^2)*∑ z, φ z^2 ≤ en y y' φ/16 := by
      refine (mul_le_mul_of_nonneg_left p (by positivity)).trans (le_of_eq ?_)
      rw [← hy,← hy']; field_simp; ring
    rw [sub_mul,one_mul]; linarith

omit [DecidableEq Ω] in
/-- T exchanges the sums over the two classes. -/
lemma TT_sum (h : Ok A B c) (φ : Ω → ℝ) (b : Bool) :
    ∑ z with c z = b, TT A B φ z = ∑ z with c z = !b, φ z := by
  have one : ∀ g : Equiv.Perm Ω, (∀ z, c (g z) = !c z) →
      ∑ z with c z = b, φ (g z) = ∑ z with c z = !b, φ z := fun g hg => by
    refine sum_equiv g (fun z => ?_) fun z _ => rfl
    rw [mem_filter,mem_filter,hg]; simp
  simp only [TT]
  rw [← sum_div,sum_add_distrib,one A h.hA,one B h.hB]; ring

omit [Fintype Ω] [DecidableEq Ω] in
lemma TT_sub (n : ℕ) (f g : Ω → ℝ) :
    (TT A B)^[n] (fun z => f z-g z) = fun z => (TT A B)^[n] f z-(TT A B)^[n] g z := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,Function.iterate_succ_apply,← ih]
    congr 1; funext z; simp only [TT]; ring

lemma gap_iter (h : Ok A B c) (k : ℕ) (φ : Ω → ℝ) (h0 : ∀ b, ∑ z with c z = b, φ z = 0) :
    ∑ z, (TT A B)^[2*k] φ z^2 ≤ (1-1/(8*(cd c false:ℝ)^2))^k*∑ z, φ z^2 := by
  have r0 : 0 ≤ 1-1/(8*(cd c false:ℝ)^2) := by
    rcases (Nat.zero_le (cd c false)).eq_or_lt with q | q
    · rw [← q]; norm_num
    · have : (1:ℝ) ≤ cd c false := by exact_mod_cast q
      rw [sub_nonneg,div_le_one (by positivity)]; nlinarith
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring,Function.iterate_succ_apply,Function.iterate_succ_apply]
    refine (ih _ fun b => ?_).trans ?_
    · rw [TT_sum h,TT_sum h]; exact h0 _
    · rw [pow_succ (1-1/(8*(cd c false:ℝ)^2)) k,mul_assoc]
      exact mul_le_mul_of_nonneg_left (gap h φ h0) (pow_nonneg r0 k)

/-- The indicator of a point. -/
def dl (w z : Ω) : ℝ := if z = w then 1 else 0

/-- **Mixing**: after 2k steps the walk from z is at w with probability 1/K up to
exp(−k/(16K²)), if z and w are in the same class, and 0 up to this error otherwise. -/
theorem mixing (h : Ok A B c) (k : ℕ) (w z : Ω) :
    |(TT A B)^[2*k] (dl w) z-(if c z = c w then 1/(cd c false:ℝ) else 0)| ≤
      Real.exp (-(k/(16*(cd c false:ℝ)^2))) := by
  set K := (cd c false:ℝ) with hK
  have K1 : 1 ≤ K := by
    have : 0 < cd c (c w) := card_pos.2 ⟨w,by simp⟩
    rw [cd_eq h] at this
    rw [hK]; exact_mod_cast this
  let e : Ω → ℝ := fun z => if c z = c w then 1/K else 0
  have fe : ∀ k, (TT A B)^[2*k] e = e := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by ring,Function.iterate_succ_apply,Function.iterate_succ_apply]
      have : TT A B (TT A B e) = e := by
        funext z; simp only [TT,e,h.hA,h.hB,Bool.not_not]; ring
      rw [this,ih]
  have ce : ∑ z with c z = c w, (1:ℝ) = K := by
    rw [sum_const,nsmul_eq_mul,mul_one,hK,← cd_eq h (c w)]; rfl
  have z0 : ∀ b, ∑ z with c z = b, (dl w z-e z) = 0 := fun b => by
    rw [sum_sub_distrib]
    by_cases q : b = c w
    · subst q
      have a : ∑ z with c z = c w, dl w z = 1 := by
        simp only [dl]; rw [sum_ite_eq']; simp
      have b : ∑ z with c z = c w, e z = 1 := by
        rw [sum_congr rfl fun z hz => show e z = 1/K*1 by
          rw [mul_one]; exact ite_eq_left (mem_filter.1 hz).2,← mul_sum,ce]
        field_simp
      rw [a,b,sub_self]
    · rw [sum_eq_zero fun z hz => ?_,sum_eq_zero fun z hz => ?_,sub_self]
      · exact ite_eq_right fun r => q ((mem_filter.1 hz).2.symm.trans r)
      · exact ite_eq_right fun r => q (by rw [← (mem_filter.1 hz).2,r])
  have nm : ∑ z, (dl w z-e z)^2 ≤ 1 := by
    have : ∀ z, (dl w z-e z)^2 ≤ dl w z-e z*(2*dl w z-e z) := fun z => by
      have : dl w z^2 = dl w z := by simp only [dl]; split_ifs <;> norm_num
      nlinarith
    refine (sum_le_sum fun z _ => this z).trans ?_
    rw [sum_sub_distrib]
    have a : ∑ z, dl w z = 1 := by simp only [dl]; rw [sum_ite_eq']; simp
    have b : ∑ z, e z*(2*dl w z-e z) = 1/K := by
      have : ∀ z, e z*(2*dl w z-e z) = 2*(1/K)*dl w z-1/K*e z := fun z => by
        by_cases q : z = w
        · subst q; simp only [e,dl]; simp
          ring
        · have : dl w z = 0 := ite_eq_right q
          rw [this]; simp only [e]; split_ifs <;> ring
      simp only [this]
      rw [sum_sub_distrib,← mul_sum,← mul_sum,a]
      have : ∑ z, e z = 1 := by
        simp only [e]; rw [← sum_filter]
        rw [sum_congr rfl fun z _ => (mul_one (1/K)).symm,← mul_sum,ce]; field_simp
      rw [this]; ring
    rw [a,b]
    have : 0 ≤ 1/K := by positivity
    linarith
  have g := gap_iter h k (fun z => dl w z-e z) z0
  rw [TT_sub,fe] at g
  have s := (single_le_sum (f := fun z => ((TT A B)^[2*k] (dl w) z-e z)^2)
    (fun _ _ => sq_nonneg _) (mem_univ z)).trans g
  have r1 : 1-1/(8*K^2) ≤ Real.exp (-(1/(8*K^2))) := by
    have := Real.add_one_le_exp (-(1/(8*K^2))); linarith
  have r0 : 0 ≤ 1-1/(8*K^2) := by
    rw [sub_nonneg,div_le_one (by positivity)]; nlinarith
  have t : ((TT A B)^[2*k] (dl w) z-e z)^2 ≤ Real.exp (-(k/(16*K^2)))^2 := by
    refine s.trans ((mul_le_of_le_one_right (pow_nonneg r0 k) nm).trans
      ((pow_le_pow_left₀ r0 r1 k).trans (le_of_eq ?_)))
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
  exact abs_le_of_sq_le_sq t (Real.exp_pos _).le
end walk
end Kol.Fx
#print axioms Kol.Fx.mixing
