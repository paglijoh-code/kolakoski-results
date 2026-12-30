import PasCost

/-!
# density/passage-complete: Theorem 1(c), Corollary 2, Proposition 3(a), (b), (d)

Public note `results/density/passage-complete/NOTE.md`. Definitions in `PasCost.lean`.

* `Ratios d r g`: the ratios σΣD(X_j)/Σ|X_j| over all nonempty inputs that lead from a state of d
  levels back to itself. `rho d r g`: ρ_{d,r,σ}, the largest of them (`rho_greatest`).
* `theorem_one_c`: **Theorem 1(c)**.
* `corollary_two_ii`, `_iii`, `_iv`: **Corollary 2**.
* `prop_three_a`, `prop_three_b`, `prop_three_d`: **Proposition 3(a), (b), (d)**.
-/

namespace Kol.Pas
open List Kol.Oa Kol.Bc Filter Topology

/-- The ratios of the cycles. -/
def Ratios (a b d r : ℕ) (g : Bool) : Set ℝ := {t | ∃ s x : List Bool, s.length = d ∧ x ≠ [] ∧
  sh a b x s = s ∧ t = (eps g*DD a b r x s : ℤ)/LL a b r x s}

/-- The cycle ratio ρ_{d,r,σ}. -/
noncomputable def rho (a b d r : ℕ) (g : Bool) : ℝ := sSup (Ratios a b d r g)

variable {a b r d : ℕ} {g : Bool} {β : ℝ}

/-- A long input runs through a cycle that is not the whole input. -/
lemma pigeon (s x : List Bool) (h : 2^s.length < x.length) : ∃ u v w, x = u++(v++w) ∧ v ≠ [] ∧
    w ≠ [] ∧ sh a b v (sh a b u s) = sh a b u s := by
  let f : Fin (2^s.length+1) → List.Vector Bool s.length := fun i =>
    ⟨sh a b (x.take i) s,sh_length _ _⟩
  obtain ⟨i,j,ij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have e' : sh a b (x.take i) s = sh a b (x.take j) s := congrArg Subtype.val e
  have key (i j : ℕ) (ij : i < j) (hj : j < x.length)
      (e : sh a b (x.take i) s = sh a b (x.take j) s) : ∃ u v w, x = u++(v++w) ∧ v ≠ [] ∧
      w ≠ [] ∧ sh a b v (sh a b u s) = sh a b u s := by
    have t : x.take j = x.take i++(x.take j).drop i := by
      conv_lhs => rw [← take_append_drop i (x.take j),take_take,min_eq_left ij.le]
    refine ⟨x.take i,(x.take j).drop i,x.drop j,?_,?_,?_,?_⟩
    · rw [← append_assoc,← t,take_append_drop]
    · intro z; have := congrArg List.length z; simp at this; omega
    · intro z; have := congrArg List.length z; simp at this; omega
    · rw [← sh_append,← t,e]
  rcases lt_or_gt_of_ne (fun z => ij (Fin.ext z) : (i : ℕ) ≠ j) with l | l
  · exact key i j l (by omega) e'
  · exact key j i l (by omega) e'.symm

lemma LL_pos (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) {s x : List Bool} (h : r ≤ s.length)
    (hx : x ≠ []) : 0 < LL a b r x s :=
  (Nat.mul_pos hr (length_pos_iff.2 hx)).trans_le (LL_ge' ha hb h x)

/-- The cycle ratio is attained: it is a maximum. -/
theorem rho_greatest (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d) :
    IsGreatest (Ratios a b d r g) (rho a b d r g) := by
  let T : Set (List Bool × List Bool) := {p | p.1.length = d ∧ p.2 ≠ [] ∧ sh a b p.2 p.1 = p.1 ∧
    p.2.length ≤ 2^d}
  have fin : T.Finite := ((List.finite_length_eq Bool d).prod (List.finite_length_le Bool (2^d))).subset
    fun p hp => ⟨hp.1,hp.2.2.2⟩
  have ne : T.Nonempty := by
    by_contra no
    have key (n : ℕ) : ∀ s x : List Bool, s.length = d → x ≠ [] → sh a b x s = s → x.length = n → False := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s x hs hx hc hn
        rcases le_or_gt n (2^d) with l | l
        · exact no ⟨(s,x),hs,hx,hc,hn.trans_le l⟩
        · obtain ⟨u,v,w,rfl,hv,hw,e⟩ := pigeon (a := a) (b := b) s x (by rw [hs,hn]; exact l)
          have := length_pos_iff.2 hw
          exact ih v.length (by rw [← hn]; simp; omega) _ v (by rw [sh_length,hs]) hv e rfl
    obtain ⟨u,v,w,-,hv,-,e⟩ := pigeon (a := a) (b := b) (replicate d true) (replicate (2^d+1) true)
      (by simp)
    exact key _ _ v (by rw [sh_length,length_replicate]) hv e rfl
  obtain ⟨⟨s0,x0⟩,⟨h1,h2,h3,-⟩,hm⟩ := Set.exists_max_image T
    (fun p => ((eps g*DD a b r p.2 p.1 : ℤ) : ℝ)/LL a b r p.2 p.1) fin ne
  set M := ((eps g*DD a b r x0 s0 : ℤ) : ℝ)/LL a b r x0 s0 with hM
  have all (n : ℕ) : ∀ s x : List Bool, s.length = d → x ≠ [] → sh a b x s = s → x.length = n →
      ((eps g*DD a b r x s : ℤ) : ℝ) ≤ M*LL a b r x s := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s x hs hx hc hn
      rcases le_or_gt n (2^d) with l | l
      · have := hm (s,x) ⟨hs,hx,hc,hn.trans_le l⟩
        have p : (0 : ℝ) < LL a b r x s := by exact_mod_cast LL_pos ha hb hr (h.trans hs.ge) hx
        exact (div_le_iff₀ p).1 this
      · obtain ⟨u,v,w,rfl,hv,hw,e⟩ := pigeon (a := a) (b := b) s x (by rw [hs,hn]; exact l)
        have w1 := length_pos_iff.2 hw
        have v1 := length_pos_iff.2 hv
        have i1 := ih v.length (by rw [← hn]; simp; omega) _ v (by rw [sh_length,hs]) hv e rfl
        rw [sh_append,sh_append,e] at hc
        have i2 := ih (u++w).length (by rw [← hn]; simp; omega) s (u++w) hs (by simp [hw])
          (by rw [sh_append]; exact hc) rfl
        rw [DD_app,LL_app] at i2 ⊢
        rw [DD_app,LL_app,e]
        push_cast at i1 i2 ⊢
        nlinarith
  have G : IsGreatest (Ratios a b d r g) M := by
    refine ⟨⟨s0,x0,h1,h2,h3,rfl⟩,?_⟩
    rintro t ⟨s,x,hs,hx,hc,rfl⟩
    have p : (0 : ℝ) < LL a b r x s := by exact_mod_cast LL_pos ha hb hr (h.trans hs.ge) hx
    exact (div_le_iff₀ p).2 (all _ s x hs hx hc rfl)
  rw [rho,G.csSup_eq]; exact G

lemma cyc_cost (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d) {s x : List Bool}
    (hs : s.length = d) (hc : sh a b x s = s) : cost a b r g (rho a b d r g) x s ≤ 0 := by
  rcases eq_or_ne x [] with rfl | hx
  · rw [cost_nil]
  · have := (rho_greatest (g := g) ha hb hr h).2 ⟨s,x,hs,hx,hc,rfl⟩
    have p : (0 : ℝ) < LL a b r x s := by exact_mod_cast LL_pos ha hb hr (h.trans hs.ge) hx
    rw [div_le_iff₀ p] at this
    unfold cost; linarith

/-- At β = ρ_d the costs of all inputs are bounded above. -/
lemma rho_adm (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d) : rho a b d r g ∈ Adm a b r g := by
  rw [adm_levels ha hb h]
  refine ⟨(1+|rho a b d r g|)*(b*Sg b d*2^d : ℕ),fun s hs x hx => ?_⟩
  clear hx
  induction en : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases le_or_gt n (2^d) with l | l
    · refine (le_abs_self _).trans ((cost_abs ha hb x s).trans ?_)
      rw [hs,en]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast Nat.mul_le_mul_left _ l
    · obtain ⟨u,v,w,rfl,hv,-,e⟩ := pigeon (a := a) (b := b) s x (by rw [hs,en]; exact l)
      have := length_pos_iff.2 hv
      have i := ih (u++w).length (by rw [← en]; simp; omega) (u++w) rfl
      have c := cyc_cost (g := g) ha hb hr h (s := sh a b u s) (by rw [sh_length,hs]) e
      rw [cost_app] at i ⊢
      rw [cost_app,e]; linarith

/-- **Theorem 1(c)**: ρ_d ≥ β_{r,σ}. -/
theorem rho_ge (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d) : bt a b r g ≤ rho a b d r g :=
  bt_le ha hb hr (rho_adm ha hb hr h)

/-- **Theorem 1(c)**: ρ_d ≥ ρ_{d+1}. -/
theorem rho_anti (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d) :
    rho a b (d+1) r g ≤ rho a b d r g := by
  obtain ⟨s,x,hs,hx,hc,e⟩ := (rho_greatest (g := g) ha hb hr (h.trans (Nat.le_succ d))).1
  rcases s with _ | ⟨q,s⟩
  · simp at hs
  have hs' : s.length = d := by simpa using hs
  rw [e]
  refine (rho_greatest ha hb hr h).2 ⟨s,ex a b q x,hs',?_,(cons.inj hc).2,?_⟩
  · intro z
    have := (ex_len ha hb q x).1
    rw [z] at this; exact hx (length_eq_zero_iff.1 (Nat.le_zero.1 this))
  · rw [DD,LL,ite_eq_right (by omega),ite_eq_right (by omega),zero_add,zero_add]

lemma sh_top (u : List Bool) : ∀ (x v : List Bool),
    sh a b x (u++v) = sh a b x u++sh a b (Ex a b x u) v := by
  induction u with
  | nil => exact fun _ _ => rfl
  | cons q u ih => intro x v; simp only [cons_append,sh,ih]; rfl

/-- The word v, m times. -/
def rep (v : List Bool) (m : ℕ) : List Bool := (replicate m v).flatten

lemma rep_succ (v : List Bool) (m : ℕ) : rep v (m+1) = v++rep v m := by simp [rep,replicate_succ]
lemma rep_length (v : List Bool) (m : ℕ) : (rep v m).length = m*v.length := by simp [rep]

lemma Ex_rep {x s : List Bool} (h : sh a b x s = s) (m : ℕ) : Ex a b (rep x m) s = rep (Ex a b x s) m := by
  induction m with
  | zero =>
    have : ∀ s, Ex a b [] s = [] := by
      intro s
      induction s with
      | nil => rfl
      | cons q s ih => simpa [Ex,ex,wr] using ih
    exact this s
  | succ m ih => rw [rep_succ,Ex_app,h,ih,rep_succ]

lemma Ex_len (ha : 1 ≤ a) (hb : a < b) (U : List Bool) :
    ∀ x : List Bool, x.length ≤ (Ex a b x U).length := by
  induction U with
  | nil => exact fun _ => le_rfl
  | cons q U ih => exact fun x => (ex_len ha hb q x).1.trans (ih _)

/-- A smooth input of any length n for d levels, all of whose prefixes have cost ≥ 0 at
β = ρ_{d+n,r,σ}. -/
theorem rot (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d) (n : ℕ) : ∃ s y : List Bool,
    s.length = d ∧ y.length = n ∧ Sm a b y ∧
    ∀ p, p <+: y → 0 ≤ cost a b r g (rho a b (d+n) r g) p s := by
  obtain ⟨T,x,hT,hx,hc,e⟩ := (rho_greatest (g := g) ha hb hr (h.trans (Nat.le_add_right d n))).1
  obtain ⟨U,V,rfl,hU,hV⟩ : ∃ U V, T = U++V ∧ U.length = n ∧ V.length = d :=
    ⟨T.take n,T.drop n,(take_append_drop _ _).symm,by simp; omega,by simp; omega⟩
  rw [sh_top] at hc
  obtain ⟨c1,c2⟩ := append_inj hc (sh_length _ _)
  have p : (0 : ℝ) < LL a b r x (U++V) := by
    exact_mod_cast LL_pos ha hb hr (by rw [hT]; omega) hx
  generalize hρ : rho a b (d+n) r g = ρ at e ⊢
  have c3 : cost a b r g ρ (Ex a b x U) V = 0 := by
    rw [← cost_top _ _ _ (h.trans hV.ge)]
    rw [eq_div_iff p.ne'] at e
    unfold cost; linarith
  have v1 := Ex_len ha hb U x
  have v0 := length_pos_iff.2 hx
  have W := Ex_rep c1 (n+1)
  generalize Ex a b x U = v at *
  obtain ⟨k,hk,mn⟩ := Finset.exists_min_image (Finset.range (v.length+1))
    (fun k => cost a b r g ρ (v.take k) V) ⟨0,by simp⟩
  rw [Finset.mem_range] at hk
  have all (m : ℕ) : ∀ q, q <+: rep v m → cost a b r g ρ (v.take k) V ≤ cost a b r g ρ q V := by
    induction m with
    | zero =>
      intro q hq
      rw [show rep v 0 = [] from rfl,prefix_nil] at hq
      subst hq
      exact mn 0 (by simp)
    | succ m ih =>
      intro q hq
      rw [rep_succ] at hq
      rcases prefix_or_prefix_of_prefix hq (prefix_append v _) with l | ⟨q',rfl⟩
      · have := mn q.length (by rw [Finset.mem_range]; have := l.length_le; omega)
        rwa [← prefix_iff_eq_take.1 l] at this
      · rw [cost_app,c3,c2,zero_add]
        exact ih q' ((prefix_append_right_inj v).1 hq)
  have tk : (rep v (n+1)).take k = v.take k := by
    rw [rep_succ,take_append_of_le_length (by omega)]
  have ly : (((rep v (n+1)).drop k).take n).length = n := by
    rw [length_take,length_drop,rep_length]
    have : n+k ≤ (n+1)*v.length := by nlinarith
    omega
  refine ⟨sh a b (v.take k) V,((rep v (n+1)).drop k).take n,by rw [sh_length,hV],ly,?_,?_⟩
  · refine deep ha hb U (x := rep x (n+1)) ?_ (by rw [ly,hU])
    rw [W]
    exact (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix
  · intro p hp
    have := all (n+1) (v.take k++p) (by
      rw [← take_append_drop k (rep v (n+1)),tk]
      exact (prefix_append_right_inj _).2 (hp.trans (take_prefix _ _)))
    rw [cost_app] at this; linarith

/-- **Theorem 1(c)**: ρ_d → β_{r,σ}. -/
theorem rho_tendsto (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) :
    Tendsto (fun d => rho a b d r g) atTop (𝓝 (bt a b r g)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨C,hC⟩ := adm_of_gt (show bt a b r g < bt a b r g+ε/2 by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(ε/2))
  refine ⟨r+N,fun d hd => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n, d = r+n := ⟨d-r,by omega⟩
  have lo := rho_ge (g := g) ha hb hr (Nat.le_add_right r n)
  rw [Real.dist_eq,abs_of_nonneg (by linarith)]
  obtain ⟨s,y,hs,hy,sy,hp⟩ := rot (g := g) ha hb hr le_rfl n
  have h1 := hp y (prefix_refl _)
  have h2 := hC s hs y sy
  have h3 : (n : ℝ) ≤ LL a b r y s := by
    rw [← hy]; exact_mod_cast (Nat.le_mul_of_pos_left _ hr).trans (LL_ge' ha hb hs.ge y)
  have h4 : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  rw [div_lt_iff₀ (by linarith)] at hN
  unfold cost at h1 h2
  by_contra no
  push Not at no
  nlinarith

/-- **Theorem 1(c)**. -/
theorem theorem_one_c (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) :
    (∀ d, r ≤ d → rho a b (d+1) r g ≤ rho a b d r g ∧ bt a b r g ≤ rho a b (d+1) r g) ∧
    Tendsto (fun d => rho a b d r g) atTop (𝓝 (bt a b r g)) :=
  ⟨fun _ h => ⟨rho_anti ha hb hr h,rho_ge ha hb hr (h.trans (Nat.le_succ _))⟩,rho_tendsto ha hb hr⟩

/-! ### Corollary 2 -/

lemma bt_zero (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) : bt a b r g = 0 ↔ bs a b = 0 := by
  obtain ⟨h1,h2⟩ := theorem_one_a (g := g) ha hb hr
  have n1 := bt_nn (g := g) ha hb hr
  have n2 : 0 ≤ bs a b := bt_nn ha hb le_rfl
  have S0 : (0 : ℝ) < Sg b r := by exact_mod_cast Sg_pos (b := b) hr
  constructor <;> intro h
  · rw [h,div_le_iff₀ S0,zero_mul] at h1; exact le_antisymm h1 n2
  · exact le_antisymm (h ▸ h2) n1

/-- (i) ⟺ (ii), for every choice of (d,r,σ). -/
theorem corollary_two_ii (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d) :
    bs a b = 0 ↔ ∀ β > 0, Closes a b d r g β := by
  rw [← bt_zero (g := g) ha hb hr]
  constructor
  · intro z β hβ; exact closes_of_gt ha hb hr h (by rw [z]; exact hβ)
  · intro c
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (bt_nn ha hb hr)
    rw [zero_add]; exact bt_le ha hb hr (adm_of_closes ha hb h (c ε he))

/-- (i) ⟺ (iii), for every choice of (r,σ). -/
theorem corollary_two_iii (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) :
    bs a b = 0 ↔ Tendsto (fun d => rho a b d r g) atTop (𝓝 0) := by
  rw [← bt_zero (g := g) ha hb hr]
  exact ⟨fun z => z ▸ rho_tendsto ha hb hr,fun t => tendsto_nhds_unique (rho_tendsto ha hb hr) t⟩

lemma cost_alt (q : Bool) (x : List Bool) : cost a b 1 true β x [q] =
    (eps q*al a b x : ℤ)-β*su a b x := by
  rw [cost_one,length_ex,ex,sc_wr]; simp [eps,al]

/-- (i) ⟺ (iv). Here `al` is x₁ − x₂ + x₃ − … and `su` is x₁ + x₂ + …. -/
theorem corollary_two_iv (ha : 1 ≤ a) (hb : a < b) : bs a b = 0 ↔ ∀ β : ℝ, 0 < β → ∃ m : ℕ,
    ∀ x, Sm a b x → x.length = m → ∃ k, 1 ≤ k ∧ k ≤ m ∧
      (al a b (x.take k) : ℝ) ≤ β*su a b (x.take k) := by
  rw [corollary_two_ii (d := 1) (r := 1) (g := true) ha hb le_rfl le_rfl]
  refine forall₂_congr fun β hβ => ?_
  constructor
  · intro c
    obtain ⟨m,hm⟩ := ((c [true] rfl).image List.length).bddAbove
    refine ⟨m+1,fun x hx l => ?_⟩
    have no : ¬Live a b 1 true β [true] x := fun h => by have := hm ⟨x,h,rfl⟩; omega
    obtain ⟨p,hp,p0,hc⟩ : ∃ p, p <+: x ∧ p ≠ [] ∧ cost a b 1 true β p [true] ≤ 0 := by
      by_contra n; push Not at n; exact no ⟨hx,n⟩
    refine ⟨p.length,length_pos_iff.2 p0,l ▸ hp.length_le,?_⟩
    rw [← prefix_iff_eq_take.1 hp]
    rw [cost_alt] at hc
    simp only [eps,ite_true,one_mul] at hc; linarith
  · rintro ⟨m,hm⟩ s hs
    obtain ⟨q,rfl⟩ := length_eq_one_iff.1 hs
    refine (List.finite_length_le Bool m).subset fun x hx => ?_
    by_contra l
    have l' : m < x.length := not_le.1 l
    cases q
    · have h := hx.2 (x.take 1) (take_prefix _ _) (by
        intro z; have := congrArg List.length z; simp at this; subst this; simp at l')
      rcases x with _ | ⟨c,x⟩
      · simp at l'
      rw [cost_alt] at h
      have : 0 ≤ β*vl a b c := by positivity
      simp [eps,al,aN,su] at h; linarith [Nat.cast_nonneg (α := ℝ) (vl a b c)]
    · obtain ⟨k,k1,k2,h⟩ := hm (x.take m) (sm_infix hb hx.1 (take_prefix _ _).isInfix)
        (by rw [length_take]; omega)
      rw [take_take,min_eq_left k2] at h
      have := hx.2 (x.take k) (take_prefix _ _) (by
        intro z; have := congrArg List.length z; rw [length_take,length_nil] at this; omega)
      rw [cost_alt] at this
      simp only [eps,ite_true,one_mul] at this; linarith

/-! ### Proposition 3 -/

/-- The prefix of length n of an infinite word. -/
def px (y : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map y

lemma px_succ (y : ℕ → Bool) (n : ℕ) : px y (n+1) = px y n++[y n] := by simp [px,List.range_succ]
lemma px_length (y : ℕ → Bool) (n : ℕ) : (px y n).length = n := by simp [px]

/-- König's lemma for words. -/
lemma konig {G : List Bool → Prop} (cl : ∀ u v, u <+: v → G v → G u)
    (all : ∀ n : ℕ, ∃ y, y.length = n ∧ G y) : ∃ y : ℕ → Bool, ∀ n, G (px y n) := by
  let E : List Bool → Prop := fun w => ∀ n : ℕ, ∃ y : List Bool, y.length = n ∧ G (w++y)
  have st (w : List Bool) (h : E w) : ∃ c, E (w++[c]) := by
    by_contra no
    push Not at no
    have h1 := no true; have h2 := no false
    simp only [E] at h1 h2
    push Not at h1 h2
    obtain ⟨n1,h1⟩ := h1; obtain ⟨n2,h2⟩ := h2
    obtain ⟨y,ly,hy⟩ := h (max n1 n2+1)
    rcases y with _ | ⟨c,y⟩
    · simp at ly
    have ly' : y.length = max n1 n2 := by simpa using ly
    have k (n) : G ((w++[c])++y.take n) := cl _ _ (by
      rw [append_assoc]; exact (prefix_append_right_inj _).2
        ((prefix_append_right_inj [c]).2 (take_prefix n y))) hy
    cases c
    · exact h2 (y.take n2) (by rw [length_take]; omega) (k n2)
    · exact h1 (y.take n1) (by rw [length_take]; omega) (k n1)
  choose! c hc using st
  let w : ℕ → List Bool := fun n => Nat.rec [] (fun _ w => w++[c w]) n
  have e (n) : w n = px (fun n => c (w n)) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [px_succ,← ih]
  have hE (n) : E (w n) := by
    induction n with
    | zero => exact fun n => all n
    | succ n ih => exact hc _ ih
  refine ⟨fun n => c (w n),fun n => ?_⟩
  obtain ⟨y,ly,hy⟩ := hE n 0
  rw [length_eq_zero_iff.1 ly,append_nil,e] at hy; exact hy

/-- **Proposition 3(a)**. -/
theorem prop_three_a (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d) :
    ∃ (s : List Bool) (y : ℕ → Bool), s.length = d ∧
      ∀ n, Sm a b (px y n) ∧ 0 ≤ cost a b r g (bt a b r g) (px y n) s := by
  let G : List Bool → List Bool → Prop := fun s y => Sm a b y ∧
    ∀ p, p <+: y → 0 ≤ cost a b r g (bt a b r g) p s
  have cl (s u v : List Bool) (uv : u <+: v) (hv : G s v) : G s u :=
    ⟨sm_infix hb hv.1 uv.isInfix,fun p hp => hv.2 p (hp.trans uv)⟩
  have ex (n : ℕ) : ∃ s y : List Bool, s.length = d ∧ y.length = n ∧ G s y := by
    obtain ⟨s,y,hs,hy,sy,hp⟩ := rot (g := g) ha hb hr h n
    refine ⟨s,y,hs,hy,sy,fun p k => (hp p k).trans ?_⟩
    have := mul_le_mul_of_nonneg_right (rho_ge (g := g) ha hb hr (h.trans (Nat.le_add_right d n)))
      (Nat.cast_nonneg (α := ℝ) (LL a b r p s))
    unfold cost; linarith
  obtain ⟨s,hs,all⟩ : ∃ s : List Bool, s.length = d ∧ ∀ n : ℕ, ∃ y, y.length = n ∧ G s y := by
    by_contra no
    push Not at no
    have : ∀ s : List Bool, ∃ n : ℕ, s.length = d → ∀ y : List Bool, y.length = n → ¬G s y := by
      intro s
      by_cases hs : s.length = d
      · obtain ⟨n,hn⟩ := no s hs; exact ⟨n,fun _ => hn⟩
      · exact ⟨0,fun z => absurd z hs⟩
    choose N hN using this
    obtain ⟨M,hM⟩ := ((List.finite_length_eq Bool d).image N).bddAbove
    obtain ⟨s,y,hs,hy,gy⟩ := ex M
    have := hM ⟨s,hs,rfl⟩
    exact hN s hs (y.take (N s)) (by rw [length_take]; omega) (cl s _ y (take_prefix _ _) gy)
  obtain ⟨y,hy⟩ := konig (cl s) all
  exact ⟨s,y,hs,fun n => ⟨(hy n).1,(hy n).2 _ (prefix_refl _)⟩⟩

/-- **Proposition 3(b)**. -/
theorem prop_three_b (ha : 1 ≤ a) (hb : a < b) (hr : 1 ≤ r) (h : r ≤ d)
    (irr : Irrational (bt a b r g)) : ¬Closes a b d r g (bt a b r g) := by
  intro c
  obtain ⟨s,y,hs,hy⟩ := prop_three_a (g := g) ha hb hr h
  have live (n : ℕ) : Live a b r g (bt a b r g) s (px y n) := by
    refine ⟨(hy n).1,fun p hp p0 => ?_⟩
    have e : p = px y p.length := by
      have l := hp.length_le
      rw [px_length] at l
      conv_lhs => rw [prefix_iff_eq_take.1 hp]
      rw [px,← map_take,take_range,min_eq_left l]; rfl
    have k := (hy p.length).2
    rw [← e] at k
    refine lt_of_le_of_ne k fun z => ?_
    have L : (0 : ℝ) < LL a b r p s := by exact_mod_cast LL_pos ha hb hr (h.trans hs.ge) p0
    refine irr ⟨((eps g*DD a b r p s : ℤ) : ℚ)/(LL a b r p s : ℕ),?_⟩
    unfold cost at z
    push_cast at z ⊢
    rw [div_eq_iff L.ne']; linarith
  obtain ⟨m,hm⟩ := ((c s hs).image List.length).bddAbove
  have := hm ⟨_,live (m+1),rfl⟩
  rw [px_length] at this; omega

/-- Over two even letters the test with two levels and one counted row closes at 0. -/
theorem even_closes (ea : Even a) (eb : Even b) : Closes a b 2 1 g 0 := by
  have z (q : Bool) (c : Bool) (m : ℕ) : sc (ex a b q (replicate (2*m) c)) = 0 := by
    induction m with
    | zero => simp [ex,wr,sc]
    | succ m ih =>
      rw [show 2*(m+1) = 2+2*m by ring,replicate_add,ex_app,sc_append]
      rw [show (q ^^ (replicate 2 c).length.bodd) = q by rw [length_replicate]; cases q <;> rfl,ih]
      rw [show replicate 2 c = [c]++[c] from rfl,ex_app,ex_one,ex_one,sc_append,Bc.sc_rep,Bc.sc_rep]
      cases q <;> simp [eps]
  have D0 (x : List Bool) : ∀ s : List Bool, s.length = 2 → DD a b 1 x s = 0 := by
    induction x with
    | nil => exact fun s _ => DD_nil s
    | cons c x ih =>
      intro s hs
      rw [← singleton_append,DD_app,ih _ (by rw [sh_length,hs]),add_zero]
      obtain ⟨q,e,rfl⟩ := length_eq_two.1 hs
      obtain ⟨m,hm⟩ : ∃ m, vl a b c = 2*m := by
        cases c
        · obtain ⟨m,rfl⟩ := ea; exact ⟨m,by simp [vl]; ring⟩
        · obtain ⟨m,rfl⟩ := eb; exact ⟨m,by simp [vl]; ring⟩
      simp [DD,ex_one,hm,z]
  intro s hs
  refine (Set.finite_singleton []).subset fun x hx => ?_
  by_contra x0
  have := hx.2 x (prefix_refl _) x0
  simp [cost,D0 x s hs] at this

/-- Over two even letters β* = 0. -/
theorem even_bs (ha : 1 ≤ a) (hb : a < b) (ea : Even a) (eb : Even b) : bs a b = 0 :=
  le_antisymm (bt_le ha hb le_rfl (adm_of_closes ha hb one_le_two (even_closes ea eb)))
    (bt_nn ha hb le_rfl)

/-- **Proposition 3(d)**. -/
theorem prop_three_d : bs 2 4 = 0 ∧ ∀ g, Closes 2 4 2 1 g 0 :=
  ⟨even_bs one_le_two (by norm_num) (by decide) (by decide),fun _ => even_closes (by decide) (by decide)⟩

#print axioms theorem_one_c
#print axioms rho_greatest
#print axioms corollary_two_iv
#print axioms prop_three_b
#print axioms prop_three_d
end Kol.Pas
