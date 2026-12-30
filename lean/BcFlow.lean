import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Basic.Real.Basic

/-!
# structure/balanced-columns, Section 3: circulations on the graph of the phases

Public note `results/structure/balanced-columns/NOTE.md`. A vertex is an element of a finite type T,
and from t at most two edges leave, (t,false) and (t,true); the edge (t,a) goes to `g a t`.

* `Circ g E`: the circulations on the edge set E, a real vector space.
* `finrank_le`: **Lemma 2** in the form that is used: the space has dimension at most the number of
  vertices, if no nonempty proper set of vertices is closed under both maps and some vertex is missing.
* `cycles`: a circulation with values ≥ 0 is a real combination of at most r cycles with at most r
  edges each.
-/

namespace Kol.Bc
open Finset Module

variable {T : Type*} [Fintype T] [DecidableEq T] {g : Bool → T → T} {E : Finset (T × Bool)}

/-- Circulations on E with values in a field. -/
def CircK (K : Type*) [Field K] (g : Bool → T → T) (E : Finset (T × Bool)) :
    Submodule K (T × Bool → K) where
  carrier := {x | (∀ e ∉ E, x e = 0) ∧
    ∀ t, ∑ a, x (t,a) = ∑ e : T × Bool, if g e.2 e.1 = t then x e else 0}
  add_mem' := by
    rintro x y ⟨hx,cx⟩ ⟨hy,cy⟩
    refine ⟨fun e he => by simp [hx e he,hy e he],fun t => ?_⟩
    simp only [Pi.add_apply,sum_add_distrib,cx t,cy t]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp
  zero_mem' := ⟨fun _ _ => rfl,fun t => by simp⟩
  smul_mem' := by
    rintro c x ⟨hx,cx⟩
    refine ⟨fun e he => by simp [hx e he],fun t => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,cx t]
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp

/-- Real circulations on E. -/
noncomputable abbrev Circ (g : Bool → T → T) (E : Finset (T × Bool)) : Submodule ℝ (T × Bool → ℝ) := CircK ℝ g E

lemma mem_Circ {x : T × Bool → ℝ} : x ∈ Circ g E ↔ (∀ e ∉ E, x e = 0) ∧
    ∀ t, ∑ a, x (t,a) = ∑ e : T × Bool, if g e.2 e.1 = t then x e else 0 := Iff.rfl

/-- Vertices from which n steps lead to a vertex with at most one leaving edge. -/
def near (g : Bool → T → T) (E : Finset (T × Bool)) : ℕ → Set T
  | 0 => {t | ∃ a, (t,a) ∉ E}
  | n+1 => {t | ∃ a, g a t ∈ near g E n}

/-- No proper nonempty set is closed under both maps. -/
def Trans (g : Bool → T → T) : Prop :=
  ∀ S : Set T, S.Nonempty → (∀ t ∈ S, ∀ a, g a t ∈ S) → S = Set.univ

omit [Fintype T] [DecidableEq T] in
lemma exists_near (tr : Trans g) {t₀ : T} (h : ∀ a, (t₀,a) ∉ E) (t : T) : ∃ n, t ∈ near g E n := by
  by_contra c
  have := tr {t | ¬ ∃ n, t ∈ near g E n} ⟨t,c⟩ (by
    rintro t ht a ⟨n,hn⟩
    exact ht ⟨n+1,a,hn⟩)
  have m : t₀ ∈ {t | ¬ ∃ n, t ∈ near g E n} := by rw [this]; trivial
  exact m ⟨0,false,h false⟩

/-- **Lemma 2.** -/
theorem finrank_le_K {K : Type*} [Field K] (tr : Trans g) {V : Finset T} (hV : ∀ e ∈ E, e.1 ∈ V) {t₀ : T} (h0 : t₀ ∉ V) :
    finrank K (CircK K g E) ≤ V.card := by
  classical
  have ne := exists_near (g := g) (E := E) tr (t₀ := t₀) fun a h => h0 (hV _ h)
  let ds : T → ℕ := fun t => Nat.find (ne t)
  have key : ∀ t, ∃ b, (t,!b) ∈ E → (t,b) ∈ E → ds (g (!b) t) < ds t := by
    intro t
    have s := Nat.find_spec (ne t)
    rcases e : Nat.find (ne t) with _ | n
    · rw [e] at s
      obtain ⟨a,ha⟩ := s
      exact ⟨a,fun _ h => absurd h ha⟩
    · rw [e] at s
      obtain ⟨a,ha⟩ := s
      refine ⟨!a,fun _ _ => ?_⟩
      rw [Bool.not_not]
      have : ds (g a t) ≤ n := Nat.find_min' _ ha
      have : ds t = n+1 := e
      omega
  choose b hb using key
  -- at a vertex with one edge, record that edge
  let r : T → Bool := fun t => if (t,b t) ∈ E then b t else !(b t)
  have hr : ∀ t, (t,!(r t)) ∈ E → ds (g (!(r t)) t) < ds t := by
    intro t h
    by_cases c : (t,b t) ∈ E
    · have e : r t = b t := ite_eq_left c
      rw [e] at h ⊢
      exact hb t h c
    · have e : r t = !(b t) := ite_eq_right c
      rw [e,Bool.not_not] at h
      exact absurd h c
  let F : CircK K g E →ₗ[K] (V → K) :=
    { toFun := fun x t => x.1 (t.1,r t.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have z : ∀ t, x.1 (t,r t) = 0 := by
      intro t
      by_cases h : t ∈ V
      · exact congrFun hx ⟨t,h⟩
      · exact x.2.1 _ fun c => h (hV _ c)
    have out : ∀ t, ∑ a, x.1 (t,a) = x.1 (t,!(r t)) := by
      intro t
      have := z t
      rw [Fintype.sum_bool]
      cases e : r t <;> rw [e] at this <;> simp [this]
    obtain ⟨M,hM⟩ : ∃ M, ∀ t, ds t ≤ M :=
      ⟨∑ t, ds t,fun t => single_le_sum (f := ds) (fun _ _ => Nat.zero_le _) (mem_univ t)⟩
    have main : ∀ n t, M-ds t ≤ n → x.1 (t,!(r t)) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro t ht
        rw [← out t,x.2.2 t]
        refine sum_eq_zero fun e _ => ?_
        split_ifs with c
        · obtain ⟨s,a⟩ := e
          by_cases q : a = r s
          · rw [q]; exact z s
          · have q' : a = !(r s) := by cases a <;> cases h : r s <;> simp_all
            subst q'
            by_cases m : (s,!(r s)) ∈ E
            · have l := hr s m
              dsimp only at c
              rw [c] at l
              have := hM s
              exact ih (M-ds s) (by omega) s le_rfl
            · exact x.2.1 _ m
        · rfl
    ext ⟨t,a⟩
    by_cases q : a = r t
    · rw [q]; exact z t
    · have q' : a = !(r t) := by cases a <;> cases h : r t <;> simp_all
      rw [q']; exact main _ t le_rfl
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [finrank_fintype_fun_eq_card,Fintype.card_coe] at this

theorem finrank_le (tr : Trans g) {V : Finset T} (hV : ∀ e ∈ E, e.1 ∈ V) {t₀ : T} (h0 : t₀ ∉ V) :
    finrank ℝ (Circ g E) ≤ V.card := finrank_le_K tr hV h0

/-- The indicator of a set of edges. -/
def ind (F : Finset (T × Bool)) (e : T × Bool) : ℝ := if e ∈ F then 1 else 0

/-- Sets of edges that are disjoint unions of directed cycles. -/
def Cyc (g : Bool → T → T) (E : Finset (T × Bool)) : Set (Finset (T × Bool)) :=
  {F | F ⊆ E ∧ ind F ∈ Circ g E ∧ ∀ e ∈ F, ∀ f ∈ F, e.1 = f.1 → e = f}

omit [Fintype T] [DecidableEq T] in
lemma exists_periodic [Finite T] (f : T → T) (t : T) : ∃ n, f^[n] t ∈ Function.periodicPts f := by
  obtain ⟨m,n,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] t
  wlog l : m < n generalizing m n
  · exact this n m ne.symm e.symm (by omega)
  refine ⟨m,n-m,by omega,?_⟩
  change f^[n-m] (f^[m] t) = f^[m] t
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le]
  exact e.symm

/-- A circulation with values ≥ 0 that is not 0 is positive on a cycle. -/
lemma exists_cycle {x : T × Bool → ℝ} (hx : x ∈ Circ g E) (p : ∀ e, 0 ≤ x e) (ne : x ≠ 0) :
    ∃ F ∈ Cyc g E, F.Nonempty ∧ ∀ e ∈ F, 0 < x e := by
  classical
  let Q : T → Prop := fun t => ∃ a, 0 < x (t,a)
  have ch : ∀ t, ∃ a, Q t → 0 < x (t,a) := fun t => by
    by_cases h : Q t
    · obtain ⟨a,ha⟩ := h; exact ⟨a,fun _ => ha⟩
    · exact ⟨false,fun c => absurd c h⟩
  choose c hc using ch
  let f : T → T := fun t => g (c t) t
  have step : ∀ t, Q t → Q (f t) := by
    intro t ht
    have h1 : 0 < ∑ a, x (f t,a) := by
      rw [hx.2 (f t)]
      refine lt_of_lt_of_le (hc t ht) ?_
      have := single_le_sum (f := fun e : T × Bool => if g e.2 e.1 = f t then x e else 0)
        (fun e _ => by split_ifs; exacts [p e,le_rfl]) (mem_univ (t,c t))
      simpa [f] using this
    obtain ⟨a,-,ha⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Bool => (0 : ℝ))
      (g := fun a => x (f t,a)) (by simpa using h1)
    exact ⟨a,ha⟩
  have steps : ∀ n t, Q t → Q (f^[n] t) := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => intro t h; rw [Function.iterate_succ_apply]; exact ih _ (step _ h)
  obtain ⟨⟨t,a⟩,h0⟩ := Function.ne_iff.mp ne
  have qt : Q t := ⟨a,lt_of_le_of_ne (p _) (Ne.symm h0)⟩
  obtain ⟨n,hn⟩ := exists_periodic f t
  let U : Finset T := univ.filter fun t => t ∈ Function.periodicPts f ∧ Q t
  have mU : ∀ t, t ∈ U ↔ t ∈ Function.periodicPts f ∧ Q t := by simp [U]
  let F : Finset (T × Bool) := U.image fun t => (t,c t)
  have mF : ∀ e : T × Bool, e ∈ F ↔ e.1 ∈ U ∧ e.2 = c e.1 := by
    rintro ⟨s,a⟩
    simp only [F,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨t,ht,rfl,rfl⟩; exact ⟨ht,rfl⟩
    · rintro ⟨h,e⟩; exact ⟨s,h,rfl,e.symm⟩
  have pos : ∀ e ∈ F, 0 < x e := by
    rintro ⟨s,a⟩ he
    obtain ⟨h,e⟩ := (mF _).mp he
    dsimp only at h e
    rw [e]; exact hc s ((mU s).mp h).2
  have sub : F ⊆ E := fun e he => by
    by_contra c
    have := pos e he
    rw [hx.1 e c] at this
    exact lt_irrefl _ this
  refine ⟨F,⟨sub,⟨fun e he => ite_eq_right fun c => he (sub c),?_⟩,?_⟩,?_,pos⟩
  · intro s
    have l : ∑ a, ind F (s,a) = if s ∈ U then 1 else 0 := by
      have : ∀ a, ind F (s,a) = if a = c s then (if s ∈ U then 1 else 0) else 0 := by
        intro a
        unfold ind
        by_cases h1 : a = c s <;> by_cases h2 : s ∈ U <;> simp [mF,h1,h2]
      simp only [this,sum_ite_eq',mem_univ,ite_true]
    have rr : (∑ e : T × Bool, if g e.2 e.1 = s then ind F e else 0) = if s ∈ U then 1 else 0 := by
      have e1 : (∑ e : T × Bool, if g e.2 e.1 = s then ind F e else 0) =
          ∑ t, if t ∈ U ∧ f t = s then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun t _ => ?_
        have : ∀ a, (if g a t = s then ind F (t,a) else 0) =
            if a = c t then (if t ∈ U ∧ f t = s then 1 else 0) else 0 := by
          intro a
          unfold ind
          by_cases h1 : a = c t
          · subst h1
            by_cases h2 : t ∈ U <;> by_cases h3 : g (c t) t = s <;> simp [mF,h2,h3,f]
          · simp [mF,h1]
        simp only [this,sum_ite_eq',mem_univ,ite_true]
      rw [e1]
      have bij := Function.bijOn_periodicPts (f := f)
      split_ifs with h
      · obtain ⟨hp,hq⟩ := (mU s).mp h
        obtain ⟨m,m0,hm⟩ := hp
        have hm : f^[m] s = s := hm
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp m0)
        have pre : f (f^[m] s) = s := (Function.iterate_succ_apply' f m s).symm.trans hm
        have pm : f^[m] s ∈ Function.periodicPts f := by
          obtain ⟨u,hu,e⟩ := bij.surjOn ((mU s).mp h).1
          have : ∀ n v, v ∈ Function.periodicPts f → f^[n] v ∈ Function.periodicPts f := by
            intro n
            induction n with
            | zero => exact fun _ h => h
            | succ n ih => intro v h; rw [Function.iterate_succ_apply]; exact ih _ (bij.mapsTo h)
          exact this m s ((mU s).mp h).1
        rw [sum_eq_single (f^[m] s)]
        · exact ite_eq_left ⟨(mU _).mpr ⟨pm,steps m s hq⟩,pre⟩
        · intro v _ hv
          refine ite_eq_right fun c => hv ?_
          exact bij.injOn ((mU v).mp c.1).1 pm (c.2.trans pre.symm)
        · simp
      · refine sum_eq_zero fun t _ => ite_eq_right fun c => h ?_
        obtain ⟨h1,h2⟩ := (mU t).mp c.1
        rw [← c.2]
        exact (mU _).mpr ⟨bij.mapsTo h1,step t h2⟩
    rw [l,rr]
  · rintro ⟨s,a⟩ he ⟨t,b⟩ hf e
    have h1 := ((mF _).mp he).2
    have h2 := ((mF _).mp hf).2
    dsimp only at e h1 h2
    subst e
    rw [h1,h2]
  · exact ⟨(f^[n] t,c (f^[n] t)),(mF _).mpr ⟨(mU _).mpr ⟨hn,steps n t qt⟩,rfl⟩⟩

lemma mem_span_cyc : ∀ n (x : T × Bool → ℝ), x ∈ Circ g E → (∀ e, 0 ≤ x e) →
    (univ.filter fun e => x e ≠ 0).card ≤ n → x ∈ Submodule.span ℝ (ind '' Cyc g E) := by
  classical
  intro n
  induction n with
  | zero =>
    intro x _ _ h
    have : x = 0 := by
      funext e
      by_contra c
      have : e ∈ univ.filter fun e => x e ≠ 0 := by simpa using c
      rw [card_eq_zero.mp (Nat.le_zero.mp h)] at this
      simp at this
    rw [this]; exact zero_mem _
  | succ n ih =>
    intro x hx p h
    by_cases z : x = 0
    · rw [z]; exact zero_mem _
    obtain ⟨F,hF,Fne,pos⟩ := exists_cycle hx p z
    obtain ⟨e₀,m0,mn⟩ := exists_min_image F x Fne
    set y : T × Bool → ℝ := x-x e₀ • ind F with hy
    have ye : ∀ e, y e = x e-(if e ∈ F then x e₀ else 0) := fun e => by
      simp only [hy,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ind]; split_ifs <;> simp
    have my : y ∈ Circ g E := sub_mem hx (Submodule.smul_mem _ _ hF.2.1)
    have py : ∀ e, 0 ≤ y e := fun e => by
      rw [ye]; split_ifs with c
      · have := mn e c; linarith
      · simpa using p e
    have lt : (univ.filter fun e => y e ≠ 0).card < (univ.filter fun e => x e ≠ 0).card := by
      refine card_lt_card (ssubset_iff_of_subset ?_ |>.mpr ⟨e₀,?_,?_⟩)
      · intro e he
        simp only [mem_filter,mem_univ,true_and,ne_eq] at he ⊢
        intro c; apply he
        rw [ye,c]
        split_ifs with q
        · have := pos e q; rw [c] at this; exact absurd this (lt_irrefl _)
        · simp
      · simpa using (pos e₀ m0).ne'
      · simp [ye,m0]
    have := ih y my py (by omega)
    have e : x = y+x e₀ • ind F := by rw [hy]; abel
    rw [e]
    exact add_mem this (Submodule.smul_mem _ _ (Submodule.subset_span ⟨F,hF,rfl⟩))

lemma card_cyc {V : Finset T} (hV : ∀ e ∈ E, e.1 ∈ V) {F : Finset (T × Bool)} (h : F ∈ Cyc g E) :
    F.card ≤ V.card :=
  card_le_card_of_injOn Prod.fst (fun e he => hV e (h.1 he)) fun e he f hf c => h.2.2 e he f hf c

/-- **The cycles.** -/
theorem cycles (tr : Trans g) {V : Finset T} (hV : ∀ e ∈ E, e.1 ∈ V) {t₀ : T} (h0 : t₀ ∉ V)
    {x : T × Bool → ℝ} (hx : x ∈ Circ g E) (p : ∀ e, 0 ≤ x e) :
    ∃ (d : ℕ) (F : Fin d → Finset (T × Bool)) (w : Fin d → ℝ), d ≤ V.card ∧
      (∀ i, F i ⊆ E ∧ (F i).card ≤ V.card) ∧
      ∀ l : T × Bool → ℝ, ∑ e, x e*l e = ∑ i, (∑ e ∈ F i, l e)*w i := by
  classical
  obtain ⟨b,sb,sp,li⟩ := exists_linearIndependent ℝ (ind '' Cyc g E)
  have bC : ∀ v : b, ∃ F ∈ Cyc g E, ind F = v := fun v => sb v.2
  choose F hF eF using bC
  have fin : Finite b := li.finite
  have := Fintype.ofFinite b
  have cb : Fintype.card b ≤ V.card := by
    refine le_trans ?_ (finrank_le tr hV h0)
    let u : b → Circ g E := fun v => ⟨v,by rw [← eF v]; exact (hF v).2.1⟩
    have : LinearIndependent ℝ u := by
      have h : LinearIndependent ℝ ((Circ g E).subtype ∘ u) := li
      exact h.of_comp
    exact this.fintype_card_le_finrank
  have mx := mem_span_cyc _ x hx p le_rfl
  rw [← sp,← Subtype.range_coe (s := b)] at mx
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mx
  let q := Fintype.equivFin b
  refine ⟨Fintype.card b,fun i => F (q.symm i),fun i => w (q.symm i),cb,
    fun i => ⟨(hF _).1,card_cyc hV (hF _)⟩,fun l => ?_⟩
  rw [q.symm.sum_comp fun v => (∑ e ∈ F v, l e)*w v,← hw]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_subset (subset_univ (F v))]
  · refine sum_congr rfl fun e he => ?_
    rw [← eF v]; simp [ind,he]; ring
  · intro e _ he
    rw [← eF v]; simp [ind,he]

end Kol.Bc
#print axioms Kol.Bc.cycles
