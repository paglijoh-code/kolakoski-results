import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! results/structure/finite-covers, Section 3: walks in directed graphs, lifts by permutations of
the sheets, components and periods (Lemma 4), and maps of graphs along which walks lift. -/
namespace Kol.Fc
open List

/-- A directed graph with vertices V and edges E: the edge e goes from `o e` to `t e`. -/
structure Gr (V E : Type*) where
  o : E → V
  t : E → V

variable {V E V' E' I : Type*}

namespace Gr

/-- There is a directed walk of length n. -/
inductive Dir (G : Gr V E) : ℕ → V → V → Prop
  | nil (v : V) : Dir G 0 v v
  | cons (e : E) {n : ℕ} {w : V} : Dir G n (G.t e) w → Dir G (n+1) (G.o e) w

/-- Walks that use edges forwards, `(e,true)`, or backwards, `(e,false)`. -/
inductive Walk (G : Gr V E) : List (E × Bool) → V → V → Prop
  | nil (v : V) : Walk G [] v v
  | fwd (e : E) {l : List (E × Bool)} {w : V} : Walk G l (G.t e) w → Walk G ((e,true)::l) (G.o e) w
  | bwd (e : E) {l : List (E × Bool)} {w : V} : Walk G l (G.o e) w → Walk G ((e,false)::l) (G.t e) w

/-- The two vertices lie in one weak component. -/
def Weak (G : Gr V E) (v w : V) : Prop := ∃ l, G.Walk l v w

/-- Every edge lies on a closed directed walk. -/
def Rec (G : Gr V E) : Prop := ∀ e, ∃ n, G.Dir n (G.t e) (G.o e)

/-- The gcd of the lengths of the closed directed walks in the component of v. -/
noncomputable def per (G : Gr V E) (v : V) : ℕ := Nat.setGcd {n | ∃ w, G.Weak v w ∧ G.Dir n w w}

/-- The lift of G to the sheets I, for labels φ. -/
def lift (G : Gr V E) (φ : E → Equiv.Perm I) : Gr (V × I) (E × I) where
  o e := (G.o e.1,e.2)
  t e := (G.t e.1,φ e.1 e.2)

end Gr

/-- The signed length: forward steps minus backward steps. -/
def sl : List (E × Bool) → ℤ
  | [] => 0
  | (_,true)::l => sl l+1
  | (_,false)::l => sl l-1

/-- The holonomy: the product of the labels in the order of the walk. -/
def hol (φ : E → Equiv.Perm I) : List (E × Bool) → Equiv.Perm I
  | [] => 1
  | (e,true)::l => hol φ l*φ e
  | (e,false)::l => hol φ l*(φ e)⁻¹

lemma sl_append (l m : List (E × Bool)) : sl (l++m) = sl l+sl m := by
  induction l with
  | nil => simp [sl]
  | cons x l ih =>
    obtain ⟨e,_ | _⟩ := x <;> simp only [cons_append,sl,ih] <;> ring

lemma hol_append (φ : E → Equiv.Perm I) (l m : List (E × Bool)) :
    hol φ (l++m) = hol φ m*hol φ l := by
  induction l with
  | nil => simp [hol]
  | cons x l ih => obtain ⟨e,_ | _⟩ := x <;> simp only [cons_append,hol,ih,mul_assoc]

/-- Backtracks do not change the signed length. -/
lemma sl_red {l m : List (E × Bool)} (h : FreeGroup.Red l m) : sl l = sl m := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    rw [ih]
    cases s with
    | @not a b e x => cases x <;> simp [sl_append,sl]

/-- Backtracks do not change the holonomy. -/
lemma hol_red (φ : E → Equiv.Perm I) {l m : List (E × Bool)} (h : FreeGroup.Red l m) :
    hol φ l = hol φ m := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    rw [ih]
    cases s with
    | @not a b e x => cases x <;> simp [hol_append,hol,mul_assoc]

namespace Gr
variable {G : Gr V E} {G' : Gr V' E'} {u v w : V} {n m k : ℕ}

lemma Dir.append (h : G.Dir n u v) (h' : G.Dir m v w) : G.Dir (n+m) u w := by
  induction h with
  | nil v => rwa [zero_add]
  | cons e _ ih => rw [add_right_comm]; exact .cons e (ih h')

lemma Walk.append {l l' : List (E × Bool)} (h : G.Walk l u v) (h' : G.Walk l' v w) :
    G.Walk (l++l') u w := by
  induction h with
  | nil v => exact h'
  | fwd e _ ih => exact .fwd e (ih h')
  | bwd e _ ih => exact .bwd e (ih h')

lemma Walk.rev {l : List (E × Bool)} (h : G.Walk l u v) : ∃ l', G.Walk l' v u ∧ sl l' = -sl l := by
  induction h with
  | nil v => exact ⟨[],.nil v,rfl⟩
  | fwd e _ ih =>
    obtain ⟨l',h1,h2⟩ := ih
    exact ⟨_,h1.append (.bwd e (.nil _)),by simp only [sl_append,sl,h2]; ring⟩
  | bwd e _ ih =>
    obtain ⟨l',h1,h2⟩ := ih
    exact ⟨_,h1.append (.fwd e (.nil _)),by simp only [sl_append,sl,h2]; ring⟩

lemma Dir.walk (h : G.Dir n u v) : ∃ l, G.Walk l u v ∧ sl l = n := by
  induction h with
  | nil v => exact ⟨[],.nil v,rfl⟩
  | cons e _ ih =>
    obtain ⟨l,h1,h2⟩ := ih
    exact ⟨_,.fwd e h1,by rw [sl,h2]; push_cast; rfl⟩

lemma Weak.refl (v : V) : G.Weak v v := ⟨[],.nil v⟩
lemma Weak.symm (h : G.Weak u v) : G.Weak v u := by
  obtain ⟨l,h⟩ := h
  obtain ⟨l',h',-⟩ := h.rev
  exact ⟨l',h'⟩
lemma Weak.trans (h : G.Weak u v) (h' : G.Weak v w) : G.Weak u w := by
  obtain ⟨l,h⟩ := h
  obtain ⟨l',h'⟩ := h'
  exact ⟨_,h.append h'⟩
lemma Weak.edge (G : Gr V E) (e : E) : G.Weak (G.o e) (G.t e) := ⟨_,.fwd e (.nil _)⟩
lemma Dir.weak (h : G.Dir n u v) : G.Weak u v := by
  obtain ⟨l,h,-⟩ := h.walk
  exact ⟨l,h⟩

lemma per_dvd (h : G.Weak v w) (d : G.Dir n w w) : G.per v ∣ n := Nat.setGcd_dvd_of_mem ⟨w,h,d⟩

lemma per_congr (h : G.Weak u v) : G.per u = G.per v := by
  unfold per
  congr 1
  ext n
  exact ⟨fun ⟨w,h1,h2⟩ => ⟨w,h.symm.trans h1,h2⟩,fun ⟨w,h1,h2⟩ => ⟨w,h.trans h1,h2⟩⟩

/-- A backward step can be replaced by a directed walk. -/
lemma Walk.dir (R : G.Rec) {l : List (E × Bool)} (h : G.Walk l u v) :
    ∃ n, G.Dir n u v ∧ (G.per u : ℤ) ∣ sl l-n := by
  induction h with
  | nil v => exact ⟨0,.nil v,by simp [sl]⟩
  | @fwd e l w _ ih =>
    obtain ⟨n,h1,h2⟩ := ih
    refine ⟨n+1,.cons e h1,?_⟩
    rw [per_congr (Weak.edge G e),sl]
    push_cast
    rwa [add_sub_add_right_eq_sub]
  | @bwd e l w _ ih =>
    obtain ⟨n,h1,h2⟩ := ih
    obtain ⟨m,h3⟩ := R e
    refine ⟨m+n,h3.append h1,?_⟩
    have c : G.per (G.t e) ∣ m+1 := by
      rw [← per_congr (Weak.edge G e)]
      exact per_dvd (Weak.refl _) (.cons e h3)
    rw [per_congr (Weak.edge G e)] at h2
    have := dvd_sub h2 (Int.natCast_dvd_natCast.2 c)
    rw [sl]
    push_cast at this ⊢
    rwa [show sl l-1-((m:ℤ)+n) = sl l-n-(m+1) by ring]

/-- **Lemma 4**: weak components are strongly connected. -/
theorem Weak.dir (R : G.Rec) (h : G.Weak u v) : ∃ n, G.Dir n u v := by
  obtain ⟨l,h⟩ := h
  obtain ⟨n,h,-⟩ := h.dir R
  exact ⟨n,h⟩

/-- The period divides the signed length of every closed walk. -/
lemma per_dvd_sl (R : G.Rec) (h : G.Weak v w) {l : List (E × Bool)} (c : G.Walk l w w) :
    (G.per v : ℤ) ∣ sl l := by
  obtain ⟨n,h1,h2⟩ := c.dir R
  rw [← per_congr h] at h2
  have := dvd_add h2 (Int.natCast_dvd_natCast.2 (per_dvd h h1))
  rwa [sub_add_cancel] at this

/-- **Lemma 4**: the period is the gcd of the signed lengths of all closed walks. -/
theorem per_eq_signed (R : G.Rec) (v : V) : G.per v =
    Nat.setGcd {n | ∃ w l, G.Weak v w ∧ G.Walk l w w ∧ n = (sl l).natAbs} := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_setGcd_iff]
    rintro _ ⟨w,l,h,c,rfl⟩
    exact Int.natCast_dvd.1 (per_dvd_sl R h c)
  · rw [per,Nat.dvd_setGcd_iff]
    rintro n ⟨w,h,c⟩
    obtain ⟨l,h1,h2⟩ := c.walk
    exact Nat.setGcd_dvd_of_mem ⟨w,l,h,h1,by rw [h2]; rfl⟩

/-- κ increases by 1 along the edges of the component of v. -/
def Pot (G : Gr V E) (v : V) (κ : V → ZMod k) : Prop :=
  ∀ e, G.Weak v (G.o e) → κ (G.t e) = κ (G.o e)+1

lemma Pot.walk {κ : V → ZMod k} (h : G.Pot v κ) {l : List (E × Bool)} (c : G.Walk l u w) :
    G.Weak v u → κ w = κ u+(sl l : ℤ) := by
  induction c with
  | nil v => intro _; simp [sl]
  | @fwd e l w _ ih =>
    intro hu
    rw [ih (hu.trans (Weak.edge G e)),h e hu,sl]; push_cast; ring
  | @bwd e l w _ ih =>
    intro hu
    have hu := hu.trans (Weak.edge G e).symm
    rw [ih hu,h e hu,sl]; push_cast; ring

lemma Pot.dir {κ : V → ZMod k} (h : G.Pot v κ) (hu : G.Weak v u) (c : G.Dir n u w) :
    κ w = κ u+n := by
  obtain ⟨l,h1,h2⟩ := c.walk
  rw [h.walk h1 hu,h2,Int.cast_natCast]

/-- A map to ℤ/k that increases by 1 along the edges exists only if k divides the period. -/
lemma Pot.dvd {κ : V → ZMod k} (h : G.Pot v κ) : k ∣ G.per v := by
  rw [per,Nat.dvd_setGcd_iff]
  rintro n ⟨w,hw,c⟩
  have := h.dir hw c
  rw [left_eq_add] at this
  exact (ZMod.natCast_eq_zero_iff _ _).1 this

/-- A component of period k has a map to ℤ/k that increases by 1 along the edges. -/
theorem exists_pot (R : G.Rec) (v : V) : ∃ κ : V → ZMod (G.per v), G.Pot v κ := by
  classical
  let f : V → ZMod (G.per v) := fun w =>
    if h : G.Weak v w then ((sl h.choose : ℤ) : ZMod (G.per v)) else 0
  have key (w : V) (l : List (E × Bool)) (c : G.Walk l v w) : f w = ((sl l : ℤ) : ZMod (G.per v)) := by
    have hw : G.Weak v w := ⟨l,c⟩
    change dite _ _ _ = _
    rw [dite_eq_left hw]
    obtain ⟨l',c',e⟩ := c.rev
    have := per_dvd_sl R (Weak.refl v) (hw.choose_spec.append c')
    rw [sl_append,e,← sub_eq_add_neg] at this
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 this
    rwa [Int.cast_sub,sub_eq_zero] at this
  refine ⟨f,fun e he => ?_⟩
  obtain ⟨l,c⟩ := he
  rw [key _ _ c,key _ _ (c.append (.fwd e (.nil _))),sl_append]
  simp [sl]

/-- In a finite component, walks of all large lengths that the period allows exist. -/
theorem all_large [Finite V] (R : G.Rec) {κ : V → ZMod (G.per v)} (hκ : G.Pot v κ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ u w, G.Weak v u → G.Weak v w → κ w = κ u+n → G.Dir n u w := by
  have one (u w : V) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → G.Weak v u → G.Weak v w → κ w = κ u+n → G.Dir n u w := by
    by_cases hu : G.Weak v u
    swap; · exact ⟨0,fun _ _ h => absurd h hu⟩
    by_cases hw : G.Weak v w
    swap; · exact ⟨0,fun _ _ _ h => absurd h hw⟩
    let s : Set ℕ := {n | G.Dir n u u}
    have cl : ∀ n ∈ AddSubmonoid.closure s, G.Dir n u u := fun n hn =>
      AddSubmonoid.closure_induction (motive := fun n _ => G.Dir n u u) (fun _ h => h) (Dir.nil u)
        (fun _ _ _ _ h1 h2 => h1.append h2) hn
    have g : Nat.setGcd s ∣ G.per v := by
      rw [per,Nat.dvd_setGcd_iff]
      rintro n ⟨x,hx,c⟩
      obtain ⟨a,ha⟩ := (hu.symm.trans hx).dir R
      obtain ⟨b,hb⟩ := (hx.symm.trans hu).dir R
      have h1 : Nat.setGcd s ∣ a+n+b := Nat.setGcd_dvd_of_mem ((ha.append c).append hb)
      have h2 : Nat.setGcd s ∣ a+b := Nat.setGcd_dvd_of_mem (ha.append hb)
      rw [add_right_comm] at h1
      exact (Nat.dvd_add_right h2).1 h1
    obtain ⟨N,hN⟩ := Nat.exists_mem_closure_of_ge s
    obtain ⟨a,ha⟩ := (hu.symm.trans hw).dir R
    refine ⟨N+a,fun n hn _ _ e => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ n by omega)
    have e' := hκ.dir hu ha
    rw [e,Nat.cast_add] at e'
    have z : (m : ZMod (G.per v)) = 0 := by
      have := add_left_cancel e'
      simpa using this
    have := cl m (hN m (by omega) (g.trans ((ZMod.natCast_eq_zero_iff _ _).1 z)))
    rw [add_comm]
    exact this.append ha
  choose N hN using one
  obtain ⟨M,hM⟩ := (Set.finite_range fun x : V × V => N x.1 x.2).bddAbove
  exact ⟨M,fun n hn u w => hN u w n (le_trans (hM ⟨(u,w),rfl⟩) hn)⟩

/-! ### Lifts -/

variable {φ : E → Equiv.Perm I}

lemma Dir.lift (φ : E → Equiv.Perm I) (h : G.Dir n u v) :
    ∃ σ : Equiv.Perm I, ∀ i, (G.lift φ).Dir n (u,i) (v,σ i) := by
  induction h with
  | nil v => exact ⟨1,fun i => .nil _⟩
  | cons e _ ih =>
    obtain ⟨σ,h⟩ := ih
    exact ⟨σ*φ e,fun i => .cons (G := G.lift φ) (e,i) (h (φ e i))⟩

/-- **Lemma 4**: every edge of the lift lies on a closed directed walk. -/
theorem Rec.lift [Finite I] (R : G.Rec) (φ : E → Equiv.Perm I) : (G.lift φ).Rec := by
  rintro ⟨e,i⟩
  obtain ⟨n,h⟩ := R e
  obtain ⟨σ,hσ⟩ := h.lift φ
  let τ := σ*φ e
  have loop (s : ℕ) : ∀ i, ∃ n, (G.lift φ).Dir n (G.o e,i) (G.o e,(τ^s) i) := by
    induction s with
    | zero => exact fun i => ⟨0,.nil _⟩
    | succ s ih =>
      intro i
      obtain ⟨n',h'⟩ := ih (τ i)
      refine ⟨_,(Dir.cons (G := G.lift φ) (e,i) (hσ (φ e i))).append h'⟩
  obtain ⟨m,hm⟩ := loop (orderOf τ-1) (τ i)
  refine ⟨_,(hσ (φ e i)).append (?_ : (G.lift φ).Dir m _ _)⟩
  have : (τ^(orderOf τ-1)) (τ i) = i := by
    rw [← Equiv.Perm.mul_apply,← pow_succ,Nat.sub_add_cancel (orderOf_pos τ),pow_orderOf_eq_one]
    rfl
  rw [this] at hm
  exact hm

/-- The lift of a walk ends on the sheet given by the holonomy. -/
lemma Walk.lift {l : List (E × Bool)} (h : G.Walk l u v) :
    ∀ i, ∃ l', (G.lift φ).Walk l' (u,i) (v,hol φ l i) ∧ sl l' = sl l := by
  induction h with
  | nil v => exact fun i => ⟨[],.nil _,rfl⟩
  | fwd e _ ih =>
    intro i
    obtain ⟨l',h1,h2⟩ := ih (φ e i)
    exact ⟨_,.fwd (G := G.lift φ) (e,i) h1,by simp only [sl,h2]⟩
  | bwd e _ ih =>
    intro i
    obtain ⟨l',h1,h2⟩ := ih ((φ e)⁻¹ i)
    have := Walk.bwd (G := G.lift φ) (e,(φ e)⁻¹ i) h1
    rw [show (G.lift φ).t (e,(φ e)⁻¹ i) = (G.t e,i) from
      congrArg (Prod.mk (G.t e)) ((φ e).apply_symm_apply i)] at this
    exact ⟨_,this,by simp only [sl,h2]⟩

/-- Walks of the lift are the lifts of walks. -/
lemma Walk.proj {l' : List ((E × I) × Bool)} {x y : V × I} (h : (G.lift φ).Walk l' x y) :
    ∃ l, G.Walk l x.1 y.1 ∧ hol φ l x.2 = y.2 ∧ sl l' = sl l := by
  induction h with
  | nil v => exact ⟨[],.nil _,rfl,rfl⟩
  | fwd e _ ih =>
    obtain ⟨l,h1,h2,h3⟩ := ih
    exact ⟨_,.fwd e.1 h1,h2,by simp only [sl,h3]⟩
  | bwd e _ ih =>
    obtain ⟨l,h1,h2,h3⟩ := ih
    refine ⟨_,.bwd e.1 h1,?_,by simp only [sl,h3]⟩
    rw [← h2,hol]
    simp [Gr.lift]

/-! ### Maps of graphs -/

/-- A map of directed graphs. -/
structure Map (G' : Gr V' E') (G : Gr V E) where
  v : V' → V
  e : E' → E
  o : ∀ x, v (G'.o x) = G.o (e x)
  t : ∀ x, v (G'.t x) = G.t (e x)

/-- The image of a walk. -/
def Map.im (g : Map G' G) (l : List (E' × Bool)) : List (E × Bool) := l.map fun x => (g.e x.1,x.2)

lemma Map.walk (g : Map G' G) {l : List (E' × Bool)} {x y : V'} (h : G'.Walk l x y) :
    G.Walk (g.im l) (g.v x) (g.v y) := by
  induction h with
  | nil v => exact .nil _
  | fwd e _ ih => rw [g.o]; rw [g.t] at ih; exact .fwd _ ih
  | bwd e _ ih => rw [g.t]; rw [g.o] at ih; exact .bwd _ ih

lemma Map.sl_im (g : Map G' G) (l : List (E' × Bool)) : sl (g.im l) = sl l := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨e,_ | _⟩ := x <;> simpa [Map.im,sl] using ih

lemma Map.hol_im (g : Map G' G) (φ : E → Equiv.Perm I) (l : List (E' × Bool)) :
    hol φ (g.im l) = hol (fun e => φ (g.e e)) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨e,_ | _⟩ := x
    · change hol φ (g.im l)*_ = _; rw [ih]; rfl
    · change hol φ (g.im l)*_ = _; rw [ih]; rfl

/-- Walks lift along g: over every walk γ from g u to g u' there is a walk from u to u' whose image
is γ with backtracks inserted. -/
def Map.Lifts (g : Map G' G) : Prop := ∀ u u' l, G.Walk l (g.v u) (g.v u') →
  ∃ l', G'.Walk l' u u' ∧ FreeGroup.Red (g.im l') l

/-- **Lemma 3**, the second half of the proof: if g is onto on edges and any two vertices of a fibre
are joined by a walk whose image is a product of backtracks, then walks lift. -/
theorem Map.lifts_of (g : Map G' G) (he : Function.Surjective g.e)
    (hf : ∀ u u', g.v u = g.v u' → ∃ l, G'.Walk l u u' ∧ FreeGroup.Red (g.im l) []) : g.Lifts := by
  intro u u' l h
  generalize hx : g.v u = x at h
  generalize hy : g.v u' = y at h
  induction h generalizing u with
  | nil v => exact hf u u' (hx.trans hy.symm)
  | @fwd e l w _ ih =>
    obtain ⟨e',rfl⟩ := he e
    obtain ⟨l1,a1,a2⟩ := hf u (G'.o e') (by rw [hx,g.o])
    obtain ⟨l2,b1,b2⟩ := ih (G'.t e') (g.t e') hy
    refine ⟨_,a1.append (.fwd e' b1),?_⟩
    rw [Map.im,map_append]
    exact FreeGroup.Red.append_append a2 (FreeGroup.Red.cons_cons b2)
  | @bwd e l w _ ih =>
    obtain ⟨e',rfl⟩ := he e
    obtain ⟨l1,a1,a2⟩ := hf u (G'.t e') (by rw [hx,g.t])
    obtain ⟨l2,b1,b2⟩ := ih (G'.o e') (g.o e') hy
    refine ⟨_,a1.append (.bwd e' b1),?_⟩
    rw [Map.im,map_append]
    exact FreeGroup.Red.append_append a2 (FreeGroup.Red.cons_cons b2)

variable {g : Map G' G}

/-- Walks of the lift of G with the labels φ lift to walks with the labels φ ∘ g. -/
lemma Map.Lifts.walk (h : g.Lifts) {x y : V'} {i j : I} {l : List ((E × I) × Bool)}
    (c : (G.lift φ).Walk l (g.v x,i) (g.v y,j)) :
    ∃ l', (G'.lift fun e => φ (g.e e)).Walk l' (x,i) (y,j) ∧ sl l' = sl l := by
  obtain ⟨m,h1,h2,h3⟩ := c.proj
  obtain ⟨m',h4,h5⟩ := h _ _ _ h1
  obtain ⟨l',h6,h7⟩ := h4.lift (φ := fun e => φ (g.e e)) i
  have := hol_red φ h5
  rw [g.hol_im] at this
  rw [this] at h6
  dsimp only at h2
  rw [h2] at h6
  exact ⟨l',h6,by rw [h7,h3,← sl_red h5,g.sl_im]⟩

lemma Map.walk_lift (g : Map G' G) {x y : V' × I} {l : List ((E' × I) × Bool)}
    (c : (G'.lift fun e => φ (g.e e)).Walk l x y) :
    ∃ l', (G.lift φ).Walk l' (g.v x.1,x.2) (g.v y.1,y.2) ∧ sl l' = sl l := by
  obtain ⟨m,h1,h2,h3⟩ := c.proj
  obtain ⟨l',h4,h5⟩ := (g.walk h1).lift (φ := φ) x.2
  rw [g.hol_im,h2] at h4
  exact ⟨l',h4,by rw [h5,g.sl_im,h3]⟩

/-- **Lemma 5** for one map: components correspond. -/
theorem Map.Lifts.weak (h : g.Lifts) {x y : V'} {i j : I} :
    (G'.lift fun e => φ (g.e e)).Weak (x,i) (y,j) ↔ (G.lift φ).Weak (g.v x,i) (g.v y,j) := by
  constructor
  · rintro ⟨l,c⟩
    obtain ⟨l',c',-⟩ := g.walk_lift c
    exact ⟨l',c'⟩
  · rintro ⟨l,c⟩
    obtain ⟨l',c',-⟩ := h.walk c
    exact ⟨l',c'⟩

/-- **Lemma 5** for one map: periods agree. -/
theorem Map.Lifts.per (h : g.Lifts) (hv : Function.Surjective g.v)
    (R : (G.lift φ).Rec) (R' : (G'.lift fun e => φ (g.e e)).Rec) (x : V') (i : I) :
    (G'.lift fun e => φ (g.e e)).per (x,i) = (G.lift φ).per (g.v x,i) := by
  rw [per_eq_signed R,per_eq_signed R']
  congr 1
  ext n
  constructor
  · rintro ⟨⟨w,j⟩,l,h1,h2,rfl⟩
    obtain ⟨l',c,e⟩ := g.walk_lift h2
    exact ⟨(g.v w,j),l',h.weak.1 h1,c,by rw [e]⟩
  · rintro ⟨⟨w,j⟩,l,h1,h2,rfl⟩
    obtain ⟨w,rfl⟩ := hv w
    obtain ⟨l',c,e⟩ := h.walk h2
    exact ⟨(w,j),l',h.weak.2 h1,c,by rw [e]⟩

end Gr
end Kol.Fc
#print axioms Kol.Fc.Gr.per_eq_signed
#print axioms Kol.Fc.Gr.all_large
#print axioms Kol.Fc.Gr.Rec.lift
#print axioms Kol.Fc.Gr.Map.lifts_of
#print axioms Kol.Fc.Gr.Map.Lifts.per
