import CcBase
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith

/-!
# Sums over all columns, and paths between columns

`su n f` is the sum of `f` over all strings of `n` digits. Paths follow the crossings forwards and backwards; they can
be chosen without repeated vertices, so each edge is used at most once.
-/

namespace Kol.Cc

open List

/-- The sum over all strings of `n` digits. -/
def su {A : Type*} [AddCommMonoid A] : ℕ → (List Bool → A) → A
  | 0, f => f []
  | n + 1, f => su n (fun x => f (false :: x)) + su n (fun x => f (true :: x))

section Monoid

variable {A : Type*} [AddCommMonoid A]

lemma su_congr {n : ℕ} : ∀ {f h : List Bool → A}, (∀ x, x.length = n → f x = h x) → su n f = su n h := by
  induction n with
  | zero => intro f h H; exact H [] rfl
  | succ n ih =>
    intro f h H
    rw [su, su, ih fun x hx => H (false :: x) (by rw [length_cons, hx]),
      ih fun x hx => H (true :: x) (by rw [length_cons, hx])]

/-- `su` is the sum over the vectors of digits. -/
theorem su_eq (n : ℕ) : ∀ f : List Bool → A, su n f = ∑ x : List.Vector Bool n, f x.1 := by
  induction n with
  | zero =>
    intro f
    rw [Fintype.sum_eq_single (List.Vector.nil : List.Vector Bool 0) fun x hx => absurd (Subsingleton.elim _ _) hx]
    rfl
  | succ n ih =>
    intro f
    let e : Bool × List.Vector Bool n ≃ List.Vector Bool (n + 1) :=
      { toFun := fun p => p.1 ::ᵥ p.2
        invFun := fun v => (v.head, v.tail)
        left_inv := fun p => by simp
        right_inv := fun v => by simp }
    rw [su, ih, ih, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl

lemma su_zero (n : ℕ) : su n (fun _ => (0 : A)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [su, ih, add_zero]

lemma su_add (n : ℕ) : ∀ f h : List Bool → A, su n (fun x => f x + h x) = su n f + su n h := by
  induction n with
  | zero => intro f h; rfl
  | succ n ih => intro f h; rw [su, su, su, ih, ih]; exact add_add_add_comm _ _ _ _

lemma su_app (r q : ℕ) : ∀ f : List Bool → A, su (r + q) f = su r fun p => su q fun w => f (p ++ w) := by
  induction r with
  | zero => intro f; rw [Nat.zero_add]; rfl
  | succ r ih => intro f; rw [show r + 1 + q = r + q + 1 by omega, su, su, ih, ih]; rfl

/-- Crossing a word permutes the columns. -/
lemma su_Bf (n : ℕ) : ∀ (W : List Bool) (f : List Bool → A), su n (fun x => f (Bf W x)) = su n f := by
  induction n with
  | zero => intro W f; rfl
  | succ n ih =>
    intro W f
    simp only [su, Bf_cons]
    rw [ih (E false W) fun x => f ((false ^^ W.length.bodd) :: x), ih (E true W) fun x => f ((true ^^ W.length.bodd) :: x)]
    cases W.length.bodd
    · rfl
    · exact add_comm _ _

/-- A crossing moves the first digits by themselves. -/
lemma Bf_app (W p w : List Bool) : Bf W (p ++ w) = Bf W p ++ Bf (Wf W p) w := by
  induction p generalizing W with
  | nil => rfl
  | cons t p ih => rw [cons_append, Bf_cons, Bf_cons, ih]; rfl

lemma su_g (q : ℕ) (a : Bool) (p : List Bool) (F : List Bool → A) :
    su q (fun w => F (g a (p ++ w))) = su q fun w => F (g a p ++ w) := by
  have e : ∀ w, g a (p ++ w) = g a p ++ Bf (Wf [a] p) w := fun w => Bf_app [a] p w
  simp only [e]
  exact su_Bf q _ fun w => F (g a p ++ w)

lemma su_ginv (q : ℕ) (a : Bool) (p : List Bool) (F : List Bool → A) :
    su q (fun w => F (ginv a (p ++ w))) = su q fun w => F (ginv a p ++ w) := by
  have h := su_g q a (ginv a p) fun z => F (ginv a z)
  simp only [ginv_g, g_ginv] at h
  exact h.symm

lemma su_g' (n : ℕ) (a : Bool) (F : List Bool → A) : su n (fun z => F (g a z)) = su n F := su_Bf n [a] F

lemma su_ginv' (n : ℕ) (a : Bool) (F : List Bool → A) : su n (fun z => F (ginv a z)) = su n F := by
  have h := su_g' n a fun z => F (ginv a z)
  simp only [ginv_g] at h
  exact h.symm

lemma su_ite (y : List Bool) : ∀ F : List Bool → A, su y.length (fun x => if y = x then F x else 0) = F y := by
  induction y with
  | nil => intro F; rfl
  | cons b y ih =>
    intro F
    cases b
    · have h1 := ih fun x => F (false :: x)
      have h2 := su_zero (A := A) y.length
      simp only [length_cons, su, cons.injEq, true_and, Bool.false_eq_true, false_and, ite_false]
      rw [h1, h2, add_zero]
    · have h1 := ih fun x => F (true :: x)
      have h2 := su_zero (A := A) y.length
      simp only [length_cons, su, cons.injEq, true_and, reduceCtorEq, false_and, ite_false]
      rw [h1, h2, zero_add]

end Monoid

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma su_mul (n : ℕ) (c : R) : ∀ f : List Bool → R, su n (fun x => c * f x) = c * su n f := by
  induction n with
  | zero => intro f; rfl
  | succ n ih => intro f; rw [su, su, ih, ih, mul_add]

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma su_const (n : ℕ) (c : R) : su n (fun _ => c) = 2 ^ n * c := by
  induction n with
  | zero => rw [su, pow_zero, one_mul]
  | succ n ih => rw [su, ih]; ring

lemma su_mono {n : ℕ} : ∀ {f h : List Bool → R}, (∀ x, x.length = n → f x ≤ h x) → su n f ≤ su n h := by
  induction n with
  | zero => intro f h H; exact H [] rfl
  | succ n ih =>
    intro f h H
    exact add_le_add (ih fun x hx => H (false :: x) (by rw [length_cons, hx]))
      (ih fun x hx => H (true :: x) (by rw [length_cons, hx]))

lemma su_nonneg {n : ℕ} {f : List Bool → R} (H : ∀ x, 0 ≤ f x) : 0 ≤ su n f := by
  have := su_mono (n := n) (f := fun _ => 0) (h := f) fun x _ => H x
  rwa [su_zero] at this

lemma su_single (v : List Bool) : ∀ {F : List Bool → R}, (∀ x, 0 ≤ F x) → F v ≤ su v.length F := by
  induction v with
  | nil => intro F _; exact le_rfl
  | cons b v ih =>
    intro F H
    have h1 := ih (F := fun x => F (b :: x)) fun x => H _
    have h2 := su_nonneg (n := v.length) (f := fun x => F ((!b) :: x)) fun x => H _
    rw [length_cons, su]
    cases b
    · exact h1.trans (le_add_of_nonneg_right h2)
    · exact h1.trans (le_add_of_nonneg_left h2)

/-- Different pairs of a letter and a string contribute at most the whole sum. -/
lemma su_nodup {r : ℕ} {F : Bool → List Bool → R} (H : ∀ a x, 0 ≤ F a x) {l : List (Bool × List Bool)} (nd : l.Nodup)
    (hl : ∀ s ∈ l, s.2.length = r) : (l.map fun s => F s.1 s.2).sum ≤ su r (F false) + su r (F true) := by
  have key : (l.map fun s => F s.1 s.2).sum = su r fun x => (l.count (false, x) : R) * F false x +
      (l.count (true, x) : R) * F true x := by
    clear nd
    induction l with
    | nil => simp [su_zero]
    | cons s l ih =>
      obtain ⟨a, y⟩ := s
      have hy : y.length = r := hl _ mem_cons_self
      rw [map_cons, sum_cons, ih fun s hs => hl s (mem_cons_of_mem _ hs)]
      have e := su_ite y (F a)
      rw [hy] at e
      change F a y + _ = _
      rw [← e, ← su_add]
      refine su_congr fun x _ => ?_
      simp only [count_cons, beq_iff_eq, Prod.mk.injEq, Nat.cast_add]
      by_cases h : y = x <;> cases a <;> simp [h] <;> ring
  rw [key, ← su_add]
  refine su_mono fun x _ => add_le_add ?_ ?_
  · have h : (l.count (false, x) : R) ≤ 1 := by exact_mod_cast nodup_iff_count_le_one.1 nd _
    exact mul_le_of_le_one_left (H _ _) h
  · have h : (l.count (true, x) : R) ≤ 1 := by exact_mod_cast nodup_iff_count_le_one.1 nd _
    exact mul_le_of_le_one_left (H _ _) h

end Ordered

/-! ### Paths -/

/-- One step: a crossing forwards or backwards. -/
def mv (d : Bool × Bool) (z : List Bool) : List Bool := if d.2 then g d.1 z else ginv d.1 z

/-- The end of a path. -/
def act : List (Bool × Bool) → List Bool → List Bool
  | [], z => z
  | d :: s, z => act s (mv d z)

/-- The vertices of a path. -/
def verts : List (Bool × Bool) → List Bool → List (List Bool)
  | [], z => [z]
  | d :: s, z => z :: verts s (mv d z)

/-- The edges of a path, named by the letter and the end of the crossing. -/
def edges : List (Bool × Bool) → List Bool → List (Bool × List Bool)
  | [], _ => []
  | d :: s, z => (d.1, if d.2 then g d.1 z else z) :: edges s (mv d z)

lemma length_mv (d : Bool × Bool) (z : List Bool) : (mv d z).length = z.length := by
  unfold mv; split_ifs
  · exact length_g _ _
  · exact length_ginv _ _

lemma length_edges (s : List (Bool × Bool)) : ∀ z, ∀ x ∈ edges s z, x.2.length = z.length := by
  induction s with
  | nil => intro z x hx; exact absurd hx not_mem_nil
  | cons d s ih =>
    intro z x hx
    rcases mem_cons.1 hx with rfl | hx
    · simp only; split_ifs
      · exact length_g _ _
      · rfl
    · rw [ih _ x hx, length_mv]

lemma head_verts (s : List (Bool × Bool)) (z : List Bool) : z ∈ verts s z := by
  cases s <;> exact mem_cons_self

lemma edges_verts (s : List (Bool × Bool)) : ∀ z, ∀ x ∈ edges s z, x.2 ∈ verts s z ∧ ginv x.1 x.2 ∈ verts s z := by
  induction s with
  | nil => intro z x hx; exact absurd hx not_mem_nil
  | cons d s ih =>
    intro z x hx
    obtain ⟨a, b⟩ := d
    rcases mem_cons.1 hx with rfl | hx
    · cases b
      · exact ⟨mem_cons_self, mem_cons_of_mem _ (head_verts s _)⟩
      · exact ⟨mem_cons_of_mem _ (head_verts s _), by
          change ginv a (g a z) ∈ _; rw [ginv_g]; exact mem_cons_self⟩
    · exact ⟨mem_cons_of_mem _ (ih _ x hx).1, mem_cons_of_mem _ (ih _ x hx).2⟩

lemma edges_nodup (s : List (Bool × Bool)) : ∀ z, (verts s z).Nodup → (edges s z).Nodup := by
  induction s with
  | nil => intro z _; exact nodup_nil
  | cons d s ih =>
    intro z h
    obtain ⟨a, b⟩ := d
    obtain ⟨h1, h2⟩ := nodup_cons.1 h
    refine nodup_cons.2 ⟨fun q => h1 ?_, ih _ h2⟩
    have := edges_verts s _ _ q
    cases b
    · exact this.1
    · have t := this.2
      change ginv a (g a z) ∈ _ at t
      rwa [ginv_g] at t

/-- A path without repeated vertices exists. -/
def Reach (x v : List Bool) : Prop := ∃ s, act s x = v ∧ (verts s x).Nodup

lemma Reach.suffix {s : List (Bool × Bool)} : ∀ {y x : List Bool}, x ∈ verts s y → (verts s y).Nodup →
    Reach x (act s y) := by
  induction s with
  | nil => intro y x hx _; rw [mem_singleton.1 hx]; exact ⟨[], rfl, nodup_singleton _⟩
  | cons d s ih =>
    intro y x hx nd
    rcases mem_cons.1 hx with rfl | hx
    · exact ⟨d :: s, rfl, nd⟩
    · exact ih hx (nodup_cons.1 nd).2

lemma Reach.cons {d : Bool × Bool} {x v : List Bool} (h : Reach (mv d x) v) : Reach x v := by
  obtain ⟨s, rfl, nd⟩ := h
  by_cases hx : x ∈ verts s (mv d x)
  · exact Reach.suffix hx nd
  · exact ⟨d :: s, rfl, nodup_cons.2 ⟨hx, nd⟩⟩

lemma reach_iff {x y v : List Bool} (h : gConn x y) : Reach x v ↔ Reach y v := by
  induction h with
  | rel x y s =>
    obtain ⟨a, rfl⟩ := s
    exact ⟨fun h => Reach.cons (d := (a, false)) (by change Reach (ginv a (g a x)) v; rwa [ginv_g]),
      fun h => Reach.cons (d := (a, true)) h⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ i1 i2 => exact i1.trans i2

/-- Between two columns of the same length there is a path that uses every edge at most once. -/
theorem exists_path (p v : List Bool) : ∃ s, p.length = v.length → act s p = v ∧ (edges s p).Nodup := by
  by_cases h : p.length = v.length
  · obtain ⟨s, h1, h2⟩ := (reach_iff (gConn_all p v h)).2 ⟨[], rfl, nodup_singleton v⟩
    exact ⟨s, fun _ => ⟨h1, edges_nodup s p h2⟩⟩
  · exact ⟨[], fun q => absurd q h⟩

/-- A path moves the first digits by themselves, and permutes the others. -/
lemma su_act {A : Type*} [AddCommMonoid A] (q : ℕ) (F : List Bool → A) (s : List (Bool × Bool)) : ∀ p,
    su q (fun w => F (act s (p ++ w))) = su q fun w => F (act s p ++ w) := by
  induction s with
  | nil => intro p; rfl
  | cons d s ih =>
    intro p
    obtain ⟨a, b⟩ := d
    cases b
    · exact (su_ginv q a p fun z => F (act s z)).trans (ih _)
    · exact (su_g q a p fun z => F (act s z)).trans (ih _)

end Kol.Cc

#print axioms Kol.Cc.su_eq
#print axioms Kol.Cc.su_nodup
#print axioms Kol.Cc.exists_path
#print axioms Kol.Cc.su_act
