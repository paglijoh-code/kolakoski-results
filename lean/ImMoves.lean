import Mathlib

/-!
# Letter moves on finite columns

A colour rule `f a s` gives the colour of a run from its length `a` and its index modulo `q`. Crossing a letter `a`
acts on the first `h` digits of a column by a permutation, `mv f h a`. If every move of the smaller depth can be
realized on the tail without changing the first digit, the moves are transitive.
-/

namespace Kol.Im

/-- Strings of `h` digits modulo `q`. -/
def Str (q : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => ZMod q × Str q h

/-- The string with first digit `s` and tail `v`. -/
def cons {q h : ℕ} (s : ZMod q) (v : Str q h) : Str q (h + 1) := (s, v)

lemma exists_cons {q h : ℕ} (u : Str q (h + 1)) : ∃ s v, u = cons s v := ⟨u.1, u.2, rfl⟩

/-- The crossing permutation of the letter `a`: `(s, v) ↦ (s + 1, g_{f(a,s)}^a v)`. -/
def mv {q : ℕ} (f : ℕ → ZMod q → ℕ) : (h : ℕ) → ℕ → Equiv.Perm (Str q h)
  | 0, _ => 1
  | h + 1, a => Equiv.prodShear (Equiv.addRight 1) fun s => mv f h (f a s) ^ a

/-- The first `h` digits of the column of the cut `x`. -/
def col (q : ℕ) (P : ℕ → ℕ) : (h : ℕ) → ℕ → Str q h
  | 0, _ => ()
  | h + 1, x => ((x : ZMod q), col q P h (P x))

variable {q : ℕ} (f : ℕ → ZMod q → ℕ)

lemma mv_succ (h a : ℕ) (s : ZMod q) (v : Str q h) :
    mv f (h + 1) a (cons s v) = cons (s + 1) ((mv f h (f a s) ^ a) v) := rfl

/-- A path of letter moves. -/
def path (h : ℕ) (l : List ℕ) (u : Str q h) : Str q h := l.foldl (fun u a => mv f h a u) u

/-- From every string one can pass to every other by letters of `A`. -/
def Transitive (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ u v : Str q h, ∃ l : List ℕ, (∀ a ∈ l, a ∈ A) ∧ path f h l u = v

/-- The group of the moves. -/
def H (A : Set ℕ) (h : ℕ) : Subgroup (Equiv.Perm (Str q h)) := Subgroup.closure (mv f h '' A)

/-- The actions on the tail of the elements that fix the first digit `s`. -/
def L (A : Set ℕ) (h : ℕ) (s : ZMod q) : Subgroup (Equiv.Perm (Str q h)) where
  carrier := {t | ∃ g ∈ H f A (h + 1), ∀ v : Str q h, g (cons s v) = (cons s (t v))}
  one_mem' := ⟨1, one_mem _, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨g, hg, h1⟩ ⟨g', hg', h2⟩
    exact ⟨g * g', mul_mem hg hg', fun v => by rw [Equiv.Perm.mul_apply, h2, h1]; rfl⟩
  inv_mem' := by
    rintro a ⟨g, hg, h1⟩
    refine ⟨g⁻¹, inv_mem hg, fun v => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, h1, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

variable {f} {A : Set ℕ} {h : ℕ}

lemma mv_mem {a : ℕ} (ha : a ∈ A) : mv f h a ∈ H f A h := Subgroup.subset_closure ⟨a, ha, rfl⟩

/-- An element that moves the first digit from `s` to `t` carries `L t` into `L s`. -/
lemma transport {s t : ZMod q} {g : Equiv.Perm (Str q (h + 1))} {V x : Equiv.Perm (Str q h)}
    (hg : g ∈ H f A (h + 1)) (h1 : ∀ v : Str q h, g (cons s v) = (cons t (V v))) (hx : x ∈ L f A h t) :
    V⁻¹ * x * V ∈ L f A h s := by
  obtain ⟨y, hy, h2⟩ := hx
  refine ⟨g⁻¹ * y * g, mul_mem (mul_mem (inv_mem hg) hy) hg, fun v => ?_⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2, Equiv.Perm.inv_eq_iff_eq, h1]
  simp [Equiv.Perm.mul_apply]

/-- If `V` lies in `L s`, then so does everything in `L t`. -/
lemma transport' {s t : ZMod q} {g : Equiv.Perm (Str q (h + 1))} {V x : Equiv.Perm (Str q h)}
    (hg : g ∈ H f A (h + 1)) (h1 : ∀ v : Str q h, g (cons s v) = (cons t (V v))) (hV : V ∈ L f A h s)
    (hx : x ∈ L f A h t) : x ∈ L f A h s := by
  have := mul_mem (mul_mem hV (transport hg h1 hx)) (inv_mem hV)
  simpa [mul_assoc] using this

/-- Crossing `a` and then `b` backwards. -/
lemma cross {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (s : ZMod q) :
    (mv f h (f b s) ^ b)⁻¹ * mv f h (f a s) ^ a ∈ L f A h s := by
  refine ⟨(mv f (h + 1) b)⁻¹ * mv f (h + 1) a, mul_mem (inv_mem (mv_mem hb)) (mv_mem ha), fun v => ?_⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, mv_succ, mv_succ]
  simp [Equiv.Perm.mul_apply]

lemma pow_mv (a k : ℕ) (s : ZMod q) :
    ∃ V : Equiv.Perm (Str q h), ∀ v : Str q h, (mv f (h + 1) a ^ k) (cons s v) = cons (s + (k : ZMod q)) (V v) := by
  induction k with
  | zero => exact ⟨1, fun v => by simp⟩
  | succ k ih =>
    obtain ⟨V, hV⟩ := ih
    refine ⟨mv f h (f a (s + k)) ^ a * V, fun v => ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, hV, mv_succ, Nat.cast_succ, add_assoc]; rfl

/-- The step from one depth to the next, for the group. -/
lemma group_succ [NeZero q] (hA : A.Nonempty)
    (ht : ∀ u v : Str q h, ∃ g ∈ H f A h, g u = v)
    (hL : ∀ s, ∀ c ∈ A, mv f h c ∈ L f A h s) :
    ∀ u v : Str q (h + 1), ∃ g ∈ H f A (h + 1), g u = v := by
  intro u v
  obtain ⟨s, u, rfl⟩ := exists_cons u
  obtain ⟨t, v, rfl⟩ := exists_cons v
  obtain ⟨a, ha⟩ := hA
  obtain ⟨V, hV⟩ := pow_mv (f := f) (h := h) a (t - s).val s
  obtain ⟨g, hg, h1⟩ := ht (V u) v
  have hle : H f A h ≤ L f A h t := by
    rw [H, Subgroup.closure_le]; rintro _ ⟨c, hc, rfl⟩; exact hL t c hc
  obtain ⟨y, hy, h2⟩ := hle hg
  refine ⟨y * mv f (h + 1) a ^ (t - s).val, mul_mem hy (pow_mem (mv_mem ha) _), ?_⟩
  have e : s + ((t - s).val : ZMod q) = t := by rw [ZMod.natCast_zmod_val]; ring
  rw [Equiv.Perm.mul_apply, hV, e, h2, h1]

instance [NeZero q] (h : ℕ) : Finite (Str q h) := by
  induction h with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ h ih => exact inferInstanceAs (Finite (ZMod q × Str q h))

/-- Inverse moves can be replaced by positive powers. -/
lemma transitive_of_group [NeZero q] (ht : ∀ u v : Str q h, ∃ g ∈ H f A h, g u = v) :
    Transitive f A h := by
  intro u v
  obtain ⟨g, hg, rfl⟩ := ht u v
  replace hg : g ∈ Submonoid.closure (mv f h '' A) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]; exact hg
  clear ht
  induction hg using Submonoid.closure_induction generalizing u with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨[a], by simpa using ha, rfl⟩
  | one => exact ⟨[], by simp, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, h1, h2⟩ := hy u
    obtain ⟨l', h3, h4⟩ := hx (y u)
    refine ⟨l ++ l', fun a ha => (List.mem_append.mp ha).elim (h1 a) (h3 a), ?_⟩
    rw [path, List.foldl_append]
    change path f h l' (path f h l u) = _
    rw [h2, h4]; rfl

/-- **Transitivity at every depth**, from the step. -/
theorem transitive_all [NeZero q] (hA : A.Nonempty)
    (hL : ∀ h s, ∀ c ∈ A, mv f h c ∈ L f A h s) (h : ℕ) : Transitive f A h := by
  refine transitive_of_group ?_
  induction h with
  | zero => exact fun u v => ⟨1, one_mem _, rfl⟩
  | succ h ih => exact group_succ hA ih (hL h)

/-- **Lemma 1.** For a cyclic order `c` of letters that contain two consecutive integers, the moves are transitive
at every depth. -/
theorem cyclic [NeZero q] (c : ZMod q → ℕ) {a : ℕ} (h0 : ∃ s, c s = a) (h1 : ∃ s, c s = a + 1) (h : ℕ) :
    Transitive (fun _ s => c s) (Set.range c) h := by
  refine transitive_all ⟨a, h0⟩ (fun h s => ?_) h
  have own : ∀ s, mv (fun _ s => c s) h (c s) ∈ L (fun _ s => c s) (Set.range c) h s := fun s => by
    have := cross (f := fun _ s => c s) (h := h) (A := Set.range c) h1 h0 s
    rwa [pow_succ, inv_mul_cancel_left] at this
  have key : ∀ k : ℕ, mv (fun _ s => c s) h (c (s + (k : ZMod q))) ∈ L (fun _ s => c s) (Set.range c) h s ∧
      ∃ V ∈ L (fun _ s => c s) (Set.range c) h s, ∀ v : Str q h,
        (mv (fun _ s => c s) (h + 1) a ^ k) (cons s v) = cons (s + (k : ZMod q)) (V v) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using own s, 1, one_mem _, fun v => by simp⟩
    | succ k ih =>
      obtain ⟨h2, V, hV, h3⟩ := ih
      have h4 : ∀ v : Str q h, (mv (fun _ s => c s) (h + 1) a ^ (k + 1)) (cons s v) =
          cons (s + ((k + 1 : ℕ) : ZMod q)) ((mv (fun _ s => c s) h (c (s + (k : ZMod q))) ^ a * V) v) := fun v => by
        rw [pow_succ', Equiv.Perm.mul_apply, h3, mv_succ, Nat.cast_succ, add_assoc]; rfl
      have h5 := mul_mem (pow_mem h2 a) hV
      exact ⟨transport' (pow_mem (mv_mem h0) _) h4 h5 (own _), _, h5, h4⟩
  rintro _ ⟨t, rfl⟩
  have := (key (t - s).val).1
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

end Kol.Im
