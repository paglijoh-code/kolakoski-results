import CcError
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Theorem 3 and its Corollary

The linear maps of `CcError` applied to words, their average with weights given by the lengths of late images, and
the case that K omits a smooth word.
-/

namespace Kol.Cc

open List

/-! ### Lengths of images -/

lemma valsum_E_add (V : List Bool) : ∀ b, valsum (E b V) + valsum (E (!b) V) = 3 * valsum V := by
  induction V with
  | nil => intro b; rfl
  | cons a V ih =>
    intro b
    have h := ih (!b)
    have e : valsum (a :: V) = val a + valsum V := rfl
    rw [E_cons, E_cons, valsum_append, valsum_append, e]
    have r : valsum (replicate (val a) b) + valsum (replicate (val a) (!b)) = 3 * val a := by
      cases a <;> cases b <;> rfl
    omega

/-- **(3.1)**, for every word: the lengths of the images over all start columns. -/
theorem su_valsum (i : ℕ) : ∀ V : List Bool, su i (fun x => valsum (Wf V x)) = 3 ^ i * valsum V := by
  induction i with
  | zero => intro V; rw [su, Wf_nil, pow_zero, one_mul]
  | succ i ih =>
    intro V
    simp only [su, Wf_cons]
    rw [ih, ih, ← mul_add, show valsum (E false V) + valsum (E true V) = 3 * valsum V from valsum_E_add V false,
      pow_succ, mul_assoc]

/-- The length of the next image is the letter sum. -/
lemma length_image (V x : List Bool) (t : Bool) : (Wf V (x ++ [t])).length = valsum (Wf V x) := by
  rw [Wf_snoc, length_E]

/-- **(3.1)**: the lengths of the `h`-th images of the letter 1. -/
theorem three_one (i : ℕ) (t : Bool) : su i (fun x => (Wf [false] (x ++ [t])).length) = 3 ^ i := by
  simp only [length_image]
  rw [su_valsum]; exact mul_one _

/-- The mean length of an image. -/
theorem three_one_mean (i : ℕ) (V : List Bool) (t : Bool) :
    ((su i fun x => (Wf V (x ++ [t])).length : ℕ) : ℚ) / 2 ^ i = (3 / 2) ^ i * valsum V := by
  simp only [length_image]
  rw [su_valsum, div_pow]; push_cast; ring

/-- The image of the letter 1 is at most as long as the image of any letter. -/
lemma one_le_image (a : Bool) (x : List Bool) : valsum (Wf [false] x) ≤ valsum (Wf [a] x) := by
  cases a with
  | false => exact le_rfl
  | true =>
    cases x with
    | nil => decide
    | cons t x =>
      change valsum (Wf [t] x) ≤ valsum (Wf ([t] ++ [t]) x)
      rw [Wf_append, valsum_append]; omega

/-- The number of sites whose column begins with `x`. -/
def nb (W c x : List Bool) : ℕ := (sites W c).countP fun s => x.isPrefixOf s.1

lemma nb_cons (a : Bool) (W c x : List Bool) :
    nb (a :: W) c x = nb W (g a c) x + if c.take x.length = x then 1 else 0 := by
  unfold nb
  rw [sites, countP_cons]
  congr 1
  refine if_congr ?_ rfl rfl
  rw [isPrefixOf_iff_prefix, prefix_iff_eq_take]
  exact eq_comm

lemma su_ite' {A : Type*} [AddCommMonoid A] {n : ℕ} {y : List Bool} (hy : y.length = n) (F : List Bool → A) :
    su n (fun x => if y = x then F x else 0) = F y := by
  subst hy; exact su_ite y F

/-- The images of the sites together are the image of the word. -/
theorem sum_image (i : ℕ) (W : List Bool) : ∀ c : List Bool, i ≤ c.length →
    su i (fun x => nb W c x * valsum (Wf [false] x)) ≤ valsum (Wf W (c.take i)) := by
  induction W with
  | nil =>
    intro c _
    have : ∀ x, nb [] c x * valsum (Wf [false] x) = 0 := fun x => Nat.zero_mul _
    simp only [this, su_zero]; exact Nat.zero_le _
  | cons a W ih =>
    intro c hc
    have h1 := ih (g a c) (by rw [length_g]; exact hc)
    have e : su i (fun x => nb (a :: W) c x * valsum (Wf [false] x)) =
        su i (fun x => nb W (g a c) x * valsum (Wf [false] x)) + valsum (Wf [false] (c.take i)) := by
      rw [← su_ite' (n := i) (y := c.take i) (by rw [length_take, min_eq_left hc]) fun x => valsum (Wf [false] x),
        ← su_add]
      refine su_congr fun x hx => ?_
      rw [nb_cons a W c x, hx, add_mul, ite_mul, one_mul, zero_mul]
    have t : (g a c).take i = Bf [a] (c.take i) := (DB.Bf_take [a] c i).symm
    rw [e, show a :: W = [a] ++ W from rfl, Wf_append, valsum_append, ← t]
    have := one_le_image a (c.take i)
    omega

/-! ### The tables of a word -/

section Words

variable (R : Type*) [CommRing R]

/-- The data of a word. -/
def dat (W c : List Bool) : Data R :=
  (fun x => ((front (sites W c) x : ℤ) : R), fun x => ((back (sites W c) x : ℤ) : R),
    fun z => ((front (im W c) z : ℤ) : R))

/-- The typed tables of a word. -/
def typ (W c : List Bool) : Tabs R :=
  (fun a e z => ((tab (sites W c) a (e :: z) : ℤ) : R), fun e z => ((tab (im W c) e z : ℤ) : R))

lemma fit (h : ℕ) (W c : List Bool) : Fit h (dat R W c) (typ R W c) := by
  have S := word_sol W c h
  refine ⟨⟨fun e z hz => ?_, fun e z hz => ?_, fun z hz => ?_⟩, fun e z _ => ?_⟩
  · have := congrArg (Int.cast (R := R)) (S.one e z hz)
    push_cast at this; exact this
  · have := congrArg (Int.cast (R := R)) (S.two e z hz)
    push_cast at this; exact this
  · have := congrArg (Int.cast (R := R)) (S.sum z hz)
    push_cast at this; exact this
  · have := congrArg (Int.cast (R := R)) (front_eq (sites W c) (e :: z))
    push_cast at this; exact eq_sub_of_add_eq this.symm

/-- The columns that begin with `p`, sorted by their other digits. -/
lemma su_front (q : ℕ) (p : List Bool) (W : List Bool) : ∀ c : List Bool, c.length = p.length + q →
    (su q fun w => ((front (sites W c) (p ++ w) : ℤ) : R)) = nb W c p := by
  induction W with
  | nil =>
    intro c _
    have e : ∀ w, ((front (sites [] c) (p ++ w) : ℤ) : R) = 0 := fun w => Int.cast_zero
    simp only [e, su_zero]; exact Nat.cast_zero.symm
  | cons a W ih =>
    intro c hc
    have e : ∀ w, ((front (sites (a :: W) c) (p ++ w) : ℤ) : R) =
        ((front (sites W (g a c)) (p ++ w) : ℤ) : R) + if c = p ++ w then 1 else 0 := by
      intro w
      unfold front
      rw [sites, map_cons, count_cons]
      by_cases h : c = p ++ w <;> simp [h]
    simp only [e]
    rw [su_add, ih _ (by rw [length_g]; exact hc), nb_cons a W c p]
    push_cast
    congr 1
    by_cases h : c.take p.length = p
    · have hw : (c.drop p.length).length = q := by rw [length_drop]; omega
      have t : ∀ w, (c = p ++ w) ↔ c.drop p.length = w := fun w => by
        constructor
        · intro q; rw [q, drop_left]
        · intro q; rw [← q]; conv_lhs => rw [← take_append_drop p.length c, h]
      simp only [t, h, ite_true]
      exact su_ite' hw fun _ => (1 : R)
    · have t : ∀ w, ¬ c = p ++ w := fun w q => h (by rw [q, take_left])
      simp only [t, h, ite_false, su_zero]

/-- The path to `v` that the maps use. -/
noncomputable def paths (v p : List Bool) : List (Bool × Bool) := (exists_path p v).choose

lemma paths_spec {v p : List Bool} (h : p.length = v.length) :
    act (paths v p) p = v ∧ (edges (paths v p) p).Nodup := (exists_path p v).choose_spec h

/-- The linear map of Theorem 3 (a) for the beginning `e v` of columns. It depends on nothing else. -/
noncomputable def three (e : Bool) (v : List Bool) : Data R →ₗ[R] Tabs R := phi e v.length (paths v)

variable {R} [LinearOrder R] [IsStrictOrderedRing R]

/-- **Theorem 3 (a).** For columns of `1 + r + q` digits, the error of the map for `e v` is at most `6 * 2^r` times the
number of sites whose column begins with `e v`. For `R = ℤ` this is an integer linear map. -/
theorem theorem_3a (e : Bool) (v : List Bool) (q : ℕ) (W c : List Bool) (hc : c.length = v.length + q + 1) :
    sizeT (v.length + q) (three R e v (dat R W c) - typ R W c) ≤ 6 * 2 ^ v.length * nb W c (e :: v) := by
  have h := phi_error (r := v.length) (q := q) (fit R (v.length + q) W c)
    (fun e z => by change (0 : R) ≤ ((tab _ _ _ : ℤ) : R); unfold tab; positivity)
    (fun e z => by
      change ((tab _ _ _ : ℤ) : R) ≤ ((front _ _ : ℤ) : R)
      rw [front_eq]
      exact Int.cast_le.2 (le_add_of_nonneg_left (by unfold tab; positivity)))
    e (v := v) (s := paths v) fun p hp => (paths_spec hp).1
  refine h.trans (le_of_eq ?_)
  congr 1
  exact su_front R q (e :: v) W c (by rw [length_cons]; omega)

/-- **Theorem 3 (a)**, last sentence: without such a column the map gives the typed tables exactly. -/
theorem theorem_3a_exact (e : Bool) (v : List Bool) (q : ℕ) (W c : List Bool) (hc : c.length = v.length + q + 1)
    (no : ∀ s ∈ sites W c, ¬ (e :: v) <+: s.1) {z : List Bool} (hz : z.length = v.length + q) :
    (∀ a f, (three R e v (dat R W c)).1 a f z = (typ R W c).1 a f z) ∧
      ∀ f, (three R e v (dat R W c)).2 f z = (typ R W c).2 f z := by
  have h := theorem_3a (R := R) e v q W c hc
  have n0 : nb W c (e :: v) = 0 := countP_eq_zero.2 fun s hs q => no s hs (isPrefixOf_iff_prefix.1 q)
  rw [n0, Nat.cast_zero, mul_zero] at h
  obtain ⟨h1, h2⟩ := sizeT_eq_zero h hz
  exact ⟨fun a f => sub_eq_zero.1 (h1 a f), fun f => sub_eq_zero.1 (h2 f)⟩

/-- **Theorem 3 (c)** for the maps in (a). -/
theorem theorem_3c (e : Bool) (v : List Bool) (q : ℕ) (D D' : Data R) :
    sizeT (v.length + q) (three R e v D - three R e v D') ≤ 32 * 2 ^ v.length * sizeD (v.length + q) (D - D') := by
  rw [← map_sub]
  exact phi_size (D - D') e rfl fun p hp => paths_spec hp

end Words

/-! ### The average -/

lemma su_map {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] (φ : A →+ B) (n : ℕ) : ∀ f : List Bool → A,
    φ (su n f) = su n fun x => φ (f x) := by
  induction n with
  | zero => intro f; rfl
  | succ n ih => intro f; rw [su, su, map_add, ih, ih]

/-- The weight of a beginning of columns. -/
def wt (x : List Bool) : ℚ := valsum (Wf [false] x) / 3 ^ x.length

lemma wt_nonneg (x : List Bool) : 0 ≤ wt x := by unfold wt; positivity

lemma su_wt (n : ℕ) : su n wt = 1 := by
  have h := congrArg (Nat.cast (R := ℚ)) (su_valsum n [false])
  have c := su_map (Nat.castAddMonoidHom ℚ) n fun x => valsum (Wf [false] x)
  simp only [Nat.coe_castAddMonoidHom] at c
  rw [c] at h
  have e : su n wt = su n fun x => (1 / 3 ^ n : ℚ) * (valsum (Wf [false] x) : ℚ) := su_congr fun x hx => by
    unfold wt; rw [hx]; ring
  rw [e, su_mul, h]
  have : valsum [false] = 1 := rfl
  rw [this]; push_cast; field_simp

/-- The map of Theorem 3 (a) for a nonempty string. -/
noncomputable def three' : List Bool → Data ℚ →ₗ[ℚ] Tabs ℚ
  | [] => 0
  | e :: v => three ℚ e v

/-- The linear map of Theorem 3 (b): the average over all beginnings of `r + 1` digits. -/
noncomputable def mean (r : ℕ) : Data ℚ →ₗ[ℚ] Tabs ℚ := su (r + 1) fun x => wt x • three' x

lemma mean_apply (r : ℕ) (D : Data ℚ) : mean r D = su (r + 1) fun x => wt x • three' x D :=
  su_map (LinearMap.applyₗ D).toAddMonoidHom (r + 1) fun x => wt x • three' x

/-- **Theorem 3 (b).** The error of the average is at most `3 (2/3)^(r+1)` times the length of the image `r + 2`,
which is the letter sum of the image `r + 1`. -/
theorem theorem_3b (r q : ℕ) (W c : List Bool) (hc : c.length = r + q + 1) :
    sizeT (r + q) (mean r (dat ℚ W c) - typ ℚ W c) ≤ 3 * (2 / 3) ^ (r + 1) * valsum (Wf W (c.take (r + 1))) := by
  have e : mean r (dat ℚ W c) - typ ℚ W c = su (r + 1) fun x => wt x • (three' x (dat ℚ W c) - typ ℚ W c) := by
    have h1 : typ ℚ W c = su (r + 1) fun x => wt x • typ ℚ W c := by
      have := su_map (LinearMap.toSpanSingleton ℚ (Tabs ℚ) (typ ℚ W c)).toAddMonoidHom (r + 1) wt
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply] at this
      rw [← this, su_wt, one_smul]
    have h2 : mean r (dat ℚ W c) = su (r + 1) (fun x => wt x • (three' x (dat ℚ W c) - typ ℚ W c)) +
        su (r + 1) fun x => wt x • typ ℚ W c := by
      rw [mean_apply, ← su_add]
      refine su_congr fun x _ => ?_
      rw [smul_sub, sub_add_cancel]
    rw [h2, ← h1, add_sub_cancel_right]
  rw [e]
  refine (sizeT_su _ _ _).trans ?_
  have b : ∀ x : List Bool, x.length = r + 1 → sizeT (r + q) (wt x • (three' x (dat ℚ W c) - typ ℚ W c)) ≤
      (6 * 2 ^ r / 3 ^ (r + 1)) * ((nb W c x * valsum (Wf [false] x) : ℕ) : ℚ) := by
    intro x hx
    rw [sizeT_smul _ (wt_nonneg x)]
    obtain ⟨e, v, rfl⟩ := exists_cons_of_length_eq_add_one hx
    have hv : v.length = r := by simpa using hx
    have h := theorem_3a (R := ℚ) e v q W c (by omega)
    rw [hv] at h
    refine (mul_le_mul_of_nonneg_left h (wt_nonneg _)).trans (le_of_eq ?_)
    unfold wt
    rw [hx]; push_cast; ring
  refine (su_mono b).trans ?_
  rw [su_mul]
  have c1 := su_map (Nat.castAddMonoidHom ℚ) (r + 1) fun x => nb W c x * valsum (Wf [false] x)
  simp only [Nat.coe_castAddMonoidHom] at c1
  rw [← c1]
  have h := sum_image (r + 1) W c (by omega)
  have k : (6 * 2 ^ r / 3 ^ (r + 1) : ℚ) = 3 * (2 / 3) ^ (r + 1) := by rw [div_pow, pow_succ 2]; ring
  rw [k]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

/-- **Theorem 3 (c)** for the average. -/
theorem theorem_3c_mean (r q : ℕ) (D D' : Data ℚ) :
    sizeT (r + q) (mean r D - mean r D') ≤ 32 * 2 ^ r * sizeD (r + q) (D - D') := by
  rw [← map_sub, mean_apply]
  refine (sizeT_su _ _ _).trans ?_
  have b : ∀ x : List Bool, x.length = r + 1 → sizeT (r + q) (wt x • three' x (D - D')) ≤
      (32 * 2 ^ r * sizeD (r + q) (D - D')) * wt x := by
    intro x hx
    rw [sizeT_smul _ (wt_nonneg x), mul_comm]
    obtain ⟨e, v, rfl⟩ := exists_cons_of_length_eq_add_one hx
    have hv : v.length = r := by simpa using hx
    have h := theorem_3c (R := ℚ) e v q D D'
    rw [hv, ← map_sub] at h
    exact mul_le_mul_of_nonneg_right h (wt_nonneg _)
  refine (su_mono b).trans (le_of_eq ?_)
  rw [su_mul, su_wt, mul_one]

/-! ### The Corollary -/

/-- The columns of a stretch of K are the true columns of its cuts. -/
lemma sites_K (n m : ℕ) : ∀ a, ∀ s ∈ sites (seg a (a + m)) (phs n a), ∃ i, s.1 = phs n i := by
  induction m with
  | zero =>
    intro a s hs
    have : seg a (a + 0) = [] := length_eq_zero_iff.1 (by rw [length_seg]; omega)
    rw [this] at hs; exact absurd hs not_mem_nil
  | succ m ih =>
    intro a s hs
    have st : g (k a) (phs n a) = phs n (a + 1) := B_phs n a
    rw [seg_cons (show a < a + (m + 1) by omega), sites, st, show a + (m + 1) = a + 1 + m by omega] at hs
    rcases mem_cons.1 hs with rfl | hs
    · exact ⟨a, rfl⟩
    · exact ih _ s hs

/-- **The Corollary of Theorem 3.** If K omits a smooth word, then one integer linear map gives the typed tables of every
stretch of K exactly, for all depths from `r + 1` on, and it multiplies errors by at most `32 * 2^r`. -/
theorem corollary_3 {w : List Bool} (hw : DB.Smooth w) (ho : ¬ ∃ a, seg a (a + w.length) = w) :
    ∃ r, 1 ≤ r ∧ ∃ Φ : Data ℤ →ₗ[ℤ] Tabs ℤ, ∀ q,
      (∀ s t, s ≤ t → ∀ z : List Bool, z.length = r + q →
        (∀ a f, (Φ (dat ℤ (seg s t) (phs (r + q + 1) s))).1 a f z = (typ ℤ (seg s t) (phs (r + q + 1) s)).1 a f z) ∧
        ∀ f, (Φ (dat ℤ (seg s t) (phs (r + q + 1) s))).2 f z = (typ ℤ (seg s t) (phs (r + q + 1) s)).2 f z) ∧
      ∀ D D', sizeT (r + q) (Φ D - Φ D') ≤ 32 * 2 ^ r * sizeD (r + q) (D - D') := by
  obtain ⟨h, y, hy⟩ := OM.misses_of_omitted hw ho
  have h2 : 2 < h := by
    by_contra q
    exact OM.depth_le_two h (by omega) y hy
  obtain ⟨hl, hm⟩ := hy
  obtain ⟨e, v, rfl⟩ := exists_cons_of_length_eq_add_one hl
  have hv : v.length = h := by simpa using hl
  subst hv
  refine ⟨v.length, by omega, three ℤ e v, fun q => ⟨fun s t hst z hz => ?_, theorem_3c e v q⟩⟩
  refine theorem_3a_exact e v q _ _ (length_phs _ _) (fun x hx p => ?_) hz
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst
  obtain ⟨i, hi⟩ := sites_K _ m s x hx
  rw [hi, prefix_iff_eq_take, length_cons, take_phs (by omega), phs_succ] at p
  exact hm (P i) (by rw [keyK, k_P]; exact p.symm)

end Kol.Cc

#print axioms Kol.Cc.three_one
#print axioms Kol.Cc.three_one_mean
#print axioms Kol.Cc.theorem_3a
#print axioms Kol.Cc.theorem_3a_exact
#print axioms Kol.Cc.theorem_3b
#print axioms Kol.Cc.theorem_3c
#print axioms Kol.Cc.theorem_3c_mean
#print axioms Kol.Cc.corollary_3
