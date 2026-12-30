/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MgFin

/-!
# macaulay-conjecture: from finite levels to the infinite tree

`act n g` is the action of a finite-level automorphism on the first `n` bits. Compatible families
of finite-level automorphisms are glued to one permutation of the binary strings.
-/

namespace MacaulayGroups

open BinaryTreeAut Kol.MJ Equiv

/-! ### The action -/

lemma act_nil : ∀ (n : ℕ) (g : Aut n), act n g [] = []
  | 0, _ => rfl
  | _ + 1, _ => rfl

lemma act_f {n : ℕ} (g : Aut (n + 1)) (v : List Bool) :
    act (n + 1) g (false :: v) = decide (rootFlip g ≠ 1) :: act n (secL g) v := by
  rw [act, flip_eq, left_eq]
  congr 1
  rcases C2_cases (rootFlip g) with h | h <;> rw [h] <;> decide

lemma act_t {n : ℕ} (g : Aut (n + 1)) (v : List Bool) :
    act (n + 1) g (true :: v) = decide (rootFlip g = 1) :: act n (secR g) v := by
  rw [act, flip_eq, right_eq]
  congr 1

lemma act_one : ∀ (n : ℕ) (v : List Bool), act n 1 v = v
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, false :: v => by rw [act_f, secL_one, act_one n]; simp [rootFlip_one]
  | n + 1, true :: v => by rw [act_t, secR_one, act_one n]; simp [rootFlip_one]

lemma act_mul : ∀ (n : ℕ) (g h : Aut n) (v : List Bool), act n (g * h) v = act n h (act n g v)
  | 0, _, _, _ => rfl
  | _ + 1, _, _, [] => rfl
  | n + 1, g, h, false :: v => by
    rw [act_f, act_f, secL_mul, rootFlip_mul]
    rcases C2_cases (rootFlip g) with h1 | h1
    · simp only [h1, ↓reduceIte, one_mul, ne_eq, not_true_eq_false, decide_false]
      rw [act_mul n, act_f]
    · simp only [h1, fl_ne_one, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
      rw [act_mul n, act_t]
      rcases C2_cases (rootFlip h) with h2 | h2 <;> simp [h2]
  | n + 1, g, h, true :: v => by
    rw [act_t, act_t, secR_mul, rootFlip_mul]
    rcases C2_cases (rootFlip g) with h1 | h1
    · simp only [h1, ↓reduceIte, one_mul, decide_true]
      rw [act_mul n, act_t]
    · simp only [h1, fl_ne_one, ↓reduceIte, decide_false]
      rw [act_mul n, act_f]
      rcases C2_cases (rootFlip h) with h2 | h2 <;> simp [h2]

lemma act_length : ∀ (n : ℕ) (g : Aut n) (v : List Bool), (act n g v).length = v.length
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | n + 1, g, false :: v => by rw [act_f, List.length_cons, act_length n, List.length_cons]
  | n + 1, g, true :: v => by rw [act_t, List.length_cons, act_length n, List.length_cons]

lemma act_prefix : ∀ (n : ℕ) (g : Aut n) (u v : List Bool), u <+: v → act n g u <+: act n g v
  | 0, _, _, _, h => h
  | n + 1, g, [], v, _ => List.nil_prefix
  | n + 1, g, b :: u, [], h => by simp at h
  | n + 1, g, b :: u, c :: v, h => by
    obtain ⟨rfl, h2⟩ := List.cons_prefix_cons.1 h
    cases b
    · rw [act_f, act_f, List.cons_prefix_cons]; exact ⟨rfl, act_prefix n _ u v h2⟩
    · rw [act_t, act_t, List.cons_prefix_cons]; exact ⟨rfl, act_prefix n _ u v h2⟩

/-- An element of level `n` is determined by its action on strings of length at most `n`. -/
lemma act_inj : ∀ (n : ℕ) (g h : Aut n), (∀ v : List Bool, v.length ≤ n → act n g v = act n h v) →
    g = h
  | 0, _, _, _ => Subsingleton.elim (α := BinaryTreeAut 0) _ _
  | n + 1, g, h, e => by
    have e0 := fun v (hv : v.length ≤ n) => e (false :: v) (by simpa using hv)
    have e1 := fun v (hv : v.length ≤ n) => e (true :: v) (by simpa using hv)
    simp only [act_f, act_t, List.cons.injEq] at e0 e1
    refine ext_iff'.2 ⟨act_inj n _ _ fun v hv => (e0 v hv).2, act_inj n _ _ fun v hv => (e1 v hv).2,
      ?_⟩
    have := (e1 [] (Nat.zero_le _)).1
    rcases C2_cases (rootFlip g) with h1 | h1 <;> rcases C2_cases (rootFlip h) with h2 | h2 <;>
      simp_all

lemma act_inv_act (n : ℕ) (g : Aut n) (v : List Bool) : act n g⁻¹ (act n g v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma act_act_inv (n : ℕ) (g : Aut n) (v : List Bool) : act n g (act n g⁻¹ v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-! ### Agreement of a permutation with a finite-level automorphism -/

/-- `g` acts on the first `n` bits as `a`. -/
def Agr (n : ℕ) (g : Perm (List Bool)) (a : Aut n) : Prop :=
  ∀ v : List Bool, v.length ≤ n → g v = act n a v

lemma Agr.one (n : ℕ) : Agr n 1 1 := fun v _ => (act_one n v).symm

lemma Agr.mul {n : ℕ} {g h : Perm (List Bool)} {a b : Aut n} (hg : Agr n g a) (hh : Agr n h b) :
    Agr n (g * h) (b * a) := fun v hv => by
  rw [Perm.mul_apply, hh v hv, hg _ (by rwa [act_length]), act_mul]

lemma Agr.inv {n : ℕ} {g : Perm (List Bool)} {a : Aut n} (hg : Agr n g a) :
    Agr n g⁻¹ a⁻¹ := fun v hv => by
  rw [Perm.inv_eq_iff_eq, hg _ (by rwa [act_length]), act_act_inv]

lemma Agr.pow {n : ℕ} {g : Perm (List Bool)} {a : Aut n} (hg : Agr n g a) :
    ∀ k : ℕ, Agr n (g ^ k) (a ^ k)
  | 0 => by rw [pow_zero, pow_zero]; exact Agr.one n
  | k + 1 => by rw [pow_succ, pow_succ']; exact (hg.pow k).mul hg

lemma Agr.unique {n : ℕ} {g : Perm (List Bool)} {a b : Aut n} (h1 : Agr n g a) (h2 : Agr n g b) :
    a = b := act_inj n a b fun v hv => (h1 v hv).symm.trans (h2 v hv)

lemma agr_zero {g : Perm (List Bool)} (h : g [] = []) (a : Aut 0) : Agr 0 g a := fun v hv => by
  obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hv)
  exact h.trans (act_nil 0 a).symm

/-- A permutation that agrees with some finite-level automorphism on every level is a tree
automorphism. -/
lemma isTreeAut_of_agr {g : Perm (List Bool)} (h : ∀ n, ∃ a, Agr n g a) : IsTreeAut g := by
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · obtain ⟨a, ha⟩ := h v.length
    rw [ha v le_rfl, act_length]
  · obtain ⟨a, ha⟩ := h v.length
    rw [ha v le_rfl, ha u huv.length_le]
    exact act_prefix _ _ _ _ huv

lemma perm_ext_of_agr {g h : Perm (List Bool)} (H : ∀ n, ∃ a, Agr n g a ∧ Agr n h a) : g = h := by
  refine Equiv.ext fun v => ?_
  obtain ⟨a, h1, h2⟩ := H v.length
  exact (h1 v le_rfl).trans (h2 v le_rfl).symm

/-! ### Restriction and gluing -/

/-- Restriction to one level less. -/
def res : (n : ℕ) → Aut (n + 1) → Aut n
  | 0, _ => 1
  | n + 1, g => mk (res n (secL g)) (res n (secR g)) (rootFlip g)

lemma act_res : ∀ (n : ℕ) (g : Aut (n + 1)) (v : List Bool), v.length ≤ n →
    act n (res n g) v = act (n + 1) g v
  | 0, g, v, hv => by
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hv)
    rfl
  | n + 1, g, [], _ => rfl
  | n + 1, g, false :: v, hv => by
    rw [act_f, act_f, res, secL_mk, rootFlip_mk, act_res n _ v (by simpa using hv)]
  | n + 1, g, true :: v, hv => by
    rw [act_t, act_t, res, secR_mk, rootFlip_mk, act_res n _ v (by simpa using hv)]

lemma res_mul (n : ℕ) (g h : Aut (n + 1)) : res n (g * h) = res n g * res n h :=
  act_inj n _ _ fun v hv => by
    rw [act_res n _ v hv, act_mul, act_mul, act_res n g v hv, act_res n h _ (by rwa [act_length])]

/-- Restriction as a homomorphism. -/
def resHom (n : ℕ) : Aut (n + 1) →* Aut n := MonoidHom.mk' (res n) (res_mul n)

lemma res_pow (n : ℕ) (g : Aut (n + 1)) (k : ℕ) : res n (g ^ k) = res n g ^ k :=
  map_pow (resHom n) g k

lemma res_zpow (n : ℕ) (g : Aut (n + 1)) (k : ℤ) : res n (g ^ k) = res n g ^ k :=
  map_zpow (resHom n) g k

lemma act_compat {a : (n : ℕ) → Aut n} (h : ∀ n, res n (a (n + 1)) = a n) (v : List Bool) :
    ∀ n, v.length ≤ n → act n (a n) v = act v.length (a v.length) v := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [← act_res n _ v hn, h, ih]

/-- **Gluing.** A compatible family of finite-level automorphisms comes from one permutation. -/
theorem glue {a : (n : ℕ) → Aut n} (h : ∀ n, res n (a (n + 1)) = a n) :
    ∃ g : Perm (List Bool), ∀ n, Agr n g (a n) := by
  refine ⟨⟨fun v => act v.length (a v.length) v, fun v => act v.length (a v.length)⁻¹ v,
    fun v => ?_, fun v => ?_⟩, fun n v hv => (act_compat h v n hv).symm⟩
  · change act (act v.length (a v.length) v).length (a _)⁻¹ _ = v
    rw [act_length]; exact act_inv_act _ _ v
  · change act (act v.length (a v.length)⁻¹ v).length (a _) _ = v
    rw [act_length]; exact act_act_inv _ _ v

/-! ### Letters on the infinite tree -/

variable {p q : ℕ}

lemma letters_fst (n : ℕ) : (letters p q (n + 1)).1 =
    mk ((letters p q n).1 ^ p) ((letters p q n).2 ^ p) fl := rfl

lemma letters_snd (n : ℕ) : (letters p q (n + 1)).2 =
    mk ((letters p q n).1 ^ q) ((letters p q n).2 ^ q) fl := rfl

lemma res_letters : ∀ n, res n (letters p q (n + 1)).1 = (letters p q n).1 ∧
    res n (letters p q (n + 1)).2 = (letters p q n).2
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := res_letters n
    constructor
    · rw [letters_fst (n + 1), res, secL_mk, secR_mk, rootFlip_mk,
        res_pow, res_pow, h1, h2, letters_fst n]
    · rw [letters_snd (n + 1), res, secL_mk, secR_mk, rootFlip_mk,
        res_pow, res_pow, h1, h2, letters_snd n]

/-- A letter pair acts on `n` bits as the two letters of level `n`. -/
lemma IsLetterPair.agr {a b : Perm (List Bool)} (h : IsLetterPair p q a b) :
    ∀ n, Agr n a (letters p q n).1 ∧ Agr n b (letters p q n).2
  | 0 => ⟨agr_zero h.1 _, agr_zero h.2.1 _⟩
  | n + 1 => by
    obtain ⟨i1, i2⟩ := h.agr n
    obtain ⟨h1, h2, h3⟩ := h
    constructor
    · rintro (_ | ⟨_ | _, v⟩) hv
      · exact h1
      · rw [(h3 v).1, letters_fst, act_f, secL_mk, rootFlip_mk,
          i1.pow p v (by simpa using hv)]; rfl
      · rw [(h3 v).2.1, letters_fst, act_t, secR_mk, rootFlip_mk,
          i2.pow p v (by simpa using hv)]; rfl
    · rintro (_ | ⟨_ | _, v⟩) hv
      · exact h2
      · rw [(h3 v).2.2.1, letters_snd, act_f, secL_mk, rootFlip_mk,
          i1.pow q v (by simpa using hv)]; rfl
      · rw [(h3 v).2.2.2, letters_snd, act_t, secR_mk, rootFlip_mk,
          i2.pow q v (by simpa using hv)]; rfl

lemma isLetterPair_of_agr {a b : Perm (List Bool)}
    (h : ∀ n, Agr n a (letters p q n).1 ∧ Agr n b (letters p q n).2) : IsLetterPair p q a b := by
  refine ⟨(h 0).1 [] le_rfl, (h 0).2 [] le_rfl, fun v => ?_⟩
  obtain ⟨i1, i2⟩ := h v.length
  obtain ⟨j1, j2⟩ := h (v.length + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [j1 _ (by simp), letters_fst, act_f, secL_mk, rootFlip_mk, i1.pow p v le_rfl]
    rfl
  · rw [j1 _ (by simp), letters_fst, act_t, secR_mk, rootFlip_mk, i2.pow p v le_rfl]
    rfl
  · rw [j2 _ (by simp), letters_snd, act_f, secL_mk, rootFlip_mk, i1.pow q v le_rfl]
    rfl
  · rw [j2 _ (by simp), letters_snd, act_t, secR_mk, rootFlip_mk, i2.pow q v le_rfl]
    rfl

/-- The letters `p`, `q` have exactly one action on the infinite tree. -/
theorem existsUnique_letterPair (p q : ℕ) :
    ∃! ab : Perm (List Bool) × Perm (List Bool), IsLetterPair p q ab.1 ab.2 := by
  obtain ⟨a, ha⟩ := glue (a := fun n => (letters p q n).1) fun n => (res_letters n).1
  obtain ⟨b, hb⟩ := glue (a := fun n => (letters p q n).2) fun n => (res_letters n).2
  refine ⟨(a, b), isLetterPair_of_agr fun n => ⟨ha n, hb n⟩, fun ⟨a', b'⟩ h => ?_⟩
  exact Prod.ext (perm_ext_of_agr fun n => ⟨_, (h.agr n).1, ha n⟩)
    (perm_ext_of_agr fun n => ⟨_, (h.agr n).2, hb n⟩)

/-- The letters are automorphisms of the infinite tree. -/
theorem IsLetterPair.isTreeAut {a b : Perm (List Bool)} (h : IsLetterPair p q a b) :
    IsTreeAut a ∧ IsTreeAut b :=
  ⟨isTreeAut_of_agr fun n => ⟨_, (h.agr n).1⟩, isTreeAut_of_agr fun n => ⟨_, (h.agr n).2⟩⟩

/-! ### Groups generated by two permutations -/

/-- The group generated by `a`, `b` acts on `n` bits as the group generated by `c`, `d`. -/
lemma closure_agr {n : ℕ} {a b : Perm (List Bool)} {c d : Aut n} (h1 : Agr n a c)
    (h2 : Agr n b d) : (∀ g ∈ Subgroup.closure {a, b}, ∃ k ∈ Subgroup.closure {c, d}, Agr n g k) ∧
    ∀ k ∈ Subgroup.closure {c, d}, ∃ g ∈ Subgroup.closure {a, b}, Agr n g k := by
  constructor
  · intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨c, Subgroup.subset_closure (Set.mem_insert _ _), h1⟩
      · exact ⟨d, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), h2⟩
    | one => exact ⟨1, one_mem _, Agr.one n⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, hk, e⟩ := hx
      obtain ⟨l, hl, e'⟩ := hy
      exact ⟨l * k, mul_mem hl hk, e.mul e'⟩
    | inv x _ hx =>
      obtain ⟨k, hk, e⟩ := hx
      exact ⟨k⁻¹, inv_mem hk, e.inv⟩
  · intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨a, Subgroup.subset_closure (Set.mem_insert _ _), h1⟩
      · exact ⟨b, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), h2⟩
    | one => exact ⟨1, one_mem _, Agr.one n⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, hk, e⟩ := hx
      obtain ⟨l, hl, e'⟩ := hy
      exact ⟨l * k, mul_mem hl hk, e'.mul e⟩
    | inv x _ hx =>
      obtain ⟨k, hk, e⟩ := hx
      exact ⟨k⁻¹, inv_mem hk, e.inv⟩

/-- **The decoding group on `n` bits is `K_n`.** -/
theorem IsLetterPair.level {a b : Perm (List Bool)} (h : IsLetterPair p q a b) (n : ℕ)
    (k : Aut n) : k ∈ K p q n ↔
      ∃ g ∈ Subgroup.closure {a, b}, ∀ v : List Bool, v.length ≤ n → g v = act n k v := by
  obtain ⟨h1, h2⟩ := closure_agr (h.agr n).1 (h.agr n).2
  refine ⟨h2 k, fun ⟨g, hg, e⟩ => ?_⟩
  obtain ⟨l, hl, e'⟩ := h1 g hg
  exact Agr.unique e e' ▸ hl

/-- The closure of the decoding group, by finite levels. -/
lemma IsLetterPair.mem_closure {a b : Perm (List Bool)} (h : IsLetterPair p q a b)
    (g : Perm (List Bool)) : g ∈ treeClosure (Subgroup.closure {a, b}) ↔
      ∀ n, ∃ k ∈ K p q n, Agr n g k := by
  refine forall_congr' fun n => ?_
  obtain ⟨h1, h2⟩ := closure_agr (h.agr n).1 (h.agr n).2
  constructor
  · rintro ⟨l, hl, e⟩
    obtain ⟨k, hk, e'⟩ := h1 l hl
    exact ⟨k, hk, fun v hv => (e v hv).trans (e' v hv)⟩
  · rintro ⟨k, hk, e⟩
    obtain ⟨l, hl, e'⟩ := h2 k hk
    exact ⟨l, hl, fun v hv => (e v hv).trans (e' v hv).symm⟩

/-! ### The model pair -/

lemma act_swap (n : ℕ) (v : List Bool) :
    act (n + 1) (mk 1 1 fl) (false :: v) = true :: v ∧
    act (n + 1) (mk 1 1 fl) (true :: v) = false :: v := by
  rw [act_f, act_t, secL_mk, secR_mk, act_one, rootFlip_mk]; exact ⟨rfl, rfl⟩

/-- The root flip at level `n`; trivial at level `0`. -/
def swp : (n : ℕ) → Aut n
  | 0 => 1
  | _ + 1 => mk 1 1 fl

lemma gg_model : ∀ n, gg 1 0 n = (X 1 0 n * swp n, swp n)
  | 0 => rfl
  | 1 => by
    refine Prod.ext ?_ rfl
    exact eq_of_rootFlip_eq_one rfl
  | n + 2 => by
    refine Prod.ext ?_ ?_
    · change mk ((Kol.MC.gens 1 0 n).1 ^ 1) ((Kol.MC.gens 1 0 n).2 ^ 1) fl =
        mk (Kol.MC.gens 1 0 n).1 (Kol.MC.gens 1 0 n).2 1 * mk 1 1 fl
      rw [mk_mul_mk_one]
      exact congrArg₂ (fun a b => mk a b fl) ((pow_one _).trans (mul_one _).symm)
        ((pow_one _).trans (mul_one _).symm)
    · exact congrArg₂ (fun a b => mk a b fl) (pow_zero _) (pow_zero _)

lemma X_succ (n : ℕ) : X 1 0 (n + 1) = mk (X 1 0 n * swp n) (swp n) 1 := by
  rw [X, gg_model]

lemma letters_eq_gg : ∀ n, letters p q n = gg p q n
  | 0 => rfl
  | n + 1 => letters_succ n

variable {s x : Perm (List Bool)}

lemma IsModelPair.agr (h : IsModelPair s x) : ∀ n, Agr n s (swp n) ∧ Agr n x (X 1 0 n)
  | 0 => ⟨agr_zero h.1 _, agr_zero h.2.1 _⟩
  | n + 1 => by
    obtain ⟨i1, i2⟩ := h.agr n
    obtain ⟨h1, h2, h3⟩ := h
    constructor
    · rintro (_ | ⟨_ | _, v⟩) _
      · exact h1
      · rw [(h3 v).1]; exact (act_swap n v).1.symm
      · rw [(h3 v).2.1]; exact (act_swap n v).2.symm
    · rintro (_ | ⟨_ | _, v⟩) hv
      · exact h2
      · have := (i1.mul i2) v (by simpa using hv)
        rw [Perm.mul_apply] at this
        rw [(h3 v).2.2.1, X_succ, act_f, secL_mk, rootFlip_mk, this]; rfl
      · rw [(h3 v).2.2.2, X_succ, act_t, secR_mk, rootFlip_mk, i1 v (by simpa using hv)]; rfl

/-- The model group is the decoding group of the pair `(1, 0)`. -/
lemma IsModelPair.letterPair (h : IsModelPair s x) : IsLetterPair 1 0 (s * x) s := by
  refine isLetterPair_of_agr fun n => ?_
  obtain ⟨i1, i2⟩ := h.agr n
  rw [letters_eq_gg, gg_model]
  exact ⟨i1.mul i2, i1⟩

lemma IsModelPair.closure_eq (_h : IsModelPair s x) :
    Subgroup.closure {s * x, s} = Subgroup.closure {s, x} := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · have h1 : s ∈ Subgroup.closure {s, x} := Subgroup.subset_closure (Set.mem_insert _ _)
    have h2 : x ∈ Subgroup.closure {s, x} := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    rintro _ (rfl | rfl)
    · exact mul_mem h1 h2
    · exact h1
  · have h1 : s * x ∈ Subgroup.closure {s * x, s} := Subgroup.subset_closure (Set.mem_insert _ _)
    have h2 : s ∈ Subgroup.closure {s * x, s} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    rintro _ (rfl | rfl)
    · exact h2
    · have := mul_mem (inv_mem h2) h1
      rwa [inv_mul_cancel_left] at this

lemma res_swp : ∀ n, res n (swp (n + 1)) = swp n
  | 0 => rfl
  | n + 1 => by
    rw [swp, res, secL_mk, secR_mk, rootFlip_mk, swp]
    exact congrArg₂ (fun a b => mk a b fl) (map_one (resHom n)) (map_one (resHom n))

lemma res_X : ∀ n, res n (X 1 0 (n + 1)) = X 1 0 n
  | 0 => rfl
  | n + 1 => by
    rw [X_succ (n + 1), res, secL_mk, secR_mk, rootFlip_mk, res_mul, res_X n, res_swp, X_succ n]

/-- The model pair exists and is unique. -/
theorem existsUnique_modelPair :
    ∃! sx : Perm (List Bool) × Perm (List Bool), IsModelPair sx.1 sx.2 := by
  obtain ⟨s, hs⟩ := glue (a := swp) res_swp
  obtain ⟨x, hx⟩ := glue (a := X 1 0) res_X
  refine ⟨(s, x), ⟨hs 0 [] le_rfl, hx 0 [] le_rfl, fun v => ?_⟩, fun ⟨s', x'⟩ h => ?_⟩
  · have i1 := hs (v.length + 1)
    have i2 := hx (v.length + 1)
    have i3 := ((hs v.length).mul (hx v.length)) v le_rfl
    rw [Perm.mul_apply] at i3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [i1 _ (by simp)]; exact (act_swap _ v).1
    · rw [i1 _ (by simp)]; exact (act_swap _ v).2
    · change x (false :: v) = false :: s (x v)
      rw [i2 _ (by simp), X_succ, act_f, secL_mk, rootFlip_mk, i3]; rfl
    · change x (true :: v) = true :: s v
      rw [i2 _ (by simp), X_succ, act_t, secR_mk, rootFlip_mk, hs v.length v le_rfl]; rfl
  · exact Prod.ext (perm_ext_of_agr fun n => ⟨_, (h.agr n).1, hs n⟩)
      (perm_ext_of_agr fun n => ⟨_, (h.agr n).2, hx n⟩)

/-! ### The conjugator -/

lemma X_pow_two_pow : ∀ n, X 1 0 n ^ (2 ^ n) = 1
  | 0 => Subsingleton.elim (α := BinaryTreeAut 0) _ _
  | n + 1 => by
    rw [X, mk_one_pow, one_eq_mk]
    rcases n with _ | m
    · exact congrArg₂ (fun a b => mk a b 1) (Subsingleton.elim (α := BinaryTreeAut 0) _ _)
        (Subsingleton.elim (α := BinaryTreeAut 0) _ _)
    · have e : ∀ g ∈ KK 1 0 (m + 1), g ^ (2 ^ (m + 1 + 1)) = 1 := fun g hg => by
        obtain ⟨c, hc⟩ := pow_dvd_pow 2 (show (m + 2) / 2 ≤ m + 1 + 1 by omega)
        rw [hc, pow_mul]
        exact (congrArg (· ^ c) (Kol.MC.pow_exponent_eq_one 1 0 m g hg)).trans (one_pow c)
      exact congrArg₂ (fun a b => mk a b 1) (e _ (gg_mem _).1) (e _ (gg_mem _).2)

lemma X_zpow_congr {n : ℕ} {a b : ℤ} (h : (2 : ℤ) ^ n ∣ a - b) : X 1 0 n ^ a = X 1 0 n ^ b := by
  obtain ⟨c, hc⟩ := h
  have e : X 1 0 n ^ ((2 : ℤ) ^ n) = 1 := by
    have := X_pow_two_pow n
    rw [← zpow_natCast] at this
    exact_mod_cast this
  rw [show a = b + 2 ^ n * c by linarith, zpow_add, zpow_mul, e, one_zpow, mul_one]

lemma res_T {t t' : ℕ → ℤ} {N : ℕ} (h : ∀ i, (2 : ℤ) ^ N ∣ t' i - t i) :
    ∀ n, n ≤ N → ∀ i, res n (T t' i (n + 1)) = T t i n
  | 0, _, _ => rfl
  | n + 1, hn, i => by
    rw [T, res, secL_mk, secR_mk, rootFlip_mk, res_mul, res_zpow, res_X,
      res_T h n (by omega) (i + 1), T, X_zpow_congr ((pow_dvd_pow 2 (by omega)).trans (h i))]

/-- **Theorem 2.** The closures of the decoding groups are conjugate to the closure of the model
group, by an automorphism of the tree that commutes with `s`. -/
theorem exists_conjugator (h : Odd (p + q)) (hm' : IsModelPair s x) :
    ∃ T₀ : Perm (List Bool), IsTreeAut T₀ ∧ T₀ * s = s * T₀ ∧
      ∀ a b, IsLetterPair p q a b → ∀ g,
        g ∈ treeClosure (Subgroup.closure {a, b}) ↔
          T₀ * g * T₀⁻¹ ∈ treeClosure (Subgroup.closure {s, x}) := by
  have hpq := odd_of h
  obtain ⟨T₀, hT⟩ := glue (a := fun n => T (tt p q (n + 1)) 0 n) fun n =>
    res_T (N := n + 1) (fun i => tt_congr hpq (n + 1) i) n (by omega) 0
  refine ⟨T₀, isTreeAut_of_agr fun n => ⟨_, hT n⟩, perm_ext_of_agr fun n => ?_,
    fun a b hab g => ?_⟩
  · refine ⟨_, (hT n).mul (hm'.agr n).1, ?_⟩
    have e : swp n * T (tt p q (n + 1)) 0 n = T (tt p q (n + 1)) 0 n * swp n := by
      rcases n with _ | n
      · exact Subsingleton.elim (α := BinaryTreeAut 0) _ _
      · rw [T, tt_zero, zpow_zero, mul_one, swp, mk_mul_mk_fl, mk_mul_mk_one]; simp; rfl
    change Agr n _ (swp n * T (tt p q (n + 1)) 0 n)
    rw [e]
    exact (hm'.agr n).1.mul (hT n)
  · rw [hab.mem_closure, ← hm'.closure_eq, hm'.letterPair.mem_closure]
    refine forall_congr' fun n => ?_
    obtain ⟨c, hc⟩ := exists_rel hpq (n + 1)
    have H := conj_iff hpq hc le_rfl 0
    constructor
    · rintro ⟨k, hk, e⟩
      rw [K_eq] at hk
      refine ⟨F (tt p q (n + 1)) 0 n k, by rw [K_eq]; exact (H k).1 hk, ?_⟩
      rw [F, mul_assoc (T _ _ _)⁻¹]
      exact ((hT n).mul e).mul (hT n).inv
    · rintro ⟨k, hk, e⟩
      rw [K_eq] at hk
      have e2 := ((hT n).inv.mul e).mul (hT n)
      rw [show T₀⁻¹ * (T₀ * g * T₀⁻¹) * T₀ = g by group] at e2
      refine ⟨_, ?_, e2⟩
      rw [K_eq, H]
      convert hk using 1
      rw [F]; group

/-! ### Consequences -/

lemma app_inv (g : Perm (List Bool)) (v : List Bool) : g (g⁻¹ v) = v := g.apply_symm_apply v
lemma inv_app (g : Perm (List Bool)) (v : List Bool) : g⁻¹ (g v) = v := g.symm_apply_apply v

lemma IsTreeAut.mul {g h : Perm (List Bool)} (hg : IsTreeAut g) (hh : IsTreeAut h) :
    IsTreeAut (g * h) :=
  ⟨fun v => (hg.1 _).trans (hh.1 v), fun u v huv => hg.2 _ _ (hh.2 u v huv)⟩

lemma IsTreeAut.inv {g : Perm (List Bool)} (hg : IsTreeAut g) : IsTreeAut g⁻¹ := by
  have hl : ∀ v, (g⁻¹ v).length = v.length := fun v => by
    rw [← hg.1 (g⁻¹ v), app_inv]
  refine ⟨hl, fun u v huv => ?_⟩
  have h1 : (g⁻¹ v).take u.length <+: g⁻¹ v := List.take_prefix _ _
  have h2 := hg.2 _ _ h1
  rw [app_inv] at h2
  have h3 : g ((g⁻¹ v).take u.length) = u := by
    refine (List.prefix_of_prefix_length_le h2 huv ?_).eq_of_length ?_
    · rw [hg.1, List.length_take]; exact min_le_left _ _
    · rw [hg.1, List.length_take, hl]; exact min_eq_left huv.length_le
  rw [← Perm.eq_inv_iff_eq] at h3
  exact h3 ▸ h1

/-- The closures of the decoding groups of any two pairs are conjugate, by a tree automorphism that
commutes with the change of the first bit. -/
theorem closures_conjugate {p' q' : ℕ} (h : Odd (p + q)) (h' : Odd (p' + q'))
    {a b a' b' : Perm (List Bool)} (hab : IsLetterPair p q a b) (hab' : IsLetterPair p' q' a' b')
    (hsx : IsModelPair s x) :
    ∃ T₀ : Perm (List Bool), IsTreeAut T₀ ∧ T₀ * s = s * T₀ ∧
      ∀ g, g ∈ treeClosure (Subgroup.closure {a, b}) ↔
        T₀ * g * T₀⁻¹ ∈ treeClosure (Subgroup.closure {a', b'}) := by
  obtain ⟨S, h1, h2, h3⟩ := exists_conjugator h hsx
  obtain ⟨S', h1', h2', h3'⟩ := exists_conjugator h' hsx
  refine ⟨S'⁻¹ * S, h1'.inv.mul h1, ?_, fun g => ?_⟩
  · have e : S'⁻¹ * s = s * S'⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h2', mul_inv_cancel_right]
    rw [mul_assoc, h2, ← mul_assoc, e, mul_assoc]
  · rw [h3 a b hab, h3' a' b' hab']
    exact Iff.of_eq (by congr 1; group)

lemma mem_treeClosure_conj {S : Perm (List Bool)} (hS : IsTreeAut S)
    (G : Subgroup (Perm (List Bool))) (g : Perm (List Bool)) :
    g ∈ treeClosure (G.map (MulAut.conj S⁻¹).toMonoidHom) ↔ S * g * S⁻¹ ∈ treeClosure G := by
  refine forall_congr' fun n => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, e⟩
    refine ⟨k, hk, fun v hv => ?_⟩
    have := e (S⁻¹ v) (by rwa [hS.inv.1])
    simp only [Perm.mul_apply, this]
    simp
  · rintro ⟨k, hk, e⟩
    refine ⟨_, ⟨k, hk, rfl⟩, fun v hv => ?_⟩
    have := e (S v) (by rwa [hS.1])
    simp only [Perm.mul_apply, inv_app] at this
    simp [← this]

/-- Each closure contains a dense subgroup that is generated by two elements and isomorphic to the
model group. -/
theorem exists_dense_model (h : Odd (p + q)) {a b : Perm (List Bool)}
    (hab : IsLetterPair p q a b) (hsx : IsModelPair s x) :
    ∃ c d : Perm (List Bool),
      treeClosure (Subgroup.closure {c, d}) = treeClosure (Subgroup.closure {a, b}) ∧
      Nonempty (Subgroup.closure {c, d} ≃* Subgroup.closure {s, x}) := by
  obtain ⟨S, h1, -, h3⟩ := exists_conjugator h hsx
  have e : (Subgroup.closure {s, x}).map (MulAut.conj S⁻¹).toMonoidHom =
      Subgroup.closure {MulAut.conj S⁻¹ s, MulAut.conj S⁻¹ x} := by
    rw [MonoidHom.map_closure, Set.image_pair]; rfl
  refine ⟨_, _, ?_, ⟨((Subgroup.closure {s, x}).equivMapOfInjective _
    (MulAut.conj S⁻¹).injective |>.trans (MulEquiv.subgroupCongr e)).symm⟩⟩
  ext g
  rw [← e, mem_treeClosure_conj h1, h3 a b hab]

end MacaulayGroups
