import ImMoves

/-!
# Self-readers

A self-reader equals the list of the lengths of its maximal constant runs. Here is a general construction from a rule
that chooses the colour of each run from the prefix before it.
-/

namespace Kol.Im

open Finset

/-- `P x`, the sum of the first `x` letters: the cut before run `x`. -/
def psum (w : ℕ → ℕ) (x : ℕ) : ℕ := ∑ i ∈ range x, w i

/-- `w` equals the sequence of the lengths of its maximal constant runs. -/
def SelfReader (w : ℕ → ℕ) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ x i, psum w x ≤ i → i < psum w (x + 1) → w i = w (psum w x)) ∧
    ∀ x, w (psum w (x + 1)) ≠ w (psum w x)

/-- Run `x` of `w` has length `w x` and colour `f (w x) x`. -/
def Rule (f : ℕ → ℕ → ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ x i, psum w x ≤ i → i < psum w (x + 1) → w i = f (w x) x

variable {w : ℕ → ℕ}

@[simp] lemma psum_zero : psum w 0 = 0 := rfl

lemma psum_succ (x : ℕ) : psum w (x + 1) = psum w x + w x := sum_range_succ _ _

lemma psum_lt (hw : ∀ i, 0 < w i) : StrictMono (psum w) :=
  strictMono_nat_of_lt_succ fun x => by have := hw x; rw [psum_succ]; omega

lemma le_psum (hw : ∀ i, 0 < w i) (x : ℕ) : x ≤ psum w x := (psum_lt hw).le_apply

lemma lt_psum (hw : ∀ i, 0 < w i) (h0 : 2 ≤ w 0) {x : ℕ} (hx : 0 < x) : x < psum w x := by
  induction x, hx using Nat.le_induction with
  | base => rw [psum_succ, psum_zero]; omega
  | succ x _ ih => have := hw x; rw [psum_succ]; omega

/-- Every site lies in a run. -/
lemma exists_run (hw : ∀ i, 0 < w i) (i : ℕ) : ∃ x, psum w x ≤ i ∧ i < psum w (x + 1) := by
  induction i with
  | zero => exact ⟨0, le_rfl, by simpa [psum_succ] using hw 0⟩
  | succ i ih =>
    obtain ⟨x, h1, h2⟩ := ih
    rcases Nat.lt_or_ge (i + 1) (psum w (x + 1)) with h | h
    · exact ⟨x, by omega, h⟩
    · exact ⟨x + 1, h, by rw [psum_succ (x + 1)]; have := hw (x + 1); omega⟩

/-- Every positive cut lies in a run or at its right end. -/
lemma exists_run' (hw : ∀ i, 0 < w i) {i : ℕ} (hi : 0 < i) : ∃ x, psum w x < i ∧ i ≤ psum w (x + 1) := by
  obtain ⟨x, h1, h2⟩ := exists_run hw (i - 1)
  exact ⟨x, by omega, by omega⟩

lemma Rule.at_start {f : ℕ → ℕ → ℕ} (h : Rule f w) (x : ℕ) : w (psum w x) = f (w x) x :=
  h.2 x _ le_rfl (psum_lt h.1 (Nat.lt_succ_self x))

lemma Rule.selfReader {f : ℕ → ℕ → ℕ} (h : Rule f w) (hf : ∀ x, f (w (x + 1)) (x + 1) ≠ f (w x) x) :
    SelfReader w :=
  ⟨h.1, fun x i h1 h2 => (h.2 x i h1 h2).trans (h.at_start x).symm, fun x => by
    rw [h.at_start, h.at_start]; exact hf x⟩

/-- The sum over a part of a run. -/
lemma Rule.psum_add {f : ℕ → ℕ → ℕ} (h : Rule f w) {x r : ℕ} (hr : r ≤ w x) :
    psum w (psum w x + r) = psum w (psum w x) + r * f (w x) x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, psum_succ, ih (by omega),
      h.2 x (psum w x + r) (by omega) (by rw [psum_succ]; omega)]; ring

/-- A word with a given rule is determined by its first letter. -/
theorem Rule.unique {f : ℕ → ℕ → ℕ} {w' : ℕ → ℕ} (h : Rule f w) (h' : Rule f w') (h0 : w 0 = w' 0)
    (h2 : 2 ≤ w 0) : w = w' := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    · obtain ⟨x, h3, h4⟩ := exists_run h.1 n
      have hx : x < n := by
        rcases Nat.eq_zero_or_pos x with rfl | hx
        · exact hn
        · exact (lt_psum h.1 h2 hx).trans_le h3
      have e : ∀ y ≤ n, psum w y = psum w' y := fun y hy =>
        sum_congr rfl fun i hi => ih i ((mem_range.mp hi).trans_le hy)
      rw [h.2 x n h3 h4, ih x hx, h'.2 x n (by rwa [← e x hx.le]) (by rwa [← e (x + 1) hx])]

/-- The columns move by the letter crossed. -/
theorem Rule.col_succ {q : ℕ} {f : ℕ → ZMod q → ℕ} (h : Rule (fun a x => f a x) w) (d x : ℕ) :
    col q (psum w) d (x + 1) = mv f d (w x) (col q (psum w) d x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    have key : ∀ r ≤ w x, col q (psum w) d (psum w x + r) =
        (mv f d (f (w x) x) ^ r) (col q (psum w) d (psum w x)) := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [← add_assoc, ih, h.2 x (psum w x + r) (by omega) (by rw [psum_succ]; omega), ihr (by omega), pow_succ']
        rfl
    change (((x + 1 : ℕ) : ZMod q), col q (psum w) d (psum w (x + 1))) =
      ((x : ZMod q) + 1, (mv f d (f (w x) x) ^ w x) (col q (psum w) d (psum w x)))
    rw [psum_succ, key _ le_rfl, Nat.cast_succ]

/-! ### Construction -/

section Build

variable (g : List ℕ → ℕ → ℕ) (seed : List ℕ) (m : ℕ)

/-- The prefix that is known when the runs before run `m + n` are written. -/
def known : ℕ → List ℕ
  | 0 => seed
  | n + 1 => known n ++ List.replicate ((known n).getD (m + n) 1) (g (known n) (m + n))

/-- The word. -/
def built (i : ℕ) : ℕ := (known g seed m i).getD i 1

/-- **Construction of a word that reads itself.** The rule `g` chooses the colour of run `x` from the prefix before
that run. -/
theorem exists_reader (hg : ∀ l x, 0 < g l x) (hm : m < seed.length)
    (hs : (seed.take m).sum = seed.length) (hp : ∀ a ∈ seed, 0 < a) :
    ∃ w : ℕ → ℕ, (∀ i (hi : i < seed.length), w i = seed[i]) ∧ (∀ i, 0 < w i) ∧
      ∀ x ≥ m, ∀ i, psum w x ≤ i → i < psum w (x + 1) →
        w i = g ((List.range (psum w x)).map w) x := by
  set K := known g seed m with hK
  have hKs : ∀ n, K (n + 1) = K n ++ List.replicate ((K n).getD (m + n) 1) (g (K n) (m + n)) :=
    fun _ => rfl
  have hpos : ∀ n, ∀ a ∈ K n, 0 < a := by
    intro n
    induction n with
    | zero => exact hp
    | succ n ih =>
      intro a ha
      rw [hKs, List.mem_append] at ha
      rcases ha with ha | ha
      · exact ih a ha
      · rw [List.eq_of_mem_replicate ha]; exact hg _ _
  have hgetpos : ∀ n i, 0 < (K n).getD i 1 := fun n i => by
    rcases Nat.lt_or_ge i (K n).length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact hpos n _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; exact one_pos
  have hlen : ∀ n, m + n < (K n).length := by
    intro n
    induction n with
    | zero => exact hm
    | succ n ih =>
      have := hgetpos n (m + n)
      rw [hKs, List.length_append, List.length_replicate]; omega
  have hpre : ∀ n k, K n <+: K (n + k) := by
    intro n k
    induction k with
    | zero => exact List.prefix_rfl
    | succ k ih => exact ih.trans (by rw [← add_assoc, hKs]; exact List.prefix_append _ _)
  have hget : ∀ n i, i < (K n).length → (K n).getD i 1 = built g seed m i := by
    intro n i hi
    have hi' : i < (K i).length := lt_of_le_of_lt (by omega) (hlen i)
    change _ = (K i).getD i 1
    rcases Nat.le_total n i with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', (hpre n k).getElem hi]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', (hpre i k).getElem hi']
  set w := built g seed m with hw
  have hmap : ∀ n, K n = (List.range (K n).length).map w := by
    intro n
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← hget n i h1, List.getD_eq_getElem _ _ h1]
  have hsum : ∀ n, psum w (m + n) = (K n).length := by
    intro n
    induction n with
    | zero =>
      have h0 : seed = (List.range seed.length).map w := hmap 0
      change psum w m = seed.length
      rw [← hs]
      conv_rhs => rw [h0]
      rw [← List.map_take, List.take_range, min_eq_left hm.le]
      rfl
    | succ n ih =>
      rw [← add_assoc, psum_succ, ih, hKs, List.length_append, List.length_replicate, hget n _ (hlen n)]
  refine ⟨w, fun i hi => ?_, fun i => hgetpos i i, fun x hx i h1 h2 => ?_⟩
  · rw [← hget 0 i hi]; exact List.getD_eq_getElem _ _ hi
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [hsum] at h1 ⊢
    rw [add_assoc, hsum] at h2
    rw [← hget (n + 1) i h2, List.getD_eq_getElem _ _ h2, ← hmap n]
    have h3 : i < (K n ++ List.replicate ((K n).getD (m + n) 1) (g (K n) (m + n))).length := h2
    change (K n ++ List.replicate ((K n).getD (m + n) 1) (g (K n) (m + n)))[i] = _
    rw [List.getElem_append_right h1, List.getElem_replicate]

end Build

/-- The expansion of a finite word whose first letter has the index `r`. -/
def expandFrom (f : ℕ → ℕ → ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | r, a :: l => List.replicate a (f a r) ++ expandFrom f (r + 1) l

/-- `v` occurs in `w`. -/
def Occurs (w : ℕ → ℕ) (v : List ℕ) : Prop := ∃ i, v = (List.range v.length).map fun j => w (i + j)

/-- `v` is allowed: it is a factor of the expansion of a word that occurs in `w`, where the index of the first letter
is chosen freely. -/
def Allowed (f : ℕ → ℕ → ℕ) (w : ℕ → ℕ) (v : List ℕ) : Prop :=
  ∃ u r, Occurs w u ∧ v <:+: expandFrom f r u

end Kol.Im
