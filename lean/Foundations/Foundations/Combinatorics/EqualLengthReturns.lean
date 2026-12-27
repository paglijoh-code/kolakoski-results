/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Equal-length returns in a finite multigraph

A finite directed multigraph is given by a type of vertices `V`, a finite type of edges `E` and
source and target maps `s t : E → V`. A walk from `v` is a list of edges, each starting where the
previous one ended.

If no vertex has two distinct closed walks of the same length, then the number of walks of
length `n` from any vertex is at most `((n + 1) * (#E + 1)) ^ #V`, a polynomial in `n`
(`card_walks_le`). So a finite multigraph in which walks from some vertex are more numerous than
that has a vertex with two distinct closed walks of the same positive length
(`exists_ne_closed_walks_of_lt_card_walks`). In particular this holds when the walks from some
vertex grow exponentially (`exists_ne_closed_walks_of_exp_growth`).

## Proof

Cut a walk from `v` at its last visit to `v`. The part before is a closed walk at `v`, unique given
its length by hypothesis; the part after is empty or an edge out of `v` followed by a walk that
never visits `v`, so the count drops to a graph with one vertex fewer.

## Implementation notes

We use edge lists rather than `Quiver.Path` so that walks of a given length form a `Finset`
without dependent types.
-/

@[expose] public section

open Finset

namespace EdgeWalk

variable {V E : Type*} (s t : E → V)

/-- The end vertex of the edge list `l` read as a walk from `v` (only the targets matter). -/
def walkEnd : V → List E → V
  | v, [] => v
  | _, e :: l => walkEnd (t e) l

/-- `IsWalkIn s t S v l`: the edge list `l` is a walk from `v` whose vertices all lie in `S`. -/
def IsWalkIn (S : Set V) : V → List E → Prop
  | v, [] => v ∈ S
  | v, e :: l => v ∈ S ∧ s e = v ∧ IsWalkIn S (t e) l

variable {s t}

@[simp] theorem walkEnd_nil (v : V) : walkEnd t v [] = v := rfl

@[simp] theorem walkEnd_cons (v : V) (e : E) (l : List E) :
    walkEnd t v (e :: l) = walkEnd t (t e) l := rfl

theorem walkEnd_append (v : V) (l₁ l₂ : List E) :
    walkEnd t v (l₁ ++ l₂) = walkEnd t (walkEnd t v l₁) l₂ := by
  induction l₁ generalizing v with
  | nil => rfl
  | cons e l ih => exact ih (t e)

theorem IsWalkIn.mem {S : Set V} {v : V} {l : List E} (h : IsWalkIn s t S v l) : v ∈ S := by
  cases l with
  | nil => exact h
  | cons e l => exact h.1

theorem isWalkIn_append {S : Set V} (v : V) (l₁ l₂ : List E) :
    IsWalkIn s t S v (l₁ ++ l₂) ↔ IsWalkIn s t S v l₁ ∧ IsWalkIn s t S (walkEnd t v l₁) l₂ := by
  induction l₁ generalizing v with
  | nil => exact ⟨fun h => ⟨h.mem, h⟩, fun h => h.2⟩
  | cons e l ih =>
    change v ∈ S ∧ s e = v ∧ IsWalkIn s t S (t e) (l ++ l₂) ↔
      (v ∈ S ∧ s e = v ∧ IsWalkIn s t S (t e) l) ∧ IsWalkIn s t S (walkEnd t (t e) l) l₂
    rw [ih]
    tauto

/-- A walk in `S` that never visits `w` is a walk in `S \ {w}`. -/
theorem IsWalkIn.erase [DecidableEq V] {S : Finset V} {w u : V} {r : List E}
    (h : IsWalkIn s t (S : Set V) u r) (hw : ∀ j ≤ r.length, walkEnd t u (r.take j) ≠ w) :
    IsWalkIn s t ((S.erase w : Finset V) : Set V) u r := by
  induction r generalizing u with
  | nil => exact Finset.mem_erase.2 ⟨hw 0 (le_refl _), h⟩
  | cons e r ih =>
    refine ⟨Finset.mem_erase.2 ⟨hw 0 (Nat.zero_le _), h.1⟩, h.2.1, ih h.2.2 fun j hj => ?_⟩
    simpa using hw (j + 1) (by simpa using hj)

theorem IsWalkIn.mono {S T : Set V} (hST : S ⊆ T) {v : V} {l : List E}
    (h : IsWalkIn s t S v l) : IsWalkIn s t T v l := by
  induction l generalizing v with
  | nil => exact hST h
  | cons e l ih => exact ⟨hST h.1, h.2.1, ih h.2.2⟩

variable [Fintype E] [DecidableEq E]

/-- The edge lists of length `n`. -/
def listsOfLength (n : ℕ) : Finset (List E) :=
  (Finset.univ : Finset (List.Vector E n)).image List.Vector.toList

theorem mem_listsOfLength {n : ℕ} {l : List E} : l ∈ listsOfLength n ↔ l.length = n := by
  simp only [listsOfLength, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.toList_length, fun h => ⟨⟨l, h⟩, rfl⟩⟩

variable (s t) in
/-- The walks of length `n` from `v` with all vertices in `S`. -/
noncomputable def walks (S : Set V) (v : V) (n : ℕ) : Finset (List E) :=
  open scoped Classical in (listsOfLength n).filter (IsWalkIn s t S v)

theorem mem_walks {S : Set V} {v : V} {n : ℕ} {l : List E} :
    l ∈ walks s t S v n ↔ l.length = n ∧ IsWalkIn s t S v l := by
  simp only [walks, Finset.mem_filter, mem_listsOfLength]

/-- The hypothesis of the counting bound: no vertex has two distinct closed walks of the same
length. -/
def UniqueReturns (s t : E → V) : Prop :=
  ∀ w (l₁ l₂ : List E), IsWalkIn s t Set.univ w l₁ → IsWalkIn s t Set.univ w l₂ →
    walkEnd t w l₁ = w → walkEnd t w l₂ = w → l₁.length = l₂.length → l₁ = l₂

/-- **The counting bound.** If no vertex has two distinct closed walks of the same length, the
walks of length `n` from `v` inside `S` number at most `((n + 1) * (#E + 1)) ^ #S`. -/
theorem card_walks_le [DecidableEq V] (H : UniqueReturns s t) :
    ∀ (k : ℕ) (S : Finset V), S.card = k → ∀ (v : V) (n : ℕ),
      (walks s t (S : Set V) v n).card ≤ ((n + 1) * (Fintype.card E + 1)) ^ S.card := by
  intro k
  induction k with
  | zero =>
    intro S hS v n
    rw [Finset.card_eq_zero.1 hS]
    refine (Finset.card_le_one.2 fun a ha b hb => ?_).trans (by simp)
    exact absurd (mem_walks.1 ha).2.mem (by simp)
  | succ k ih =>
    intro S hS v n
    by_cases hv : v ∉ S
    · rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun l hl =>
        hv (by simpa using (mem_walks.1 hl).2.mem))]
      exact Nat.zero_le _
    push Not at hv
    set B := ((n + 1) * (Fintype.card E + 1)) ^ k with hB
    have hS' : (S.erase v).card = k := by rw [Finset.card_erase_of_mem hv, hS]; rfl
    -- the target of the encoding
    let T : Finset (ℕ × List E) := {(n, [])} ∪ (Finset.range (n + 1)).biUnion fun m =>
      Finset.univ.biUnion fun e =>
        (walks s t ((S.erase v : Finset V) : Set V) (t e) (n - m - 1)).image fun r => (m, e :: r)
    let P : List E → ℕ → Prop := fun l i => walkEnd t v (l.take i) = v
    let φ : List E → ℕ × List E := fun l =>
      (Nat.findGreatest (P l) n, l.drop (Nat.findGreatest (P l) n))
    have hmaps : ∀ l ∈ walks s t (S : Set V) v n, φ l ∈ T := by
      intro l hl
      obtain ⟨hlen, hwalk⟩ := mem_walks.1 hl
      set m := Nat.findGreatest (P l) n with hm
      have hmn : m ≤ n := Nat.findGreatest_le n
      have hPm : P l m := Nat.findGreatest_spec (P := P l) (Nat.zero_le n) (by simp [P])
      have hsplit := isWalkIn_append (s := s) (t := t) (S := (S : Set V)) v (l.take m) (l.drop m)
      rw [List.take_append_drop] at hsplit
      have hdrop := (hsplit.1 hwalk).2
      rw [hPm] at hdrop
      rcases hd : l.drop m with _ | ⟨e, r⟩
      · have : m = n := by
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_nil] at this
          omega
        refine Finset.mem_union_left _ (Finset.mem_singleton.2 ?_)
        change (m, l.drop m) = (n, [])
        rw [hd, this]
      · rw [hd] at hdrop
        have hdl := congrArg List.length hd
        simp only [List.length_drop, List.length_cons] at hdl
        have hrlen : r.length = n - m - 1 := by omega
        have hmlt : m < n := by omega
        have hr : r ∈ walks s t ((S.erase v : Finset V) : Set V) (t e) (n - m - 1) := by
          refine mem_walks.2 ⟨hrlen, IsWalkIn.erase hdrop.2.2 fun j hj => ?_⟩
          have hgt : ¬ P l (m + 1 + j) := Nat.findGreatest_is_greatest
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right _ _)) (by omega)
          intro heq
          apply hgt
          show walkEnd t v (l.take (m + 1 + j)) = v
          rw [Nat.add_assoc, List.take_add, walkEnd_append, hPm, hd]
          simpa [Nat.add_comm 1 j] using heq
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 (by omega),
          Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_image.2 ⟨r, hr, ?_⟩⟩⟩)
        simp [φ, ← hm, hd]
    have hinj : Set.InjOn φ (walks s t (S : Set V) v n : Set (List E)) := by
      intro l₁ h₁ l₂ h₂ he
      obtain ⟨hlen₁, hw₁⟩ := mem_walks.1 h₁
      obtain ⟨hlen₂, hw₂⟩ := mem_walks.1 h₂
      have hm : Nat.findGreatest (P l₁) n = Nat.findGreatest (P l₂) n := congrArg Prod.fst he
      have hd := congrArg Prod.snd he
      simp only [φ] at hd
      set m := Nat.findGreatest (P l₁) n
      have hmn : m ≤ n := Nat.findGreatest_le n
      have hP₁ : P l₁ m := Nat.findGreatest_spec (P := P l₁) (Nat.zero_le n) (by simp [P])
      have hP₂ : P l₂ m := by
        rw [hm]; exact Nat.findGreatest_spec (P := P l₂) (Nat.zero_le n) (by simp [P])
      rw [← hm] at hd
      have ht : l₁.take m = l₂.take m := by
        refine H v _ _ ?_ ?_ hP₁ hP₂ (by simp [hlen₁, hlen₂])
        · rw [← List.take_append_drop m l₁, isWalkIn_append] at hw₁
          exact hw₁.1.mono (Set.subset_univ _)
        · rw [← List.take_append_drop m l₂, isWalkIn_append] at hw₂
          exact hw₂.1.mono (Set.subset_univ _)
      rw [← List.take_append_drop m l₁, ← List.take_append_drop m l₂, ht, hd]
    have hBmono : ∀ m ≤ n, ((n - m - 1 + 1) * (Fintype.card E + 1)) ^ k ≤ B := fun m _ =>
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
    have hT : T.card ≤ 1 + (n + 1) * (Fintype.card E * B) := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add (by simp) ?_)
      refine (Finset.card_biUnion_le_card_mul _ _ (Fintype.card E * B) fun m hm => ?_).trans
        (by simp)
      refine (Finset.card_biUnion_le_card_mul _ _ B fun e _ => ?_).trans (by simp)
      refine (Finset.card_image_le).trans ?_
      exact (ih _ hS' _ _).trans (hS' ▸ hBmono m (by simpa [Nat.lt_succ_iff] using hm))
    calc (walks s t (S : Set V) v n).card ≤ T.card := Finset.card_le_card_of_injOn φ hmaps hinj
      _ ≤ 1 + (n + 1) * (Fintype.card E * B) := hT
      _ ≤ ((n + 1) * (Fintype.card E + 1)) ^ S.card := by
        rw [hS, pow_succ, ← hB]
        have : 1 ≤ B := Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
        nlinarith

/-- **Equal-length returns.** In a finite multigraph, if the walks of some length `n` from `v`
number more than `((n + 1) * (#E + 1)) ^ #V`, then some vertex has two distinct closed walks of the
same positive length. -/
theorem exists_ne_closed_walks_of_lt_card_walks [Fintype V] [DecidableEq V] {v : V} {n : ℕ}
    (h : ((n + 1) * (Fintype.card E + 1)) ^ Fintype.card V < (walks s t Set.univ v n).card) :
    ∃ (w : V) (l₁ l₂ : List E), IsWalkIn s t Set.univ w l₁ ∧ IsWalkIn s t Set.univ w l₂ ∧
      walkEnd t w l₁ = w ∧ walkEnd t w l₂ = w ∧ l₁.length = l₂.length ∧ 0 < l₁.length ∧
      l₁ ≠ l₂ := by
  by_contra hcon
  have H : UniqueReturns s t := by
    intro w l₁ l₂ h₁ h₂ e₁ e₂ hl
    by_contra hne
    refine hcon ⟨w, l₁, l₂, h₁, h₂, e₁, e₂, hl, Nat.pos_of_ne_zero fun h0 => hne ?_, hne⟩
    rw [List.eq_nil_of_length_eq_zero h0, List.eq_nil_of_length_eq_zero (l := l₂) (hl ▸ h0)]
  have := card_walks_le H _ Finset.univ rfl v n
  simp only [Finset.coe_univ, Finset.card_univ] at this
  omega

open Filter Topology in
/-- **Equal-length returns under exponential growth.** If the walks of length `n` from `v` number
at least `c * r ^ n` with `c > 0` and `r > 1`, then some vertex has two distinct closed walks of
the same positive length. -/
theorem exists_ne_closed_walks_of_exp_growth [Fintype V] [DecidableEq V] {v : V} {r c : ℝ}
    (hr : 1 < r) (hc : 0 < c) (h : ∀ n, c * r ^ n ≤ (walks s t Set.univ v n).card) :
    ∃ (w : V) (l₁ l₂ : List E), IsWalkIn s t Set.univ w l₁ ∧ IsWalkIn s t Set.univ w l₂ ∧
      walkEnd t w l₁ = w ∧ walkEnd t w l₂ = w ∧ l₁.length = l₂.length ∧ 0 < l₁.length ∧
      l₁ ≠ l₂ := by
  set K := Fintype.card V
  set D : ℝ := ((Fintype.card E : ℝ) + 1) ^ K with hD
  have hD0 : 0 < D := by positivity
  have hr0 : 0 < r := by linarith
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ K / r ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt K hr).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ :=
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < c / (r * D) by positivity))).exists
  refine exists_ne_closed_walks_of_lt_card_walks (v := v) (n := n) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  have h2 : (((n : ℝ) + 1) ^ K * D) * r < (c * r ^ n) * r := by
    push_cast at hn
    rw [pow_succ] at hn
    linarith
  have key : ((((n + 1) * (Fintype.card E + 1)) ^ K : ℕ) : ℝ) < c * r ^ n := by
    push_cast
    rw [mul_pow]
    exact lt_of_mul_lt_mul_right h2 hr0.le
  exact_mod_cast key.trans_le (h n)

end EdgeWalk
