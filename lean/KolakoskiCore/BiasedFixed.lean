import KolakoskiCore.PackingRatio
import KolakoskiCore.DensityBound

/-!
# Published note `measures/biased-fixed-laws`: Lemma 1.1 and the three-edge lemma

The note *Regular biased fixed laws of the run-length derivative* works in the tree of types
`t = (a, x)` (the same tree as `returns/packing-ratio`: children `(v, y)` and, for a double,
`(v, g_v y)`). An *edge* `(a, x)` runs from column `x` to `g_a x`; a walk is a list of edges each
starting where the previous one ends, which is `Kol.Pack.typesOf w x` for its letter word `w`.

* **Lemma 1.1** (expansion of a walk is the walk of the alternating run expansion) is
  `Kol.Pack.tau_typesOf`, and its iterate `Kol.Pack.tau_iter_typesOf`.
* **Lemma 2** (three edges), both ends, for every `n` and with all marks (typed edges):
  `lemma2` (common start, stripping from the left) and `lemma2_mirror` (common target, stripping
  from the right). The word forms are `three_edge_word` and `three_edge_word_mirror`.

The note's finite check (`three_edge_check.py`, `2^11` columns and 9 levels) is superseded by the
proof for all columns and all `n`.
-/

namespace Kol.BF

open Kol Kol.Pack List

/-- The induction hypothesis of the three-edge lemma: the long side `v` starts with `a`, or `a` is
the letter 1, or the long side's second and third letters are not both 1. -/
def H (a : Bool) (v : List Bool) : Prop :=
  ∃ h r, v = h :: r ∧ (h = a ∨ a = false ∨ ∃ x y r', r = x :: y :: r' ∧ (x = true ∨ y = true))

lemma Wf_prefix (u w ts : List Bool) : Wf u ts <+: Wf (u ++ w) ts := by
  rw [Wf_append]; exact prefix_append _ _

lemma Wf_ne_nil : ∀ (ts u : List Bool), u ≠ [] → Wf u ts ≠ []
  | [], _, h => h
  | t :: ts, u, h => by
    apply Wf_ne_nil ts
    obtain ⟨x, u', rfl⟩ := exists_cons_of_ne_nil h
    cases x <;> simp [E, val]

lemma dl_prefix {l m : List Bool} (h : l <+: m) : l.dropLast <+: m :=
  (List.dropLast_prefix l).trans h

lemma length_Bf' : ∀ (w ts : List Bool), (Bf w ts).length = ts.length
  | _, [] => rfl
  | w, t :: ts => by simp [Bf, length_Bf' (E t w) ts]

/-- The word form of the three-edge lemma. -/
theorem three_edge_word (ts : List Bool) (a : Bool) (v : List Bool) (hv : H a v) :
    (Wf [a] ts).dropLast <+: Wf v ts := by
  match ts, hv with
  | [], _ => simp [Wf]
  | t :: ts, hv =>
    obtain ⟨h, r, rfl, hH⟩ := hv
    by_cases hha : h = a
    · subst hha
      exact dl_prefix (Wf_prefix [h] r (t :: ts))
    cases a
    · have hh : h = true := by simpa using hha
      subst hh
      apply dl_prefix
      show Wf (E t [false]) ts <+: Wf (E t (true :: r)) ts
      have : E t (true :: r) = E t [false] ++ (t :: E (!t) r) := by simp [E, val]
      rw [this]; exact Wf_prefix _ _ _
    have hh : h = false := by simpa using hha
    subst hh
    rcases hH with hH | ha | ⟨x, y, r', rfl, hxy⟩
    · exact absurd hH hha
    · exact absurd ha (by simp)
    show (Wf (E t [true]) ts).dropLast <+: Wf (E t (false :: x :: y :: r')) ts
    have e1 : E t [true] = [t] ++ [t] := by simp [E, val]
    have e2 : E t (false :: x :: y :: r') = [t] ++ E (!t) (x :: y :: r') := by simp [E, val]
    rw [e1, e2, Wf_append, Wf_append, dropLast_append_of_ne_nil (Wf_ne_nil _ _ (by simp))]
    apply prefix_append_right_inj _ |>.mpr
    apply three_edge_word (Bf [t] ts) t
    refine ⟨!t, (E (!t) (x :: y :: r')).tail, ?_, ?_⟩
    · cases x <;> simp [E, val]
    · cases t
      · exact Or.inr (Or.inl rfl)
      · right; right
        cases x <;> cases y <;> simp_all [E, val]
termination_by ts.length
decreasing_by simp [length_Bf']

/-- The three-letter hypothesis of Lemma 2 gives the induction hypothesis, for any letter `a`. -/
lemma H_of_three (a p q r : Bool) (hne : ¬(p = q ∧ q = r)) : H a [p, q, r] := by
  refine ⟨p, [q, r], rfl, ?_⟩
  cases a <;> cases p <;> cases q <;> cases r <;> simp_all

/-- **Mirror word form.** If the edge `a` (phases `ts'`) and the walk `v` (phases `ts`) end at the same
column, `Bf [a] ts' = Bf v ts`, then the expansion of `a` minus its first letter is a suffix of the
expansion of `v`. -/
theorem three_edge_word_mirror (ts ts' : List Bool) (a p q r : Bool) (hne : ¬(p = q ∧ q = r))
    (hend : Bf [a] ts' = Bf [p, q, r] ts) : (Wf [a] ts').tail <:+ Wf [p, q, r] ts := by
  have h := three_edge_word (J (Bf [p, q, r] ts)) a [r, q, p]
    (H_of_three a r q p (by tauto))
  have e1 : Wf [r, q, p] (J (Bf [p, q, r] ts)) = (Wf [p, q, r] ts).reverse :=
    Wf_reverse [p, q, r] ts
  have e2 : Wf [a] (J (Bf [p, q, r] ts)) = (Wf [a] ts').reverse := by
    rw [← hend]; exact Wf_reverse [a] ts'
  have hr : ∀ l : List Bool, l.reverse.dropLast = l.tail.reverse := by
    intro l; cases l <;> simp
  rw [e1, e2, hr] at h
  exact reverse_prefix.mp h

/-! ### Typed forms -/

lemma typesOf_prefix {u w : List Bool} (h : u <+: w) (c : List Bool) :
    typesOf u c <+: typesOf w c := by
  obtain ⟨z, rfl⟩ := h
  rw [typesOf_append]; exact prefix_append _ _

lemma typesOf_dropLast (u c : List Bool) : typesOf u.dropLast c = (typesOf u c).dropLast := by
  rcases eq_nil_or_concat u with rfl | ⟨L, b, rfl⟩
  · rfl
  · rw [concat_eq_append, dropLast_concat, typesOf_append]
    simp [typesOf]

lemma typesOf_suffix {u w c₁ c₂ : List Bool} (h : u <:+ w) (he : Bf u c₁ = Bf w c₂) :
    typesOf u c₁ <:+ typesOf w c₂ := by
  obtain ⟨A, rfl⟩ := h
  rw [Bf_append] at he
  have : c₁ = Bf A c₂ := by rw [← Binvf_Bf u c₁, he, Binvf_Bf]
  rw [typesOf_append, this]; exact suffix_append _ _

lemma Bf_Wf_drop : ∀ (n : ℕ) (w ts : List Bool), Bf (Wf w (ts.take n)) (ts.drop n) = (Bf w ts).drop n
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | n + 1, w, t :: ts => Bf_Wf_drop n (E t w) ts

/-- **Lemma 2 (three edges), typed.** Let `t = (a, x)` be an edge and `W` a walk of three edges
`p, q, r` (not all equal) starting at the same column `x`. Then for every `n`, all but the last
typed edge of `τⁿ(t)` occur, in order, at the beginning of `τⁿ(W)`. -/
theorem lemma2 (n : ℕ) (a p q r : Bool) (hne : ¬(p = q ∧ q = r)) (x : List Bool)
    (hx : n ≤ x.length) :
    (tau^[n] [(a, x)]).dropLast <+: tau^[n] (typesOf [p, q, r] x) := by
  rw [show [(a, x)] = typesOf [a] x from rfl, tau_iter_typesOf n _ _ hx, tau_iter_typesOf n _ _ hx,
    ← typesOf_dropLast]
  exact typesOf_prefix (three_edge_word _ a _ (H_of_three a p q r hne)) _

/-- **Lemma 2, mirror.** Let `t = (a, y)` be an edge and `W` a walk of three edges `p, q, r` (not
all equal) from column `x`, ending at the same column as `t` (`g_a y` = the target of `W`). Then
for every `n`, all but the first typed edge of `τⁿ(t)` occur, in order, at the end of `τⁿ(W)`. -/
theorem lemma2_mirror (n : ℕ) (a p q r : Bool) (hne : ¬(p = q ∧ q = r)) (x y : List Bool)
    (hy : n ≤ y.length) (hx : n ≤ x.length) (hend : g a y = Bf [p, q, r] x) :
    (tau^[n] [(a, y)]).tail <:+ tau^[n] (typesOf [p, q, r] x) := by
  rw [show [(a, y)] = typesOf [a] y from rfl, tau_iter_typesOf n _ _ hy, tau_iter_typesOf n _ _ hx]
  have hw := three_edge_word_mirror (x.take n) (y.take n) a p q r hne
    (by rw [Kol.DB.Bf_take, Kol.DB.Bf_take]; exact congrArg (·.take n) hend)
  obtain ⟨h, rest, hh⟩ : ∃ h rest, Wf [a] (y.take n) = h :: rest :=
    exists_cons_of_ne_nil (Wf_ne_nil _ _ (by simp))
  rw [hh] at hw ⊢
  simp only [typesOf, tail_cons]
  apply typesOf_suffix hw
  simp only [tail_cons]
  rw [Bf_Wf_drop n [p, q, r] x, ← hend, show g a y = Bf [a] y from rfl, ← Bf_Wf_drop n [a] y, hh,
    ← singleton_append, Bf_append]
  rfl

/-- The hypotheses are needed: for the edge `2` against the constant walk `111`, the conclusion
fails after 5 expansions (phases `10000`), and against the two-edge walk `11` after 3 (phases
`100`). -/
theorem three_edge_needs_hyp :
    ¬ (Wf [true] [true, false, false, false, false]).dropLast <+:
        Wf [false, false, false] [true, false, false, false, false] ∧
    ¬ (Wf [true] [true, false, false]).dropLast <+: Wf [false, false] [true, false, false] := by
  decide

end Kol.BF
