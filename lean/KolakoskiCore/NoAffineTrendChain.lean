/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.NoAffineTrendWindows
import KolakoskiCore.FCThmB
import Foundations

/-!
# no-affine-trend, Steps 4–6 on `K`: propagation of windows and the choice argument

Under `OnePhase L`, agreement of the windows on `[x, x+m)` and `[x', x'+m)` propagates to the
windows on `[P x, P (x+m))` and `[P x', P (x'+m))` (`agw_P`), and so to every iterate
(`agw_iter`). This is Step 4 used `n` times: `τⁿ` of a word of windows depends only on the word.
-/

namespace Kol.NAT

open List Kol Finset

/-- The windows at `x + j` and `x' + j` agree for `j < m`. -/
def Agw (L x x' m : ℕ) : Prop := ∀ j < m, win L (x + j) = win L (x' + j)

lemma gap_le {x y : ℕ} (h : x ≤ y) : y - x ≤ P y - P x := by
  have e := P_sub_seg h
  have := length_le_valsum (seg x y)
  rw [length_seg] at this; omega

lemma P_one : P 1 = 1 := by rw [P_succ, P_zero]; rfl

lemma P_strict {x y : ℕ} (h : x < y) : P x < P y := by
  have := gap_le h.le; have := P_mono h.le; omega

/-- **Propagation.** Equal windows on `[x, x+m)` and `[x', x'+m)` have equal expansions: the
windows on `[P x, P (x+m))` and `[P x', P (x'+m))` agree, and the two images have equal length. -/
theorem agw_P {L : ℕ} (hL : 0 < L) (h3 : OnePhase L) {x x' m : ℕ} (h : Agw L x x' m) :
    P (x + m) - P x = P (x' + m) - P x' ∧ Agw L (P x) (P x') (P (x + m) - P x) := by
  induction m with
  | zero => simp [Agw]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih fun j hj => h j (by omega)
    have hw : win L (x + m) = win L (x' + m) := h m (by omega)
    have hk : k (x + m) = k (x' + m) := by
      have h1 := head_win hL (x + m); rw [hw, head_win hL (x' + m)] at h1
      exact (Option.some.inj h1).symm
    have hc := children_eq hL h3 hw
    have m1 := P_mono (show x ≤ x + m by omega)
    have m2 := P_mono (show x' ≤ x' + m by omega)
    rw [← add_assoc, ← add_assoc, P_succ, P_succ, hk]
    refine ⟨by omega, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (P (x + m) - P x) with hj' | hj'
    · exact ih2 j hj'
    · set i := j - (P (x + m) - P x) with hi
      have hi' : i < val (k (x' + m)) := by omega
      have e1 : P x + j = P (x + m) + i := by omega
      have e2 : P x' + j = P (x' + m) + i := by omega
      rw [e1, e2]
      have := congrArg (fun l => l[i]?) hc
      simp only [children, getElem?_map, getElem?_range, hk, hi', Option.map_some,
        Option.some.injEq] at this
      exact this

/-- `Pⁿ` as an iterate. -/
abbrev Pn (n : ℕ) : ℕ → ℕ := P^[n]

lemma Pn_succ (n x : ℕ) : Pn (n + 1) x = P (Pn n x) := Function.iterate_succ_apply' P n x

lemma Pn_succ' (n x : ℕ) : Pn (n + 1) x = Pn n (P x) := Function.iterate_succ_apply P n x

lemma Pn_add (m n x : ℕ) : Pn (m + n) x = Pn m (Pn n x) := Function.iterate_add_apply P m n x

lemma Pn_mono (n : ℕ) : Monotone (Pn n) := P_iter_mono n

lemma Pn_one (n : ℕ) : Pn n 1 = 1 := Function.iterate_fixed P_one n

lemma gap_le_iter (n : ℕ) {x y : ℕ} (h : x ≤ y) : y - x ≤ Pn n y - Pn n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Pn_succ, Pn_succ]
    have := gap_le (Pn_mono n h); omega

lemma Pn_strict (n : ℕ) {x y : ℕ} (h : x < y) : Pn n x < Pn n y := by
  have := gap_le_iter n h.le; have := Pn_mono n h.le; omega

/-- **Propagation, iterated.** -/
theorem agw_iter {L : ℕ} (hL : 0 < L) (h3 : OnePhase L) (n : ℕ) {x x' m : ℕ}
    (h : Agw L x x' m) :
    Pn n (x + m) - Pn n x = Pn n (x' + m) - Pn n x' ∧
      Agw L (Pn n x) (Pn n x') (Pn n (x + m) - Pn n x) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have a := agw_P hL h3 ih2
    have m1 := Pn_mono n (show x ≤ x + m by omega)
    have m2 := Pn_mono n (show x' ≤ x' + m by omega)
    rw [show Pn n x + (Pn n (x + m) - Pn n x) = Pn n (x + m) by omega,
      show Pn n x' + (Pn n (x + m) - Pn n x) = Pn n (x' + m) by omega] at a
    rw [Pn_succ, Pn_succ, Pn_succ, Pn_succ]
    exact a

/-! ### Step 5: the window graph and its walks -/

section Graph

variable (L : ℕ)

/-- Windows as vertices: length-`L` words. -/
abbrev Vx := List.Vector Bool L

/-- The window at `a` as a vertex. -/
def winV (a : ℕ) : Vx L := ⟨win L a, by simp [win, length_seg]⟩

open Classical in
/-- The number of children of a vertex (`0` if the word does not occur in `K`). -/
noncomputable def nch (w : Vx L) : ℕ := if h : ∃ a, winV L a = w then val (k h.choose) else 0

open Classical in
/-- The `i`-th child of a vertex. -/
noncomputable def chV (w : Vx L) (i : ℕ) : Vx L :=
  if h : ∃ a, winV L a = w then winV L (P h.choose + i) else w

/-- Edges: a vertex and the index of one of its children. -/
def Ed := {p : Vx L × Fin 2 // p.2.val < nch L p.1}

noncomputable instance : Fintype (Ed L) := by classical exact Subtype.fintype _

noncomputable instance : DecidableEq (Ed L) := Classical.decEq _

/-- Source and target of an edge. -/
def src (e : Ed L) : Vx L := e.1.1
noncomputable def tgt (e : Ed L) : Vx L := chV L e.1.1 e.1.2

/-- The position reached by following the child indices of `l` from the cut `a`. -/
def pos : ℕ → List (Ed L) → ℕ
  | a, [] => a
  | a, e :: l => pos (P a + e.1.2.val) l

variable {L}

lemma winV_inj {a a' : ℕ} : winV L a = winV L a' ↔ win L a = win L a' :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

lemma k_eq_of_win {L : ℕ} (hL : 0 < L) {a a' : ℕ} (hw : win L a = win L a') : k a = k a' := by
  have h1 := head_win hL a; rw [hw, head_win hL a'] at h1; exact (Option.some.inj h1).symm

lemma nch_win (hL : 0 < L) (a : ℕ) : nch L (winV L a) = val (k a) := by
  have h : ∃ a', winV L a' = winV L a := ⟨a, rfl⟩
  simp only [nch, h, ↓reduceDIte]
  rw [k_eq_of_win hL (winV_inj.1 h.choose_spec)]

lemma chV_win (hL : 0 < L) (h3 : OnePhase L) (a i : ℕ) (hi : i < val (k a)) :
    chV L (winV L a) i = winV L (P a + i) := by
  have h : ∃ a', winV L a' = winV L a := ⟨a, rfl⟩
  simp only [chV, h, ↓reduceDIte]
  have hw := winV_inj.1 h.choose_spec
  have := (agw_P hL h3 (x := h.choose) (x' := a) (m := 1) (fun j hj => by
    rw [show j = 0 by omega]; simpa using hw)).2 i
  rw [winV_inj]
  apply this
  rw [P_succ, k_eq_of_win hL hw]; omega

/-- **Walks are positions.** A walk of length `n` from the window at `a` ends at the window at
`pos a l`, which lies in `[Pⁿ a, Pⁿ (a+1))`. -/
theorem walk_pos (hL : 0 < L) (h3 : OnePhase L) (l : List (Ed L)) (a : ℕ)
    (hw : EdgeWalk.IsWalkIn (src L) (tgt L) Set.univ (winV L a) l) :
    EdgeWalk.walkEnd (tgt L) (winV L a) l = winV L (pos L a l) ∧
      Pn l.length a ≤ pos L a l ∧ pos L a l < Pn l.length (a + 1) := by
  induction l generalizing a with
  | nil => simp [pos]
  | cons e l ih =>
    obtain ⟨-, hs, hw'⟩ := hw
    have hi : e.1.2.val < val (k a) := by
      have := e.2; rw [show e.1.1 = winV L a from hs, nch_win hL] at this; exact this
    have ht : tgt L e = winV L (P a + e.1.2.val) := by
      rw [tgt, show e.1.1 = winV L a from hs, chV_win hL h3 a _ hi]
    rw [ht] at hw'
    obtain ⟨i1, i2, i3⟩ := ih (P a + e.1.2.val) hw'
    have hP := P_succ a
    refine ⟨by rw [EdgeWalk.walkEnd_cons, ht, i1]; rfl, ?_, ?_⟩
    · rw [List.length_cons, Pn_succ']
      exact le_trans (Pn_mono _ (Nat.le_add_right _ _)) i2
    · rw [List.length_cons, Pn_succ']
      exact lt_of_lt_of_le i3 (Pn_mono _ (by omega))

/-- **Distinct walks of equal length end at distinct positions.** -/
theorem pos_inj (hL : 0 < L) (h3 : OnePhase L) (l₁ : List (Ed L)) :
    ∀ (a : ℕ) (l₂ : List (Ed L)),
      EdgeWalk.IsWalkIn (src L) (tgt L) Set.univ (winV L a) l₁ →
      EdgeWalk.IsWalkIn (src L) (tgt L) Set.univ (winV L a) l₂ →
      l₁.length = l₂.length → pos L a l₁ = pos L a l₂ → l₁ = l₂ := by
  induction l₁ with
  | nil => intro a l₂ _ _ hl _; exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons e₁ l₁ ih =>
    intro a l₂ h₁ h₂ hl hp
    obtain ⟨e₂, l₂, rfl⟩ : ∃ e₂ l₂', l₂ = e₂ :: l₂' := by
      cases l₂ with
      | nil => simp at hl
      | cons e₂ l₂' => exact ⟨e₂, l₂', rfl⟩
    obtain ⟨-, hs₁, hw₁⟩ := h₁
    obtain ⟨-, hs₂, hw₂⟩ := h₂
    have hi₁ : e₁.1.2.val < val (k a) := by
      have := e₁.2; rw [show e₁.1.1 = winV L a from hs₁, nch_win hL] at this; exact this
    have hi₂ : e₂.1.2.val < val (k a) := by
      have := e₂.2; rw [show e₂.1.1 = winV L a from hs₂, nch_win hL] at this; exact this
    have ht₁ : tgt L e₁ = winV L (P a + e₁.1.2.val) := by
      rw [tgt, show e₁.1.1 = winV L a from hs₁, chV_win hL h3 a _ hi₁]
    have ht₂ : tgt L e₂ = winV L (P a + e₂.1.2.val) := by
      rw [tgt, show e₂.1.1 = winV L a from hs₂, chV_win hL h3 a _ hi₂]
    rw [ht₁] at hw₁; rw [ht₂] at hw₂
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have r₁ := walk_pos hL h3 l₁ _ hw₁
    have r₂ := walk_pos hL h3 l₂ _ hw₂
    simp only [pos] at hp
    have hi : e₁.1.2.val = e₂.1.2.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := Pn_mono l₁.length (show P a + e₁.1.2.val + 1 ≤ P a + e₂.1.2.val by omega)
        rw [hl] at r₁ this; omega
      · have := Pn_mono l₁.length (show P a + e₂.1.2.val + 1 ≤ P a + e₁.1.2.val by omega)
        rw [hl] at r₁ this; omega
    have he : e₁ = e₂ := by
      apply Subtype.ext; apply Prod.ext
      · exact hs₁.trans hs₂.symm
      · exact Fin.ext hi
    subst he
    rw [ih _ l₂ hw₁ hw₂ hl hp]

/-- **Every position is reached.** -/
theorem exists_walk (hL : 0 < L) (h3 : OnePhase L) (n : ℕ) :
    ∀ a c, Pn n a ≤ c → c < Pn n (a + 1) →
      ∃ l : List (Ed L), EdgeWalk.IsWalkIn (src L) (tgt L) Set.univ (winV L a) l ∧
        l.length = n ∧ pos L a l = c := by
  induction n with
  | zero =>
    intro a c h1 h2
    simp only [Function.iterate_zero, id_eq, Pn] at h1 h2
    exact ⟨[], Set.mem_univ _, rfl, by simp only [pos]; omega⟩
  | succ n ih =>
    intro a c h1 h2
    rw [Pn_succ'] at h1 h2
    have hP := P_succ a
    have hv : 1 ≤ val (k a) := val_pos _
    have hv2 : val (k a) ≤ 2 := by cases k a <;> simp [val]
    obtain ⟨i, hi, c1, c2⟩ : ∃ i, i < val (k a) ∧ Pn n (P a + i) ≤ c ∧ c < Pn n (P a + i + 1) := by
      by_cases hc : c < Pn n (P a + 1)
      · exact ⟨0, by omega, by simpa using h1, by simpa using hc⟩
      · have : val (k a) = 2 := by
          by_contra h
          have : val (k a) = 1 := by omega
          rw [hP, this] at h2; exact hc h2
        exact ⟨1, by omega, by omega, by rw [show P a + 1 + 1 = P (a + 1) by omega]; exact h2⟩
    have hne : (⟨i, by omega⟩ : Fin 2).val < nch L (winV L a) := by
      rw [nch_win hL]; exact hi
    let e : Ed L := ⟨(winV L a, ⟨i, by omega⟩), hne⟩
    have ht : tgt L e = winV L (P a + i) := chV_win hL h3 a i hi
    obtain ⟨l, hw, hl, hp⟩ := ih (P a + i) c c1 c2
    refine ⟨e :: l, ⟨Set.mem_univ _, rfl, ?_⟩, by simp [hl], by simp [pos, e, hp]⟩
    rw [ht]; exact hw

/-- The walks of length `n` from the window at `a` number at least `Pⁿ (a+1) − Pⁿ a`. -/
theorem card_walks_ge (hL : 0 < L) (h3 : OnePhase L) (n a : ℕ) :
    Pn n (a + 1) - Pn n a ≤ (EdgeWalk.walks (src L) (tgt L) Set.univ (winV L a) n).card := by
  classical
  have hsub : Finset.Ico (Pn n a) (Pn n (a + 1)) ⊆
      (EdgeWalk.walks (src L) (tgt L) Set.univ (winV L a) n).image (pos L a) := by
    intro c hc
    rw [Finset.mem_Ico] at hc
    obtain ⟨l, hw, hl, hp⟩ := exists_walk hL h3 n a c hc.1 hc.2
    exact Finset.mem_image.2 ⟨l, EdgeWalk.mem_walks.2 ⟨hl, hw⟩, hp⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa using this

end Graph

/-! ### Step 5: exponential growth and two returns of equal length -/

lemma P_two : P 2 = 3 := by decide
lemma P_three : P 3 = 5 := by decide

lemma two_le_Pn (n : ℕ) : 2 ≤ Pn n 2 := le_P_iter n 2

lemma g_succ (n : ℕ) : (Pn n 2 - 1) + (Pn n 2 - 1) / 3 ≤ Pn (n + 1) 2 - 1 := by
  have h := Kol.FC.run_grow 1 (Pn n 2 - 1)
  have := two_le_Pn n
  rw [show 1 + (Pn n 2 - 1) = Pn n 2 by omega, P_one] at h
  rw [Pn_succ]; omega

lemma g_two : Pn 2 2 - 1 = 4 := by
  show P (P 2) - 1 = 4
  rw [P_two, P_three]

lemma g_ge (n : ℕ) (hn : 2 ≤ n) : 4 ≤ Pn n 2 - 1 := by
  induction n, hn using Nat.le_induction with
  | base => rw [g_two]
  | succ n _ ih => have := g_succ n; omega

lemma g_growth (n : ℕ) : 10 ^ n ≤ 2 * 9 ^ n * (Pn n 2 - 1) := by
  induction n with
  | zero => have := two_le_Pn 0; simp only [pow_zero]; omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · show 10 ≤ 2 * 9 * (P 2 - 1); rw [P_two]; norm_num
      · rw [g_two]; norm_num
    · have h4 := g_ge n h
      have hs := g_succ n
      have : 10 * (Pn n 2 - 1) ≤ 9 * (Pn (n + 1) 2 - 1) := by omega
      calc 10 ^ (n + 1) = 10 * 10 ^ n := by ring
        _ ≤ 10 * (2 * 9 ^ n * (Pn n 2 - 1)) := Nat.mul_le_mul_left _ ih
        _ = 2 * 9 ^ n * (10 * (Pn n 2 - 1)) := by ring
        _ ≤ 2 * 9 ^ n * (9 * (Pn (n + 1) 2 - 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * 9 ^ (n + 1) * (Pn (n + 1) 2 - 1) := by ring

lemma g_growth_real (n : ℕ) : (1 / 2 : ℝ) * (10 / 9) ^ n ≤ ((Pn n 2 - 1 : ℕ) : ℝ) := by
  have h := g_growth n
  have h9 : (0 : ℝ) < 9 ^ n := by positivity
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have : ((10 ^ n : ℕ) : ℝ) ≤ ((2 * 9 ^ n * (Pn n 2 - 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- **Step 5 on `K`.** Some window `w = win a` has two distinct occurrences `c₁ < c₂` in
`[Pʰ a, Pʰ (a+1))` for some `h > 0`: two returns of `w` to itself of the same length `h`. -/
theorem two_returns {L : ℕ} (hL : 0 < L) (h3 : OnePhase L) :
    ∃ a h c₁ c₂ : ℕ, 0 < h ∧ c₁ < c₂ ∧ Pn h a ≤ c₁ ∧ c₂ < Pn h (a + 1) ∧
      win L c₁ = win L a ∧ win L c₂ = win L a := by
  classical
  obtain ⟨w, l₁, l₂, h₁, h₂, e₁, e₂, hl, hpos, hne⟩ :=
    EdgeWalk.exists_ne_closed_walks_of_exp_growth (s := src L) (t := tgt L) (v := winV L 1)
      (r := 10 / 9) (c := 1 / 2) (by norm_num) (by norm_num) (fun n => by
        have := card_walks_ge hL h3 n 1
        rw [Pn_one] at this
        exact (g_growth_real n).trans (by exact_mod_cast this))
  obtain ⟨a, rfl⟩ : ∃ a, winV L a = w := by
    obtain ⟨e, l, rfl⟩ : ∃ e l, l₁ = e :: l := by
      cases l₁ with
      | nil => simp at hpos
      | cons e l => exact ⟨e, l, rfl⟩
    have hn := e.2
    rw [show e.1.1 = w from h₁.2.1] at hn
    by_contra hc
    simp only [nch, hc, ↓reduceDIte] at hn
    omega
  obtain ⟨p₁, b₁, c₁⟩ := walk_pos hL h3 l₁ a h₁
  obtain ⟨p₂, b₂, c₂⟩ := walk_pos hL h3 l₂ a h₂
  rw [e₁, eq_comm, winV_inj] at p₁
  rw [e₂, eq_comm, winV_inj] at p₂
  rw [hl] at b₁ c₁
  have hpne : pos L a l₁ ≠ pos L a l₂ := fun h => hne (pos_inj hL h3 l₁ a l₂ h₁ h₂ hl h)
  rcases Nat.lt_or_gt_of_ne hpne with h | h
  · exact ⟨a, l₂.length, _, _, hl ▸ hpos, h, b₁, c₂, p₁, p₂⟩
  · exact ⟨a, l₂.length, _, _, hl ▸ hpos, h, b₂, c₁, p₂, p₁⟩

end Kol.NAT
