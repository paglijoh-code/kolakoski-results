import KolakoskiCore.MarkedRep

/-!
# Marked repetitions, Theorem 5 (growing margins), for `K`

The setting is that of `thm4`. `U = K[u, u+h)` and `V = K[v, v+h)` are distinct parallel marked
words with `h ≥ 10`. A marked match `F = K[x, x+f) = K[y, y+f)` lies in `EᵈU = K[Pᵈu, Pᵈ(u+h))`
and in `EᵈV`. For `d ≥ 6` the larger of the two margins of `F` in `EᵈU` is at least
`5 + (4/3)^(d−6)` (`thm5`). `thm5_swap` is the same for `V`.

The proof follows the note.
* `cert61`: Lemma 6.1 (i)–(iv) for words of length `≤ 3`, as a parity certificate of depth 4.
  It gives `parallel3`.
* `reach_cert`: a margin of length 4 or 5, or of length 3 with two 2s, reaches length 6 within
  6 levels along every colour path. This is the case list of the proof of Theorem 5.
* (7): `a' − 5 ≥ (4/3)(a − 5)` for a margin followed up one level (`grow7`).
* The match dies at a level `j ≥ 1`: then `|EʲU| − 2 ≥ 8(4/3)ʲ` (`len_iter`).
-/

namespace Kol
namespace MR

open List Kol.RO Kol.FC

/-! ### Finite certificates -/

/-- **Lemma 6.1, lengths `≤ 3`.** Two words without a triple, of lengths `≤ 3`, expanded with the
same colours: either they are equal, or both have length 3 and two 2s, or some `|Eⁱ|`, `i ≤ 4`,
has different parities. -/
theorem cert61 : (List.range 4).all (fun la => (List.range 4).all (fun lb =>
    (allW la).all (fun A => (allW lb).all (fun B =>
      !(noTriple A && noTriple B) || A == B ||
      (la == 3 && lb == 3 && decide (2 ≤ A.count true) && decide (2 ≤ B.count true)) ||
      (allW 4).all (fun cs => (List.range 5).any (fun i =>
        (Wf A (cs.take i)).length % 2 != (Wf B (cs.take i)).length % 2)))))) = true := by
  decide +kernel

/-- Margin growth on the left: one level up, the margin becomes the expansion, less at most
its last letter. `reachL n w`: along every path, length `≥ 6` is reached within `n` levels. -/
def reachL : ℕ → List Bool → Bool
  | 0, w => decide (6 ≤ w.length)
  | n + 1, w => decide (6 ≤ w.length) || [false, true].all (fun c => [0, 1].all (fun t =>
      reachL n ((E c w).take ((E c w).length - t))))

/-- The same on the right, where the first letter may be lost. -/
def reachR : ℕ → List Bool → Bool
  | 0, w => decide (6 ≤ w.length)
  | n + 1, w => decide (6 ≤ w.length) || [false, true].all (fun c => [0, 1].all (fun t =>
      reachR n ((E c w).drop t)))

/-- **The case list of Theorem 5.** Margins of length 4 or 5, or of length 3 with two 2s,
reach length 6 within 6 levels. -/
theorem reach_cert : (List.range 3).all (fun i => (allW (i + 3)).all (fun w =>
    !noTriple w || !(decide (4 ≤ i + 3) || decide (2 ≤ w.count true)) ||
      (reachL 6 w && reachR 6 w))) = true := by
  decide +kernel

lemma reachL_of_le {w : List Bool} (h : 6 ≤ w.length) : ∀ n, reachL n w = true
  | 0 => by simp [reachL, h]
  | n + 1 => by simp [reachL, h]

lemma reachR_of_le {w : List Bool} (h : 6 ≤ w.length) : ∀ n, reachR n w = true
  | 0 => by simp [reachR, h]
  | n + 1 => by simp [reachR, h]

lemma reachL_succ {n : ℕ} {w : List Bool} (h : reachL (n + 1) w = true) (hw : w.length < 6)
    (c : Bool) {t : ℕ} (ht : t ≤ 1) : reachL n ((E c w).take ((E c w).length - t)) = true := by
  simp only [reachL, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with h | h
  · omega
  · have := h c (by cases c <;> simp) t (by omega)
    exact this

lemma reachR_succ {n : ℕ} {w : List Bool} (h : reachR (n + 1) w = true) (hw : w.length < 6)
    (c : Bool) {t : ℕ} (ht : t ≤ 1) : reachR n ((E c w).drop t) = true := by
  simp only [reachR, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with h | h
  · omega
  · exact h c (by cases c <;> simp) t (by omega)

/-- Margins of `K` that start the growth. -/
lemma reach_start {a l : ℕ} (hl3 : 3 ≤ l) (h : 4 ≤ l ∨ 2 ≤ (seg a (a + l)).count true) :
    reachL 6 (seg a (a + l)) = true ∧ reachR 6 (seg a (a + l)) = true := by
  rcases le_or_gt 6 l with h6 | h6
  · have : 6 ≤ (seg a (a + l)).length := by rw [length_seg]; omega
    exact ⟨reachL_of_le this 6, reachR_of_le this 6⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 3 := ⟨l - 3, by omega⟩
  have hm := mem_allW (seg a (a + (m + 3)))
  rw [length_seg, show a + (m + 3) - a = m + 3 by omega] at hm
  have h1 := List.all_eq_true.mp
    (List.all_eq_true.mp reach_cert m (List.mem_range.mpr (by omega))) _ hm
  have hcond : (decide (4 ≤ m + 3) || decide (2 ≤ (seg a (a + (m + 3))).count true)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  rw [noTriple_seg, hcond] at h1
  simpa using h1

/-! ### Short parallel words -/

/-- **Lemma 6.1, for `K`.** Parallel words of lengths `≤ 3` are equal, unless both have length 3
and two 2s. -/
lemma parallel3 {u v la lb : ℕ} (ha : la ≤ 3) (hb : lb ≤ 3) (h0 : ceq u v)
    (h1 : ceq (u + la) (v + lb)) :
    seg u (u + la) = seg v (v + lb) ∨
      (la = 3 ∧ lb = 3 ∧ 2 ≤ (seg u (u + la)).count true ∧ 2 ≤ (seg v (v + lb)).count true) := by
  have hu := mem_allW (seg u (u + la))
  have hv := mem_allW (seg v (v + lb))
  rw [length_seg, show u + la - u = la by omega] at hu
  rw [length_seg, show v + lb - v = lb by omega] at hv
  have hcs := mem_allW (phs 4 u)
  rw [length_phs] at hcs
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cert61 la (List.mem_range.mpr (by omega))) lb
    (List.mem_range.mpr (by omega))) _ hu) _ hv
  rw [noTriple_seg, noTriple_seg] at h1
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with (h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | h
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h4⟩
  · exfalso
    obtain ⟨i, hi, hne'⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ hcs)
    rw [List.mem_range] at hi
    rw [bne_iff_ne] at hne'
    apply hne'
    have hpu : phs 4 u = phs 4 v := ceq_col h0 4
    have eU : (Wf (seg u (u + la)) (take i (phs 4 u))).length = P^[i] (u + la) - P^[i] u := by
      rw [take_phs (by omega), len_Wf]
    have eV : (Wf (seg v (v + lb)) (take i (phs 4 u))).length = P^[i] (v + lb) - P^[i] v := by
      rw [hpu, take_phs (by omega), len_Wf]
    rw [eU, eV]
    have e1 := bodd_sub (P_iter_mono i (show u ≤ u + la by omega))
    have e2 := bodd_sub (P_iter_mono i (show v ≤ v + lb by omega))
    rw [h0 i, h1 i] at e1
    apply mod_of_bodd
    revert e1 e2
    generalize (P^[i] v).bodd = A
    generalize (P^[i] (v + lb)).bodd = B
    cases A <;> cases B <;> cases (P^[i] (u + la) - P^[i] u).bodd <;>
      cases (P^[i] (v + lb) - P^[i] v).bodd <;> simp

/-! ### Matches and one level of decoding -/

/-- A marked match of length `f > 0` at cuts `x`, `y`, inside `EᵏU` and `EᵏV`. -/
def IsMatch (u v h k x y f : ℕ) : Prop :=
  0 < f ∧ seg x (x + f) = seg y (y + f) ∧ ceq x y ∧ P^[k] u ≤ x ∧ x + f ≤ P^[k] (u + h) ∧
    P^[k] v ≤ y ∧ y + f ≤ P^[k] (v + h)

/-- Decoding a match of length `≥ 3` one level down. -/
lemma decode_match {u v h k x y f : ℕ} (hm : IsMatch u v h (k + 1) x y f) (hf : 3 ≤ f) :
    ∃ c e g tL tR : ℕ, tL ≤ 1 ∧ tR ≤ 1 ∧ IsMatch u v h k c e g ∧ P c = x + tL ∧
      P (c + g) = x + f - tR := by
  obtain ⟨-, hw, hxy, hx1, hx2, hy1, hy2⟩ := hm
  obtain ⟨c, c', e, tL, tR, tL1, tR1, hc1, hc2, he1, he2, hcc, hE, hce, -⟩ :=
    decode_step (by omega) hw hxy
  rw [Function.iterate_succ_apply'] at hx1 hx2 hy1 hy2
  have hpos : c < c' := P_lt_iff.mp (by omega)
  refine ⟨c, e, c' - c, tL, tR, tL1, tR1, ⟨by omega, ?_, hce, P_le_iff.mp (by omega),
    ?_, P_le_iff.mp (by omega), P_le_iff.mp (by omega)⟩, hc1, ?_⟩
  · rw [Nat.add_sub_cancel' hcc]; exact hE
  · rw [Nat.add_sub_cancel' hcc]; exact P_le_iff.mp (by omega)
  · rw [Nat.add_sub_cancel' hcc]; exact hc2

/-- **(7).** A margin followed up one level: `4a ≤ 3a' + 5`. -/
lemma grow7 {a b t : ℕ} (hab : a ≤ b) (h' : P a + t ≤ P b) (ht : t ≤ 1) :
    4 * (b - a) ≤ 3 * (P b - t - P a) + 5 := by
  have := run_grow a (b - a)
  rw [show a + (b - a) = b by omega] at this
  omega

lemma grow7R {a b t : ℕ} (hab : a ≤ b) (h' : P a + t ≤ P b) (ht : t ≤ 1) :
    4 * (b - a) ≤ 3 * (P b - (P a + t)) + 5 := by
  have := grow7 hab h' ht; omega

lemma real7 {a a' : ℕ} (h : 4 * a ≤ 3 * a' + 5) : (4 / 3 : ℝ) * ((a : ℝ) - 5) ≤ (a' : ℝ) - 5 := by
  have : (4 * a : ℝ) ≤ 3 * a' + 5 := by exact_mod_cast h
  linarith

/-- The left margin one level up is the expansion of the old one, less at most one letter. -/
lemma marginL_word {a b t : ℕ} (hab : a ≤ b) (h' : P a + t ≤ P b) :
    seg (P a) (P b - t) = (E a.bodd (seg a b)).take ((E a.bodd (seg a b)).length - t) := by
  rw [E_seg hab, length_seg]
  have : (seg (P a) (P b)).take (P b - P a - t) = seg (P a) (P a + (P b - P a - t)) := by
    rw [← seg_append (Nat.le_add_right _ _) (show P a + (P b - P a - t) ≤ P b by omega),
      List.take_left']; rw [length_seg]; omega
  rw [this, show P a + (P b - P a - t) = P b - t by omega]

lemma marginR_word {a b t : ℕ} (hab : a ≤ b) :
    seg (P a + t) (P b) = (E a.bodd (seg a b)).drop t := by
  rw [E_seg hab]; simp [seg, List.drop_drop, add_comm]

/-- **The lengths grow.** `|EʲU| − 2 ≥ (4/3)ʲ (h − 2)`. -/
lemma len_iter (a h j : ℕ) :
    (4 / 3 : ℝ) ^ j * ((h : ℝ) - 2) ≤ ((P^[j] (a + h) - P^[j] a : ℕ) : ℝ) - 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hm := P_iter_mono j (show a ≤ a + h by omega)
    have g := run_grow (P^[j] a) (P^[j] (a + h) - P^[j] a)
    rw [show P^[j] a + (P^[j] (a + h) - P^[j] a) = P^[j] (a + h) by omega] at g
    have hP := P_mono hm
    set L := P^[j] (a + h) - P^[j] a
    have g' : 4 * L ≤ 3 * (P (P^[j] (a + h)) - P (P^[j] a)) + 2 := by omega
    have g'' : (4 * L : ℝ) ≤ 3 * ((P (P^[j] (a + h)) - P (P^[j] a) : ℕ) : ℝ) + 2 := by
      exact_mod_cast g'
    rw [pow_succ]
    nlinarith [pow_pos (show (0 : ℝ) < 4 / 3 by norm_num) j]

/-! ### The levels below 6 -/

variable {u v h : ℕ}

/-- The quantity bounded in Theorem 5: the larger margin of the match in `EᵏU`. -/
def mx (u h k x f : ℕ) : ℝ := max ((x - P^[k] u : ℕ) : ℝ) ((P^[k] (u + h) - (x + f) : ℕ) : ℝ)

/-- **The match dies.** A match of length `≤ 2` at level `j ≥ 1` leaves a margin with
`a − 5 ≥ ¼(4/3)ʲ`. -/
lemma dies_bound (hh : 10 ≤ h) {j x y f : ℕ} (hj : 1 ≤ j) (hm : IsMatch u v h j x y f)
    (hf : f ≤ 2) : (1 / 4 : ℝ) * (4 / 3) ^ j ≤ mx u h j x f - 5 := by
  obtain ⟨-, -, -, hx1, hx2, -, -⟩ := hm
  have hl := len_iter u h j
  have hsplit : ((P^[j] (u + h) - P^[j] u : ℕ) : ℝ) =
      ((x - P^[j] u : ℕ) : ℝ) + f + ((P^[j] (u + h) - (x + f) : ℕ) : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_add]; congr 1; omega
  have hf' : (f : ℝ) ≤ 2 := by exact_mod_cast hf
  have hh' : (10 : ℝ) ≤ h := by exact_mod_cast hh
  have hp : (4 / 3 : ℝ) ≤ (4 / 3) ^ j := by
    calc (4 / 3 : ℝ) = (4 / 3) ^ 1 := by norm_num
      _ ≤ (4 / 3) ^ j := pow_le_pow_right₀ (by norm_num) hj
  have h1 := le_max_left ((x - P^[j] u : ℕ) : ℝ) ((P^[j] (u + h) - (x + f) : ℕ) : ℝ)
  have h2 := le_max_right ((x - P^[j] u : ℕ) : ℝ) ((P^[j] (u + h) - (x + f) : ℕ) : ℝ)
  unfold mx
  nlinarith

/-- The invariant below level 6: either a margin is already large (`k ≥ 1`), or one of the
two margin words reaches length 6 by level 6. -/
def Inv (u h k x f : ℕ) : Prop :=
  (1 ≤ k ∧ (1 / 4 : ℝ) * (4 / 3) ^ k ≤ mx u h k x f - 5) ∨
    reachL (6 - k) (seg (P^[k] u) x) = true ∨ reachR (6 - k) (seg (x + f) (P^[k] (u + h))) = true

/-- Level 0: a match in `U` and `V` themselves. -/
lemma inv_zero (hUV : seg u (u + h) ≠ seg v (v + h)) (hl : ceq u v) (hr : ceq (u + h) (v + h))
    {x y f : ℕ} (hm : IsMatch u v h 0 x y f) : Inv u h 0 x f := by
  obtain ⟨-, hw, hxy, hx1, hx2, hy1, hy2⟩ := hm
  simp only [Function.iterate_zero, id] at hx1 hx2 hy1 hy2
  have hxy' := ceq_transport hw hxy (le_refl f)
  right
  simp only [Function.iterate_zero, id, Nat.sub_zero]
  -- a margin that starts the growth
  by_cases hL : 4 ≤ x - u ∨ (3 ≤ x - u ∧ 2 ≤ (seg u x).count true)
  · left
    have := reach_start (a := u) (l := x - u) (by omega)
      (by rw [show u + (x - u) = x by omega]; omega)
    rw [show u + (x - u) = x by omega] at this; exact this.1
  by_cases hR : 4 ≤ u + h - (x + f) ∨
      (3 ≤ u + h - (x + f) ∧ 2 ≤ (seg (x + f) (u + h)).count true)
  · right
    have := reach_start (a := x + f) (l := u + h - (x + f)) (by omega)
      (by rw [show x + f + (u + h - (x + f)) = u + h by omega]; omega)
    rw [show x + f + (u + h - (x + f)) = u + h by omega] at this; exact this.2
  exfalso
  push Not at hL hR
  have aL3 : x - u ≤ 3 := by omega
  have aR3 : u + h - (x + f) ≤ 3 := by omega
  -- the left pair and the right pair
  have pL : y - v ≤ 3 → seg u x = seg v y := by
    intro hb
    have := parallel3 (u := u) (v := v) (la := x - u) (lb := y - v) aL3 hb hl
      (by rw [show u + (x - u) = x by omega, show v + (y - v) = y by omega]; exact hxy)
    rw [show u + (x - u) = x by omega, show v + (y - v) = y by omega] at this
    rcases this with h | ⟨h1, -, h3, -⟩
    · exact h
    · have := hL.2 (by omega); omega
  have pR : v + h - (y + f) ≤ 3 → seg (x + f) (u + h) = seg (y + f) (v + h) := by
    intro hb
    have := parallel3 (u := x + f) (v := y + f) (la := u + h - (x + f))
      (lb := v + h - (y + f)) aR3 hb hxy'
      (by rw [show x + f + (u + h - (x + f)) = u + h by omega,
        show y + f + (v + h - (y + f)) = v + h by omega]; exact hr)
    rw [show x + f + (u + h - (x + f)) = u + h by omega,
      show y + f + (v + h - (y + f)) = v + h by omega] at this
    rcases this with h | ⟨h1, -, h3, -⟩
    · exact h
    · have := hR.2 (by omega); omega
  have eqU : seg u x = seg v y → seg (x + f) (u + h) = seg (y + f) (v + h) →
      seg u (u + h) = seg v (v + h) := by
    intro hA hB
    rw [← seg_append (show u ≤ x by omega) (show x ≤ u + h by omega),
      ← seg_append (show x ≤ x + f by omega) (show x + f ≤ u + h by omega),
      ← seg_append (show v ≤ y by omega) (show y ≤ v + h by omega),
      ← seg_append (show y ≤ y + f by omega) (show y + f ≤ v + h by omega), hA, hB, hw]
  rcases le_or_gt (y - v) 3 with hb | hb
  · have hA := pL hb
    have e1 : x - u = y - v := by
      have := congrArg List.length hA; rwa [length_seg, length_seg] at this
    exact hUV (eqU hA (pR (by omega)))
  · have hB := pR (by omega)
    have e1 : u + h - (x + f) = v + h - (y + f) := by
      have := congrArg List.length hB; rwa [length_seg, length_seg] at this
    omega

/-- One level up, below level 6. -/
lemma inv_succ (hh : 10 ≤ h) {k : ℕ} (hk : k < 6)
    (ih : ∀ x y f, IsMatch u v h k x y f → Inv u h k x f) {x y f : ℕ}
    (hm : IsMatch u v h (k + 1) x y f) : Inv u h (k + 1) x f := by
  rcases le_or_gt f 2 with hf | hf
  · exact Or.inl ⟨by omega, dies_bound hh (by omega) hm hf⟩
  obtain ⟨c, e, g, tL, tR, tL1, tR1, hm', hc, hcg⟩ := decode_match hm (by omega)
  have IH := ih c e g hm'
  obtain ⟨-, -, -, hx1, hx2, -, -⟩ := hm
  obtain ⟨hg, -, -, hc1, hc2, -, -⟩ := hm'
  rw [Function.iterate_succ_apply'] at hx1 hx2
  unfold Inv
  simp only [Function.iterate_succ_apply']
  -- the two margins one level up
  have gL := grow7 hc1 (show P (P^[k] u) + tL ≤ P c by omega) tL1
  have gR := grow7R hc2 (show P (c + g) + tR ≤ P (P^[k] (u + h)) by omega) tR1
  rw [hc, show x + tL - tL = x by omega] at gL
  rw [hcg, show x + f - tR + tR = x + f by omega] at gR
  rcases IH with ⟨hk1, hbig⟩ | hL | hR
  · left
    refine ⟨by omega, ?_⟩
    unfold mx at hbig ⊢
    simp only [Function.iterate_succ_apply']
    have r1 := real7 gL
    have r2 := real7 gR
    rw [pow_succ]
    have hmx := max_le_max r1 r2
    have e : max ((4 / 3 : ℝ) * ((c - P^[k] u : ℕ) - 5))
        ((4 / 3 : ℝ) * ((P^[k] (u + h) - (c + g) : ℕ) - 5)) =
        (4 / 3) * (max ((c - P^[k] u : ℕ) : ℝ) ((P^[k] (u + h) - (c + g) : ℕ) : ℝ) - 5) := by
      rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 3), max_sub_sub_right]
    rw [e, show max ((x - P (P^[k] u) : ℕ) - 5 : ℝ) ((P (P^[k] (u + h)) - (x + f) : ℕ) - 5) =
      max ((x - P (P^[k] u) : ℕ) : ℝ) ((P (P^[k] (u + h)) - (x + f) : ℕ)) - 5 from
      max_sub_sub_right _ _ _] at hmx
    nlinarith
  · right; left
    rcases le_or_gt 6 (seg (P^[k] u) c).length with h6 | h6
    · apply reachL_of_le
      rw [length_seg] at h6 ⊢; omega
    · rw [show 6 - k = (6 - (k + 1)) + 1 by omega] at hL
      have := reachL_succ hL h6 (P^[k] u).bodd tL1
      rwa [← marginL_word hc1 (by omega), hc, show x + tL - tL = x by omega] at this
  · right; right
    rcases le_or_gt 6 (seg (c + g) (P^[k] (u + h))).length with h6 | h6
    · apply reachR_of_le
      rw [length_seg] at h6 ⊢; omega
    · rw [show 6 - k = (6 - (k + 1)) + 1 by omega] at hR
      have := reachR_succ hR h6 (c + g).bodd tR1
      rwa [← marginR_word hc2, hcg, show x + f - tR + tR = x + f by omega] at this

lemma inv_all (hh : 10 ≤ h) (hUV : seg u (u + h) ≠ seg v (v + h)) (hl : ceq u v)
    (hr : ceq (u + h) (v + h)) : ∀ k ≤ 6, ∀ x y f, IsMatch u v h k x y f → Inv u h k x f := by
  intro k
  induction k with
  | zero => intro _ x y f hm; exact inv_zero hUV hl hr hm
  | succ k ih => intro hk x y f hm; exact inv_succ hh (by omega) (ih (by omega)) hm

/-! ### Theorem 5 -/

/-- **Theorem 5, for `K` (growing margins).** Let `U = K[u, u+h)` and `V = K[v, v+h)`,
`h ≥ 10`, be distinct parallel marked words. For `d ≥ 6`, every marked match
`F = K[x, x+f) = K[y, y+f)` (`f > 0`, `col x = col y`) inside `EᵈU` and `EᵈV` leaves a margin
of `EᵈU` of length at least `5 + (4/3)^(d−6)`. -/
theorem thm5 {u v h : ℕ} (hh : 10 ≤ h) (hUV : seg u (u + h) ≠ seg v (v + h)) (hl : ceq u v)
    (hr : ceq (u + h) (v + h)) :
    ∀ (d x y f : ℕ), 6 ≤ d → 0 < f → seg x (x + f) = seg y (y + f) → ceq x y →
      P^[d] u ≤ x → x + f ≤ P^[d] (u + h) → P^[d] v ≤ y → y + f ≤ P^[d] (v + h) →
      5 + (4 / 3 : ℝ) ^ (d - 6) ≤
        max ((x - P^[d] u : ℕ) : ℝ) ((P^[d] (u + h) - (x + f) : ℕ) : ℝ) := by
  intro d x y f hd hf hw hxy hx1 hx2 hy1 hy2
  have hm : IsMatch u v h d x y f := ⟨hf, hw, hxy, hx1, hx2, hy1, hy2⟩
  change 5 + (4 / 3 : ℝ) ^ (d - 6) ≤ mx u h d x f
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 6 + n - 6 = n by omega]
  clear hf hw hxy hx1 hx2 hy1 hy2 hd
  induction n generalizing x y f with
  | zero =>
    rcases inv_all hh hUV hl hr 6 le_rfl x y f hm with ⟨-, hb⟩ | hL | hR
    · norm_num at hb ⊢; linarith
    · simp only [Nat.sub_self, reachL, decide_eq_true_eq, length_seg] at hL
      unfold mx; simp only [pow_zero]
      have : (6 : ℝ) ≤ ((x - P^[6] u : ℕ) : ℝ) := by exact_mod_cast hL
      linarith [le_max_left ((x - P^[6] u : ℕ) : ℝ) ((P^[6] (u + h) - (x + f) : ℕ) : ℝ)]
    · simp only [Nat.sub_self, reachR, decide_eq_true_eq, length_seg] at hR
      unfold mx; simp only [pow_zero]
      have : (6 : ℝ) ≤ ((P^[6] (u + h) - (x + f) : ℕ) : ℝ) := by exact_mod_cast hR
      linarith [le_max_right ((x - P^[6] u : ℕ) : ℝ) ((P^[6] (u + h) - (x + f) : ℕ) : ℝ)]
  | succ n ih =>
    rcases le_or_gt f 2 with hf | hf
    · have := dies_bound hh (by omega) hm hf
      have e : (4 / 3 : ℝ) ^ (6 + (n + 1)) = (4 / 3) ^ 6 * (4 / 3) ^ (n + 1) := by
        rw [pow_add]
      rw [e] at this
      have := pow_pos (show (0 : ℝ) < 4 / 3 by norm_num) (n + 1)
      nlinarith
    rw [show 6 + (n + 1) = (6 + n) + 1 by omega] at hm ⊢
    obtain ⟨c, e, g, tL, tR, tL1, tR1, hm', hc, hcg⟩ := decode_match hm (by omega)
    have IH := ih c e g hm'
    obtain ⟨-, -, -, hx1, hx2, -, -⟩ := hm
    obtain ⟨hg, -, -, hc1, hc2, -, -⟩ := hm'
    rw [Function.iterate_succ_apply'] at hx1 hx2
    have gL := grow7 hc1 (show P (P^[6 + n] u) + tL ≤ P c by omega) tL1
    have gR := grow7R hc2 (show P (c + g) + tR ≤ P (P^[6 + n] (u + h)) by omega) tR1
    rw [hc, show x + tL - tL = x by omega] at gL
    rw [hcg, show x + f - tR + tR = x + f by omega] at gR
    unfold mx at IH ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have r1 := real7 gL
    have r2 := real7 gR
    have hmx := max_le_max r1 r2
    rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 3), max_sub_sub_right,
      max_sub_sub_right] at hmx
    rw [pow_succ]
    nlinarith [pow_pos (show (0 : ℝ) < 4 / 3 by norm_num) n]

/-- **Theorem 5, with `U` and `V` exchanged.** -/
theorem thm5_swap {u v h : ℕ} (hh : 10 ≤ h) (hUV : seg u (u + h) ≠ seg v (v + h))
    (hl : ceq u v) (hr : ceq (u + h) (v + h)) (d x y f : ℕ) (hd : 6 ≤ d) (hf : 0 < f)
    (hm : seg x (x + f) = seg y (y + f)) (hxy : ceq x y) (hx1 : P^[d] u ≤ x)
    (hx2 : x + f ≤ P^[d] (u + h)) (hy1 : P^[d] v ≤ y) (hy2 : y + f ≤ P^[d] (v + h)) :
    5 + (4 / 3 : ℝ) ^ (d - 6) ≤
      max ((y - P^[d] v : ℕ) : ℝ) ((P^[d] (v + h) - (y + f) : ℕ) : ℝ) :=
  thm5 hh (Ne.symm hUV) (ceq_symm hl) (ceq_symm hr) d y x f hd hf hm.symm (ceq_symm hxy) hy1 hy2
    hx1 hx2

end MR
end Kol
