import KolakoskiCore.SmoothHull
import KolakoskiCore.Theorems

/-!
# Smooth hull, word forms (published note `structure/smooth-hull`)

Word-level statements behind §1, §2, §4 of the note, on top of `KolakoskiCore.SmoothHull`
(which has the data form of Prop 1.1–1.3, Thm 1.4's data, (1.2) and the data form of (1.3)).

* `occ`: the word count `#1212 − #2121` of occurrences; `occ_flank`: it equals the data count `Jd`
  on admissible data with their flanks; `exchange_word`, `exchange_word'` (Prop 1.2, (1.1)),
  `exchange_phys` (the bound 4); `eq13` ((1.3) with the word count inside `Z[1, L_m]`);
  `keane_iff_current` ((1.4)).
* Prop 1.1 (finite one-sided form): `gen`, `adm_gen`, `word_gen`, `gen_of_adm`, `word_adm`,
  `word_injective`, `ys_I` (second derivative of `Iz` is `Cx`).
* Thm 1.4: `Z_derivs` (derivative `∏u^{3−K}`, second derivative `CK`), `Z_prefix20`.
* Remark 1.7: `remark17`. Remark after Lemma 1.5: `reversal4`.
* Prop 2.1 kernel: `count_two_bounds`, `cellLen_bounds`. Cor 2.3: `lS_two`, `lS_iter`, `uS_iter`.
* §4.1: `lemma41` (Lemma 4.1 at every level), `G_transitive` (finite kernel of Prop 4.7).

No `sorry`, no `native_decide`.
-/

namespace Kol
namespace SH

open List Filter Topology

/-- Signed indicator of a window: `+1` for `1212`, `−1` for `2121` (`false` = 1). -/
def w4 (a b c d : Bool) : ℤ :=
  if a = false ∧ b = true ∧ c = false ∧ d = true then 1
  else if a = true ∧ b = false ∧ c = true ∧ d = false then -1 else 0

/-- `#1212 − #2121` among the occurrences inside a word. -/
def occ : List Bool → ℤ
  | a :: b :: c :: d :: t => w4 a b c d + occ (b :: c :: d :: t)
  | _ => 0

/-- First letter of the block after `b` (by admissibility). -/
def nextS (b : Blk) : Bool := if b.1 then b.2.2 else !b.2.2

/-- Last letter of a block. -/
def lastL (b : Blk) : Bool := if b.1 then !b.2.2 else b.2.2

/-- One block, between an admissible predecessor letter `!s` and an admissible successor. -/
lemma occ_step (c n : Blk) (h : admR c n) (t : Bool) (T : List Bool) :
    occ ((!c.2.2) :: (blk c ++ (blk n ++ t :: T))) =
      Jd1 c + occ (lastL c :: (blk n ++ t :: T)) := by
  obtain ⟨q, u, s⟩ := c; obtain ⟨q', u', s'⟩ := n
  obtain ⟨hu, hs⟩ := h
  simp only at hu hs; subst hu hs
  cases q <;> cases u <;> cases s <;> cases q' <;> cases t <;>
    simp [blk, Jd1, val, occ, w4, lastL, sg]

lemma occ_last (c : Blk) (g : Bool) (hg : g = nextS c) :
    occ ((!c.2.2) :: (blk c ++ [g])) = Jd1 c := by
  obtain ⟨q, u, s⟩ := c; subst hg
  cases q <;> cases u <;> cases s <;> simp [blk, Jd1, val, occ, w4, nextS, sg]

lemma lastL_adm (b c : Blk) (h : admR b c) : lastL b = !c.2.2 := by
  obtain ⟨q, u, s⟩ := b; obtain ⟨q', u', s'⟩ := c
  obtain ⟨-, hs⟩ := h; simp only at hs; subst hs; cases q <;> simp [lastL]

lemma nextS_adm (b c : Blk) (h : admR b c) : c.2.2 = nextS b := h.2

/-- **The word form of `J`.** For admissible blocks `c :: d` followed by a block `e`, the number of
occurrences of `1212` minus `2121` whose two middle letters lie in `c :: d` (flanks: the letter
`!s_c` before, which ends any admissible predecessor, and the first letter of `e` after) equals the
data form `Jd`: blocks with `q = 2`, `u = 1`, signed by `s`. -/
theorem occ_flank (c : Blk) (d : List Blk) (e : Blk) (h : Adm (c :: d ++ [e])) :
    occ ((!c.2.2) :: (word (c :: d) ++ [e.2.2])) = Jd (c :: d) := by
  induction d generalizing c with
  | nil =>
    simp only [cons_append, nil_append, Adm, isChain_cons_cons, isChain_singleton, and_true] at h
    have : word [c] = blk c := by simp [word]
    rw [this, occ_last c _ (nextS_adm c e h), show [c] = c :: [] from rfl, Jd_cons]; simp [Jd]
  | cons n d ih =>
    have h' : Adm (n :: d ++ [e]) := (List.isChain_cons_cons.mp h).2
    have hcn : admR c n := (List.isChain_cons_cons.mp h).1
    obtain ⟨t, T, hT⟩ : ∃ t T, word d ++ [e.2.2] = t :: T := by
      cases hw : word d ++ [e.2.2] with
      | nil => simp at hw
      | cons t T => exact ⟨t, T, rfl⟩
    have e1 : word (c :: n :: d) ++ [e.2.2] = blk c ++ (blk n ++ t :: T) := by
      simp only [word, flatMap_cons, append_assoc] at hT ⊢; rw [hT]
    have e2 : word (n :: d) ++ [e.2.2] = blk n ++ t :: T := by
      simp only [word, flatMap_cons, append_assoc] at hT ⊢; rw [hT]
    rw [e1, occ_step c n hcn t T, lastL_adm c n hcn, ← e2, ih n h', Jd_cons c (n :: d)]

/-- The same with the left flank written as the last letter of an admissible predecessor `b`. -/
theorem occ_flank' (b c : Blk) (d : List Blk) (e : Blk) (h : Adm (b :: c :: d ++ [e])) :
    occ (lastL b :: (word (c :: d) ++ [e.2.2])) = Jd (c :: d) := by
  rw [lastL_adm b c (List.isChain_cons_cons.mp h).1]
  exact occ_flank c d e (List.isChain_cons_cons.mp h).2

/-- **(1.1), word form.** For admissible blocks `b₀ :: b :: d ++ [e]` (`b₀` and `e` supply the
flanks), `D_m(z) − J_m(Iz) = s_b − s_e`, with `J_m(Iz)` the signed count of `1212`/`2121`
occurrences of the word `Iz` whose middle letters lie in the blocks `b :: d`. -/
theorem exchange_word (b₀ b : Blk) (d : List Blk) (e : Blk) (h : Adm (b₀ :: b :: d ++ [e])) :
    D (word (b :: d)) - occ (lastL (I1 b₀) :: (word (I (b :: d)) ++ [(I1 e).2.2])) =
      sg b.2.2 - sg e.2.2 := by
  have hI : Adm (I1 b₀ :: I1 b :: I d ++ [I1 e]) := by have := adm_I h; simpa [I] using this
  have h1 := occ_flank' (I1 b₀) (I1 b) (I d) (I1 e) hI
  have h2 := exchange b d e (List.isChain_cons_cons.mp h).2
  simp only [I, map_cons] at h1 h2 ⊢
  rw [h1]; exact h2

/-- **(1.1), second identity, word form:** `D_m(Iz) − J_m(z) = s'_b − s'_e`. -/
theorem exchange_word' (b₀ b : Blk) (d : List Blk) (e : Blk) (h : Adm (b₀ :: b :: d ++ [e])) :
    D (word (I (b :: d))) - occ (lastL b₀ :: (word (b :: d) ++ [e.2.2])) =
      sg (I1 b).2.2 - sg (I1 e).2.2 := by
  rw [occ_flank' b₀ b d e h]; exact exchange' b d e (List.isChain_cons_cons.mp h).2

lemma abs_w4 (a b c d : Bool) : |w4 a b c d| ≤ 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [w4]

lemma occ_cons_le (x : Bool) (l : List Bool) : |occ (x :: l) - occ l| ≤ 1 := by
  match l with
  | [] => simp [occ]
  | [a] => simp [occ]
  | [a, b] => simp [occ]
  | a :: b :: c :: t =>
    have : occ (x :: a :: b :: c :: t) = w4 x a b c + occ (a :: b :: c :: t) := rfl
    rw [this, add_sub_cancel_right]; exact abs_w4 _ _ _ _

lemma occ_snoc_le (g : Bool) : ∀ l : List Bool, |occ (l ++ [g]) - occ l| ≤ 1
  | [] => by simp [occ]
  | [a] => by simp [occ]
  | [a, b] => by simp [occ]
  | [a, b, c] => by simp only [cons_append, nil_append, occ, add_zero, sub_zero]; exact abs_w4 _ _ _ _
  | a :: b :: c :: d :: t => by
    have ih := occ_snoc_le g (b :: c :: d :: t)
    have e1 : occ ((a :: b :: c :: d :: t) ++ [g]) = w4 a b c d + occ ((b :: c :: d :: t) ++ [g]) :=
      rfl
    have e2 : occ (a :: b :: c :: d :: t) = w4 a b c d + occ (b :: c :: d :: t) := rfl
    rw [e1, e2]; simpa using ih

/-- Adding one flank letter on each side changes the count by at most 2. -/
lemma occ_flank_le (x g : Bool) (l : List Bool) : |occ (x :: (l ++ [g])) - occ l| ≤ 2 := by
  have h1 := occ_cons_le x (l ++ [g]); have h2 := occ_snoc_le g l
  have := abs_sub_le (occ (x :: (l ++ [g]))) (occ (l ++ [g])) (occ l)
  linarith

/-- **Proposition 1.2, physical form:** with `J^phys` the count of occurrences lying entirely
inside the blocks, `|D_m(z) − J^phys(Iz)| ≤ 4`. -/
theorem exchange_phys (b₀ b : Blk) (d : List Blk) (e : Blk) (h : Adm (b₀ :: b :: d ++ [e])) :
    |D (word (b :: d)) - occ (word (I (b :: d)))| ≤ 4 := by
  have h1 := exchange_word b₀ b d e h
  have h2 := occ_flank_le (lastL (I1 b₀)) (I1 e).2.2 (word (I (b :: d)))
  have h3 : |sg b.2.2 - sg e.2.2| ≤ 2 := by cases b.2.2 <;> cases e.2.2 <;> simp [sg]
  rw [abs_le] at h2 h3 ⊢; constructor <;> linarith

/-- **(1.3), word form:** `|S(P²(m)) − J(Z[1, L_m])| ≤ 4`, with `J` the signed count of the
occurrences of `1212`/`2121` inside the word `Z[1, L_m] = Z m` (the first `m` blocks of `Z = IK`). -/
theorem eq13 (m : ℕ) : |S (P (P m)) - occ (Z m)| ≤ 4 := by
  have hd := eq13_data_abs m
  have hJ : |Jd (I (KDs m)) - occ (Z m)| ≤ 2 := by
    rcases hm : I (KDs m) with _ | ⟨c, d⟩
    · simp [Z, hm, Jd, word, occ]
    · have hadm : Adm (c :: d ++ [I1 (KD m)]) := by
        rw [← hm]; have := adm_I (adm_KDs (m + 1)); simpa [KDs_succ, I] using this
      rw [← occ_flank c d _ hadm, Z, hm]
      exact occ_flank_le _ _ _
  have := abs_sub_le (S (P (P m))) (Jd (I (KDs m))) (occ (Z m))
  linarith


/-! ### Proposition 1.1, finite one-sided form: data ↔ words -/

/-- The admissible data generated by a second derivative `x`, a first run length `u` and a first
letter `s`. -/
def gen : List Bool → Bool → Bool → List Blk
  | [], _, _ => []
  | q :: x, u, s => (q, u, s) :: gen x (!u) (if q then s else !s)

/-- The derivative `y = ∏ u_i^{q_i}` read off the data. -/
def ys (d : List Blk) : List Bool := d.flatMap fun b => replicate (val b.1) b.2.1

lemma adm_gen : ∀ (x : List Bool) (u s : Bool), Adm (gen x u s)
  | [], _, _ => by simp [gen, Adm]
  | [q], u, s => by simp [gen, Adm]
  | q :: q' :: x, u, s => by
    have ih := adm_gen (q' :: x) (!u) (if q then s else !s)
    simp only [gen] at ih ⊢
    exact List.IsChain.cons_cons ⟨rfl, rfl⟩ ih

lemma map_fst_gen : ∀ (x : List Bool) (u s : Bool), (gen x u s).map Prod.fst = x
  | [], _, _ => rfl
  | q :: x, u, s => by simp [gen, map_fst_gen x]

lemma ys_gen : ∀ (x : List Bool) (u s : Bool), ys (gen x u s) = E u x
  | [], _, _ => rfl
  | q :: x, u, s => by
    have := ys_gen x (!u) (if q then s else !s)
    simp only [ys, gen, flatMap_cons] at this ⊢; rw [this]; rfl

/-- The word of generated data is the double run expansion: its derivative is `E u x` and its
second derivative is `x`. -/
lemma word_gen : ∀ (x : List Bool) (u s : Bool), word (gen x u s) = E s (E u x)
  | [], _, _ => rfl
  | q :: x, u, s => by
    have ih := word_gen x (!u) (if q then s else !s)
    simp only [word, gen, flatMap_cons] at ih ⊢
    rw [ih]
    cases q <;> cases u <;> simp [blk, val]

/-- Admissible data are generated by their own `q`-sequence, first `u` and first `s`. -/
lemma gen_of_adm : ∀ (b : Blk) (d : List Blk), Adm (b :: d) →
    b :: d = gen ((b :: d).map Prod.fst) b.2.1 b.2.2
  | (q, u, s), [], _ => rfl
  | (q, u, s), (q', u', s') :: d, h => by
    have hb := (List.isChain_cons_cons.mp h).1
    have ih := gen_of_adm (q', u', s') d (List.isChain_cons_cons.mp h).2
    obtain ⟨hu, hs⟩ := hb; simp only at hu hs
    simp only [map_cons, gen] at ih ⊢
    rw [← hu, ← hs, ← ih]

/-- **Proposition 1.1 (finite one-sided form), the word of admissible data:** its derivative is
`y = ∏ u_i^{q_i}` and its second derivative is `q`. -/
theorem word_adm (b : Blk) (d : List Blk) (h : Adm (b :: d)) :
    word (b :: d) = E b.2.2 (ys (b :: d)) ∧ ys (b :: d) = E b.2.1 ((b :: d).map Prod.fst) := by
  rw [gen_of_adm b d h, word_gen, ys_gen, map_fst_gen]; exact ⟨rfl, rfl⟩

lemma E_inj' : ∀ (b : Bool) (u v : List Bool), E b u = E b v → u = v
  | _, [], [] => fun _ => rfl
  | b, [], y :: v => by
    intro h; cases y <;> simp [E, val] at h
  | b, x :: u, [] => by
    intro h; cases x <;> simp [E, val] at h
  | b, x :: u, y :: v => by
    intro h
    have key : ∀ (c : Bool) (u : List Bool), E c u = [] ∨ ∃ t, E c u = c :: t := by
      intro c u; cases u with
      | nil => left; rfl
      | cons z u => right; cases z <;> simp [E, val]
    cases x <;> cases y <;> simp only [E, val, Bool.false_eq_true, ite_false, ite_true,
      List.replicate, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    · rw [E_inj' _ u v h]
    · rcases key (!b) u with h1 | ⟨t, h1⟩ <;> rw [h1] at h <;> simp at h
    · rcases key (!b) v with h1 | ⟨t, h1⟩ <;> rw [h1] at h <;> simp at h
    · rw [E_inj' _ u v h]

lemma E_head (b x : Bool) (w : List Bool) : (E b (x :: w)).head? = some b := by
  cases x <;> simp [E, val]

/-- **Proposition 1.1 (finite one-sided form), injectivity:** nonempty admissible data are
determined by their word. With `gen` and `word_gen` (every `x, u, s` gives admissible data with
word `E s (E u x)`) this is the bijection between rooted words with two derivatives and admissible
data. -/
theorem word_injective (b b' : Blk) (d d' : List Blk) (h : Adm (b :: d)) (h' : Adm (b' :: d'))
    (hw : word (b :: d) = word (b' :: d')) : b :: d = b' :: d' := by
  have hw2 := hw
  rw [gen_of_adm b d h, gen_of_adm b' d' h', word_gen, word_gen] at hw2
  simp only [map_cons] at hw2
  have hne : ∀ (u q : Bool) (x : List Bool), ∃ t, E u (q :: x) = u :: t := by
    intro u q x; cases q <;> simp [E, val]
  obtain ⟨t, ht⟩ := hne b.2.1 b.1 (d.map Prod.fst)
  obtain ⟨t', ht'⟩ := hne b'.2.1 b'.1 (d'.map Prod.fst)
  have hs : b.2.2 = b'.2.2 := by
    have := congrArg List.head? hw2; rw [ht, ht', E_head, E_head] at this; simpa using this
  rw [hs] at hw2
  have h1 := E_inj' _ _ _ hw2
  have hu : b.2.1 = b'.2.1 := by
    have := congrArg List.head? h1; rw [E_head, E_head] at this; simpa using this
  rw [hu] at h1
  have h2 := E_inj' _ _ _ h1
  rw [gen_of_adm b d h, gen_of_adm b' d' h']
  simp only [map_cons] at h2 ⊢
  rw [hu, hs, h2]

/-- **Proposition 1.1:** the second derivative of `Iz` is `Cx` (and its derivative is
`∏ u_i^{3 − q_i}`). -/
theorem ys_I (b : Blk) (d : List Blk) (h : Adm (b :: d)) :
    ys (I (b :: d)) = E b.2.1 ((b :: d).map fun c => !c.1) := by
  have h' : Adm (I1 b :: I d) := by have := adm_I h; simpa [I] using this
  have := (word_adm (I1 b) (I d) h').2
  obtain ⟨q, u, s⟩ := b
  simp only [I, map_cons] at this ⊢
  rw [this]; simp [I1, List.map_map, Function.comp_def]

/-! ### Theorem 1.4: the derivatives and first letters of `Z` -/

lemma pre_range (n : ℕ) : pre n = (List.range n).map k := by
  induction n with
  | zero => simp [pre, kpUntil]
  | succ n ih => rw [pre_succ, ih, List.range_succ, List.map_append]; rfl

/-- `Z` has second derivative `CK` (on its first `m` blocks: `C(K[1, m])`) and derivative
`E 0 (CK)`, the word `∏ u_i^{3 − K_i}`; so `Z` is the double run expansion of `CK`. -/
theorem Z_derivs (m : ℕ) (hm : 0 < m) :
    Z m = E (I1 (KD 0)).2.2 (ys (I (KDs m))) ∧
      ys (I (KDs m)) = E false ((pre m).map (!·)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨rest, hrest⟩ : ∃ rest, KDs (j + 1) = KD 0 :: rest :=
    ⟨(List.range j).map fun i => KD (i + 1), by simp [KDs, List.range_succ_eq_map, Function.comp_def]⟩
  have hadm : Adm (KD 0 :: rest) := by rw [← hrest]; exact adm_KDs _
  have hI : Adm (I1 (KD 0) :: I rest) := by have := adm_I hadm; simpa [I] using this
  refine ⟨?_, ?_⟩
  · rw [Z, hrest]; simpa [I] using (word_adm _ _ hI).1
  · rw [hrest, ys_I _ _ hadm, ← hrest]
    have : (KDs (j + 1)).map (fun c => !c.1) = (pre (j + 1)).map (!·) := by
      simp only [KDs, List.map_map, Function.comp_def, KD, pre_range]
    rw [this]; simp [KD]

/-- The first twenty letters of `Z`: `21221221121221211211`. -/
theorem Z_prefix20 : (Z 10).take 20 =
    [true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, false, false, true, false, false] := by decide

/-! ### (1.4): Keane's question as a four-letter current -/

section Limits

/-- A discrete sandwich: if `t` advances by at most 4, satisfies `m ≤ t m ≤ 4m`, and `a` moves by at
most `C` between consecutive values of `t`, then `a n / n → 0` iff `a (t m) / m → 0`. -/
lemma sandwich (a : ℕ → ℝ) (t : ℕ → ℕ) (C : ℝ) (ht0 : t 0 = 0) (hlo : ∀ m, m ≤ t m)
    (hhi : ∀ m, t m ≤ 4 * m) (hC : ∀ m n, t m ≤ n → n < t (m + 1) → |a n - a (t m)| ≤ C) :
    Tendsto (fun n : ℕ => a n / n) atTop (𝓝 0) ↔
      Tendsto (fun m : ℕ => a (t m) / m) atTop (𝓝 0) := by
  simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero]
  constructor
  · intro H ε hε
    obtain ⟨N, hN⟩ := H (ε / 4) (by positivity)
    refine ⟨N + 1, fun m hm => ?_⟩
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have htm : (m : ℝ) ≤ t m := by exact_mod_cast hlo m
    have htm4 : (t m : ℝ) ≤ 4 * m := by exact_mod_cast hhi m
    have h1 := hN (t m) (le_trans (by omega) (hlo m))
    have htpos : (0 : ℝ) < t m := by linarith
    rw [abs_div, abs_of_pos htpos, div_lt_iff₀ htpos] at h1
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < m), div_lt_iff₀ (by linarith)]
    nlinarith
  · intro H ε hε
    obtain ⟨M, hM⟩ := H (ε / 2) (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * |C| / ε)
    refine ⟨4 * M + K + 4, fun n hn => ?_⟩
    have hex : ∃ m, n < t (m + 1) := ⟨n, by have := hlo (n + 1); omega⟩
    set m := Nat.find hex with hmdef
    have hm1 : n < t (m + 1) := Nat.find_spec hex
    have hm0 : t m ≤ n := by
      rcases hmm : m with _ | j
      · rw [ht0]; omega
      · have := Nat.find_min hex (show j < m by omega)
        rw [← hmm]; push Not at this; simpa [hmm] using this
    have hMm : M ≤ m := by have := hhi (m + 1); omega
    have h1 := hM m hMm
    have hmpos : 0 < m := by have := hhi (m + 1); omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hnR : (m : ℝ) ≤ n := by exact_mod_cast le_trans (hlo m) hm0
    have hKn : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    rw [abs_div, abs_of_pos hmR, div_lt_iff₀ hmR] at h1
    have h2 := hC m n hm0 hm1
    have hnpos : (0 : ℝ) < n := by linarith
    rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
    have h3 : |a n| ≤ |a (t m)| + |C| := by
      have := abs_sub_abs_le_abs_sub (a n) (a (t m)); linarith [le_abs_self C]
    have hK2 : 2 * |C| < ε * n := by
      rw [div_lt_iff₀ hε] at hK; nlinarith
    nlinarith

/-- `a / m → 0` is unchanged by a bounded perturbation. -/
lemma tendsto_bdd_iff (x y : ℕ → ℝ) (B : ℝ) (h : ∀ m, |x m - y m| ≤ B) :
    Tendsto (fun m : ℕ => x m / m) atTop (𝓝 0) ↔ Tendsto (fun m : ℕ => y m / m) atTop (𝓝 0) := by
  have key : ∀ u v : ℕ → ℝ, (∀ m, |u m - v m| ≤ B) →
      Tendsto (fun m : ℕ => u m / m) atTop (𝓝 0) → Tendsto (fun m : ℕ => v m / m) atTop (𝓝 0) := by
    intro u v huv hu
    have hd : Tendsto (fun m : ℕ => (u m - v m) / m) atTop (𝓝 0) := by
      have hB : Tendsto (fun m : ℕ => B / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat B
      refine squeeze_zero_norm' ?_ (by simpa using hB.abs)
      filter_upwards [eventually_gt_atTop 0] with m hm
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (le_trans (huv m) (le_abs_self B)) (Nat.cast_nonneg _)
    have := hu.sub hd; simp only [sub_zero] at this
    refine this.congr fun m => ?_; ring
  exact ⟨key x y h, key y x fun m => by rw [abs_sub_comm]; exact h m⟩

end Limits

lemma S_succ (n : ℕ) : S (n + 1) = S n + sg (k n) := by
  simp [S, pre_succ, D, sg]

lemma S_near (a n : ℕ) (h : a ≤ n) : |S n - S a| ≤ n - a := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [S_succ]
    have : |sg (k n)| = 1 := by cases k n <;> simp [sg]
    have := abs_add_le (S n - S a) (sg (k n))
    push_cast; rw [show S n + sg (k n) - S a = S n - S a + sg (k n) by ring]; linarith

lemma P_le_two (x : ℕ) : P x ≤ 2 * x := by
  induction x with
  | zero => simp [P_zero]
  | succ x ih => rw [P_succ]; have : val (k x) ≤ 2 := by cases k x <;> simp [val]
                 omega

lemma PP_step (m : ℕ) : P (P (m + 1)) ≤ P (P m) + 4 := by
  rw [P_succ]
  have h1 : ∀ x, P (x + 1) ≤ P x + 2 := fun x => by
    rw [P_succ]; cases k x <;> simp [val]
  have : val (k m) ≤ 2 := by cases k m <;> simp [val]
  rcases (show val (k m) = 1 ∨ val (k m) = 2 by cases k m <;> simp [val]) with h | h <;> rw [h]
  · linarith [h1 (P m)]
  · linarith [h1 (P m), h1 (P m + 1)]

/-- The block lengths of `Z`. -/
lemma Z_succ (m : ℕ) : Z (m + 1) = Z m ++ blk (I1 (KD m)) := by
  simp [Z, KDs_succ, I, word]

lemma len_blk_I1 (b : Blk) : 1 ≤ (blk (I1 b)).length ∧ (blk (I1 b)).length ≤ 4 := by
  obtain ⟨q, u, s⟩ := b; cases q <;> cases u <;> simp [blk, I1, val]

lemma Z_len_lo (m : ℕ) : m ≤ (Z m).length := by
  induction m with
  | zero => simp [Z, KDs, I, word]
  | succ m ih => rw [Z_succ, length_append]; have := (len_blk_I1 (KD m)).1; omega

lemma Z_len_hi (m : ℕ) : (Z m).length ≤ 4 * m := by
  induction m with
  | zero => simp [Z, KDs, I, word]
  | succ m ih => rw [Z_succ, length_append]; have := (len_blk_I1 (KD m)).2; omega

lemma Z_prefix {a b : ℕ} (h : a ≤ b) : Z a <+: Z b := by
  induction b, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih => rw [Z_succ]; exact ih.trans (List.prefix_append _ _)

/-- `Z[1, N]`: the first `N` letters of the one-sided word `Z = IK`. -/
def Zw (N : ℕ) : List Bool := (Z N).take N

lemma Zw_eq {N m : ℕ} (h : N ≤ (Z m).length) : Zw N = (Z m).take N := by
  have hN := Z_len_lo N
  rcases le_total N m with hle | hle
  · have hp := Z_prefix hle
    rw [Zw, List.prefix_iff_eq_take.mp hp, List.take_take, min_eq_left hN]
  · have hp := Z_prefix hle
    rw [Zw, List.prefix_iff_eq_take.mp hp, List.take_take, min_eq_left h]

lemma occ_append_le (l r : List Bool) : |occ (l ++ r) - occ l| ≤ r.length := by
  induction r generalizing l with
  | nil => simp
  | cons x r ih =>
    have h1 := ih (l ++ [x]); have h2 := occ_snoc_le x l
    rw [show l ++ x :: r = (l ++ [x]) ++ r by simp]
    have := abs_sub_le (occ ((l ++ [x]) ++ r)) (occ (l ++ [x])) (occ l)
    push_cast [length_cons]; linarith

/-- **(1.4)** `K` has density `1/2` (`S(n)/n → 0`) iff `(#1212 − #2121)(Z[1, N]) / N → 0`. -/
theorem keane_iff_current :
    Tendsto (fun n : ℕ => (S n : ℝ) / n) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ => (occ (Zw N) : ℝ) / N) atTop (𝓝 0) := by
  -- S along P²
  have hS := sandwich (fun n => (S n : ℝ)) (fun m => P (P m)) 4 (by simp [P_zero])
    (fun m => le_trans (le_P m) (le_P _))
    (fun m => by have := P_le_two m; have := P_le_two (P m); omega)
    (fun m n h1 h2 => by
      have hs := S_near _ _ h1; have hpp := PP_step m
      have h3 : ((n : ℤ) - (P (P m) : ℤ)) ≤ 4 := by omega
      have h4 : |S n - S (P (P m))| ≤ 4 := le_trans hs h3
      exact_mod_cast h4)
  -- occ along L
  have hZ := sandwich (fun N => (occ (Zw N) : ℝ)) (fun m => (Z m).length) 4
    (by simp [Z, KDs, I, word]) Z_len_lo Z_len_hi
    (fun m n h1 h2 => by
      have e1 : Zw n = Z m ++ (blk (I1 (KD m))).take (n - (Z m).length) := by
        rw [Zw_eq (m := m + 1) h2.le, Z_succ, List.take_append, List.take_of_length_le h1]
      have e2 : Zw (Z m).length = Z m := by
        rw [Zw_eq (m := m) le_rfl, List.take_length]
      have := occ_append_le (Z m) ((blk (I1 (KD m))).take (n - (Z m).length))
      have hl : ((blk (I1 (KD m))).take (n - (Z m).length)).length ≤ 4 :=
        by rw [List.length_take]; exact le_trans (min_le_right _ _) (len_blk_I1 _).2
      simp only [e1, e2]; exact_mod_cast le_trans this (by exact_mod_cast hl))
  have hmid := tendsto_bdd_iff (fun m => (S (P (P m)) : ℝ)) (fun m => (occ (Z m) : ℝ)) 4
    (fun m => by have := eq13 m; exact_mod_cast this)
  have e2 : ∀ m, Zw (Z m).length = Z m := fun m => by rw [Zw_eq (m := m) le_rfl, List.take_length]
  rw [hS, hZ]; simp only [e2]; exact hmid

/-! ### Corollary 2.3: the length arithmetic -/

/-- `l(s) = s + max(1, ⌊s/3⌋)`. -/
def lS (s : ℕ) : ℕ := s + max 1 (s / 3)
/-- `u(s) = s + ⌈2s/3⌉ + 2`. -/
def uS (s : ℕ) : ℕ := s + (2 * s + 2) / 3 + 2

lemma lS_mono {a b : ℕ} (h : a ≤ b) : lS a ≤ lS b := by
  unfold lS; have := Nat.div_le_div_right (c := 3) h; omega

lemma uS_mono {a b : ℕ} (h : a ≤ b) : uS a ≤ uS b := by
  unfold uS; have := Nat.div_le_div_right (c := 3) (Nat.mul_le_mul_left 2 h)
  omega

theorem lS_two : lS^[2] 1 = 3 := by decide

/-- `l(s) − 2 ≥ (4/3)(s − 2)`. -/
lemma lS_step (s : ℕ) : (4 / 3 : ℝ) * ((s : ℝ) - 2) ≤ (lS s : ℝ) - 2 := by
  have h : s ≤ 3 * (s / 3) + 2 := by omega
  have h' : s / 3 ≤ max 1 (s / 3) := le_max_right _ _
  have : (s : ℝ) ≤ 3 * ((max 1 (s / 3) : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega)
  simp only [lS, Nat.cast_add]; linarith

/-- `u(s) + 5 ≤ (5/3)(s + 5)`. -/
lemma uS_step (s : ℕ) : ((uS s : ℝ) + 5) ≤ (5 / 3 : ℝ) * ((s : ℝ) + 5) := by
  have : 3 * uS s ≤ 5 * s + 8 := by unfold uS; omega
  have : (3 : ℝ) * uS s ≤ 5 * s + 8 := by exact_mod_cast this
  linarith

/-- **Corollary 2.3 (lower length):** `l^t(1) ≥ 2 + (4/3)^{t−2}` for `t ≥ 2`. -/
theorem lS_iter (t : ℕ) : (2 : ℝ) + (4 / 3) ^ t ≤ (lS^[t + 2] 1 : ℝ) := by
  induction t with
  | zero => rw [lS_two]; norm_num
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := lS_step (lS^[t + 2] 1)
    nlinarith

/-- **Corollary 2.3 (upper length):** `u^t(s) ≤ (s + 5)(5/3)^t`. -/
theorem uS_iter (t s : ℕ) : (uS^[t] s : ℝ) ≤ ((s : ℝ) + 5) * (5 / 3) ^ t := by
  have key : ∀ t, (uS^[t] s : ℝ) + 5 ≤ ((s : ℝ) + 5) * (5 / 3) ^ t := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      have := uS_step (uS^[t] s)
      nlinarith
  linarith [key t]

/-! ### Proposition 2.1: the length kernel of the cells -/

/-- No three equal consecutive letters. -/
def NoT : List Bool → Prop
  | a :: b :: c :: t => ¬(a = b ∧ b = c) ∧ NoT (b :: c :: t)
  | _ => True

lemma NoT_tail : ∀ (a : Bool) (w : List Bool), NoT (a :: w) → NoT w
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, [_, _], _ => trivial
  | _, _ :: _ :: _ :: _, h => h.2

/-- A triple-free word of length `s` has at least `⌊s/3⌋` of each letter. -/
lemma count_NoT (x : Bool) : ∀ w : List Bool, NoT w → w.length / 3 ≤ w.count x
  | [], _ => by simp
  | [_], _ => by simp
  | [_, _], _ => by simp
  | a :: b :: c :: t, h => by
    have ih := count_NoT x t (NoT_tail _ _ (NoT_tail _ _ (NoT_tail _ _ h)))
    have h1 := h.1
    simp only [length_cons, count_cons] at ih ⊢
    have : 1 ≤ (if a = x then 1 else 0) + (if b = x then 1 else 0) + (if c = x then 1 else 0) := by
      cases a <;> cases b <;> cases c <;> cases x <;> simp_all
    have : (t.length + 1 + 1 + 1) / 3 = t.length / 3 + 1 := by omega
    simp only [beq_iff_eq]; omega

/-- **Prop 2.1, kernel:** `⌊s/3⌋ ≤ #2(w) ≤ ⌈2s/3⌉` for a triple-free word of length `s`. -/
theorem count_two_bounds (w : List Bool) (h : NoT w) :
    w.length / 3 ≤ w.count true ∧ w.count true ≤ (2 * w.length + 2) / 3 := by
  have h1 := count_NoT true w h
  have h2 := count_NoT false w h
  have h3 : w.count true + w.count false = w.length := by
    clear h h1 h2
    induction w with
    | nil => rfl
    | cons b t ih => cases b <;> simp <;> omega
  omega

/-- The length of the cylinder of the cell `(a, e, w)`: `s + #2(w) + 1[e = 0] + 1[w ends in 1]`. -/
def cellLen (e : Bool) (w : List Bool) : ℕ :=
  w.length + w.count true + (if e then 0 else 1) + (if w.getLast? = some false then 1 else 0)

/-- **Prop 2.1, length window:** every non-null cell (triple-free `w` of length `s ≥ 1`, and
`e = 1` only when `w` starts with `2`) is a cylinder of length in `[l(s), u(s)]`. -/
theorem cellLen_bounds (e : Bool) (w : List Bool) (hw : NoT w) (hs : 1 ≤ w.length)
    (he : e = true → w.head? = some true) :
    lS w.length ≤ cellLen e w ∧ cellLen e w ≤ uS w.length := by
  obtain ⟨h1, h2⟩ := count_two_bounds w hw
  have hlo : 1 ≤ w.count true + (if e then 0 else 1) := by
    cases e
    · simp
    · obtain ⟨b, t, rfl⟩ : ∃ b t, w = b :: t := by
        cases w with
        | nil => simp at hs
        | cons b t => exact ⟨b, t, rfl⟩
      have := he rfl; simp at this; subst this; simp
  have hm : max 1 (w.length / 3) ≤ w.count true + (if e then 0 else 1) := max_le hlo (by split_ifs <;> omega)
  unfold cellLen lS uS
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;> constructor <;> split_ifs <;> omega

/-! ### Remark 1.7: the periodic orbit of `112122` -/

/-- The period `112122`. -/
def M6 : List Bool := [false, false, true, false, true, true]
/-- Its derivative's period `2112`. -/
def M4 : List Bool := [true, false, false, true]

/-- The six cyclic windows of length 4 of `112122`. -/
def cyc4 (w : List Bool) : List (List Bool) :=
  (List.range w.length).map fun i => ((w ++ w).drop i).take 4

/-- **Remark 1.7:** `(112122)^∞` is balanced (three of each letter per period), CR-invariant
(`CR(112122) = 112122`), has one `1212` and no `2121` per period of 6 (so `J = 1/6`), and its
derivative is `(2112)^∞`, whose derivative `2, 11, 22, 11, 22, …` is constantly 2. -/
theorem remark17 :
    M6.count true = 3 ∧ M6.count false = 3 ∧ (M6.map (!·)).reverse = M6 ∧
    (cyc4 M6).count [false, true, false, true] = 1 ∧ (cyc4 M6).count [true, false, true, false] = 0 ∧
    (∀ n, E false ((List.replicate n M4).flatten) = (List.replicate n M6).flatten) ∧
    (∀ n, (List.replicate (n + 1) M4).flatten =
      [true] ++ E false (List.replicate (2 * n + 1) true) ++ [true]) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, E_append, show (false ^^ M4.length.bodd) = false from rfl,
        ih]; rfl
  · intro n
    have hE : ∀ n, E false (List.replicate (2 * n + 1) true) =
        (List.replicate n [false, false, true, true]).flatten ++ [false, false] := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, List.replicate_succ,
          List.replicate_succ, E_cons, E_cons]
        simp only [Bool.not_not]; rw [ih, List.replicate_succ]
        simp [val]
    have hM : ∀ n, (List.replicate (n + 1) M4).flatten =
        true :: ((List.replicate n [false, false, true, true]).flatten ++ [false, false, true]) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]
        simp [M4]
    rw [hM, hE]; simp

/-! ### §4.1 The column group: Lemma 4.1 at every level

Digits are `Bool` (`false` = 1, `true` = 2). `A k g` is `a_g` acting on the first `k` digits:
`a_g(d, w') = (3 − d, a_d^g(w'))`, i.e. `a₁ = σ(a₁, a₂)` and `a₂ = σ(a₁², a₂²)`. -/

/-- `a_g` on the first `k` digits. -/
def A : ℕ → Bool → List Bool → List Bool
  | 0, _, w => w
  | _ + 1, _, [] => []
  | k + 1, g, d :: w => (!d) :: (if g then A k d (A k d w) else A k d w)

/-- `a_g⁻¹` on the first `k` digits. -/
def B : ℕ → Bool → List Bool → List Bool
  | 0, _, w => w
  | _ + 1, _, [] => []
  | k + 1, g, d :: w => (!d) :: (if g then B k (!d) (B k (!d) w) else B k (!d) w)

lemma B_A : ∀ k g w, B k g (A k g w) = w
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | k + 1, g, d :: w => by
    cases g <;> cases d <;> simp [A, B, B_A k]

lemma A_B : ∀ k g w, A k g (B k g w) = w
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | k + 1, g, d :: w => by
    cases g <;> cases d <;> simp [A, B, A_B k]

/-- `a_g` as a permutation of the digit strings (acting on the first `k` digits). -/
def a (k : ℕ) (g : Bool) : Equiv.Perm (List Bool) := ⟨A k g, B k g, B_A k g, A_B k g⟩

/-- The element `(g₁, g₂)` of the stabiliser of the top digit: `g₁` below digit 1, `g₂` below 2. -/
def pr (g₁ g₂ : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | d :: w => d :: (if d then g₂ w else g₁ w)

def pairP (g₁ g₂ : Equiv.Perm (List Bool)) : Equiv.Perm (List Bool) :=
  ⟨pr g₁ g₂, pr g₁.symm g₂.symm, fun w => by cases w with
    | nil => rfl
    | cons d w => cases d <;> simp [pr],
   fun w => by cases w with
    | nil => rfl
    | cons d w => cases d <;> simp [pr]⟩

/-- **Lemma 4.1**, at every level `k + 1`: with `u = a₁⁻¹a₂` and `v = a₂a₁⁻¹`,
`u = (a₁, a₂)`, `v = (a₂, a₁)`, `vu = a₁²` and `(a₂⁻¹a₁²)² = 1`. -/
theorem lemma41 (k : ℕ) :
    (a (k + 1) false)⁻¹ * a (k + 1) true = pairP (a k false) (a k true) ∧
    a (k + 1) true * (a (k + 1) false)⁻¹ = pairP (a k true) (a k false) ∧
    (a (k + 1) true * (a (k + 1) false)⁻¹) * ((a (k + 1) false)⁻¹ * a (k + 1) true) =
      a (k + 1) false ^ 2 ∧
    ((a (k + 1) true)⁻¹ * a (k + 1) false ^ 2) ^ 2 = 1 := by
  set a₁ := a (k + 1) false; set a₂ := a (k + 1) true
  have hu : a₂ = a₁ * pairP (a k false) (a k true) := by
    ext w : 1; cases w with
    | nil => rfl
    | cons d w => cases d <;> rfl
  have hv : a₂ = pairP (a k true) (a k false) * a₁ := by
    ext w : 1; cases w with
    | nil => rfl
    | cons d w => cases d <;> rfl
  have hvu : pairP (a k true) (a k false) * pairP (a k false) (a k true) = a₁ ^ 2 := by
    ext w : 1; cases w with
    | nil => rfl
    | cons d w => cases d <;> rfl
  have h1 : a₁⁻¹ * a₂ = pairP (a k false) (a k true) := by rw [hu]; group
  have h2 : a₂ * a₁⁻¹ = pairP (a k true) (a k false) := by rw [hv]; group
  refine ⟨h1, h2, by rw [h1, h2, hvu], ?_⟩
  -- a₂ a₁⁻² a₂ = v u = a₁², hence (a₂⁻¹ a₁²)² = 1
  have h3 : a₂ * a₁⁻¹ * (a₁⁻¹ * a₂) = a₁ ^ 2 := by rw [h1, h2, hvu]
  have h4 : a₂⁻¹ * a₁ ^ 2 * a₂⁻¹ = a₁⁻¹ * a₁⁻¹ := by
    rw [← h3]; group
  calc (a₂⁻¹ * a₁ ^ 2) ^ 2 = (a₂⁻¹ * a₁ ^ 2 * a₂⁻¹) * a₁ ^ 2 := by simp only [pow_two, mul_assoc]
    _ = 1 := by rw [h4]; group


lemma pairP_mul (g₁ g₂ h₁ h₂ : Equiv.Perm (List Bool)) :
    pairP g₁ g₂ * pairP h₁ h₂ = pairP (g₁ * h₁) (g₂ * h₂) := by
  ext w : 1; cases w with
  | nil => rfl
  | cons d w => cases d <;> rfl

/-- `(g₁, g₂) ↦ (g₁, g₂)` on the two subtrees, as a homomorphism. -/
def pairHom : Equiv.Perm (List Bool) × Equiv.Perm (List Bool) →* Equiv.Perm (List Bool) where
  toFun p := pairP p.1 p.2
  map_one' := by ext w : 1; cases w with
    | nil => rfl
    | cons d w => cases d <;> rfl
  map_mul' p q := (pairP_mul _ _ _ _).symm

/-- `G_k = ⟨a₁, a₂⟩` acting on the first `k` digits. -/
def G (k : ℕ) : Subgroup (Equiv.Perm (List Bool)) := Subgroup.closure {a k false, a k true}

lemma A_length : ∀ k g w, (A k g w).length = w.length
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | k + 1, g, d :: w => by cases g <;> simp [A, A_length k]

/-- **`G_k` is transitive on `{1,2}^k`** (the finite kernel of Prop 4.7). -/
theorem G_transitive : ∀ (k : ℕ) (w w' : List Bool), w.length = k → w'.length = k →
    ∃ g ∈ G k, g w = w'
  | 0, w, w', h, h' => ⟨1, Subgroup.one_mem _, by
      rw [List.length_eq_zero_iff] at h h'; subst h h'; rfl⟩
  | k + 1, w, w', h, h' => by
    obtain ⟨d, x, rfl⟩ : ∃ d x, w = d :: x := by
      cases w with
      | nil => simp at h
      | cons d x => exact ⟨d, x, rfl⟩
    obtain ⟨d', x', rfl⟩ : ∃ d x, w' = d :: x := by
      cases w' with
      | nil => simp at h'
      | cons d x => exact ⟨d, x, rfl⟩
    simp only [List.length_cons, add_left_inj] at h h'
    -- the subgroup `H = ⟨(a₁, a₂), (a₂, a₁)⟩` of pairs maps into `G (k+1)` and projects onto `G k`
    set S : Set (Equiv.Perm (List Bool) × Equiv.Perm (List Bool)) :=
      {(a k false, a k true), (a k true, a k false)}
    set H := Subgroup.closure S
    have hHG : H.map pairHom ≤ G (k + 1) := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨h1, h2, -, -⟩ := lemma41 k
      rcases hp with rfl | rfl
      · show pairP _ _ ∈ G (k + 1); rw [← h1]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
          (Subgroup.subset_closure (by simp))
      · show pairP _ _ ∈ G (k + 1); rw [← h2]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    have hproj : ∀ (i : Bool), ∀ g ∈ G k, ∃ p ∈ H, (if i then p.2 else p.1) = g := by
      intro i g hg
      have : G k ≤ H.map (if i then MonoidHom.snd _ _ else MonoidHom.fst _ _) := by
        rw [MonoidHom.map_closure]; apply (Subgroup.closure_le _).mpr
        intro y hy
        apply Subgroup.subset_closure
        rcases hy with rfl | rfl <;> cases i <;> simp [S]
      obtain ⟨p, hp, rfl⟩ := this hg
      exact ⟨p, hp, by cases i <;> rfl⟩
    -- first move the top digit, then fix the rest inside the subtree
    obtain ⟨f, hf, y, hfy⟩ : ∃ f ∈ G (k + 1), ∃ y, f (d :: x) = d' :: y ∧ y.length = k := by
      by_cases hd : d = d'
      · exact ⟨1, Subgroup.one_mem _, x, by simp [hd], h⟩
      · refine ⟨a (k + 1) false, Subgroup.subset_closure (by simp), A k d x, ?_, (A_length _ _ _).trans h⟩
        show (A (k + 1) false (d :: x)) = _
        simp only [A]; cases d <;> cases d' <;> simp_all
    obtain ⟨g, hg, hgy⟩ := G_transitive k y x' hfy.2 h'
    obtain ⟨p, hp, hpg⟩ := hproj d' g hg
    refine ⟨pairHom p * f, Subgroup.mul_mem _ (hHG ⟨p, hp, rfl⟩) hf, ?_⟩
    rw [Equiv.Perm.mul_apply, hfy.1]
    show pr p.1 p.2 (d' :: y) = _
    simp only [pr]; rw [← hgy, ← hpg]; cases d' <;> rfl


/-- **Length-4 reversal space** (remark after Lemma 1.5): for a stationary (length-3 marginals
consistent on both sides) CR-invariant weight `l` on words of length 4, the reversal-antisymmetric
part `d(w) = l[w] − l[Rw]` is determined by `J = l[1212] − l[2121]`:
`d(1121) = d(2122) = J`, `d(1122) = −J`, `d(1112) = d(1222) = 0` (and `d(1212) = J` by definition,
`d(Rw) = −d(w)`, `d = 0` on palindromes), so it is one-dimensional. -/
theorem reversal4 (l : List Bool → ℝ)
    (hst : ∀ v : List Bool, v.length = 3 → l (false :: v) + l (true :: v) = l (v ++ [false]) + l (v ++ [true]))
    (hcr : ∀ w : List Bool, w.length = 4 → l w = l ((w.map (!·)).reverse)) :
    let J := l [false, true, false, true] - l [true, false, true, false]
    let d := fun w : List Bool => l w - l w.reverse
    d [false, false, true, false] = J ∧ d [true, false, true, true] = J ∧
    d [false, false, true, true] = -J ∧ d [false, false, false, true] = 0 ∧
    d [false, true, true, true] = 0 := by
  intro J d
  have s := fun a b c => hst [a, b, c] rfl
  have r := fun a b c e => hcr [a, b, c, e] rfl
  simp only [List.map, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at s r
  have := s false false false; have := s false false true; have := s false true false
  have := s false true true; have := s true false false; have := s true false true
  have := s true true false; have := s true true true
  have := r false false false true; have := r false false true false; have := r false false true true
  have := r false true false false; have := r false true false true; have := r false true true false
  have := r false true true true; have := r true false false false; have := r true false false true
  have := r true false true false; have := r true false true true; have := r true true false false
  have := r true true false true; have := r true true true false; have := r true true true true
  have := r false false false false; have := r false true true false
  simp only [d, J, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end SH
end Kol
