/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FitErrorLocked
import KolakoskiCore.FitErrorRate
import KolakoskiCore.FCCorC
import KolakoskiCore.RangeF4

/-!
# fit-error-rate §2: the finite lemma

Windows `win n x = K[x+1..x+n]` (cuts `x`), the sets `E_j` of `(n+1)`-words at cuts below
`U_j − 1`, `U_{j+1} = P(U_j)`.

* `cert`: the certificate. If every `(n+1)`-word at a cut below `P(M) − 1` already occurs below
  `M − 1`, and there is no conflict among cuts below `P(M)`, then length `n` is globally locked
  (`OnePhase n`).
* `new_words`: the count. A new pair in `E_{j+1} \ E_j` yields `⌊n/8⌋` distinct words of
  `E_j \ E_{j−2}`, given no conflict below `U_j` and Carpi's cube-freeness of `K` ([Ca], as the
  hypothesis `CubeFree`).
* `finite_lemma`: (5). No conflict below `U_H` gives either a global lock or
  `(H − 2)⌊n/8⌋ ≤ 2|E_{H−1}|`.
-/

namespace Kol.FER

open Kol Kol.NAT Finset

/-- [Ca] Carpi: `K` contains no cube `u u u` with `u` nonempty. -/
def CubeFree : Prop :=
  ∀ a d : ℕ, 0 < d → seg a (a + 3 * d) ≠ seg a (a + d) ++ seg a (a + d) ++ seg a (a + d)

/-! ### Windows -/

lemma seg_getElem {a b i : ℕ} (h : i < (seg a b).length) : (seg a b)[i] = k (a + i) := by
  rw [← List.getD_eq_getElem _ false h]
  exact Kol.FC.seg_getD (by rw [length_seg] at h; omega)

lemma win_take (n a : ℕ) : (win (n + 1) a).take n = win n a := by
  rw [win, win, show a + (n + 1) = (a + n) + 1 by ring, seg_snoc (by omega),
    List.take_append_of_le_length (by rw [length_seg]; omega),
    List.take_of_length_le (by rw [length_seg]; omega)]

lemma win_drop {L s a : ℕ} (hs : s ≤ L) : (win L a).drop s = win (L - s) (a + s) := by
  rw [win, win, ← seg_append (show a ≤ a + s by omega) (show a + s ≤ a + L by omega),
    List.drop_append_of_le_length (by rw [length_seg]; omega),
    List.drop_of_length_le (by rw [length_seg]; omega), List.nil_append,
    show a + s + (L - s) = a + L by omega]

lemma win_next (n a : ℕ) : (win (n + 1) a).drop 1 = win n (a + 1) := by
  rw [win_drop (by omega), Nat.add_sub_cancel]

lemma k_eq_of_win {L a b : ℕ} (hL : 0 < L) (h : win L a = win L b) : k a = k b := by
  have h1 := head_win hL a; rw [h, head_win hL b] at h1; exact (Option.some.inj h1).symm

lemma win_in {x y r m : ℕ} (h : x + r + m ≤ y) : win m (x + r) = ((seg x y).drop r).take m := by
  rw [win, seg_sub (x := x) (y := y) (by omega) (by omega) h]; simp

/-- Equal windows of equal starting parity expand to equal windows: the window of length `m`
at offset `r` in the expansion of `win L a`, when it fits. -/
lemma win_expand {L a b r m : ℕ} (hw : win L a = win L b) (hp : a.bodd = b.bodd)
    (hr : r + m ≤ P (a + L) - P a) :
    win m (P a + r) = win m (P b + r) := by
  have hE : seg (P a) (P (a + L)) = seg (P b) (P (b + L)) := by
    rw [← E_seg (by omega), ← E_seg (by omega), hp]; exact congrArg _ hw
  have hlen : P (a + L) - P a = P (b + L) - P b := by
    have := congrArg List.length hE; rwa [length_seg, length_seg] at this
  have ha := P_mono (show a ≤ a + L by omega)
  have hb := P_mono (show b ≤ b + L by omega)
  rw [win_in (y := P (a + L)) (by omega), win_in (y := P (b + L)) (by omega), hE]

lemma lt_P_self {x : ℕ} (hx : 3 ≤ x) : x < P x := by
  have := Kol.FC.run_grow 0 x; simp only [zero_add, P_zero, Nat.sub_zero] at this; omega

lemma P_pred_le {M : ℕ} (hM : 1 ≤ M) : P (M - 1) + 1 ≤ P M := by
  have := P_succ (M - 1); rw [Nat.sub_add_cancel hM] at this
  have := val_pos (k (M - 1)); omega

lemma val_le_two (b : Bool) : val b ≤ 2 := by cases b <;> simp [val]

/-! ### The certificate -/

/-- **The certificate.** If the `(n+1)`-words at cuts below `P(M) − 1` all occur below `M − 1`,
and no two cuts below `P(M)` of opposite parity carry the same `n`-window, then no two cuts of
`K` of opposite parity do. -/
theorem cert {n M : ℕ} (hn : 2 ≤ n) (hM : 4 ≤ M)
    (hnc : ∀ a b, a < P M → b < P M → win n a = win n b → a.bodd = b.bodd)
    (heq : ∀ x, x < P M - 1 → ∃ z, z < M - 1 ∧ win (n + 1) z = win (n + 1) x) :
    OnePhase n := by
  have hPM := le_P M
  have good : ∀ x, ∃ z, z < M - 1 ∧ win (n + 1) z = win (n + 1) x ∧ z.bodd = x.bodd := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
    rcases Nat.lt_or_ge x (M - 1) with hx | hx
    · exact ⟨x, hx, rfl, rfl⟩
    obtain ⟨y, hy1, hy2⟩ := exists_run x
    have hyx : y < x := by
      by_contra hc
      have := P_mono (show x ≤ y by omega)
      have := lt_P_self (show 3 ≤ x by omega)
      omega
    obtain ⟨z, hz, hzw, hzp⟩ := ih y hyx
    obtain ⟨z1, hz1, hz1w, hz1p⟩ := ih (x - 1) (by omega)
    have hky : x < P y + val (k y) := by rw [← P_succ]; exact hy2
    have hkz : k z = k y := k_eq_of_win (by omega) hzw
    have hroom : (x - P y) + (n + 1) ≤ P (y + (n + 1)) - P y := by
      have := Kol.FC.run_grow y (n + 1)
      have := val_le_two (k y)
      have : 1 ≤ (n + 1) / 3 := by omega
      omega
    have hw : win (n + 1) (P z + (x - P y)) = win (n + 1) x := by
      have := win_expand hzw hzp (r := x - P y) (m := n + 1) (by
        have := win_expand hzw hzp (r := 0) (m := 0) (by omega)
        have hE : seg (P z) (P (z + (n + 1))) = seg (P y) (P (y + (n + 1))) := by
          rw [← E_seg (by omega), ← E_seg (by omega), hzp]; exact congrArg _ hzw
        have := congrArg List.length hE
        rw [length_seg, length_seg] at this
        omega)
      rw [this, Nat.add_sub_cancel' hy1]
    have hx' : P z + (x - P y) < P M - 1 := by
      have h1 : P z + (x - P y) < P (z + 1) := by rw [P_succ, hkz]; omega
      have h2 := P_mono (show z + 1 ≤ M - 1 by omega)
      have h3 := P_pred_le (show 1 ≤ M by omega)
      omega
    obtain ⟨z', hz', hz'w⟩ := heq _ hx'
    refine ⟨z', hz', hz'w.trans hw, ?_⟩
    -- parities: through the occurrence `z1 + 1` of the window at `x`
    have e1 : win n (z1 + 1) = win n x := by
      rw [← win_next, hz1w, win_next, Nat.sub_add_cancel (by omega)]
    have e2 : win n (P z + (x - P y)) = win n x := by rw [← win_take, hw, win_take]
    have e3 : win n z' = win n (P z + (x - P y)) := by rw [← win_take, hz'w, win_take]
    have p1 := hnc z' _ (by omega) (by omega) e3
    have p2 := hnc _ (z1 + 1) (by omega) (by omega) (e2.trans e1.symm)
    have p3 : (z1 + 1).bodd = x.bodd := by
      rw [Nat.bodd_succ, hz1p, ← Nat.bodd_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [p1, p2, p3]
  intro a a' h
  obtain ⟨z, hz, hzw, hzp⟩ := good a
  obtain ⟨z', hz', hz'w, hz'p⟩ := good a'
  have e : win n z = win n z' := by rw [← win_take, hzw, win_take, h, ← win_take, ← hz'w, win_take]
  rw [← hzp, ← hz'p]
  exact hnc z z' (by omega) (by omega) e

/-! ### The count of new words -/

/-- The words `E(B) = {win (n+1) x : x < B − 1}`. -/
noncomputable def Ew (n B : ℕ) : Finset (List Bool) := (range (B - 1)).image (win (n + 1))

lemma mem_Ew {n B : ℕ} {w : List Bool} : w ∈ Ew n B ↔ ∃ x, x < B - 1 ∧ win (n + 1) x = w := by
  simp [Ew]

/-- **The count.** Let `a ≥ 8n`, `c = P(a)`, `b = P(c)` (three consecutive epochs). If the
`(n+1)`-word at a cut `x < P(b) − 1` is not in `E(b)`, and there is no conflict below `b`, then
`E(b) \ E(a)` has at least `⌊n/8⌋` elements. -/
theorem new_words (hcube : CubeFree) {n a x : ℕ} (hn : 16 ≤ n) (ha : 8 * n ≤ a)
    (hnc : ∀ u v, u < P (P a) → v < P (P a) → win n u = win n v → u.bodd = v.bodd)
    (hx : x < P (P (P a)) - 1) (hnew : win (n + 1) x ∉ Ew n (P (P a))) :
    n / 8 ≤ (Ew n (P (P a)) \ Ew n a).card := by
  set c := P a with hc
  set b := P c with hb
  have hca : a + a / 3 ≤ c := by
    have := Kol.FC.run_grow 0 a; simp only [zero_add, P_zero, Nat.sub_zero] at this; omega
  have hbc : c ≤ b := le_P c
  obtain ⟨y, hy1, hy2⟩ := exists_run x
  have hky : x < P y + val (k y) := by rw [← P_succ]; exact hy2
  have hyb : y < b := by
    by_contra hc'
    have := P_mono (show b ≤ y by omega)
    omega
  have hyc : c - 1 ≤ y := by
    by_contra hc'
    have h1 := P_mono (show y + 1 ≤ c - 1 by omega)
    have h2 := P_pred_le (show 1 ≤ c by omega)
    exact hnew (mem_Ew.2 ⟨x, by omega, rfl⟩)
  -- the map `s ↦ win (n+1) (y − s)` on `[1, n/8]`
  have hmaps : ∀ s ∈ Icc 1 (n / 8), win (n + 1) (y - s) ∈ Ew n b \ Ew n a := by
    intro s hs
    rw [mem_Icc] at hs
    rw [mem_sdiff]
    refine ⟨mem_Ew.2 ⟨y - s, by omega, rfl⟩, fun hm => ?_⟩
    obtain ⟨z, hz, hzw⟩ := mem_Ew.1 hm
    set v := z + s with hv
    -- equal parity
    have hpz : z.bodd = (y - s).bodd :=
      hnc z (y - s) (by omega) (by omega) (by rw [← win_take, hzw, win_take])
    have hpv : v.bodd = y.bodd := by
      rw [hv, Nat.bodd_add, hpz, ← Nat.bodd_add, Nat.sub_add_cancel (by omega)]
    -- equal suffixes
    have hsuf : win (n + 1 - s) v = win (n + 1 - s) y := by
      have := congrArg (fun w => w.drop s) hzw
      rw [win_drop (by omega), win_drop (by omega), Nat.sub_add_cancel (by omega)] at this
      exact this
    have hkv : k v = k y := k_eq_of_win (by omega) hsuf
    have hroom : (x - P y) + (n + 1) ≤ P (v + (n + 1 - s)) - P v := by
      have g := Kol.FC.run_grow v (n + 1 - s)
      have := suffix_room hn hs.2
      have := val_le_two (k y)
      omega
    have hw := win_expand hsuf hpv (r := x - P y) (m := n + 1) hroom
    rw [Nat.add_sub_cancel' hy1] at hw
    have hvc : v + 1 ≤ c - 1 := by
      have : n / 8 ≤ a / 3 := by omega
      omega
    have h1 : P v + (x - P y) < P (v + 1) := by rw [P_succ, hkv]; omega
    have h2 := P_mono hvc
    have h3 := P_pred_le (show 1 ≤ c by omega)
    exact hnew (mem_Ew.2 ⟨P v + (x - P y), by omega, hw⟩)
  have hinj : Set.InjOn (fun s => win (n + 1) (y - s)) (Icc 1 (n / 8) : Set ℕ) := by
    intro s hs s' hs' he
    simp only [coe_Icc, Set.mem_Icc] at hs hs'
    simp only at he
    by_contra hne
    -- wlog `s < s'`
    have key : ∀ s s', 1 ≤ s → s < s' → s' ≤ n / 8 →
        win (n + 1) (y - s) = win (n + 1) (y - s') → False := by
      intro s s' h1 h2 h3 he
      set d := s' - s
      obtain ⟨l, hl⟩ : ∃ l, l = seg (y - s') (y - s + (n + 1)) := ⟨_, rfl⟩
      have hlen : l.length = n + 1 + d := by rw [hl, length_seg]; omega
      have hper : ∀ i (h : i + d < l.length), l[i] = l[i + d] := by
        intro i h
        subst hl
        rw [seg_getElem, seg_getElem]
        have := congrArg (fun w : List Bool => w[i]?) he
        simp only [win, Kol.RO.seg_get _ _ _ (show i < n + 1 by omega)] at this
        have := Option.some.inj this
        rw [show y - s' + (i + d) = y - s + i by omega, this]
      have hcube3 := cube_of_period l (by rw [hlen]; omega) hper
      have e1 : l.take (3 * d) = seg (y - s') (y - s' + 3 * d) := by
        rw [seg_sub (x := y - s') (y := y - s + (n + 1)) (x' := y - s') (y' := y - s' + 3 * d)
          le_rfl (by omega) (by omega), ← hl]; simp
      have e2 : l.take d = seg (y - s') (y - s' + d) := by
        rw [seg_sub (x := y - s') (y := y - s + (n + 1)) (x' := y - s') (y' := y - s' + d)
          le_rfl (by omega) (by omega), ← hl]; simp
      rw [e1, e2] at hcube3
      exact hcube (y - s') d (by omega) hcube3
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key s s' hs.1 h hs'.2 he
    · exact key s' s hs'.1 h hs.2 he.symm
  have := card_le_card_of_injOn _ hmaps hinj
  simpa using this

/-! ### The finite lemma (5) -/

lemma Ew_mono (n : ℕ) {B B' : ℕ} (h : B ≤ B') : Ew n B ⊆ Ew n B' := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := mem_Ew.1 hw
  exact mem_Ew.2 ⟨x, by omega, rfl⟩

/-- The epochs `U₀ = 8n`, `U_{j+1} = P(U_j)`. -/
def U (n : ℕ) : ℕ → ℕ
  | 0 => 8 * n
  | j + 1 => P (U n j)

lemma U_mono (n : ℕ) : Monotone (U n) :=
  monotone_nat_of_le_succ fun j => le_P (U n j)

lemma U_ge (n j : ℕ) : 8 * n ≤ U n j := U_mono n (Nat.zero_le j)

/-- **Finite lemma (5).** If no two cuts below `U_H` of opposite parity carry the same
`n`-window, then either length `n` is locked in all of `K`, or
`(H − 2)⌊n/8⌋ ≤ 2|E_{H−1}| ≤ 2|E_H|`. The first alternative is certified by one equality
`E_{j+1} ⊆ E_j` (`2 ≤ j < H`). -/
theorem finite_lemma (hcube : CubeFree) {n H : ℕ} (hn : 16 ≤ n)
    (hnc : ∀ a b, a < U n H → b < U n H → win n a = win n b → a.bodd = b.bodd) :
    OnePhase n ∨
      ((H - 2) * (n / 8) ≤ 2 * (Ew n (U n (H - 1))).card ∧
        (Ew n (U n (H - 1))).card ≤ (Ew n (U n H)).card) := by
  by_cases hc : ∃ j, 2 ≤ j ∧ j < H ∧ Ew n (U n (j + 1)) ⊆ Ew n (U n j)
  · obtain ⟨j, -, hj, hsub⟩ := hc
    left
    have hUj : U n (j + 1) ≤ U n H := U_mono n (by omega)
    refine cert (M := U n j) (by omega) (by have := U_ge n j; omega)
      (fun a b ha hb => hnc a b (by simp only [U] at hUj; omega) (by simp only [U] at hUj; omega))
      (fun x hx => ?_)
    have : win (n + 1) x ∈ Ew n (U n j) := hsub (mem_Ew.2 ⟨x, by simpa [U] using hx, rfl⟩)
    exact mem_Ew.1 this
  · push Not at hc
    right
    refine ⟨?_, card_le_card (Ew_mono n (U_mono n (by omega)))⟩
    apply birth_count (fun j => Ew n (U n j)) (fun i j h => Ew_mono n (U_mono n h))
    intro j hj2 hjH
    obtain ⟨w, hw, hwn⟩ := not_subset.1 (hc j hj2 hjH)
    obtain ⟨x, hx, rfl⟩ := mem_Ew.1 hw
    have eU : ∀ i, U n (i + 1) = P (U n i) := fun i => rfl
    have ej : j = (j - 2) + 2 := by omega
    have hUj1 : U n (j + 1) ≤ U n H := U_mono n (by omega)
    have h := new_words hcube hn (U_ge n (j - 2)) (x := x) ?_ ?_ ?_
    · simpa [← eU, ← ej] using h
    · intro u v hu hv
      rw [← eU, ← eU, ← ej] at hu hv
      have := U_mono n (show j ≤ H by omega)
      exact hnc u v (by omega) (by omega)
    · rw [← eU, ← eU, ← eU, ← ej]; exact hx
    · rw [← eU, ← eU, ← ej]; exact hwn

end Kol.FER
