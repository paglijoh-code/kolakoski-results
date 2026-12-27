import KolakoskiCore.SingleAge

/-!
# Anchor-equivalence bookkeeping (public note `results/measures/keane-criteria`, Lemma B.1)

The finite, word-level half of the anchor claim. Conventions: cuts from 0, `true` = letter 2,
`keyK n x = k x :: phs n x`, `u r = P^[r] 2`, so the `(2,1^h)` tile at the fixed cut `1` spells
`K[1, u_h)`.

`anchor_word`. If `(2,1^h,0)` occurs as a typed key at depth `h+2`, i.e.
`keyK (h+1) i = true :: (1^h ++ [0])`, then:
1. `K[Pʰ i, Pʰ (i+1)) = K[1, u_h)`, a word of length `u_h − 1`, at an **even** start `Pʰ i ≥ 2`,
   while the copy at cut `1` has odd start;
2. `K[P^{h+1} i, P^{h+1} (i+1))` is the **complement** of `K[1, u_{h+1})`, of length
   `u_{h+1} − 1`.

No measure theory is involved.
-/

namespace Kol

open List

lemma P_one_ab : P 1 = 1 := by rw [P_succ, P_zero]; rfl

lemma iter_P_one (n : ℕ) : P^[n] 1 = 1 := Function.iterate_fixed P_one_ab n

lemma phs_one (n : ℕ) : phs n 1 = replicate n true := by
  simp [phs, iter_P_one, List.map_const']

lemma keyK_one (n : ℕ) : keyK n 1 = true :: replicate n true := by
  simp [keyK, phs_one]; decide

lemma seg_one_two : seg 1 2 = [true] := by rw [seg_single]; decide

/-- The anchor tile: the `(2,1^h)` tile at cut 1 spells `K[1, u_h)`. -/
lemma tile_one (h : ℕ) : Wf [true] (replicate h true) = seg 1 (u h) := by
  have := Wf_seg h (show 1 ≤ 2 by omega)
  rw [phs_one, iter_P_one, seg_one_two] at this
  exact this

lemma length_seg_one (h : ℕ) : (seg 1 (u h)).length = u h - 1 := length_seg _ _

/-- The key `(2,1^h,0)` at depth `h+2`, as a list. -/
def anchorKey (h : ℕ) : List Bool := true :: (replicate h true ++ [false])

#guard (List.range 5).all fun h =>
  (List.range 3000).any fun i => keyK (h + 1) i == anchorKey h
#guard (List.range 4).all fun h => (List.range 3000).all fun i =>
  keyK (h + 1) i != anchorKey h ||
    (seg (P^[h] i) (P^[h] (i + 1)) == seg 1 (u h) && !(P^[h] i).bodd &&
      seg (P^[h + 1] i) (P^[h + 1] (i + 1)) == (seg 1 (u (h + 1))).map (!·))

/-- **Anchor bookkeeping.** A typed key `(2,1^h,0)` at depth `h+2` gives the tail prefix
`K[1,u_h)` at an even start, and the complement of `K[1,u_{h+1})` as a factor. -/
theorem anchor_word (h i : ℕ) (hk : keyK (h + 1) i = anchorKey h) :
    seg (P^[h] i) (P^[h] (i + 1)) = seg 1 (u h) ∧ (P^[h] i).bodd = false ∧ 2 ≤ P^[h] i ∧
      seg (P^[h + 1] i) (P^[h + 1] (i + 1)) = (seg 1 (u (h + 1))).map (!·) ∧
      (seg 1 (u h)).length = u h - 1 ∧ (seg 1 (u (h + 1))).length = u (h + 1) - 1 := by
  simp only [keyK, anchorKey, List.cons.injEq] at hk
  obtain ⟨hki, hph⟩ := hk
  rw [phs_snoc] at hph
  have hlen : (phs h i).length = (replicate h true).length := by simp [length_phs]
  obtain ⟨hph1, hph2⟩ := List.append_inj hph hlen
  simp only [List.cons.injEq, and_true] at hph2
  have hseg : seg i (i + 1) = [true] := by rw [seg_single, hki]
  have w1 : seg (P^[h] i) (P^[h] (i + 1)) = seg 1 (u h) := by
    rw [← Wf_seg h (Nat.le_succ i), hseg, hph1, tile_one]
  have hodd : (P^[h] i).bodd = false := hph2
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · simp [k_zero] at hki
    · exact hp
  have hge : 1 ≤ P^[h] i := by
    have := (Monotone.iterate P_mono h) hi1
    rwa [iter_P_one] at this
  have hne : P^[h] i ≠ 1 := by intro e; rw [e] at hodd; simp at hodd
  refine ⟨w1, hodd, by omega, ?_, length_seg_one h, length_seg_one (h + 1)⟩
  have e1 := Wf_seg (h + 1) (Nat.le_succ i)
  rw [hseg, phs_snoc, hph1, hph2, Wf_snoc] at e1
  have e2 := Wf_seg (h + 1) (show 1 ≤ 2 by omega)
  rw [phs_one, iter_P_one, replicate_succ', Wf_snoc, seg_one_two] at e2
  rw [← e1, show (u (h + 1)) = P^[h + 1] 2 from rfl, ← e2, show false = !true from rfl,
    E_not_map]

lemma seg_split3 {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    seg a d = seg a b ++ seg b c ++ seg c d := by
  rw [seg_append h1 h2, seg_append (h1.trans h2) h3]

/-- **Complements of tail words.** Under the anchor key, every factor `K[a,b)` with
`1 ≤ a ≤ b ≤ u_{h+1}` occurs complemented in K, at the explicit start
`P^{h+1} i + (a − 1)`. -/
theorem anchor_compl (h i : ℕ) (hk : keyK (h + 1) i = anchorKey h) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ u (h + 1)) :
    seg (P^[h + 1] i + (a - 1)) (P^[h + 1] i + (b - 1)) = (seg a b).map (!·) := by
  obtain ⟨-, -, -, hw, -, hl⟩ := anchor_word h i hk
  set s := P^[h + 1] i
  set t := P^[h + 1] (i + 1)
  set U := u (h + 1)
  have hst : t - s = U - 1 := by
    have := congrArg List.length hw
    rw [List.length_map, length_seg, hl] at this; exact this
  have hst' : s ≤ t := (Monotone.iterate P_mono (h + 1)) (Nat.le_succ i)
  have e1 := seg_split3 (show s ≤ s + (a - 1) by omega) (show s + (a - 1) ≤ s + (b - 1) by omega)
    (show s + (b - 1) ≤ t by omega)
  have e2 := seg_split3 ha hab hb
  rw [e1, e2, List.map_append, List.map_append] at hw
  have l1 : (seg s (s + (a - 1)) ++ seg (s + (a - 1)) (s + (b - 1))).length =
      ((seg 1 a).map (!·) ++ (seg a b).map (!·)).length := by
    simp only [List.length_append, List.length_map, length_seg]; omega
  obtain ⟨hw1, -⟩ := List.append_inj hw l1
  have l2 : (seg s (s + (a - 1))).length = ((seg 1 a).map (!·)).length := by
    simp only [List.length_map, length_seg]; omega
  exact (List.append_inj hw1 l2).2

end Kol
