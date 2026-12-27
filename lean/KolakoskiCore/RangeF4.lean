import KolakoskiCore.Kseq

/-!
# F4: the factor complexity of K is at most 64 ℓ⁵

Published note `discrepancy/range-theorem`, §1, F4. The proof follows the note:

1. **Growth.** K has no factor 111 (`no_111`), so `t` consecutive letters contain at least
   `(t − 2)/3` twos (`count_true_seg`), and for `x ≤ y`, `3 (P y − P x) + 2 ≥ 4 (y − x)` (`P_growth`).
   Iterating: `3^s (Pˢ y − Pˢ x − 2) ≥ 4^s (y − x − 2)` (`iter_growth`).
2. **Covering word.** With `ℓ·3^s ≤ 4^s`, every factor `K[n, n+ℓ)` lies in the `s`-fold expansion
   of the 4 letters `K[a, a+4)`, where `Pˢ a ≤ n < Pˢ(a+1)` (`Wf_seg`).
3. **Counting.** The factor is fixed by the 4 letters, the `s` phases `phs s a`, and the offset
   `n − Pˢ a < 2^s`. So `p(ℓ) ≤ 16 · 4^s ≤ 64 ℓ⁵` for the least such `s`.

Indexing is 0-based: `seg n (n + ℓ)` is the length-`ℓ` factor starting at position `n`.
-/

namespace Kol

open List

/-! ### No 111 -/

lemma k_mem_seg {a i b : ℕ} (h1 : a ≤ i) (h2 : i < b) : k i ∈ seg a b := by
  rw [← seg_append h1 h2.le, seg_cons h2]; simp

lemma P_lt_succ (c : ℕ) : P c < P (c + 1) := by rw [P_succ]; have := val_pos (k c); omega

lemma P_succ_le (c : ℕ) : P (c + 1) ≤ P c + 2 := by rw [P_succ]; cases k c <;> simp [val]

/-- The run containing position `j`. -/
lemma exists_run (j : ℕ) : ∃ c, P c ≤ j ∧ j < P (c + 1) := by
  have hex : ∃ c, j < P (c + 1) := ⟨j, by have := le_P (j + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | c
  · simp [P_zero]
  · have := Nat.find_min hex (show c < Nat.find hex by omega)
    omega

lemma k_run {c i : ℕ} (h1 : P c ≤ i) (h2 : i < P (c + 1)) : k i = c.bodd := by
  have := k_mem_seg h1 h2
  rw [seg_run] at this
  exact eq_of_mem_replicate this

/-- **No 111.** Among three consecutive letters of K there is a 2. -/
lemma no_111 (j : ℕ) : k j = true ∨ k (j + 1) = true ∨ k (j + 2) = true := by
  obtain ⟨c, h1, h2⟩ := exists_run j
  have hj := k_run h1 h2
  have h3 := P_succ_le c
  have hn : k (P (c + 1)) = !c.bodd := by rw [k_P]; simp [Nat.bodd_succ]
  by_cases h : j + 1 < P (c + 1)
  · have e : P (c + 1) = j + 2 := by omega
    rw [e] at hn
    cases hb : c.bodd <;> simp_all
  · have e : P (c + 1) = j + 1 := by omega
    rw [e] at hn
    cases hb : c.bodd <;> simp_all

lemma seg_snoc3 (a t : ℕ) :
    seg a (a + t + 3) = seg a (a + t) ++ [k (a + t), k (a + t + 1), k (a + t + 2)] := by
  rw [show a + t + 3 = a + t + 2 + 1 by omega, seg_snoc (by omega),
    show a + t + 2 = a + t + 1 + 1 by omega, seg_snoc (by omega), seg_snoc (by omega)]
  simp

/-- `t` consecutive letters of K contain at least `(t − 2)/3` twos. -/
lemma count_true_seg (a t : ℕ) : t ≤ 3 * (seg a (a + t)).count true + 2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 3 with h | h
    · omega
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show 3 + t' = t' + 3 by omega, ← add_assoc, seg_snoc3, count_append]
      have := ih t' (by omega)
      have h3 : 1 ≤ [k (a + t'), k (a + t' + 1), k (a + t' + 2)].count true := by
        rcases no_111 (a + t') with e | e | e <;> simp [count_cons, e] <;> split_ifs <;> omega
      omega

lemma P_eq_add {a b : ℕ} (h : a ≤ b) : P b = P a + valsum (seg a b) := by
  simp only [P]; rw [← pre_append_seg h, valsum_append]

/-- **Growth under expansion**, F4 step 1: `t' − 2 ≥ (4/3)(t − 2)`. -/
lemma P_growth {x y : ℕ} (h : x ≤ y) : 4 * (y - x) ≤ 3 * (P y - P x) + 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := P_eq_add h
  have c := count_true_seg x t
  rw [valsum_eq, length_seg] at e
  omega

lemma P_sub_le {x y : ℕ} (h : x ≤ y) : P y - P x ≤ 2 * (y - x) := by
  have e := P_eq_add h
  have := valsum_le (seg x y)
  rw [length_seg] at this
  omega

lemma iter_growth (s : ℕ) {x y : ℕ} (h : x ≤ y) :
    (4 : ℤ) ^ s * ((y : ℤ) - x - 2) ≤ 3 ^ s * (((P^[s] y : ℕ) : ℤ) - (P^[s] x : ℕ) - 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hm := P_iter_mono s h
    have g := P_growth hm
    have g' : (4 : ℤ) * (((P^[s] y : ℕ) : ℤ) - (P^[s] x : ℕ) - 2) ≤
        3 * (((P (P^[s] y) : ℕ) : ℤ) - (P (P^[s] x) : ℕ) - 2) := by
      have := P_mono hm
      omega
    have p3 : (0 : ℤ) ≤ 3 ^ s := by positivity
    calc (4 : ℤ) ^ (s + 1) * ((y : ℤ) - x - 2) = 4 * (4 ^ s * ((y : ℤ) - x - 2)) := by ring
      _ ≤ 4 * (3 ^ s * (((P^[s] y : ℕ) : ℤ) - (P^[s] x : ℕ) - 2)) := by linarith
      _ = 3 ^ s * (4 * (((P^[s] y : ℕ) : ℤ) - (P^[s] x : ℕ) - 2)) := by ring
      _ ≤ 3 ^ s * (3 * (((P (P^[s] y) : ℕ) : ℤ) - (P (P^[s] x) : ℕ) - 2)) :=
          mul_le_mul_of_nonneg_left g' p3
      _ = _ := by ring

lemma iter_sub_le (s : ℕ) {x y : ℕ} (h : x ≤ y) : P^[s] y - P^[s] x ≤ 2 ^ s * (y - x) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    have := P_sub_le (P_iter_mono s h)
    calc _ ≤ 2 * (P^[s] y - P^[s] x) := this
      _ ≤ 2 * (2 ^ s * (y - x)) := by omega
      _ = _ := by ring

lemma iter_zero (s : ℕ) : P^[s] 0 = 0 := Function.iterate_fixed P_zero s

/-- The depth-`s` ancestor of position `n`. -/
lemma exists_anc (s n : ℕ) : ∃ a, P^[s] a ≤ n ∧ n < P^[s] (a + 1) := by
  have hex : ∃ a, n < P^[s] (a + 1) := ⟨n, by have := le_P_iter s (n + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | a
  · simp [iter_zero]
  · have := Nat.find_min hex (show a < Nat.find hex by omega)
    omega

/-- A factor read off a longer segment that contains it. -/
lemma seg_window {p q n ℓ : ℕ} (h1 : p ≤ n) (h2 : n + ℓ ≤ q) :
    seg n (n + ℓ) = ((seg p q).drop (n - p)).take ℓ := by
  have hq := pre_take h2
  simp only [seg, drop_drop, show p + (n - p) = n by omega]
  rw [hq, drop_take, show n + ℓ - n = ℓ by omega]

lemma ofFn_seg (a t : ℕ) : ofFn (fun i : Fin t => k (a + i)) = seg a (a + t) := by
  induction t with
  | zero => simp [seg_self]
  | succ t ih =>
    rw [ofFn_succ']
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← add_assoc, seg_snoc (by omega)]
    simp

lemma ofFn_phs (s a : ℕ) : ofFn (fun i : Fin s => (P^[i] a).bodd) = phs s a := by
  apply ext_getElem
  · simp [length_phs]
  · intro i h1 h2; simp [phs]

/-! ### The count -/

lemma exists_scale (ℓ : ℕ) : ∃ s, ℓ * 3 ^ s ≤ 4 ^ s := by
  have bern : ∀ s, (s + 3) * 3 ^ s ≤ 3 * 4 ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, pow_succ]; nlinarith [pow_pos (show 0 < 3 by norm_num) s]
  refine ⟨3 * ℓ, ?_⟩
  have := bern (3 * ℓ)
  nlinarith [pow_pos (show 0 < 3 by norm_num) (3 * ℓ)]

lemma scale_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 16 * 4 ^ Nat.find (exists_scale ℓ) ≤ 64 * ℓ ^ 5 := by
  rcases h : Nat.find (exists_scale ℓ) with _ | n
  · simp; nlinarith [Nat.one_le_pow 5 ℓ hℓ]
  · have hmin : ¬ ℓ * 3 ^ n ≤ 4 ^ n := Nat.find_min (exists_scale ℓ) (show n < Nat.find _ by omega)
    have h1 : 4 ^ n < ℓ * 3 ^ n := by omega
    have h2 : (4 ^ n) ^ 5 < (ℓ * 3 ^ n) ^ 5 := Nat.pow_lt_pow_left h1 (by norm_num)
    have h3 : 4 ^ n * (3 ^ n) ^ 5 ≤ (4 ^ n) ^ 5 := by
      have : (4 * 3 ^ 5) ^ n ≤ (4 ^ 5) ^ n := Nat.pow_le_pow_left (by norm_num) n
      calc 4 ^ n * (3 ^ n) ^ 5 = 4 ^ n * (3 ^ 5) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm n 5]
        _ = (4 * 3 ^ 5) ^ n := (mul_pow _ _ _).symm
        _ ≤ (4 ^ 5) ^ n := this
        _ = (4 ^ n) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h4 : 4 ^ n * (3 ^ n) ^ 5 < ℓ ^ 5 * (3 ^ n) ^ 5 :=
      lt_of_le_of_lt h3 (by rwa [mul_pow] at h2)
    have h5 : 4 ^ n < ℓ ^ 5 := Nat.lt_of_mul_lt_mul_right h4
    rw [pow_succ]; linarith

/-- **F4.** The number of distinct length-`ℓ` factors of K is at most `64 ℓ⁵`. Factors are
counted among the first `N` starting positions, for every `N`. -/
theorem F4 (ℓ N : ℕ) (hℓ : 1 ≤ ℓ) :
    ((Finset.range N).image fun n => seg n (n + ℓ)).card ≤ 64 * ℓ ^ 5 := by
  set s := Nat.find (exists_scale ℓ)
  have hs : ℓ * 3 ^ s ≤ 4 ^ s := Nat.find_spec (exists_scale ℓ)
  let g : (Fin 4 → Bool) × (Fin s → Bool) × Fin (2 ^ s) → List Bool :=
    fun p => ((Wf (ofFn p.1) (ofFn p.2.1)).drop p.2.2).take ℓ
  have hsub : ((Finset.range N).image fun n => seg n (n + ℓ)) ⊆ Finset.univ.image g := by
    intro w hw
    simp only [Finset.mem_image, Finset.mem_range] at hw
    obtain ⟨n, -, rfl⟩ := hw
    obtain ⟨a, ha1, ha2⟩ := exists_anc s n
    have hoff : n - P^[s] a < 2 ^ s := by
      have := iter_sub_le s (show a ≤ a + 1 by omega); simp at this; omega
    have hgrow := iter_growth s (show a + 1 ≤ a + 4 by omega)
    have hfar : n + ℓ ≤ P^[s] (a + 4) := by
      have e : ((a + 4 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ) - 2 = 1 := by push_cast; ring
      rw [e, mul_one] at hgrow
      have hs' : (ℓ : ℤ) * 3 ^ s ≤ 4 ^ s := by exact_mod_cast hs
      have h3 : (0 : ℤ) < 3 ^ s := by positivity
      have : (ℓ : ℤ) ≤ ((P^[s] (a + 4) : ℕ) : ℤ) - (P^[s] (a + 1) : ℕ) - 2 := by
        by_contra hc; push Not at hc; nlinarith
      omega
    refine Finset.mem_image.mpr ⟨(fun i => k (a + i), fun i => (P^[i] a).bodd, ⟨_, hoff⟩),
      Finset.mem_univ _, ?_⟩
    simp only [g, ofFn_seg, ofFn_phs]
    rw [Wf_seg s (by omega), seg_window ha1 hfar]
  calc _ ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin 4 → Bool) × (Fin s → Bool) × Fin (2 ^ s))).card :=
        Finset.card_image_le
    _ = 16 * 4 ^ s := by
        simp [Finset.card_univ, Fintype.card_prod]
        rw [← mul_pow]; norm_num
    _ ≤ 64 * ℓ ^ 5 := scale_bound ℓ hℓ

end Kol
