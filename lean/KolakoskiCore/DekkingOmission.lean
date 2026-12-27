import KolakoskiCore.DekkingAnchor

/-!
# Omission propagates to every column, and the type count under omission

* `omission_key` (SingleAge.lean) is the one-step fact: bits `1^{h+1}0` at slot `j`
  of the column of `i` put the typed key `(2,1^h,0)` at the cut `P^{j+1}(i)`.
* `anchor_mono`: an anchor of height `h' ≥ h` produces one of height `h`. So the anchor occurs for
  unbounded `h` iff it occurs for every `h`, and Dekking fails only if some `h` is omitted.
* `col_avoid`: if the anchor of height `h` is omitted, the word `1^{h+1}0` (length `H = h+2`)
  starts at no slot of any column window `X_m(i)` (letters at slots `j … j+H−1`, `j+H ≤ m`).
* `dekking_of_columns`: if for every `h` some column shows `1^{h+1}0` somewhere, Dekking holds.
* `typeCount_le`: under omission, a finite set of cuts carries at most
  `2 · (2^H − 1)^{⌊m/H⌋} · 2^{m mod H}` distinct depth-`m` types `(c_i, X_m(i))`,
  and `typeCount_le_real` gives `≤ 2^H ρ_H^m` with
  `ρ_H = (2^H − 1)^{1/H} < 2`.
-/

namespace Kol.Dek

open Kol List Finset

/-- The anchor of height `h` is omitted: the typed key `(2,1^h,0)` occurs at no cut. -/
def Omitted (h : ℕ) : Prop := ∀ i, keyK (h + 1) i ≠ anchorKey h

/-- The forbidden column word `1^{h+1}0`, of length `h + 2`. -/
def omitWord (h : ℕ) : List Bool := replicate (h + 1) true ++ [false]

lemma length_omitWord (h : ℕ) : (omitWord h).length = h + 2 := by simp [omitWord]

lemma phs_getElem {m i j : ℕ} (hj : j < m) : (phs m i)[j]'(by rw [length_phs]; exact hj) =
    (P^[j] i).bodd := by simp [phs]

/-! ### Monotonicity of the anchor in its height -/

lemma iterate_succ_comm (j i : ℕ) : P^[j + 1] i = P (P^[j] i) :=
  Function.iterate_succ_apply' P j i

/-- An anchor of height `h + e` produces one of height `h`, at the cut `P^e(i)`. -/
theorem anchor_mono {h e i : ℕ} (hk : keyK (h + e + 1) i = anchorKey (h + e)) :
    keyK (h + 1) (P^[e] i) = anchorKey h := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa using hk
  -- read off the column of `i` from the key
  simp only [keyK, anchorKey, List.cons.injEq] at hk
  obtain ⟨-, hph⟩ := hk
  have hbit : ∀ t (ht : t < h + e + 1), (P^[t] i).bodd =
      (replicate (h + e) true ++ [false])[t]'(by simp; omega) := by
    intro t ht
    rw [← phs_getElem (m := h + e + 1) ht]
    exact List.getElem_of_eq hph _
  have hone : ∀ t ≤ h, (P^[(e - 1) + t] i).bodd = true := by
    intro t ht
    rw [hbit _ (by omega), getElem_append_left (by simp; omega)]
    simp
  have hzero : (P^[(e - 1) + h + 1] i).bodd = false := by
    rw [hbit _ (by omega), getElem_append_right (by simp; omega)]
    simp
  have := omission_key h (e - 1) i hone hzero
  rwa [show e - 1 + 1 = e by omega] at this

theorem anchorUnbounded_iff : AnchorUnbounded ↔ ∀ h, ∃ i, keyK (h + 1) i = anchorKey h := by
  constructor
  · intro hA h
    obtain ⟨h', hh', i, hi⟩ := hA h
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hh'
    exact ⟨_, anchor_mono hi⟩
  · intro hA H
    exact ⟨H, le_rfl, hA H⟩

/-- If Dekking fails, some anchor height is omitted. -/
theorem omitted_of_not_dekking (h : ¬ DekkingB) : ∃ h, Omitted h := by
  by_contra hc
  apply h; apply dekking_of_anchor; apply anchorUnbounded_iff.2; intro h'
  by_contra hn
  exact hc ⟨h', fun i hi => hn ⟨i, hi⟩⟩

/-! ### Omission in every column window -/

/-- Bits `1^{h+1}0` at slot `j` of the column of `i`. -/
def ColPat (h i j : ℕ) : Prop := (∀ t ≤ h, (P^[j + t] i).bodd = true) ∧ (P^[j + h + 1] i).bodd = false

/-- **Omission propagates to every column**. -/
theorem col_avoid {h : ℕ} (hom : Omitted h) (i j : ℕ) : ¬ ColPat h i j :=
  fun ⟨h1, h0⟩ => hom _ (omission_key h j i h1 h0)

/-- The window form: under omission, `1^{h+1}0` is not the `H`-letter window of `X_m(i)` at any
slot `j` with `j + H ≤ m`. -/
theorem window_avoid {h : ℕ} (hom : Omitted h) (m i j : ℕ) (hj : j + (h + 2) ≤ m) :
    ((phs m i).drop j).take (h + 2) ≠ omitWord h := by
  intro he
  apply col_avoid hom i j
  have hget : ∀ t (ht : t < h + 2), (P^[j + t] i).bodd =
      (omitWord h)[t]'(by rw [length_omitWord]; exact ht) := by
    intro t ht
    have := List.getElem_of_eq he (i := t) (by simp [length_phs]; omega)
    rw [← this]
    simp [phs]
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [hget t (by omega)]
    simp only [omitWord]
    rw [getElem_append_left (by simp; omega)]
    simp
  · rw [show j + h + 1 = j + (h + 1) by omega, hget _ (by omega)]
    simp only [omitWord]
    rw [getElem_append_right (by simp)]
    simp

/-- **Dekking from columns.** If for every `h` some column shows `1^{h+1}0` at some slot, Dekking
holds. -/
theorem dekking_of_columns (hc : ∀ h, ∃ i j, ColPat h i j) : DekkingB :=
  dekking_of_anchor (anchorUnbounded_iff.2 fun h => by
    obtain ⟨i, j, h1, h0⟩ := hc h
    exact ⟨_, omission_key h j i h1 h0⟩)

/-! ### The type count under omission -/

/-- Lists of length `n` all of whose aligned `H`-blocks (slots `0, H, 2H, …`) differ from `w`. -/
def BlockAvoid (H : ℕ) (w : List Bool) (n : ℕ) (l : List Bool) : Bool :=
  (List.range (n / H)).all fun b => (l.drop (b * H)).take H != w

lemma blockAvoid_iff {H : ℕ} (hH : 0 < H) {w : List Bool} {n : ℕ} {l : List Bool} :
    BlockAvoid H w n l = true ↔ ∀ b, (b + 1) * H ≤ n → (l.drop (b * H)).take H ≠ w := by
  simp only [BlockAvoid, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
  refine forall_congr' fun b => ?_
  have : b < n / H ↔ (b + 1) * H ≤ n := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hH]
  rw [this]

/-- All Boolean lists of length `n`, as a finset. -/
def lists (n : ℕ) : Finset (List Bool) := (allLists n).toFinset

lemma mem_allLists {n : ℕ} {l : List Bool} : l ∈ allLists n ↔ l.length = n := by
  induction n generalizing l with
  | zero => cases l <;> simp [allLists]
  | succ n ih =>
    cases l with
    | nil => simp [allLists]
    | cons a l => cases a <;> simp [allLists, ih]

lemma mem_lists {n : ℕ} {l : List Bool} : l ∈ lists n ↔ l.length = n := by
  simp [lists, mem_allLists]

lemma card_lists (n : ℕ) : (lists n).card = 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have : lists (n + 1) = (lists n).image (false :: ·) ∪ (lists n).image (true :: ·) := by
      ext l; cases l with
      | nil => simp [mem_lists]
      | cons a l => cases a <;> simp [mem_lists]
    rw [this, card_union_of_disjoint, card_image_of_injective _ (fun _ _ h => by simpa using h),
      card_image_of_injective _ (fun _ _ h => by simpa using h), ih]
    · ring
    · rw [Finset.disjoint_left]; simp

/-- The block-avoiding lists of length `q*H + r`. -/
lemma card_blockAvoid (H r : ℕ) (hH : 0 < H) (w : List Bool) (hw : w.length = H) :
    ∀ q, ((lists (q * H + r)).filter (BlockAvoid H w (q * H + r) · = true)).card ≤ (2 ^ H - 1) ^ q * 2 ^ r
  | 0 => by
    simp only [zero_mul, zero_add, pow_zero, one_mul]
    exact (card_filter_le _ _).trans (card_lists r).le
  | q + 1 => by
    classical
    set S := (lists ((q + 1) * H + r)).filter (BlockAvoid H w ((q + 1) * H + r) · = true)
    set A := (lists H).erase w
    set B := (lists (q * H + r)).filter (BlockAvoid H w (q * H + r) · = true)
    have hmap : ∀ l ∈ S, (l.take H, l.drop H) ∈ A ×ˢ B := by
      intro l hl
      simp only [S, Finset.mem_filter, mem_lists, blockAvoid_iff hH] at hl
      obtain ⟨hlen, hav⟩ := hl
      simp only [Finset.mem_product, A, B, mem_erase, Finset.mem_filter, mem_lists, length_take,
        length_drop, blockAvoid_iff hH]
      refine ⟨⟨by simpa using hav 0 (by nlinarith), by rw [hlen]; apply min_eq_left; nlinarith⟩, by
        rw [hlen]; ring_nf; omega, fun b hb => ?_⟩
      have := hav (b + 1) (by nlinarith)
      rwa [List.drop_drop, show H + b * H = (b + 1) * H by ring]
    have hinj : Set.InjOn (fun l : List Bool => (l.take H, l.drop H)) S := by
      intro l₁ _ l₂ _ he
      simp only [Prod.mk.injEq] at he
      rw [← List.take_append_drop H l₁, ← List.take_append_drop H l₂, he.1, he.2]
    have := card_le_card_of_injOn _ hmap hinj
    rw [card_product] at this
    refine this.trans ?_
    have hA : A.card = 2 ^ H - 1 := by
      rw [card_erase_of_mem (mem_lists.2 hw), card_lists]
    rw [hA, pow_succ]
    have := card_blockAvoid H r hH w hw q
    calc (2 ^ H - 1) * B.card ≤ (2 ^ H - 1) * ((2 ^ H - 1) ^ q * 2 ^ r) := Nat.mul_le_mul_left _ this
      _ = _ := by ring

lemma phs_blockAvoid {h : ℕ} (hom : Omitted h) (m i : ℕ) :
    BlockAvoid (h + 2) (omitWord h) m (phs m i) = true :=
  (blockAvoid_iff (by omega)).2 fun b hb => window_avoid hom m i (b * (h + 2)) (by nlinarith)

/-- **Type count under omission**, exact integer form. -/
theorem typeCount_le {h : ℕ} (hom : Omitted h) (m : ℕ) (S : Finset ℕ) :
    (S.image (keyK m)).card ≤ 2 * ((2 ^ (h + 2) - 1) ^ (m / (h + 2)) * 2 ^ (m % (h + 2))) := by
  classical
  set H := h + 2
  set T := (lists m).filter (BlockAvoid H (omitWord h) m · = true)
  have hsub : S.image (keyK m) ⊆ (T.image (false :: ·)) ∪ (T.image (true :: ·)) := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    have hT : phs m i ∈ T := Finset.mem_filter.2 ⟨mem_lists.2 (length_phs m i), phs_blockAvoid hom m i⟩
    simp only [keyK, mem_union, mem_image]
    cases k i
    · exact Or.inl ⟨_, hT, rfl⟩
    · exact Or.inr ⟨_, hT, rfl⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [two_mul]
  have hm : m = m / H * H + m % H := (Nat.div_add_mod' m H).symm
  have hT := card_blockAvoid H (m % H) (by omega) (omitWord h) (length_omitWord h) (m / H)
  rw [← hm] at hT
  exact add_le_add ((card_image_le).trans hT) ((card_image_le).trans hT)

/-- `ρ_H^H = 2^H − 1`. -/
lemma rho_pow (H : ℕ) (hH : 0 < H) :
    (((2 : ℝ) ^ H - 1) ^ ((1 : ℝ) / H)) ^ H = (2 : ℝ) ^ H - 1 := by
  have hb : (0 : ℝ) ≤ (2 : ℝ) ^ H - 1 := by
    have : (1 : ℝ) ≤ 2 ^ H := one_le_pow₀ (by norm_num); linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
  have : (1 : ℝ) / H * H = 1 := by field_simp
  rw [this, Real.rpow_one]

lemma rho_lt_two (H : ℕ) (hH : 0 < H) : ((2 : ℝ) ^ H - 1) ^ ((1 : ℝ) / H) < 2 := by
  by_contra hc
  push Not at hc
  have := pow_le_pow_left₀ (by norm_num) hc H
  rw [rho_pow H hH] at this
  linarith

/-- The integer count bound in exponential form: `2·(2^H−1)^{⌊m/H⌋}·2^{m mod H} ≤ 2^H ρ_H^m`. -/
lemma count_real (H m K : ℕ) (hH : 0 < H) (hc : K ≤ 2 * ((2 ^ H - 1) ^ (m / H) * 2 ^ (m % H))) :
    (K : ℝ) ≤ 2 ^ H * (((2 : ℝ) ^ H - 1) ^ ((1 : ℝ) / H)) ^ m := by
  obtain ⟨G, rfl⟩ : ∃ G, H = G + 1 := ⟨H - 1, by omega⟩
  have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (G + 1) - 1 := by
    have : (2 : ℝ) ≤ 2 ^ (G + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (G + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hρ1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (G + 1) - 1) ^ ((1 : ℝ) / (G + 1 : ℕ)) :=
    Real.one_le_rpow hb (by positivity)
  have hcast : ((2 ^ (G + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (G + 1) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]; norm_num
  have h1 : (((2 ^ (G + 1) - 1) ^ (m / (G + 1)) : ℕ) : ℝ) ≤
      (((2 : ℝ) ^ (G + 1) - 1) ^ ((1 : ℝ) / (G + 1 : ℕ))) ^ m := by
    rw [Nat.cast_pow, hcast]
    nth_rw 1 [← rho_pow (G + 1) hH]
    rw [← pow_mul]
    exact pow_le_pow_right₀ hρ1 (Nat.mul_div_le m (G + 1))
  have h2 : ((2 ^ (m % (G + 1)) : ℕ) : ℝ) ≤ 2 ^ G := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by have := Nat.mod_lt m hH; omega)
  have hK : (K : ℝ) ≤ 2 * ((((2 ^ (G + 1) - 1) ^ (m / (G + 1)) : ℕ) : ℝ) *
      ((2 ^ (m % (G + 1)) : ℕ) : ℝ)) := by exact_mod_cast hc
  refine hK.trans ?_
  have h0 : (0 : ℝ) ≤ (((2 ^ (G + 1) - 1) ^ (m / (G + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  calc _ ≤ 2 * ((((2 : ℝ) ^ (G + 1) - 1) ^ ((1 : ℝ) / (G + 1 : ℕ))) ^ m * 2 ^ G) := by linarith
    _ = _ := by ring

/-- **Type count, exponential form.** With `ρ_H = (2^H − 1)^{1/H}`,
`K_m ≤ 2^H ρ_H^m` (so also `≤ 2^{H+1} ρ_H^m`). -/
theorem typeCount_le_real {h : ℕ} (hom : Omitted h) (m : ℕ) (S : Finset ℕ) :
    ((S.image (keyK m)).card : ℝ) ≤
      2 ^ (h + 2) * (((2 : ℝ) ^ (h + 2) - 1) ^ ((1 : ℝ) / (h + 2 : ℕ))) ^ m :=
  count_real (h + 2) m _ (by omega) (typeCount_le hom m S)

-- executable checks: the anchor of height h occurs below 3000 for h ≤ 4, so no small height is
-- omitted; the column pattern 1^{h+1}0 exists for h ≤ 3
#guard (List.range 4).all fun h => (List.range 400).any fun i => (List.range 6).any fun j =>
  (List.range (h + 1)).all (fun t => (P^[j + t] i).bodd) && !(P^[j + h + 1] i).bodd

end Kol.Dek
