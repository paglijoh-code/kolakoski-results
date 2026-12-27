/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FCThmA

/-!
# Finite changes: the published statements of Theorems A and A′ (NOTE.md §1)

* `theoremA`: there are exactly 128 unordered pairs of words of X that differ at a finite nonzero
  number of sites, up to a common translation.
* `theoremA_bounds`: each difference set lies in 25 consecutive sites and has at most 9 elements,
  and on that interval the numbers of 2s differ by at most one.
* `theoremA_span_attained`, `theoremA_nine_attained`: both bounds are attained.
* `theoremA_single`: exactly four of the pairs change a single letter.
* `theoremA'`: there are exactly 272 unordered pairs of distinct bi-asymptotic shift orbits.
* `theoremA'_lag`: the lag table.
-/

namespace Kol
namespace FC

open List

/-! ### Statement-level definitions -/

/-- The translate `i ↦ x (j + i)`. -/
def sh (j : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun i => x (j + i)

/-- The shift orbit of a word. -/
def orb (x : ℤ → Bool) : Set (ℤ → Bool) := Set.range fun j => sh j x

/-- `x` agrees with `y` translated by `j` on a left tail, and translated by `k` on a right tail. -/
def BiAs (x y : ℤ → Bool) (j k : ℤ) : Prop :=
  ∃ N : ℤ, (∀ i < -N, x i = y (j + i)) ∧ ∀ i > N, x i = y (k + i)

/-- `x` and `y` are words of X that differ at finitely many sites, and at least one. -/
def FinDiff (x y : ℤ → Bool) : Prop :=
  InX x ∧ InX y ∧ x ≠ y ∧ {i | x i ≠ y i}.Finite

/-! ### Translates -/

lemma sh_zero (x : ℤ → Bool) : sh 0 x = x := by funext i; simp [sh]

lemma sh_sh (j k : ℤ) (x : ℤ → Bool) : sh j (sh k x) = sh (k + j) x := by
  funext i; simp [sh, add_assoc]

lemma InX.tr {x : ℤ → Bool} (h : InX x) (j : ℤ) : InX (sh j x) := h.translate j

lemma orb_eq {x y : ℤ → Bool} : orb x = orb y ↔ ∃ j, y = sh j x := by
  constructor
  · intro h
    have : y ∈ orb x := h ▸ ⟨0, sh_zero y⟩
    obtain ⟨j, hj⟩ := this; exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩
    ext z; constructor
    · rintro ⟨k, rfl⟩; exact ⟨k - j, by simp [sh_sh]⟩
    · rintro ⟨k, rfl⟩; exact ⟨j + k, by simp [sh_sh]⟩

/-- Two left-normalised pairs that are translates of each other are equal. -/
lemma BA.sh_eq_zero {x y : ℤ → Bool} {a b a' b' j : ℤ} (h : BA x y a b)
    (h' : BA (sh j x) (sh j y) a' b') : j = 0 := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have := h.left (-1 - j).toNat
    rw [Int.toNat_of_nonneg (by omega), show -1 - (-1 - j) = j by ring] at this
    have h0 := h'.ne0
    simp only [sh, add_zero] at h0; exact absurd this h0
  · exact hj
  · have := h'.left (j - 1).toNat
    rw [Int.toNat_of_nonneg (by omega)] at this
    simp only [sh, show j + (-1 - (j - 1)) = 0 by ring] at this
    exact absurd this h.ne0

/-- **Normalisation**: a pair with a common left tail, right tails agreeing after a translation
by `d`, and `x ≠ y`, `x ≠ sh d y`, has a left-normalised translate. -/
lemma exists_normal {x y : ℤ → Bool} {d N : ℤ} (hne : x ≠ y) (hne' : x ≠ sh d y)
    (hl : ∀ i < -N, x i = y i) (hr : ∀ i > N, x i = y (d + i)) :
    ∃ m a, BA (sh m x) (sh m y) a (a + d) := by
  classical
  obtain ⟨m, hm, hm'⟩ := Int.exists_least_of_bdd (P := fun i => x i ≠ y i)
    ⟨-N, fun z hz => by by_contra h; exact hz (hl z (by omega))⟩
    (by by_contra h; push Not at h; exact hne (funext h))
  obtain ⟨a, ha, ha'⟩ := Int.exists_greatest_of_bdd (P := fun i => x i ≠ y (d + i))
    ⟨N, fun z hz => by by_contra h; exact hz (hr z (by omega))⟩
    (by by_contra h; push Not at h; exact hne' (funext h))
  refine ⟨m, a + 1 - m, fun t => ?_, by simpa [sh] using hm, fun t => ?_, ?_⟩
  · by_contra h; have := hm' _ h; omega
  · by_contra h
    have := ha' (m + (a + 1 - m + t)) (by
      simp only [sh] at h
      rwa [show d + (m + (a + 1 - m + t)) = m + (a + 1 - m + d + t) by ring])
    omega
  · simp only [sh]
    rwa [show m + (a + 1 - m - 1) = a by ring, show m + (a + 1 - m + d - 1) = d + a by ring]

/-! ### Counting lemmas -/

lemma records_nodup' : records.Nodup := rec_nodup.of_map _

/-- The normalised pairs of the records that satisfy `B`. -/
noncomputable def NP (B : Rec → Bool) : Set ((ℤ → Bool) × (ℤ → Bool)) :=
  (fun r => realize r.seed r.path) '' {r | r ∈ records.filter B}

lemma ncard_list {α : Type*} (l : List α) (h : l.Nodup) : {x | x ∈ l}.ncard = l.length := by
  classical
  rw [← List.toFinset_card_of_nodup h, ← Set.ncard_coe_finset]; congr 1; ext; simp

lemma NP_ncard (B : Rec → Bool) : (NP B).ncard = (records.filter B).length := by
  rw [NP, Set.InjOn.ncard_image, ncard_list _ (records_nodup'.filter _)]
  intro r hr r' hr' h
  exact realize_inj (mem_of_mem_filter hr) (mem_of_mem_filter hr') h

lemma NP_finite (B : Rec → Bool) : (NP B).Finite :=
  Set.Finite.image _ (List.finite_toSet _)

/-- A finite swap-invariant set of ordered pairs off the diagonal is twice as large as its set of
unordered pairs. -/
lemma ncard_sym2 {α : Type*} {T : Set (α × α)} (hf : T.Finite) (hs : ∀ p ∈ T, p.swap ∈ T)
    (hd : ∀ p ∈ T, p.1 ≠ p.2) : T.ncard = 2 * ((fun p : α × α => s(p.1, p.2)) '' T).ncard := by
  classical
  lift T to Finset (α × α) using hf
  rw [← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_image (fun p : α × α => s(p.1, p.2)) T,
    Finset.sum_const_nat (m := 2), mul_comm]
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
  have : (T.filter fun q => s(q.1, q.2) = s(p.1, p.2)) = {p, p.swap} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨-, h | h⟩
      · left; exact Prod.ext h.1 h.2
      · right; exact Prod.ext h.1 h.2
    · rintro (rfl | rfl)
      · exact ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hs p hp, Or.inr ⟨rfl, rfl⟩⟩
  rw [this, Finset.card_pair]
  intro h
  exact hd p hp (congrArg Prod.fst h)

lemma mem_NP {B : Rec → Bool} {x y : ℤ → Bool} : (x, y) ∈ NP B ↔
    InX x ∧ InX y ∧ ∃ a b, BA x y a b ∧ ∃ r ∈ records, B r = true ∧ r.a = a ∧ r.b = b ∧
      r.z = (cs x a, cs y b) ∧ realize r.seed r.path = (x, y) := by
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hr
    have := record_real h1
    simp only at h
    rw [h] at this
    exact ⟨this.1, this.2.1, r.a, r.b, this.2.2.1, r, h1, h2, rfl, rfl, this.2.2.2, h⟩
  · rintro ⟨-, -, a, b, -, r, h1, h2, -, -, -, h⟩
    exact ⟨r, List.mem_filter.2 ⟨h1, h2⟩, h⟩

/-- The record of a normalised pair of X, with everything read off it. -/
lemma rec_of_BA {x y : ℤ → Bool} {a b : ℤ} (hx : InX x) (hy : InX y) (h : BA x y a b) :
    ∃ r ∈ records, r.a = a ∧ r.b = b ∧ r.z = (cs x a, cs y b) ∧
      realize r.seed r.path = (x, y) := by
  obtain ⟨r, h1, h2, h3, h4⟩ := exists_record h hx hy
  have := (record_real h1).2.2.2
  rw [h2, h3, h4] at this
  exact ⟨r, h1, h3, h4, this, h2⟩

/-- `B` depends only on the cuts and central strings, symmetrically. -/
def SymB (B : Rec → Bool) : Prop :=
  ∀ r r' : Rec, r'.a = r.b → r'.b = r.a → r'.z = (r.z.2, r.z.1) → B r = true → B r' = true

lemma NP_swap {B : Rec → Bool} (hB : SymB B) : ∀ p ∈ NP B, p.swap ∈ NP B := by
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hy, a, b, hba, r, -, h2, h3, h4, h5, -⟩ := mem_NP.1 h
  obtain ⟨r', k1, k2, k3, k4, k5⟩ := rec_of_BA hy hx hba.swap
  exact mem_NP.2 ⟨hy, hx, b, a, hba.swap, r', k1,
    hB r r' (k2.trans h4.symm) (k3.trans h3.symm) (by rw [k4, h5]) h2, k2, k3, k4, k5⟩

lemma NP_ne {B : Rec → Bool} : ∀ p ∈ NP B, p.1 ≠ p.2 := by
  rintro ⟨x, y⟩ h
  obtain ⟨-, -, a, b, hba, -⟩ := mem_NP.1 h
  exact fun e => hba.ne0 (congrFun e 0)

/-- Counting classes of pairs up to a common translation. -/
theorem classes {B : Rec → Bool} {n : ℕ} (hB : SymB B) (hn : (records.filter B).length = 2 * n)
    {P : (ℤ → Bool) → (ℤ → Bool) → Prop}
    (hP : ∀ x y, P x y ↔ ∃ m, (sh m x, sh m y) ∈ NP B) :
    ∃ S : Finset (Sym2 (ℤ → Bool)), S.card = n ∧ (∀ x y, s(x, y) ∈ S → P x y) ∧
      ∀ x y, P x y → ∃! q, q ∈ S ∧ ∃ j, s(sh j x, sh j y) = q := by
  classical
  have hf := (NP_finite B).image (fun p : (ℤ → Bool) × (ℤ → Bool) => s(p.1, p.2))
  have hm : ∀ x y, s(x, y) ∈ (fun p : (ℤ → Bool) × (ℤ → Bool) => s(p.1, p.2)) '' NP B ↔
      (x, y) ∈ NP B := by
    intro x y
    constructor
    · rintro ⟨⟨u, v⟩, h, e⟩
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact NP_swap hB _ h
    · intro h; exact ⟨(x, y), h, rfl⟩
  refine ⟨hf.toFinset, ?_, fun x y h => ?_, fun x y h => ?_⟩
  · have := ncard_sym2 (NP_finite B) (NP_swap hB) NP_ne
    rw [NP_ncard, hn] at this
    rw [← Set.ncard_eq_toFinset_card _ hf]; omega
  · rw [Set.Finite.mem_toFinset, hm] at h
    exact (hP x y).2 ⟨0, by simpa [sh_zero] using h⟩
  · obtain ⟨m, h1⟩ := (hP x y).1 h
    refine ⟨s(sh m x, sh m y), ⟨by rw [Set.Finite.mem_toFinset, hm]; exact h1, m, rfl⟩, ?_⟩
    rintro q ⟨h2, j, rfl⟩
    rw [Set.Finite.mem_toFinset, hm] at h2
    obtain ⟨-, -, a, b, k1, -⟩ := mem_NP.1 h1
    obtain ⟨-, -, a', b', k2, -⟩ := mem_NP.1 h2
    have : j - m = 0 := by
      refine k1.sh_eq_zero (a' := a') (b' := b') ?_
      simpa [sh_sh] using k2
    rw [show j = m by omega]

/-! ### Theorem A -/

lemma BA.pos_of_eq {x y : ℤ → Bool} {a : ℤ} (h : BA x y a a) : 1 ≤ a := by
  by_contra hc
  have := h.right (-a).toNat
  rw [Int.toNat_of_nonneg (by omega), add_neg_cancel] at this
  exact h.ne0 this

/-- The difference set of a normalised pair of lag 0. -/
lemma BA.diff_sub {x y : ℤ → Bool} {a : ℤ} (h : BA x y a a) {i : ℤ} (hi : x i ≠ y i) :
    0 ≤ i ∧ i < a := by
  constructor
  · by_contra hc
    have := h.left (-1 - i).toNat
    rw [Int.toNat_of_nonneg (by omega), show -1 - (-1 - i) = i by ring] at this
    exact hi this
  · by_contra hc
    have := h.right (i - a).toNat
    rw [Int.toNat_of_nonneg (by omega), show a + (i - a) = i by ring] at this
    exact hi this

lemma FinDiff.normal {x y : ℤ → Bool} (h : FinDiff x y) :
    ∃ m a, BA (sh m x) (sh m y) a a := by
  obtain ⟨-, -, hne, hf⟩ := h
  obtain ⟨u, hu⟩ := hf.bddAbove
  obtain ⟨l, hl⟩ := hf.bddBelow
  obtain ⟨m, a, hh⟩ := exists_normal (d := 0) (N := max u (-l)) hne (by rwa [sh_zero])
    (fun i hi => by by_contra hc; have := hl hc; omega)
    (fun i hi => by rw [zero_add]; by_contra hc; have := hu hc; omega)
  exact ⟨m, a, by simpa using hh⟩

lemma InX.of_sh {x : ℤ → Bool} {m : ℤ} (h : InX (sh m x)) : InX x := by
  have := h.tr (-m); rwa [sh_sh, add_neg_cancel, sh_zero] at this

lemma diff_sh (x y : ℤ → Bool) (m : ℤ) :
    {i | x i ≠ y i} = (fun i => m + i) '' {i | sh m x i ≠ sh m y i} := by
  ext i
  simp only [Set.mem_image, Set.mem_ofPred_eq, sh]
  constructor
  · intro h; exact ⟨i - m, by simpa using h, by ring⟩
  · rintro ⟨j, h, rfl⟩; exact h

lemma finDiff_iff (x y : ℤ → Bool) :
    FinDiff x y ↔ ∃ m, (sh m x, sh m y) ∈ NP fun r => r.a == r.b := by
  constructor
  · intro h
    obtain ⟨m, a, hh⟩ := h.normal
    obtain ⟨r, k1, k2, k3, k4, k5⟩ := rec_of_BA (h.1.tr m) (h.2.1.tr m) hh
    exact ⟨m, mem_NP.2 ⟨h.1.tr m, h.2.1.tr m, a, a, hh, r, k1, by simp [k2, k3], k2, k3, k4, k5⟩⟩
  · rintro ⟨m, h⟩
    obtain ⟨hx, hy, a, b, hh, r, -, h2, h3, h4, -⟩ := mem_NP.1 h
    obtain rfl : a = b := by rw [← h3, ← h4]; simpa using h2
    refine ⟨hx.of_sh, hy.of_sh, ?_, ?_⟩
    · rintro rfl; exact hh.ne0 rfl
    · rw [diff_sh x y m]
      exact ((Set.finite_Ico (0 : ℤ) a).subset fun i hi => hh.diff_sub hi).image _

theorem count0 : (records.filter fun r => r.a == r.b).length = 2 * 128 := by decide +kernel

theorem count1 : (records.filter fun r => r.a == 1 && r.b == 1).length = 2 * 4 := by
  decide +kernel

/-- **Theorem A, the count.** There are exactly 128 unordered pairs of words of X that differ at
finitely many sites (and at least one), up to a common translation: a set `S` of 128 such pairs
contains exactly one common translate of each. -/
theorem theoremA : ∃ S : Finset (Sym2 (ℤ → Bool)), S.card = 128 ∧
    (∀ x y, s(x, y) ∈ S → FinDiff x y) ∧
    ∀ x y, FinDiff x y → ∃! q, q ∈ S ∧ ∃ j, s(sh j x, sh j y) = q :=
  classes (fun r r' h1 h2 _ h => by simp at h ⊢; omega) count0 finDiff_iff

/-- **Theorem A, single letters.** Exactly four of the 128 pairs change a single letter. -/
theorem theoremA_single : ∃ S : Finset (Sym2 (ℤ → Bool)), S.card = 4 ∧
    (∀ x y, s(x, y) ∈ S → InX x ∧ InX y ∧ ∃ i, {i | x i ≠ y i} = {i}) ∧
    ∀ x y, (InX x ∧ InX y ∧ ∃ i, {i | x i ≠ y i} = {i}) →
      ∃! q, q ∈ S ∧ ∃ j, s(sh j x, sh j y) = q := by
  refine classes (P := fun x y => InX x ∧ InX y ∧ ∃ i, {i | x i ≠ y i} = {i})
    (fun r r' h1 h2 _ h => by simp at h ⊢; omega) count1 fun x y => ?_
  constructor
  · rintro ⟨hx, hy, i, hi⟩
    have hF : FinDiff x y := ⟨hx, hy, fun e => by
      have : i ∈ {i | x i ≠ y i} := hi ▸ rfl
      exact this (congrFun e i), hi ▸ Set.finite_singleton i⟩
    obtain ⟨m, a, hh⟩ := hF.normal
    have e1 : m + 0 ∈ {i | x i ≠ y i} := hh.ne0
    have e2 : m + (a - 1) ∈ {i | x i ≠ y i} := hh.neR
    rw [hi, Set.mem_singleton_iff] at e1 e2
    obtain rfl : a = 1 := by omega
    obtain ⟨r, k1, k2, k3, k4, k5⟩ := rec_of_BA (hx.tr m) (hy.tr m) hh
    exact ⟨m, mem_NP.2 ⟨hx.tr m, hy.tr m, 1, 1, hh, r, k1, by simp [k2, k3], k2, k3, k4, k5⟩⟩
  · rintro ⟨m, h⟩
    obtain ⟨hx, hy, a, b, hh, r, -, h2, h3, h4, -⟩ := mem_NP.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain rfl : a = 1 := by rw [← h3, h2.1]
    obtain rfl : b = 1 := by rw [← h4, h2.2]
    refine ⟨hx.of_sh, hy.of_sh, m, ?_⟩
    rw [diff_sh x y m]
    have : {i | sh m x i ≠ sh m y i} = {0} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hi; have := hh.diff_sub hi; omega
      · rintro rfl; exact hh.ne0
    rw [this]; simp

theorem bound0 : records.all (fun r => r.a != r.b || (decide (r.a ≤ 25) &&
    decide (hamming r ≤ 9) && decide (-1 ≤ twos r) && decide (twos r ≤ 1))) = true := by
  decide +kernel

lemma hamming_cs (x y : ℤ → Bool) (n : ℕ) :
    (((zseg x 0 n).zip (zseg y 0 n)).filter fun p => p.1 != p.2).length =
      ((Finset.range n).filter fun i : ℕ => x i ≠ y i).card := by
  induction n with
  | zero => simp [zseg]
  | succ n ih =>
    rw [zseg_add x 0 n 1, zseg_add y 0 n 1, List.zip_append (by simp), List.filter_append,
      List.length_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : x n = y n <;> simp [zseg, h]

lemma count_cs (x : ℤ → Bool) (n : ℕ) :
    ((zseg x 0 n).count true : ℤ) = ∑ i ∈ Finset.range n, if x i then 1 else 0 := by
  induction n with
  | zero => simp [zseg]
  | succ n ih =>
    rw [zseg_add x 0 n 1, List.count_append, Finset.sum_range_succ, ← ih]
    cases h : x n <;> simp [zseg, h]

/-- The number of 2s of `x` on `[p, p + 25)`. -/
def twosOn (x : ℤ → Bool) (p : ℤ) : ℕ := ((Finset.Ico p (p + 25)).filter fun i => x i = true).card

lemma twosOn_eq (x : ℤ → Bool) (m : ℤ) :
    (twosOn x m : ℤ) = ∑ i ∈ Finset.range 25, if sh m x i then 1 else 0 := by
  rw [twosOn, Finset.card_filter]
  push_cast
  have : Finset.Ico m (m + 25) = (Finset.range 25).image fun i : ℕ => m + (i : ℤ) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h; exact ⟨(i - m).toNat, by omega, by omega⟩
    · rintro ⟨j, h, rfl⟩; omega
  rw [this, Finset.sum_image (by intro a _ b _ h; simpa using h)]
  rfl

/-- **Theorem A, the bounds.** The difference set lies in 25 consecutive sites and has at most 9
elements, and on that interval the numbers of 2s of the two words differ by at most one. -/
theorem theoremA_bounds {x y : ℤ → Bool} (h : FinDiff x y) :
    ∃ p, {i | x i ≠ y i} ⊆ Set.Ico p (p + 25) ∧ {i | x i ≠ y i}.ncard ≤ 9 ∧
      |(twosOn x p : ℤ) - twosOn y p| ≤ 1 := by
  classical
  obtain ⟨m, a, hh⟩ := h.normal
  obtain ⟨r, k1, k2, k3, k4, -⟩ := rec_of_BA (h.1.tr m) (h.2.1.tr m) hh
  have hp := hh.pos_of_eq
  have hb := List.all_eq_true.mp bound0 r k1
  simp only [k2, k3, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hb
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [diff_sh x y m]
    rintro _ ⟨i, hi, rfl⟩
    have := hh.diff_sub hi
    simp only [Set.mem_Ico]; omega
  · rw [hamming, k4] at b2
    simp only [cs] at b2
    rw [hamming_cs] at b2
    refine le_trans ?_ b2
    have : {i | x i ≠ y i} = (((Finset.range a.toNat).filter fun i : ℕ => sh m x i ≠ sh m y i).image
        fun i : ℕ => m + (i : ℤ) : Finset ℤ) := by
      rw [diff_sh x y m]
      ext i
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have := hh.diff_sub hj
        exact ⟨j.toNat, ⟨by omega, by rwa [Int.toNat_of_nonneg this.1]⟩, by omega⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj.2, rfl⟩
    rw [this, Set.ncard_coe_finset]
    exact Finset.card_image_le
  · rw [twos, k4] at b3 b4
    simp only [cs, count_cs] at b3 b4
    rw [twosOn_eq, twosOn_eq]
    have key : ∑ i ∈ Finset.range 25, ((if sh m x i then (1 : ℤ) else 0) - if sh m y i then 1 else 0) =
        ∑ i ∈ Finset.range a.toNat, ((if sh m x i then (1 : ℤ) else 0) - if sh m y i then 1 else 0) := by
      symm
      refine Finset.sum_subset (fun i hi => by simp at hi ⊢; omega) fun i _ hi => ?_
      have : sh m x i = sh m y i := by
        by_contra hc; have := hh.diff_sub hc; simp at hi; omega
      rw [this, sub_self]
    rw [← Finset.sum_sub_distrib, key, Finset.sum_sub_distrib, abs_le]
    constructor <;> linarith

theorem attained : records.any (fun r => r.a == 25 && r.b == 25) = true ∧
    records.any (fun r => r.a == r.b && hamming r == 9) = true := by decide +kernel

/-- **Theorem A, the span is attained**: two words of X that differ at finitely many sites,
among them the first and the last site of an interval of 25. -/
theorem theoremA_span_attained : ∃ x y, FinDiff x y ∧ x 0 ≠ y 0 ∧ x 24 ≠ y 24 := by
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp attained.1
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3, -⟩ := record_real hr
  rw [h.1, h.2] at h3
  refine ⟨_, _, (finDiff_iff _ _).2 ⟨0, ?_⟩, h3.ne0, by simpa using h3.neR⟩
  rw [sh_zero, sh_zero]
  exact ⟨r, List.mem_filter.2 ⟨hr, by simp [h.1, h.2]⟩, rfl⟩

/-- **Theorem A, nine differences are attained.** -/
theorem theoremA_nine_attained : ∃ x y, FinDiff x y ∧ {i | x i ≠ y i}.ncard = 9 := by
  classical
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp attained.2
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := record_real hr
  have hF : FinDiff (realize r.seed r.path).1 (realize r.seed r.path).2 := by
    refine (finDiff_iff _ _).2 ⟨0, ?_⟩
    rw [sh_zero, sh_zero]
    exact ⟨r, List.mem_filter.2 ⟨hr, by simp [h.1]⟩, rfl⟩
  refine ⟨_, _, hF, ?_⟩
  have hh := h.2
  rw [hamming, h4, ← h.1] at hh
  simp only [cs] at hh
  rw [hamming_cs] at hh
  rw [← h.1] at h3
  refine le_antisymm (theoremA_bounds hF).choose_spec.2.1 ?_
  rw [← hh, ← Finset.card_image_of_injective (f := fun i : ℕ => (i : ℤ)) _ Nat.cast_injective,
    ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ hF.2.2.2
  intro i hi
  simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  exact hj.2

/-! ### Theorem A′ -/

/-- The unordered pairs of distinct bi-asymptotic shift orbits of X with lag `l`. -/
def OrbPairs (l : ℤ) : Set (Sym2 (Set (ℤ → Bool))) :=
  {p | ∃ x y j k, InX x ∧ InX y ∧ orb x ≠ orb y ∧ BiAs x y j k ∧ |k - j| = l ∧
    p = s(orb x, orb y)}

lemma orbPairs_eq {l : ℤ} : OrbPairs l =
    (fun p : (Set (ℤ → Bool)) × (Set (ℤ → Bool)) => s(p.1, p.2)) ''
      ((fun q : (ℤ → Bool) × (ℤ → Bool) => (orb q.1, orb q.2)) ''
        NP fun r => |r.b - r.a| == l) := by
  ext p
  constructor
  · rintro ⟨x, y, j, k, hx, hy, hne, ⟨N, hl, hr⟩, rfl, rfl⟩
    have hy' := hy.tr j
    have e1 : ∀ d, x ≠ sh d (sh j y) := fun d hd => hne (by
      rw [hd, sh_sh]; exact (orb_eq.2 ⟨_, rfl⟩).symm)
    obtain ⟨m, a, hh⟩ := exists_normal (x := x) (y := sh j y) (d := k - j) (N := N)
      (by simpa [sh_zero] using e1 0) (e1 _) hl
      (fun i hi => by rw [hr i hi]; simp only [sh]; congr 1; ring)
    obtain ⟨r, k1, k2, k3, k4, k5⟩ := rec_of_BA (hx.tr m) (hy'.tr m) hh
    refine ⟨_, ⟨(sh m x, sh m (sh j y)), mem_NP.2 ⟨hx.tr m, hy'.tr m, a, a + (k - j), hh, r, k1,
      by simp [k2, k3], k2, k3, k4, k5⟩, rfl⟩, ?_⟩
    simp only [sh_sh]
    rw [← (orb_eq (x := x)).2 ⟨m, rfl⟩, ← (orb_eq (x := y)).2 ⟨j + m, rfl⟩]
  · rintro ⟨_, ⟨⟨x, y⟩, h, rfl⟩, rfl⟩
    obtain ⟨hx, hy, a, b, hh, r, -, h2, h3, h4, -⟩ := mem_NP.1 h
    refine ⟨x, y, 0, b - a, hx, hy, ?_, ⟨|a| + 1, fun i hi => ?_, fun i hi => ?_⟩, ?_, rfl⟩
    · intro e
      obtain ⟨j, rfl⟩ := orb_eq.1 e
      have := left_align_unique hx (x := x) (a := -1) (b := j - 1) (a' := 0) (b' := 0)
        (fun t => by have := hh.left t; simp only [sh] at this; rw [this]; congr 1; ring)
        (fun t => rfl)
      obtain rfl : j = 0 := by omega
      exact hh.ne0 (by simp [sh])
    · have := hh.left (-1 - i).toNat
      rw [Int.toNat_of_nonneg (by have := abs_nonneg a; omega),
        show -1 - (-1 - i) = i by ring] at this
      rw [zero_add]; exact this
    · have := hh.right (i - a).toNat
      rw [Int.toNat_of_nonneg (by have := le_abs_self a; omega)] at this
      rw [show b - a + i = b + (i - a) by ring, ← this]; congr 1; ring
    · rw [sub_zero, ← h3, ← h4]; simpa using h2

/-- A normalised pair is determined by its two orbits. -/
lemma orb_injOn (B : Rec → Bool) :
    Set.InjOn (fun q : (ℤ → Bool) × (ℤ → Bool) => (orb q.1, orb q.2)) (NP B) := by
  rintro ⟨x, y⟩ h ⟨x', y'⟩ h' e
  simp only [Prod.mk.injEq] at e
  obtain ⟨j, rfl⟩ := orb_eq.1 e.1
  obtain ⟨k, rfl⟩ := orb_eq.1 e.2
  obtain ⟨-, hy, a, b, hh, -⟩ := mem_NP.1 h
  obtain ⟨-, -, a', b', hh', -⟩ := mem_NP.1 h'
  have := left_align_unique hy (x := x) (a := -1) (b := -1) (a' := j - 1) (b' := k - 1)
    (fun t => hh.left t)
    (fun t => by
      have := hh'.left t
      simp only [sh] at this
      rw [show j - 1 - (t : ℤ) = j + (-1 - t) by ring, this]; congr 1; ring)
  obtain rfl : j = k := by omega
  have := hh.sh_eq_zero hh'
  subst this
  simp [sh_zero]

lemma orbPairs_ncard (l : ℤ) :
    (records.filter fun r => |r.b - r.a| == l).length = 2 * (OrbPairs l).ncard := by
  have hS : SymB fun r => |r.b - r.a| == l := fun r r' h1 h2 _ h => by
    rw [beq_iff_eq] at h ⊢; rw [h1, h2, abs_sub_comm]; exact h
  rw [orbPairs_eq, ← ncard_sym2 ((NP_finite _).image _), (orb_injOn _).ncard_image, NP_ncard]
  · rintro _ ⟨p, hp, rfl⟩; exact ⟨p.swap, NP_swap hS p hp, rfl⟩
  · rintro _ ⟨⟨x, y⟩, hp, rfl⟩
    have : s(orb x, orb y) ∈ OrbPairs l := by
      rw [orbPairs_eq]; exact ⟨_, ⟨_, hp, rfl⟩, rfl⟩
    obtain ⟨u, v, -, -, -, -, hne, -, -, e⟩ := this
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp only [e1, e2]; exact hne
    · simp only [e1, e2]; exact hne.symm

theorem lag_counts : ([0, 1, 2, 4, 5, 7] : List ℤ).map
    (fun l => (records.filter fun r => |r.b - r.a| == l).length) = [256, 256, 8, 8, 8, 8] ∧
    records.all (fun r => ([0, 1, 2, 4, 5, 7] : List ℤ).contains |r.b - r.a|) = true := by
  decide +kernel

/-- **Theorem A′, the lag table.** -/
theorem theoremA'_lag : (OrbPairs 0).ncard = 128 ∧ (OrbPairs 1).ncard = 128 ∧
    (OrbPairs 2).ncard = 4 ∧ (OrbPairs 4).ncard = 4 ∧ (OrbPairs 5).ncard = 4 ∧
    (OrbPairs 7).ncard = 4 ∧
    ∀ l, l ∉ ({0, 1, 2, 4, 5, 7} : Set ℤ) → OrbPairs l = ∅ := by
  have h := lag_counts.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, orbPairs_ncard, and_true] at h
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun l hl => ?_⟩
  rw [orbPairs_eq, Set.image_eq_empty, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ hp
  obtain ⟨-, -, a, b, -, r, h1, h2, -⟩ := mem_NP.1 hp
  have := List.all_eq_true.mp lag_counts.2 r h1
  rw [beq_iff_eq.1 h2] at this
  exact hl (by simpa using this)

/-- **Theorem A′.** There are exactly 272 unordered pairs of distinct bi-asymptotic shift orbits
of X (any lag). -/
theorem theoremA' : {p | ∃ x y j k, InX x ∧ InX y ∧ orb x ≠ orb y ∧ BiAs x y j k ∧
    p = s(orb x, orb y)}.ncard = 272 := by
  have hS : SymB fun _ => true := fun _ _ _ _ _ _ => rfl
  have e : {p | ∃ x y j k, InX x ∧ InX y ∧ orb x ≠ orb y ∧ BiAs x y j k ∧ p = s(orb x, orb y)} =
      (fun p : (Set (ℤ → Bool)) × (Set (ℤ → Bool)) => s(p.1, p.2)) ''
      ((fun q : (ℤ → Bool) × (ℤ → Bool) => (orb q.1, orb q.2)) '' NP fun _ => true) := by
    ext p; constructor
    · rintro ⟨x, y, j, k, hx, hy, hne, hB, rfl⟩
      have : s(orb x, orb y) ∈ OrbPairs |k - j| := ⟨x, y, j, k, hx, hy, hne, hB, rfl, rfl⟩
      rw [orbPairs_eq] at this
      obtain ⟨_, ⟨q, ⟨r, hr, rfl⟩, rfl⟩, h⟩ := this
      exact ⟨_, ⟨_, ⟨r, List.mem_filter.2 ⟨(List.mem_filter.1 hr).1, rfl⟩, rfl⟩, rfl⟩, h⟩
    · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
      have : s(orb (realize r.seed r.path).1, orb (realize r.seed r.path).2) ∈
          OrbPairs |r.b - r.a| := by
        rw [orbPairs_eq]
        exact ⟨_, ⟨_, ⟨r, List.mem_filter.2 ⟨(List.mem_filter.1 hr).1, by simp⟩, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨x, y, j, k, a, b, c, d, -, f⟩ := this
      exact ⟨x, y, j, k, a, b, c, d, f⟩
  have h544 : (records.filter fun _ => true).length = 2 * 272 := by decide +kernel
  rw [e]
  have := ncard_sym2 ((NP_finite fun _ => true).image fun q => (orb q.1, orb q.2)) (by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨p.swap, NP_swap hS p hp, rfl⟩) (by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : s(orb q.1, orb q.2) ∈ {p | ∃ x y j k, InX x ∧ InX y ∧ orb x ≠ orb y ∧
        BiAs x y j k ∧ p = s(orb x, orb y)} := by rw [e]; exact ⟨_, ⟨_, hq, rfl⟩, rfl⟩
    obtain ⟨u, v, -, -, -, -, hne, -, e⟩ := h1
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp only [e1, e2]; exact hne
    · simp only [e1, e2]; exact hne.symm)
  rw [(orb_injOn _).ncard_image, NP_ncard, h544] at this
  omega

end FC
end Kol
