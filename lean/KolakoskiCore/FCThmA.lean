/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FCTails
import KolakoskiCore.FCCorC

/-!
# Finite changes: Theorems A and A′ on bi-infinite words (NOTE.md §§3–4)

The records of the finite exit tree (`records`, `FiniteChanges.lean`) correspond one-to-one to the
ordered left-normalised bi-asymptotic pairs of the two-sided smooth shift X.

* `limW`: the infinite pair of a core state, a limit of nested words (§4, existence).
* `real`: the pair of a record: expand the limit pair of its seed along its path.
* `record_real`: every record is realised in X, with its signed lengths and central strings.
* `exists_record`: every left-normalised bi-asymptotic pair of X comes from a record
  (§3: remote ancestors are short, and the ancestral walk is eventually in the core).
* `real_injOn`: distinct records give distinct pairs.
-/

namespace Kol
namespace FC

open List

/-! ### Central strings and one expansion step -/

/-- The central string `x[0, a)`, empty when `a ≤ 0`. -/
def cs (x : ℤ → Bool) (a : ℤ) : List Bool := zseg x 0 a.toNat

@[simp] lemma length_zseg (x : ℤ → Bool) (p : ℤ) (L : ℕ) : (zseg x p L).length = L := by
  simp [zseg]

lemma zseg_cons (x : ℤ → Bool) (p : ℤ) (L : ℕ) :
    zseg x p (L + 1) = x p :: zseg x (p + 1) L := by
  simp only [zseg, List.range_succ_eq_map, map_cons, map_map, Nat.cast_zero, add_zero]
  congr 1
  apply List.map_congr_left
  intro i _; simp only [Function.comp]; congr 1; push_cast; ring

lemma zseg_add (x : ℤ → Bool) (p : ℤ) (L M : ℕ) :
    zseg x p (L + M) = zseg x p L ++ zseg x (p + L) M := by
  simp only [zseg, List.range_add, map_append, map_map]
  congr 1
  apply List.map_congr_left
  intro i _; simp only [Function.comp]; congr 1; push_cast; ring

lemma zseg_congr {x y : ℤ → Bool} {p q : ℤ} {L : ℕ} (h : ∀ i : ℕ, i < L → x (p + i) = y (q + i)) :
    zseg x p L = zseg y q L :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

lemma zseg_inj {x y : ℤ → Bool} {p q : ℤ} {L : ℕ} (h : zseg x p L = zseg y q L) {i : ℕ}
    (hi : i < L) : x (p + i) = y (q + i) := by
  have := congrArg (fun l => l[i]?) h
  simpa [zseg, hi] using this

lemma trim_zseg (x : ℤ → Bool) (p : ℤ) (L : ℕ) : trim (zseg x p L) = zseg x (p + 1) (L - 2) := by
  rcases L with _ | _ | L
  · simp [trim, zseg]
  · simp [trim, zseg]
  · rw [zseg_cons, trim, drop_succ_cons, drop_zero, show L + 2 - 2 = L by omega,
      zseg_add x (p + 1) L 1]
    simp [zseg]

/-- The expansion of a factor of the upper word is the factor between the run starts. -/
lemma ExpZ.E_zseg {x y : ℤ → Bool} {R : ℤ → ℤ} (h : ExpZ x y R) (n : ℕ) : ∀ a : ℤ,
    E (x (R a)) (zseg y a n) = zseg x (R a) (R (a + n) - R a).toNat := by
  induction n with
  | zero => intro a; simp [zseg]
  | succ n ih =>
    intro a
    have hs := h.succ a
    have hm := h.add_le (a + 1) n
    have hc : (!x (R a)) = x (R (a + 1)) := by
      rw [h.col_start a, h.col_start (a + 1), Int.bodd_add]
      cases x (R 0) <;> cases a.bodd <;> rfl
    rw [zseg_cons, E, hc, ih (a + 1),
      show (R (a + (n + 1 : ℕ)) - R a).toNat = val (y a) + (R (a + 1 + n) - R (a + 1)).toNat by
        rw [show a + ((n + 1 : ℕ) : ℤ) = a + 1 + n by push_cast; ring]; omega,
      zseg_add, ← hs]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [length_replicate] at hi
    simp only [getElem_replicate, zseg, getElem_map, getElem_range]
    rw [h.run a i hi, h.col_start a]

lemma E_cs (c : Bool) (y : ℤ → Bool) {a : ℤ} (ha : 0 ≤ a) :
    E c (cs y a) = zseg (Ex c y) (-1) (PZ y a).toNat := by
  have := (expZ_Ex c y).E_zseg a.toNat 0
  simp only [PZ_zero, zero_sub, Ex_neg_one, zero_add, Int.toNat_of_nonneg ha] at this
  rw [cs, this]; congr 1; omega

lemma trim_E_cs (c : Bool) (y : ℤ → Bool) {a : ℤ} (ha : 0 ≤ a) :
    trim (E c (cs y a)) = cs (Ex c y) (PZ y a - 2) := by
  rw [E_cs c y ha, trim_zseg, cs, neg_add_cancel]; congr 1; omega

lemma PZ_nonneg (y : ℤ → Bool) {a : ℤ} (ha : 0 ≤ a) : a ≤ PZ y a := by
  have := (expZ_Ex false y).mono ha
  simp at this; omega

lemma PZ_nonpos (y : ℤ → Bool) {a : ℤ} (ha : a ≤ 0) : PZ y a ≤ a := by
  have := (expZ_Ex false y).mono ha
  simp at this; omega

lemma valsum_cs (y : ℤ → Bool) {a : ℤ} (ha : 0 ≤ a) : (valsum (cs y a) : ℤ) = PZ y a := by
  have h1 := congrArg length (E_cs false y ha)
  have h2 := PZ_nonneg y ha
  rw [length_E, length_zseg] at h1
  omega

/-- One step of the finite graph is one step of the infinite pair. -/
lemma step_cs (c : Bool) (x y : ℤ → Bool) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    step (cs x a, cs y b) c = (cs (Ex c x) (PZ x a - 2), cs (Ex c y) (PZ y b - 2)) := by
  simp only [step, trim_E_cs c _ ha, trim_E_cs c _ hb]

lemma lens_cs (x y : ℤ → Bool) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lens (cs x a, cs y b) = (PZ x a - 2, PZ y b - 2) := by
  simp only [lens, valsum_cs _ ha, valsum_cs _ hb]

/-- **Nested windows**: if two words agree on `[-n, m)`, their expansions agree on the
expanded window, and the prefix sums agree there. -/
lemma Ex_congr (c : Bool) {x y : ℤ → Bool} {n m : ℕ}
    (h : ∀ i : ℤ, -n ≤ i → i < m → x i = y i) :
    PZ x m = PZ y m ∧ ∀ i : ℤ, -n - 1 ≤ i → i < PZ x m - 1 → Ex c x i = Ex c y i := by
  have e1 := expZ_Ex c x
  have e2 := expZ_Ex c y
  have hr := right_enc e1 e2 (a := 0) (b := 0) (m := m) (by simp [Ex_neg_one])
    (fun t ht => h _ (by omega) (by omega))
  have hl := left_enc e1 e2 (a := 0) (b := 0) (m := n)
    (by have c1 := e1.col_last 0; have c2 := e2.col_last 0
        simp only [PZ_zero, zero_sub, Ex_neg_one] at c1 c2 ⊢
        rw [c1, c2]) (fun t ht => h _ (by omega) (by omega))
  simp only [PZ_zero, zero_sub, zero_add] at hr hl
  refine ⟨by omega, fun i hi1 hi2 => ?_⟩
  rcases le_or_gt (-1) i with hi | hi
  · have := hr.2 (i + 1).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at this
    simpa using this
  · have g := PZ_nonpos x (a := -n) (by omega)
    have := hl.2 (-2 - i).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at this
    simpa [show -1 - 1 - (-2 - i) = i by ring] using this

/-! ### Core states -/

/-- The core predecessor of a core state. -/
def pre (s : Pair) : Pair := ((coreTable.find? fun e => e.2.2 == s).map fun e => e.1).getD s

/-- The colour of the core arrow into a core state. -/
def ccol (s : Pair) : Bool := ((coreTable.find? fun e => e.2.2 == s).map fun e => e.2.1).getD false

/-- What is used of the core table (kernel `decide`). -/
theorem core_facts : ∀ e ∈ coreTable,
    inCore e.1 = true ∧ inCore (pre e.1) = true ∧ step (pre e.1) (ccol e.1) = e.1 ∧
    lens (pre e.1) = ((e.1.1.length : ℤ), (e.1.2.length : ℤ)) ∧
    0 < e.1.1.length ∧ 0 < e.1.2.length ∧ e.1.1.length % 2 = e.1.2.length % 2 ∧
    e.1.1.getD 0 false ≠ e.1.2.getD 0 false ∧
    e.1.1.getD (e.1.1.length - 1) false ≠ e.1.2.getD (e.1.2.length - 1) false ∧
    pre e.2.2 = e.1 ∧ ccol e.2.2 = e.2.1 ∧ step e.1 e.2.1 = e.2.2 ∧ inCore e.2.2 = true := by
  decide

lemma mem_of_inCore {s : Pair} (h : inCore s = true) : ∃ e ∈ coreTable, e.1 = s := by
  simpa [inCore] using h

/-- A finite word extended by `1`s. -/
def fill (u : List Bool) : ℤ → Bool := fun i => if 0 ≤ i then u.getD i.toNat false else false

lemma cs_fill (u : List Bool) : cs (fill u) u.length = u := by
  apply List.ext_getElem (by simp [cs])
  intro i h1 h2
  simp [cs, zseg, fill, h2]

/-- The approximants of the infinite pair of a core state. -/
noncomputable def appr : ℕ → Pair → (ℤ → Bool) × (ℤ → Bool)
  | 0, s => (fill s.1, fill s.2)
  | n + 1, s => (Ex (ccol s) (appr n (pre s)).1, Ex (ccol s) (appr n (pre s)).2)

lemma appr_BA : ∀ (n : ℕ) {s : Pair}, inCore s = true →
    BA (appr n s).1 (appr n s).2 s.1.length s.2.length ∧
      cs (appr n s).1 s.1.length = s.1 ∧ cs (appr n s).2 s.2.length = s.2 := by
  intro n
  induction n with
  | zero =>
    intro s hs
    obtain ⟨e, he, rfl⟩ := mem_of_inCore hs
    obtain ⟨-, -, -, -, h1, h2, h3, h4, h5, -⟩ := core_facts e he
    refine ⟨⟨fun t => ?_, ?_, fun t => ?_, ?_⟩, cs_fill _, cs_fill _⟩
    · simp only [appr, fill]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simpa [appr, fill] using h4
    · simp [appr, fill, show (0 : ℤ) ≤ e.1.1.length + t by omega,
        show (0 : ℤ) ≤ e.1.2.length + t by omega,
        show ((e.1.1.length : ℤ) + t).toNat = e.1.1.length + t by omega,
        show ((e.1.2.length : ℤ) + t).toNat = e.1.2.length + t by omega]
    · simp only [appr, fill, show (0 : ℤ) ≤ e.1.1.length - 1 by omega,
        show (0 : ℤ) ≤ e.1.2.length - 1 by omega,
        show ((e.1.1.length : ℤ) - 1).toNat = e.1.1.length - 1 by omega,
        show ((e.1.2.length : ℤ) - 1).toNat = e.1.2.length - 1 by omega, ite_true]
      exact h5
  | succ n ih =>
    intro s hs
    obtain ⟨e, he, rfl⟩ := mem_of_inCore hs
    obtain ⟨-, hp, hst, hl, -⟩ := core_facts e he
    obtain ⟨e', he', hee⟩ := mem_of_inCore hp
    obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := core_facts e' he'
    rw [hee] at h1 h2 h3
    obtain ⟨hB, c1, c2⟩ := ih hp
    have hl' := lens_cs (appr n (pre e.1)).1 (appr n (pre e.1)).2
      (a := (pre e.1).1.length) (b := (pre e.1).2.length) (by omega) (by omega)
    have hst' := step_cs (ccol e.1) (appr n (pre e.1)).1 (appr n (pre e.1)).2
      (a := (pre e.1).1.length) (b := (pre e.1).2.length) (by omega) (by omega)
    rw [c1, c2] at hl' hst'
    rw [show ((pre e.1).1, (pre e.1).2) = pre e.1 from rfl, hl] at hl'
    rw [show ((pre e.1).1, (pre e.1).2) = pre e.1 from rfl, hst] at hst'
    simp only [Prod.mk.injEq] at hl'
    rw [← hl'.1, ← hl'.2] at hst'
    have hbd : ((pre e.1).1.length : ℤ).bodd = ((pre e.1).2.length : ℤ).bodd := by
      rw [Int.bodd_coe, Int.bodd_coe]; exact bodd_of_mod' h3
    have := hB.enc hbd (ccol e.1)
    rw [← hl'.1, ← hl'.2] at this
    exact ⟨this, (congrArg Prod.fst hst').symm, (congrArg Prod.snd hst').symm⟩

/-- Agreement of a pair with a core state's data on the window `[-k, length + k)`. -/
def Near (k : ℕ) (s : Pair) (q q' : (ℤ → Bool) × (ℤ → Bool)) : Prop :=
  (∀ i : ℤ, -k ≤ i → i < s.1.length + k → q.1 i = q'.1 i) ∧
  (∀ i : ℤ, -k ≤ i → i < s.2.length + k → q.2 i = q'.2 i)

/-- One expansion step along a core arrow lengthens the common window by one on both sides. -/
lemma Near.succ {k : ℕ} {s : Pair} (hs : inCore s = true) {q q' : (ℤ → Bool) × (ℤ → Bool)}
    (h : Near k (pre s) q q') (c1 : cs q.1 (pre s).1.length = (pre s).1)
    (c2 : cs q.2 (pre s).2.length = (pre s).2) :
    Near (k + 1) s (Ex (ccol s) q.1, Ex (ccol s) q.2) (Ex (ccol s) q'.1, Ex (ccol s) q'.2) := by
  obtain ⟨e, he, rfl⟩ := mem_of_inCore hs
  obtain ⟨-, -, -, hl, -⟩ := core_facts e he
  have hl' := lens_cs q.1 q.2 (a := (pre e.1).1.length) (b := (pre e.1).2.length)
    (by omega) (by omega)
  rw [c1, c2, show ((pre e.1).1, (pre e.1).2) = pre e.1 from rfl, hl] at hl'
  simp only [Prod.mk.injEq] at hl'
  have key : ∀ {x y : ℤ → Bool} {L L' : ℕ}, (∀ i : ℤ, -k ≤ i → i < L + k → x i = y i) →
      (L' : ℤ) = PZ x L - 2 → ∀ i : ℤ, -(k + 1 : ℕ) ≤ i → i < L' + (k + 1 : ℕ) →
      Ex (ccol e.1) x i = Ex (ccol e.1) y i := by
    intro x y L L' h hL i h1 h2
    have g := (expZ_Ex false x).add_le L k
    refine (Ex_congr (ccol e.1) (n := k) (m := L + k)
      (fun i h1 h2 => h i h1 (by push_cast at h2; omega))).2 i (by push_cast at h1; omega) ?_
    push_cast at h2 ⊢; omega
  exact ⟨key h.1 hl'.1, key h.2 hl'.2⟩

lemma appr_near : ∀ (n : ℕ) {s : Pair}, inCore s = true → Near n s (appr n s) (appr (n + 1) s) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    obtain ⟨-, a1, a2⟩ := appr_BA 0 hs
    obtain ⟨-, b1, b2⟩ := appr_BA 1 hs
    constructor
    · intro i h1 h2
      have := zseg_inj (a1.trans b1.symm) (i := i.toNat) (by simp; omega)
      simpa [Int.toNat_of_nonneg (show 0 ≤ i by simpa using h1)] using this
    · intro i h1 h2
      have := zseg_inj (a2.trans b2.symm) (i := i.toNat) (by simp; omega)
      simpa [Int.toNat_of_nonneg (show 0 ≤ i by simpa using h1)] using this
  | succ n ih =>
    intro s hs
    obtain ⟨e, he, rfl⟩ := mem_of_inCore hs
    have hp := (core_facts e he).2.1
    obtain ⟨-, a1, a2⟩ := appr_BA n hp
    exact (ih hp).succ hs a1 a2

/-- **The infinite pair of a core state** (limit of the nested approximants). -/
noncomputable def limW (s : Pair) : (ℤ → Bool) × (ℤ → Bool) :=
  (fun i => (appr (i.natAbs + 1) s).1 i, fun i => (appr (i.natAbs + 1) s).2 i)

lemma limW_near {s : Pair} (hs : inCore s = true) (n : ℕ) : Near n s (limW s) (appr n s) := by
  have mono : ∀ n d : ℕ, Near n s (appr n s) (appr (n + d) s) := by
    intro n d
    induction d with
    | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    | succ d ih =>
      have := appr_near (n + d) hs
      exact ⟨fun i h1 h2 => (ih.1 i h1 h2).trans (this.1 i (by push_cast; omega)
          (by push_cast; omega)),
        fun i h1 h2 => (ih.2 i h1 h2).trans (this.2 i (by push_cast; omega)
          (by push_cast; omega))⟩
  constructor
  · intro i h1 h2
    have e1 := (mono n (i.natAbs + 1)).1 i h1 h2
    have e2 := (mono (i.natAbs + 1) n).1 i (by omega) (by omega)
    rw [e1, add_comm]; exact e2
  · intro i h1 h2
    have e1 := (mono n (i.natAbs + 1)).2 i h1 h2
    have e2 := (mono (i.natAbs + 1) n).2 i (by omega) (by omega)
    rw [e1, add_comm]; exact e2

/-- A pair near every approximant is the limit pair. -/
lemma eq_limW {s : Pair} (hs : inCore s = true) {q : (ℤ → Bool) × (ℤ → Bool)}
    (h : ∀ n, Near n s q (appr n s)) : q = limW s := by
  refine Prod.ext ?_ ?_ <;> funext i
  · rw [(h (i.natAbs + 1)).1 i (by omega) (by omega),
      ← (limW_near hs (i.natAbs + 1)).1 i (by omega) (by omega)]
  · rw [(h (i.natAbs + 1)).2 i (by omega) (by omega),
      ← (limW_near hs (i.natAbs + 1)).2 i (by omega) (by omega)]

/-- The limit pairs follow the core arrows. -/
theorem limW_succ {s : Pair} (hs : inCore s = true) :
    limW s = (Ex (ccol s) (limW (pre s)).1, Ex (ccol s) (limW (pre s)).2) := by
  symm
  have hp : inCore (pre s) = true := by
    obtain ⟨e, he, rfl⟩ := mem_of_inCore hs; exact (core_facts e he).2.1
  have hcs : cs (limW (pre s)).1 (pre s).1.length = (pre s).1 ∧
      cs (limW (pre s)).2 (pre s).2.length = (pre s).2 := by
    obtain ⟨-, a1, a2⟩ := appr_BA 0 hp
    have hn := limW_near hp 0
    exact ⟨(zseg_congr fun i hi => hn.1 _ (by simp) (by simp at hi ⊢; omega)).trans a1,
      (zseg_congr fun i hi => hn.2 _ (by simp) (by simp at hi ⊢; omega)).trans a2⟩
  refine eq_limW hs fun n => ?_
  have h1 := (limW_near hp n).succ hs hcs.1 hcs.2
  have h2 := appr_near n hs
  exact ⟨fun i a b => (h1.1 i (by omega) (by omega)).trans (h2.1 i a b).symm,
    fun i a b => (h1.2 i (by omega) (by omega)).trans (h2.2 i a b).symm⟩

lemma limW_BA {s : Pair} (hs : inCore s = true) :
    BA (limW s).1 (limW s).2 s.1.length s.2.length ∧
      cs (limW s).1 s.1.length = s.1 ∧ cs (limW s).2 s.2.length = s.2 := by
  have h12 : 0 < s.1.length ∧ 0 < s.2.length := by
    obtain ⟨e, he, rfl⟩ := mem_of_inCore hs
    exact ⟨(core_facts e he).2.2.2.2.1, (core_facts e he).2.2.2.2.2.1⟩
  refine ⟨⟨fun t => ?_, ?_, fun t => ?_, ?_⟩, ?_, ?_⟩
  · have hn := limW_near hs (t + 1)
    rw [hn.1 _ (by omega) (by omega), hn.2 _ (by omega) (by omega)]
    exact (appr_BA _ hs).1.left t
  · have hn := limW_near hs 0
    rw [hn.1 _ (by omega) (by omega), hn.2 _ (by omega) (by omega)]
    exact (appr_BA _ hs).1.ne0
  · have hn := limW_near hs (t + 1)
    rw [hn.1 _ (by omega) (by omega), hn.2 _ (by omega) (by omega)]
    exact (appr_BA _ hs).1.right t
  · have hn := limW_near hs 0
    rw [hn.1 _ (by omega) (by omega), hn.2 _ (by omega) (by omega)]
    exact (appr_BA _ hs).1.neR
  · have hn := limW_near hs 0
    exact (zseg_congr fun i hi => hn.1 _ (by simp) (by simp at hi ⊢; omega)).trans
      (appr_BA 0 hs).2.1
  · have hn := limW_near hs 0
    exact (zseg_congr fun i hi => hn.2 _ (by simp) (by simp at hi ⊢; omega)).trans
      (appr_BA 0 hs).2.2

lemma limW_InX {s : Pair} (hs : inCore s = true) : InX (limW s).1 ∧ InX (limW s).2 := by
  have hc : ∀ n, inCore (pre^[n] s) = true := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨e, he, hh⟩ := mem_of_inCore ih
      rw [← hh]; exact (core_facts e he).2.1
  constructor
  · refine ⟨fun n => (limW (pre^[n] s)).1, fun n a => PZ (limW (pre^[n + 1] s)).1 a - 1, rfl,
      fun n => ?_⟩
    have := expZ_Ex (ccol (pre^[n] s)) (limW (pre^[n + 1] s)).1
    have h2 := congrArg Prod.fst (limW_succ (hc n))
    rw [← Function.iterate_succ_apply' pre] at h2
    simp only at h2 ⊢
    rw [h2]; exact this
  · refine ⟨fun n => (limW (pre^[n] s)).2, fun n a => PZ (limW (pre^[n + 1] s)).2 a - 1, rfl,
      fun n => ?_⟩
    have := expZ_Ex (ccol (pre^[n] s)) (limW (pre^[n + 1] s)).2
    have h2 := congrArg Prod.snd (limW_succ (hc n))
    rw [← Function.iterate_succ_apply' pre] at h2
    simp only at h2 ⊢
    rw [h2]; exact this

/-! ### Records and their pairs -/

/-- Expand both words with first colour `c`. -/
noncomputable def exq (q : (ℤ → Bool) × (ℤ → Bool)) (c : Bool) : (ℤ → Bool) × (ℤ → Bool) :=
  (Ex c q.1, Ex c q.2)

/-- The bi-infinite pair of a seed and a path. -/
noncomputable def realize (s : Pair) (p : List Bool) : (ℤ → Bool) × (ℤ → Bool) :=
  p.foldl exq (limW s)

/-- What is used of the records, checked in the kernel. -/
theorem rec_facts : records.all (fun r => inCore r.seed && (r.path.isEmpty || !inCore r.z) &&
    ((r.a - r.b) % 2 != 0 || (decide (0 < r.a) && decide (0 < r.b))) &&
    decide (r.path.length ≤ 10) && (!r.path.isEmpty || r.z == r.seed)) = true := by
  decide +kernel

theorem rec_parent : records.all (fun r => r.path.isEmpty ||
    records.any fun r' => r'.path == r.path.dropLast && r'.seed == r.seed) = true := by
  decide +kernel

theorem rec_nodup : (records.map fun r => (r.seed, r.path)).Nodup := by decide +kernel

lemma mem_exits_seed {r : Rec} {e : Pair × Bool × Pair} (he : e ∈ coreTable)
    (h : r ∈ exits e.1 12 [] e.1 [!e.2.1]) : r ∈ records := by
  unfold records recordsF; rw [mem_flatMap]; exact ⟨e, he, by simp [h]⟩

lemma rec_cases {r : Rec} (h : r ∈ records) : ∃ e ∈ coreTable,
    r = ⟨e.1, [], e.1.1.length, e.1.2.length, e.1⟩ ∨ r ∈ exits e.1 12 [] e.1 [!e.2.1] := by
  unfold records recordsF at h; rw [mem_flatMap] at h
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, by simpa using h⟩

lemma rec_fact {r : Rec} (h : r ∈ records) : inCore r.seed = true ∧
    (r.path ≠ [] → inCore r.z = false) ∧ ((r.a - r.b) % 2 = 0 → 0 < r.a ∧ 0 < r.b) ∧
    r.path.length ≤ 10 ∧ (r.path = [] → r.z = r.seed) := by
  have := List.all_eq_true.mp rec_facts r h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true',
    bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  refine ⟨h1, fun h => h2.resolve_left h, fun h => h3.resolve_left (by simpa using h), h4,
    fun h => h5.resolve_left (by simp [h])⟩

lemma bodd_iff_emod {a b : ℤ} : a.bodd = b.bodd ↔ (a - b) % 2 = 0 := by
  have h1 := Int.bodd_add_div2 a
  have h2 := Int.bodd_add_div2 b
  cases ha : a.bodd <;> cases hb : b.bodd <;> simp [ha, hb] at h1 h2 ⊢ <;> omega

lemma exits_real (seed : Pair) : ∀ (f : ℕ) (path : List Bool) (choices : List Bool)
    (q : (ℤ → Bool) × (ℤ → Bool)) (a b : ℤ), BA q.1 q.2 a b → a.bodd = b.bodd → 0 < a → 0 < b →
    (∀ r ∈ exits seed f path (cs q.1 a, cs q.2 b) choices,
      (r.a - r.b) % 2 = 0 → 0 < r.a ∧ 0 < r.b) →
    ∀ r ∈ exits seed f path (cs q.1 a, cs q.2 b) choices, ∃ ext, r.path = path ++ ext ∧
      r.seed = seed ∧ BA (ext.foldl exq q).1 (ext.foldl exq q).2 r.a r.b ∧
      r.z = (cs (ext.foldl exq q).1 r.a, cs (ext.foldl exq q).2 r.b) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ _ _ _ r hr; simp [exits] at hr
  | succ f ih =>
    intro path choices q a b hB hp ha hb H r hr
    simp only [exits, mem_flatMap] at hr H
    obtain ⟨c, hc, hr⟩ := hr
    have hs := step_cs c q.1 q.2 ha.le hb.le
    have hl := lens_cs q.1 q.2 ha.le hb.le
    have hB' := hB.enc hp c
    rw [hs, hl] at hr
    rw [mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨[c], rfl, rfl, hB', rfl⟩
    · have H1 := H ⟨seed, path ++ [c], _, _, _⟩ ⟨c, hc, mem_cons_self⟩
      rw [hl] at H1
      simp only at H1 hr
      split_ifs at hr with hpar
      · rw [beq_iff_eq] at hpar
        obtain ⟨p1, p2⟩ := H1 hpar
        obtain ⟨ext, e1, e2, e3, e4⟩ := ih (path ++ [c]) [false, true] (exq q c) _ _ hB'
          (bodd_iff_emod.2 hpar) p1 p2 (fun r hr => H r ⟨c, hc, by
            rw [hs, hl, mem_cons]; right; simp only [hpar, beq_self_eq_true, ite_true]
            exact hr⟩) r hr
        exact ⟨c :: ext, by simp [e1], e2, e3, e4⟩
      · simp at hr

/-- **Every record is realised** by a left-normalised bi-asymptotic pair of X, with its signed
lengths as cuts and its strings as central strings. -/
theorem record_real {r : Rec} (h : r ∈ records) :
    InX (realize r.seed r.path).1 ∧ InX (realize r.seed r.path).2 ∧
    BA (realize r.seed r.path).1 (realize r.seed r.path).2 r.a r.b ∧
    r.z = (cs (realize r.seed r.path).1 r.a, cs (realize r.seed r.path).2 r.b) := by
  have hX : ∀ (p : List Bool) (q : (ℤ → Bool) × (ℤ → Bool)), InX q.1 ∧ InX q.2 →
      InX (p.foldl exq q).1 ∧ InX (p.foldl exq q).2 := by
    intro p
    induction p with
    | nil => intro q h; exact h
    | cons c p ih => intro q h; exact ih _ ⟨InX_Ex h.1, InX_Ex h.2⟩
  have hs := (rec_fact h).1
  have hI := hX r.path _ (limW_InX hs)
  refine ⟨hI.1, hI.2, ?_⟩
  obtain ⟨e, he, h1 | h1⟩ := rec_cases h
  · subst h1
    obtain ⟨g1, g2, g3⟩ := limW_BA hs
    exact ⟨g1, Prod.ext g2.symm g3.symm⟩
  · have hc := (core_facts e he)
    obtain ⟨g1, g2, g3⟩ := limW_BA hc.1
    have key := exits_real e.1 12 [] [!e.2.1] (limW e.1) e.1.1.length e.1.2.length g1
      (by rw [Int.bodd_coe, Int.bodd_coe]; exact bodd_of_mod' hc.2.2.2.2.2.2.1)
      (by exact_mod_cast hc.2.2.2.2.1) (by exact_mod_cast hc.2.2.2.2.2.1)
    rw [g2, g3] at key
    obtain ⟨ext, e1, e2, e3, e4⟩ := key (fun r hr => (rec_fact (mem_exits_seed he hr)).2.2.1) r h1
    rw [List.nil_append] at e1
    rw [← e1, ← e2] at e3 e4
    exact ⟨e3, e4⟩

/-! ### Injectivity -/

lemma rec_ext {r r' : Rec} (h : r ∈ records) (h' : r' ∈ records) (e1 : r.seed = r'.seed)
    (e2 : r.path = r'.path) : r = r' :=
  List.inj_on_of_nodup_map rec_nodup h h' (by simp [e1, e2])

lemma realize_snoc (s : Pair) (p : List Bool) (c : Bool) :
    realize s (p ++ [c]) = exq (realize s p) c := by simp [realize]

lemma rec_unsnoc {s : Pair} {p : List Bool} {c : Bool} {r : Rec} (h : r ∈ records)
    (h1 : r.seed = s) (h2 : r.path = p ++ [c]) : ∃ r' ∈ records, r'.seed = s ∧ r'.path = p := by
  have := List.all_eq_true.mp rec_parent r h
  simp only [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at this
  rcases this with h0 | ⟨r', h', e1, e2⟩
  · simp [h2] at h0
  · exact ⟨r', h', e2.trans h1, by rw [e1, h2]; simp⟩

/-- A seed pair is not realised by a record with a nonempty path. -/
lemma seed_ne {r r' : Rec} (h : r ∈ records) (h' : r' ∈ records) (hp : r.path = [])
    (hp' : r'.path ≠ []) : realize r.seed r.path ≠ realize r'.seed r'.path := by
  intro he
  obtain ⟨-, i2, b1, z1⟩ := record_real h
  obtain ⟨-, -, b2, z2⟩ := record_real h'
  rw [← he] at b2 z2
  obtain ⟨u1, u2⟩ := b1.cuts_unique i2 b2
  have hz : r.z = r'.z := by rw [z1, z2, u1, u2]
  have f := rec_fact h
  have f' := (rec_fact h').2.1 hp'
  rw [← hz, f.2.2.2.2 hp, f.1] at f'
  exact absurd f' (by simp)

/-- **Distinct records give distinct pairs.** -/
theorem realize_inj {r r' : Rec} (h : r ∈ records) (h' : r' ∈ records)
    (he : realize r.seed r.path = realize r'.seed r'.path) : r = r' := by
  suffices H : ∀ (p p' : List Bool) (r r' : Rec), r ∈ records → r' ∈ records → r.path = p →
      r'.path = p' → realize r.seed r.path = realize r'.seed r'.path →
      r.seed = r'.seed ∧ p = p' by
    obtain ⟨a, b⟩ := H _ _ r r' h h' rfl rfl he
    exact rec_ext h h' a b
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro p' r r' h h' hp hp' he
    by_cases h0 : r'.path = []
    · refine ⟨?_, by rw [← hp', h0]⟩
      obtain ⟨-, i2, b1, z1⟩ := record_real h
      obtain ⟨-, -, b2, z2⟩ := record_real h'
      rw [← he] at b2 z2
      obtain ⟨u1, u2⟩ := b1.cuts_unique i2 b2
      rw [← (rec_fact h).2.2.2.2 hp, ← (rec_fact h').2.2.2.2 h0, z1, z2, u1, u2]
    · exact absurd he (seed_ne h h' hp h0)
  | append_singleton p c ih =>
    intro p' r r' h h' hp hp' he
    rcases List.eq_nil_or_concat p' with rfl | ⟨p1, c', rfl⟩
    · exact absurd he.symm (seed_ne h' h hp' (by simp [hp]))
    · rw [List.concat_eq_append] at hp' ⊢
      obtain ⟨t, ht, t1, t2⟩ := rec_unsnoc h rfl hp
      obtain ⟨t', ht', t1', t2'⟩ := rec_unsnoc h' rfl hp'
      rw [hp, hp', realize_snoc, realize_snoc] at he
      simp only [exq, Prod.mk.injEq] at he
      obtain ⟨hc, w1⟩ := Ex_injective he.1
      obtain ⟨-, w2⟩ := Ex_injective he.2
      obtain ⟨g1, g2⟩ := ih p1 t t' ht ht' t2 t2' (by
        rw [t1, t2, t1', t2']; exact Prod.ext w1 w2)
      exact ⟨by rw [← t1, ← t1', g1], by rw [g2, hc]⟩

/-! ### Surjectivity: the infinite ancestry -/

/-- An infinite ancestry of a pair: every level is left-normalised bi-asymptotic, and level `n`
is the common expansion of level `n + 1`, whose cuts have equal parity. -/
structure Anc (Q : ℕ → (ℤ → Bool) × (ℤ → Bool)) (a b : ℕ → ℤ) (c : ℕ → Bool) : Prop where
  X1 : ∀ n, InX (Q n).1
  X2 : ∀ n, InX (Q n).2
  ba : ∀ n, BA (Q n).1 (Q n).2 (a n) (b n)
  par : ∀ n, (a (n + 1)).bodd = (b (n + 1)).bodd
  ex : ∀ n, Q n = exq (Q (n + 1)) (c n)
  ea : ∀ n, a n = PZ (Q (n + 1)).1 (a (n + 1)) - 2
  eb : ∀ n, b n = PZ (Q (n + 1)).2 (b (n + 1)) - 2

lemma exists_anc {x y : ℤ → Bool} {a b : ℤ} (h : BA x y a b) (hx : InX x) (hy : InX y) :
    ∃ Q A B c, Anc Q A B c ∧ Q 0 = (x, y) ∧ A 0 = a ∧ B 0 = b := by
  let S := {t : ((ℤ → Bool) × (ℤ → Bool)) × ℤ × ℤ //
    InX t.1.1 ∧ InX t.1.2 ∧ BA t.1.1 t.1.2 t.2.1 t.2.2}
  have key : ∀ s : S, ∃ s' : S, (s'.1.2.1).bodd = (s'.1.2.2).bodd ∧
      s.1.1 = exq s'.1.1 (s.1.1.1 (-1)) ∧ s.1.2.1 = PZ s'.1.1.1 s'.1.2.1 - 2 ∧
      s.1.2.2 = PZ s'.1.1.2 s'.1.2.2 - 2 := by
    rintro ⟨⟨⟨x, y⟩, a, b⟩, h1, h2, h3⟩
    obtain ⟨x', y', a', b', k1, k2, k3, k4, k5, k6, k7, k8⟩ := h3.dec h1 h2
    exact ⟨⟨⟨⟨x', y'⟩, a', b'⟩, k1, k2, k3⟩, k4, Prod.ext k5 k6, k7, k8⟩
  choose nx k1 k2 k3 k4 using key
  let s0 : S := ⟨⟨⟨x, y⟩, a, b⟩, hx, hy, h⟩
  let T : ℕ → S := fun n => nx^[n] s0
  have hT : ∀ n, T (n + 1) = nx (T n) := fun n => Function.iterate_succ_apply' nx n s0
  refine ⟨fun n => (T n).1.1, fun n => (T n).1.2.1, fun n => (T n).1.2.2,
    fun n => (T n).1.1.1 (-1), ⟨fun n => (T n).2.1, fun n => (T n).2.2.1, fun n => (T n).2.2.2,
      fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩, rfl, rfl, rfl⟩
  · have := k1 (T n); rw [← hT n] at this; exact this
  · have := k2 (T n); rw [← hT n] at this; exact this
  · have := k3 (T n); rw [← hT n] at this; exact this
  · have := k4 (T n); rw [← hT n] at this; exact this

lemma NoT_InX {x : ℤ → Bool} (h : InX x) (i : ℤ) (h1 : x i = x (i + 1)) : x (i + 2) ≠ x (i + 1) := by
  obtain ⟨y, R, -, e⟩ := h.up; exact e.noT i h1

lemma noTriple_cs {x : ℤ → Bool} (h : InX x) (a : ℤ) : noTriple (cs x a) = true := by
  have := noTriple_wseg (f := fun i : ℕ => x i) (fun j hj => by
    have := NoT_InX h j (by push_cast at hj; exact hj)
    push_cast; exact this) a.toNat 0
  have e : wseg (fun i : ℕ => x i) 0 (0 + a.toNat) = cs x a := by
    simp [wseg, cs, zseg]
  rwa [e] at this

/-- Three consecutive letters of a word of X contain a 2. -/
lemma PZ_three {x : ℤ → Bool} (h : InX x) (a : ℤ) : PZ x a + 4 ≤ PZ x (a + 3) := by
  have h1 := PZ_succ x a; have h2 := PZ_succ x (a + 1); have h3 := PZ_succ x (a + 2)
  rw [show a + 1 + 1 = a + 2 by ring] at h2
  rw [show a + 2 + 1 = a + 3 by ring] at h3
  have := NoT_InX h a
  revert h1 h2 h3 this
  cases x a <;> cases x (a + 1) <;> cases x (a + 2) <;> simp [val] <;> omega

lemma PZ_nine {x : ℤ → Bool} (h : InX x) {a : ℤ} (ha : 9 ≤ a) : a + 3 ≤ PZ x a := by
  have h0 := PZ_three h 0; have h1 := PZ_three h 3; have h2 := PZ_three h 6
  have h3 := (expZ_Ex false x).mono ha
  simp only [PZ_zero] at h0; norm_num at h0 h1 h2; omega

/-- **Remote cuts are short** (NOTE.md §3): in `[1, 8]` from level `|a₀| + 1` on. -/
lemma remote {x : ℕ → ℤ → Bool} {a : ℕ → ℤ} (hx : ∀ n, InX (x n))
    (ha : ∀ n, a n = PZ (x (n + 1)) (a (n + 1)) - 2) {n : ℕ} (hn : (a 0).natAbs < n) :
    1 ≤ a n ∧ a n ≤ 8 := by
  have lo : ∀ n, a n ≤ 0 → a 0 ≤ a n - 2 * n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h
      have := PZ_nonpos (x (n + 1)) h
      have e := ha n
      have := ih (by omega)
      push_cast; omega
  have hi : ∀ n, 9 ≤ a n → a n + n ≤ a 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h
      have := PZ_nine (hx (n + 1)) h
      have e := ha n
      have := ih (by omega)
      push_cast; omega
  have h1 := lo n; have h2 := hi n
  omega

namespace Anc

variable {Q : ℕ → (ℤ → Bool) × (ℤ → Bool)} {a b : ℕ → ℤ} {c : ℕ → Bool}

lemma shift (h : Anc Q a b c) (m : ℕ) :
    Anc (fun n => Q (m + n)) (fun n => a (m + n)) (fun n => b (m + n)) (fun n => c (m + n)) :=
  ⟨fun _ => h.X1 _, fun _ => h.X2 _, fun _ => h.ba _, fun _ => h.par _, fun _ => h.ex _,
    fun _ => h.ea _, fun _ => h.eb _⟩

/-- The central strings at level `n`. -/
def st (Q : ℕ → (ℤ → Bool) × (ℤ → Bool)) (a b : ℕ → ℤ) (n : ℕ) : Pair :=
  (cs (Q n).1 (a n), cs (Q n).2 (b n))

/-- The colours from level `n` down to level `0`. -/
def cols (c : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => c n :: cols c n

lemma length_cols (c : ℕ → Bool) (n : ℕ) : (cols c n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cols, ih]

lemma foldl_cols (h : Anc Q a b c) (n : ℕ) : (cols c n).foldl exq (Q n) = Q 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cols, foldl_cons, ← h.ex n, ih]

lemma step_st (h : Anc Q a b c) {n : ℕ} (h1 : 0 ≤ a (n + 1)) (h2 : 0 ≤ b (n + 1)) :
    step (st Q a b (n + 1)) (c n) = st Q a b n ∧ lens (st Q a b (n + 1)) = (a n, b n) := by
  constructor
  · rw [st, step_cs _ _ _ h1 h2, ← h.ea n, ← h.eb n, st, h.ex n]; rfl
  · rw [st, lens_cs _ _ h1 h2, ← h.ea n, ← h.eb n]

/-- The walk down from level `n + 1` is a branch of the exit tree. -/
lemma follow (h : Anc Q a b c) (seed : Pair) : ∀ (n f : ℕ) (path choices : List Bool), n < f →
    0 < a (n + 1) → 0 < b (n + 1) → c n ∈ choices →
    (∀ r ∈ exits seed f path (st Q a b (n + 1)) choices,
      (r.a - r.b) % 2 = 0 → 0 < r.a ∧ 0 < r.b) →
    ∃ r ∈ exits seed f path (st Q a b (n + 1)) choices, r.path = path ++ cols c (n + 1) ∧
      r.seed = seed ∧ r.a = a 0 ∧ r.b = b 0 ∧ r.z = st Q a b 0 := by
  intro n
  induction n with
  | zero =>
    intro f path choices hf h1 h2 hc _
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨s1, s2⟩ := h.step_st h1.le h2.le
    refine ⟨⟨seed, path ++ [c 0], (lens (st Q a b 1)).1, (lens (st Q a b 1)).2,
      step (st Q a b 1) (c 0)⟩, ?_, rfl, rfl, by simp only [s2], by simp only [s2], s1⟩
    rw [exits, mem_flatMap]; exact ⟨_, hc, mem_cons_self⟩
  | succ n ih =>
    intro f path choices hf h1 h2 hc H
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨s1, s2⟩ := h.step_st h1.le h2.le
    have hpar : (a (n + 1) - b (n + 1)) % 2 = 0 := bodd_iff_emod.1 (h.par n)
    have sub : ∀ r, r ∈ exits seed f (path ++ [c (n + 1)]) (st Q a b (n + 1)) [false, true] →
        r ∈ exits seed (f + 1) path (st Q a b (n + 1 + 1)) choices := by
      intro r hr
      rw [exits, mem_flatMap]
      refine ⟨_, hc, ?_⟩
      simp only [s1, s2, hpar, beq_self_eq_true, ite_true]
      exact mem_cons_of_mem _ hr
    have p := H ⟨seed, path ++ [c (n + 1)], a (n + 1), b (n + 1), st Q a b (n + 1)⟩ (by
      rw [exits, mem_flatMap]
      refine ⟨_, hc, ?_⟩
      simp only [s1, s2]; exact mem_cons_self) hpar
    obtain ⟨r, hr, e1, e2⟩ := ih f (path ++ [c (n + 1)]) [false, true] (by omega) p.1 p.2
      (by cases c n <;> simp) (fun r hr => H r (sub r hr))
    exact ⟨r, sub r hr, by rw [e1, append_assoc]; rfl, e2⟩

lemma getD_cs {x : ℤ → Bool} {a : ℤ} {i : ℕ} (hi : (i : ℤ) < a) : (cs x a)[i]? = some (x i) := by
  simp only [cs, zseg, List.getElem?_map]
  rw [List.getElem?_range (by omega)]; simp

lemma vtx_st (h : Anc Q a b c) {n : ℕ} (ha : 1 ≤ a (n + 1) ∧ a (n + 1) ≤ 8)
    (hb : 1 ≤ b (n + 1) ∧ b (n + 1) ≤ 8) : vtx (st Q a b (n + 1)) = true := by
  have l1 : (cs (Q (n + 1)).1 (a (n + 1))).length = (a (n + 1)).toNat := by simp [cs]
  have l2 : (cs (Q (n + 1)).2 (b (n + 1))).length = (b (n + 1)).toNat := by simp [cs]
  have hp := bodd_iff_emod.1 (h.par n)
  have hne := (h.ba (n + 1)).ne0
  have hnr := (h.ba (n + 1)).neR
  simp only [vtx, st, isVertex, noTriple_cs (h.X1 _), noTriple_cs (h.X2 _), l1, l2,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, and_true,
    List.getLast?_eq_getElem?, List.head?_eq_getElem?]
  rw [getD_cs (by omega), getD_cs (by omega), getD_cs (by omega), getD_cs (by omega)]
  refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ⟨by omega, ?_⟩, ?_⟩
  · simpa using hne
  · rw [show (((a (n + 1)).toNat - 1 : ℕ) : ℤ) = a (n + 1) - 1 by omega,
      show (((b (n + 1)).toNat - 1 : ℕ) : ℤ) = b (n + 1) - 1 by omega]
    simpa using hnr

/-- No walk of five edges avoids the core, checked in the kernel. -/
theorem no_avoid' : V0.all (fun v => !avoidWalk 5 v) = true := by decide +kernel

/-- The other colour leaves the core. -/
theorem core_other : ∀ e ∈ coreTable, inCore (step e.1 (!e.2.1)) = false := by decide

/-- The core is reached at arbitrarily high levels. -/
lemma core_often (h : Anc Q a b c) (N : ℕ) : ∃ n, N ≤ n ∧ inCore (st Q a b n) = true := by
  by_contra hcon
  push Not at hcon
  set M := N + (a 0).natAbs + (b 0).natAbs + 1 with hM
  have ra : ∀ n, M ≤ n → 1 ≤ a n ∧ a n ≤ 8 := fun n hn => remote h.X1 h.ea (by omega)
  have rb : ∀ n, M ≤ n → 1 ≤ b n ∧ b n ≤ 8 := fun n hn => remote h.X2 h.eb (by omega)
  have hv : ∀ i, vtx (st Q a b (M + i)) = true := fun i => by
    obtain ⟨m, hm⟩ : ∃ m, M + i = m + 1 := ⟨M + i - 1, by omega⟩
    have r1 := ra (M + i) (by omega); have r2 := rb (M + i) (by omega)
    rw [hm] at r1 r2 ⊢
    exact h.vtx_st r1 r2
  have hw := avoid_of_walk (fun i => st Q a b (M + i)) (fun i => c (M + i)) 5
    (fun i _ => ((h.step_st (n := M + i) (by have := ra (M + i + 1) (by omega); omega)
      (by have := rb (M + i + 1) (by omega); omega)).1).symm)
    (fun i _ => ⟨hv i, by simpa using hcon (M + i) (by omega)⟩)
  have := List.all_eq_true.mp no_avoid' _ (mem_V0 (hv 5))
  rw [hw] at this; simp at this

lemma pos_of_core (_h : Anc Q a b c) {n : ℕ} (hc : inCore (st Q a b n) = true) :
    0 < a n ∧ 0 < b n := by
  obtain ⟨e, he, hh⟩ := mem_of_inCore hc
  have := core_facts e he
  have h1 := this.2.2.2.2.1; have h2 := this.2.2.2.2.2.1
  rw [hh] at h1 h2
  simp only [st, cs, length_zseg] at h1 h2
  omega

/-- Leaving the core at level `n + 1`: the rest of the walk is a record. -/
lemma leave (h : Anc Q a b c) {n : ℕ} (hc : inCore (st Q a b (n + 1)) = true)
    (hn : inCore (st Q a b n) = false) :
    n + 1 ≤ 10 ∧ ∃ r ∈ records, r.seed = st Q a b (n + 1) ∧ r.path = cols c (n + 1) ∧
      r.a = a 0 ∧ r.b = b 0 := by
  have gen : ∀ {Q : ℕ → (ℤ → Bool) × (ℤ → Bool)} {a b : ℕ → ℤ} {c : ℕ → Bool}, Anc Q a b c →
      ∀ n < 12, inCore (st Q a b (n + 1)) = true → inCore (st Q a b n) = false →
      ∃ r ∈ records, r.seed = st Q a b (n + 1) ∧ r.path = cols c (n + 1) ∧
        r.a = a 0 ∧ r.b = b 0 := by
    intro Q a b c h n hn12 hc hn
    obtain ⟨p1, p2⟩ := h.pos_of_core hc
    obtain ⟨e, he, hh⟩ := mem_of_inCore hc
    have hs := (h.step_st p1.le p2.le).1
    have hcol : c n = !e.2.1 := by
      by_contra hne
      have : c n = e.2.1 := by revert hne; cases c n <;> cases e.2.1 <;> simp
      rw [this, ← hh, (core_facts e he).2.2.2.2.2.2.2.2.2.2.2.1] at hs
      rw [← hs, (core_facts e he).2.2.2.2.2.2.2.2.2.2.2.2] at hn
      exact absurd hn (by simp)
    obtain ⟨r, hr, e1, e2, e3, e4, -⟩ := h.follow e.1 n 12 [] [!e.2.1] hn12 p1 p2 (by simp [hcol])
      (fun r hr => (rec_fact (mem_exits_seed he (hh ▸ hr))).2.2.1)
    exact ⟨r, mem_exits_seed he (hh ▸ hr), e2.trans hh, by simpa using e1, e3, e4⟩
  have h10 : n + 1 ≤ 10 := by
    by_contra hgt
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    obtain ⟨r, hr, -, e, -⟩ := gen (h.shift m) 10 (by omega) hc hn
    have := (rec_fact hr).2.2.2.1
    rw [e, length_cols] at this; omega
  exact ⟨h10, gen h n (by omega) hc hn⟩

/-- From level 10 on, every level is a core state. -/
lemma core_tail (h : Anc Q a b c) {n : ℕ} (hn : 10 ≤ n) : inCore (st Q a b n) = true := by
  obtain ⟨m, hm, hc⟩ := h.core_often n
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => exact hc
  | succ d ih =>
    refine ih ?_
    by_contra hn'
    have := (h.leave (n := n + d) hc (by simpa using hn')).1
    omega

/-- If all levels from `N` on are core states, level `N` is the limit pair of its state. -/
lemma eq_limW_st (h : Anc Q a b c) {N : ℕ} (hN : ∀ n, N ≤ n → inCore (st Q a b n) = true) :
    Q N = limW (st Q a b N) := by
  have hpre : ∀ n, N ≤ n → pre (st Q a b n) = st Q a b (n + 1) ∧ ccol (st Q a b n) = c n := by
    intro n hn
    have hc := hN (n + 1) (by omega)
    obtain ⟨p1, p2⟩ := h.pos_of_core hc
    obtain ⟨e, he, hh⟩ := mem_of_inCore hc
    have hs := (h.step_st p1.le p2.le).1
    have f := core_facts e he
    have hcol : c n = e.2.1 := by
      by_contra hne
      have : c n = !e.2.1 := by revert hne; cases c n <;> cases e.2.1 <;> simp
      rw [this, ← hh] at hs
      have g := core_other e he
      rw [hs, hN n hn] at g; exact absurd g (by simp)
    rw [hcol, ← hh, f.2.2.2.2.2.2.2.2.2.2.2.1] at hs
    rw [← hs, f.2.2.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.2.1, hh, hcol]
    exact ⟨rfl, rfl⟩
  have hl : ∀ n, N ≤ n → (((st Q a b n).1.length : ℤ) = a n ∧ ((st Q a b n).2.length : ℤ) = b n) := by
    intro n hn
    have := h.pos_of_core (hN n hn)
    simp only [st, cs, length_zseg]; omega
  refine eq_limW (hN N le_rfl) fun k => ?_
  have : ∀ k n, N ≤ n → Near k (st Q a b n) (Q n) (appr k (st Q a b n)) := by
    intro k
    induction k with
    | zero =>
      intro n hn
      obtain ⟨-, b1, b2⟩ := appr_BA 0 (hN n hn)
      obtain ⟨l1, l2⟩ := hl n hn
      rw [l1] at b1; rw [l2] at b2
      have b1' : cs (appr 0 (st Q a b n)).1 (a n) = cs (Q n).1 (a n) := b1
      have b2' : cs (appr 0 (st Q a b n)).2 (b n) = cs (Q n).2 (b n) := b2
      constructor
      · intro i h1 h2
        have := zseg_inj b1' (i := i.toNat) (by omega)
        simpa [Int.toNat_of_nonneg (show 0 ≤ i by simpa using h1)] using this.symm
      · intro i h1 h2
        have := zseg_inj b2' (i := i.toNat) (by omega)
        simpa [Int.toNat_of_nonneg (show 0 ≤ i by simpa using h1)] using this.symm
    | succ k ih =>
      intro n hn
      obtain ⟨g1, g2⟩ := hpre n hn
      obtain ⟨l1, l2⟩ := hl (n + 1) (by omega)
      have hx := ih (n + 1) (by omega)
      rw [← g1] at hx l1 l2
      have := hx.succ (hN n hn) (by rw [l1, g1]; rfl) (by rw [l2, g1]; rfl)
      rw [g2] at this
      rw [show appr (k + 1) (st Q a b n) = (Ex (c n) (appr k (pre (st Q a b n))).1,
        Ex (c n) (appr k (pre (st Q a b n))).2) by rw [← g2]; rfl]
      rw [h.ex n]; exact this
  exact this k N le_rfl

end Anc

/-- **Every left-normalised bi-asymptotic pair of X is the pair of a record**, with the record's
signed lengths as its cuts (NOTE.md §§3–4). -/
theorem exists_record {x y : ℤ → Bool} {a b : ℤ} (h : BA x y a b) (hx : InX x) (hy : InX y) :
    ∃ r ∈ records, realize r.seed r.path = (x, y) ∧ r.a = a ∧ r.b = b := by
  classical
  obtain ⟨Q, A, B, c, hA, h0, ha, hb⟩ := exists_anc h hx hy
  have hex : ∃ N, ∀ n, N ≤ n → inCore (Anc.st Q A B n) = true := ⟨10, fun n hn => hA.core_tail hn⟩
  have hs := Nat.find_spec hex
  have hm := fun m => Nat.find_min hex (m := m)
  generalize Nat.find hex = N at hs hm
  have hl := hA.eq_limW_st hs
  rcases N with _ | N
  · have hc := hs 0 le_rfl
    obtain ⟨e, he, hh⟩ := mem_of_inCore hc
    refine ⟨⟨e.1, [], e.1.1.length, e.1.2.length, e.1⟩, ?_, ?_, ?_, ?_⟩
    · unfold records recordsF; rw [mem_flatMap]; exact ⟨e, he, by simp⟩
    · show limW e.1 = _
      rw [hh, ← hl, h0]
    · have := hA.pos_of_core hc
      simp only [hh, Anc.st, cs, length_zseg]; omega
    · have := hA.pos_of_core hc
      simp only [hh, Anc.st, cs, length_zseg]; omega
  · have hN : inCore (Anc.st Q A B N) = false := by
      by_contra hcon
      refine hm N (by omega) fun n hn => ?_
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · simpa using hcon
      · exact hs n hlt
    obtain ⟨-, r, hr, e1, e2, e3, e4⟩ := hA.leave (hs (N + 1) le_rfl) hN
    exact ⟨r, hr, by rw [realize, e1, e2, ← hl, hA.foldl_cols, h0], e3.trans ha, e4.trans hb⟩
