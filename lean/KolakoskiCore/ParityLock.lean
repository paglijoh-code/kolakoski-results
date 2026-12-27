import KolakoskiCore.Kseq

/-!
# Parity lock ⇒ morphic (published note `structure/parity-lock-morphicity`)

* `IsFixedPt`, `Morphic`: fixed points of substitutions, and letter codings of a prolongable fixed
  point `σ^ω(a)` of a nonerasing substitution on a finite alphabet. `fixedPt_unique`: such a fixed
  point is determined by its first letter.
* `fixedPt_of_determined`: a sequence whose letters determine their children is a fixed point of
  a nonerasing substitution on its set of values.
* `Lock h` (parity lock), `Lock.mono`, `no_lock_of_witness`.
* **(II) ⇒ morphic:** `lock_morphic` (the block substitution on length-`h` windows of
  `κ = K₂K₃…`), and via columns: `lock_col`, `lock_finite_cols` (a lock gives finitely many
  columns), `cols_morphic` (finitely many columns ⇒ morphic), `lock_morphic'`.
* Theorem C's arithmetic `thmC_arith`; Lemma 7's parity of `u` (`lemma7_u_odd`, settling the index
  typo) and numerical constants (`lemma7_consts`).

No `sorry`, no `native_decide`.
-/

namespace Kol
namespace PL

open List

/-! ### Substitutions, fixed points, morphic words -/

/-- `x` is a fixed point of the substitution `σ`: the blocks `σ (x i)` tile `x` in order, block
`i` starting at `pos i`. -/
def IsFixedPt {α : Type} (σ : α → List α) (x : ℕ → α) : Prop :=
  ∃ pos : ℕ → ℕ, pos 0 = 0 ∧ ∀ i, pos (i + 1) = pos i + (σ (x i)).length ∧
    ∀ j (hj : j < (σ (x i)).length), x (pos i + j) = (σ (x i))[j]

/-- A sequence over `{1,2}` is *morphic* if it is a letter coding of a fixed point `σ^ω(a)` of a
nonerasing substitution on a finite alphabet (`σ a` begins with `a` and has length `≥ 2`). -/
def Morphic (y : ℕ → Bool) : Prop :=
  ∃ (α : Type) (_ : Finite α) (σ : α → List α) (x : ℕ → α) (τ : α → Bool),
    (∀ a, σ a ≠ []) ∧ IsFixedPt σ x ∧ 2 ≤ (σ (x 0)).length ∧ ∀ i, y i = τ (x i)

/-- A fixed point of a nonerasing substitution with `|σ(x₀)| ≥ 2` is determined by its first
letter: it is `σ^ω(x₀)`. -/
theorem fixedPt_unique {α : Type} (σ : α → List α) (hne : ∀ a, σ a ≠ []) (x y : ℕ → α)
    (hx : IsFixedPt σ x) (hy : IsFixedPt σ y) (h0 : x 0 = y 0) (h2 : 2 ≤ (σ (x 0)).length) :
    x = y := by
  obtain ⟨px, px0, hpx⟩ := hx
  obtain ⟨py, py0, hpy⟩ := hy
  have hlen : ∀ a, 1 ≤ (σ a).length := fun a => List.length_pos_iff.mpr (hne a)
  -- positions grow: px n ≥ n + 1 for n ≥ 1
  have hgrow : ∀ n, n + 2 ≤ px (n + 1) := by
    intro n; induction n with
    | zero => rw [(hpx 0).1, px0]; omega
    | succ n ih => rw [(hpx (n + 1)).1]; have := hlen (x (n + 1)); omega
  have key : ∀ n, ∀ i < n, x i = y i := by
    intro n; induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact h0
      -- positions agree up to `i`
      have hp : ∀ t ≤ i, px t = py t := by
        intro t ht; induction t with
        | zero => rw [px0, py0]
        | succ t iht =>
          rw [(hpx t).1, (hpy t).1, iht (by omega), ih t (by omega)]
      obtain ⟨t, ht1, hmin⟩ : ∃ t, i < px (t + 1) ∧ ∀ s < t, ¬ i < px (s + 1) := by
        have hex : ∃ t, i < px (t + 1) := ⟨i, by have := hgrow i; omega⟩
        exact ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
      have ht2 : px t ≤ i := by
        cases t with
        | zero => rw [px0]; omega
        | succ t' => exact not_lt.mp (hmin t' (by omega))
      have htn : t < i := by
        by_contra hc
        have h1 := hmin (i - 1) (by omega)
        have h2 := hgrow (i - 1)
        rw [show i - 1 + 1 = i by omega] at h1 h2
        omega
      have hxt : x t = y t := ih t (by omega)
      have hj : i - px t < (σ (x t)).length := by rw [(hpx t).1] at ht1; omega
      have e1 := (hpx t).2 (i - px t) hj
      have hj' : i - py t < (σ (y t)).length := by rw [← hp t htn.le, ← hxt]; exact hj
      have e2 := (hpy t).2 (i - py t) hj'
      rw [show px t + (i - px t) = i by omega] at e1
      rw [show py t + (i - py t) = i by rw [← hp t htn.le]; omega] at e2
      rw [e1, e2]
      simp only [hxt, hp t htn.le]
  funext n; exact key (n + 1) n (by omega)

/-- **Determinism gives a substitution.** Let `x` take finitely many values and let block `i` of
children start at `pos i` with `c i ≥ 1` children. If equal letters always have equal children,
then `x` is a fixed point of a nonerasing substitution on the (finite) set of its values. -/
theorem fixedPt_of_determined {α : Type} (x : ℕ → α) (pos c : ℕ → ℕ) (hp0 : pos 0 = 0)
    (hps : ∀ i, pos (i + 1) = pos i + c i) (hc : ∀ i, 1 ≤ c i)
    (hdet : ∀ i m, x i = x m → c i = c m ∧ ∀ j < c i, x (pos i + j) = x (pos m + j)) :
    ∃ σ : Set.range x → List (Set.range x), (∀ a, σ a ≠ []) ∧
      IsFixedPt σ (fun i => ⟨x i, i, rfl⟩) ∧ ∀ i, (σ ⟨x i, i, rfl⟩).length = c i := by
  classical
  let rep : Set.range x → ℕ := fun a => Nat.find a.2
  have hrep : ∀ a, x (rep a) = a := fun a => Nat.find_spec a.2
  let σ : Set.range x → List (Set.range x) := fun a =>
    (List.range (c (rep a))).map fun j => ⟨x (pos (rep a) + j), _, rfl⟩
  have hrep_i : ∀ i, x (rep ⟨x i, i, rfl⟩) = x i := fun i => hrep _
  have hlen : ∀ i, (σ ⟨x i, i, rfl⟩).length = c i := by
    intro i; simp only [σ, length_map, length_range]
    exact ((hdet _ _ (hrep_i i)).1)
  refine ⟨σ, ?_, ⟨pos, hp0, fun i => ⟨by rw [hlen, hps], fun j hj => ?_⟩⟩, hlen⟩
  · intro a; simp only [σ, ne_eq, map_eq_nil_iff, range_eq_nil]; have := hc (rep a); omega
  · simp only [σ, getElem_map, getElem_range]
    have hj' : j < c i := by rw [← hlen i]; exact hj
    apply Subtype.ext
    exact (hdet i _ (hrep_i i).symm).2 j hj'


/-! ### The Kolakoski word: parity lock, windows and columns -/

/-- `κ = K₂K₃…` (`kap i = k (i + 1)`). -/
def kap (i : ℕ) : Bool := k (i + 1)

/-- A *parity lock of length `h`*: every length-`h` factor occurs at one parity only. -/
def Lock (h : ℕ) : Prop := ∀ i j, seg i (i + h) = seg j (j + h) → i.bodd = j.bodd

/-- The column of the cut `i`: the parities of `i, P i, P² i, …`. -/
def col (i : ℕ) : ℕ → Bool := fun n => (P^[n] i).bodd

lemma P_add_le (a t : ℕ) : P a + t ≤ P (a + t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [show a + (t + 1) = (a + t) + 1 by ring, P_succ]; have := val_pos (k (a + t)); omega

lemma seg_take {a b t : ℕ} (h : a + t ≤ b) : (seg a b).take t = seg a (a + t) := by
  rw [← seg_append (Nat.le_add_right a t) h, List.take_left']; rw [length_seg]; omega

lemma seg_drop {a b j : ℕ} : (seg a b).drop j = seg (a + j) b := by
  simp [seg, List.drop_drop]

lemma lock_pos {h : ℕ} (hl : Lock h) : 1 ≤ h := by
  by_contra h0; push Not at h0
  have := hl 0 1 (by interval_cases h; simp [seg_self])
  simp at this

/-- Under a lock, the window at `i` determines its letter and the windows starting in the first
expanded run (the note's block substitution `σ⟨v⟩`). -/
lemma lock_children {h : ℕ} (hl : Lock h) {i m : ℕ} (he : seg i (i + h) = seg m (m + h)) :
    k i = k m ∧ ∀ j < val (k i), seg (P i + j) (P i + j + h) = seg (P m + j) (P m + j + h) := by
  have h1 := lock_pos hl
  have hk : k i = k m := by
    have e1 := seg_cons (show i < i + h by omega); have e2 := seg_cons (show m < m + h by omega)
    rw [e1, e2] at he; exact (List.cons.inj he).1
  refine ⟨hk, fun j hj => ?_⟩
  have hb := hl i m he
  have hE : seg (P i) (P (i + h)) = seg (P m) (P (m + h)) := by
    rw [← E_seg (by omega), ← E_seg (by omega), hb, he]
  have bi : P i + j + h ≤ P (i + h) := by
    have := P_add_le (i + 1) (h - 1); rw [P_succ] at this
    rw [show i + 1 + (h - 1) = i + h by omega] at this; omega
  have bm : P m + j + h ≤ P (m + h) := by
    have := P_add_le (m + 1) (h - 1); rw [P_succ, ← hk] at this
    rw [show m + 1 + (h - 1) = m + h by omega] at this; omega
  have ei : seg (P i + j) (P i + j + h) = ((seg (P i) (P (i + h))).drop j).take h := by
    rw [seg_drop, seg_take bi]
  have em : seg (P m + j) (P m + j + h) = ((seg (P m) (P (m + h))).drop j).take h := by
    rw [seg_drop, seg_take bm]
  rw [ei, em, hE]

/-- **(II) ⇒ morphic** (the block substitution of [CH, proof of Thm 1.40(ii)], run without
recurrence): under a parity lock, `κ = K₂K₃…` is a letter coding of `σ^ω(b₀)` for a nonerasing
substitution `σ` on the finitely many length-`h` windows. -/
theorem lock_morphic {h : ℕ} (hl : Lock h) : Morphic kap := by
  have h1 := lock_pos hl
  have hP1 : P 1 = 1 := by rw [P_succ, P_zero, show k 0 = false from by
    have := k_P 0; rwa [P_zero] at this]; rfl
  have hk1 : k 1 = true := by have := k_P 1; rwa [hP1] at this
  have hP1le : ∀ i, 1 ≤ P (i + 1) := fun i => by
    have := P_mono (show 1 ≤ i + 1 by omega); omega
  let x : ℕ → List Bool := fun i => seg (i + 1) (i + 1 + h)
  obtain ⟨σ, hne, hfix, hlen⟩ := fixedPt_of_determined x (fun i => P (i + 1) - 1)
    (fun i => val (k (i + 1))) (by simp [hP1])
    (fun i => by have := hP1le i; rw [show i + 1 + 1 = (i + 1) + 1 by rfl, P_succ]; omega)
    (fun i => val_pos _)
    (fun i m he => by
      obtain ⟨hk, hc⟩ := lock_children hl he
      refine ⟨by rw [hk], fun j hj => ?_⟩
      have := hc j hj
      simp only [x]
      rw [show P (i + 1) - 1 + j + 1 = P (i + 1) + j by have := hP1le i; omega,
        show P (m + 1) - 1 + j + 1 = P (m + 1) + j by have := hP1le m; omega]
      exact this)
  have hfin : (Set.range x).Finite :=
    (List.finite_length_eq (α := Bool) (n := h)).subset (by
      rintro _ ⟨i, rfl⟩; simp [x, length_seg])
  have := hfin.to_subtype
  refine ⟨Set.range x, inferInstance, σ, fun i => ⟨x i, i, rfl⟩, fun a => a.1.headD false, hne,
    hfix, by rw [hlen]; simp [hk1, val], fun i => ?_⟩
  simp only [x, kap]; rw [seg_cons (by omega)]; rfl

/-- **Column formulation, (II) ⇒ finitely many columns:** under a lock of length `h`, the next
`h` letters after a cut determine its whole column. -/
lemma lock_col {h : ℕ} (hl : Lock h) : ∀ {i m : ℕ}, seg i (i + h) = seg m (m + h) → col i = col m := by
  have h1 := lock_pos hl
  intro i m he; funext n
  induction n generalizing i m with
  | zero => exact hl i m he
  | succ n ih =>
    simp only [col, Function.iterate_succ_apply]
    apply ih
    have hb := hl i m he
    have hE : seg (P i) (P (i + h)) = seg (P m) (P (m + h)) := by
      rw [← E_seg (by omega), ← E_seg (by omega), hb, he]
    rw [← seg_take (P_add_le i h), ← seg_take (P_add_le m h), hE]

theorem lock_finite_cols {h : ℕ} (hl : Lock h) : (Set.range col).Finite := by
  classical
  have hS := (List.finite_length_eq (α := Bool) (n := h))
  have := hS.to_subtype
  let g : {l : List Bool | l.length = h} → (ℕ → Bool) := fun w =>
    if hw : ∃ i, seg i (i + h) = w.1 then col (Nat.find hw) else fun _ => false
  apply (Set.finite_range g).subset
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨seg i (i + h), by simp [length_seg]⟩, ?_⟩
  have hw : ∃ j, seg j (j + h) = seg i (i + h) := ⟨i, rfl⟩
  simp only [g, hw, ↓reduceDIte]
  exact lock_col hl (Nat.find_spec hw)

lemma k_run {a j : ℕ} (hj : j < val (k a)) : k (P a + j) = a.bodd := by
  have hb : P a + j + 1 ≤ P (a + 1) := by rw [P_succ]; omega
  have := seg_single (P a + j)
  rw [← seg_take (a := P a + j) (b := P (a + 1)) (t := 1) hb, ← seg_drop, seg_run] at this
  simp only [drop_replicate, take_replicate] at this
  rw [show min 1 (val (k a) - j) = 1 by omega] at this
  simpa using this.symm

lemma val_le_two (b : Bool) : val b ≤ 2 := by cases b <;> simp [val]

lemma col_P (a : ℕ) : col (P a) = fun n => col a (n + 1) := by
  funext n; simp [col, Function.iterate_succ_apply]

lemma col_succ {x y : ℕ} (hk : k x = k y) (hc : col x = col y) : col (x + 1) = col (y + 1) := by
  have hphs : ∀ n, phs n x = phs n y := fun n => by
    simp only [phs]; exact congrArg (List.map · (List.range n)) hc
  funext n
  have h := B_phs (n + 1) x
  rw [hphs, hk, B_phs] at h
  have := congrArg (fun l => l[n]?) h
  simpa [phs, col] using this.symm

/-- **Column formulation, finitely many columns ⇒ morphic:** the states (next letter, column)
form a fixed point of a nonerasing substitution on finitely many states, with `κ` its first
coordinate. -/
theorem cols_morphic (hf : (Set.range col).Finite) : Morphic kap := by
  have hP1 : P 1 = 1 := by rw [P_succ, P_zero, show k 0 = false from by
    have := k_P 0; rwa [P_zero] at this]; rfl
  have hk1 : k 1 = true := by have := k_P 1; rwa [hP1] at this
  have hP1le : ∀ i, 1 ≤ P (i + 1) := fun i => by
    have := P_mono (show 1 ≤ i + 1 by omega); omega
  let x : ℕ → Bool × (ℕ → Bool) := fun i => (k (i + 1), col (i + 1))
  obtain ⟨σ, hne, hfix, hlen⟩ := fixedPt_of_determined x (fun i => P (i + 1) - 1)
    (fun i => val (k (i + 1))) (by simp [hP1])
    (fun i => by have := hP1le i; rw [show i + 1 + 1 = (i + 1) + 1 by rfl, P_succ]; omega)
    (fun i => val_pos _)
    (fun i m he => by
      simp only [x, Prod.mk.injEq] at he
      obtain ⟨hk, hc⟩ := he
      refine ⟨by rw [hk], fun j hj => ?_⟩
      simp only [x]
      rw [show P (i + 1) - 1 + j + 1 = P (i + 1) + j by have := hP1le i; omega,
        show P (m + 1) - 1 + j + 1 = P (m + 1) + j by have := hP1le m; omega]
      have hb : (i + 1).bodd = (m + 1).bodd := congrFun hc 0
      have hkj : k (P (i + 1) + j) = k (P (m + 1) + j) := by
        rw [k_run hj, k_run (by rw [← hk]; exact hj), hb]
      refine Prod.ext hkj ?_
      have h0 : col (P (i + 1)) = col (P (m + 1)) := by rw [col_P, col_P, hc]
      have hv := val_le_two (k (i + 1))
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simpa using h0
      · have hk0 : k (P (i + 1)) = k (P (m + 1)) := by
          rw [k_P, k_P, hb]
        exact col_succ hk0 h0)
  have hfin : (Set.range x).Finite :=
    ((Set.finite_univ (α := Bool)).prod hf).subset (by
      rintro _ ⟨i, rfl⟩; exact ⟨trivial, i + 1, rfl⟩)
  have := hfin.to_subtype
  refine ⟨Set.range x, inferInstance, σ, fun i => ⟨x i, i, rfl⟩, fun a => a.1.1, hne,
    hfix, by rw [hlen]; simp [hk1, val], fun i => rfl⟩

/-- **(II) ⇒ morphic, via columns:** a lock gives finitely many columns, hence morphicity. -/
theorem lock_morphic' {h : ℕ} (hl : Lock h) : Morphic kap := cols_morphic (lock_finite_cols hl)

/-- A lock of length `h` gives a lock of every larger length (a word inherits the lock of its
prefix). -/
lemma Lock.mono {h h' : ℕ} (hl : Lock h) (hh : h ≤ h') : Lock h' := by
  intro i j he
  apply hl i j
  rw [← seg_take (show i + h ≤ i + h' by omega), ← seg_take (show j + h ≤ j + h' by omega), he]

/-- A factor of length `L` occurring at both parities rules out every lock of length `≤ L`
(Theorem C's deduction). -/
lemma no_lock_of_witness {a b L : ℕ} (he : seg a (a + L) = seg b (b + L)) (hp : a.bodd ≠ b.bodd)
    {h : ℕ} (hh : h ≤ L) : ¬ Lock h := fun hl => hp ((hl.mono hh) a b he)

/-- **Theorem C, arithmetic:** the two cuts have opposite parities, the factor length is
`9,353,854 + 13,347,219 = 22,701,073`, and both `P³⁸` values lie `9,353,854` after the start cuts. -/
theorem thmC_arith :
    3976161060261 % 2 = 1 ∧ 4304951442142 % 2 = 0 ∧
    9353854 + 13347219 = 22701073 ∧
    3976170414115 - 3976161060261 = 9353854 ∧ 4304960795996 - 4304951442142 = 9353854 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Lemma 7, the parity of `u`:** for a monic integer polynomial `F(x) = Σ c_i x^{8−i}` of degree
8 (`c₀ = 1`), `u = 256 F(3/2) = Σ c_i 3^{8−i} 2^i` is odd; only the term `i = 0` is odd (the note
says `i = 8`, an index typo; the conclusion `|u| ≥ 1` is unaffected). -/
theorem lemma7_u_odd (c : ℕ → ℤ) (h0 : c 0 = 1) :
    Odd (∑ i ∈ Finset.range 9, c i * 3 ^ (8 - i) * 2 ^ i) ∧
    (256 : ℝ) * ∑ i ∈ Finset.range 9, (c i : ℝ) * (3 / 2) ^ (8 - i) =
      ∑ i ∈ Finset.range 9, ((c i * 3 ^ (8 - i) * 2 ^ i : ℤ) : ℝ) := by
  constructor
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0]
    norm_num
    exact ⟨3280 + c 1 * 2187 + c 2 * 1458 + c 3 * 972 + c 4 * 648 + c 5 * 432 + c 6 * 288 +
      c 7 * 192 + c 8 * 128, by ring⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-- **Lemma 7, the numerical constants:** with `D = 0.00008`, `x = 3/2`:
`((x + D)/x)^24 < 1.002`, `256·D·3.001^7 < 46` (≈ 44.9), and the Taylor margin
`256·28·D·3.001^6 < 500` (≈ 418.6), so `|v| ≥ 12500|u| − 500 > 12000|u|` once `|u| ≥ 1`;
`1/D = 12500`. -/
theorem lemma7_consts :
    ((3 / 2 + 8 / 100000 : ℚ) / (3 / 2)) ^ 24 < 1002 / 1000 ∧
    (256 : ℚ) * (8 / 100000) * (3001 / 1000) ^ 7 < 46 ∧
    (256 : ℚ) * 28 * (8 / 100000) * (3001 / 1000) ^ 6 < 500 ∧
    (1 : ℚ) / (8 / 100000) = 12500 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end PL
end Kol
