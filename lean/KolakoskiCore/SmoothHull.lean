import KolakoskiCore.Parity

/-!
# The discrepancy–irreversibility involution

Source: kolakoski-results `results/structure/smooth-hull/NOTE.md` §1 and `check_involution.py`.

Block data. A block is `(q, u, s)`: `q` is the number of runs (false = 1, true = 2), `u` is the
run length (false = 1, true = 2), and `s` is the first letter (false = 1, true = 2; as a sign,
2 ↦ +1). The block reads `s^u` if q = 1 and `s^u (!s)^u` if q = 2. Admissible data:
`u_{i+1} = !u_i` (t alternates) and `s_{i+1} = (−1)^{q_i} s_i`.
-/

namespace Kol
namespace SH

open List

abbrev Blk := Bool × Bool × Bool

def blk : Blk → List Bool
  | (q, u, s) => replicate (val u) s ++ (if q then replicate (val u) (!s) else [])

def word (d : List Blk) : List Bool := d.flatMap blk

/-- Consecutive blocks are admissible. -/
def admR (b b' : Blk) : Prop := b'.2.1 = !b.2.1 ∧ b'.2.2 = (if b.1 then b.2.2 else !b.2.2)

instance : DecidableRel admR := fun _ _ => by unfold admR; infer_instance

abbrev Adm (d : List Blk) : Prop := d.IsChain admR

/-- The involution on one block: `I(q, u, s) = (3 − q, u, s·t)` with `t = 2u − 3`. -/
def I1 : Blk → Blk
  | (q, u, s) => (!q, u, if u then s else !s)

def I (d : List Blk) : List Blk := d.map I1

def C1 : Blk → Blk
  | (q, u, s) => (q, u, !s)

def C (d : List Blk) : List Blk := d.map C1

/-- Reflection of one block (its first sign becomes the old last sign). -/
def R1 : Blk → Blk
  | (q, u, s) => (q, u, if q then !s else s)

def R (d : List Blk) : List Blk := (d.map R1).reverse

/-! ### Proposition 1.1 -/

lemma I1_I1 (b : Blk) : I1 (I1 b) = b := by
  obtain ⟨q, u, s⟩ := b; cases q <;> cases u <;> cases s <;> rfl

theorem I_I (d : List Blk) : I (I d) = d := by
  simp [I, Function.comp_def, I1_I1]

theorem adm_I {d : List Blk} (h : Adm d) : Adm (I d) := by
  unfold Adm I; rw [List.isChain_map]
  refine h.imp fun a b hab => ?_
  obtain ⟨q, u, s⟩ := a; obtain ⟨q', u', s'⟩ := b
  revert hab; cases q <;> cases u <;> cases s <;> cases q' <;> cases u' <;> cases s' <;> decide

lemma length_blk (b : Blk) : (blk b).length = val b.1 * val b.2.1 := by
  obtain ⟨q, u, s⟩ := b; cases q <;> cases u <;> simp [blk, val]

/-- Corresponding blocks of z and Iz have lengths q·u and (3 − q)·u. -/
lemma length_blk_I1 (b : Blk) : (blk (I1 b)).length + (blk b).length = 3 * val b.2.1 := by
  obtain ⟨q, u, s⟩ := b; cases q <;> cases u <;> simp [blk, I1, val]

/-! ### Proposition 1.3: IC = CI and IR = CRI -/

lemma blk_C1 (b : Blk) : blk (C1 b) = comp (blk b) := by
  obtain ⟨q, u, s⟩ := b; cases q <;> simp [blk, C1, comp]

theorem word_C (d : List Blk) : word (C d) = comp (word d) := by
  induction d with
  | nil => rfl
  | cons b d ih => simp only [word, C, map_cons, flatMap_cons] at ih ⊢; rw [ih, blk_C1]; simp [comp]

lemma blk_R1 (b : Blk) : blk (R1 b) = (blk b).reverse := by
  obtain ⟨q, u, s⟩ := b; cases q <;> simp [blk, R1]

theorem word_R (d : List Blk) : word (R d) = (word d).reverse := by
  induction d with
  | nil => rfl
  | cons b d ih =>
    simp only [word, R, map_cons, reverse_cons, flatMap_append, flatMap_cons, flatMap_nil,
      append_nil, reverse_append] at ih ⊢
    rw [ih, blk_R1]

theorem adm_R {d : List Blk} (h : Adm d) : Adm (R d) := by
  unfold Adm R; rw [List.isChain_reverse, List.isChain_map]
  refine h.imp fun a b hab => ?_
  obtain ⟨q, u, s⟩ := a; obtain ⟨q', u', s'⟩ := b
  revert hab; cases q <;> cases u <;> cases s <;> cases q' <;> cases u' <;> cases s' <;> decide

theorem IC_CI (d : List Blk) : I (C d) = C (I d) := by
  simp only [I, C, map_map]; congr 1; funext b
  obtain ⟨q, u, s⟩ := b; cases u <;> rfl

theorem IR_CRI (d : List Blk) : I (R d) = C (R (I d)) := by
  simp only [I, C, R, map_reverse, map_map]; congr 2; funext b
  obtain ⟨q, u, s⟩ := b; cases q <;> cases u <;> cases s <;> rfl

/-! ### Proposition 1.2: the exchange identity -/

def sg (s : Bool) : ℤ := if s then 1 else -1

/-- Letter discrepancy #2 − #1. -/
def D (w : List Bool) : ℤ := (w.map sg).sum

/-- The data form of J: blocks with q = 2, u = 1 read `s(−s)`, an occurrence of 1212 (s = 2) or
2121 (s = 1) whose middle letters lie in the block. Its link with occurrences in the word is
checked in `Check5.lean`. -/
def Jd (d : List Blk) : ℤ := (d.map fun b => if b.1 && !b.2.1 then sg b.2.2 else 0).sum

lemma D_append (v w : List Bool) : D (v ++ w) = D v + D w := by simp [D]

lemma D_replicate (n : ℕ) (s : Bool) : D (replicate n s) = n * sg s := by
  simp [D, map_replicate, sum_replicate]

lemma D_blk (b : Blk) : D (blk b) = if b.1 then 0 else val b.2.1 * sg b.2.2 := by
  obtain ⟨q, u, s⟩ := b
  cases q
  · simp [blk, D_replicate]
  · cases s <;> simp [blk, D_append, D_replicate, sg]

lemma D_word_cons (b : Blk) (d : List Blk) : D (word (b :: d)) = D (blk b) + D (word d) := by
  simp [word, D_append]

def Jd1 (b : Blk) : ℤ := if b.1 && !b.2.1 then sg b.2.2 else 0

lemma Jd_cons (b : Blk) (d : List Blk) : Jd (b :: d) = Jd1 b + Jd d := by simp [Jd, Jd1]

/-- One block: `D(block) − J(I block) = 2·s·[q = 1] = s − s_next`. -/
lemma exchange1 (b c : Blk) (h : admR b c) : D (blk b) - Jd1 (I1 b) = sg b.2.2 - sg c.2.2 := by
  obtain ⟨q, u, s⟩ := b; obtain ⟨q', u', s'⟩ := c
  revert h
  cases q <;> cases u <;> cases s <;> cases q' <;> cases u' <;> cases s' <;>
    simp [admR, blk, Jd1, I1, D, sg, val]

/-- **(1.1).** For admissible blocks `b :: d` followed by a block `e`:
`D(z on b :: d) − J(Iz on b :: d) = s_b − s_e`. -/
theorem exchange (b : Blk) (d : List Blk) (e : Blk) (h : Adm (b :: d ++ [e])) :
    D (word (b :: d)) - Jd (I (b :: d)) = sg b.2.2 - sg e.2.2 := by
  induction d generalizing b with
  | nil =>
    simp only [cons_append, nil_append, Adm, isChain_cons_cons, isChain_singleton, and_true] at h
    have e1 : D (word [b]) = D (blk b) := by simp [word]
    have e2 : Jd (I [b]) = Jd1 (I1 b) := by simp only [I, map_cons, map_nil, Jd_cons]; simp [Jd]
    rw [e1, e2]; exact exchange1 b e h
  | cons c d ih =>
    have h' : Adm (c :: d ++ [e]) := (List.isChain_cons_cons.mp h).2
    have hbc : admR b c := (List.isChain_cons_cons.mp h).1
    have h1 := ih c h'
    have h2 := exchange1 b c hbc
    have e1 : D (word (b :: c :: d)) = D (blk b) + D (word (c :: d)) := D_word_cons _ _
    have e2 : Jd (I (b :: c :: d)) = Jd1 (I1 b) + Jd (I (c :: d)) := by simp [I, Jd_cons]
    rw [e1, e2]; linarith

/-- The second identity of (1.1): the first applied to Iz. -/
theorem exchange' (b : Blk) (d : List Blk) (e : Blk) (h : Adm (b :: d ++ [e])) :
    D (word (I (b :: d))) - Jd (b :: d) = sg (I1 b).2.2 - sg (I1 e).2.2 := by
  have h2 : Adm (I1 b :: I d ++ [I1 e]) := by
    have := adm_I h; simpa [I] using this
  have := exchange (I1 b) (I d) (I1 e) h2
  simpa [I, Function.comp_def, I1_I1] using this

/-! ### Theorem 1.4: Z = IK and (1.2) -/

/-- Block j (zero-based) of K in the hierarchy K ← K ← K: q = K_j, u = the letter of run j of K,
s = the first letter of the block. -/
def KD (j : ℕ) : Blk := (k j, j.bodd, (P j).bodd)

def KDs (m : ℕ) : List Blk := (List.range m).map KD

lemma E_rep_one (b x : Bool) : E b [x] = replicate (val x) b := by simp [E]

theorem blk_KD (j : ℕ) : blk (KD j) = seg (P (P j)) (P (P (j + 1))) := by
  rw [← E_seg (P_mono (Nat.le_succ j)), seg_run]
  unfold KD blk
  cases h : k j
  · simp [val, E]
  · simp [val, E]

theorem word_KDs (m : ℕ) : word (KDs m) = pre (P (P m)) := by
  induction m with
  | zero => simp [KDs, word, P_zero, pre, kpUntil]
  | succ m ih =>
    simp only [KDs, List.range_succ, map_append, map_cons, map_nil, word, flatMap_append,
      flatMap_cons, flatMap_nil, append_nil] at ih ⊢
    rw [ih, blk_KD, pre_append_seg (P_mono (P_mono (Nat.le_succ m)))]

lemma admR_KD (j : ℕ) : admR (KD j) (KD (j + 1)) := by
  unfold admR KD
  refine ⟨by simp, ?_⟩
  simp only [P_succ]
  cases h : k j <;> simp [val]

theorem adm_KDs (m : ℕ) : Adm (KDs m) := by
  induction m with
  | zero => simp [KDs, Adm]
  | succ m ih =>
    unfold Adm KDs at *
    rw [List.range_succ, map_append, List.isChain_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    cases m with
    | zero => simp at hx
    | succ m =>
      simp only [List.range_succ, map_append, map_cons, map_nil, getLast?_append, getLast?_singleton,
        Option.some_or, Option.mem_def, Option.some.injEq, head?_cons] at hx hy
      subst hx hy; exact admR_KD m

lemma sum_val_bodd (m : ℕ) : ((List.range m).map fun j => val j.bodd).sum = 3 * m / 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, map_append, sum_append, ih]
    rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩ <;>
      simp [val] <;> omega

/-- The smooth word Z = IK, by blocks. -/
def Z (m : ℕ) : List Bool := word (I (KDs m))

lemma length_word_I (d : List Blk) :
    (word (I d)).length + (word d).length = 3 * (d.map fun b => val b.2.1).sum := by
  induction d with
  | nil => rfl
  | cons b d ih =>
    have := length_blk_I1 b
    simp only [word, I, map_cons, flatMap_cons, length_append, sum_cons] at ih this ⊢
    linarith

/-- **(1.2)** `L_m = 3⌊3m/2⌋ − P²(m)` (stated additively to stay in ℕ). -/
theorem eq12 (m : ℕ) : (Z m).length + P (P m) = 3 * (3 * m / 2) := by
  have hP : P (P m) = (word (KDs m)).length := by rw [word_KDs, length_pre]
  rw [hP, Z, length_word_I, ← sum_val_bodd]
  simp [KDs, KD, map_map, Function.comp_def]

/-- Letter discrepancy of K: `S(n) = D(K[1, n])`. -/
def S (n : ℕ) : ℤ := D (pre n)

/-- The data form of (1.3), proved: `S(P²(m)) − J(Z on m blocks) = −1 − sg(P(m) mod 2) ∈ {0, −2}`,
so |S(P²(m)) − J_m(Z)| ≤ 2. The passage to occurrences inside Z[1, L_m] (cost ≤ 2 more) is
checked in `Check5.lean`. -/
lemma KDs_succ (m : ℕ) : KDs (m + 1) = KDs m ++ [KD m] := by simp [KDs, List.range_succ]

theorem eq13_data (m : ℕ) : S (P (P m)) - Jd (I (KDs m)) = -1 - sg (P m).bodd := by
  rcases m with _ | m
  · simp [S, KDs, I, Jd, P_zero, pre, kpUntil, D, sg]
  · obtain ⟨rest, hrest⟩ : ∃ rest, KDs (m + 1) = KD 0 :: rest :=
      ⟨(List.range m).map fun j => KD (j + 1), by simp [KDs, List.range_succ_eq_map, Function.comp_def]⟩
    have hadm : Adm (KD 0 :: rest ++ [KD (m + 1)]) := by
      rw [← hrest, ← KDs_succ]; exact adm_KDs _
    have h := exchange (KD 0) rest (KD (m + 1)) hadm
    rw [← hrest, word_KDs] at h
    rw [S, h]; simp [KD, P_zero, sg]

theorem eq13_data_abs (m : ℕ) : |S (P (P m)) - Jd (I (KDs m))| ≤ 2 := by
  rw [eq13_data]; cases (P m).bodd <;> simp [sg]

/-! ### Lemma 1.5: Pomeau's indicator, for cyclic words -/

/-- Signed 1212 − 2121 indicator at a window `a b c d` of ±1 values. -/
def j4 (a b c d : ℤ) : ℤ :=
  (if a = -1 ∧ b = 1 ∧ c = -1 ∧ d = 1 then 1 else 0) - (if a = 1 ∧ b = -1 ∧ c = 1 ∧ d = -1 then 1 else 0)


lemma j4_poly (a b c d : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hd : d = 1 ∨ d = -1) :
    8 * j4 a b c d = a * d * (c - b) + (-a + b - c + d) + (a * b * c - b * c * d) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> simp [j4]

lemma sum_shift (n : ℕ) (g : ℕ → ℤ) (hg : g n = g 0) :
    ∑ i ∈ Finset.range n, g (i + 1) = ∑ i ∈ Finset.range n, g i := by
  rcases n with _ | n
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', hg]

/-- **Lemma 1.5 (cyclic form).** For a cyclic ±1 word of period n,
`8·(#1212 − #2121) = Σ X_i X_{i+3} (X_{i+2} − X_{i+1})`. -/
theorem pomeau (n : ℕ) (X : ℕ → ℤ) (hX : ∀ i, X i = 1 ∨ X i = -1) (hp : ∀ i, X (i + n) = X i) :
    8 * ∑ i ∈ Finset.range n, j4 (X i) (X (i + 1)) (X (i + 2)) (X (i + 3))
      = ∑ i ∈ Finset.range n, X i * X (i + 3) * (X (i + 2) - X (i + 1)) := by
  have q : ∀ k, X (n + k) = X k := fun k => by rw [add_comm]; exact hp k
  have s1 := sum_shift n (fun i => X i) (by simpa using q 0)
  have s2 := sum_shift n (fun i => X (i + 1)) (by simp [q])
  have s3 := sum_shift n (fun i => X (i + 2)) (by simp [q])
  have s4 := sum_shift n (fun i => X i * X (i + 1) * X (i + 2)) (by
      show X n * X (n + 1) * X (n + 2) = X 0 * X (0 + 1) * X (0 + 2)
      rw [q 1, q 2, show X n = X 0 by simpa using q 0])
  simp only [add_assoc, Nat.reduceAdd] at s1 s2 s3 s4
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => j4_poly _ _ _ _ (hX i) (hX _) (hX _) (hX _)]
  have hB : ∑ i ∈ Finset.range n, (-X i + X (i + 1) - X (i + 2) + X (i + 3)) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    linarith
  have hC : ∑ i ∈ Finset.range n,
      (X i * X (i + 1) * X (i + 2) - X (i + 1) * X (i + 2) * X (i + 3)) = 0 := by
    rw [Finset.sum_sub_distrib]; linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hB, hC]; ring

end SH
end Kol
