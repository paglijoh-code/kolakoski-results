/-
dekking-zero-one, §7: Theorem 3.
-/
import KolakoskiCore.DZRow
import KolakoskiCore.DZOne
import KolakoskiCore.DZGraphData

/-!
* `chain`, `chain_good`: a checked certificate shows that a word occurs at all four tags in every
  row that is long enough.
* `twins`: the identities (7.1) for the rows `W_j`, `j ≥ 24`, with a margin of six letters.
* `hit22`: a letter of an interior `22` gives radius-`4` hits at its children (§7.3).
* `theorem3`: `n - 26 ≤ A_M(n) ≤ n - 1` for `M ≤ 4` (the note has `84`), on a path of letters `2`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG

/-! ### Certificates -/

/-- Entry `v` of a table. -/
def gt (T v : ℕ) : ℕ := (T >>> (11 * v)) % 2048

/-- The transition of a level. -/
def dl (L : Lv) (a : Bool) (v : ℕ) : ℕ := if v = 0 then 0 else gt (if a then L.d2 else L.d1) (v - 1)

/-- Reading a word. -/
def run (L : Lv) (v : ℕ) (w : List Bool) : ℕ := w.foldl (fun v a => dl L a v) v

/-- The name at the next level of (state, colour). -/
def cc (L : Lv) (v : ℕ) (b : Bool) : ℕ := gt L.c (v - 1 + L.m * b.toNat)

/-- The rank of (state, colour). -/
def rr (L : Lv) (v : ℕ) (b : Bool) : ℕ := gt L.rk (v - 1 + L.m * b.toNat)

/-- Reading a run of colour `b` and length `a`. -/
def rd (L : Lv) (b a : Bool) (v : ℕ) : ℕ := if a then dl L b (dl L b v) else dl L b v

def okw (L L' : Lv) (v : ℕ) (b a : Bool) (w : ℕ) : Bool :=
  w == 0 || (Nat.ble w L.m && (cc L w (!b) == dl L' a (cc L v b)) &&
    (!(cc L v b == 0) || Nat.ble (rr L w (!b) + 1) (rr L v b)))

def okv (L L' : Lv) (b : Bool) (v : ℕ) : Bool :=
  Nat.ble (cc L v b) L'.m && (!(cc L v b == 0) || (Nat.ble 1 (rr L v b) && Nat.ble (rr L v b) L.K)) &&
    okw L L' v b false (rd L b false v) && okw L L' v b true (rd L b true v)

def allB (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f (n + 1) && allB f n

lemma allB_spec {f : ℕ → Bool} {n : ℕ} (h : allB f n = true) : ∀ v, 1 ≤ v → v ≤ n → f v = true := by
  induction n with
  | zero => intro v h1 h2; omega
  | succ n ih =>
    rw [allB, Bool.and_eq_true] at h
    intro v h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h2) with h3 | rfl
    · exact ih h.2 v h1 (by omega)
    · exact h.1

def okl (L L' : Lv) : Bool := allB (okv L L' false) L.m && allB (okv L L' true) L.m

def chain : List Lv → Bool
  | [] => false
  | [L] => L.m == 0
  | L :: L' :: r => okl L L' && chain (L' :: r)

theorem chain_1122 : chain G1122 = true := by decide +kernel
theorem chain_2122 : chain G2122 = true := by decide +kernel
theorem chain_2211 : chain G2211 = true := by decide +kernel
theorem chain_2212 : chain G2212 = true := by decide +kernel

lemma run_zero (L : Lv) (w : List Bool) : run L 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

lemma run_append (L : Lv) (v : ℕ) (u w : List Bool) : run L v (u ++ w) = run L (run L v u) w :=
  foldl_append

lemma run_rep (L : Lv) (v : ℕ) (b a : Bool) (w : List Bool) :
    run L v (replicate (val a) b ++ w) = run L (rd L b a v) w := by
  cases a <;> rfl

lemma okl_spec {L L' : Lv} (h : okl L L' = true) {v : ℕ} (h1 : 1 ≤ v) (h2 : v ≤ L.m) (b : Bool) :
    cc L v b ≤ L'.m ∧ (cc L v b = 0 → 1 ≤ rr L v b ∧ rr L v b ≤ L.K) ∧
    ∀ a, rd L b a v = 0 ∨ (rd L b a v ≤ L.m ∧ cc L (rd L b a v) (!b) = dl L' a (cc L v b) ∧
      (cc L v b = 0 → rr L (rd L b a v) (!b) < rr L v b)) := by
  rw [okl, Bool.and_eq_true] at h
  have h3 : okv L L' b v = true := by
    cases b
    · exact allB_spec h.1 v h1 h2
    · exact allB_spec h.2 v h1 h2
  simp only [okv, okw, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h3
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := h3
  refine ⟨g1, fun h0 => g2.resolve_left fun h => h h0, fun a => ?_⟩
  cases a
  · exact g3.imp id fun ⟨⟨h5, h6⟩, h7⟩ => ⟨h5, h6, fun h0 => h7.resolve_left fun h => h h0⟩
  · exact g4.imp id fun ⟨⟨h5, h6⟩, h7⟩ => ⟨h5, h6, fun h0 => h7.resolve_left fun h => h h0⟩

/-- Deleted pairs die. -/
lemma run_dead {L L' : Lv} (h : okl L L' = true) (w : List Bool) : ∀ v b, v ≤ L.m → cc L v b = 0 →
    rr L v b ≤ w.length → run L v (E b w) = 0 := by
  induction w with
  | nil =>
    intro v b h1 h2 h3
    rcases Nat.eq_zero_or_pos v with rfl | h4
    · exact run_zero _ _
    · have := (okl_spec h h4 h1 b).2.1 h2; simp at h3; omega
  | cons a w ih =>
    intro v b h1 h2 h3
    rcases Nat.eq_zero_or_pos v with rfl | h4
    · exact run_zero _ _
    · rw [E, run_rep]
      rcases (okl_spec h h4 h1 b).2.2 a with h5 | ⟨h5, h6, h7⟩
      · rw [h5]; exact run_zero _ _
      · refine ih _ _ h5 ?_ ?_
        · rw [h6, h2]; rfl
        · have := h7 h2; rw [length_cons] at h3; omega

/-- Names follow the next level. -/
lemma run_name {L L' : Lv} (h : okl L L' = true) (w : List Bool) : ∀ v b, v ≤ L.m →
    run L v (E b w) = 0 ∨ (run L v (E b w) ≤ L.m ∧
      cc L (run L v (E b w)) (b ^^ w.length.bodd) = run L' (cc L v b) w) := by
  induction w with
  | nil => intro v b h1; exact .inr ⟨h1, by simp [E, run]⟩
  | cons a w ih =>
    intro v b h1
    rcases Nat.eq_zero_or_pos v with rfl | h4
    · exact .inl (run_zero _ _)
    · rw [E, run_rep]
      rcases (okl_spec h h4 h1 b).2.2 a with h5 | ⟨h5, h6, h7⟩
      · rw [h5]; exact .inl (run_zero _ _)
      · refine (ih _ (!b) h5).imp id fun ⟨h8, h9⟩ => ⟨h8, ?_⟩
        rw [length_cons, Nat.bodd_succ, show (b ^^ !w.length.bodd) = (!b ^^ w.length.bodd) by
          cases b <;> simp, h9, h6]
        rfl

/-- Every state dies on `w`. -/
def Fa (L : Lv) (w : List Bool) : Prop := ∀ v ≤ L.m, run L v w = 0

lemma Fa.lift {L L' : Lv} (h : okl L L' = true) {w₁ w₂ : List Bool} (h1 : Fa L' w₁)
    (h2 : L.K ≤ w₂.length) (b : Bool) : Fa L (E b (w₁ ++ w₂)) := by
  intro v hv
  rcases Nat.eq_zero_or_pos v with rfl | h4
  · exact run_zero _ _
  rw [E_append, run_append]
  rcases run_name h w₁ v b hv with h5 | ⟨h5, h6⟩
  · rw [h5]; exact run_zero _ _
  · rw [h1 _ (okl_spec h h4 hv b).1] at h6
    rcases Nat.eq_zero_or_pos (run L v (E b w₁)) with h7 | h7
    · rw [h7]; exact run_zero _ _
    · exact run_dead h _ _ _ h5 h6 (((okl_spec h h7 h5 _).2.1 h6).2.trans h2)

/-- The dying part has margins. -/
def Gd (L : Lv) (X : ℕ) (w : List Bool) : Prop :=
  ∃ w₀ w₁ w₂, w = w₀ ++ w₁ ++ w₂ ∧ 6 ≤ w₀.length ∧ X ≤ w₂.length ∧ Fa L w₁

lemma len_le_E (b : Bool) (w : List Bool) : w.length ≤ (E b w).length := by
  induction w generalizing b with
  | nil => simp
  | cons a w ih => have := ih (!b); have := val_pos a; simp [E]; omega

lemma Gd.lift {L L' : Lv} (h : okl L L' = true) {X : ℕ} {w : List Bool}
    (hw : Gd L' (X + L.K) w) (b : Bool) : Gd L X (E b w) := by
  obtain ⟨w₀, w₁, w₂, rfl, h1, h2, h3⟩ := hw
  have e : w₀ ++ w₁ ++ w₂ = w₀ ++ (w₁ ++ w₂.take L.K) ++ w₂.drop L.K := by simp
  rw [e, E_append, E_append]
  refine ⟨_, _, _, rfl, h1.trans (len_le_E _ _), ?_, h3.lift h (by simp; omega) _⟩
  exact le_trans (by simp; omega) (len_le_E _ _)

lemma chain_good (t : ℕ → Bool) (j : ℕ) (r : List Lv) : ∀ (L : Lv) (X : ℕ), chain (L :: r) = true →
    6 + X + ((L :: r).map Lv.K).sum ≤ (Wt t j).length → Gd L X (Wt t (j + r.length)) := by
  induction r with
  | nil =>
    intro L X h h1
    simp only [chain, beq_iff_eq] at h
    refine ⟨(Wt t j).take 6, [], (Wt t j).drop 6, by simp, ?_, ?_, ?_⟩
    · simp at h1 ⊢; omega
    · simp at h1 ⊢; omega
    · intro v hv; rw [h] at hv; rw [Nat.le_zero.1 hv]; rfl
  | cons L' r ih =>
    intro L X h h1
    rw [chain, Bool.and_eq_true] at h
    have := ih L' (X + L.K) h.2 (by simp only [map_cons, sum_cons] at h1 ⊢; omega)
    exact this.lift h.1 _

/-! ### The matching automaton -/

/-- The bottom level matches the word `u` at the tag `(0, 0)`: the state `v` is
`1 + 8 i + 4 s + k`, with tag `(i, s)` and the prefix of length `k` read. -/
def bas (u : List Bool) (L : Lv) : Prop := L.m = 16 ∧ u.length = 4 ∧ ∀ v < 16, ∀ a : Bool,
  (dl L a (v + 1) = 0 → v % 4 = 3 ∧ u = u.take 3 ++ [a] ∧ (v / 8 + 1) % 2 = 0 ∧
    (v / 4 % 2 + (((u.take 3).map val).sum)) % 2 = 0) ∧
  (dl L a (v + 1) ≠ 0 → dl L a (v + 1) - 1 < 16 ∧ (dl L a (v + 1) - 1) % 4 ≤ v % 4 + 1 ∧
    u.take ((dl L a (v + 1) - 1) % 4) =
      (u.take (v % 4) ++ [a]).drop (v % 4 + 1 - (dl L a (v + 1) - 1) % 4) ∧
    (dl L a (v + 1) - 1) / 8 = (v / 8 + 1) % 2 ∧
    (dl L a (v + 1) - 1) / 4 % 2 = (v / 4 % 2 + val a) % 2)

instance (u : List Bool) (L : Lv) : Decidable (bas u L) := by unfold bas; infer_instance

theorem bas_1122 : bas [false, false, true, true] (G1122.head!) := by decide +kernel
theorem bas_2122 : bas [true, false, true, true] (G2122.head!) := by decide +kernel
theorem bas_2211 : bas [true, true, false, false] (G2211.head!) := by decide +kernel
theorem bas_2212 : bas [true, true, false, true] (G2212.head!) := by decide +kernel

/-- Death means an occurrence at the tag `(0, 0)`. -/
lemma bas_occ {u : List Bool} {L : Lv} (h : bas u L) (V : List Bool) : ∀ v < 16,
    run L (v + 1) V = 0 → ∃ A C, u.take (v % 4) ++ V = A ++ u ++ C ∧
      (A.length + v / 8 + v % 4) % 2 = 0 ∧
      ((A.map val).sum + v / 4 % 2 + ((u.take (v % 4)).map val).sum) % 2 = 0 := by
  obtain ⟨-, hu, H⟩ := h
  induction V with
  | nil => intro v _ h; simp [run] at h
  | cons a V ih =>
    intro v hv h0
    obtain ⟨H1, H2⟩ := H v hv a
    by_cases hd : dl L a (v + 1) = 0
    · obtain ⟨h1, h2, h3, h4⟩ := H1 hd
      refine ⟨[], V, ?_, ?_, ?_⟩
      · rw [h1]; conv_rhs => rw [h2]
        simp
      · simp only [length_nil]; omega
      · rw [h1]; simpa using h4
    · obtain ⟨h1, h2, h3, h4, h5⟩ := H2 hd
      set v' := dl L a (v + 1) - 1 with hv'
      have e : run L (v' + 1) V = 0 := by
        have : v' + 1 = dl L a (v + 1) := by omega
        rw [this]; exact h0
      obtain ⟨A, C, i1, i2, i3⟩ := ih v' h1 e
      set Y := u.take (v % 4) ++ [a] with hY
      have hYl : Y.length = v % 4 + 1 := by simp [hY]; omega
      have hYs : (Y.map val).sum = ((u.take (v % 4)).map val).sum + val a := by simp [hY]
      have hsp : Y.take (v % 4 + 1 - v' % 4) ++ u.take (v' % 4) = Y := by
        rw [h3]; exact take_append_drop _ _
      refine ⟨Y.take (v % 4 + 1 - v' % 4) ++ A, C, ?_, ?_, ?_⟩
      · rw [append_assoc, append_assoc, ← append_assoc A, ← i1, ← append_assoc, hsp, hY]; simp
      · rw [length_append, length_take, hYl]; omega
      · have : ((Y.take (v % 4 + 1 - v' % 4)).map val).sum + ((u.take (v' % 4)).map val).sum =
            (Y.map val).sum := by rw [← sum_append, ← map_append, hsp]
        rw [map_append, sum_append]; omega

/-! ### The identities (7.1) for rows -/

lemma len_ge (t : ℕ → Bool) : ∀ j ≥ 15, 52 ≤ (Wt t j).length := by
  have step : ∀ j, (Wt t (j + 1)).length + (Wt t (j + 1)).length / 3 ≤ (Wt t (j + 2)).length := by
    intro j
    have := Ps_grow (t j) (Wt t j) (Wt t (j + 1)).length 0 (by rw [zero_add]; exact le_rfl)
    rw [zero_add, Ps_zero, zero_add] at this
    change _ ≤ Ps (Wt t (j + 1)) _ at this
    rw [show Wt t (j + 2) = E (t (j + 1)) (Wt t (j + 1)) from rfl, len_E]; exact this
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have := len8 t
    have := step 7; have := step 8; have := step 9; have := step 10; have := step 11
    have := step 12; have := step 13
    simp only [Nat.reduceAdd] at *
    omega
  | succ j hj ih =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact ih.trans ((Nat.le_add_right _ _).trans (step k))

/-- `u` occurs in `w` at every tag, with margins of six letters. -/
def Tw (u w : List Bool) : Prop := ∀ α β : ℕ, ∃ p, 6 ≤ p ∧ p + 4 + 6 ≤ w.length ∧ p % 2 = α % 2 ∧
  Ps w p % 2 = β % 2 ∧ ∀ k < 4, w[p + k]? = u[k]?

lemma tw_of_good {u w : List Bool} {L : Lv} (h : bas u L) (hw : Gd L 6 w) : Tw u w := by
  intro α β
  obtain ⟨w₀, w₁, w₂, rfl, h1, h2, h3⟩ := hw
  set i := (α + w₀.length) % 2
  set s := (β + (w₀.map val).sum) % 2
  obtain ⟨A, C, e, e1, e2⟩ := bas_occ h w₁ (8 * i + 4 * s) (by omega)
    (h3 _ (by rw [h.1]; omega))
  rw [show (8 * i + 4 * s) % 4 = 0 by omega, take_zero, nil_append] at e
  rw [show (8 * i + 4 * s) % 4 = 0 by omega, show (8 * i + 4 * s) / 8 = i by omega] at e1
  rw [show (8 * i + 4 * s) % 4 = 0 by omega, show (8 * i + 4 * s) / 4 % 2 = s by omega,
    take_zero, map_nil, sum_nil] at e2
  subst e
  have hu := h.2.1
  refine ⟨w₀.length + A.length, by omega, by simp [hu]; omega, by omega, ?_, fun k hk => ?_⟩
  · have : Ps (w₀ ++ (A ++ u ++ C) ++ w₂) (w₀.length + A.length) =
        (w₀.map val).sum + (A.map val).sum := by
      rw [Ps, show w₀ ++ (A ++ u ++ C) ++ w₂ = (w₀ ++ A) ++ (u ++ C ++ w₂) by simp,
        ← length_append, take_left]; simp
    rw [this]; omega
  · rw [show w₀ ++ (A ++ u ++ C) ++ w₂ = (w₀ ++ A) ++ (u ++ (C ++ w₂)) by simp, ← length_append,
      getElem?_append_right (by omega), Nat.add_sub_cancel_left, getElem?_append_left (by omega)]

/-- **(7.1)** for the rows `W_j`, `j ≥ 24`. -/
theorem twins (t : ℕ → Bool) {j : ℕ} (hj : 24 ≤ j) :
    Tw [false, false, true, true] (Wt t j) ∧ Tw [true, false, true, true] (Wt t j) ∧
    Tw [true, true, false, false] (Wt t j) ∧ Tw [true, true, false, true] (Wt t j) := by
  have key : ∀ (u : List Bool) (G : List Lv), bas u G.head! → chain G = true →
      G.length ≤ 10 → (G.map Lv.K).sum ≤ 40 → Tw u (Wt t j) := by
    intro u G h1 h2 h3 h4
    obtain _ | ⟨L, r⟩ := G
    · simp [chain] at h2
    rw [length_cons] at h3
    have := chain_good t (j - r.length) r L 6 h2
      (by have := len_ge t (j - r.length) (by omega); omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact tw_of_good h1 this
  exact ⟨key _ _ bas_1122 chain_1122 (by decide +kernel) (by decide +kernel),
    key _ _ bas_2122 chain_2122 (by decide +kernel) (by decide +kernel),
    key _ _ bas_2211 chain_2211 (by decide +kernel) (by decide +kernel),
    key _ _ bas_2212 chain_2212 (by decide +kernel) (by decide +kernel)⟩

/-! ### Transport through a `22` -/

/-- The letters at distance `-4, …, 5` from the start of the run of the left letter of
`a 1 2* 2`, relative to its colour. -/
def shL (a : Bool) (m : ℤ) : Bool :=
  if m = -4 then true else if m = -3 then !a else if m = -2 then false else if m = -1 then true
  else if m = 0 ∨ m = 1 then false else if m = 2 ∨ m = 3 then true else if m = 4 then false else true

/-- The same for the right letter of `2 2* 1 a`. -/
def shR (a : Bool) (m : ℤ) : Bool :=
  if m = -4 then true else if m = -3 then false else if m = -2 ∨ m = -1 then true
  else if m = 0 ∨ m = 1 then false else if m = 2 then true else if m = 3 then false
  else if m = 4 then !a else true

lemma letter_run {y : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) {z k : ℤ} (h1 : rs y k ≤ z)
    (h2 : z < rs y (k + 1)) : y z = (y 0 ^^ k.bodd) := ((inRun_iff h0).2 ⟨h1, h2⟩).letter hN

lemma bodd_add_one (k : ℤ) : (k + 1).bodd = !k.bodd := by rw [Int.bodd_add]; simp

lemma bodd_sub_one (k : ℤ) : (k - 1).bodd = !k.bodd := by
  have := bodd_add_one (k - 1); rw [sub_add_cancel] at this; rw [this]; simp

lemma run_letters {y : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) (c d m : ℤ)
    (h1 : rs y (c + d) ≤ rs y c + m) (h2 : rs y c + m < rs y (c + d + 1)) :
    y (rs y c + m) = ((y 0 ^^ c.bodd) ^^ d.bodd) := by
  rw [letter_run hN h0 h1 h2, Int.bodd_add, Bool.xor_assoc]

/-- The ten letters around the left letter of a `22`. -/
lemma shapeL {y : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) (hz : NoTri (Dz y)) {c : ℤ}
    (h1 : Dz y (c - 1) = false) (h2 : Dz y c = true) (h3 : Dz y (c + 1) = true) :
    ∀ m : ℤ, -4 ≤ m → m ≤ 5 →
      y (rs y c + m) = ((y 0 ^^ c.bodd) ^^ shL (Dz y (c - 2)) m) := by
  have L := run_letters hN h0 c
  have r1 := rs_succ_eq hN h0 (c + -1)
  have r2 := rs_succ_eq hN h0 (c + -2)
  have r3 := rs_succ_eq hN h0 (c + -3)
  have r4 := rs_succ_eq hN h0 (c + 0)
  have r5 := rs_succ_eq hN h0 (c + 1)
  have r6 := rs_succ_eq hN h0 (c + 2)
  have r7 := rs_succ_eq hN h0 (c + 3)
  have v3 := val_pos (Dz y (c + -3))
  have v7 := val_pos (Dz y (c + 3))
  have h4 : Dz y (c + 2) = false := by
    have := hz c
    cases h : Dz y (c + 2)
    · rfl
    · exact absurd ⟨by rw [h2, h3], by rw [h3, h]⟩ this
  have h5 : Dz y (c - 2) = false → Dz y (c + -3) = true := by
    intro h
    have := hz (c + -3)
    rw [show c + -3 + 1 = c - 2 by ring, show c + -3 + 2 = c - 1 by ring, h, h1] at this
    cases h : Dz y (c + -3)
    · exact absurd ⟨h, rfl⟩ this
    · rfl
  rw [show c + -1 + 1 = c + 0 by ring, show c + -1 = c - 1 by ring, h1] at r1
  rw [show c + -2 + 1 = c - 1 by ring, show c + -2 = c - 2 by ring] at r2
  rw [show c + -3 + 1 = c - 2 by ring] at r3
  rw [add_zero, h2] at r4
  rw [show c + 1 + 1 = c + 2 by ring, h3] at r5
  rw [show c + 2 + 1 = c + 3 by ring, h4] at r6
  simp only [add_zero] at r1
  have L0 := L 0; have L1 := L 1; have L2 := L 2; have L3 := L 3
  have M1 := L (-1); have M2 := L (-2); have M3 := L (-3)
  simp only [add_zero, show c + 1 + 1 = c + 2 by ring, show c + 2 + 1 = c + 3 by ring,
    show c + -3 + 1 = c - 2 by ring, show c + -1 = c - 1 by ring, show c + -2 = c - 2 by ring,
    show c - 1 + 1 = c by ring, show c - 2 + 1 = c - 1 by ring] at L0 L1 L2 L3 M1 M2 M3
  intro m m1 m2
  rcases ha : Dz y (c - 2) with _ | _
  · rw [h5 ha] at r3; rw [ha] at r2
    simp only [val, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat] at *
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = -4 ∨ m = -3 ∨ m = -2 ∨
      m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    · exact M3 (-4) (by omega) (by omega)
    · exact M3 (-3) (by omega) (by omega)
    · exact M2 (-2) (by omega) (by omega)
    · exact M1 (-1) (by omega) (by omega)
    · exact L0 (0) (by omega) (by omega)
    · exact L0 (1) (by omega) (by omega)
    · exact L1 (2) (by omega) (by omega)
    · exact L1 (3) (by omega) (by omega)
    · exact L2 (4) (by omega) (by omega)
    · exact L3 (5) (by omega) (by omega)
  · rw [ha] at r2
    simp only [val, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat] at *
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = -4 ∨ m = -3 ∨ m = -2 ∨
      m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    · exact M3 (-4) (by omega) (by omega)
    · exact M2 (-3) (by omega) (by omega)
    · exact M2 (-2) (by omega) (by omega)
    · exact M1 (-1) (by omega) (by omega)
    · exact L0 (0) (by omega) (by omega)
    · exact L0 (1) (by omega) (by omega)
    · exact L1 (2) (by omega) (by omega)
    · exact L1 (3) (by omega) (by omega)
    · exact L2 (4) (by omega) (by omega)
    · exact L3 (5) (by omega) (by omega)

/-- The ten letters around the right letter of a `22`. -/
lemma shapeR {y : ℤ → Bool} (hN : NoTri y) (h0 : IsRS y 0) (hz : NoTri (Dz y)) {c : ℤ}
    (h1 : Dz y (c - 1) = true) (h2 : Dz y c = true) (h3 : Dz y (c + 1) = false) :
    ∀ m : ℤ, -4 ≤ m → m ≤ 5 →
      y (rs y c + m) = ((y 0 ^^ c.bodd) ^^ shR (Dz y (c + 2)) m) := by
  have L := run_letters hN h0 c
  have r1 := rs_succ_eq hN h0 (c + -1)
  have r2 := rs_succ_eq hN h0 (c + -2)
  have r3 := rs_succ_eq hN h0 (c + -3)
  have r4 := rs_succ_eq hN h0 (c + 0)
  have r5 := rs_succ_eq hN h0 (c + 1)
  have r6 := rs_succ_eq hN h0 (c + 2)
  have r7 := rs_succ_eq hN h0 (c + 3)
  have v3 := val_pos (Dz y (c + -3))
  have v7 := val_pos (Dz y (c + 3))
  have h4 : Dz y (c - 2) = false := by
    have := hz (c - 2)
    rw [show c - 2 + 1 = c - 1 by ring, show c - 2 + 2 = c by ring, h1, h2] at this
    cases h : Dz y (c - 2)
    · rfl
    · exact absurd ⟨h, rfl⟩ this
  have h5 : Dz y (c + 2) = false → Dz y (c + 3) = true := by
    intro h
    have := hz (c + 1)
    rw [show c + 1 + 1 = c + 2 by ring, show c + 1 + 2 = c + 3 by ring, h, h3] at this
    cases h : Dz y (c + 3)
    · exact absurd ⟨rfl, h.symm⟩ this
    · rfl
  rw [show c + -1 + 1 = c + 0 by ring, show c + -1 = c - 1 by ring, h1] at r1
  rw [show c + -2 + 1 = c - 1 by ring, show c + -2 = c - 2 by ring, h4] at r2
  rw [show c + -3 + 1 = c - 2 by ring] at r3
  rw [add_zero, h2] at r4
  rw [show c + 1 + 1 = c + 2 by ring, h3] at r5
  rw [show c + 2 + 1 = c + 3 by ring] at r6
  simp only [add_zero] at r1
  have L0 := L 0; have L1 := L 1; have L2 := L 2; have L3 := L 3
  have M1 := L (-1); have M2 := L (-2); have M3 := L (-3)
  simp only [add_zero, show c + 1 + 1 = c + 2 by ring, show c + 2 + 1 = c + 3 by ring,
    show c + -3 + 1 = c - 2 by ring, show c + -1 = c - 1 by ring, show c + -2 = c - 2 by ring,
    show c - 1 + 1 = c by ring, show c - 2 + 1 = c - 1 by ring] at L0 L1 L2 L3 M1 M2 M3
  intro m m1 m2
  rcases ha : Dz y (c + 2) with _ | _
  · rw [h5 ha] at r7; rw [ha] at r6
    simp only [val, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat] at *
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = -4 ∨ m = -3 ∨ m = -2 ∨
      m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    · exact M3 (-4) (by omega) (by omega)
    · exact M2 (-3) (by omega) (by omega)
    · exact M1 (-2) (by omega) (by omega)
    · exact M1 (-1) (by omega) (by omega)
    · exact L0 (0) (by omega) (by omega)
    · exact L0 (1) (by omega) (by omega)
    · exact L1 (2) (by omega) (by omega)
    · exact L2 (3) (by omega) (by omega)
    · exact L3 (4) (by omega) (by omega)
    · exact L3 (5) (by omega) (by omega)
  · rw [ha] at r6
    simp only [val, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat] at *
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = -4 ∨ m = -3 ∨ m = -2 ∨
      m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    · exact M3 (-4) (by omega) (by omega)
    · exact M2 (-3) (by omega) (by omega)
    · exact M1 (-2) (by omega) (by omega)
    · exact M1 (-1) (by omega) (by omega)
    · exact L0 (0) (by omega) (by omega)
    · exact L0 (1) (by omega) (by omega)
    · exact L1 (2) (by omega) (by omega)
    · exact L2 (3) (by omega) (by omega)
    · exact L2 (4) (by omega) (by omega)
    · exact L3 (5) (by omega) (by omega)

variable {t : ℕ → Bool} {x : ℕ → ℤ → Bool}

/-- Two parents of the same shape and opposite `P`-parity give a hit at each child. -/
lemma Em.hit_shape (h : Em t x) {j c p e : ℕ} {S : ℤ → Bool} (c1 : 6 ≤ c)
    (c2 : c + 7 ≤ (Wt t j).length) (p1 : 6 ≤ p) (p2 : p + 7 ≤ (Wt t j).length)
    (hc : ∀ m : ℤ, -4 ≤ m → m ≤ 5 → x (j + 1) (TT.rs (x (j + 1)) c + m) =
      ((x (j + 1) 0 ^^ (c : ℤ).bodd) ^^ S m))
    (hp : ∀ m : ℤ, -4 ≤ m → m ≤ 5 → x (j + 1) (TT.rs (x (j + 1)) p + m) =
      ((x (j + 1) 0 ^^ (p : ℤ).bodd) ^^ S m))
    (hcp : p % 2 = c % 2) (hP : (Ps (Wt t j) p + Ps (Wt t j) c) % 2 = 1)
    (he : TT.rs (x (j + 1)) c ≤ e) (he' : (e : ℤ) < TT.rs (x (j + 1)) (c + 1)) :
    Hit (Wt t (j + 1)) 4 e := by
  have hN := h.noTri j
  have h0 := h.rs0 j
  have hlen : ((Wt t (j + 1)).length : ℤ) = TT.rs (x (j + 1)) (Wt t j).length := by
    rw [h.rs j le_rfl, Wt, len_E]
  have g0 := rs_zero (x (j + 1))
  have g1 := rs_ge hN h0 (show (0 : ℤ) ≤ c by omega)
  have g2 := rs_ge hN h0 (show (c : ℤ) + 1 ≤ (Wt t j).length by omega)
  have g3 := rs_ge hN h0 (show (0 : ℤ) ≤ p by omega)
  have g4 := rs_ge hN h0 (show (p : ℤ) ≤ (Wt t j).length by omega)
  have g5 := rs_succ_eq hN h0 c
  have g6 := val_le (Dz (x (j + 1)) c)
  have e1 := h.rs j (show c ≤ _ by omega)
  have e2 := h.rs j (show p ≤ _ by omega)
  rw [h.hit_iff]
  refine ⟨by omega, by omega, Ps (Wt t j) p + (e - Ps (Wt t j) c), by omega, by omega,
    fun hb => ?_, fun k k1 k2 => ?_⟩
  · have := congrArg (· ^^ e.bodd) hb
    simp only [Bool.xor_self] at this
    rw [← Nat.bodd_add] at this
    have h9 := Nat.mod_two_of_bodd (Ps (Wt t j) p + (e - Ps (Wt t j) c) + e)
    rw [this] at h9; simp only [Bool.toNat_false] at h9; omega
  · have q1 := hc (e - TT.rs (x (j + 1)) c + k) (by omega) (by omega)
    have q2 := hp (e - TT.rs (x (j + 1)) c + k) (by omega) (by omega)
    rw [show TT.rs (x (j + 1)) c + (e - TT.rs (x (j + 1)) c + k) = e + k by ring] at q1
    rw [show TT.rs (x (j + 1)) p + (e - TT.rs (x (j + 1)) c + k) =
      ((Ps (Wt t j) p + (e - Ps (Wt t j) c) : ℕ) : ℤ) + k by omega] at q2
    rw [q1, q2]
    have : (c : ℤ).bodd = (p : ℤ).bodd := by
      rw [Int.bodd_coe, Int.bodd_coe]
      have a1 := Nat.mod_two_of_bodd c; have a2 := Nat.mod_two_of_bodd p
      revert a1 a2; cases c.bodd <;> cases p.bodd <;> simp <;> omega
    rw [this]

/-- A letter of a `22` of the row `j`. -/
def Mem22 (z : ℤ → Bool) (c : ℤ) : Prop := z c = true ∧ (z (c + 1) = true ∨ z (c - 1) = true)

/-- **§7.3.** The children of a letter of an interior `22` are hits of radius `4`. -/
theorem Em.hit22 (h : Em t x) {j c e : ℕ} (hj : 24 ≤ j) (c1 : 6 ≤ c)
    (c2 : c + 7 ≤ (Wt t j).length) (hm : Mem22 (x j) c)
    (he : TT.rs (x (j + 1)) c ≤ e) (he' : (e : ℤ) < TT.rs (x (j + 1)) (c + 1)) :
    Hit (Wt t (j + 1)) 4 e := by
  have hN := h.noTri j
  have h0 := h.rs0 j
  have hz : NoTri (x j) := noTri_of_mem_Xs (h.mem_Xs j)
  have hd := h.der j
  obtain ⟨T1, T2, T3, T4⟩ := twins t hj
  have hP : ∀ i : ℕ, i < (Wt t j).length →
      (Ps (Wt t j) (i + 1) : ℤ) = Ps (Wt t j) i + val (x j i) := by
    intro i hi
    have := rs_succ_eq hN h0 i
    rw [hd, h.rs j hi.le] at this
    rw [← this, ← h.rs j (show i + 1 ≤ _ from hi)]; push_cast; rfl
  have hu : ∀ (u : List Bool) (p : ℕ), p + 4 + 6 ≤ (Wt t j).length →
      (∀ k < 4, (Wt t j)[p + k]? = u[k]?) → ∀ k : ℕ, k < 4 → some (x j ((p : ℤ) + k)) = u[k]? := by
    intro u p hp H k hk
    rw [← H k hk, h.get j (by omega)]; push_cast; rfl
  obtain ⟨h1, h2 | h2⟩ := hm
  · -- the left letter
    have h3 : x j (c - 1) = false := by
      have := hz (c - 1)
      rw [sub_add_cancel, show (c : ℤ) - 1 + 2 = c + 1 by ring, h1, h2] at this
      cases h : x j (c - 1)
      · rfl
      · exact absurd ⟨h, rfl⟩ this
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
    have h3' : x j ((d + 1 : ℕ) : ℤ) = false := by rw [← h3]; congr 1; push_cast; ring
    obtain ⟨p, p1, p2, p3, p4, p5⟩ : ∃ p, 6 ≤ p ∧ p + 4 + 6 ≤ (Wt t j).length ∧ p % 2 = d % 2 ∧
        Ps (Wt t j) p % 2 = (Ps (Wt t j) d + 1) % 2 ∧
        ∀ k < 4, (Wt t j)[p + k]? = [x j d, false, true, true][k]? := by
      cases hx : x j d
      · exact T1 _ _
      · exact T2 _ _
    have p6 := hu _ p p2 p5
    have q0 := p6 0 (by omega); have q1 := p6 1 (by omega)
    have q2 := p6 2 (by omega); have q3 := p6 3 (by omega)
    simp at q0 q1 q2 q3
    refine h.hit_shape (c := d + 2) (p := p + 2) (S := shL (x j d)) c1 c2 (by omega) (by omega)
      ?_ ?_ (by omega) ?_ he he'
    · have := shapeL hN h0 (hd ▸ hz) (c := ((d + 2 : ℕ) : ℤ)) (hd ▸ h3) (hd ▸ h1) (hd ▸ h2)
      rw [hd, show ((d + 2 : ℕ) : ℤ) - 2 = d by push_cast; ring] at this
      exact this
    · have := shapeL hN h0 (hd ▸ hz) (c := ((p + 2 : ℕ) : ℤ))
        (by rw [hd, ← q1]; congr 1; push_cast; ring) (by rw [hd, ← q2]; congr 1)
        (by rw [hd, ← q3]; congr 1)
      rw [hd, show ((p + 2 : ℕ) : ℤ) - 2 = p by push_cast; ring, q0] at this
      exact this
    · have a1 := hP d (by omega); have a2 := hP (d + 1) (by omega)
      have a3 := hP p (by omega); have a4 := hP (p + 1) (by omega)
      rw [h3'] at a2; rw [q0] at a3
      rw [show x j ((p + 1 : ℕ) : ℤ) = false by rw [← q1]; congr 1] at a4
      simp only [add_assoc, Nat.reduceAdd] at a2 a4
      omega
  · -- the right letter
    have h3 : x j (c + 1) = false := by
      have := hz (c - 1)
      rw [sub_add_cancel, show (c : ℤ) - 1 + 2 = c + 1 by ring, h1, h2] at this
      cases h : x j (c + 1)
      · rfl
      · exact absurd ⟨rfl, h.symm⟩ this
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    have h2' : x j (d : ℤ) = true := by rw [← h2]; congr 1; push_cast; ring
    obtain ⟨p, p1, p2, p3, p4, p5⟩ : ∃ p, 6 ≤ p ∧ p + 4 + 6 ≤ (Wt t j).length ∧ p % 2 = d % 2 ∧
        Ps (Wt t j) p % 2 = (Ps (Wt t j) d + 1) % 2 ∧
        ∀ k < 4, (Wt t j)[p + k]? = [true, true, false, x j ((d + 1 : ℕ) + 2)][k]? := by
      cases hx : x j ((d + 1 : ℕ) + 2)
      · exact T3 _ _
      · exact T4 _ _
    have p6 := hu _ p p2 p5
    have q0 := p6 0 (by omega); have q1 := p6 1 (by omega)
    have q2 := p6 2 (by omega); have q3 := p6 3 (by omega)
    simp only [getElem?_cons_zero, getElem?_cons_succ, Option.some_inj] at q0 q1 q2 q3
    push_cast at q0 q1 q2 q3
    rw [add_zero] at q0
    refine h.hit_shape (c := d + 1) (p := p + 1) (S := shR (x j ((d + 1 : ℕ) + 2))) c1 c2
      (by omega) (by omega) ?_ ?_ (by omega) ?_ he he'
    · have := shapeR hN h0 (hd ▸ hz) (c := ((d + 1 : ℕ) : ℤ)) (hd ▸ h2) (hd ▸ h1) (hd ▸ h3)
      rw [hd] at this
      exact this
    · have := shapeR hN h0 (hd ▸ hz) (c := ((p + 1 : ℕ) : ℤ))
        (by rw [hd, ← q0]; congr 1; push_cast; ring) (by rw [hd, ← q1]; congr 1)
        (by rw [hd, ← q2]; congr 1)
      rw [hd, show ((p + 1 : ℕ) : ℤ) + 2 = p + 3 by push_cast; ring, q3] at this
      push_cast at this ⊢
      exact this
    · have a1 := hP d (by omega)
      have a3 := hP p (by omega)
      rw [h2'] at a1; rw [q0] at a3
      omega

/-! ### Theorem 3 -/

/-- The site is a letter of an interior `22` and emits a `22`. -/
def Inv22 (t : ℕ → Bool) (x : ℕ → ℤ → Bool) (j c : ℕ) : Prop :=
  6 ≤ c ∧ c + 7 ≤ (Wt t j).length ∧ Mem22 (x j) c ∧ x (j + 1) (TT.rs (x (j + 1)) c) = true

lemma Em.start (h : Em t x) : ∃ c, Inv22 t x 24 c := by
  obtain ⟨p, p1, p2, -, -, p5⟩ := (twins t le_rfl).1 0 0
  have q2 := p5 2 (by omega); have q3 := p5 3 (by omega)
  rw [h.get 24 (by omega)] at q2 q3
  simp at q2 q3
  have l1 := letter_rsZ (h.noTri 24) (h.rs0 24) ((p + 2 : ℕ) : ℤ)
  have l2 := letter_rsZ (h.noTri 24) (h.rs0 24) ((p + 3 : ℕ) : ℤ)
  rw [show ((p + 3 : ℕ) : ℤ) = ((p + 2 : ℕ) : ℤ) + 1 by push_cast; ring, bodd_add_one] at l2
  cases hb : x (24 + 1) (TT.rs (x (24 + 1)) ((p + 2 : ℕ) : ℤ))
  · refine ⟨p + 3, by omega, by omega, ⟨by push_cast; exact q3, .inr ?_⟩, ?_⟩
    · rw [← q2]; congr 1; push_cast; ring
    · rw [show ((p + 3 : ℕ) : ℤ) = ((p + 2 : ℕ) : ℤ) + 1 by push_cast; ring, l2]
      rw [hb] at l1; revert l1; cases x (24 + 1) 0 <;> cases (((p + 2 : ℕ) : ℤ)).bodd <;> simp
  · refine ⟨p + 2, by omega, by omega, ⟨by push_cast; exact q2, .inl ?_⟩, hb⟩
    rw [← q3]; congr 1

lemma Em.next (h : Em t x) {j c : ℕ} (hi : Inv22 t x j c) :
    ∃ e, Inv22 t x (j + 1) e ∧ TT.rs (x (j + 1)) c ≤ e ∧ (e : ℤ) < TT.rs (x (j + 1)) (c + 1) := by
  obtain ⟨c1, c2, ⟨h1, -⟩, h3⟩ := hi
  have hN := h.noTri j
  have h0 := h.rs0 j
  have hlen : ((Wt t (j + 1)).length : ℤ) = TT.rs (x (j + 1)) (Wt t j).length := by
    rw [h.rs j le_rfl, Wt, len_E]
  have g0 := rs_zero (x (j + 1))
  have g1 := rs_ge hN h0 (show (0 : ℤ) ≤ c by omega)
  have g2 := rs_ge hN h0 (show (c : ℤ) + 1 ≤ (Wt t j).length by omega)
  have g5 := rs_succ_eq hN h0 c
  rw [h.der, h1] at g5
  simp only [val, ↓reduceIte, Nat.cast_ofNat] at g5
  have e1 := h.rs j (show c ≤ _ by omega)
  set e := Ps (Wt t j) c
  have h4 : x (j + 1) (e + 1) = true := by
    rw [letter_run hN h0 (k := c) (by omega) (by omega), ← letter_rsZ hN h0 c]; exact h3
  rw [e1] at h3
  have l1 := letter_rsZ (h.noTri (j + 1)) (h.rs0 (j + 1)) (e : ℤ)
  have l2 := letter_rsZ (h.noTri (j + 1)) (h.rs0 (j + 1)) ((e : ℤ) + 1)
  rw [bodd_add_one] at l2
  cases hb : x (j + 1 + 1) (TT.rs (x (j + 1 + 1)) (e : ℤ))
  · refine ⟨e + 1, ⟨by omega, by omega, ⟨by push_cast; exact h4, .inr ?_⟩, ?_⟩, by omega,
      by push_cast; omega⟩
    · push_cast; rw [add_sub_cancel_right]; exact h3
    · push_cast; rw [l2]
      rw [hb] at l1; revert l1; cases x (j + 1 + 1) 0 <;> cases (e : ℤ).bodd <;> simp
  · exact ⟨e, ⟨by omega, by omega, ⟨h3, .inl h4⟩, hb⟩, by omega, by omega⟩

/-- A path on letters `2` from level `24` on, with a radius-`4` hit at every level from `25` on. -/
theorem exists_good_path (t : ℕ → Bool) {n : ℕ} (hn : 24 ≤ n) : ∃ i, IsPt t n i ∧
    (∀ j, 24 ≤ j → j ≤ n → (Wt t j)[i j]? = some true) ∧
    ∀ j, 25 ≤ j → j ≤ n → Hit (Wt t j) 4 (i j) := by
  obtain ⟨z, hz, hz0⟩ := LZ.exists_smooth_letter true
  obtain ⟨x, -, h⟩ := exists_em t hz hz0
  suffices ∃ i, IsPt t n i ∧ Inv22 t x n (i n) ∧
      (∀ j, 24 ≤ j → j ≤ n → (Wt t j)[i j]? = some true) ∧
      ∀ j, 25 ≤ j → j ≤ n → Hit (Wt t j) 4 (i j) by
    obtain ⟨i, h1, -, h2, h3⟩ := this; exact ⟨i, h1, h2, h3⟩
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨c, hc⟩ := h.start
    obtain ⟨i, hi, he⟩ := exists_path_to t 24 (x := c) (by have := hc.2.1; omega)
    refine ⟨i, hi, he ▸ hc, fun j h1 h2 => ?_, fun j h1 h2 => by omega⟩
    obtain rfl : j = 24 := by omega
    rw [he, h.get 24 (by have := hc.2.1; omega), hc.2.2.1.1]
  | succ n hn ih =>
    obtain ⟨i, hi, h1, h2, h3⟩ := ih
    obtain ⟨e, he, e1, e2⟩ := h.next h1
    have hup : ∀ j ≤ n, Function.update i (n + 1) e j = i j := fun j hj =>
      Function.update_of_ne (by omega) _ _
    refine ⟨Function.update i (n + 1) e, ⟨by rw [hup 0 (by omega)]; exact hi.1, fun j hj => ?_⟩,
      by simpa using he, fun j j1 j2 => ?_, fun j j1 j2 => ?_⟩
    · rw [hup j (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h4 | rfl
      · rw [hup (j + 1) h4]; exact hi.2 j h4
      · have hl := hi.lt j le_rfl
        rw [h.rs j hl.le] at e1
        rw [show (i j : ℤ) + 1 = ((i j + 1 : ℕ) : ℤ) by push_cast; rfl, h.rs j (show i j + 1 ≤ _ from hl)] at e2
        simp only [Function.update_self]; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le j2) with h4 | rfl
      · rw [hup j (by omega)]; exact h2 j j1 (by omega)
      · simp only [Function.update_self]
        rw [h.get _ (by have := he.2.1; omega), he.2.2.1.1]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le j2) with h4 | rfl
      · rw [hup j (by omega)]; exact h3 j j1 (by omega)
      · simp only [Function.update_self]
        exact h.hit22 hn h1.1 h1.2.1 h1.2.2.1 e1 e2

/-- **Theorem 3**, with `26` in place of `84`: `n - 26 ≤ A_M(n) ≤ n - 1` for `M ≤ 4`. -/
theorem theorem3' {M n : ℕ} (hM : M ≤ 4) (hn : 2 ≤ n) : n - 26 ≤ AM M n ∧ AM M n ≤ n - 1 := by
  classical
  constructor
  · rw [le_AM hn]
    intro t
    rcases lt_or_ge n 26 with h | h
    · obtain ⟨_, i, hi, h2, -⟩ := Sc2_ne t M hn
      exact ⟨i, hi, h2, by omega⟩
    obtain ⟨i, h1, h2, h3⟩ := exists_good_path t (show 24 ≤ n by omega)
    refine ⟨i, h1, h2 n (by omega) le_rfl, ?_⟩
    have : ∑ j ∈ Finset.Ico 25 (n - 1), 1 ≤ Sm t M n i := by
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum_of_subset
        (s := Finset.Ico 25 (n - 1)) fun j hj => ?_)
      · obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
        rw [ej, ej, ite_eq_left ((h3 j j1 (by omega)).of_le hM),
          ite_eq_left ((h3 (j + 1) (by omega) (by omega)).of_le hM)]
      · exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
    simpa [Nat.sub_sub] using this
  · obtain ⟨i, -, -, hk⟩ := (le_AM hn).1 (le_refl (AM M n)) fun _ => true
    exact hk.trans (Sm_le _ _ _ _)

/-- **Theorem 3.** `n - 84 ≤ A_M(n) ≤ n - 1` for `1 ≤ M ≤ 4` and `n ≥ 84`, and the score is reached
on a path of letters `2` from level `82` on. -/
theorem theorem3 {M n : ℕ} (hM : 1 ≤ M ∧ M ≤ 4) (hn : 84 ≤ n) :
    (n - 84 ≤ AM M n ∧ AM M n ≤ n - 1) ∧ ∀ t, ∃ i, IsPt t n i ∧
      (∀ j, 82 ≤ j → j ≤ n → (Wt t j)[i j]? = some true) ∧ n - 84 ≤ Sm t M n i := by
  classical
  have h := theorem3' hM.2 (show 2 ≤ n by omega)
  refine ⟨⟨by omega, h.2⟩, fun t => ?_⟩
  obtain ⟨i, h1, h2, h3⟩ := exists_good_path t (show 24 ≤ n by omega)
  refine ⟨i, h1, fun j j1 j2 => h2 j (by omega) j2, ?_⟩
  have : ∑ j ∈ Finset.Ico 83 (n - 1), 1 ≤ Sm t M n i := by
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum_of_subset
      (s := Finset.Ico 83 (n - 1)) fun j hj => ?_)
    · obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
      rw [ej, ej, ite_eq_left ((h3 j (by omega) (by omega)).of_le hM.2),
        ite_eq_left ((h3 (j + 1) (by omega) (by omega)).of_le hM.2)]
    · exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  simpa [Nat.sub_sub] using this

end DZ
end Kol
