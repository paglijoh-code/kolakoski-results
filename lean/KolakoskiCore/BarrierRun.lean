import KolakoskiCore.BarrierGrowth
import KolakoskiCore.BarrierTheorem

/-!
# barrier-theorem §3: the row process with core, separator, background and end buffer

Published note `results/structure/barrier-theorem/NOTE.md`, §3.1 and §3.3. A state `S : St`
records the prefix `U = Y[0, r)` chosen so far and the partition of the current row
`W[r, s)` (with `s = valsum U`) into a core `T`, a separator of length `s`, a background `B` and
an end buffer of length `e`. One step (`St.next`) chooses `Y` on the current row:

* the core is copied;
* the separator is filled with ones, its last letter possibly changed to `2` (`St.bx`), so that
  the *next* background is expanded in the colour that makes the background after it have mean at
  most `3/2`;
* in the background the first `⌊|B|/K⌋` letters `2` are changed to `1` (`ed`);
* the end buffer is filled with ones, its last letter possibly changed to `2` (`St.by'`), so that
  the parity of the start of the row *two steps ahead* is prescribed.

Along a run (`run K c S`) the cores form the history of the first core under the phases `c`
(`run_T`), the buffers grow by at most one per step, each row has at most
`s + e + |B|/K` mismatches (`hd_row_next`), and the background satisfies the recursion of (3)
(`run_B_bound`).
-/

namespace Kol.BC

open Kol List Kol.BG

/-! ### Mismatches, edits, buffers -/

/-- The number of positions where two words differ (up to the shorter length). -/
def hd : List Bool → List Bool → ℕ
  | x :: u, y :: v => (if x = y then 0 else 1) + hd u v
  | _, _ => 0

@[simp] lemma hd_nil (v : List Bool) : hd [] v = 0 := by simp [hd]

@[simp] lemma hd_self (u : List Bool) : hd u u = 0 := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [hd, ih]

lemma hd_append : ∀ {u u' : List Bool}, u.length = u'.length → ∀ v v' : List Bool,
    hd (u ++ v) (u' ++ v') = hd u u' + hd v v'
  | [], [], _, v, v' => by simp
  | x :: u, y :: u', h, v, v' => by
    simp only [cons_append, hd, hd_append (Nat.succ.inj h) v v']; omega

lemma hd_le : ∀ u v : List Bool, hd u v ≤ u.length
  | [], v => by simp
  | x :: u, [] => by simp [hd]
  | x :: u, y :: v => by
    have := hd_le u v
    simp only [hd, length_cons]; split_ifs <;> omega

/-- Change the first `t` letters `2` to `1`. -/
def ed : ℕ → List Bool → List Bool
  | _, [] => []
  | 0, w => w
  | t + 1, true :: w => false :: ed t w
  | t + 1, false :: w => false :: ed (t + 1) w

@[simp] lemma ed_zero (w : List Bool) : ed 0 w = w := by cases w <;> rfl

@[simp] lemma ed_nil (t : ℕ) : ed t [] = [] := by cases t <;> rfl

lemma length_ed (t : ℕ) (w : List Bool) : (ed t w).length = w.length := by
  induction w generalizing t with
  | nil => simp
  | cons x w ih =>
    cases t with
    | zero => simp
    | succ t => cases x <;> simp [ed, ih]

lemma valsum_ed (t : ℕ) (w : List Bool) :
    valsum (ed t w) = w.length + w.count true - min t (w.count true) := by
  suffices h : valsum (ed t w) + min t (w.count true) = w.length + w.count true by omega
  induction w generalizing t with
  | nil => simp [valsum]
  | cons x w ih =>
    cases t with
    | zero => simp [valsum_eq]
    | succ t =>
      cases x
      · have := ih (t + 1)
        simp only [ed, valsum_cons, val, length_cons, Bool.false_eq_true, ↓reduceIte,
          count_cons, beq_iff_eq] at this ⊢
        omega
      · have := ih t
        simp only [ed, valsum_cons, val, length_cons, Bool.false_eq_true, ↓reduceIte,
          count_cons, beq_self_eq_true] at this ⊢
        omega

lemma hd_ed (t : ℕ) (w : List Bool) : hd (ed t w) w ≤ t := by
  induction w generalizing t with
  | nil => simp
  | cons x w ih =>
    cases t with
    | zero => simp
    | succ t =>
      cases x
      · simpa [ed, hd] using ih (t + 1)
      · have := ih t; simp [ed, hd]; omega

/-- A buffer of length `n ≥ 1`: ones, except that the last letter is `x`. -/
def buf (n : ℕ) (x : Bool) : List Bool := replicate (n - 1) false ++ [x]

lemma length_buf {n : ℕ} (hn : 1 ≤ n) (x : Bool) : (buf n x).length = n := by
  simp [buf]; omega

lemma valsum_buf {n : ℕ} (hn : 1 ≤ n) (x : Bool) : valsum (buf n x) = n + x.toNat := by
  rw [valsum_eq, length_buf hn]; cases x <;> simp [buf, count_replicate]

/-- The colour whose expansion has mean at most `3/2`. -/
def gd (w : List Bool) : Bool :=
  if 2 * valsum (E false w) ≤ 3 * (E false w).length then false else true

lemma gd_spec (w : List Bool) : 2 * valsum (E (gd w) w) ≤ 3 * (E (gd w) w).length := by
  unfold gd
  split_ifs with h
  · exact h
  · obtain ⟨c, hc⟩ := BT.complement_choice w
    cases c
    · exact absurd hc h
    · exact hc

/-! ### States and steps -/

/-- A state of the row process. -/
structure St where
  /-- the prefix of `Y` chosen so far -/
  U : List Bool
  /-- the core -/
  T : List Bool
  /-- the background -/
  B : List Bool
  /-- the separator length -/
  s : ℕ
  /-- the end buffer length -/
  e : ℕ

namespace St

variable (K : ℕ) (S : St)

/-- Colour of the expansion of the core. -/
def p : Bool := S.U.length.bodd
/-- The edited background. -/
def edB : List Bool := ed (S.B.length / K) S.B
/-- Colour of the expansion of the background. -/
def q : Bool := (S.p ^^ S.T.length.bodd) ^^ S.s.bodd
/-- Length of the current row. -/
def len : ℕ := S.T.length + S.s + S.B.length + S.e
/-- The next core. -/
def T' : List Bool := E S.p S.T
/-- The next background. -/
def B' : List Bool := E S.q (S.edB K)
/-- Colour of the expansion of the next core. -/
def p' : Bool := S.p ^^ S.len.bodd
/-- The separator bit. -/
def bx : Bool :=
  gd (ed ((S.B' K).length / K) (S.B' K)) ^^ ((S.p' ^^ S.T'.length.bodd) ^^ S.s.bodd)
/-- The next separator length. -/
def s' : ℕ := S.s + (S.bx K).toNat
/-- The end-buffer bit, for the target parity `a` two steps ahead. -/
def by' (a : Bool) : Bool :=
  a ^^ (S.p' ^^ (S.T'.length + S.s' K + (S.B' K).length + S.e).bodd)
/-- The word chosen for `Y` on the current row. -/
def V (a : Bool) : List Bool := S.T ++ (buf S.s (S.bx K) ++ (S.edB K ++ buf S.e (S.by' K a)))
/-- One step. -/
def next (a : Bool) : St :=
  ⟨S.U ++ S.V K a, S.T', S.B' K, S.s' K, S.e + (S.by' K a).toNat⟩
/-- The current row of `W`. -/
def row : List Bool := (E false S.U).drop S.U.length

/-- The invariant: nonempty buffers, and the parts fill the current row. -/
structure Inv : Prop where
  hs : 1 ≤ S.s
  he : 1 ≤ S.e
  hU : valsum S.U = S.U.length + S.len

variable {K S}

lemma length_V (h : S.Inv) (a : Bool) : (S.V K a).length = S.len := by
  simp only [V, length_append, length_buf h.hs, length_buf h.he, edB, length_ed, len]; omega

lemma valsum_V (h : S.Inv) (a : Bool) : valsum (S.V K a) = (S.next K a).len := by
  simp only [V, valsum_append, valsum_buf h.hs, valsum_buf h.he, next, len, T', B', length_E, s']
  omega

lemma length_next (h : S.Inv) (a : Bool) : (S.next K a).U.length = valsum S.U := by
  simp only [next, length_append, length_V h, h.hU]

lemma inv_next (h : S.Inv) (a : Bool) : (S.next K a).Inv where
  hs := by simp only [next, s']; have := h.hs; omega
  he := by simp only [next]; have := h.he; omega
  hU := by
    rw [length_next h, show (S.next K a).U = S.U ++ S.V K a from rfl, valsum_append, valsum_V h]

lemma p_next (h : S.Inv) (a : Bool) : (S.next K a).p = S.p' := by
  rw [p, length_next h, h.hU, Nat.bodd_add]; rfl

lemma p'_next (h : S.Inv) (a : Bool) : (S.next K a).p' = a := by
  rw [p', p_next h]
  have : (S.next K a).len.bodd =
      ((S.T'.length + S.s' K + (S.B' K).length + S.e).bodd ^^ S.by' K a) := by
    simp only [next, len, ← add_assoc]
    rw [Nat.bodd_add]
    congr 1
    cases S.by' K a <;> rfl
  rw [this, by']
  cases a <;> cases S.p' <;> cases (S.T'.length + S.s' K + (S.B' K).length + S.e).bodd <;> rfl

lemma q_next (h : S.Inv) (a : Bool) :
    (S.next K a).q = gd ((S.next K a).edB K) := by
  have e1 : (S.next K a).s.bodd = (S.s.bodd ^^ S.bx K) := by
    simp only [next, s']; rw [Nat.bodd_add]; congr 1; cases S.bx K <;> rfl
  rw [q, p_next h, e1]
  simp only [next, bx, edB]
  generalize gd _ = g
  cases g <;> cases S.p' <;> cases S.T'.length.bodd <;> cases S.s.bodd <;> rfl

/-- After the first step, the next background has mean at most `3/2`. -/
lemma good_next (h : S.Inv) (a : Bool) :
    2 * valsum ((S.next K a).B' K) ≤ 3 * ((S.next K a).B' K).length := by
  rw [B', q_next h]; exact gd_spec _

lemma row_next (h : S.Inv) (a : Bool) : (S.next K a).row = E S.p (S.V K a) := by
  rw [row, length_next h, show (S.next K a).U = S.U ++ S.V K a from rfl, E_append]
  rw [← length_E false S.U, drop_left, Bool.false_xor]; rfl

/-- **Mismatches in a row** after the first step. -/
lemma hd_row_next (h : S.Inv) (a a' : Bool) :
    hd ((S.next K a).V K a') (S.next K a).row ≤
      (S.next K a).s + (S.next K a).B.length / K + (S.next K a).e := by
  have h' := inv_next (K := K) h a
  rw [row_next h, V, V, E_append, E_append, E_append]
  rw [hd_append (by rfl), hd_append, hd_append]
  · have h1 : hd (S.next K a).T (E S.p S.T) = 0 := hd_self _
    have h2 := hd_le (buf (S.next K a).s ((S.next K a).bx K))
      (E (S.p ^^ S.T.length.bodd) (buf S.s (S.bx K)))
    have h3 := hd_le (buf (S.next K a).e ((S.next K a).by' K a'))
      (E (((S.p ^^ S.T.length.bodd) ^^ (buf S.s (S.bx K)).length.bodd) ^^ (S.edB K).length.bodd)
        (buf S.e (S.by' K a)))
    have h4 := hd_ed ((S.next K a).B.length / K) (S.next K a).B
    have h5 : (S.next K a).B = E ((S.p ^^ S.T.length.bodd) ^^ (buf S.s (S.bx K)).length.bodd)
        (S.edB K) := by rw [length_buf h.hs]; rfl
    rw [length_buf h'.hs] at h2
    rw [length_buf h'.he] at h3
    rw [h1, ← h5, edB]
    omega
  · rw [edB, length_ed, length_E]; exact length_E _ _
  · rw [length_buf h'.hs, length_E, valsum_buf h.hs]; rfl

end St

/-! ### Runs -/

/-- The run from `S` with prescribed row parities `c 2, c 3, …`. -/
def run (K : ℕ) (c : ℕ → Bool) (S : St) : ℕ → St
  | 0 => S
  | k + 1 => (run K c S k).next K (c (k + 2))

variable {K : ℕ} {c : ℕ → Bool} {S : St}

lemma run_inv (h : S.Inv) (k : ℕ) : (run K c S k).Inv := by
  induction k with
  | zero => exact h
  | succ k ih => exact St.inv_next ih _

lemma run_p (h : S.Inv) (h0 : c 0 = S.p) (h1 : c 1 = S.p') (k : ℕ) :
    (run K c S k).p = c k ∧ (run K c S k).p' = c (k + 1) := by
  induction k with
  | zero => exact ⟨h0.symm, h1.symm⟩
  | succ k ih =>
    have hi := run_inv (K := K) (c := c) h k
    exact ⟨(St.p_next hi _).trans ih.2, St.p'_next hi _⟩

/-- **The cores follow the prescribed history.** -/
lemma run_T (h : S.Inv) (h0 : c 0 = S.p) (h1 : c 1 = S.p') (k : ℕ) :
    (run K c S k).T = hist c S.T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hist, ← ih, ← (run_p (K := K) h h0 h1 k).1]; rfl

lemma run_se (k : ℕ) : (run K c S k).s ≤ S.s + k ∧ (run K c S k).e ≤ S.e + k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    simp only [run, St.next, St.s']
    have := Bool.toNat_le ((run K c S k).bx K)
    have := Bool.toNat_le ((run K c S k).by' K (c (k + 2)))
    omega

lemma run_B_nil (hB : S.B = []) (k : ℕ) : (run K c S k).B = [] := by
  induction k with
  | zero => exact hB
  | succ k ih => simp [run, St.next, St.B', St.edB, ih]

lemma run_T_nil (hT : S.T = []) (k : ℕ) : (run K c S k).T = [] := by
  induction k with
  | zero => exact hT
  | succ k ih => simp [run, St.next, St.T', ih]

lemma run_B_le (k : ℕ) : (run K c S (k + 1)).B.length ≤ 2 * (run K c S k).B.length := by
  simp only [run, St.next, St.B', length_E]
  refine (valsum_le _).trans ?_
  simp [St.edB, length_ed]

/-- **(3).** The size of the background. -/
lemma run_B_bound (hK : 8 ≤ K) (h : S.Inv) {k : ℕ} (hk : 2 ≤ k) :
    ((run K c S k).B.length : ℝ) ≤ (4 * S.B.length + 3) * (3 / 2 - 1 / K) ^ (k - 2) := by
  have hK0 : (0 : ℝ) < K := by positivity
  have hK8 : (1 : ℝ) / K ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hK
  have hρ : (11 : ℝ) / 8 ≤ 3 / 2 - 1 / K := by linarith
  have := BT.background_bound hρ (fun j => ((run K c S j).B.length : ℝ)) (fun j hj => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hg : 2 * valsum (run K c S (i + 2)).B ≤ 3 * (run K c S (i + 2)).B.length :=
      St.good_next (run_inv (K := K) (c := c) h i) (c (i + 2))
    rw [valsum_eq] at hg
    have he := BT.edit_step (ε := 1 / K) (by linarith) (run K c S (i + 2)).B.length
      ((run K c S (i + 2)).B.count true) (by omega)
    have hf : ⌊(1 : ℝ) / K * (run K c S (i + 2)).B.length⌋₊ =
        (run K c S (i + 2)).B.length / K := by
      rw [one_div_mul_eq_div]; exact Nat.floor_div_eq_div _ _
    rw [hf] at he
    refine le_trans (le_of_eq ?_) he
    rw [← valsum_ed]
    simp only [run, St.next, St.B', length_E, St.edB]) k hk
  refine this.trans ?_
  have h1 := run_B_le (K := K) (c := c) (S := S) 0
  have h2 := run_B_le (K := K) (c := c) (S := S) 1
  have h3 : ((run K c S 2).B.length : ℝ) ≤ 4 * S.B.length := by
    have : (run K c S 2).B.length ≤ 4 * S.B.length := by
      simp only [run] at h1 h2 ⊢; omega
    exact_mod_cast this
  gcongr

/-! ### Checks -/

-- The invariant and the first rows of a small run: `U = 1 2⁶`, core `2 1 1`, `K = 8`.
private def S0 : St := ⟨false :: replicate 6 true, [true, false, false], [true], 1, 1⟩
private def ph : ℕ → Bool := fun k => k % 3 == 0

#guard valsum S0.U = S0.U.length + S0.len
#guard (List.range 12).all fun k => let R := run 8 ph S0 k; valsum R.U = R.U.length + R.len
#guard (List.range 12).all fun k => decide (2 ≤ k) → (run 8 ph S0 k).p = ph k

end Kol.BC
