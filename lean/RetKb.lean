import RetRow

/-!
# The self-reading sequence `K_b` over the letters 1 and b

`K_b` starts with 1 and equals its own sequence of run lengths. Here `b ≥ 2`; for `b = 2` it is the
Kolakoski sequence and for `b = 3` the sequence `1,3,3,3,1,1,1,3,3,3,1,3,1,…`. The letter `b` is
`true` and the letter 1 is `false`.
-/

namespace Kol.Ret
open List

/-- Run expansion over `{1,b}`; the first run has the letter `c`. -/
def ep (b : ℕ) : Bool → List Bool → List Bool
  | _, [] => []
  | c, x :: w => replicate (len 1 b x) c ++ ep b (!c) w

/-- The prefixes `1b`, `1b^b`, … of `K_b`. -/
def ws (b : ℕ) : ℕ → List Bool
  | 0 => [false, true]
  | n + 1 => ep b false (ws b n)

/-- `kb b n` is the letter of `K_b` after cut `n`. -/
def kb (b n : ℕ) : Bool := (ws b n).getD n false

/-- `pb b n` is the sum of the first `n` letters of `K_b`: the cut after the `n`-th run. -/
def pb (b n : ℕ) : ℕ := ∑ i ∈ Finset.range n, len 1 b (kb b i)

lemma ep_append (b : ℕ) (c : Bool) (u v : List Bool) :
    ∃ c', ep b c (u ++ v) = ep b c u ++ ep b c' v := by
  induction u generalizing c with
  | nil => exact ⟨c, rfl⟩
  | cons x u ih => obtain ⟨c', h⟩ := ih (!c); exact ⟨c', by simp [ep, h]⟩

lemma ep_prefix {b : ℕ} (c : Bool) {u v : List Bool} (h : u <+: v) : ep b c u <+: ep b c v := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨c', e⟩ := ep_append b c u t
  exact ⟨_, e.symm⟩

section
variable {b : ℕ} (hb : 2 ≤ b)
include hb

lemma ws_succ (n : ℕ) : ws b n <+: ws b (n + 1) := by
  induction n with
  | zero =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
    exact ⟨replicate (d + 1) true, by
      simp [ws, ep, len, show 2 + d = (d + 1) + 1 by omega, replicate_succ]⟩
  | succ n ih => exact ep_prefix false ih

lemma ws_le {m n : ℕ} (h : m ≤ n) : ws b m <+: ws b n := by
  induction n, h using Nat.le_induction with
  | base => exact prefix_rfl
  | succ n _ ih => exact ih.trans (ws_succ hb n)

lemma ep_length (c : Bool) (w : List Bool) : w.length + w.count true ≤ (ep b c w).length := by
  induction w generalizing c with
  | nil => simp [ep]
  | cons x w ih =>
    have := ih (!c)
    cases x <;> simp [ep, len] <;> omega

lemma ws_length (n : ℕ) : n + 2 ≤ (ws b n).length := by
  induction n with
  | zero => simp [ws]
  | succ n ih =>
    have h1 := ep_length hb false (ws b n)
    have h2 : 0 < (ws b n).count true := count_pos_iff.mpr
      ((ws_le hb (Nat.zero_le n)).subset (by simp [ws]))
    rw [ws]; omega

lemma ws_get {n i : ℕ} (h : i < (ws b n).length) : (ws b n)[i] = kb b i := by
  have h' : i < (ws b i).length := by have := ws_length hb i; omega
  rw [kb, getD_eq_getElem _ _ h']
  rcases le_total n i with e | e
  · exact (ws_le hb e).getElem h
  · exact ((ws_le hb e).getElem h').symm

end

/-- The letters of an expansion. -/
lemma ep_get {b : ℕ} : ∀ (w : List Bool) (c : Bool) (i s : ℕ) (_ : i < w.length),
    ∑ j ∈ Finset.range i, len 1 b (w.getD j false) ≤ s →
    s < ∑ j ∈ Finset.range (i + 1), len 1 b (w.getD j false) →
    (ep b c w)[s]? = some (c ^^ i.bodd)
  | [], _, _, _, hi, _, _ => by simp at hi
  | x :: w, c, 0, s, _, _, h2 => by
    simp only [zero_add, Finset.sum_range_one, getD_cons_zero] at h2
    rw [ep, getElem?_append_left (by simpa using h2), getElem?_replicate, ite_eq_left h2]
    simp
  | x :: w, c, i + 1, s, hi, h1, h2 => by
    rw [Finset.sum_range_succ'] at h1 h2
    simp only [getD_cons_zero, getD_cons_succ] at h1 h2
    rw [ep, getElem?_append_right (by simp; omega), length_replicate,
      ep_get w (!c) i (s - len 1 b x) (by simpa using hi) (by omega) (by omega)]
    simp

section
variable {b : ℕ} (hb : 2 ≤ b)

lemma pb_zero : pb b 0 = 0 := rfl
lemma pb_succ (n : ℕ) : pb b (n + 1) = pb b n + len 1 b (kb b n) := Finset.sum_range_succ _ _

include hb

/-- The `i`-th run of `K_b`, counted from 0, has the letter `b` exactly when `i` is odd. -/
theorem kb_run {i s : ℕ} (h1 : pb b i ≤ s) (h2 : s < pb b (i + 1)) : kb b s = i.bodd := by
  have hl := ws_length hb i
  have hs : ∀ j ≤ i, (ws b i).getD j false = kb b j := fun j hj => by
    rw [getD_eq_getElem _ _ (by omega), ws_get hb]
  have e := ep_get (b := b) (ws b i) false i s (by omega)
    (by rwa [Finset.sum_congr rfl fun j hj => by
      rw [hs j (by have := Finset.mem_range.mp hj; omega)]])
    (by rwa [Finset.sum_congr rfl fun j hj => by
      rw [hs j (by have := Finset.mem_range.mp hj; omega)]])
  change (ws b (i + 1))[s]? = _ at e
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp e
  rw [ws_get hb] at e; simpa using e

lemma len1_pos (x : Bool) : 0 < len 1 b x := by cases x <;> simp [len]; omega

lemma kb_pb (i : ℕ) : kb b (pb b i) = i.bodd :=
  kb_run hb le_rfl (by have := len1_pos hb (kb b i); rw [pb_succ]; omega)

lemma pb_lt (i : ℕ) : pb b i < pb b (i + 1) := by
  have := len1_pos hb (kb b i); rw [pb_succ]; omega

lemma pb_mono : StrictMono (pb b) := strictMono_nat_of_lt_succ (pb_lt hb)

lemma kb_zero : kb b 0 = false := kb_pb hb 0

lemma pb_one : pb b 1 = 1 := by rw [pb_succ, pb_zero, kb_zero hb]; rfl

lemma kb_one : kb b 1 = true := by have := kb_pb hb 1; rwa [pb_one hb] at this

lemma pb_gt {i : ℕ} (h : 2 ≤ i) : i < pb b i := by
  induction i, h using Nat.le_induction with
  | base => rw [pb_succ, pb_one hb, kb_one hb]; simp [len]; omega
  | succ i _ ih => have := pb_lt hb i; omega

/-- Every cut lies in a run. -/
lemma exists_run (s : ℕ) : ∃ i, pb b i ≤ s ∧ s < pb b (i + 1) := by
  have hex : ∃ n, s < pb b n := ⟨s + 1, (pb_mono hb).le_apply.trans_lt' (by omega)⟩
  have hs := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by intro e; rw [e, pb_zero] at hs; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact ⟨m, not_lt.mp (Nat.find_min hex (m := m) (by omega)), by rwa [hm] at hs⟩

/-- `K_b`, all of whose rows are the sequence itself. -/
def KbR : Row 1 b where
  one := true
  x _ z := kb b z.toNat
  r _ z := pb b z.toNat
  zero _ _ := by simp [pb_zero]
  step _ i h := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (h rfl)
    rw [show ((n : ℤ) + 1).toNat = n + 1 by omega, Int.toNat_natCast, pb_succ]
    push_cast; rfl
  same _ i h s h1 h2 := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (h rfl)
    rw [show ((n : ℤ) + 1).toNat = n + 1 by omega] at h2
    rw [Int.toNat_natCast] at h1 ⊢
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s by omega)
    rw [Int.toNat_natCast, Int.toNat_natCast, kb_pb hb]
    exact kb_run hb (Int.ofNat_le.mp h1) (Int.ofNat_lt.mp h2)
  alt _ i h := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (h rfl)
    rw [show ((n : ℤ) + 1).toNat = n + 1 by omega]
    simp only [Int.toNat_natCast]
    rw [kb_pb hb, kb_pb hb]; simp

lemma KbR_x (j n : ℕ) : (KbR hb).x j n = kb b n := rfl

lemma KbR_R (j n : ℕ) : (KbR hb).R j n = ((pb b)^[j] n : ℕ) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [Row.R, Function.iterate_succ_apply, ← ih]; rfl

/-- In `K_b`, `q` is the `j`-th ancestor of `p` when `P^j(q) ≤ p < P^j(q+1)`. -/
lemma KbR_anc {j p q : ℕ} :
    (KbR hb).Anc j q p ↔ (pb b)^[j] q ≤ p ∧ p < (pb b)^[j] (q + 1) := by
  unfold Row.Anc
  have e : (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [e, KbR_R, KbR_R]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨Int.ofNat_le.mp h1, Int.ofNat_lt.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun _ => Int.natCast_nonneg q, Int.ofNat_le.mpr h1, Int.ofNat_lt.mpr h2⟩

/-- The wait `d(p)` at the cut `p` of `K_b`. -/
noncomputable def db (b p : ℕ) : ℕ∞ := wait (fun z => kb b z.toNat) p

/-- The signed height: letters `b` minus letters 1 before cut `n`. -/
def hb' (b n : ℕ) : ℤ := ∑ i ∈ Finset.range n, sg (kb b i)

omit hb in
lemma hb_succ (n : ℕ) : hb' b (n + 1) = hb' b n + sg (kb b n) := Finset.sum_range_succ _ _

omit hb in
lemma bal_kb (p n : ℕ) : bal (fun z => kb b z.toNat) p n = hb' b (p + n) - hb' b p := by
  induction n with
  | zero => simp [bal]
  | succ n ih =>
    rw [bal_succ, ih, ← add_assoc, hb_succ, show ((p : ℤ) + n).toNat = p + n by omega]; ring

omit hb in
lemma db_top {p : ℕ} (h : ∀ s, p < s → hb' b p < hb' b s) : db b p = ⊤ := by
  refine wait_top.mpr fun m hm e => ?_
  rw [bal_kb] at e; have := h (p + m) (by omega); omega

/-- The height inside a run. -/
lemma hb_run (i n : ℕ) (hn : n ≤ len 1 b (kb b i)) :
    hb' b (pb b i + n) = hb' b (pb b i) + n * sg i.bodd := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, hb_succ, ih (by omega), kb_run hb (i := i) (by omega) (by rw [pb_succ]; omega)]
    push_cast; ring

lemma hb_run_end (i : ℕ) :
    hb' b (pb b (i + 1)) = hb' b (pb b i) + len 1 b (kb b i) * sg i.bodd := by
  rw [pb_succ, hb_run hb i _ le_rfl]

/-- The letter changes only at the cuts `P(j)`. -/
lemma kb_step (i : ℕ) : kb b (i + 1) = kb b i ∨ ∃ j, i + 1 = pb b j ∧ kb b (i + 1) = j.bodd := by
  obtain ⟨j, h1, h2⟩ := exists_run hb i
  by_cases h : i + 1 < pb b (j + 1)
  · left; rw [kb_run hb h1 h2, kb_run hb (by omega) h]
  · right; have e : i + 1 = pb b (j + 1) := by omega
    exact ⟨j + 1, e, by rw [e, kb_pb hb]⟩

end
end Kol.Ret
