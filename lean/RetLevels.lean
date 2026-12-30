import RetSound

/-!
# Waits at ancestors one to four levels up

Public note: `results/structure/three-levels`, Theorem 1 and Corollary 2; and the forced alignment
at four levels.

* `one_level`: `min(d(p), e_1(p)) ≤ 2b` over any two letters `a < b`.
* `two_levels`, `three_levels`: the bounds 10 and 82 over `{1,2}`.
* `spacing`: two waits above 82 on one ancestor line are at least four levels apart.
* `forced`: if `min(d(p), e_4(p)) > 54`, the top letter is 2, the first three phases are 1 and the
  offset is 3.
* `KR`: the Kolakoski sequence with its rows; `sharp_*`: the bounds are attained in it.
-/

namespace Kol.Ret
open List

/-- **Theorem 1(a).** Over two letters `a < b`, one level up, the bound is `2b`. -/
theorem one_level {a b : ℕ} (ha : 0 < a) (hab : a < b) (S : Row a b) {p q : ℤ}
    (h : S.Anc 1 q p) : min (wait (S.x 0) p) (S.far 1 q p) ≤ (2 * b : ℕ) := by
  obtain ⟨hI, h1, h2⟩ := h
  simp only [Row.R] at h1 h2
  have s1 := S.step 0 q hI
  have s2 := S.step 0 (q + 1) hI.succ
  have b1 : len a b (S.x 1 q) ≤ b := by unfold len; split_ifs <;> omega
  have b2 : len a b (S.x 1 (q + 1)) ≤ b := by unfold len; split_ifs <;> omega
  simp only [zero_add] at s1 s2
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = S.r 0 (q + 1) - p := ⟨(S.r 0 (q + 1) - p).toNat, by omega⟩
  by_cases huw : u ≤ len a b (S.x 1 (q + 1))
  · refine min_le_of_left_le ((wait_le (m := u + u) (by omega) ?_).trans ?_)
    · rw [bal_add, bal_const (c := S.x 0 (S.r 0 q)) fun i hi =>
          S.same 0 q hI _ (by omega) (by omega),
        bal_const (c := !S.x 0 (S.r 0 q)) fun i hi => by
          rw [← S.alt 0 q hI]; exact S.same 0 (q + 1) hI.succ _ (by omega) (by omega), sg_not]
      ring
    · exact_mod_cast (show u + u ≤ 2 * b by omega)
  · have e1 : S.x 1 q = true := by
      by_contra hc
      have : S.x 1 q = false := by simpa using hc
      rw [this] at s1; simp only [len, Bool.false_eq_true, ite_false] at s1 huw
      split_ifs at huw <;> omega
    have e2 : S.x 1 (q + 1) = false := by
      by_contra hc
      have : S.x 1 (q + 1) = true := by simpa using hc
      rw [e1] at s1; rw [this] at huw; simp only [len, ite_true] at s1 huw; omega
    have hw : wait (S.x 1) q = (2 : ℕ) := by
      refine wait_eq two_pos ?_ fun i h1 h2 => ?_
      · simp [bal, Finset.sum_range_succ, e1, e2, sg]
      · obtain rfl : i = 1 := by omega
        simp [bal, e1, sg]
    refine min_le_of_right_le ?_
    rw [Row.far_eq hw]
    rw [e1] at s1; rw [e2] at s2; simp only [len, ite_true, Bool.false_eq_true, ite_false] at s1 s2
    simp only [Row.R]
    rw [show q + ((2 : ℕ) : ℤ) = q + 1 + 1 by push_cast; ring]
    exact_mod_cast (show (S.r 0 (q + 1 + 1) - p).toNat ≤ 2 * b by omega)

variable (S : Row 1 2) {p q : ℤ}

lemma of_none {N k n : ℕ} (h : all N none3 k n = true) (hq : S.Anc k q p) :
    min (wait (S.x 0) p) (S.far k q p) ≤ N := by
  rcases S.sound h hq with ⟨m, -, e⟩ | e
  · simp [none3] at e
  · exact e

/-- Theorem 1(a) over `{1,2}`, by the finite check. -/
theorem one_level_two (h : S.Anc 1 q p) : min (wait (S.x 0) p) (S.far 1 q p) ≤ (4 : ℕ) :=
  of_none S chk1 h

/-- **Theorem 1(b)**, two levels. -/
theorem two_levels (h : S.Anc 2 q p) : min (wait (S.x 0) p) (S.far 2 q p) ≤ (10 : ℕ) :=
  of_none S chk2 h

/-- **Theorem 1(b)**, three levels. -/
theorem three_levels (h : S.Anc 3 q p) : min (wait (S.x 0) p) (S.far 3 q p) ≤ (82 : ℕ) :=
  of_none S chk3 h

/-- **Corollary 2.** If the waits at a cut `p` of row `m` and at its `k`-th ancestor, `k ≥ 1`, both
exceed 82, then `k ≥ 4`. -/
theorem spacing {m k : ℕ} (hk : 0 < k) (h : (S.up m).Anc k q p)
    (h1 : (82 : ℕ) < wait (S.x m) p) (h2 : (82 : ℕ) < wait (S.x (m + k)) q) : 4 ≤ k := by
  by_contra hc
  have hl := Row.wait_le_far one_pos two_pos h
  have key : min (wait ((S.up m).x 0) p) ((S.up m).far k q p) ≤ (82 : ℕ) := by
    obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · exact (one_level_two _ h).trans (by norm_num)
    · exact (two_levels _ h).trans (by norm_num)
    · exact three_levels _ h
  rcases min_le_iff.mp key with e | e
  · exact absurd h1 (not_lt.mpr e)
  · exact absurd h2 (not_lt.mpr (hl.trans e))

/-- **Forced alignment.** If `min(d(p), e_4(p)) > 54`, then the letter after the fourth ancestor `q`
is 2, the first letters of its images one, two and three levels down are 1, and `p` is the cut
after the third letter of its image four levels down. -/
theorem forced (h : S.Anc 4 q p) (h4 : (54 : ℕ) < min (wait (S.x 0) p) (S.far 4 q p)) :
    S.x 4 q = true ∧ S.x 3 (S.r 3 q) = false ∧ S.x 2 (S.r 2 (S.r 3 q)) = false ∧
      S.x 1 (S.r 1 (S.r 2 (S.r 3 q))) = false ∧ p = S.R 4 q + 3 := by
  rcases S.sound chk4 h with ⟨m, hm, e⟩ | e
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_eq_add_one, wd_cons] at e
    simp only [Row.ph] at e
    have h0 := h.2.1
    generalize S.x 4 q = y1 at e ⊢
    generalize S.x 3 (S.r 3 q) = y2 at e ⊢
    generalize S.x 2 (S.r 2 (S.r 3 q)) = y3 at e ⊢
    generalize S.x 1 (S.r 1 (S.r 2 (S.r 3 q))) = y4 at e ⊢
    cases y1 <;> cases y2 <;> cases y3 <;> cases y4 <;> simp [exc4] at e
    exact ⟨rfl, rfl, rfl, rfl, by omega⟩
  · exact absurd h4 (not_lt.mpr e)

/-! ### The Kolakoski sequence -/

/-- The letters of `K`; only the sites `0, 1, 2, …` matter. -/
def kz (z : ℤ) : Bool := k z.toNat

lemma kz_nat (n : ℕ) : kz n = k n := by simp [kz]

lemma k_run {i s : ℕ} (h1 : P i ≤ s) (h2 : s < P (i + 1)) : k s = i.bodd := by
  rw [P_succ] at h2
  obtain rfl | ⟨rfl, h⟩ : s = P i ∨ (s = P i + 1 ∧ k i = true) := by
    cases e : k i
    · rw [e] at h2; simp [val] at h2; left; omega
    · rw [e] at h2; simp only [val, ite_true] at h2
      rcases (show s = P i ∨ s = P i + 1 by omega) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, rfl⟩
  · exact k_P i
  · exact k_P_succ h

/-- The Kolakoski sequence, all of whose rows are the sequence itself. -/
def KR : Row 1 2 where
  one := true
  x _ := kz
  r _ z := P z.toNat
  zero _ _ := by simp [P_zero]
  step _ i h := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (h rfl)
    rw [show ((n : ℤ) + 1).toNat = n + 1 by omega, Int.toNat_natCast, P_succ, kz_nat, Row.len_eq]
    push_cast; rfl
  same _ i h s h1 h2 := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (h rfl)
    rw [show ((n : ℤ) + 1).toNat = n + 1 by omega] at h2
    rw [Int.toNat_natCast] at h1 ⊢
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s by omega)
    rw [kz_nat, kz_nat, k_P]
    exact k_run (by exact_mod_cast h1) (by exact_mod_cast h2)
  alt _ i h := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (h rfl)
    rw [show ((n : ℤ) + 1).toNat = n + 1 by omega, Int.toNat_natCast, kz_nat, kz_nat, k_P, k_P]
    simp

lemma KR_R (j n : ℕ) : KR.R j n = (P^[j] n : ℕ) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [Row.R, Function.iterate_succ_apply, ← ih]; simp [KR]

lemma KR_up (m : ℕ) : KR.up m = KR := rfl

/-- In `K`, `q` is the `j`-th ancestor of `p` when `P^j(q) ≤ p < P^j(q+1)`. -/
lemma KR_anc {j p q : ℕ} : KR.Anc j q p ↔ P^[j] q ≤ p ∧ p < P^[j] (q + 1) := by
  unfold Row.Anc
  have e : (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [e, KR_R, KR_R]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨Int.ofNat_le.mp h1, Int.ofNat_lt.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun _ => Int.natCast_nonneg q, Int.ofNat_le.mpr h1, Int.ofNat_lt.mpr h2⟩

lemma KR_far {j p q m : ℕ} (h : wait kz q = m) :
    KR.far j q p = ((P^[j] (q + m) - p : ℕ) : ℕ∞) := by
  rw [Row.far_eq (S := KR) (k := j) (show wait (KR.x j) q = m from h), show (q : ℤ) + m = ((q + m : ℕ) : ℤ) by push_cast; rfl, KR_R,
    Int.toNat_sub]

lemma wd_kz (p n : ℕ) : wd kz p n = seg p (p + n) := by
  induction n with
  | zero => simp [wd, seg_self]
  | succ n ih =>
    rw [wd_succ, ih, ← add_assoc, seg_snoc (by omega)]
    congr 2

/-- Waits in `K` read from a computed prefix. -/
lemma wait_kp {j p n m : ℕ} (hl : p + n ≤ (kp j).length)
    (h : ret (((kp j).take (p + n)).drop p) = m) (hm : m ≠ 0) : wait kz p = m := by
  have e : wd kz p n = ((kp j).take (p + n)).drop p := by
    rw [wd_kz, seg, pre_eq hl]
  have := (ret_wd_wait (t := kz) (p := p) (n := n) (by rw [e, h]; exact hm)).2
  rw [this, e, h]

lemma P_kp {j x : ℕ} (hl : x ≤ (kp j).length) : P x = valsum ((kp j).take x) := by
  rw [P, pre_eq hl]

end Kol.Ret
