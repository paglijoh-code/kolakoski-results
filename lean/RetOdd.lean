import RetKb

/-!
# Odd letters: infinite waits two levels apart

Public note: `results/structure/three-levels`, Lemma 3 and Proposition 4 (letters 1 and 3), here for
every odd `b ≥ 3`.
-/

namespace Kol.Ret

variable {b : ℕ}

section
variable (hb : 2 ≤ b) (ho : b.bodd = true)
include hb ho

omit hb in
/-- All letters are odd, so `P(n)` has the parity of `n`. -/
lemma pb_bodd (n : ℕ) : (pb b n).bodd = n.bodd := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : (len 1 b (kb b n)).bodd = true := by cases kb b n <;> simp [len, ho]
    rw [pb_succ, Nat.bodd_add, ih, this]; simp

/-- The start of the last run in the 2-fold image of the letter after cut `r`. -/
def ff (b r : ℕ) : ℕ := pb b (pb b (r + 1) - 1)

omit ho in
/-- `f(r) = P²(r) + b(z_{r+1} − 1)` for odd `r`. -/
lemma ff_eq {r : ℕ} (hr : r.bodd = true) :
    ff b r = pb b (pb b r) + b * (len 1 b (kb b r) - 1) := by
  have key : ∀ n ≤ len 1 b (kb b r) - 1, pb b (pb b r + n) = pb b (pb b r) + b * n := by
    intro n hn; induction n with
    | zero => simp
    | succ n ih =>
      have := len1_pos hb (kb b r)
      rw [← add_assoc, pb_succ, ih (by omega), kb_run hb (i := r) (by omega)
        (by rw [pb_succ]; omega), hr]; simp [len]; ring
  have := len1_pos hb (kb b r)
  rw [ff, pb_succ, show pb b r + len 1 b (kb b r) - 1 = pb b r + (len 1 b (kb b r) - 1) by omega,
    key _ le_rfl]

lemma ff_odd {r : ℕ} (hr : r.bodd = true) : (ff b r).bodd = true := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := pb b (r + 1)) (by
    have := pb_lt hb r; omega)
  have h := pb_bodd ho (r + 1)
  rw [hm] at h; rw [ff, pb_bodd ho, hm]
  simp only [Nat.bodd_succ, hr, Nat.succ_eq_add_one, Nat.add_sub_cancel] at h ⊢
  simpa using h

omit ho in
/-- The second ancestor of `f(r)` is `r`. -/
lemma ff_anc (r : ℕ) : (KbR hb).Anc 2 r (ff b r) := by
  rw [KbR_anc]
  have h := pb_lt hb r
  exact ⟨(pb_mono hb).monotone (show pb b r ≤ pb b (r + 1) - 1 by omega),
    pb_mono hb (show pb b (r + 1) - 1 < pb b (r + 1) by omega)⟩

omit ho in
lemma ff_gt {r : ℕ} (hr : r.bodd = true) : r < ff b r := by
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by interval_cases r <;> simp_all
    rw [ff_eq hb hr, pb_one hb, pb_one hb, kb_one hb]
    simp only [len, ite_true]
    have := Nat.mul_le_mul hb (show 1 ≤ b - 1 by omega); omega
  · have h1 := pb_gt hb h
    have h2 := pb_gt hb (h.trans h1.le)
    have := (pb_mono hb).monotone (show pb b r ≤ pb b (r + 1) - 1 by have := pb_lt hb r; omega)
    unfold ff; omega

/-- After `f(r)` the height never comes back to its value there. -/
theorem ff_climb {r : ℕ} (hr : r.bodd = true) {s : ℕ} (hs : ff b r < s) :
    hb' b (ff b r) < hb' b s := by
  have hb3 : 3 ≤ b := by
    rcases Nat.lt_or_ge b 3 with h | h
    · obtain rfl : b = 2 := by omega
      simp at ho
    · exact h
  obtain ⟨i0, hi⟩ : ∃ i, pb b (r + 1) = i + 1 := Nat.exists_eq_succ_of_ne_zero (by
    have := pb_lt hb r; omega)
  have e0 : ff b r = pb b i0 := by rw [ff, hi]; rfl
  have o1 : (i0 + 1).bodd = false := by rw [← hi, pb_bodd ho]; simp [hr]
  have o0 : i0.bodd = true := by simpa using o1
  have k0 : kb b i0 = true := by
    rw [kb_run hb (i := r) (by have := pb_lt hb r; omega) (by omega), hr]
  have k1 : kb b (i0 + 1) = false := by rw [← hi, kb_pb hb]; simp [hr]
  rw [e0] at hs ⊢
  have st := hb_run_end hb i0
  rw [k0, o0] at st; simp only [len, sg, ite_true, mul_one] at st
  -- the invariant along the runs
  have inv : ∀ i, i0 + 1 ≤ i → hb' b (pb b i0) + (if i.bodd then (b : ℤ) - 1 else
      if kb b i then 2 * b - 1 else b) ≤ hb' b (pb b i) := by
    intro i h; induction i, h using Nat.le_induction with
    | base => rw [o1, k1, st]; simp
    | succ i _ ih =>
      have e := hb_run_end hb i
      have o : (i + 1).bodd = !i.bodd := Nat.bodd_succ i
      rw [e, o]
      rcases kb_step hb i with hk | ⟨j, h1, h2⟩
      · rw [hk]; cases h1 : i.bodd <;> cases h2 : kb b i <;> rw [h1, h2] at ih <;>
          simp [len, sg] at ih ⊢ <;> omega
      · have h3 : kb b (i + 1) = !i.bodd := by rw [h2, ← pb_bodd ho j, ← h1, o]
        rw [h3]; cases h1 : i.bodd <;> cases h2 : kb b i <;> rw [h1, h2] at ih <;>
          simp [len, sg] at ih ⊢ <;> omega
  obtain ⟨i, h1, h2⟩ := exists_run hb s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [pb_succ] at h2
  rw [hb_run hb i n (by omega)]
  have hi0 : i0 ≤ i := by
    by_contra hc
    have := (pb_mono hb).monotone (show i + 1 ≤ i0 by omega); rw [pb_succ] at this; omega
  rcases Nat.eq_or_lt_of_le hi0 with rfl | hi0
  · rw [o0]; simp only [sg, ite_true]; omega
  · have := inv i hi0
    cases h3 : i.bodd <;> cases h4 : kb b i <;> rw [h3, h4] at this <;> rw [h4] at h2 <;>
      simp [len, sg] at this h2 ⊢ <;> omega

/-- **Proposition 4, for every odd `b ≥ 3`.** For every odd `r` there is an odd cut with second
ancestor `r` at which no balanced block starts. -/
theorem odd_no_return {r : ℕ} (hr : r.bodd = true) :
    ∃ p : ℕ, p.bodd = true ∧ r < p ∧ (KbR hb).Anc 2 r p ∧ db b p = ⊤ :=
  ⟨ff b r, ff_odd hb ho hr, ff_gt hb hr, ff_anc hb r, db_top fun _ h => ff_climb hb ho hr h⟩

/-- The chain `r₀ = 1`, `r_{i+1} = f(r_i)`. -/
def rr (b i : ℕ) : ℕ := (ff b)^[i] 1

omit hb ho in
lemma rr_succ (i : ℕ) : rr b (i + 1) = ff b (rr b i) := Function.iterate_succ_apply' _ _ _

lemma rr_odd (i : ℕ) : (rr b i).bodd = true := by
  induction i with
  | zero => simp [rr]
  | succ i ih => rw [rr_succ]; exact ff_odd hb ho ih

lemma rr_mono : StrictMono (rr b) := strictMono_nat_of_lt_succ fun i => by
  rw [rr_succ]; exact ff_gt hb (rr_odd hb ho i)

/-- Along the chain every wait after the first is infinite. -/
theorem rr_wait (i : ℕ) : db b (rr b (i + 1)) = ⊤ := by
  rw [rr_succ]; exact db_top fun _ h => ff_climb hb ho (rr_odd hb ho i) h

omit ho in
/-- `r_i` is the `2m`-th ancestor of `r_{i+m}`. -/
theorem rr_anc (i m : ℕ) : (KbR hb).Anc (2 * m) (rr b i) (rr b (i + m)) := by
  induction m with
  | zero => rw [KbR_anc]; simp
  | succ m ih =>
    have h := Row.Anc.trans one_pos (by omega : 0 < b) (S := KbR hb) (m := 2) (k := 2 * m)
      (p := rr b (i + (m + 1))) (q := rr b (i + m)) (u := rr b i)
      (by rw [← add_assoc, rr_succ]; exact ff_anc hb _) ih
    rwa [show 2 * (m + 1) = 2 + 2 * m by ring]

/-- **Odd letters.** For every odd `b ≥ 3` and every positive even number `2m` there are infinitely
many cuts `p` of `K_b` with `d(p) = e_{2m}(p) = ∞`. -/
theorem odd_infinite {m : ℕ} (hm : 0 < m) (N : ℕ) : ∃ p q : ℕ, N < p ∧
    (KbR hb).Anc (2 * m) q p ∧ db b p = ⊤ ∧ db b q = ⊤ ∧ (KbR hb).far (2 * m) q p = ⊤ := by
  have hq := rr_wait hb ho N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨rr b (N + 1 + (m + 1)), rr b (N + 1), ?_, rr_anc hb _ _, rr_wait hb ho _, hq, ?_⟩
  · have := (rr_mono hb ho).le_apply (x := N + 1 + (m + 1)); omega
  · exact ite_eq_left hq

/-- The height at the end of a 2-fold image: a letter `b` more for odd `r`, a letter 1 for even. -/
lemma tile_height (r : ℕ) :
    hb' b (pb b (pb b (r + 1))) = hb' b (pb b (pb b r)) + (if r.bodd then (b : ℤ) else -1) := by
  have key : ∀ n ≤ len 1 b (kb b r), hb' b (pb b (pb b r + n)) = hb' b (pb b (pb b r)) +
      (if n.bodd then (if r.bodd then (b : ℤ) else -1) else 0) := by
    intro n hn; induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, hb_run_end hb, ih (by omega), kb_run hb (i := r) (by omega)
        (by rw [pb_succ]; omega), Nat.bodd_add, pb_bodd ho, Nat.bodd_succ]
      cases r.bodd <;> cases n.bodd <;> simp [len, sg]
  rw [pb_succ, key _ le_rfl]
  have : (len 1 b (kb b r)).bodd = true := by cases kb b r <;> simp [len, ho]
  rw [this]; simp

end

/-- **Lemma 3.** Over the letters 1 and 3: `S(P(P(r))) = r` for even `r` and `r − 2` for odd `r`,
where `S` counts letters 3 minus letters 1. -/
theorem height_three (r : ℕ) :
    hb' 3 (pb 3 (pb 3 r)) = if r.bodd then (r : ℤ) - 2 else r := by
  induction r with
  | zero => simp [pb_zero, hb']
  | succ r ih =>
    rw [tile_height (by norm_num) (by decide), ih, Nat.bodd_succ]
    cases r.bodd <;> simp <;> ring

end Kol.Ret

#print axioms Kol.Ret.odd_no_return
#print axioms Kol.Ret.odd_infinite
#print axioms Kol.Ret.rr_anc
#print axioms Kol.Ret.height_three
#print axioms Kol.Ret.ff_eq
