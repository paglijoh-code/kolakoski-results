import KolakoskiCore.Records

/-!
# The Kolakoski sequence, its cuts and their keys

Indexing. The notes write `K = K₁K₂K₃… = 122112…` and `P(i) = Σ_{j≤i} K_j`. Here `k x = K_{x+1}`
(so `k 0 = 1`, `k 1 = 2`, `k 2 = 2`), and `P x = Σ_{j<x} k_j`, which is the same `P` on the same
cut numbers. Cut `x` is the boundary before `K_{x+1}`; its depth-0 tile is the letter `k x`, and
its depth-`n` key is `(K_{x+1}, (Pʲ(x) mod 2)_{j<n})`, here `keyK n x = k x :: phs n x`.
Letters are `Bool` (`false = 1`, `true = 2`); a phase bit `true` means the first run has colour 2.

`K` is defined as the limit of the prefixes `kp 0 = 12`, `kp (m+1) = E 1 (kp m)`.
-/

namespace Kol

open List

/-! ### Prefixes -/

/-- The prefix chain `12, 122, 12211, …` (each is the run expansion of the last, first colour 1). -/
def kp : ℕ → List Bool
  | 0 => [false, true]
  | m + 1 => E false (kp m)

/-- The first `kp m` of length at least `n` (search with fuel `n`). -/
def kpUntil (n : ℕ) : List Bool := go n (kp 0)
where
  go : ℕ → List Bool → List Bool
    | 0, w => w
    | f + 1, w => if n ≤ w.length then w else go f (E false w)

/-- The first `x` letters of `K`. -/
def pre (x : ℕ) : List Bool := (kpUntil x).take x

/-- `k x = K_{x+1}`. -/
def k (x : ℕ) : Bool := (pre (x + 1)).getD x false

/-- `P x = Σ_{j<x} k_j`. -/
def P (x : ℕ) : ℕ := valsum (pre x)

/-- The letters of `K` at cuts `a ≤ x < b`. -/
def seg (a b : ℕ) : List Bool := (pre b).drop a

/-- The phase bits `(Pʲ(x) mod 2)_{j<n}`. -/
def phs (n x : ℕ) : List Bool := (List.range n).map fun j => (P^[j] x).bodd

/-- The depth-`n` key of cut `x`. -/
def keyK (n x : ℕ) : List Bool := k x :: phs n x

/-- `u_r = P^r(2)`. -/
def u (r : ℕ) : ℕ := P^[r] 2

/-- The row `I_r = [u_r, u_{r+1})`. -/
def row (r : ℕ) : Finset ℕ := Finset.Ico (u r) (u (r + 1))

/-- `N_r = |I_r|`. -/
def N (r : ℕ) : ℕ := u (r + 1) - u r

/-! ### Basic facts about the prefixes -/

lemma valsum_append (u v : List Bool) : valsum (u ++ v) = valsum u + valsum v := by
  simp [valsum]

lemma valsum_eq (w : List Bool) : valsum w = w.length + w.count true := by
  induction w with
  | nil => simp [valsum]
  | cons x w ih =>
    cases x <;> simp_all [valsum] <;> omega

lemma length_le_valsum (w : List Bool) : w.length ≤ valsum w := by
  rw [valsum_eq]; omega

lemma valsum_le (w : List Bool) : valsum w ≤ 2 * w.length := by
  rw [valsum_eq]; have := count_le_length (a := true) (l := w); omega

lemma E_prefix {u v : List Bool} (h : u <+: v) (b : Bool) : E b u <+: E b v := by
  obtain ⟨t, rfl⟩ := h
  rw [E_append]; exact prefix_append _ _

lemma kp_prefix_succ (m : ℕ) : kp m <+: kp (m + 1) := by
  induction m with
  | zero => exact ⟨[true], rfl⟩
  | succ m ih => exact E_prefix ih false

lemma kp_prefix {m m' : ℕ} (h : m ≤ m') : kp m <+: kp m' := by
  induction h with
  | refl => exact prefix_refl _
  | step _ ih => exact ih.trans (kp_prefix_succ _)

lemma true_mem_kp (m : ℕ) : true ∈ kp m :=
  (kp_prefix (Nat.zero_le m)).subset (by simp [kp])

lemma length_kp (m : ℕ) : m + 2 ≤ (kp m).length := by
  induction m with
  | zero => simp [kp]
  | succ m ih =>
    rw [kp, length_E, valsum_eq]
    have := count_pos_iff.2 (true_mem_kp m)
    omega

lemma kpUntil_go (n f m : ℕ) :
    ∃ m', kpUntil.go n f (kp m) = kp m' ∧ (n ≤ (kp m').length ∨ m' = m + f) := by
  induction f generalizing m with
  | zero => exact ⟨m, rfl, Or.inr rfl⟩
  | succ f ih =>
    simp only [kpUntil.go]
    split_ifs with h
    · exact ⟨m, rfl, Or.inl h⟩
    · obtain ⟨m', h1, h2⟩ := ih (m + 1)
      refine ⟨m', h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · right; omega

lemma kpUntil_spec (n : ℕ) : ∃ m, kpUntil n = kp m ∧ n ≤ (kp m).length := by
  obtain ⟨m', h1, h2⟩ := kpUntil_go n n 0
  refine ⟨m', h1, ?_⟩
  rcases h2 with h2 | h2
  · exact h2
  · have := length_kp m'; omega

lemma take_of_prefix {u v : List Bool} (h : u <+: v) {x : ℕ} (hx : x ≤ u.length) :
    u.take x = v.take x := by
  obtain ⟨t, rfl⟩ := h
  rw [take_append_of_le_length hx]

/-- `pre x` is the first `x` letters of any long enough `kp m`. -/
lemma pre_eq {x m : ℕ} (hx : x ≤ (kp m).length) : pre x = (kp m).take x := by
  obtain ⟨m', h1, h2⟩ := kpUntil_spec x
  rw [pre, h1]
  rcases le_total m m' with h | h
  · exact (take_of_prefix (kp_prefix h) hx).symm
  · exact take_of_prefix (kp_prefix h) h2

lemma pre_eq' (x : ℕ) : pre x = (kp x).take x :=
  pre_eq (by have := length_kp x; omega)

lemma length_pre (x : ℕ) : (pre x).length = x := by
  rw [pre_eq', length_take]; have := length_kp x; omega

lemma pre_take {a b : ℕ} (h : a ≤ b) : pre a = (pre b).take a := by
  rw [pre_eq (m := b) (by have := length_kp b; omega), pre_eq' b, take_take, min_eq_left h]

lemma pre_succ (x : ℕ) : pre (x + 1) = pre x ++ [k x] := by
  have h1 := pre_take (Nat.le_succ x)
  have hl := length_pre (x + 1)
  conv_lhs => rw [← take_append_drop x (pre (x + 1))]
  rw [← h1]
  congr 1
  have : (pre (x + 1)).drop x = [(pre (x + 1))[x]'(by omega)] := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp at h2; subst h2; simp
  rw [this, k]
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl

/-- **Self-reading.** The run expansion of `K` (first colour 1) is `K`. -/
lemma E_pre (x : ℕ) : E false (pre x) = pre (P x) := by
  have hpre : E false (pre x) <+: kp (x + 1) := by
    rw [pre_eq', kp]
    exact E_prefix (take_prefix x _) false
  have hl : (E false (pre x)).length = P x := length_E _ _
  rw [prefix_iff_eq_take.1 hpre, hl]
  exact (pre_eq (by rw [← hl]; exact hpre.length_le)).symm


lemma val_pos (x : Bool) : 0 < val x := by cases x <;> simp

lemma P_succ (x : ℕ) : P (x + 1) = P x + val (k x) := by
  simp [P, pre_succ, valsum]

lemma P_zero : P 0 = 0 := by simp [P, pre, valsum]

lemma le_P (x : ℕ) : x ≤ P x := by
  have := length_le_valsum (pre x); rwa [length_pre] at this

lemma P_mono : Monotone P := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [P_succ]; omega

lemma P_iter_mono (n : ℕ) : Monotone (P^[n]) := P_mono.iterate n

lemma le_P_iter (n x : ℕ) : x ≤ P^[n] x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact (le_P x).trans (ih _)

/-! ### Segments -/

lemma pre_append_seg {a b : ℕ} (h : a ≤ b) : pre a ++ seg a b = pre b := by
  rw [seg, pre_take h, take_append_drop]

lemma length_seg (a b : ℕ) : (seg a b).length = b - a := by
  simp [seg, length_pre]

lemma seg_self (a : ℕ) : seg a a = [] := by
  simp [seg, length_pre]

lemma seg_append {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : seg a b ++ seg b c = seg a c := by
  have e1 := pre_append_seg h1
  have e2 := pre_append_seg h2
  have e3 := pre_append_seg (h1.trans h2)
  rw [← e1, append_assoc] at e2
  rw [← e3] at e2
  exact append_cancel_left e2

lemma seg_single (a : ℕ) : seg a (a + 1) = [k a] := by
  have := pre_append_seg (Nat.le_succ a)
  rw [pre_succ] at this
  exact append_cancel_left this

lemma seg_snoc {a b : ℕ} (h : a ≤ b) : seg a (b + 1) = seg a b ++ [k b] := by
  rw [← seg_append h (Nat.le_succ b), seg_single]

lemma seg_cons {a b : ℕ} (h : a < b) : seg a b = k a :: seg (a + 1) b := by
  rw [← seg_append (Nat.le_succ a) h, seg_single]; rfl

/-- **Self-reading, one run.** Cut `x` reads as the run `x` of colour `1 + (x mod 2)`. -/
lemma seg_run (x : ℕ) : seg (P x) (P (x + 1)) = replicate (val (k x)) x.bodd := by
  have h1 : pre (P (x + 1)) = pre (P x) ++ replicate (val (k x)) x.bodd := by
    rw [← E_pre, pre_succ, E_append, ← E_pre, length_pre]
    simp
  have h2 := pre_append_seg (P_mono (Nat.le_succ x))
  rw [h1] at h2
  exact append_cancel_left h2

lemma k_P (x : ℕ) : k (P x) = x.bodd := by
  have h := seg_run x
  have hlt : P x < P (x + 1) := by rw [P_succ]; cases k x <;> simp
  rw [seg_cons hlt] at h
  cases hk : k x <;> simp [hk] at h <;> exact h.1

lemma k_P_succ {x : ℕ} (hx : k x = true) : k (P x + 1) = x.bodd := by
  have h := seg_run x
  have hlt : P x + 1 < P (x + 1) := by rw [P_succ, hx]; simp
  rw [seg_cons (by omega), seg_cons hlt, hx] at h
  simp at h
  exact h.2.1

lemma bodd_sub {a b : ℕ} (h : a ≤ b) : (a.bodd ^^ (b - a).bodd) = b.bodd := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [Nat.bodd_add]

/-- **Core lemma.** The expansion of a segment of cuts is the segment of their children. -/
lemma E_seg {a b : ℕ} (h : a ≤ b) : E a.bodd (seg a b) = seg (P a) (P b) := by
  induction b, h using Nat.le_induction with
  | base => simp [seg_self]
  | succ b hab ih =>
    rw [seg_snoc hab, E_append, ih, length_seg, bodd_sub hab]
    have : E b.bodd [k b] = seg (P b) (P (b + 1)) := by rw [seg_run]; simp
    rw [this]
    exact seg_append (P_mono hab) (P_mono (Nat.le_succ b))

/-! ### Tiles and keys -/

lemma phs_succ (n x : ℕ) : phs (n + 1) x = x.bodd :: phs n (P x) := by
  simp [phs, range_succ_eq_map, Function.iterate_succ_apply]

lemma length_phs (n x : ℕ) : (phs n x).length = n := by simp [phs]

lemma take_phs {h n : ℕ} (hh : h ≤ n) (x : ℕ) : (phs n x).take h = phs h x := by
  simp [phs, ← map_take, take_range, min_eq_left hh]

/-- **Tile lemma.** The alternating expansion of the segment `[a, b)` with the phases of `a`
spells the segment `[Pⁿa, Pⁿb)`. -/
lemma Wf_seg (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    Wf (seg a b) (phs n a) = seg (P^[n] a) (P^[n] b) := by
  induction n generalizing a b with
  | zero => simp [phs]
  | succ n ih =>
    rw [phs_succ, Wf_cons, E_seg h, ih (P_mono h)]
    simp [Function.iterate_succ_apply]

/-- **Next-cut lemma.** `B` on the phases of `a` with a segment `[a, b)` gives the phases of `b`. -/
lemma Bf_seg (n : ℕ) {a b : ℕ} (h : a ≤ b) : Bf (seg a b) (phs n a) = phs n b := by
  induction n generalizing a b with
  | zero => simp [phs]
  | succ n ih =>
    rw [phs_succ, Bf_cons, E_seg h, ih (P_mono h), length_seg, bodd_sub h, phs_succ]

lemma length_keyK (n x : ℕ) : (keyK n x).length = n + 1 := by simp [keyK, length_phs]

lemma Wty_keyK (n x : ℕ) : Wty (keyK n x) = seg (P^[n] x) (P^[n] (x + 1)) := by
  rw [keyK, Wty, W, ← Wf_seg n (Nat.le_succ x), seg_single]

lemma Lty_keyK (n x : ℕ) : Lty (keyK n x) = P^[n] (x + 1) - P^[n] x := by
  rw [Lty, Wty_keyK, length_seg]

/-- `B` moves a key to the next cut's phases. -/
lemma B_phs (n x : ℕ) : B (k x) (phs n x) = phs n (x + 1) := by
  rw [B, ← seg_single, Bf_seg n (Nat.le_succ x)]

lemma take_keyK {h n : ℕ} (hh : h ≤ n) (x : ℕ) : (keyK n x).take (h + 1) = keyK h x := by
  simp [keyK, take_phs hh]

/-- **Ancestry.** The constituents (finer tiles) of the key of cut `x` are the keys of the
children `P x ≤ c < P (x+1)`, in order. -/
lemma constituents_keyK (n x : ℕ) :
    constituents (keyK (n + 1) x) = (range' (P x) (P (x + 1) - P x)).map (keyK n) := by
  rw [keyK, phs_succ, P_succ]
  have hk : k (P x) = x.bodd := k_P x
  cases hx : k x
  · simp only [constituents, val_false, Nat.add_sub_cancel_left, range'_one, map_cons, map_nil]
    rw [keyK, hk]
  · simp only [constituents, val_true, Nat.add_sub_cancel_left]
    rw [show range' (P x) 2 = [P x, P x + 1] from rfl]
    simp only [map_cons, map_nil, keyK, hk, k_P_succ hx, cons.injEq, and_true, true_and]
    rw [Bty]
    congr 1
    rw [← hk, B_phs]

lemma mem_descM_keyK (n m x : ℕ) (y : List Bool) (hy : y ∈ descM m (keyK (n + m) x)) :
    ∃ c, P^[m] x ≤ c ∧ c < P^[m] (x + 1) ∧ y = keyK n c := by
  induction m generalizing x with
  | zero => simp [descM] at hy; exact ⟨x, le_rfl, by simp, hy⟩
  | succ m ih =>
    rw [← add_assoc, descM, constituents_keyK, flatMap_map, mem_flatMap] at hy
    obtain ⟨c, hc, hy⟩ := hy
    rw [mem_range'_1] at hc
    obtain ⟨c', h1, h2, rfl⟩ := ih c hy
    refine ⟨c', ?_, ?_, rfl⟩
    · rw [Function.iterate_succ_apply]; exact (P_iter_mono m (by omega)).trans h1
    · rw [Function.iterate_succ_apply]
      exact lt_of_lt_of_le h2 (P_iter_mono m (by omega))

/-! ### Part 1.4: the finite form of (19) on `K` -/

/-- **Finite (19).** Let `Z` be a set of depth-`h` keys that no cut `c ≥ 2` of `K` has, `H = h+1`,
`Q = Σ_{z∈Z} Σ_{c∈W_h(z)} c`. For any finite set `X` of cuts `≥ 2`, the keys of `X` at depth `n`
have total length `Σ L_n(y) ≤ 2·(3^H − Q)^⌊n/H⌋·3^(n mod H)`, i.e. fair mass `≤ (1 − q)^⌊n/H⌋`. -/
theorem finite19 (h n : ℕ) (Z : Finset (List Bool)) (hZ : ∀ z ∈ Z, z.length = h + 1)
    (homit : ∀ c, 2 ≤ c → keyK h c ∉ Z) (X : Finset ℕ) (hX : ∀ x ∈ X, 2 ≤ x) :
    ∑ y ∈ X.image (keyK n), Lty y
      ≤ 2 * (3 ^ (h + 1) - ∑ z ∈ Z, valsum (Wty z)) ^ (n / (h + 1)) * 3 ^ (n % (h + 1)) := by
  apply mass_bound h n Z hZ
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact length_keyK n x
  · intro y hy m hm _ y' hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨d, rfl⟩ : ∃ d, n = d + m := ⟨n - m, by omega⟩
    obtain ⟨c, hc, -, rfl⟩ := mem_descM_keyK d m x y' hy'
    rw [take_keyK (by omega)]
    exact homit c (le_trans (hX x hx) ((le_P_iter m x).trans hc))

/-- Every cut in a row is at least 2. -/
lemma two_le_of_mem_row {r x : ℕ} (hx : x ∈ row r) : 2 ≤ x := by
  simp only [row, Finset.mem_Ico] at hx
  exact (le_P_iter r 2).trans hx.1

/-- **(19) for a row.** Occupied keys of the terminal row `r ≥ n` (cuts of row `r − n`). -/
theorem finite19_row (h n s : ℕ) (Z : Finset (List Bool)) (hZ : ∀ z ∈ Z, z.length = h + 1)
    (homit : ∀ c, 2 ≤ c → keyK h c ∉ Z) :
    ∑ y ∈ (row s).image (keyK n), Lty y
      ≤ 2 * (3 ^ (h + 1) - ∑ z ∈ Z, valsum (Wty z)) ^ (n / (h + 1)) * 3 ^ (n % (h + 1)) :=
  finite19 h n Z hZ homit (row s) fun _ hx => two_le_of_mem_row hx

/-! ### Part 1.5: the support count at the critical depth -/

lemma u_succ (r : ℕ) : u (r + 1) = P (u r) := by
  simp [u, Function.iterate_succ_apply']

lemma u_add (r n : ℕ) : P^[n] (u r) = u (r + n) := by
  simp [u, ← Function.iterate_add_apply, add_comm]

lemma u_zero : u 0 = 2 := rfl

lemma k_zero : k 0 = false := by decide
lemma k_one : k 1 = true := by decide

lemma P_two : P 2 = 3 := by decide

lemma u_lt_succ (r : ℕ) : u r < u (r + 1) := by
  rw [u_succ]
  have h2 : 2 ≤ u r := le_P_iter r 2
  have : P 2 + (u r - 2) ≤ P (u r) := by
    have hmono : ∀ d, P 2 + d ≤ P (2 + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have e1 := P_succ (2 + d)
        have e2 := val_pos (k (2 + d))
        rw [show 2 + (d + 1) = 2 + d + 1 by omega]
        omega
    have := hmono (u r - 2)
    rwa [show 2 + (u r - 2) = u r by omega] at this
  rw [P_two] at this
  omega

/-- **Row tiling.** The depth-`n` tiles of the cuts of row `s` tile row `s + n`. -/
theorem sum_row_Lty (n s : ℕ) : ∑ x ∈ row s, Lty (keyK n x) = N (s + n) := by
  simp only [Lty_keyK, row, N]
  have hmono := P_iter_mono n
  have : ∀ b, u s ≤ b →
      ∑ x ∈ Finset.Ico (u s) b, (P^[n] (x + 1) - P^[n] x) = P^[n] b - P^[n] (u s) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [Finset.sum_Ico_succ_top hb, ih]
      have h1 := hmono hb
      have h2 : P^[n] b ≤ P^[n] (b + 1) := hmono (by omega)
      omega
  rw [this _ (u_lt_succ s).le, u_add, u_succ, ← u_succ, u_add]
  ring_nf

/-- Each occupied key's count times its length, summed, is `N`; so `N ≤ C · Σ_occ L`. -/
theorem N_le_C_mul_support (n s C : ℕ)
    (hC : ∀ y, ((row s).filter fun x => keyK n x = y).card ≤ C) :
    N (s + n) ≤ C * ∑ y ∈ (row s).image (keyK n), Lty y := by
  rw [← sum_row_Lty, Finset.sum_comp, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hC y)

lemma N_pos (r : ℕ) : 0 < N r := by have := u_lt_succ r; simp [N]; omega

lemma N_le_pow (r : ℕ) : N r ≤ 2 ^ r := by
  induction r with
  | zero => simp [N, u_succ, u_zero, P_two]
  | succ r ih =>
    have e : P (u (r + 1)) = P (u r) + valsum (seg (u r) (u (r + 1))) := by
      rw [P, ← pre_append_seg (u_lt_succ r).le, valsum_append]; rfl
    have h1 : N (r + 1) = valsum (seg (u r) (u (r + 1))) := by
      show u (r + 1 + 1) - u (r + 1) = _
      rw [u_succ (r + 1), e]
      have e2 := u_succ r
      omega
    rw [h1, pow_succ]
    have := valsum_le (seg (u r) (u (r + 1)))
    rw [length_seg] at this
    simp only [N] at ih
    omega

/-- The critical depth `n(r) = min{n : 2·3ⁿ ≥ N_r}`. -/
def ncrit (r : ℕ) : ℕ := Nat.find (⟨r, (N_le_pow r).trans
  (by rw [two_mul]; exact le_add_left (Nat.pow_le_pow_left (by norm_num) r))⟩ :
    ∃ n, N r ≤ 2 * 3 ^ n)

lemma ncrit_le (r : ℕ) : ncrit r ≤ r :=
  Nat.find_min' _ ((N_le_pow r).trans
    (by rw [two_mul]; exact le_add_left (Nat.pow_le_pow_left (by norm_num) r)))

lemma N_le_crit (r : ℕ) : N r ≤ 2 * 3 ^ ncrit r := Nat.find_spec (p := fun n => N r ≤ 2 * 3 ^ n) _

lemma crit_lt (r : ℕ) : 2 * 3 ^ ncrit r < 3 * N r := by
  rcases h : ncrit r with _ | n
  · have := N_pos r; omega
  · have hmin := Nat.find_min (p := fun n => N r ≤ 2 * 3 ^ n) _ (m := n)
      (by unfold ncrit at h; omega)
    rw [pow_succ]; push Not at hmin; omega

/-- **Part 1.5.** At the critical depth `n = n(r)`, with `C` bounding every key count of row `r`,
the occupied fair support `U_r = Σ_occ L/(2·3ⁿ)` exceeds `1/(3C)`. -/
theorem support_crit (r C : ℕ) (hC : ∀ y, ((row (r - ncrit r)).filter
      fun x => keyK (ncrit r) x = y).card ≤ C) :
    2 * 3 ^ ncrit r < 3 * C * ∑ y ∈ (row (r - ncrit r)).image (keyK (ncrit r)), Lty y := by
  have h1 := N_le_C_mul_support (ncrit r) (r - ncrit r) C hC
  rw [Nat.sub_add_cancel (ncrit_le r)] at h1
  have h2 := crit_lt r
  calc 2 * 3 ^ ncrit r < 3 * N r := h2
    _ ≤ 3 * (C * _) := Nat.mul_le_mul_left 3 h1
    _ = _ := by ring

theorem support_crit_rat (r C : ℕ) (hC0 : 0 < C) (hC : ∀ y, ((row (r - ncrit r)).filter
      fun x => keyK (ncrit r) x = y).card ≤ C) :
    (1 : ℚ) / (3 * C) <
      (∑ y ∈ (row (r - ncrit r)).image (keyK (ncrit r)), Lty y : ℚ) / (2 * 3 ^ ncrit r) := by
  have h := support_crit r C hC
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h' : ((2 * 3 ^ ncrit r : ℕ) : ℚ) <
      ((3 * C * ∑ y ∈ (row (r - ncrit r)).image (keyK (ncrit r)), Lty y : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

/-- **Part 1.5, Dekking reduction (finite form).** If a nonempty set `Z` of depth-`h` keys is
omitted by every cut `≥ 2` of `K`, then for every row `r`, any bound `C` on the key counts of
row `r` at its critical depth `n` satisfies `3^(H⌊n/H⌋) < 3·C·(3^H − Q)^⌊n/H⌋`,
i.e. `C > (1 − q)^(−⌊n/H⌋)/3`. -/
theorem cmax_lower (h : ℕ) (Z : Finset (List Bool)) (hZ : ∀ z ∈ Z, z.length = h + 1)
    (homit : ∀ c, 2 ≤ c → keyK h c ∉ Z) (r C : ℕ)
    (hC : ∀ y, ((row (r - ncrit r)).filter fun x => keyK (ncrit r) x = y).card ≤ C) :
    3 ^ ((h + 1) * (ncrit r / (h + 1)))
      < 3 * C * (3 ^ (h + 1) - ∑ z ∈ Z, valsum (Wty z)) ^ (ncrit r / (h + 1)) := by
  set n := ncrit r
  have h1 := support_crit r C hC
  have h2 := finite19_row h n (r - n) Z hZ homit
  have h3 : 2 * 3 ^ n < 3 * C * (2 * (3 ^ (h + 1) - ∑ z ∈ Z, valsum (Wty z)) ^ (n / (h + 1))
      * 3 ^ (n % (h + 1))) := lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2)
  have hn : 3 ^ n = 3 ^ ((h + 1) * (n / (h + 1))) * 3 ^ (n % (h + 1)) := by
    rw [← pow_add, Nat.div_add_mod]
  rw [hn] at h3
  have h4 : 3 ^ ((h + 1) * (n / (h + 1))) * 3 ^ (n % (h + 1))
      < 3 * C * (3 ^ (h + 1) - ∑ z ∈ Z, valsum (Wty z)) ^ (n / (h + 1)) * 3 ^ (n % (h + 1)) := by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right h4

/-- `q > 0`: a nonempty `Z` has `Q ≥ 1`. -/
lemma Q_pos (h : ℕ) (Z : Finset (List Bool)) (hZ : ∀ z ∈ Z, z.length = h + 1) (hne : Z.Nonempty) :
    0 < ∑ z ∈ Z, valsum (Wty z) := by
  obtain ⟨z, hz⟩ := hne
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz)
  -- every key of length h+1 has positive length (fair count of its records is L ≥ 1 if any)
  have hL : 0 < Lty z := by
    cases z with
    | nil => exact absurd (hZ [] hz) (by simp)
    | cons c ts =>
      have : ∀ (w : List Bool) (ts : List Bool), w ≠ [] → Wf w ts ≠ [] := by
        intro w ts hw
        induction ts generalizing w with
        | nil => exact hw
        | cons t ts ih =>
          apply ih
          cases w with
          | nil => exact absurd rfl hw
          | cons x w => cases x <;> simp
      exact List.length_pos_iff.2 (this [c] ts (by simp))
  have := length_le_valsum (Wty z)
  exact lt_of_lt_of_le hL this

/-! ### (19) with a cap `b` -/

/-- `C_{r,n}(y)`: the number of cuts of row `s = r − n` with depth-`n` key `y`. -/
def cnt (n s : ℕ) (y : List Bool) : ℕ := ((row s).filter fun x => keyK n x = y).card

/-- `Σ_y C(y)·L(y) = N_r`. -/
lemma sum_cnt_mul_L (n s : ℕ) :
    ∑ y ∈ (row s).image (keyK n), cnt n s y * Lty y = N (s + n) := by
  rw [← sum_row_Lty, Finset.sum_comp]
  rfl

/-- `H_n(y) = L_n(y)/(2·3ⁿ)`. -/
def Hn (n : ℕ) (y : List Bool) : ℚ := Lty y / (2 * 3 ^ n)

/-- `R_n(y) = C_n(y)/c_n` with `c_n = N_r/(2·3ⁿ)`. -/
def Rn (n s : ℕ) (y : List Bool) : ℚ := cnt n s y / (N (s + n) / (2 * 3 ^ n))

/-- `E_{r,n}(b) = Σ_y H_n (R_n − b)₊`, summed over occupied keys (the other keys have
`R_n = 0` and contribute nothing for `b ≥ 0`). -/
def En (n s : ℕ) (b : ℚ) : ℚ :=
  ∑ y ∈ (row s).image (keyK n), Hn n y * max (Rn n s y - b) 0

lemma sum_H_R (n s : ℕ) : ∑ y ∈ (row s).image (keyK n), Hn n y * Rn n s y = 1 := by
  have hN : (0 : ℚ) < N (s + n) := by exact_mod_cast N_pos (s + n)
  have h := sum_cnt_mul_L n s
  have h' : ∑ y ∈ (row s).image (keyK n), (cnt n s y : ℚ) * Lty y = N (s + n) := by
    exact_mod_cast h
  simp only [Hn, Rn]
  have : ∀ y, (Lty y : ℚ) / (2 * 3 ^ n) * ((cnt n s y : ℚ) / ((N (s + n) : ℚ) / (2 * 3 ^ n)))
      = (cnt n s y : ℚ) * Lty y / N (s + n) := by
    intro y; field_simp
  simp only [this, ← Finset.sum_div, h']
  exact div_self hN.ne'

/-- **(19) with cap `b`.** If `Z` is omitted by every cut `≥ 2`, then for every `b ≥ 0`,
`1 − E_{r,n}(b) ≤ b·(1 − q)^⌊n/H⌋` with `1 − q = (3^H − Q)/3^H`. -/
theorem finite19_cap (h n s : ℕ) (Z : Finset (List Bool)) (hZ : ∀ z ∈ Z, z.length = h + 1)
    (homit : ∀ c, 2 ≤ c → keyK h c ∉ Z) (b : ℚ) (hb : 0 ≤ b) :
    1 - En n s b ≤ b * (((3 ^ (h + 1) - ∑ z ∈ Z, valsum (Wty z) : ℕ) : ℚ) / 3 ^ (h + 1))
      ^ (n / (h + 1)) := by
  set A := 3 ^ (h + 1) - ∑ z ∈ Z, valsum (Wty z)
  set Y := (row s).image (keyK n)
  have hsupp := finite19_row h n s Z hZ homit
  -- 1 − E(b) = Σ H·min(R, b) ≤ b·Σ H
  have h1 : 1 - En n s b ≤ b * ∑ y ∈ Y, Hn n y := by
    rw [← sum_H_R n s, En, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    have hH : 0 ≤ Hn n y := by unfold Hn; positivity
    rw [← mul_sub, mul_comm b]
    apply mul_le_mul_of_nonneg_left _ hH
    rcases le_total (Rn n s y) b with hr | hr
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  have h2 : ∑ y ∈ Y, Hn n y ≤ (A / 3 ^ (h + 1) : ℚ) ^ (n / (h + 1)) := by
    simp only [Hn, ← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    have hs : (∑ y ∈ Y, (Lty y : ℚ)) ≤ 2 * (A : ℚ) ^ (n / (h + 1)) * 3 ^ (n % (h + 1)) := by
      exact_mod_cast hsupp
    have hn : (3 : ℚ) ^ n = (3 ^ (h + 1)) ^ (n / (h + 1)) * 3 ^ (n % (h + 1)) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hn, div_pow]
    have h3 : (0 : ℚ) < (3 ^ (h + 1)) ^ (n / (h + 1)) := by positivity
    rw [show (A : ℚ) ^ (n / (h + 1)) / (3 ^ (h + 1)) ^ (n / (h + 1)) *
        (2 * ((3 ^ (h + 1)) ^ (n / (h + 1)) * 3 ^ (n % (h + 1))))
        = 2 * (A : ℚ) ^ (n / (h + 1)) * 3 ^ (n % (h + 1)) by field_simp]
    exact hs
  calc 1 - En n s b ≤ b * ∑ y ∈ Y, Hn n y := h1
    _ ≤ b * (A / 3 ^ (h + 1) : ℚ) ^ (n / (h + 1)) := mul_le_mul_of_nonneg_left h2 hb

end Kol
