import RetKb

/-!
# Even letters: the exact bound two levels up

For even `b ≥ 4` and every smooth row over `{1,b}`, `min(d(p), e_2(p)) ≤ b³ + b² + b`
(`even_bound`). Equality holds exactly when the word at the second ancestor `q` begins with
`1^b (b1)^{b/2} b^b`, its first expansion starts with `b`, and `p` is the left end of the image of
the letter after `q` (`even_eq`). It is attained in `K_b` at `q = b² − b + 1` (`even_attained`).
-/

namespace Kol.Ret

lemma sg_mul_self (x : Bool) : sg x * sg x = 1 := by cases x <;> rfl
lemma sg_xor (x y : Bool) : sg (x ^^ y) = -(sg x * sg y) := by cases x <;> cases y <;> rfl

namespace Row
variable {b : ℕ} (S : Row 1 b) (q : ℤ)

/-- Length of the top letter `i`. -/
def tT (i : ℕ) : ℕ := len 1 b (S.x 2 (q + i))
/-- The letter of the middle row in the image of top letter `i`. -/
def tY (i : ℕ) : Bool := S.x 1 (S.r 1 (q + i))
/-- The length of the bottom runs in tile `i`. -/
def tC (i : ℕ) : ℕ := len 1 b (S.tY q i)
/-- The first bottom letter of tile `i`. -/
def tS (i : ℕ) : Bool := S.x 0 (S.R 2 (q + i))
/-- The length of the first `i` tiles. -/
def tB (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, S.tT q j * S.tC q j
/-- The bottom height counted from the left end of tile 0. -/
def tH (n : ℕ) : ℤ := bal (S.x 0) (S.R 2 q) n

lemma tB_zero : S.tB q 0 = 0 := rfl
lemma tB_succ (i : ℕ) : S.tB q (i + 1) = S.tB q i + S.tT q i * S.tC q i := Finset.sum_range_succ _ _

variable {S q}
variable (hb : 2 ≤ b) (hq : S.In q)

include hb in
lemma len1 (x : Bool) : 1 ≤ len 1 b x ∧ len 1 b x ≤ b := by cases x <;> simp [len] <;> omega

include hq in
lemma tY_succ (i : ℕ) : S.tY q (i + 1) = !S.tY q i := by
  have := S.alt 1 (q + i) (hq.add i)
  rw [tY, tY, ← this]; push_cast; rw [add_assoc]

include hq in
lemma tY_eq (i : ℕ) : S.tY q i = (S.tY q 0 ^^ i.bodd) := by
  induction i with
  | zero => simp
  | succ i ih => rw [tY_succ hq, ih]; simp

include hb hq

/-- The bottom runs of tile `i`. -/
lemma tile_run (i j : ℕ) (hj : j ≤ S.tT q i) :
    S.r 0 (S.r 1 (q + i) + j) = S.R 2 (q + i) + (j * S.tC q i : ℕ) ∧
      S.x 0 (S.r 0 (S.r 1 (q + i) + j)) = (S.tS q i ^^ j.bodd) := by
  have hI := r_in one_pos (by omega) 1 (hq.add i)
  have hs : S.r 1 (q + i + 1) = S.r 1 (q + i) + S.tT q i := S.step 1 (q + i) (hq.add i)
  induction j with
  | zero => simp [R, tS]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : S.x 1 (S.r 1 (q + i) + j) = S.tY q i :=
      S.same 1 (q + i) (hq.add i) _ (by omega) (by rw [hs]; omega)
    have h3 := S.step 0 _ (hI.add j)
    have h4 := S.alt 0 _ (hI.add j)
    rw [zero_add, e, h1] at h3
    push_cast
    rw [← add_assoc, h4, h2]
    refine ⟨?_, by simp⟩
    rw [h3, tC]; push_cast; ring

lemma tile_end (i : ℕ) : S.R 2 (q + (i + 1 : ℕ)) = S.R 2 (q + i) + (S.tT q i * S.tC q i : ℕ) ∧
    S.tS q (i + 1) = (S.tS q i ^^ (S.tT q i).bodd) := by
  obtain ⟨h1, h2⟩ := tile_run hb hq i (S.tT q i) le_rfl
  have hs : S.r 1 (q + i + 1) = S.r 1 (q + i) + S.tT q i := S.step 1 (q + i) (hq.add i)
  have e : S.r 0 (S.r 1 (q + i) + (S.tT q i : ℕ)) = S.R 2 (q + (i + 1 : ℕ)) := by
    push_cast; rw [← add_assoc, R, R, R, hs]
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

lemma R_tB (i : ℕ) : S.R 2 (q + i) = S.R 2 q + S.tB q i := by
  induction i with
  | zero => simp [tB]
  | succ i ih => rw [(tile_end hb hq i).1, ih, tB_succ]; push_cast; ring

/-- The height inside tile `i`. -/
lemma tH_tile (i j o : ℕ) (hj : j < S.tT q i) (ho : o ≤ S.tC q i) :
    S.tH q (S.tB q i + j * S.tC q i + o) = S.tH q (S.tB q i) +
      sg (S.tS q i) * (if j.bodd then (S.tC q i : ℤ) - o else o) := by
  have hI := r_in one_pos (by omega) 1 (hq.add i)
  have hs : S.r 1 (q + i + 1) = S.r 1 (q + i) + S.tT q i := S.step 1 (q + i) (hq.add i)
  have inner : ∀ j < S.tT q i, ∀ o ≤ S.tC q i, S.tH q (S.tB q i + j * S.tC q i + o) =
      S.tH q (S.tB q i + j * S.tC q i) + o * sg (S.tS q i ^^ j.bodd) := by
    intro j hj o ho
    obtain ⟨h1, h2⟩ := tile_run hb hq i j hj.le
    have e : S.x 1 (S.r 1 (q + i) + j) = S.tY q i :=
      S.same 1 (q + i) (hq.add i) _ (by omega) (by rw [hs]; omega)
    have h3 := S.step 0 _ (hI.add j)
    rw [zero_add, e] at h3
    rw [tH, bal_add, ← tH]
    congr 1
    have : S.R 2 q + ((S.tB q i + j * S.tC q i : ℕ) : ℤ) = S.r 0 (S.r 1 (q + i) + j) := by
      rw [h1, R_tB hb hq]; push_cast; ring
    rw [this, bal_const (c := S.tS q i ^^ j.bodd)]
    intro o' ho'
    rw [← h2]
    exact S.same 0 _ (hI.add j) _ (by omega) (by rw [h3]; unfold tC at ho; omega)
  have starts : ∀ j < S.tT q i, S.tH q (S.tB q i + j * S.tC q i) = S.tH q (S.tB q i) +
      sg (S.tS q i) * (if j.bodd then (S.tC q i : ℤ) else 0) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := inner j (by omega) _ le_rfl
      rw [show S.tB q i + (j + 1) * S.tC q i = S.tB q i + j * S.tC q i + S.tC q i by ring, this,
        ih (by omega), sg_xor, Nat.bodd_succ]
      cases j.bodd <;> simp [sg]
  rw [inner j hj o ho, starts j hj, sg_xor]
  cases j.bodd <;> cases S.tS q i <;> simp [sg] <;> ring

variable (he : b.bodd = false)

lemma tH_unit (i : ℕ) (h : S.x 2 (q + i) = false) :
    S.tH q (S.tB q (i + 1)) = S.tH q (S.tB q i) + sg (S.tS q i) * S.tC q i := by
  have hT : S.tT q i = 1 := by simp [tT, h, len]
  have := tH_tile hb hq i 0 (S.tC q i) (by omega) le_rfl
  rw [tB_succ, hT]; simpa using this

lemma tS_unit (i : ℕ) (h : S.x 2 (q + i) = false) : S.tS q (i + 1) = !S.tS q i := by
  rw [(tile_end hb hq i).2, tT, h]; simp [len]

include he

lemma tS_big (i : ℕ) (h : S.x 2 (q + i) = true) : S.tS q (i + 1) = S.tS q i := by
  rw [(tile_end hb hq i).2, tT, h]; simp [len, he]

lemma tH_big (i : ℕ) (h : S.x 2 (q + i) = true) :
    S.tH q (S.tB q (i + 1)) = S.tH q (S.tB q i) := by
  have hT : S.tT q i = b := by simp [tT, h, len]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  have := tH_tile hb hq i (2 + d - 1) (S.tC q i) (by omega) le_rfl
  have h1 : (2 + d - 1).bodd = true := by
    rw [show 2 + d = (2 + d - 1) + 1 by omega, Nat.bodd_succ] at he; simpa using he
  rw [h1] at this
  rw [tB_succ, hT, show S.tB q i + (2 + d) * S.tC q i =
    S.tB q i + (2 + d - 1) * S.tC q i + S.tC q i by
      rw [add_assoc, ← Nat.succ_mul]; congr 2; omega]
  simpa using this

omit he hb hq

/-- A return to the same bottom height bounds the wait at `p`. -/
lemma wait_of {o n c : ℕ} (h1 : o < n) (h2 : S.tH q n = S.tH q o) (h3 : n ≤ o + c) :
    min (wait (S.x 0) (S.R 2 q + o)) (S.far 2 q (S.R 2 q + o)) ≤ c := by
  refine min_le_of_left_le ((wait_le (m := n - o) (by omega) ?_).trans (by exact_mod_cast (by omega)))
  have := bal_add (S.x 0) (S.R 2 q) o (n - o)
  rw [show o + (n - o) = n by omega] at this
  unfold tH at h2; omega

include hb hq
/-- A balanced top prefix bounds the second distance. -/
lemma far_of {o m c : ℕ} (h1 : 0 < m) (h2 : bal (S.x 2) q m = 0) (h3 : S.tB q m ≤ o + c) :
    min (wait (S.x 0) (S.R 2 q + o)) (S.far 2 q (S.R 2 q + o)) ≤ c := by
  refine min_le_of_right_le ?_
  have hw := wait_le h1 h2
  rcases wait_spec (S.x 2) q with e | ⟨m', e, -, -, -⟩
  · rw [e] at hw; simp at hw
  · rw [e] at hw
    have hm : m' ≤ m := by exact_mod_cast hw
    rw [far_eq e]
    have := R_le one_pos (by omega) 2 (hq.add m') (show q + m' ≤ q + m by omega)
    rw [R_tB hb hq m] at this
    exact_mod_cast (show (S.R 2 (q + m') - (S.R 2 q + o)).toNat ≤ c by omega)

/-! ### Lengths of groups of tiles -/

omit hb in
lemma tC_sum (i : ℕ) : S.tC q i + S.tC q (i + 1) = b + 1 := by
  rw [tC, tC, tY_succ hq]; cases S.tY q i <;> simp [len]; omega

omit hb in
lemma tC_two (i : ℕ) : S.tC q (i + 2) = S.tC q i := by
  have h1 := tC_sum hq i
  have h2 := tC_sum hq (i + 1)
  rw [show i + 1 + 1 = i + 2 by ring] at h2; omega

omit hb in
lemma tC_even (i n : ℕ) : S.tC q (i + 2 * n) = S.tC q i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show i + 2 * (n + 1) = i + 2 * n + 2 by ring, tC_two hq, ih]

omit hb in
/-- `n` equal top letters in a row. -/
lemma tB_group {i n T : ℕ} (h : ∀ j < n, S.tT q (i + j) = T) :
    S.tB q (i + n) = S.tB q i + T * (n / 2 * (b + 1) + n % 2 * S.tC q i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, tB_succ, ih fun j hj => h j (by omega), h n (by omega)]
    rcases Nat.even_or_odd' n with ⟨e, rfl | rfl⟩
    · rw [tC_even hq, show 2 * e / 2 = e by omega, show 2 * e % 2 = 0 by omega,
        show (2 * e + 1) / 2 = e by omega, show (2 * e + 1) % 2 = 1 by omega]; ring
    · have h1 := tC_sum hq i
      have h2 := tC_even hq (i + 1) e
      rw [show i + (2 * e + 1) = i + 1 + 2 * e by ring, h2, show (2 * e + 1) / 2 = e by omega,
        show (2 * e + 1) % 2 = 1 by omega, show (2 * e + 1 + 1) / 2 = e + 1 by omega,
        show (2 * e + 1 + 1) % 2 = 0 by omega]
      rw [show S.tC q (i + 1) = b + 1 - S.tC q i by omega]
      have : S.tC q i ≤ b + 1 := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le this
      rw [hd, Nat.add_sub_cancel_left]; ring

omit hb in
/-- `n` pairs `b1` of top letters in a row. -/
lemma tB_pairs {i n : ℕ} (h : ∀ j < n, S.x 2 (q + (i + 2 * j : ℕ)) = true ∧
    S.x 2 (q + (i + 2 * j + 1 : ℕ)) = false) :
    S.tB q (i + 2 * n) = S.tB q i + n * (b * S.tC q i + S.tC q (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := h n (by omega)
    rw [show i + 2 * (n + 1) = i + 2 * n + 1 + 1 by ring, tB_succ, tB_succ,
      ih fun j hj => h j (by omega), tT, tT, h1, h2, tC_even hq,
      show i + 2 * n + 1 = i + 1 + 2 * n by ring, tC_even hq]
    simp only [len, ite_true, Bool.false_eq_true, ite_false]; ring

/-- A single top letter 1 has a single bottom run; heights along `n` letters 1 in a row. -/
lemma tH_units {i n : ℕ} (h : ∀ j < n, S.x 2 (q + (i + j : ℕ)) = false) :
    S.tS q (i + n) = (S.tS q i ^^ n.bodd) ∧
    S.tH q (S.tB q (i + n)) = S.tH q (S.tB q i) + sg (S.tS q i) *
      ((n / 2 : ℕ) * ((S.tC q i : ℤ) - S.tC q (i + 1)) + (n % 2 : ℕ) * S.tC q i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by omega)
    have h3 := h n (by omega)
    refine ⟨by rw [← add_assoc, tS_unit hb hq _ h3, h1]; simp, ?_⟩
    rw [← add_assoc, tH_unit hb hq _ h3, h2, h1]
    rcases Nat.even_or_odd' n with ⟨e, rfl | rfl⟩
    · rw [tC_even hq, show 2 * e / 2 = e by omega, show 2 * e % 2 = 0 by omega,
        show (2 * e + 1) / 2 = e by omega, show (2 * e + 1) % 2 = 1 by omega]
      simp; ring
    · rw [show i + (2 * e + 1) = i + 1 + 2 * e by ring, tC_even hq,
        show (2 * e + 1) / 2 = e by omega,
        show (2 * e + 1) % 2 = 1 by omega, show (2 * e + 1 + 1) / 2 = e + 1 by omega,
        show (2 * e + 1 + 1) % 2 = 0 by omega]
      cases S.tS q i <;> simp [sg] <;> ring

omit hb hq

/-- A run of row `k` whose left end is seen and which has two letters is complete. -/
lemma run_full (hb : 2 ≤ b) (k : ℕ) {i : ℤ} (hi : S.In i) (h1 : S.x k i ≠ S.x k (i + 1))
    (h2 : S.x k (i + 2) = S.x k (i + 1)) :
    (∀ j < b, S.x k (i + 1 + (j : ℕ)) = S.x k (i + 1)) ∧
      S.x k (i + 1 + (b : ℕ)) = !S.x k (i + 1) := by
  obtain ⟨v, hv, h3, h4⟩ := parent one_pos (by omega) k hi
  have e : S.r k (v + 1) = i + 1 := by
    by_contra hc
    exact h1 ((S.same k v hv i h3 h4).trans (S.same k v hv (i + 1) (by omega) (by omega)).symm)
  have h5 := S.step k (v + 1) hv.succ
  have h6 := S.alt k (v + 1) hv.succ
  have h7 : S.x (k + 1) (v + 1) = true := by
    by_contra hc
    rw [show S.x (k + 1) (v + 1) = false by simpa using hc, e] at h5
    simp only [len, Bool.false_eq_true, ite_false] at h5
    rw [h5, e, show i + 1 + ((1 : ℕ) : ℤ) = i + 2 by push_cast; ring, h2] at h6
    simp at h6
  rw [h7, e] at h5; simp only [len, ite_true] at h5
  refine ⟨fun j hj => ?_, by rw [← h5, h6, e]⟩
  have := S.same k (v + 1) hv.succ (i + 1 + (j : ℕ)) (by omega) (by omega)
  rwa [e] at this

/-- The top word after two letters 1. -/
lemma ones_cases (hb : 2 ≤ b) (he : b.bodd = false) (hq : S.In q) (h0 : S.x 2 q = false)
    (h1 : S.x 2 (q + 1) = false) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ b ∧ (∀ i < m, S.x 2 (q + (i : ℕ)) = false) ∧
      ((∀ i < b, S.x 2 (q + (m + i : ℕ)) = true) ∨
       (S.x 2 (q + (m : ℕ)) = true ∧ ∀ i < b, S.x 2 (q + (m + 1 + i : ℕ)) = false) ∨
       ((∀ i < b, S.x 2 (q + (m + i : ℕ)) = !i.bodd) ∧
          ∀ i < b, S.x 2 (q + (m + b + i : ℕ)) = true)) := by
  obtain ⟨u, hu, h3, h4⟩ := parent one_pos (by omega) 2 hq
  have a0 := S.same 2 u hu q h3 h4
  have s0 := S.step 2 u hu
  have n1 : q + 1 < S.r 2 (u + 1) := by
    by_contra hc
    have := S.alt 2 u hu
    rw [show S.r 2 (u + 1) = q + 1 by omega, h1, ← a0, h0] at this; simp at this
  have x0 : S.x 3 u = true := by
    by_contra hc
    rw [show S.x (2 + 1) u = false by simpa using hc] at s0
    simp only [len, Bool.false_eq_true, ite_false] at s0; omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, S.r 2 (u + 1) = q + m := ⟨(S.r 2 (u + 1) - q).toNat, by omega⟩
  have l0 := len1 hb (S.x (2 + 1) u)
  have a1 : S.x 2 (q + m) = true := by rw [← hm, S.alt 2 u hu, ← a0, h0]; rfl
  refine ⟨m, by omega, by omega, fun i hi => ?_, ?_⟩
  · rw [S.same 2 u hu (q + (i : ℕ)) (by omega) (by omega), ← a0, h0]
  have s1 := S.step 2 (u + 1) hu.succ
  have b1 := S.alt 2 (u + 1) hu.succ
  rw [hm, a1] at b1
  cases x1 : S.x (2 + 1) (u + 1)
  swap
  · left; intro i hi
    rw [x1, hm] at s1; simp only [len, ite_true] at s1
    rw [S.same 2 (u + 1) hu.succ (q + (m + i : ℕ)) (by push_cast; omega) (by push_cast; omega),
      hm, a1]
  right
  rw [x1, hm] at s1; simp only [len, Bool.false_eq_true, ite_false] at s1
  have s2 := S.step 2 (u + 1 + 1) hu.succ.succ
  cases x2 : S.x (2 + 1) (u + 1 + 1)
  swap
  · left; refine ⟨a1, fun i hi => ?_⟩
    rw [x2, s1] at s2; simp only [len, ite_true] at s2
    rw [S.same 2 (u + 1 + 1) hu.succ.succ (q + (m + 1 + i : ℕ)) (by push_cast; omega)
      (by push_cast; omega), b1]; rfl
  right
  obtain ⟨f1, f2⟩ := run_full (S := S) hb 3 hu (by rw [x0]; change true ≠ S.x (2 + 1) (u + 1); simp [x1])
    (by rw [show u + 2 = u + 1 + 1 by ring]; exact x2.trans x1.symm)
  have g : ∀ j ≤ b, S.r 2 (u + 1 + (j : ℕ)) = q + (m + j : ℕ) ∧
      S.x 2 (S.r 2 (u + 1 + (j : ℕ))) = !j.bodd := by
    intro j; induction j with
    | zero => intro _; simp [hm, a1]
    | succ j ih =>
      intro hj
      obtain ⟨g1, g2⟩ := ih (by omega)
      have s3 := S.step 2 _ (hu.succ.add j)
      have s4 := S.alt 2 _ (hu.succ.add j)
      rw [show S.x (2 + 1) (u + 1 + (j : ℕ)) = false from (f1 j (by omega)).trans x1, g1] at s3
      push_cast; rw [← add_assoc, s4, g2, s3]
      refine ⟨by simp [len]; ring, by simp⟩
  refine ⟨fun i hi => by obtain ⟨g1, g2⟩ := g i hi.le; rwa [g1] at g2, fun i hi => ?_⟩
  obtain ⟨g1, g2⟩ := g b le_rfl
  have s3 := S.step 2 _ (hu.succ.add b)
  have f3 : S.x (2 + 1) (u + 1 + (b : ℕ)) = true := by
    have : S.x (2 + 1) (u + 1 + (b : ℕ)) = !S.x (2 + 1) (u + 1) := f2
    rw [this, x1]; rfl
  rw [f3] at s3; simp only [len, ite_true] at s3
  rw [S.same 2 _ (hu.succ.add b) (q + (m + b + i : ℕ)) (by rw [g1]; push_cast; omega)
    (by rw [s3, g1]; push_cast; omega), g2, he]; rfl

end Row

/-- The word `1^b (b1)^{b/2} b^b` at the cut `q`. -/
def Extreme (b : ℕ) (t : ℤ → Bool) (q : ℤ) : Prop :=
  (∀ i < b, t (q + (i : ℕ)) = false) ∧ (∀ i < b, t (q + (b + i : ℕ)) = !i.bodd) ∧
    ∀ i < b, t (q + (2 * b + i : ℕ)) = true

lemma W_le {e n c : ℕ} (hn : n ≤ 2 * e) (hc : c ≤ 2 * e) :
    n / 2 * (2 * e + 1) + n % 2 * c ≤ e * (2 * e + 1) ∧
      (n < 2 * e → n / 2 * (2 * e + 1) + n % 2 * c < e * (2 * e + 1)) := by
  rcases Nat.even_or_odd' n with ⟨f, rfl | rfl⟩
  · rw [show 2 * f / 2 = f by omega, show 2 * f % 2 = 0 by omega]
    exact ⟨by nlinarith, fun h => by nlinarith⟩
  · rw [show (2 * f + 1) / 2 = f by omega, show (2 * f + 1) % 2 = 1 by omega]
    have : f + 1 ≤ e := by omega
    exact ⟨by nlinarith, fun h => by nlinarith⟩

set_option maxHeartbeats 1000000 in
open Row in
/-- The upper bound with the only possible case of equality. -/
theorem even_main {e : ℕ} (he2 : 2 ≤ e) (S : Row 1 (2 * e)) {q : ℤ} (hq : S.In q) {o : ℕ}
    (ho : o < S.tB q 1) :
    (Extreme (2 * e) (S.x 2) q ∧ S.tY q 0 = true ∧ o = 0) ∨
      min (wait (S.x 0) (S.R 2 q + o)) (S.far 2 q (S.R 2 q + o)) ≤
        (((2 * e) ^ 3 + (2 * e) ^ 2 + 2 * e - 1 : ℕ) : ℕ∞) := by
  have hb : 2 ≤ 2 * e := by omega
  have he : (2 * e).bodd = false := by simp
  have hC : ∀ i, 1 ≤ S.tC q i ∧ S.tC q i ≤ 2 * e := fun i => len1 hb _
  have hT : ∀ {i} {y : Bool}, S.x 2 (q + (i : ℕ)) = y → S.tT q i = len 1 (2 * e) y :=
    fun h => by rw [tT, h]
  have hD : (2 * e) ^ 3 + (2 * e) ^ 2 + 2 * e - 1 = 8 * (e * e * e) + 4 * (e * e) + 2 * e - 1 := by
    congr 1; ring
  have m1 : 2 * (e * e) ≤ e * e * e := by nlinarith [Nat.mul_le_mul_right (e * e) he2]
  have m2 : 2 * e ≤ e * e := Nat.mul_le_mul_right e he2
  rw [hD]
  have c0 := hC 0
  have c1 := hC 1
  have p0 : S.x 2 (q + (0 : ℕ)) = S.x 2 q := by simp
  have p1 : S.x 2 (q + (1 : ℕ)) = S.x 2 (q + 1) := by simp
  have B1 : S.tB q 1 = S.tT q 0 * S.tC q 0 := by rw [tB_succ, tB_zero, zero_add]
  have B2 : S.tB q 2 = S.tB q 1 + S.tT q 1 * S.tC q 1 := tB_succ _ _ _
  have csum := tC_sum hq 0
  have q1 : S.tC q 0 * e ≤ 2 * (e * e) := by nlinarith
  have q2 : S.tC q 1 * e ≤ 2 * (e * e) := by nlinarith
  have r1 : 2 * e * S.tC q 0 = 2 * (S.tC q 0 * e) := by ring
  have r2 : 2 * e * S.tC q 1 = 2 * (S.tC q 1 * e) := by ring
  by_cases h01 : S.x 2 q = S.x 2 (q + 1)
  swap
  · -- the first two letters balance
    right
    refine far_of hb hq (m := 2) two_pos ?_ ?_
    · rw [bal_succ, bal_succ, bal_zero]; push_cast
      rw [add_zero]; revert h01; cases S.x 2 q <;> cases S.x 2 (q + 1) <;> simp [sg]
    · rw [B2, B1, hT p0, hT p1]
      revert h01; cases S.x 2 q <;> cases S.x 2 (q + 1) <;> simp [len] <;> omega
  cases h0 : S.x 2 q
  swap
  · -- two letters b
    right
    have h1 : S.x 2 (q + 1) = true := h01 ▸ h0
    rw [hT p0, h0] at B1; rw [hT p1, h1] at B2; simp only [len, ite_true] at B1 B2
    set C := S.tC q 0
    set j := o / C
    set r := o % C
    have hj : j < S.tT q 0 := by
      rw [hT p0, h0]; simp only [len, ite_true]
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hr : r < C := Nat.mod_lt _ (by omega)
    have eo : o = S.tB q 0 + j * C + r := by
      rw [tB_zero, zero_add, mul_comm]; exact (Nat.div_add_mod o C).symm
    have t0 := tH_tile hb hq 0 j r hj hr.le
    obtain ⟨w, w1, w2⟩ : ∃ w : ℕ, w ≤ C ∧ (w : ℤ) = if j.bodd then (C : ℤ) - r else r := by
      cases j.bodd
      · exact ⟨r, hr.le, by simp⟩
      · exact ⟨C - r, by omega, by simp; omega⟩
    have c2 : S.tC q 2 = C := tC_two hq 0
    have t2 := tH_tile hb hq 2 0 w (by unfold tT; have := len1 hb (S.x 2 (q + (2 : ℕ))); omega)
      (by omega)
    have g1 := tH_big hb hq he 0 (p0.trans h0)
    have g2 := tH_big hb hq he 1 (p1.trans h1)
    have k1 := tS_big hb hq he 0 (p0.trans h0)
    have k2 := tS_big hb hq he 1 (p1.trans h1)
    simp only [zero_add, Nat.reduceAdd] at g1 g2 k1 k2
    refine wait_of (n := S.tB q 2 + w) (by omega) ?_ ?_
    · rw [← eo, ← w2] at t0
      simp only [zero_mul, add_zero, Nat.bodd_zero, Bool.false_eq_true, ite_false] at t2
      rw [t2, t0, g2, g1, k2, k1]
    · rw [B2, B1]; omega
  have h1 : S.x 2 (q + 1) = false := h01 ▸ h0
  rw [hT p0, h0] at B1; simp only [len, Bool.false_eq_true, ite_false, one_mul] at B1
  obtain ⟨m, m2', mb, ones, hc⟩ := ones_cases hb he hq h0 h1
  have G1 := tB_group hq (i := 0) (n := m) (T := 1) fun j hj => by
    rw [hT (y := false) (by rw [zero_add]; exact ones j hj)]; rfl
  rw [tB_zero, zero_add, zero_add, one_mul] at G1
  have W1 := W_le (c := S.tC q 0) mb c0.2
  have bal1 : bal (S.x 2) q m = -m := by rw [bal_const ones]; simp [sg]
  rcases hc with hc | ⟨hc, hd⟩ | ⟨hc, hd⟩
  · -- a long run of letters b
    right
    have G2 := tB_group hq (i := m) (n := m) (T := 2 * e) fun j hj => by
      rw [hT (y := true) (hc j (by omega))]; rfl
    have W2 := W_le (c := S.tC q m) mb (hC m).2
    refine far_of hb hq (m := m + m) (by omega) ?_ ?_
    · rw [bal_add, bal1, bal_const (c := true) fun i hi => by
        have := hc i (by omega); push_cast at this; rwa [← add_assoc] at this]
      simp [sg]
    · rw [G2, G1]
      have := Nat.mul_le_mul_left (2 * e) W2.1
      have : 2 * e * (e * (2 * e + 1)) = 4 * (e * e * e) + 2 * (e * e) := by ring
      have : e * (2 * e + 1) = 2 * (e * e) + e := by ring
      omega
  · -- a single letter b, then a long run of letters 1
    right
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    obtain ⟨u1, u2⟩ := tH_units hb hq (i := 0) (n := n + 1) fun j hj => by
      rw [zero_add]; exact ones j hj
    obtain ⟨v1, v2⟩ := tH_units hb hq (i := n + 1 + 1) (n := n) fun j hj => hd j (by omega)
    have g1 := tH_big hb hq he (n + 1) hc
    have k1 := tS_big hb hq he (n + 1) hc
    have G2 := tB_group hq (i := n + 1 + 1) (n := n + 1) (T := 1) fun j hj => by
      rw [hT (y := false) (hd j (by omega))]; rfl
    have W2 := W_le (c := S.tC q (n + 1 + 1)) mb (hC _).2
    have G3 : S.tB q (n + 1 + 1) = S.tB q (n + 1) + 2 * e * S.tC q (n + 1) := by
      rw [tB_succ, hT hc]; rfl
    have cc := (hC (n + 1)).2
    have cN : S.tC q (n + 1 + 1 + n) = S.tC q 0 := by
      rw [show n + 1 + 1 + n = 0 + 2 * (n + 1) by ring, tC_even hq]
    have xN : S.x 2 (q + (n + 1 + 1 + n : ℕ)) = false := hd n (by omega)
    have G4 : S.tB q (n + 1 + 1 + (n + 1)) = S.tB q (n + 1 + 1 + n) + S.tC q 0 := by
      rw [← add_assoc, tB_succ, hT xN, cN]; simp [len]
    have ho' : o ≤ S.tC q 0 := by omega
    have t0 := tH_tile hb hq 0 0 o (by rw [hT p0, h0]; simp [len]) ho'
    have t2 := tH_tile hb hq (n + 1 + 1 + n) 0 (S.tC q 0 - o) (by rw [hT xN]; simp [len])
      (by omega)
    simp only [zero_mul, add_zero, zero_add, Nat.bodd_zero, Bool.false_eq_true, ite_false, tB_zero]
      at t0 t2 u1 u2
    refine wait_of (n := S.tB q (n + 1 + 1 + n) + (S.tC q 0 - o)) (by
      have : S.tB q (n + 1) ≤ S.tB q (n + 1 + 1 + n) := Finset.sum_le_sum_of_subset
        (Finset.range_mono (by omega))
      have : S.tB q 1 ≤ S.tB q (n + 1) := Finset.sum_le_sum_of_subset
        (Finset.range_mono (by omega))
      omega) ?_ ?_
    · rw [t2, t0, v2, v1, g1, k1, u2, u1, Nat.cast_sub ho']
      have cA : S.tC q (n + 1 + 1 + 1) = S.tC q (n + 1) := tC_two hq (n + 1)
      rw [cA]
      rcases Nat.even_or_odd' n with ⟨f, rfl | rfl⟩
      · have cB : S.tC q (2 * f + 1) = S.tC q 1 := by
          rw [add_comm, tC_even hq]
        have cD : S.tC q (2 * f + 1 + 1) = S.tC q 0 := by
          rw [show 2 * f + 1 + 1 = 0 + 2 * (f + 1) by ring, tC_even hq]
        rw [cB, cD, show (2 * f + 1) / 2 = f by omega, show (2 * f + 1) % 2 = 1 by omega,
          show 2 * f / 2 = f by omega, show 2 * f % 2 = 0 by omega]
        cases S.tS q 0 <;> simp [sg] <;> ring
      · have cB : S.tC q (2 * f + 1 + 1) = S.tC q 0 := by
          rw [show 2 * f + 1 + 1 = 0 + 2 * (f + 1) by ring, tC_even hq]
        have cD : S.tC q (2 * f + 1 + 1 + 1) = S.tC q 1 := by
          rw [show 2 * f + 1 + 1 + 1 = 1 + 2 * (f + 1) by ring, tC_even hq]
        rw [cB, cD, show (2 * f + 1 + 1) / 2 = f + 1 by omega,
          show (2 * f + 1 + 1) % 2 = 0 by omega,
          show (2 * f + 1) / 2 = f by omega, show (2 * f + 1) % 2 = 1 by omega]
        cases S.tS q 0 <;> simp [sg] <;> ring
    · have := Nat.mul_le_mul_left (2 * e) cc
      have : 2 * e * (2 * e) = 4 * (e * e) := by ring
      have : e * (2 * e + 1) = 2 * (e * e) + e := by ring
      omega
  · -- the extreme word
    have P2 := tB_pairs hq (i := m) (n := e) fun j hj => by
      have h1 := hc (2 * j) (by omega)
      have h2 := hc (2 * j + 1) (by omega)
      rw [← add_assoc] at h2
      exact ⟨by rw [h1]; simp, by rw [h2]; simp⟩
    have G2 := tB_group hq (i := m + 2 * e) (n := m) (T := 2 * e) fun j hj => by
      rw [hT (y := true) (hd j (by omega))]; rfl
    rw [tC_even hq] at G2
    have W2 := W_le (c := S.tC q m) mb (hC m).2
    have cs := tC_sum hq m
    have total : S.tB q (m + 2 * e + m) = (m / 2 * (2 * e + 1) + m % 2 * S.tC q 0) +
        e * (2 * e * S.tC q m + S.tC q (m + 1)) +
        2 * e * (m / 2 * (2 * e + 1) + m % 2 * S.tC q m) := by rw [G2, P2, G1]
    have mid : 2 * e * S.tC q m + S.tC q (m + 1) ≤ 4 * (e * e) + 1 ∧
        (S.tC q m = 1 → 2 * e * S.tC q m + S.tC q (m + 1) = 4 * e) := by
      have : S.tC q m = 1 ∨ S.tC q m = 2 * e := by
        unfold tC; cases S.tY q m <;> simp [len]
      rcases this with h | h
      · rw [h] at cs ⊢; exact ⟨by omega, fun _ => by omega⟩
      · rw [h] at cs ⊢
        have : 2 * e * (2 * e) = 4 * (e * e) := by ring
        exact ⟨by omega, fun _ => by omega⟩
    have z1 := Nat.mul_le_mul_left (2 * e) W2.1
    have z2 := Nat.mul_le_mul_left e mid.1
    have z3 : 2 * e * (e * (2 * e + 1)) = 4 * (e * e * e) + 2 * (e * e) := by ring
    have z4 : e * (2 * e + 1) = 2 * (e * e) + e := by ring
    have z5 : e * (4 * (e * e) + 1) = 4 * (e * e * e) + e := by ring
    by_cases hx : m = 2 * e ∧ S.tY q 0 = true ∧ o = 0
    · left; obtain ⟨rfl, h5, h6⟩ := hx
      refine ⟨⟨ones, hc, fun i hi => ?_⟩, h5, h6⟩
      have := hd i hi
      rwa [show 2 * e + 2 * e + i = 2 * (2 * e) + i by ring] at this
    · right
      refine far_of hb hq (m := m + 2 * e + m) (by omega) ?_ ?_
      · have pairs : ∀ n ≤ e, bal (S.x 2) (q + m) (2 * n) = 0 := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            intro hn
            have h1 := hc (2 * n) (by omega)
            have h2 := hc (2 * n + 1) (by omega)
            push_cast at h1 h2; rw [← add_assoc] at h1 h2
            rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, bal_succ, bal_succ, ih (by omega)]
            push_cast; rw [h1, h2]; simp [sg]
        rw [bal_add, bal_add, bal1, pairs e le_rfl, bal_const (c := true) fun i hi => by
          have := hd i (by omega); push_cast at this ⊢; rwa [← add_assoc] at this]
        simp [sg]
      · rw [total]
        by_cases hm : m < 2 * e
        · have := W1.2 hm; omega
        · obtain rfl : m = 2 * e := by omega
          by_cases h5 : S.tY q 0 = true
          · have : o ≠ 0 := fun h => hx ⟨rfl, h5, h⟩
            omega
          · have h6 : S.tC q (2 * e) = 1 := by
              have := tC_even hq 0 e
              rw [zero_add] at this; rw [this, tC, show S.tY q 0 = false by simpa using h5]; rfl
            have := mid.2 h6
            rw [this]
            have : e * (4 * e) = 4 * (e * e) := by ring
            omega

/-- Every position lies in a run of a tile. -/
lemma Row.position {b : ℕ} {S : Row 1 b} {q : ℤ} (hb : 2 ≤ b) {n N : ℕ} (h : n < S.tB q N) :
    ∃ i < N, ∃ j < S.tT q i, ∃ o < S.tC q i, n = S.tB q i + j * S.tC q i + o := by
  induction N with
  | zero => simp [Row.tB_zero] at h
  | succ N ih =>
    by_cases hn : n < S.tB q N
    · obtain ⟨i, hi, r⟩ := ih hn; exact ⟨i, by omega, r⟩
    · rw [Row.tB_succ] at h
      have hC : 0 < S.tC q N := (Row.len1 hb _).1
      refine ⟨N, by omega, (n - S.tB q N) / S.tC q N, ?_, (n - S.tB q N) % S.tC q N,
        Nat.mod_lt _ hC, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      · have := Nat.div_add_mod (n - S.tB q N) (S.tC q N)
        rw [mul_comm] at this; omega

section
variable {e : ℕ} (he2 : 2 ≤ e) (S : Row 1 (2 * e)) {q : ℤ} (hq : S.In q)
  (hx : Extreme (2 * e) (S.x 2) q)
include hx

/-- The first return at the top is after the whole word. -/
lemma extreme_wait (he2 : 2 ≤ e) : wait (S.x 2) q = (6 * e : ℕ) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have a1 : ∀ n ≤ 2 * e, bal (S.x 2) q n = -n := fun n hn => by
    rw [bal_const (c := false) fun i hi => h1 i (by omega)]; simp [sg]
  have a2 : ∀ n ≤ 2 * e, bal (S.x 2) q (2 * e + n) = -(2 * e : ℕ) + (n % 2 : ℕ) := by
    intro n; induction n with
    | zero => intro _; rw [add_zero, a1 _ le_rfl]; simp
    | succ n ih =>
      intro hn
      rw [← add_assoc, bal_succ, ih (by omega), h2 n (by omega)]
      rcases Nat.even_or_odd' n with ⟨f, rfl | rfl⟩
      · rw [show 2 * f % 2 = 0 by omega, show (2 * f + 1) % 2 = 1 by omega]; simp [sg]
      · rw [show (2 * f + 1) % 2 = 1 by omega, show (2 * f + 1 + 1) % 2 = 0 by omega]; simp [sg]
  have a3 : ∀ n ≤ 2 * e, bal (S.x 2) q (2 * (2 * e) + n) = -(2 * e : ℕ) + n := by
    intro n; induction n with
    | zero =>
      intro _; have := a2 (2 * e) le_rfl
      rw [add_zero, two_mul (2 * e), this]; simp
    | succ n ih =>
      intro hn
      rw [← add_assoc, bal_succ, ih (by omega), h3 n (by omega)]; push_cast; simp [sg]; ring
  refine wait_eq (by omega) ?_ fun n h0 hn => ?_
  · have := a3 (2 * e) le_rfl
    rw [show 6 * e = 2 * (2 * e) + 2 * e by ring, this]; simp
  · rcases Nat.lt_or_ge n (2 * e + 1) with h | h
    · rw [a1 n (by omega)]; omega
    rcases Nat.lt_or_ge n (4 * e + 1) with h' | h'
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * e ≤ n by omega)
      rw [a2 d (by omega)]; omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * (2 * e) ≤ n by omega)
      rw [a3 d (by omega)]; omega

include he2 hq

open Row in
/-- The heights in the extreme case. -/
lemma extreme_low (hy : S.tY q 0 = true) :
    S.tB q (6 * e) = (2 * e) ^ 3 + (2 * e) ^ 2 + 2 * e ∧
      ∀ n, 0 < n → n < S.tB q (6 * e) → 0 < sg (S.tS q 0) * S.tH q n := by
  have hb : 2 ≤ 2 * e := by omega
  have he : (2 * e).bodd = false := by simp
  obtain ⟨h1, h2, h3⟩ := hx
  have c0 : S.tC q 0 = 2 * e := by rw [tC, hy]; rfl
  have c1 : S.tC q 1 = 1 := by have := tC_sum hq 0; rw [c0, zero_add] at this; omega
  have cE : ∀ n, S.tC q (2 * n) = 2 * e := fun n => by
    have := tC_even hq 0 n; rwa [zero_add, c0] at this
  have cO : ∀ n, S.tC q (2 * n + 1) = 1 := fun n => by
    have := tC_even hq 1 n; rwa [add_comm, c1] at this
  have G1 := tB_group hq (i := 0) (n := 2 * e) (T := 1) fun j hj => by
    rw [zero_add, tT, h1 j hj]; rfl
  have P2 := tB_pairs hq (i := 2 * e) (n := e) fun j hj => by
    have a := h2 (2 * j) (by omega)
    have b := h2 (2 * j + 1) (by omega)
    rw [← add_assoc] at b
    exact ⟨by rw [a]; simp, by rw [b]; simp⟩
  have G2 := tB_group hq (i := 2 * e + 2 * e) (n := 2 * e) (T := 2 * e) fun j hj => by
    have := h3 j hj
    rw [two_mul (2 * e)] at this; rw [tT, this]; rfl
  have f1 : 2 * e / 2 = e := by omega
  have f2 : 2 * e % 2 = 0 := by omega
  rw [zero_add, tB_zero, f1, f2] at G1
  rw [G1, cE, cO] at P2
  rw [P2, f1, f2] at G2
  refine ⟨by rw [show 6 * e = 2 * e + 2 * e + 2 * e by ring, G2]; ring, ?_⟩
  have U : ∀ i ≤ 2 * e, S.tS q i = (S.tS q 0 ^^ i.bodd) ∧ sg (S.tS q 0) * S.tH q (S.tB q i) =
      (i / 2 : ℕ) * (2 * e - 1 : ℤ) + (i % 2 : ℕ) * (2 * e) := by
    intro i hi
    obtain ⟨u1, u2⟩ := tH_units hb hq (i := 0) (n := i) fun j hj => by
      rw [zero_add]; exact h1 j (by omega)
    rw [zero_add] at u1 u2
    refine ⟨u1, ?_⟩
    rw [u2, tB_zero, c0, zero_add, c1, tH, bal_zero, zero_add, ← mul_assoc, sg_mul_self]
    push_cast; ring
  have L0 := (U (2 * e) le_rfl).2
  rw [f1, f2] at L0
  have V : ∀ j ≤ e, S.tS q (2 * e + 2 * j) = (S.tS q 0 ^^ j.bodd) ∧
      sg (S.tS q 0) * S.tH q (S.tB q (2 * e + 2 * j)) = e * (2 * e - 1 : ℤ) + (j % 2 : ℕ) ∧
      (j < e → sg (S.tS q 0) * S.tH q (S.tB q (2 * e + 2 * j + 1)) =
        e * (2 * e - 1 : ℤ) + (j % 2 : ℕ)) := by
    have big : ∀ j < e, S.x 2 (q + (2 * e + 2 * j : ℕ)) = true := fun j hj => by
      rw [h2 (2 * j) (by omega)]; simp
    have small : ∀ j < e, S.x 2 (q + (2 * e + 2 * j + 1 : ℕ)) = false := fun j hj => by
      have := h2 (2 * j + 1) (by omega); rw [← add_assoc] at this; rw [this]; simp
    intro j; induction j with
    | zero =>
      intro _
      have a := (U (2 * e) le_rfl).1
      have b := L0
      refine ⟨by simpa using a, by simpa using b, fun h => ?_⟩
      rw [tH_big hb hq he _ (big 0 h)]; simpa using b
    | succ j ih =>
      intro hj
      obtain ⟨v1, v2, v3⟩ := ih (by omega)
      have s1 := tS_big hb hq he _ (big j (by omega))
      have s2 := tS_unit hb hq _ (small j (by omega))
      have t2 := tH_unit hb hq _ (small j (by omega))
      rw [show 2 * e + 2 * j + 1 = 2 * (e + j) + 1 by ring, cO] at t2
      rw [show 2 * (e + j) + 1 = 2 * e + 2 * j + 1 by ring, s1, v1] at t2
      have key : sg (S.tS q 0) * S.tH q (S.tB q (2 * e + 2 * j + 1 + 1)) =
          e * (2 * e - 1 : ℤ) + ((j + 1) % 2 : ℕ) := by
        rw [t2, mul_add, v3 (by omega), sg_xor]
        rcases Nat.even_or_odd' j with ⟨f, rfl | rfl⟩
        · rw [show 2 * f % 2 = 0 by omega, show (2 * f + 1) % 2 = 1 by omega]
          cases S.tS q 0 <;> simp [sg]
        · rw [show (2 * f + 1) % 2 = 1 by omega, show (2 * f + 1 + 1) % 2 = 0 by omega]
          cases S.tS q 0 <;> simp [sg]
      rw [show 2 * e + 2 * (j + 1) = 2 * e + 2 * j + 1 + 1 by ring]
      refine ⟨by rw [s2, s1, v1]; simp, key, fun h => ?_⟩
      have := tH_big hb hq he _ (big (j + 1) h)
      rw [show 2 * e + 2 * (j + 1) = 2 * e + 2 * j + 1 + 1 by ring] at this
      rw [this, key]
  have X : ∀ j ≤ 2 * e, e * (2 * e - 1 : ℤ) ≤
      sg (S.tS q 0) * S.tH q (S.tB q (2 * (2 * e) + j)) := by
    intro j; induction j with
    | zero =>
      intro _; have := (V e le_rfl).2.1
      rw [← two_mul] at this; rw [add_zero, this]; omega
    | succ j ih => intro hj; rw [← add_assoc, tH_big hb hq he _ (h3 j (by omega))]; exact ih (by omega)
  have low : ∀ i, 2 * e ≤ i → i < 6 * e →
      e * (2 * e - 1 : ℤ) ≤ sg (S.tS q 0) * S.tH q (S.tB q i) := by
    intro i hi1 hi2
    rcases Nat.lt_or_ge i (4 * e) with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi1
      rcases Nat.even_or_odd' d with ⟨f, rfl | rfl⟩
      · rw [(V f (by omega)).2.1]; omega
      · rw [← add_assoc, (V f (by omega)).2.2 (by omega)]; omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * (2 * e) ≤ i by omega)
      exact X d (by omega)
  intro n h0 hn
  obtain ⟨i, hi, j, hj, o, ho, rfl⟩ := position hb hn
  have ht := tH_tile hb hq i j o hj ho.le
  rw [ht, mul_add]
  rcases Nat.lt_or_ge i (2 * e) with h | h
  · have hT : S.tT q i = 1 := by rw [tT, h1 i h]; rfl
    obtain rfl : j = 0 := by omega
    obtain ⟨u1, u2⟩ := U i h.le
    rw [u2, u1, sg_xor]
    rcases Nat.even_or_odd' i with ⟨f, rfl | rfl⟩
    · rw [show 2 * f / 2 = f by omega, show 2 * f % 2 = 0 by omega]
      have e1 : sg (S.tS q 0) * (-(sg (S.tS q 0) * sg (2 * f).bodd) *
          (if (0 : ℕ).bodd then (S.tC q (2 * f) : ℤ) - o else o)) = o := by
        cases S.tS q 0 <;> simp [sg]
      rw [e1]
      rcases Nat.eq_zero_or_pos f with rfl | hf
      · simp [tB_zero] at h0 ⊢; omega
      · have : (1 : ℤ) * (2 * e - 1) ≤ (f : ℤ) * (2 * e - 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        push_cast; omega
    · rw [cO] at ho ⊢
      obtain rfl : o = 0 := by omega
      rw [show (2 * f + 1) / 2 = f by omega, show (2 * f + 1) % 2 = 1 by omega]
      have : (0 : ℤ) ≤ (f : ℤ) * (2 * e - 1) := mul_nonneg (by omega) (by omega)
      simp; omega
  · have a := low i h hi
    have cc : S.tC q i ≤ 2 * e := (len1 hb _).2
    have hL : (4 * e : ℤ) ≤ 2 * e * e := by nlinarith
    have hL' : (e * (2 * e - 1) : ℤ) = 2 * e * e - e := by ring
    have : -(2 * e : ℤ) ≤ sg (S.tS q 0) * (sg (S.tS q i) *
        (if j.bodd then (S.tC q i : ℤ) - o else o)) := by
      cases S.tS q 0 <;> cases S.tS q i <;> cases j.bodd <;> simp [sg] <;> omega
    omega

open Row in
/-- In the extreme case the bound is reached: `d(p) ≥ e_2(p) = b³ + b² + b`. -/
lemma extreme_value (hy : S.tY q 0 = true) :
    min (wait (S.x 0) (S.R 2 q)) (S.far 2 q (S.R 2 q)) =
      (((2 * e) ^ 3 + (2 * e) ^ 2 + 2 * e : ℕ) : ℕ∞) := by
  obtain ⟨h1, h2⟩ := extreme_low he2 S hq hx hy
  have hf : S.far 2 q (S.R 2 q) = (((2 * e) ^ 3 + (2 * e) ^ 2 + 2 * e : ℕ) : ℕ∞) := by
    rw [far_eq (extreme_wait S hx he2), R_tB (by omega) hq, ← h1]; congr 1; omega
  rw [hf, min_eq_right]
  refine le_wait fun m hm h0 => ?_
  by_contra hc
  have := h2 m hm (by rw [h1]; exact_mod_cast not_le.mp hc)
  rw [tH, h0] at this; simp at this

end

/-- An ancestor two levels up, in terms of tiles. -/
lemma anc_offset {b : ℕ} (hb : 2 ≤ b) {S : Row 1 b} {p q : ℤ} (h : S.Anc 2 q p) :
    ∃ o : ℕ, o < S.tB q 1 ∧ p = S.R 2 q + o := by
  obtain ⟨hq, h1, h2⟩ := h
  have := Row.R_tB hb hq 1
  exact ⟨(p - S.R 2 q).toNat, by push_cast at this; omega, by omega⟩

/-- **Even letters, upper bound.** For even `b ≥ 4`, `min(d(p), e_2(p)) ≤ b³ + b² + b`. -/
theorem even_bound {b : ℕ} (hb : 4 ≤ b) (he : Even b) (S : Row 1 b) {p q : ℤ} (h : S.Anc 2 q p) :
    min (wait (S.x 0) p) (S.far 2 q p) ≤ (b ^ 3 + b ^ 2 + b : ℕ) := by
  obtain ⟨e, rfl⟩ := even_iff_exists_two_mul.mp he
  obtain ⟨o, ho, rfl⟩ := anc_offset (by omega) h
  rcases even_main (by omega) S h.1 ho with ⟨h1, h2, rfl⟩ | h1
  · have := extreme_value (by omega) S h.1 h1 h2
    simpa using this.le
  · exact h1.trans (by exact_mod_cast Nat.sub_le _ _)

/-- **Even letters, equality.** Equality holds exactly when the word at the second ancestor begins
with `1^b (b1)^{b/2} b^b`, the first expansion starts with `b`, and `p` is the left end of the
image of the first letter. -/
theorem even_eq {b : ℕ} (hb : 4 ≤ b) (he : Even b) (S : Row 1 b) {p q : ℤ} (h : S.Anc 2 q p) :
    min (wait (S.x 0) p) (S.far 2 q p) = (b ^ 3 + b ^ 2 + b : ℕ) ↔
      Extreme b (S.x 2) q ∧ S.x 1 (S.r 1 q) = true ∧ p = S.R 2 q := by
  obtain ⟨e, rfl⟩ := even_iff_exists_two_mul.mp he
  obtain ⟨o, ho, rfl⟩ := anc_offset (by omega) h
  have ey : S.tY q 0 = S.x 1 (S.r 1 q) := by simp [Row.tY]
  constructor
  · intro heq
    rcases even_main (by omega) S h.1 ho with ⟨h1, h2, rfl⟩ | h1
    · exact ⟨h1, ey ▸ h2, by simp⟩
    · rw [heq] at h1
      have : (2 * e) ^ 3 + (2 * e) ^ 2 + 2 * e ≤ (2 * e) ^ 3 + (2 * e) ^ 2 + 2 * e - 1 := by
        exact_mod_cast h1
      omega
  · rintro ⟨h1, h2, h3⟩
    rw [h3]; exact extreme_value (by omega) S h.1 h1 (ey ▸ h2)

/-- The extreme word occurs in `K_b` at `q = b² − b + 1`. -/
lemma kb_extreme {b : ℕ} (hb : 4 ≤ b) (he : b.bodd = false) :
    Extreme b ((KbR (show 2 ≤ b by omega)).x 2) ((b * (b - 1) + 1 : ℕ) : ℤ) := by
  have h2 : 2 ≤ b := by omega
  have p2 : pb b 2 = 1 + b := by rw [pb_succ, pb_one h2, kb_one h2]; rfl
  have k1 : ∀ j < b, kb b (1 + j) = true := fun j hj =>
    kb_run h2 (i := 1) (by rw [pb_one h2]; omega) (by rw [p2]; omega)
  have p1 : ∀ j ≤ b, pb b (1 + j) = 1 + b * j := by
    intro j; induction j with
    | zero => intro _; simp [pb_one h2]
    | succ j ih => intro hj; rw [← add_assoc, pb_succ, ih (by omega), k1 j (by omega)]; simp [len]; ring
  have k2 : ∀ j < b, ∀ o < b, kb b (1 + b * j + o) = !j.bodd := fun j hj o ho => by
    rw [kb_run h2 (i := 1 + j) (by rw [p1 j hj.le]; omega)
      (by rw [pb_succ, p1 j hj.le, k1 j hj]; simp [len]; omega), add_comm, Nat.bodd_succ]
  have p3 : ∀ i ≤ b, pb b (1 + b + i) = 1 + b * b + i := by
    intro i; induction i with
    | zero => intro _; rw [add_zero, p1 b le_rfl]; rfl
    | succ i ih =>
      intro hi
      have := k2 1 (by omega) i (by omega)
      rw [mul_one] at this
      rw [← add_assoc, pb_succ, ih (by omega), this]; simp [len]; ring
  have k3 : ∀ i < b, kb b (1 + b * b + i) = !i.bodd := fun i hi => by
    rw [← p3 i hi.le, kb_pb h2, Nat.bodd_add, Nat.bodd_add, he]; simp
  have k4 : ∀ i < b, kb b (1 + b * b + b + i) = true := fun i hi => by
    have a := p3 b le_rfl
    have c := k2 2 (by omega) 0 (by omega)
    rw [show 1 + b * 2 + 0 = 1 + b + b by ring] at c
    rw [kb_run h2 (i := 1 + b + b) (by rw [a]; omega)
      (by rw [pb_succ, a, c]; simp [len]; omega), Nat.bodd_add, Nat.bodd_add, he]; rfl
  have q1 : b * (b - 1) + b = b * b := by
    rw [← Nat.mul_succ]; congr 1; omega
  have cast : ∀ i : ℕ, (KbR h2).x 2 (((b * (b - 1) + 1 : ℕ) : ℤ) + (i : ℕ)) =
      kb b (b * (b - 1) + 1 + i) := fun i => by rw [← Nat.cast_add, KbR_x]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [cast, show b * (b - 1) + 1 + i = 1 + b * (b - 1) + i by ring, k2 _ (by omega) i hi]
    have : (b - 1 + 1).bodd = false := by rwa [Nat.sub_add_cancel (by omega)]
    rwa [Nat.bodd_succ] at this
  · rw [cast, show b * (b - 1) + 1 + (b + i) = 1 + b * b + i by omega, k3 i hi]
  · rw [cast, show b * (b - 1) + 1 + (2 * b + i) = 1 + b * b + b + i by omega, k4 i hi]

/-- **Even letters, sharpness.** In `K_b` the bound is reached at `p = P²(q)`, `q = b² − b + 1`. -/
theorem even_attained {b : ℕ} (hb : 4 ≤ b) (he : Even b) :
    (KbR (show 2 ≤ b by omega)).Anc 2 ((b * (b - 1) + 1 : ℕ) : ℤ)
        (pb b (pb b (b * (b - 1) + 1)) : ℕ) ∧
      min (db b (pb b (pb b (b * (b - 1) + 1))))
        ((KbR (show 2 ≤ b by omega)).far 2 ((b * (b - 1) + 1 : ℕ) : ℤ)
          (pb b (pb b (b * (b - 1) + 1)) : ℕ)) = (b ^ 3 + b ^ 2 + b : ℕ) := by
  have h2 : 2 ≤ b := by omega
  have ho : b.bodd = false := by obtain ⟨e, rfl⟩ := even_iff_exists_two_mul.mp he; rw [Nat.bodd_mul]; rfl
  have ha : (KbR h2).Anc 2 ((b * (b - 1) + 1 : ℕ) : ℤ) (pb b (pb b (b * (b - 1) + 1)) : ℕ) :=
    (KbR_anc h2).mpr ⟨le_rfl, pb_mono h2 (pb_mono h2 (by omega))⟩
  refine ⟨ha, (even_eq hb he (KbR h2) ha).mpr ⟨kb_extreme hb ho, ?_, ?_⟩⟩
  · change kb b (pb b _) = true
    rw [kb_pb h2, Int.toNat_natCast, Nat.bodd_succ, Nat.bodd_mul, ho]; rfl
  · exact (KbR_R h2 2 _).symm

end Kol.Ret

#print axioms Kol.Ret.even_bound
#print axioms Kol.Ret.even_eq
#print axioms Kol.Ret.even_attained
