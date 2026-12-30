import Mathlib

/-!
# Smooth rows, waits and ancestors

A *smooth row* over two letters `a, b` is given with all its rows of run lengths. Letters are
`Bool`: `false` stands for `a`, `true` for `b`. Row `0` is the row itself, row `k+1` is the
sequence of run lengths of row `k`. `r k i` is the cut of row `k` where the run counted by letter
`i` of row `k+1` starts. Sites are integers; a row with a first letter uses the sites `0, 1, 2, …`
(`one = true`), and a run then begins at the first letter in every row.

* `wait t p`: the length `d(p)` of the shortest nonempty balanced block of `t` that starts at `p`.
* `S.R k q`: the left end in row `0` of the image of the letter of row `k` right after cut `q`.
* `S.Anc k q p`: `q` is the `k`-th ancestor of `p`.
* `S.far k q p`: the distance `e_k(p)` from `p` to the right end of the image of the shortest
  balanced block at the `k`-th ancestor `q`.
-/

namespace Kol.Ret
open Finset

/-- The weight of a letter: `+1` for the larger one, `-1` for the smaller one. -/
def sg (x : Bool) : ℤ := if x then 1 else -1

/-- Number of larger minus number of smaller letters among the `n` letters after cut `p`. -/
def bal (t : ℤ → Bool) (p : ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, sg (t (p + i))

/-- The wait `d(p)`; `⊤` if no balanced block starts at `p`. -/
noncomputable def wait (t : ℤ → Bool) (p : ℤ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, n = m ∧ 0 < m ∧ bal t p m = 0}

lemma wait_le {t : ℤ → Bool} {p : ℤ} {m : ℕ} (h : 0 < m) (h0 : bal t p m = 0) : wait t p ≤ m :=
  sInf_le ⟨m, rfl, h, h0⟩

lemma le_wait {t : ℤ → Bool} {p : ℤ} {c : ℕ∞} (h : ∀ m : ℕ, 0 < m → bal t p m = 0 → c ≤ m) :
    c ≤ wait t p := le_sInf fun _ ⟨m, e, h1, h2⟩ => e ▸ h m h1 h2

lemma wait_eq {t : ℤ → Bool} {p : ℤ} {m : ℕ} (h : 0 < m) (h0 : bal t p m = 0)
    (h1 : ∀ i, 0 < i → i < m → bal t p i ≠ 0) : wait t p = m := by
  refine le_antisymm (wait_le h h0) (le_wait fun i hi e => ?_)
  by_contra hc
  exact h1 i hi (by simpa using hc) e

lemma wait_top {t : ℤ → Bool} {p : ℤ} : wait t p = ⊤ ↔ ∀ m : ℕ, 0 < m → bal t p m ≠ 0 := by
  constructor
  · intro h m hm h0
    have := wait_le hm h0
    rw [h] at this; simp at this
  · intro h
    exact top_le_iff.mp (le_wait fun m hm h0 => absurd h0 (h m hm))

lemma wait_spec (t : ℤ → Bool) (p : ℤ) : wait t p = ⊤ ∨ ∃ m : ℕ, wait t p = m ∧ 0 < m ∧
    bal t p m = 0 ∧ ∀ i, 0 < i → i < m → bal t p i ≠ 0 := by
  by_cases h : ∃ m : ℕ, 0 < m ∧ bal t p m = 0
  · right
    classical
    have hs := Nat.find_spec h
    have hm : ∀ i, 0 < i → i < Nat.find h → bal t p i ≠ 0 := fun i hi hl e =>
      Nat.find_min h hl ⟨hi, e⟩
    exact ⟨Nat.find h, wait_eq hs.1 hs.2 hm, hs.1, hs.2, hm⟩
  · left; rw [wait_top]; intro m hm e; exact h ⟨m, hm, e⟩

lemma bal_succ (t : ℤ → Bool) (p : ℤ) (n : ℕ) : bal t p (n + 1) = bal t p n + sg (t (p + n)) := by
  simp [bal, sum_range_succ]

@[simp] lemma bal_zero (t : ℤ → Bool) (p : ℤ) : bal t p 0 = 0 := by simp [bal]

lemma bal_add (t : ℤ → Bool) (p : ℤ) (m n : ℕ) : bal t p (m + n) = bal t p m + bal t (p + m) n := by
  simp only [bal, sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  push_cast; rw [add_assoc]

lemma sg_not (x : Bool) : sg (!x) = -sg x := by cases x <;> simp [sg]

lemma bal_const {t : ℤ → Bool} {p : ℤ} {c : Bool} {n : ℕ} (h : ∀ i < n, t (p + (i : ℤ)) = c) :
    bal t p n = n * sg c := by
  rw [bal, Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]]
  simp

/-- The length of the run counted by a letter. -/
def len (a b : ℕ) (x : Bool) : ℕ := if x then b else a

/-- A smooth row over `{a, b}` with all its rows of run lengths. -/
structure Row (a b : ℕ) where
  /-- whether the rows have a first letter -/
  one : Bool
  /-- letter at each site of each row -/
  x : ℕ → ℤ → Bool
  /-- run starts -/
  r : ℕ → ℤ → ℤ
  zero : one = true → ∀ k, r k 0 = 0
  step : ∀ k i, (one = true → 0 ≤ i) → r k (i + 1) = r k i + len a b (x (k + 1) i)
  same : ∀ k i, (one = true → 0 ≤ i) → ∀ s, r k i ≤ s → s < r k (i + 1) → x k s = x k (r k i)
  alt : ∀ k i, (one = true → 0 ≤ i) → x k (r k (i + 1)) = !x k (r k i)

namespace Row
variable {a b : ℕ} (S : Row a b)

/-- The cuts of a row. -/
def In (i : ℤ) : Prop := S.one = true → 0 ≤ i

/-- The left end in row `0` of the image of the letter of row `k` after cut `q`. -/
def R : ℕ → ℤ → ℤ
  | 0, q => q
  | k + 1, q => R k (S.r k q)

/-- `q` is the `k`-th ancestor of the cut `p` of row `0`. -/
def Anc (k : ℕ) (q p : ℤ) : Prop := S.In q ∧ S.R k q ≤ p ∧ p < S.R k (q + 1)

/-- The distance `e_k(p)` for the `k`-th ancestor `q` of `p`. -/
noncomputable def far (k : ℕ) (q p : ℤ) : ℕ∞ :=
  if wait (S.x k) q = ⊤ then ⊤ else ((S.R k (q + (wait (S.x k) q).toNat) - p).toNat : ℕ∞)

/-- The row of run lengths, `m` levels up. -/
def up (m : ℕ) : Row a b where
  one := S.one
  x k := S.x (m + k)
  r k := S.r (m + k)
  zero h k := S.zero h (m + k)
  step k := S.step (m + k)
  same k := S.same (m + k)
  alt k := S.alt (m + k)

variable {S}

lemma In.add {q : ℤ} (h : S.In q) (n : ℕ) : S.In (q + n) := fun e => by have := h e; omega
lemma In.succ {q : ℤ} (h : S.In q) : S.In (q + 1) := fun e => by have := h e; omega
lemma In.mono {q q' : ℤ} (h : S.In q) (hq : q ≤ q') : S.In q' := fun e => (h e).trans hq

lemma len_pos (ha : 0 < a) (hb : 0 < b) (x : Bool) : 0 < len a b x := by
  cases x <;> simp [len, ha, hb]

lemma r_add (ha : 0 < a) (hb : 0 < b) (k : ℕ) {q : ℤ} (h : S.In q) (n : ℕ) :
    S.r k q + n ≤ S.r k (q + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := S.step k (q + n) (h.add n)
    have := len_pos ha hb (S.x (k + 1) (q + n))
    push_cast; rw [← add_assoc q, h1]; omega

lemma r_le (ha : 0 < a) (hb : 0 < b) (k : ℕ) {q q' : ℤ} (h : S.In q) (hq : q ≤ q') :
    S.r k q + (q' - q) ≤ S.r k q' := by
  have := r_add ha hb k h (q' - q).toNat
  rwa [show q + ((q' - q).toNat : ℤ) = q' by omega, show ((q' - q).toNat : ℤ) = q' - q by omega]
    at this

lemma r_in (ha : 0 < a) (hb : 0 < b) (k : ℕ) {q : ℤ} (h : S.In q) : S.In (S.r k q) := fun e => by
  have := r_le ha hb k (S := S) (q := 0) (fun _ => le_rfl) (h e)
  rw [S.zero e] at this; have := h e; omega

/-- Every cut has a parent. -/
lemma parent (ha : 0 < a) (hb : 0 < b) (k : ℕ) {p : ℤ} (h : S.In p) :
    ∃ q, S.In q ∧ S.r k q ≤ p ∧ p < S.r k (q + 1) := by
  obtain ⟨z, hz, hzp⟩ : ∃ z, S.In z ∧ S.r k z ≤ p := by
    by_cases e : S.one = true
    · exact ⟨0, fun _ => le_rfl, by rw [S.zero e]; exact h e⟩
    · have hI : ∀ i, S.In i := fun i e' => absurd e' e
      refine ⟨min 0 (p - S.r k 0), hI _, ?_⟩
      have := r_le ha hb k (hI (min 0 (p - S.r k 0))) (min_le_left _ _)
      have := min_le_right 0 (p - S.r k 0)
      omega
  have hex : ∃ n : ℕ, p < S.r k (z + n) := ⟨(p - S.r k z).toNat + 1, by
    have := r_add ha hb k hz ((p - S.r k z).toNat + 1); push_cast at this ⊢; omega⟩
  classical
  have hs := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by intro e; rw [e] at hs; simp at hs; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hl := Nat.find_min hex (m := m) (by omega)
  refine ⟨z + m, hz.add m, by omega, ?_⟩
  rw [hm] at hs; push_cast at hs; rwa [add_assoc]

lemma R_in (ha : 0 < a) (hb : 0 < b) (k : ℕ) {q : ℤ} (h : S.In q) : S.In (S.R k q) := by
  induction k generalizing q with
  | zero => exact h
  | succ k ih => exact ih (r_in ha hb k h)

lemma R_le (ha : 0 < a) (hb : 0 < b) (k : ℕ) {q q' : ℤ} (h : S.In q) (hq : q ≤ q') :
    S.R k q + (q' - q) ≤ S.R k q' := by
  induction k generalizing q q' with
  | zero => simp [R]
  | succ k ih =>
    have h1 := r_le ha hb k h hq
    have h2 := ih (r_in ha hb k h) (show S.r k q ≤ S.r k q' by omega)
    simp only [R]; omega

/-- Every cut has a `k`-th ancestor. -/
theorem exists_anc (ha : 0 < a) (hb : 0 < b) (k : ℕ) {p : ℤ} (h : S.In p) : ∃ q, S.Anc k q p := by
  induction k with
  | zero => exact ⟨p, h, le_rfl, by simp [R]⟩
  | succ k ih =>
    obtain ⟨q, hq, h1, h2⟩ := ih
    obtain ⟨u, hu, h3, h4⟩ := parent ha hb k hq
    refine ⟨u, hu, ?_, ?_⟩
    · have := R_le ha hb k (r_in ha hb k hu) h3; simp only [R]; omega
    · have := R_le ha hb k hq.succ (show q + 1 ≤ S.r k (u + 1) by omega); simp only [R]; omega

/-- The `k`-th ancestor is unique. -/
theorem anc_unique (ha : 0 < a) (hb : 0 < b) {k : ℕ} {p q q' : ℤ} (h : S.Anc k q p)
    (h' : S.Anc k q' p) : q = q' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases lt_trichotomy q q' with hl | hl | hl
  · have := R_le ha hb k h1.succ (show q + 1 ≤ q' by omega); omega
  · exact hl
  · have := R_le ha hb k h1'.succ (show q' + 1 ≤ q by omega); omega

lemma up_R (m k : ℕ) (q : ℤ) : S.R (m + k) q = S.R m ((S.up m).R k q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => exact ih (S.r (m + k) q)

/-- An ancestor of an ancestor is an ancestor. -/
theorem Anc.trans (ha : 0 < a) (hb : 0 < b) {m k : ℕ} {p q u : ℤ} (h : S.Anc m q p)
    (h' : (S.up m).Anc k u q) : S.Anc (m + k) u p := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hu : S.In ((S.up m).R k u) := R_in (S := S.up m) ha hb k h1'
  refine ⟨h1', ?_, ?_⟩
  · rw [up_R]; have := R_le ha hb m hu h2'; omega
  · rw [up_R]
    have := R_le ha hb m h1.succ (show q + 1 ≤ (S.up m).R k (u + 1) by omega); omega

/-- `far` in terms of the first return at the ancestor. -/
lemma far_eq {k : ℕ} {q p : ℤ} {m : ℕ} (h : wait (S.x k) q = m) :
    S.far k q p = ((S.R k (q + m) - p).toNat : ℕ∞) := by simp [far, h]

/-- The image of a block with `m ≥ 1` letters, seen from a cut inside its first tile, has at least
`m` letters: `d(q) ≤ e_k(p)`. -/
theorem wait_le_far (ha : 0 < a) (hb : 0 < b) {k : ℕ} {q p : ℤ} (h : S.Anc k q p) :
    wait (S.x k) q ≤ S.far k q p := by
  rcases wait_spec (S.x k) q with e | ⟨m, e, hm, -, -⟩
  · simp [far, e]
  · rw [far_eq e, e]
    have := R_le ha hb k h.1.succ (show q + 1 ≤ q + m by omega)
    have := h.2.2
    exact_mod_cast (show m ≤ (S.R k (q + m) - p).toNat by omega)

end Row
end Kol.Ret
