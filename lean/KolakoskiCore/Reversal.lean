import KolakoskiCore.Parity

/-!
# Reversal obstruction: the finite word statements

Source: kolakoski-results `results/structure/reversal-obstruction/NOTE.md` §§1–3.

Formalized here:
- Lemma 1 (prefix separation), in full.
- Lemma 2's length bound and the depth recursion used in (a) and (b).
- The colour rules (R1), (R2) for K.
- The mirrored-cut identity (1).
- The expansion step of (c): with even |w|, the expansion of Rw is the reversed complement of
  the expansion of w.

Not formalized: the assembly of (a)–(c) for K. That assembly needs the trims of an arbitrary
factor located as complete runs of K, which needs a run-index map on positions.

Conventions. Letters are `Bool`, false = 1. Cuts and runs are zero-based (`k`, `P`, `seg` from
`Kseq.lean`): run c of K is `seg (P c) (P (c+1))`, with letter `c.bodd`. This is the note's run
c+1 with letter 1 + (c mod 2).
-/

namespace Kol
namespace RO

open List

/-! ### Lemma 1 (prefix separation) -/

def shift (y : ℕ → Bool) : ℕ → Bool := fun n => y (n + 1)

def Agree (n : ℕ) (y z : ℕ → Bool) : Prop := ∀ i < n, y i = z i

def pfx (n : ℕ) (y : ℕ → Bool) : Fin n → Bool := fun i => y i

/-- The number of distinct length-n prefixes. -/
def pc (S : Finset (ℕ → Bool)) (n : ℕ) : ℕ := (S.image (pfx n)).card

lemma pfx_eq_iff {n : ℕ} {y z : ℕ → Bool} : pfx n y = pfx n z ↔ Agree n y z := by
  constructor
  · intro h i hi; exact congrFun h ⟨i, hi⟩
  · intro h; funext i; exact h i i.2

def trunc (n : ℕ) (f : Fin (n + 1) → Bool) : Fin n → Bool := fun i => f i.castSucc

lemma image_pfx_succ (S : Finset (ℕ → Bool)) (n : ℕ) :
    S.image (pfx n) = (S.image (pfx (n + 1))).image (trunc n) := by
  rw [Finset.image_image]; rfl

lemma pc_mono (S : Finset (ℕ → Bool)) (n : ℕ) : pc S n ≤ pc S (n + 1) := by
  unfold pc; rw [image_pfx_succ]; exact Finset.card_image_le

lemma pc_le (S : Finset (ℕ → Bool)) (n : ℕ) : pc S n ≤ S.card := Finset.card_image_le

/-- If the prefix count does not grow from n to n+1, the n-prefix determines bit n. -/
lemma step_determined (S : Finset (ℕ → Bool)) (n : ℕ) (h : pc S n = pc S (n + 1))
    {y z : ℕ → Bool} (hy : y ∈ S) (hz : z ∈ S) (hyz : Agree n y z) : y n = z n := by
  have hinj : Set.InjOn (trunc n) (S.image (pfx (n + 1)) : Set (Fin (n + 1) → Bool)) := by
    rw [← Finset.card_image_iff, ← image_pfx_succ]; exact h
  have := hinj (Finset.mem_image_of_mem _ hy) (Finset.mem_image_of_mem _ hz)
    (by rw [show trunc n (pfx (n + 1) y) = pfx n y from rfl, show trunc n (pfx (n + 1) z) = pfx n z
      from rfl, pfx_eq_iff.mpr hyz])
  exact congrFun this ⟨n, by omega⟩

/-- In a shift-closed set, if the n-prefix determines bit n, it determines the whole sequence. -/
lemma determined_all (S : Finset (ℕ → Bool)) (hS : ∀ y ∈ S, shift y ∈ S) (n : ℕ)
    (h : pc S n = pc S (n + 1)) : ∀ m, ∀ y ∈ S, ∀ z ∈ S, Agree n y z → Agree (n + m) y z := by
  intro m
  induction m with
  | zero => intro y _ z _ hyz; simpa using hyz
  | succ m ih =>
    intro y hy z hz hyz i hi
    have hm := ih y hy z hz hyz
    rcases Nat.lt_or_ge i (n + m) with hi' | hi'
    · exact hm i hi'
    · have hi'' : i = n + m := by omega
      subst hi''
      rcases m with _ | m
      · exact step_determined S n h hy hz hyz
      · have hs : Agree n (shift y) (shift z) := fun j hj => hm (j + 1) (by omega)
        have := ih (shift y) (hS y hy) (shift z) (hS z hz) hs (n + m) (by omega)
        simpa [shift, Nat.add_assoc] using this

lemma pc_full (S : Finset (ℕ → Bool)) (hS : ∀ y ∈ S, shift y ∈ S) (n : ℕ)
    (h : pc S n = pc S (n + 1)) : pc S n = S.card := by
  unfold pc; rw [Finset.card_image_iff]
  intro y hy z hz hyz
  funext i
  exact determined_all S hS n h (i + 1) y hy z hz (pfx_eq_iff.mp hyz) i (by omega)

lemma pc_grows (S : Finset (ℕ → Bool)) (hS : ∀ y ∈ S, shift y ∈ S) (hne : S.Nonempty) :
    ∀ n, n + 1 ≤ pc S n ∨ pc S n = S.card := by
  intro n
  induction n with
  | zero => left; exact Finset.card_pos.mpr (hne.image _)
  | succ n ih =>
    have hmono := pc_mono S n
    have hle := pc_le S (n + 1)
    rcases ih with ih | ih
    · by_cases heq : pc S n = pc S (n + 1)
      · right; have := pc_full S hS n heq; omega
      · left; omega
    · right; have := pc_le S n; omega

/-- **Lemma 1 (prefix separation).** In a finite shift-closed set of 0/1 sequences with M
elements, two distinct elements differ in one of their first M − 1 bits. -/
theorem prefix_separation (S : Finset (ℕ → Bool)) (hS : ∀ y ∈ S, shift y ∈ S)
    {x y : ℕ → Bool} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : ∃ n < S.card - 1, x n ≠ y n := by
  have hfull : pc S (S.card - 1) = S.card := by
    rcases pc_grows S hS ⟨x, hx⟩ (S.card - 1) with h | h
    · have := pc_le S (S.card - 1); omega
    · exact h
  have hinj : Set.InjOn (pfx (S.card - 1)) (S : Set (ℕ → Bool)) := Finset.card_image_iff.mp hfull
  by_contra hcon
  push Not at hcon
  exact hxy (hinj hx hy (pfx_eq_iff.mpr fun i hi => hcon i hi))

/-! ### Lemma 2: the length bound, and the depth recursion -/

/-- A word with run lengths `r` (each 1 or 2) and at least three runs: its interior runs number
`|r| − 2`, and `2(|r| − 2) + 4 ≥ |u|`, that is `|u′| ≥ |u|/2 − 2`. -/
theorem trim_length (r : List Bool) : valsum r ≤ 2 * ((r.drop 1).dropLast.length) + 4 := by
  have := valsum_le r
  simp only [length_dropLast, length_drop]
  omega

/-- The depth recursion of (a), (b): if each trim satisfies `2(|u_{k+1}| + 4) ≥ |u_k| + 4`, then
`2^k (|u_k| + 4) ≥ |w| + 4`. -/
theorem depth_bound (len : ℕ → ℕ) (h : ∀ k, len k + 4 ≤ 2 * (len (k + 1) + 4)) (k : ℕ) :
    len 0 + 4 ≤ 2 ^ k * (len k + 4) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc len 0 + 4 ≤ 2 ^ k * (len k + 4) := ih
      _ ≤ 2 ^ k * (2 * (len (k + 1) + 4)) := Nat.mul_le_mul_left _ (h k)
      _ = 2 ^ (k + 1) * (len (k + 1) + 4) := by ring

/-- With `|w| ≥ 4·2^h`, every level k < h still has `|u_k| ≥ 5`, so it has at least three runs,
and level h is nonempty. -/
theorem depth_ok (len : ℕ → ℕ) (h : ∀ k, len k + 4 ≤ 2 * (len (k + 1) + 4)) (H : ℕ)
    (hw : 4 * 2 ^ H ≤ len 0) : (∀ k < H, 5 ≤ len k) ∧ 1 ≤ len H := by
  have key : ∀ k ≤ H, 4 * 2 ^ (H - k) < len k + 4 := by
    intro k hk
    have := depth_bound len h k
    have e : 2 ^ H = 2 ^ k * 2 ^ (H - k) := by rw [← pow_add]; congr 1; omega
    by_contra hc; push Not at hc
    have : 2 ^ k * (len k + 4) ≤ 2 ^ k * (4 * 2 ^ (H - k)) := Nat.mul_le_mul_left _ hc
    nlinarith [Nat.one_le_two_pow (n := k)]
  refine ⟨fun k hk => ?_, ?_⟩
  · have := key k hk.le
    have : 2 ≤ 2 ^ (H - k) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (H - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have := key H le_rfl; simp at this; omega

/-! ### The colour rules -/

/-- **(R1).** The letter just right of the cut P(c) is the first letter of run c. -/
theorem R1 (c : ℕ) : k (P c) = c.bodd := k_P c

lemma seg_last (x : ℕ) : (seg (P x) (P (x + 1))).getLast? = some x.bodd := by
  rw [seg_run]
  have : 0 < val (k x) := val_pos _
  obtain ⟨n, hn⟩ : ∃ n, val (k x) = n + 1 := ⟨val (k x) - 1, by omega⟩
  rw [hn, replicate_succ', getLast?_append]; simp

/-- **(R2).** The letter just left of the cut P(c+1) is the last letter of run c. -/
theorem R2 (c : ℕ) : k (P (c + 1) - 1) = c.bodd := by
  have hlt : P c < P (c + 1) := by rw [P_succ]; have := val_pos (k c); omega
  have h1 : seg (P c) (P (c + 1)) = seg (P c) (P (c + 1) - 1) ++ [k (P (c + 1) - 1)] := by
    conv_lhs => rw [show P (c + 1) = (P (c + 1) - 1) + 1 by omega]
    exact seg_snoc (by omega)
  have := seg_last c
  rw [h1, getLast?_append] at this
  simpa using this

/-! ### The mirrored-cut identity (1) -/

lemma valsum_seg {a b : ℕ} (h : a ≤ b) : valsum (seg a b) = P b - P a := by
  have := congrArg valsum (pre_append_seg h)
  rw [valsum_append] at this
  simp only [P]; omega

lemma valsum_reverse (w : List Bool) : valsum w.reverse = valsum w := by
  simp [valsum_eq]

/-- **(1).** If `K(α, β]` is the reversal of `K(ᾱ, β̄]`, then for `j ≤ β − α` the cuts α + j and
β̄ − j are mirrored at the level below: `P(α+j) − P(α) = P(β̄) − P(β̄−j)`. -/
theorem mirror (α β α' β' : ℕ) (hab : α ≤ β) (hab' : α' ≤ β')
    (h : seg α β = (seg α' β').reverse) (j : ℕ) (hj : j ≤ β - α) :
    P (α + j) - P α = P β' - P (β' - j) := by
  have hl : β - α = β' - α' := by
    have := congrArg List.length h; simpa [length_seg] using this
  have s1 : seg α β = seg α (α + j) ++ seg (α + j) β := (seg_append (by omega) (by omega)).symm
  have s2 : seg α' β' = seg α' (β' - j) ++ seg (β' - j) β' :=
    (seg_append (by omega) (by omega)).symm
  rw [s1, s2, reverse_append] at h
  have hlen : (seg α (α + j)).length = (seg (β' - j) β').reverse.length := by
    simp [length_seg]; omega
  have := (List.append_inj h hlen).1
  have hv := congrArg valsum this
  rw [valsum_reverse, valsum_seg (by omega), valsum_seg (by omega)] at hv
  exact hv

/-! ### The expansion step of (c) -/

/-- Reversing an expansion: `R(E_b w) = E_{b'} (R w)` where b′ is the last run's letter. -/
lemma reverse_E (b : Bool) (w : List Bool) :
    (E b w).reverse = E (b ^^ !w.length.bodd) w.reverse := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    simp only [E, reverse_append, ih, reverse_cons, length_cons, reverse_replicate]
    rw [E_append]
    simp only [E, append_nil, length_reverse, Nat.bodd_succ]
    congr 2
    · cases b <;> cases w.length.bodd <;> rfl
    · cases b <;> cases w.length.bodd <;> rfl

/-- **The expansion step of (c).** If |w| is even, then the expansion of Rw with the same first
colour is the reversed complement of the expansion of w. -/
theorem expand_reverse_even (b : Bool) (w : List Bool) (hw : w.length % 2 = 0) :
    E b w.reverse = comp (E b w).reverse := by
  have hb : w.length.bodd = false := by
    obtain ⟨t, ht⟩ : ∃ t, w.length = 2 * t := ⟨w.length / 2, by omega⟩
    rw [ht]; simp
  rw [reverse_E, hb, ← E_not]
  simp [comp]

end RO
end Kol
