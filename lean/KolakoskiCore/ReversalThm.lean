import KolakoskiCore.Reversal
import KolakoskiCore.RangeF4

/-!
# Reversal obstruction: Theorem (a), (b), (c), Corollary, Remark 1

Published note `structure/reversal-obstruction`, §§2–4. `Reversal.lean` has Lemma 1
(`prefix_separation`), (R1), (R2) and the expansion of a reversal (`expand_reverse_even`). This
file adds the trims and the theorem.

**Trims, via run ends.** A cut `t ≥ 1` is a run end of K (`t = P c`) iff `k (t−1) ≠ k t`
(`bd_iff`). So two occurrences that carry mirrored words (`RP`: `v = Ru` or `v = CRu`) or equal
words up to complement (`SP`: `v = u` or `v = Cu`) have mirrored, resp. matching, run ends inside
the windows (`bd_mirror`, `bd_match`). Lemma 2's trim of `u = K(s, s+L]` is `K(α, α+L')`, where
`P α` is the first run end after `s` and `P(α+L')` the last before `s+L`, with `L ≤ 2L' + 4`. The
cuts satisfy the note's identity (1) (`trim_rev`), and the trims are again a reversed pair
(resp. an equal pair).

**Columns.** `col c = (c, P c, P² c, …) mod 2` (`bodd`), the note's `x(c)`. `V` is the number of
distinct columns, finite by hypothesis: `hV : (Set.range col).Finite`, `V = hV.toFinset.card`.

Indexing is 0-based: `seg s (s+L)` is the note's `K(s, s+L]`; run `c` (0-based) is the note's run
`c+1`, so the note's "1 + (c mod 2)" becomes `k (P c) = c.bodd` (`R1`), and the letter just left of
`P c` is `(c−1).bodd` (`R2`).
-/

namespace Kol
namespace RO

open List

/-! ### Run ends -/

/-- Cut `t` is a run end of K. -/
def bd (t : ℕ) : Prop := ∃ c, P c = t

lemma P_strictMono : StrictMono P := strictMono_nat_of_lt_succ P_lt_succ

lemma P_lt_iff {a b : ℕ} : P a < P b ↔ a < b := P_strictMono.lt_iff_lt

lemma sub_le_P_sub (a t : ℕ) : t ≤ P (a + t) - P a := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := P_lt_succ (a + t); have := P_mono (show a ≤ a + t by omega)
    rw [← add_assoc]; omega

lemma P_inj {a b : ℕ} (h : P a = P b) : a = b := P_strictMono.injective h

lemma bd_iff {t : ℕ} (ht : 1 ≤ t) : bd t ↔ k (t - 1) ≠ k t := by
  constructor
  · rintro ⟨c, rfl⟩
    rcases c with _ | c
    · simp [P_zero] at ht
    · rw [R2, k_P]; simp [Nat.bodd_succ]
  · intro hne
    obtain ⟨c, h1, h2⟩ := exists_run t
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exact ⟨c, h⟩
    · exact absurd ((k_run (c := c) (by omega) (by omega)).trans (k_run h1 h2).symm) hne

/-- Occurrences at `s` and `s'` of length `L` carry `v = Ru` (`b = false`) or `v = CRu`
(`b = true`). -/
def RP (b : Bool) (s s' L : ℕ) : Prop := ∀ i < L, k (s' + i) = xor (k (s + L - 1 - i)) b

/-- Occurrences at `s` and `s'` of length `L` carry `v = u` (`b = false`) or `v = Cu`
(`b = true`). -/
def SP (b : Bool) (s s' L : ℕ) : Prop := ∀ i < L, k (s' + i) = xor (k (s + i)) b

lemma ne_xor {x y b : Bool} : (xor x b ≠ xor y b) ↔ x ≠ y := by
  cases b <;> cases x <;> cases y <;> simp

lemma bd_mirror {b : Bool} {s s' L : ℕ} (h : RP b s s' L) {j : ℕ} (h0 : 0 < j) (hj : j < L) :
    bd (s + j) ↔ bd (s' + L - j) := by
  rw [bd_iff (by omega), bd_iff (by omega)]
  have e1 := h (L - j) (by omega)
  have e2 := h (L - j - 1) (by omega)
  rw [show s' + (L - j) = s' + L - j by omega, show s + L - 1 - (L - j) = s + j - 1 by omega] at e1
  rw [show s' + (L - j - 1) = s' + L - j - 1 by omega,
    show s + L - 1 - (L - j - 1) = s + j by omega] at e2
  rw [e1, e2, ne_comm, ne_xor]

lemma bd_match {b : Bool} {s s' L : ℕ} (h : SP b s s' L) {j : ℕ} (h0 : 0 < j) (hj : j < L) :
    bd (s + j) ↔ bd (s' + j) := by
  rw [bd_iff (by omega), bd_iff (by omega)]
  have e1 := h j hj
  have e2 := h (j - 1) (by omega)
  rw [show s' + (j - 1) = s' + j - 1 by omega, show s + (j - 1) = s + j - 1 by omega] at e2
  rw [e1, e2, ne_xor]

/-! ### First and last run ends in a window -/

lemma exists_after (s : ℕ) : ∃ c, s < P c := ⟨s + 1, by have := le_P (s + 1); omega⟩

/-- `P (first s)` is the first run end strictly after the cut `s`. -/
noncomputable def first (s : ℕ) : ℕ := Nat.find (exists_after s)

lemma first_spec (s : ℕ) : s < P (first s) := Nat.find_spec (exists_after s)

lemma first_le (s : ℕ) : P (first s) ≤ s + 2 := by
  rcases h : first s with _ | c
  · have := first_spec s; rw [h, P_zero] at this; omega
  · have hm : ¬ s < P c := Nat.find_min (exists_after s) (show c < first s by omega)
    have := P_succ_le c
    omega

lemma first_min {s c : ℕ} (h : s < P c) : first s ≤ c := Nat.find_min' _ h

/-- `P (last e)` is the last run end strictly before the cut `e ≥ 1`. -/
noncomputable def last (e : ℕ) : ℕ := first (e - 1) - 1

lemma last_spec {e : ℕ} (he : 1 ≤ e) : P (last e) < e ∧ e ≤ P (last e + 1) := by
  have h1 := first_spec (e - 1)
  have hpos : 1 ≤ first (e - 1) := by
    rcases h : first (e - 1) with _ | c
    · rw [h, P_zero] at h1; omega
    · omega
  have hm : ¬ e - 1 < P (first (e - 1) - 1) :=
    Nat.find_min (exists_after (e - 1)) (show first (e - 1) - 1 < first (e - 1) by omega)
  refine ⟨by unfold last; omega, ?_⟩
  unfold last; rw [Nat.sub_add_cancel hpos]; omega

lemma last_ge {e : ℕ} (he : 1 ≤ e) : e ≤ P (last e) + 2 := by
  have := (last_spec he).2; have := P_succ_le (last e); omega

lemma last_max {e c : ℕ} (he : 1 ≤ e) (h : P c < e) : c ≤ last e := by
  by_contra hc; push Not at hc
  have := P_mono (show last e + 1 ≤ c by omega)
  have := (last_spec he).2
  omega

/-! ### Trims -/

/-- **Lemma 2 and identity (1), reversed case.** A reversed (or reversed-complement) pair of
length `L ≥ 5` trims to a reversed pair `(α, α', L')` with `L ≤ 2L' + 4`, whose cuts satisfy
`P(α+i) + P(α'+L'−i) = s + s' + L` for `i ≤ L'`. -/
theorem trim_rev {b : Bool} {s s' L : ℕ} (h : RP b s s' L) (hL : 5 ≤ L) :
    ∃ α α' L', RP false α α' L' ∧ L ≤ 2 * L' + 4 ∧ s < P α ∧ P (α + L') < s + L ∧
      ∀ i ≤ L', P (α + i) + P (α' + L' - i) = s + s' + L := by
  set α := first s
  set β := last (s + L)
  set β' := last (s' + L)
  set Sg := s + s' + L
  have hα1 : s < P α := first_spec s
  have hα2 : P α ≤ s + 2 := first_le s
  have hβ : P β < s + L ∧ s + L ≤ P (β + 1) := last_spec (show 1 ≤ s + L by omega)
  have hβ2 : s + L ≤ P β + 2 := last_ge (show 1 ≤ s + L by omega)
  have hβ' : P β' < s' + L ∧ s' + L ≤ P (β' + 1) := last_spec (show 1 ≤ s' + L by omega)
  have hβ'2 : s' + L ≤ P β' + 2 := last_ge (show 1 ≤ s' + L by omega)
  have hαβ : α < β := P_lt_iff.mp (by omega)
  set L' := β - α
  have hLL : L ≤ 2 * L' + 4 := by
    have := iter_sub_le 1 hαβ.le; simp at this; omega
  -- mirror of a run end inside the u-window is a run end inside the v-window
  have fwd : ∀ c, s < P c → P c < s + L → ∃ c', P c' = Sg - P c := by
    intro c h1 h2
    have := (bd_mirror h (j := P c - s) (by omega) (by omega)).mp ⟨c, by omega⟩
    obtain ⟨c', hc'⟩ := this; exact ⟨c', by omega⟩
  have bwd : ∀ c, s' < P c → P c < s' + L → ∃ c', P c' = Sg - P c := by
    intro c h1 h2
    have := (bd_mirror h (j := s' + L - P c) (by omega) (by omega)).mpr ⟨c, by omega⟩
    obtain ⟨c', hc'⟩ := this; exact ⟨c', by omega⟩
  -- identity (1) by induction
  have key : ∀ i ≤ L', P (α + i) + P (β' - i) = Sg := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨c, hc⟩ := fwd α hα1 (by omega)
      have hcle : c ≤ β' := last_max (e := s' + L) (by omega) (by omega)
      have h1 := P_mono hcle
      obtain ⟨c'', hc''⟩ := bwd β' (by omega) hβ'.1
      have hc''α : α ≤ c'' := first_min (s := s) (by omega)
      have h2 := P_mono hc''α
      simp only [add_zero, Nat.sub_zero]; omega
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have hlt : P (α + (i + 1)) ≤ P β := P_mono (by omega)
      have hgt : P (α + i) < P (α + (i + 1)) := P_lt_iff.mpr (by omega)
      have hαle : P α ≤ P (α + i) := P_mono (by omega)
      obtain ⟨c, hc⟩ := fwd (α + (i + 1)) (by omega) (by omega)
      have hc1 : c < β' - i := P_lt_iff.mp (by omega)
      have h1 : P c ≤ P (β' - (i + 1)) := P_mono (by omega)
      have hlt2 : P (β' - (i + 1)) < P (β' - i) := P_lt_iff.mpr (by omega)
      have hβ'i : P (β' - i) ≤ P β' := P_mono (by omega)
      obtain ⟨c'', hc''⟩ := bwd (β' - (i + 1)) (by omega) (by omega)
      have hc''1 : α + i < c'' := P_lt_iff.mp (by omega)
      have h2 : P (α + (i + 1)) ≤ P c'' := P_mono (by omega)
      omega
  have hβ'L : L' ≤ β' := by
    by_contra hc; push Not at hc
    have := key L' le_rfl
    rw [show β' - L' = 0 by omega, P_zero, show α + L' = β by omega] at this
    omega
  set α' := β' - L'
  have key' : ∀ i ≤ L', P (α + i) + P (α' + L' - i) = Sg := by
    intro i hi; rw [show α' + L' - i = β' - i by omega]; exact key i hi
  refine ⟨α, α', L', ?_, hLL, hα1, by rw [show α + L' = β by omega]; exact hβ.1, key'⟩
  intro i hi
  have e1 := key' (L' - i) (by omega)
  have e2 := key' (L' - i - 1) (by omega)
  rw [show α' + L' - (L' - i) = α' + i by omega] at e1
  rw [show α' + L' - (L' - i - 1) = α' + i + 1 by omega,
    show α + (L' - i - 1) = α + L' - 1 - i by omega] at e2
  rw [show α + (L' - i) = α + L' - 1 - i + 1 by omega] at e1
  have p1 := P_succ (α' + i)
  have p2 := P_succ (α + L' - 1 - i)
  have hv : val (k (α' + i)) = val (k (α + L' - 1 - i)) := by omega
  simp only [Bool.xor_false]
  revert hv; cases k (α' + i) <;> cases k (α + L' - 1 - i) <;> simp [val]

/-- **Lemma 2, same-order case.** An equal (or complementary) pair of length `L ≥ 5` trims to an
equal pair `(α, α', L')` with `L ≤ 2L' + 4` and `P(α+i) + s' = P(α'+i) + s` for `i ≤ L'`. -/
theorem trim_same {b : Bool} {s s' L : ℕ} (h : SP b s s' L) (hL : 5 ≤ L) :
    ∃ α α' L', SP false α α' L' ∧ L ≤ 2 * L' + 4 ∧ s < P α ∧ P (α + L') < s + L ∧
      ∀ i ≤ L', P (α + i) + s' = P (α' + i) + s := by
  set α := first s
  set α' := first s'
  set β := last (s + L)
  have hα1 : s < P α := first_spec s
  have hα2 : P α ≤ s + 2 := first_le s
  have hα'1 : s' < P α' := first_spec s'
  have hα'2 : P α' ≤ s' + 2 := first_le s'
  have hβ : P β < s + L ∧ s + L ≤ P (β + 1) := last_spec (show 1 ≤ s + L by omega)
  have hβ2 : s + L ≤ P β + 2 := last_ge (show 1 ≤ s + L by omega)
  have hαβ : α < β := P_lt_iff.mp (by omega)
  set L' := β - α
  have hLL : L ≤ 2 * L' + 4 := by
    have := iter_sub_le 1 hαβ.le; simp at this; omega
  have fwd : ∀ c, s < P c → P c < s + L → ∃ c', P c' + s = P c + s' := by
    intro c h1 h2
    obtain ⟨c', hc'⟩ := (bd_match h (j := P c - s) (by omega) (by omega)).mp ⟨c, by omega⟩
    exact ⟨c', by omega⟩
  have bwd : ∀ c, s' < P c → P c < s' + L → ∃ c', P c' + s' = P c + s := by
    intro c h1 h2
    obtain ⟨c', hc'⟩ := (bd_match h (j := P c - s') (by omega) (by omega)).mpr ⟨c, by omega⟩
    exact ⟨c', by omega⟩
  have key : ∀ i ≤ L', P (α + i) + s' = P (α' + i) + s := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨c, hc⟩ := fwd α hα1 (by omega)
      have h1 : P α' ≤ P c := P_mono (first_min (show s' < P c by omega))
      obtain ⟨c'', hc''⟩ := bwd α' hα'1 (by omega)
      have h2 : P α ≤ P c'' := P_mono (first_min (show s < P c'' by omega))
      simp only [add_zero]; omega
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have hlt : P (α + (i + 1)) ≤ P β := P_mono (by omega)
      have hgt : P (α + i) < P (α + (i + 1)) := P_lt_iff.mpr (by omega)
      have hαle : P α ≤ P (α + i) := P_mono (by omega)
      have hα'le : P α' ≤ P (α' + i) := P_mono (by omega)
      obtain ⟨c, hc⟩ := fwd (α + (i + 1)) (by omega) (by omega)
      have hc1 : α' + i < c := P_lt_iff.mp (by omega)
      have h1 : P (α' + (i + 1)) ≤ P c := P_mono (by omega)
      have hgt' : P (α' + i) < P (α' + (i + 1)) := P_lt_iff.mpr (by omega)
      obtain ⟨c'', hc''⟩ := bwd (α' + (i + 1)) (by omega) (by omega)
      have hc''1 : α + i < c'' := P_lt_iff.mp (by omega)
      have h2 : P (α + (i + 1)) ≤ P c'' := P_mono (by omega)
      omega
  refine ⟨α, α', L', ?_, hLL, hα1, by rw [show α + L' = β by omega]; exact hβ.1, key⟩
  intro i hi
  have e1 := key i (by omega)
  have e2 := key (i + 1) (by omega)
  rw [← add_assoc, ← add_assoc] at e2
  have p1 := P_succ (α' + i)
  have p2 := P_succ (α + i)
  have hv : val (k (α' + i)) = val (k (α + i)) := by omega
  simp only [Bool.xor_false]
  revert hv; cases k (α' + i) <;> cases k (α + i) <;> simp [val]

/-! ### The parity pattern -/

/-- The bits produced by `h` rounds of trimming, for a reversed pair with flag `b`. At the
deepest level the cuts are `a` (left end of `u_h`) and `d` (right end of `v_h`). -/
theorem deep_rev (h : ℕ) : ∀ (b : Bool) (s s' L : ℕ), RP b s s' L → 4 * 2 ^ h < L + 4 →
    ∃ a d, s ≤ P^[h] a ∧ P^[h] a < s + L ∧ P^[h] a + P^[h] d = s + s' + L ∧
      ∀ j < h, (P^[j] a).bodd = xor (!(P^[j] d).bodd) (if j + 1 = h then b else false) := by
  induction h with
  | zero =>
    intro b s s' L _ hL
    exact ⟨s, s' + L, le_rfl, by simp at hL ⊢; omega, by simp; omega, fun j hj => absurd hj (by omega)⟩
  | succ h ih =>
    intro b s s' L hp hL
    have h5 : 5 ≤ L := by have := Nat.one_le_two_pow (n := h); rw [pow_succ] at hL; omega
    obtain ⟨α, α', L', hp', hLL, hs, hr, hkey⟩ := trim_rev hp h5
    have hL' : 4 * 2 ^ h < L' + 4 := by rw [pow_succ] at hL; omega
    obtain ⟨a, d, ha1, ha2, had, hbits⟩ := ih false α α' L' hp' hL'
    obtain ⟨i, hi, hci⟩ : ∃ i < L', P^[h] a = α + i := ⟨P^[h] a - α, by omega, by omega⟩
    have hcd : P^[h] d = α' + L' - i := by omega
    have e := hkey i hi.le
    have hPc : P (α + i) < P (α + L') := P_lt_iff.mpr (by omega)
    have hPs : P α ≤ P (α + i) := P_mono (by omega)
    have hc'pos : 1 ≤ α' + L' - i := by
      rcases Nat.eq_zero_or_pos (α' + L' - i) with h0 | h0
      · rw [h0, P_zero] at e; omega
      · exact h0
    -- the letter just right of P c and its mirror, just left of P c'
    have hl := hp (s + L - 1 - P (α + i)) (by omega)
    rw [show s + L - 1 - (s + L - 1 - P (α + i)) = P (α + i) by omega,
      show s' + (s + L - 1 - P (α + i)) = P (α' + L' - i - 1 + 1) - 1 by
        rw [Nat.sub_add_cancel hc'pos]; omega, R2, R1] at hl
    have hpar : (α + i).bodd = xor (!(α' + L' - i).bodd) b := by
      have : (α' + L' - i - 1).bodd = !(α' + L' - i).bodd := by
        conv_rhs => rw [show α' + L' - i = α' + L' - i - 1 + 1 by omega]
        simp [Nat.bodd_succ]
      rw [this] at hl
      cases hb : b <;> cases hx : (α + i).bodd <;> cases hy : (α' + L' - i).bodd <;> simp_all
    refine ⟨a, d, ?_⟩
    simp only [Function.iterate_succ_apply']
    refine ⟨by rw [hci]; omega, by rw [hci]; omega, by rw [hci, hcd]; omega, ?_⟩
    intro j hj
    rcases Nat.lt_or_ge j h with hjh | hjh
    · rw [hbits j hjh, if_neg (show ¬ (j + 1 = h + 1) by omega)]; simp
    · have hjh' : j = h := by omega
      rw [hjh', if_pos rfl, hci, hcd]
      exact hpar

/-- The bits produced by `h` rounds of trimming, for an equal pair with flag `b`. -/
theorem deep_same (h : ℕ) : ∀ (b : Bool) (s s' L : ℕ), SP b s s' L → 4 * 2 ^ h < L + 4 →
    ∃ a a', s ≤ P^[h] a ∧ P^[h] a < s + L ∧ P^[h] a + s' = P^[h] a' + s ∧
      ∀ j < h, (P^[j] a').bodd = xor (P^[j] a).bodd (if j + 1 = h then b else false) := by
  induction h with
  | zero =>
    intro b s s' L _ hL
    exact ⟨s, s', le_rfl, by simp at hL ⊢; omega, by simp; omega, fun j hj => absurd hj (by omega)⟩
  | succ h ih =>
    intro b s s' L hp hL
    have h5 : 5 ≤ L := by have := Nat.one_le_two_pow (n := h); rw [pow_succ] at hL; omega
    obtain ⟨α, α', L', hp', hLL, hs, hr, hkey⟩ := trim_same hp h5
    have hL' : 4 * 2 ^ h < L' + 4 := by rw [pow_succ] at hL; omega
    obtain ⟨a, a', ha1, ha2, had, hbits⟩ := ih false α α' L' hp' hL'
    obtain ⟨i, hi, hci⟩ : ∃ i < L', P^[h] a = α + i := ⟨P^[h] a - α, by omega, by omega⟩
    have hcd : P^[h] a' = α' + i := by omega
    have e := hkey i hi.le
    have hPc : P (α + i) < P (α + L') := P_lt_iff.mpr (by omega)
    have hPs : P α ≤ P (α + i) := P_mono (by omega)
    have hl := hp (P (α + i) - s) (by omega)
    rw [show s + (P (α + i) - s) = P (α + i) by omega,
      show s' + (P (α + i) - s) = P (α' + i) by omega, R1, R1] at hl
    refine ⟨a, a', ?_⟩
    simp only [Function.iterate_succ_apply']
    refine ⟨by rw [hci]; omega, by rw [hci]; omega, by rw [hci, hcd]; omega, ?_⟩
    intro j hj
    rcases Nat.lt_or_ge j h with hjh | hjh
    · rw [hbits j hjh, if_neg (show ¬ (j + 1 = h + 1) by omega)]; simp
    · have hjh' : j = h := by omega
      rw [hjh', if_pos rfl, hci, hcd]
      exact hl

/-! ### Columns -/

open Classical

/-- The parity column `x(c) = (c, P c, P² c, …) mod 2`. -/
def col (c : ℕ) : ℕ → Bool := fun j => (P^[j] c).bodd

/-- Complement of a column. -/
def ccol (y : ℕ → Bool) : ℕ → Bool := fun j => !y j

lemma shift_col (c : ℕ) : shift (col c) = col (P c) := by
  funext j; simp [shift, col, Function.iterate_succ_apply]

/-- The finite set of columns, when `V < ∞`. -/
noncomputable def cols (hV : (Set.range col).Finite) : Finset (ℕ → Bool) := hV.toFinset

lemma mem_cols (hV : (Set.range col).Finite) {y : ℕ → Bool} : y ∈ cols hV ↔ ∃ c, col c = y := by
  simp [cols]

lemma cols_shift (hV : (Set.range col).Finite) : ∀ y ∈ cols hV, shift y ∈ cols hV := by
  intro y hy
  obtain ⟨c, rfl⟩ := (mem_cols hV).mp hy
  exact (mem_cols hV).mpr ⟨P c, (shift_col c).symm⟩

/-- `S = {x(c)} ∪ {Cx(c)}`. -/
noncomputable def cols2 (hV : (Set.range col).Finite) : Finset (ℕ → Bool) :=
  cols hV ∪ (cols hV).image ccol

lemma cols2_shift (hV : (Set.range col).Finite) : ∀ y ∈ cols2 hV, shift y ∈ cols2 hV := by
  intro y hy
  simp only [cols2, Finset.mem_union, Finset.mem_image] at hy ⊢
  rcases hy with hy | ⟨z, hz, rfl⟩
  · exact Or.inl (cols_shift hV y hy)
  · exact Or.inr ⟨shift z, cols_shift hV z hz, by funext j; simp [shift, ccol]⟩

lemma cols2_card (hV : (Set.range col).Finite) : (cols2 hV).card ≤ 2 * (cols hV).card := by
  unfold cols2
  have := Finset.card_union_le (cols hV) ((cols hV).image ccol)
  have := Finset.card_image_le (s := cols hV) (f := ccol)
  omega

/-! ### Words -/

/-- `w` is a factor of K. -/
def IsFactor (w : List Bool) : Prop := ∃ s, seg s (s + w.length) = w

lemma seg_get (a L i : ℕ) (hi : i < L) : (seg a (a + L))[i]? = some (k (a + i)) := by
  rw [← ofFn_seg]; simp [hi]

lemma RP_of_eq {s s' L : ℕ} (h : seg s' (s' + L) = comp (seg s (s + L)).reverse) :
    RP true s s' L := by
  intro i hi
  have e := congrArg (·[i]?) h
  rw [seg_get s' L i hi, comp, List.getElem?_map, List.getElem?_reverse (by rw [length_seg]; omega),
    length_seg, show s + L - s - 1 - i = L - 1 - i by omega, seg_get s L _ (by omega)] at e
  simp at e
  rw [e, show s + (L - 1 - i) = s + L - 1 - i by omega]; simp

lemma SP_of_eq {s s' L : ℕ} (h : seg s' (s' + L) = comp (seg s (s + L))) : SP true s s' L := by
  intro i hi
  have e := congrArg (·[i]?) h
  rw [seg_get s' L i hi, comp, List.getElem?_map, seg_get s L i hi] at e
  simp at e
  rw [e]; simp

/-! ### The theorem -/

/-- **Theorem (a).** If only finitely many columns occur, `V` of them, and `w` and `CRw` are
both factors of K, then `|w| < 4^(V+1)`. -/
theorem thm_a (hV : (Set.range col).Finite) (w : List Bool) (hw : IsFactor w)
    (hw' : IsFactor (comp w.reverse)) : w.length < 4 ^ ((cols hV).card + 1) := by
  obtain ⟨s, hs⟩ := hw
  obtain ⟨s', hs'⟩ := hw'
  set L := w.length
  set V := (cols hV).card
  have eL : (comp w.reverse).length = L := by simp [L, length_comp]
  rw [eL] at hs'
  have hs0 : seg s (s + L) = w := hs
  have hp := RP_of_eq (s := s) (s' := s') (L := L) (by rw [hs', hs0])
  by_contra hc; push Not at hc
  have h4 : 4 ^ (V + 1) = 4 * 2 ^ (2 * V) := by rw [pow_succ, pow_mul]; norm_num; ring
  obtain ⟨a, d, -, -, -, hbits⟩ := deep_rev (2 * V) true s s' L hp (by omega)
  have hV1 : 1 ≤ V := by
    have : col 0 ∈ cols hV := (mem_cols hV).mpr ⟨0, rfl⟩
    exact Finset.card_pos.mpr ⟨_, this⟩
  have ma : col a ∈ cols2 hV := Finset.mem_union_left _ ((mem_cols hV).mpr ⟨a, rfl⟩)
  have md : ccol (col d) ∈ cols2 hV :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((mem_cols hV).mpr ⟨d, rfl⟩))
  have hdiff : col a (2 * V - 1) ≠ ccol (col d) (2 * V - 1) := by
    have := hbits (2 * V - 1) (by omega)
    rw [if_pos (by omega)] at this
    simp [col, ccol, this]
  have hagree : ∀ j < 2 * V - 1, col a j = ccol (col d) j := by
    intro j hj
    have := hbits j (by omega)
    rw [if_neg (by omega)] at this
    simp [col, ccol, this]
  have hne : col a ≠ ccol (col d) := fun e => hdiff (congrFun e _)
  obtain ⟨n, hn, hn'⟩ := prefix_separation (cols2 hV) (cols2_shift hV) ma md hne
  have : 2 * V - 1 ≤ n := by
    by_contra hc'; push Not at hc'; exact hn' (hagree n hc')
  have := cols2_card hV
  omega

/-- **Theorem (b).** If only finitely many columns occur, `V` of them, and `w` and `Cw` are both
factors of K, then `|w| < 2^(V+2)`. -/
theorem thm_b (hV : (Set.range col).Finite) (w : List Bool) (hw : IsFactor w)
    (hw' : IsFactor (comp w)) : w.length < 2 ^ ((cols hV).card + 2) := by
  obtain ⟨s, hs⟩ := hw
  obtain ⟨s', hs'⟩ := hw'
  set L := w.length
  set V := (cols hV).card
  have eL : (comp w).length = L := by simp [L, length_comp]
  rw [eL] at hs'
  have hs0 : seg s (s + L) = w := hs
  have hp := SP_of_eq (s := s) (s' := s') (L := L) (by rw [hs', hs0])
  by_contra hc; push Not at hc
  have h4 : 2 ^ (V + 2) = 4 * 2 ^ V := by rw [pow_add]; ring
  obtain ⟨a, a', -, -, -, hbits⟩ := deep_same V true s s' L hp (by omega)
  have hV1 : 1 ≤ V := by
    have : col 0 ∈ cols hV := (mem_cols hV).mpr ⟨0, rfl⟩
    exact Finset.card_pos.mpr ⟨_, this⟩
  have ma : col a ∈ cols hV := (mem_cols hV).mpr ⟨a, rfl⟩
  have ma' : col a' ∈ cols hV := (mem_cols hV).mpr ⟨a', rfl⟩
  have hdiff : col a (V - 1) ≠ col a' (V - 1) := by
    have := hbits (V - 1) (by omega)
    rw [if_pos (by omega)] at this
    simp [col, this]
  have hagree : ∀ j < V - 1, col a j = col a' j := by
    intro j hj
    have := hbits j (by omega)
    rw [if_neg (by omega)] at this
    simp [col, this]
  have hne : col a ≠ col a' := fun e => hdiff (congrFun e _)
  obtain ⟨n, hn, hn'⟩ := prefix_separation (cols hV) (cols_shift hV) ma ma' hne
  have : V - 1 ≤ n := by
    by_contra hc'; push Not at hc'; exact hn' (hagree n hc')
  omega

/-- **Theorem (c).** If only finitely many columns occur, `V` of them, `w` has even length, and
`w` and `Rw` are factors of K occurring right after cuts of the same parity, then
`|w| < 4^(V+1)`. -/
theorem thm_c (hV : (Set.range col).Finite) (w : List Bool) (hev : w.length % 2 = 0)
    (α α' : ℕ) (hpar : α % 2 = α' % 2) (hw : seg α (α + w.length) = w)
    (hw' : seg α' (α' + w.length) = w.reverse) : w.length < 4 ^ ((cols hV).card + 1) := by
  set L := w.length
  have hb : α.bodd = α'.bodd := by
    have e1 := Nat.mod_two_of_bodd α
    have e2 := Nat.mod_two_of_bodd α'
    cases h1 : α.bodd <;> cases h2 : α'.bodd <;> simp_all
  have e1 := E_seg (show α ≤ α + L by omega)
  have e2 := E_seg (show α' ≤ α' + L by omega)
  rw [hw', ← hb, expand_reverse_even _ _ hev, ← hw, e1] at e2
  replace e2 := e2.symm
  -- the expansions have equal length
  set u := seg (P α) (P (α + L))
  have hlen : P (α' + L) - P α' = u.length := by
    have := congrArg List.length e2; rw [length_seg, length_comp, length_reverse] at this; omega
  have hu : u.length = P (α + L) - P α := length_seg _ _
  have hge : L ≤ u.length := by rw [hu]; exact sub_le_P_sub α L
  have fac : IsFactor u := ⟨P α, by rw [hu, Nat.add_sub_cancel' (P_mono (by omega))]⟩
  have fac' : IsFactor (comp u.reverse) := ⟨P α', by
    rw [length_comp, length_reverse, ← hlen, Nat.add_sub_cancel' (P_mono (by omega))]; exact e2⟩
  exact lt_of_le_of_lt hge (thm_a hV u fac fac')

/-- **Corollary.** If for infinitely many lengths K has a factor `w` with `CRw` also a factor,
or with `Cw` also a factor, then infinitely many columns occur (`V = ∞`). -/
theorem corollary (h : ∀ N, ∃ w : List Bool, N ≤ w.length ∧ IsFactor w ∧
      (IsFactor (comp w.reverse) ∨ IsFactor (comp w))) : (Set.range col).Infinite := by
  intro hV
  obtain ⟨w, hN, hw, hw' | hw'⟩ := h (4 ^ ((cols hV).card + 2))
  · have := thm_a hV w hw hw'
    have : 4 ^ ((cols hV).card + 1) ≤ 4 ^ ((cols hV).card + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have := thm_b hV w hw hw'
    have : 2 ^ ((cols hV).card + 2) ≤ 4 ^ ((cols hV).card + 2) :=
      Nat.pow_le_pow_left (by norm_num) _
    omega

lemma isFactor_seg (n : ℕ) : IsFactor (seg 0 n) := ⟨0, by rw [length_seg]; simp⟩

/-- **Corollary, closure form.** If the factors of K are closed under `C`, or under `w ↦ CRw`,
then infinitely many columns occur. -/
theorem corollary_closure
    (h : (∀ w, IsFactor w → IsFactor (comp w)) ∨ (∀ w, IsFactor w → IsFactor (comp w.reverse))) :
    (Set.range col).Infinite := by
  apply corollary
  intro N
  refine ⟨seg 0 N, by rw [length_seg]; omega, isFactor_seg N, ?_⟩
  rcases h with h | h
  · exact Or.inr (h _ (isFactor_seg N))
  · exact Or.inl (h _ (isFactor_seg N))

/-- **Remark 1** (the part proved in the note). Arbitrarily long factor pairs `w, Cw` exist iff
arbitrarily long common factors start after cuts of opposite parity. -/
theorem remark1 :
    (∀ N, ∃ w : List Bool, N ≤ w.length ∧ IsFactor w ∧ IsFactor (comp w)) ↔
    (∀ N, ∃ a a' L, N ≤ L ∧ a.bodd ≠ a'.bodd ∧ seg a (a + L) = seg a' (a' + L)) := by
  constructor
  · intro h N
    obtain ⟨w, hN, ⟨s, hs⟩, ⟨s', hs'⟩⟩ := h (2 * N + 5)
    rw [length_comp] at hs'
    have hp := SP_of_eq (s := s) (s' := s') (L := w.length) (by rw [hs', hs])
    obtain ⟨α, α', L', hp', hLL, hs1, hr, hkey⟩ := trim_same hp (by omega)
    have e := hkey 0 (by omega)
    simp only [add_zero] at e
    have hl := hp (P α - s) (by have := P_mono (show α ≤ α + L' by omega); omega)
    rw [show s + (P α - s) = P α by omega, show s' + (P α - s) = P α' by omega, R1, R1] at hl
    refine ⟨α, α', L', by omega, by rw [hl]; cases α.bodd <;> simp, ?_⟩
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i L' with hi | hi
    · rw [seg_get _ _ _ hi, seg_get _ _ _ hi, hp' i hi]; simp
    · rw [List.getElem?_eq_none (by rw [length_seg]; omega),
        List.getElem?_eq_none (by rw [length_seg]; omega)]
  · intro h N
    obtain ⟨a, a', L, hN, hb, he⟩ := h N
    have e1 := E_seg (show a ≤ a + L by omega)
    have e2 := E_seg (show a' ≤ a' + L by omega)
    have hb' : a'.bodd = !a.bodd := by cases h1 : a.bodd <;> cases h2 : a'.bodd <;> simp_all
    rw [← he, hb', E_not, e1] at e2
    set u := seg (P a) (P (a + L))
    have hu : u.length = P (a + L) - P a := length_seg _ _
    have hge : L ≤ u.length := by rw [hu]; exact sub_le_P_sub a L
    have hlen : P (a' + L) - P a' = u.length := by
      have := congrArg List.length e2; rw [length_seg, length_comp] at this; omega
    refine ⟨u, by omega, ⟨P a, by rw [hu, Nat.add_sub_cancel' (P_mono (by omega))]⟩,
      ⟨P a', ?_⟩⟩
    rw [length_comp, ← hlen, Nat.add_sub_cancel' (P_mono (by omega))]; exact e2.symm

end RO
end Kol
