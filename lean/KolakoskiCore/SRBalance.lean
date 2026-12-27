import KolakoskiCore.SRGrow

/-!
# Balance of the written word

Section 4.5 of the published note `structure/self-reader-barrier`: with the balancing policy on,
`|25 P n - 43 n|` is bounded for all `n` (display (4.6)), and the letters `Q` have density at most
`(4/5) / (Q - 1)` on every interval (display (4.5)).
-/

namespace Kol
namespace SR

/-- 25 times the excess of the first `y` letters over `(43/25) y`. -/
def Ex (c : ℕ → ℕ) (y : ℕ) : ℤ := 25 * (P c y : ℤ) - 43 * y

lemma Ex_succ (c : ℕ → ℕ) (y : ℕ) : Ex c (y + 1) = Ex c y + (25 * (c y : ℤ) - 43) := by
  unfold Ex; rw [P_succ]; push_cast; ring

lemma Ex_sum (c : ℕ → ℕ) {x y : ℕ} (h : x ≤ y) :
    Ex c y = Ex c x + ∑ i ∈ Finset.Ico x y, (25 * (c i : ℤ) - 43) := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y h ih => rw [Ex_succ, ih, Finset.sum_Ico_succ_top h]; ring

section rd
variable {s : ℕ} {c : ℕ → ℕ} (h : Rd s c)
include h

lemma Ex_in_run (i : ℕ) {q : ℕ} (hq : q ≤ c i) :
    Ex c (P c i + q) = Ex c (P c i) + q * (25 * (c (P c i) : ℤ) - 43) := by
  induction q with
  | zero => simp
  | succ q ih => rw [← add_assoc, Ex_succ, ih (by omega), h.letter (by omega)]; push_cast; ring

lemma Ex_run (i : ℕ) :
    Ex c (P c (i + 1)) = Ex c (P c i) + c i * (25 * (c (P c i) : ℤ) - 43) := by
  rw [P_succ, Ex_in_run h i le_rfl]

lemma Ex_run_sum {a b : ℕ} (hab : a ≤ b) : Ex c (P c b) = Ex c (P c a) +
    ∑ i ∈ Finset.Ico a b, (c i : ℤ) * (25 * (c (P c i) : ℤ) - 43) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [Ex_run h, ih, Finset.sum_Ico_succ_top hb]; ring

end rd

lemma card_even (a b : ℕ) : (b : ℤ) - a - 1 ≤
    2 * ∑ i ∈ Finset.Ico a b, (if i % 2 = 0 then (1 : ℤ) else 0) := by
  rcases Nat.le_total b a with h | h
  · rw [Finset.Ico_eq_empty (by omega)]; simp; omega
  have key : (b : ℤ) - a - (if (b + a) % 2 = 0 then 0 else 1) ≤
      2 * ∑ i ∈ Finset.Ico a b, (if i % 2 = 0 then (1 : ℤ) else 0) ∧
      (a % 2 = 0 → (b : ℤ) - a + (if (b + a) % 2 = 0 then 0 else 1) ≤
      2 * ∑ i ∈ Finset.Ico a b, (if i % 2 = 0 then (1 : ℤ) else 0)) := by
    induction b, h using Nat.le_induction with
    | base =>
      have e : (a + a) % 2 = 0 := by omega
      simp [e]
    | succ b hb ih =>
      rw [Finset.sum_Ico_succ_top hb]
      obtain ⟨h1, h2⟩ := ih
      constructor
      · by_cases ha : a % 2 = 0
        · have := h2 ha
          push_cast; split_ifs at * <;> omega
        · push_cast; split_ifs at * <;> omega
      · intro ha
        have := h2 ha
        push_cast; split_ifs at * <;> omega
  have := key.1
  split_ifs at this <;> omega

/-- The number of letters `Q` in `[x, y)`. -/
def nQ (s : ℕ) (c : ℕ → ℕ) (x y : ℕ) : ℕ :=
  ((Finset.Ico x y).filter fun i => c i = 2 ^ s + 1).card

/-- Compulsory indices: forced or marked. -/
def Cp (p : Pr) (c : ℕ → ℕ) (i : ℕ) : Prop := Sv c p.u i ∨ ∃ t ≤ p.s - 1, ∃ k, Mk p c k t i

/-- Discretionary runs of value `Q`. -/
def Ds (p : Pr) (c : ℕ → ℕ) (i : ℕ) : Prop :=
  c (P c i) = 2 ^ p.s + 1 ∧ ¬ Cp p c i ∧ p.b₀ ≤ i

open Classical in
/-- The number of compulsory indices in `[a, b)`. -/
noncomputable def nC (p : Pr) (c : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter fun i => Cp p c i).card

/-- The runs meeting an interval of `M` cuts lie in an interval of `M + 1` indices, and each has
at most `Q` letters. -/
lemma card_letters {s : ℕ} {c : ℕ → ℕ} (h : Rd s c) (hs : 1 ≤ s) (x y : ℕ) (R : ℕ → Prop) :
    ∃ l, ∀ T : Finset ℕ, (∀ z ∈ T, x ≤ z ∧ z < y ∧ ∃ i, P c i ≤ z ∧ z < P c (i + 1) ∧ R i) →
      ∀ U : Finset ℕ, (∀ i ∈ Finset.Ico l (l + (y - x) + 1), R i → i ∈ U) →
      T.card ≤ (2 ^ s + 1) * U.card := by
  classical
  obtain ⟨l, -, l1, l2⟩ := exists_par h.pos x
  refine ⟨l, fun T hT U hU => ?_⟩
  choose f hf using fun z => exists_par h.pos z
  have hfT : ∀ z ∈ T, f z ∈ U := by
    intro z hz
    obtain ⟨z1, z2, i, i1, i2, i3⟩ := hT z hz
    obtain rfl : f z = i := par_unique h.pos (hf z).2.1 (hf z).2.2 i1 i2
    refine hU _ (Finset.mem_Ico.2 ⟨?_, ?_⟩) i3
    · have := (P_strictMono h.pos).lt_iff_lt.1 (l1.trans_lt (z1.trans_lt i2)); omega
    · by_contra hc
      have := P_add_ge h.pos (l + 1) (f z - (l + 1))
      rw [show l + 1 + (f z - (l + 1)) = f z by omega] at this
      omega
  refine (Finset.card_le_mul_card_image (f := f) T (2 ^ s + 1) fun i _ => ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card fun i hi => ?_))
  · refine (Finset.card_le_card (t := Finset.Ico (P c i) (P c (i + 1))) fun z hz => ?_).trans ?_
    · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_Ico.2 ⟨(hf z).2.1, (hf z).2.2⟩
    · rw [Nat.card_Ico, P_succ]; have := h.le_Q hs i; omega
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi; exact hfT z hz

/-- Parameters for the balanced word. -/
structure Bal (p : Pr) : Prop extends Good p where
  hs8 : 8 ≤ p.s
  hu' : 100 * ((p.s + 1) * (2 ^ p.s + 2) * ((2 ^ p.s + 1) ^ 2 + 1)) ≤ p.u
  hpol : p.pol = true

section bal
variable {p : Pr} (hp : Bal p) {θ : ℕ → Bool} {c : ℕ → ℕ} (h : Ws p θ c)
include hp

lemma q256 : (256 : ℤ) ≤ 2 ^ p.s := by
  have : (2 : ℤ) ^ 8 ≤ 2 ^ p.s := pow_le_pow_right₀ (by norm_num) hp.hs8
  linarith

/-- The additive constant of the compulsory count. -/
def C2 (p : Pr) : ℕ := (p.s + 1) * (2 ^ p.s + 4)

include h

lemma nC_le {a b : ℕ} (hab : a ≤ b) : 100 * (((2 : ℤ) ^ p.s + 1) ^ 2 + 1) * nC p c a b ≤
    (b - a) + 100 * (((2 : ℤ) ^ p.s + 1) ^ 2 + 1) * C2 p := by
  have h1 := card_comp hp.toGood h a (b - a)
  rw [show a + (b - a) = b by omega] at h1
  have h2 : nC p c a b ≤ cB p (b - a) := by
    unfold nC Cp; convert h1
  set m := (b - a) / (2 ^ p.s + 2 + p.u) with hm
  have h3 : m * (2 ^ p.s + 2 + p.u) ≤ b - a := Nat.div_mul_le_self _ _
  have h4 : cB p (b - a) = (p.s + 1) * (2 ^ p.s + 2) * m + C2 p := by
    unfold cB C2; rw [← hm]; ring
  rw [h4] at h2
  have h5 := Nat.mul_le_mul_right m hp.hu'
  have h6 : 100 * ((2 ^ p.s + 1) ^ 2 + 1) * nC p c a b ≤
      (b - a) + 100 * ((2 ^ p.s + 1) ^ 2 + 1) * C2 p := by
    calc _ ≤ 100 * ((2 ^ p.s + 1) ^ 2 + 1) * ((p.s + 1) * (2 ^ p.s + 2) * m + C2 p) :=
          Nat.mul_le_mul_left _ h2
      _ = 100 * ((p.s + 1) * (2 ^ p.s + 2) * ((2 ^ p.s + 1) ^ 2 + 1)) * m +
          100 * ((2 ^ p.s + 1) ^ 2 + 1) * C2 p := by ring
      _ ≤ _ := by
          have : p.u * m ≤ b - a := by
            refine le_trans ?_ h3; rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
          omega
  zify [hab] at h6; exact h6

/-- The provisional excess differs from the excess by one reserved run at most. -/
lemma Za_bounds (i : ℕ) : Za p c i ≤ Ex c (P c i) ∧
    Ex c (P c i) ≤ Za p c i + 25 * 2 ^ p.s * (2 ^ p.s + 1) := by
  classical
  have hs := hp.hs
  have e1 := Ex_run_sum h.1 (Nat.zero_le i)
  have e0 : Ex c (P c 0) = 0 := by simp [Ex]
  rw [e0, zero_add, ← Finset.range_eq_Ico] at e1
  have e2 : Ex c (P c i) - Za p c i =
      ∑ r ∈ Finset.range i, if Opn p c i r then 25 * ((c r : ℤ) * (c (P c r) - 1)) else 0 := by
    rw [e1]; unfold Za; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _
    split_ifs <;> ring
  have pos : ∀ r, (0 : ℤ) ≤ (c r : ℤ) * (c (P c r) - 1) := fun r => by
    have := h.1.pos (P c r)
    exact mul_nonneg (by positivity) (by omega)
  have up : ∀ r, (c r : ℤ) * (c (P c r) - 1) ≤ (2 ^ p.s + 1) * 2 ^ p.s := fun r => by
    have a := h.1.le_Q (by omega) r
    have b := h.1.le_Q (by omega) (P c r)
    have b' := h.1.pos (P c r)
    zify at a b b'
    exact mul_le_mul a (by linarith) (by linarith) (by positivity)
  have uniq : ∀ r < i, ∀ r' < i, Opn p c i r → Opn p c i r' → r = r' := by
    rintro r hr r' hr' ⟨k, a, b⟩ ⟨k', a', b'⟩
    have L := (Mk_spec hs hp.u1 h _ (by omega) k r a).lo
    have L' := (Mk_spec hs hp.u1 h _ (by omega) k' r' a').lo
    have m := it_mono h.1.pos p.d
    have x1 := m.lt_iff_lt.1 ((L.trans hr.le).trans_lt b')
    have x2 := m.lt_iff_lt.1 ((L'.trans hr'.le).trans_lt b)
    obtain rfl : k = k' := by omega
    exact Mk_fun _ _ _ _ a a'
  constructor
  · have : 0 ≤ Ex c (P c i) - Za p c i := by
      rw [e2]; apply Finset.sum_nonneg; intro r _
      split_ifs
      · have := pos r; linarith
      · rfl
    linarith
  · have : Ex c (P c i) - Za p c i ≤ 25 * 2 ^ p.s * (2 ^ p.s + 1) := by
      rw [e2]
      by_cases hex : ∃ r < i, Opn p c i r
      · obtain ⟨r, hr, ho⟩ := hex
        rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.2 hr) fun r' hr' hne => by
          rw [ite_eq_right]; intro ho'
          exact hne (uniq r' (Finset.mem_range.1 hr') r hr ho' ho)]
        rw [ite_eq_left ho]; have := up r; linarith
      · rw [Finset.sum_eq_zero fun r hr => by
          rw [ite_eq_right]; intro ho; exact hex ⟨r, Finset.mem_range.1 hr, ho⟩]
        positivity
    linarith

/-- A discretionary run is short and starts at a small excess. -/
lemma Ds_spec {i : ℕ} (hi : Ds p c i) : c i ≤ 2 ∧
    Ex c (P c i) < 25 * 2 ^ p.s * (2 ^ p.s + 1) := by
  rcases Q_cases hp.toGood h hi.2.2 hi.1 with a | a | ⟨-, a, b, -⟩
  · exact (hi.2.1 (Or.inl a)).elim
  · exact (hi.2.1 (Or.inr a)).elim
  · exact ⟨a, by have := (Za_bounds hp h i).2; linarith⟩

/-- An opportunity that was not taken has nonnegative excess before it. -/
lemma skip_spec {i : ℕ} (hi : p.b₀ ≤ i) (he : i % 2 = 0) (hc : ¬ Cp p c i) (h2 : c i ≤ 2)
    (h1 : c (P c i) = 1) : 0 ≤ Ex c (P c i) := by
  have hs := hp.hs
  refine le_trans ?_ (Za_bounds hp h i).1
  by_contra hZ
  push Not at hZ
  have a1 : ¬ i % 2 = 1 := by omega
  have a2 : ¬ i < p.b₀ := by omega
  have a0 : ¬ Sv c p.u i := fun e => hc (Or.inl e)
  have a3 : ¬ ∃ k t, t + 3 ≤ p.s ∧ Mk p c k t i := by
    rintro ⟨k, t, ht, hm⟩; exact hc (Or.inr ⟨t, by omega, k, hm⟩)
  have a4 : ¬ ∃ k, Mk p c k (p.s - 2) i := by
    rintro ⟨k, hm⟩; exact hc (Or.inr ⟨_, by omega, k, hm⟩)
  have a5 : ¬ ∃ k, Mk p c k (p.s - 1) i := by
    rintro ⟨k, hm⟩; exact hc (Or.inr ⟨_, by omega, k, hm⟩)
  have a6 : p.pol = true ∧ c i ≤ 2 ∧ Za p c i < 0 := ⟨hp.hpol, h2, hZ⟩
  rw [h.2] at h1
  unfold dec at h1
  simp only [a1, a2, a0, a3, a4, a5, ite_false] at h1
  rw [ite_eq_left a6] at h1
  have := Nat.two_pow_pos p.s
  omega

/-- The first invariant of (4.5) up to `n`. -/
def I1 (p : Pr) (c : ℕ → ℕ) (κ : ℤ) (n : ℕ) : Prop :=
  ∀ x y, x ≤ y → y ≤ n → 5 * 2 ^ p.s * (nQ p.s c x y : ℤ) ≤ 4 * (y - x) + 5 * κ

omit hp h in
lemma nQ_eq (a b : ℕ) : (nQ p.s c a b : ℤ) =
    ∑ i ∈ Finset.Ico a b, (if c i = 2 ^ p.s + 1 then (1 : ℤ) else 0) := by
  unfold nQ; rw [Finset.card_filter]; push_cast; rfl

open Classical in
omit hp h in
lemma nC_eq (a b : ℕ) : (nC p c a b : ℤ) =
    ∑ i ∈ Finset.Ico a b, (if Cp p c i then (1 : ℤ) else 0) := by
  unfold nC; rw [Finset.card_filter]; push_cast; rfl

/-- The excess does not fall much on a stretch where every opportunity is taken. -/
lemma low_seg {κ : ℤ} {a i : ℕ} (_ha : p.b₀ ≤ a) (hai : a ≤ i) (hI : I1 p c κ i)
    (hn : ∀ l, a ≤ l → l < i → ¬ (l % 2 = 0 ∧ ¬ Cp p c l ∧ c l ≤ 2 ∧ c (P c l) = 1)) :
    4 * Ex c (P c a) - 77 * κ - 3 * 2 ^ p.s - 5 * 2 ^ p.s * C2 p ≤ 4 * Ex c (P c i) := by
  classical
  have hq := q256 hp
  set q : ℤ := 2 ^ p.s with hqd
  have per : ∀ l ∈ Finset.Ico a i, -144 - 77 * q * (if c l = 2 ^ p.s + 1 then (1 : ℤ) else 0) +
      5 * q * ((if l % 2 = 0 then (1 : ℤ) else 0) - (if Cp p c l then (1 : ℤ) else 0)) ≤
      4 * ((c l : ℤ) * (25 * (c (P c l) : ℤ) - 43)) := by
    intro l hl
    obtain ⟨l1, l2⟩ := Finset.mem_Ico.1 hl
    have hc1 : (1 : ℤ) ≤ c l := by exact_mod_cast h.1.pos l
    rcases Nat.mod_two_eq_zero_or_one l with e | e
    · rcases h.1.even l e with e1 | e1
      · rw [e1]
        by_cases hC : Cp p c l
        · rcases h.1.vals l with e2 | e2 | e2
          · simp only [e, hC, e2, ite_true]; split_ifs <;> push_cast <;> linarith
          · simp only [e, hC, e2, ite_true]; split_ifs <;> push_cast <;> linarith
          · simp only [e, hC, e2, ite_true]; push_cast; linarith
        · have : ¬ c l ≤ 2 := fun e3 => hn l l1 l2 ⟨e, hC, e3, e1⟩
          have e2 : c l = 2 ^ p.s + 1 := by rcases h.1.vals l with e2 | e2 | e2 <;> omega
          simp only [e, hC, e2, ite_true, ite_false]; push_cast; linarith
      · rw [e1]
        have : (25 * ((2 ^ p.s + 1 : ℕ) : ℤ) - 43) = 25 * q - 18 := by push_cast; ring
        rw [this]
        have h3 : 25 * q - 18 ≤ (c l : ℤ) * (25 * q - 18) := by nlinarith
        split_ifs <;> linarith
    · rw [h.1.odd l e]
      have : ¬ l % 2 = 0 := by omega
      simp only [this, ite_false]
      split_ifs <;> push_cast <;> linarith
  have hsum := Finset.sum_le_sum per
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← nQ_eq, ← nC_eq, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, Nat.cast_sub hai] at hsum
  have h1 := Ex_run_sum h.1 hai
  have h2 := card_even a i
  have h3 := hI a i hai le_rfl
  have h4 := nC_le hp h hai
  rw [← hqd] at h3 h4
  have hM : (0 : ℤ) ≤ i - a := by have : (a : ℤ) ≤ i := by exact_mod_cast hai
                                  linarith
  have h5 : 100 * (q * nC p c a i) ≤ (i - a) + 100 * (q * C2 p) := by
    -- divide by ((q+1)^2+1)/q
    by_contra hc
    push Not at hc
    have h6 : (((q : ℤ) + 1) ^ 2 + 1) * ((i - a) + 100 * (q * C2 p)) <
        (((q : ℤ) + 1) ^ 2 + 1) * (100 * (q * nC p c a i)) :=
      mul_lt_mul_of_pos_left hc (by positivity)
    have h7 := mul_le_mul_of_nonneg_left h4 (show (0 : ℤ) ≤ q by linarith)
    have h8 : q * ((i : ℤ) - a) ≤ ((q + 1) ^ 2 + 1) * (i - a) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hM
    nlinarith
  have h9 : 256 * ((i : ℤ) - a) ≤ q * (i - a) := mul_le_mul_of_nonneg_right hq hM
  have h10 := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ 5 * q by linarith)
  nlinarith

/-- A lower bound for the excess at the run starts up to `n`. -/
lemma low {κ : ℤ} (hκ : 0 ≤ κ) {n : ℕ} (hI : I1 p c κ n) {i : ℕ} (hi : i ≤ n) :
    -77 * κ - (172 * P c p.b₀ + 144 + 3 * 2 ^ p.s + 5 * 2 ^ p.s * C2 p) ≤ 4 * Ex c (P c i) := by
  classical
  have hq := q256 hp
  have hC : (0 : ℤ) ≤ 5 * 2 ^ p.s * C2 p := by positivity
  have hI' : I1 p c κ i := fun x y a b => hI x y a (b.trans hi)
  have ex_ge : ∀ y : ℕ, -43 * (y : ℤ) ≤ Ex c y := by
    intro y; unfold Ex
    have : (0 : ℤ) ≤ P c y := by positivity
    linarith
  rcases Nat.lt_or_ge i p.b₀ with hb | hb
  · have a1 := ex_ge (P c i)
    have a2 : (P c i : ℤ) ≤ P c p.b₀ := by exact_mod_cast P_mono h.1.pos hb.le
    linarith
  set Sk : ℕ → Prop := fun l => p.b₀ ≤ l ∧ l % 2 = 0 ∧ ¬ Cp p c l ∧ c l ≤ 2 ∧ c (P c l) = 1 with hSk
  by_cases hex : ∃ j < i, Sk j
  · obtain ⟨j0, hj0, hs0⟩ := hex
    set j := Nat.findGreatest Sk (i - 1) with hj
    have j1 : Sk j := Nat.findGreatest_spec (P := Sk) (show j0 ≤ i - 1 by omega) hs0
    have j2 : j ≤ i - 1 := Nat.findGreatest_le _
    have j3 := skip_spec hp h j1.1 j1.2.1 j1.2.2.1 j1.2.2.2.1 j1.2.2.2.2
    have j4 := Ex_run h.1 j
    rw [j1.2.2.2.2] at j4
    have j5 : (c j : ℤ) ≤ 2 := by exact_mod_cast j1.2.2.2.1
    have := low_seg hp h (a := j + 1) (by have := j1.1; omega) (by omega) hI' fun l l1 l2 l3 =>
      Nat.findGreatest_is_greatest (P := Sk) (show j < l by omega) (by omega)
        ⟨by have := j1.1; omega, l3⟩
    have a3 : (0 : ℤ) ≤ P c p.b₀ := by positivity
    push_cast at j4
    linarith
  · have := low_seg hp h (a := p.b₀) le_rfl hb hI' fun l l1 l2 l3 => hex ⟨l, l2, l1, l3⟩
    have a1 := ex_ge (P c p.b₀)
    linarith

/-- The constant of the first invariant. -/
def kap (p : Pr) (c : ℕ → ℕ) : ℤ :=
  172 * P c p.b₀ + 1000 + 100 * 2 ^ p.s * (2 ^ p.s + 1) + 5 * 2 ^ p.s * (2 ^ p.s + 2) * C2 p

/-- The letters `Q` after the last discretionary run come from compulsory runs. -/
lemma tail_count {t : Option ℕ} {z y : ℕ} (hzy : z ≤ y) (ht : ∀ i ∈ t, c i ≤ 2)
    (hl : ∀ i, Ds p c i → P c i < y → z < P c (i + 1) → i ∈ t) :
    100 * (2 ^ p.s + 1) * (nQ p.s c z y : ℤ) ≤
      (y - z + 1) + 200 * (2 ^ p.s + 1) + 100 * ((2 ^ p.s + 1) * (2 ^ p.s + 2)) * C2 p := by
  classical
  have hs := hp.hs
  have hq := q256 hp
  obtain ⟨l, hl'⟩ := card_letters h.1 (by omega) z y (Cp p c)
  set T := (Finset.Ico z y).filter fun i => c i = 2 ^ p.s + 1 with hT
  set T1 := T.filter fun w => ∃ i ∈ t, P c i ≤ w ∧ w < P c (i + 1) with hT1
  set T2 := T.filter fun w => ¬ ∃ i ∈ t, P c i ≤ w ∧ w < P c (i + 1) with hT2
  have e1 : T.card = T1.card + T2.card := (Finset.card_filter_add_card_filter_not _).symm
  have b1 : T1.card ≤ 2 := by
    cases t with
    | none => simp [hT1]
    | some i =>
      refine (Finset.card_le_card (t := Finset.Ico (P c i) (P c (i + 1))) fun w hw => ?_).trans ?_
      · obtain ⟨-, j, hj, hw⟩ := Finset.mem_filter.1 hw
        simp only [Option.mem_def, Option.some.injEq] at hj
        subst hj; exact Finset.mem_Ico.2 hw
      · rw [Nat.card_Ico, P_succ]; have := ht i rfl; omega
  have b2 : T2.card ≤ (2 ^ p.s + 1) * nC p c l (l + (y - z) + 1) := by
    refine hl' T2 (fun w hw => ?_) _ fun i hi hc => Finset.mem_filter.2 ⟨hi, hc⟩
    obtain ⟨w1, w2⟩ := Finset.mem_filter.1 hw
    obtain ⟨w3, w4⟩ := Finset.mem_filter.1 w1
    obtain ⟨w5, w6⟩ := Finset.mem_Ico.1 w3
    obtain ⟨i, -, i1, i2⟩ := exists_par h.1.pos w
    refine ⟨w5, w6, i, i1, i2, ?_⟩
    by_contra hc
    rw [h.1.run i w i1 i2] at w4
    have hb : p.b₀ ≤ i := by
      by_contra hb
      rw [h.2, dec_early _ _ _ (by omega)] at w4
      have := pow_ge hs; omega
    exact w2 ⟨i, hl i ⟨w4, hc, hb⟩ (by omega) (by omega), i1, i2⟩
  have b3 := nC_le hp h (show l ≤ l + (y - z) + 1 by omega)
  have e2 : nQ p.s c z y = T1.card + T2.card := e1
  zify at b1 b2
  rw [e2]
  push_cast [hzy] at b3 ⊢
  set q : ℤ := 2 ^ p.s
  set N : ℤ := (nC p c l (l + (y - z) + 1) : ℤ)
  set K : ℤ := (C2 p : ℤ)
  have hz : (0 : ℤ) ≤ (y : ℤ) - z := by have : (z : ℤ) ≤ y := by exact_mod_cast hzy
                                        linarith
  have hN : (0 : ℤ) ≤ N := by positivity
  have hK : (0 : ℤ) ≤ K := by positivity
  -- multiply out
  have b4 : 100 * ((q + 1) ^ 2) * N ≤ (y - z + 1) + 100 * ((q + 1) ^ 2 + 1) * K := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left b2 (show (0 : ℤ) ≤ 100 * (q + 1) by linarith),
    mul_le_mul_of_nonneg_left b1 (show (0 : ℤ) ≤ 100 * (q + 1) by linarith)]

/-- The induction step for the first invariant. -/
lemma I1_step {n : ℕ} (hI : I1 p c (kap p c) n) : I1 p c (kap p c) (P c n) := by
  classical
  have hs := hp.hs
  have hq := q256 hp
  have hpos := h.1.pos
  have hκ : 0 ≤ kap p c := by unfold kap; positivity
  intro x y hxy hy
  -- the last discretionary run starting before `y`
  set S : ℕ → Prop := fun t => Ds p c t ∧ P c t < y with hS
  have hSy : ∀ t, S t → t ≤ y := fun t ht => (le_P hpos t).trans ht.2.le
  obtain ⟨t, z, z1, z2, ht, hl, hE⟩ : ∃ t : Option ℕ, ∃ z, x ≤ z ∧ z ≤ y ∧ (∀ i ∈ t, c i ≤ 2) ∧
      (∀ i, Ds p c i → P c i < y → z < P c (i + 1) → i ∈ t) ∧
      (z = x ∨ Ex c z < 25 * 2 ^ p.s * (2 ^ p.s + 1)) := by
    by_cases hex : ∃ t, S t
    · obtain ⟨t0, ht0⟩ := hex
      have t1 : S (Nat.findGreatest S y) := Nat.findGreatest_spec (hSy _ ht0) ht0
      set t := Nat.findGreatest S y with htd
      have t2 := Ds_spec hp h t1.1
      refine ⟨some t, max x (P c t), le_max_left _ _, max_le hxy t1.2.le, ?_, ?_, ?_⟩
      · intro i hi; simp only [Option.mem_def, Option.some.injEq] at hi; subst hi; exact t2.1
      · intro i hi hi' hz
        have i1 : i ≤ t := Nat.le_findGreatest (hSy i ⟨hi, hi'⟩) ⟨hi, hi'⟩
        have i2 : t < i + 1 := (P_strictMono hpos).lt_iff_lt.1 (lt_of_le_of_lt (le_max_right _ _) hz)
        simp only [Option.mem_def, Option.some.injEq]; omega
      · rcases le_total x (P c t) with e | e
        · right; rw [max_eq_right e]; exact t2.2
        · left; exact max_eq_left e
    · exact ⟨none, x, le_rfl, hxy, by simp, fun i hi hi' _ => (hex ⟨i, hi, hi'⟩).elim, Or.inl rfl⟩
  have c1 := tail_count hp h z2 ht hl
  have c2 : (nQ p.s c x y : ℤ) = nQ p.s c x z + nQ p.s c z y := by
    rw [nQ_eq, nQ_eq, nQ_eq, Finset.sum_Ico_consecutive _ z1 z2]
  -- the letters before `z`
  have c3 : 100 * 2 ^ p.s * (nQ p.s c x z : ℤ) ≤ 72 * (z - x) + 100 * 2 ^ p.s * (2 ^ p.s + 1) +
      77 * kap p c + (172 * P c p.b₀ + 144 + 3 * 2 ^ p.s + 5 * 2 ^ p.s * C2 p) +
      72 * (2 ^ p.s + 1) := by
    rcases hE with rfl | hE
    · simp only [nQ, Finset.Ico_self, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
        mul_zero, sub_self, zero_add]
      positivity
    · obtain ⟨l, -, l1, l2⟩ := exists_par hpos x
      have l3 : l ≤ n := by
        have := (P_strictMono hpos).le_iff_le.1 (l1.trans (hxy.trans hy)); exact this
      have l4 := low hp h hκ hI l3
      have l5 := Ex_in_run h.1 l (q := x - P c l) (by rw [P_succ] at l2; omega)
      rw [show P c l + (x - P c l) = x by omega] at l5
      have l6 : (x - P c l : ℕ) ≤ 2 ^ p.s + 1 := by
        rw [P_succ] at l2; have := h.1.le_Q (by omega) l; omega
      have l7 : -18 * (2 ^ p.s + 1 : ℤ) ≤ ((x - P c l : ℕ) : ℤ) * (25 * (c (P c l) : ℤ) - 43) := by
        have a1 : (1 : ℤ) ≤ c (P c l) := by exact_mod_cast hpos _
        have a2 : ((x - P c l : ℕ) : ℤ) ≤ 2 ^ p.s + 1 := by exact_mod_cast l6
        have a3 : (0 : ℤ) ≤ ((x - P c l : ℕ) : ℤ) := by positivity
        nlinarith
      have l8 := Ex_sum c z1
      have l9 : ∑ i ∈ Finset.Ico x z, (-18 + 25 * 2 ^ p.s *
          (if c i = 2 ^ p.s + 1 then (1 : ℤ) else 0)) ≤
          ∑ i ∈ Finset.Ico x z, (25 * (c i : ℤ) - 43) := by
        apply Finset.sum_le_sum; intro i _
        rcases h.1.vals i with e | e | e
        · have : ¬ (1 : ℕ) = 2 ^ p.s + 1 := by have := pow_ge hs; omega
          simp only [e, this, ite_false]; norm_num
        · have : ¬ (2 : ℕ) = 2 ^ p.s + 1 := by have := pow_ge hs; omega
          simp only [e, this, ite_false]; norm_num
        · simp only [e, ite_true]; push_cast; linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← nQ_eq, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Nat.cast_sub z1] at l9
      linarith
  have hK : (0 : ℤ) ≤ C2 p := by positivity
  have hz1 : (0 : ℤ) ≤ z - x := by have : (x : ℤ) ≤ z := by exact_mod_cast z1
                                   linarith
  have hz2 : (0 : ℤ) ≤ y - z := by have : (z : ℤ) ≤ y := by exact_mod_cast z2
                                   linarith
  have hn2 : (0 : ℤ) ≤ nQ p.s c z y := by positivity
  have c4 : 100 * 2 ^ p.s * (nQ p.s c z y : ℤ) ≤
      (y - z + 1) + 200 * (2 ^ p.s + 1) + 100 * ((2 ^ p.s + 1) * (2 ^ p.s + 2)) * C2 p := by linarith
  have hκd : kap p c = 172 * P c p.b₀ + 1000 + 100 * 2 ^ p.s * (2 ^ p.s + 1) +
    5 * 2 ^ p.s * (2 ^ p.s + 2) * C2 p := rfl
  have hPb : (0 : ℤ) ≤ P c p.b₀ := by positivity
  rw [c2]
  set q : ℤ := 2 ^ p.s
  set K : ℤ := (C2 p : ℤ)
  have d1 : 256 * q ≤ q * q := mul_le_mul_of_nonneg_right hq (by linarith)
  have d2 : 256 * (q * K) ≤ q * (q * K) := mul_le_mul_of_nonneg_right hq (by positivity)
  have d3 : 256 * K ≤ q * K := mul_le_mul_of_nonneg_right hq hK
  nlinarith

/-- **Display (4.5), first invariant**, for all intervals. -/
theorem I1_all (n : ℕ) : I1 p c (kap p c) n := by
  have hκ : 0 ≤ kap p c := by unfold kap; positivity
  induction n with
  | zero =>
    intro x y a b
    obtain rfl : y = 0 := by omega
    obtain rfl : x = 0 := by omega
    simp [nQ, hκ]
  | succ n ih =>
    have h1 := I1_step hp h ih
    rcases Nat.lt_or_ge n 2 with hn | hn
    · intro x y a b
      have b2 := hp.hb
      have : nQ p.s c x y = 0 := by
        unfold nQ; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi
        have := (Finset.mem_Ico.1 hi).2
        have h8 := pow_ge hp.hs
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [h.1.h0]; omega
        · rw [h.1.h1]; omega
      rw [this]; have : (x : ℤ) ≤ y := by exact_mod_cast a
      push_cast; linarith
    · intro x y a b
      exact h1 x y a (b.trans (h.1.lt_P hn))

/-- The excess is bounded below. -/
theorem Ex_low : ∃ V : ℤ, 0 ≤ V ∧ ∀ y, -V ≤ Ex c y := by
  have hs := hp.hs
  have hκ : 0 ≤ kap p c := by unfold kap; positivity
  refine ⟨77 * kap p c + (172 * P c p.b₀ + 144 + 3 * 2 ^ p.s + 5 * 2 ^ p.s * C2 p) +
    18 * (2 ^ p.s + 1), by positivity, fun y => ?_⟩
  obtain ⟨l, -, l1, l2⟩ := exists_par h.1.pos y
  have l4 := low hp h hκ (I1_all hp h l) le_rfl
  have l5 := Ex_in_run h.1 l (q := y - P c l) (by rw [P_succ] at l2; omega)
  rw [show P c l + (y - P c l) = y by omega] at l5
  have l6 : (y - P c l : ℕ) ≤ 2 ^ p.s + 1 := by
    rw [P_succ] at l2; have := h.1.le_Q (by omega) l; omega
  have l7 : -18 * (2 ^ p.s + 1 : ℤ) ≤ ((y - P c l : ℕ) : ℤ) * (25 * (c (P c l) : ℤ) - 43) := by
    have a1 : (1 : ℤ) ≤ c (P c l) := by exact_mod_cast h.1.pos _
    have a2 : ((y - P c l : ℕ) : ℤ) ≤ 2 ^ p.s + 1 := by exact_mod_cast l6
    have a3 : (0 : ℤ) ≤ ((y - P c l : ℕ) : ℤ) := by positivity
    nlinarith
  have : (0 : ℤ) ≤ 172 * P c p.b₀ + 144 + 3 * 2 ^ p.s + 5 * 2 ^ p.s * C2 p := by positivity
  linarith

/-- The excess does not rise much on a stretch without discretionary runs. -/
lemma up_seg {U V : ℤ} {a i : ℕ} (ha : p.b₀ ≤ a) (hai : a ≤ i) (hV : -V ≤ Ex c a) (hU : Ex c i ≤ U)
    (hn : ∀ l, a ≤ l → l < i → ¬ Ds p c l) :
    25 * Ex c (P c i) ≤ 25 * Ex c (P c a) + 7 * U + 7 * V + 313 +
      625 * ((2 ^ p.s + 1) ^ 2 + 1) * C2 p := by
  classical
  have hs := hp.hs
  have hq := q256 hp
  set q : ℤ := 2 ^ p.s with hqd
  have per : ∀ l ∈ Finset.Ico a i, (c l : ℤ) * (25 * (c (P c l) : ℤ) - 43) ≤
      7 * c l - 25 * (if l % 2 = 0 then (1 : ℤ) else 0) +
      25 * ((q + 1) ^ 2 + 1) * (if Cp p c l then (1 : ℤ) else 0) := by
    intro l hl
    obtain ⟨l1, l2⟩ := Finset.mem_Ico.1 hl
    have hc1 : (1 : ℤ) ≤ c l := by exact_mod_cast h.1.pos l
    have hc2 : (c l : ℤ) ≤ q + 1 := by
      rw [hqd]; exact_mod_cast h.1.le_Q (by omega) l
    have hsq : (0 : ℤ) ≤ 25 * ((q + 1) ^ 2 + 1) := by positivity
    rcases Nat.mod_two_eq_zero_or_one l with e | e
    · rcases h.1.even l e with e1 | e1
      · rw [e1]; simp only [e, ite_true]; split_ifs <;> push_cast <;> linarith
      · have hC : Cp p c l := by
          by_contra hC; exact hn l l1 l2 ⟨e1, hC, by omega⟩
        rw [e1]; simp only [e, hC, ite_true]
        push_cast; nlinarith
    · rw [h.1.odd l e]
      have : ¬ l % 2 = 0 := by omega
      simp only [this, ite_false]
      split_ifs <;> push_cast <;> linarith
  have hsum := Finset.sum_le_sum per
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← nC_eq] at hsum
  have h1 := Ex_run_sum h.1 hai
  have h2 := card_even a i
  have h4 := nC_le hp h hai
  have h5 : (∑ l ∈ Finset.Ico a i, (c l : ℤ)) = P c i - P c a := by
    have := Finset.sum_range_add_sum_Ico (fun l => (c l : ℤ)) hai
    unfold P; push_cast; linarith
  rw [h5] at hsum
  have hM : (0 : ℤ) ≤ i - a := by have : (a : ℤ) ≤ i := by exact_mod_cast hai
                                  linarith
  unfold Ex at hU hV
  rw [← hqd] at h4
  linarith

/-- The excess is bounded above. -/
theorem Ex_up : ∃ U : ℤ, 0 ≤ U ∧ ∀ y, Ex c y ≤ U := by
  classical
  have hs := hp.hs
  have hq := q256 hp
  have hpos := h.1.pos
  obtain ⟨V, hV0, hV⟩ := Ex_low hp h
  set R : ℤ := 7 * V + 313 + 625 * ((2 ^ p.s + 1) ^ 2 + 1) * C2 p with hR
  set A : ℤ := 25 * P c (P c p.b₀) + 25 * 2 ^ p.s * (2 ^ p.s + 1) + 50 * (2 ^ p.s + 1) with hA
  set B : ℤ := 25 * (2 ^ p.s + 1) * (2 ^ p.s + 1) with hB
  have hR0 : 0 ≤ R := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨25 * A + R + 25 * B, by positivity, ?_⟩
  set U := 25 * A + R + 25 * B with hUd
  -- one step: from the cut `l` to the run `l`
  have step : ∀ l, Ex c l ≤ U → 25 * Ex c (P c l) ≤ 25 * A + 7 * U + R := by
    intro l hl
    have hU0 : 0 ≤ U := by positivity
    have ex_le : ∀ y, Ex c y ≤ 25 * P c y := fun y => by unfold Ex; have : (0 : ℤ) ≤ y := by positivity
                                                         linarith
    rcases Nat.lt_or_ge l p.b₀ with hb | hb
    · have a1 := ex_le (P c l)
      have a2 : (P c (P c l) : ℤ) ≤ P c (P c p.b₀) := by exact_mod_cast P_mono hpos (P_mono hpos hb.le)
      have : (0 : ℤ) ≤ 25 * 2 ^ p.s * (2 ^ p.s + 1) + 50 * (2 ^ p.s + 1) := by positivity
      linarith
    by_cases hex : ∃ t < l, Ds p c t
    · obtain ⟨t0, ht0, hd0⟩ := hex
      have t1 : Ds p c (Nat.findGreatest (Ds p c) (l - 1)) :=
        Nat.findGreatest_spec (P := Ds p c) (show t0 ≤ l - 1 by omega) hd0
      have t2 : Nat.findGreatest (Ds p c) (l - 1) ≤ l - 1 := Nat.findGreatest_le _
      set t := Nat.findGreatest (Ds p c) (l - 1) with htd
      have t3 := Ds_spec hp h t1
      have t4 := Ex_run h.1 t
      rw [t1.1] at t4
      have t5 : (c t : ℤ) * (25 * ((2 ^ p.s + 1 : ℕ) : ℤ) - 43) ≤ 50 * (2 ^ p.s + 1) := by
        have a1 : (c t : ℤ) ≤ 2 := by exact_mod_cast t3.1
        push_cast; nlinarith
      have t6 := up_seg hp h (a := t + 1) (by have := t1.2.2; omega) (by omega) (hV _) hl
        fun j j1 j2 j3 => Nat.findGreatest_is_greatest (P := Ds p c) (show t < j by omega)
          (by omega) j3
      have : (0 : ℤ) ≤ 25 * P c (P c p.b₀) := by positivity
      linarith [t3.2]
    · have t6 := up_seg hp h (a := p.b₀) le_rfl hb (hV _) hl fun j _ j2 j3 => hex ⟨j, j2, j3⟩
      have a1 := ex_le (P c p.b₀)
      have : (0 : ℤ) ≤ 25 * 2 ^ p.s * (2 ^ p.s + 1) + 50 * (2 ^ p.s + 1) := by positivity
      linarith
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  rcases Nat.lt_or_ge y 3 with hy | hy
  · have a1 : (P c y : ℤ) ≤ P c (P c p.b₀) := by
      have b1 := hp.hb
      have b2 := P_mono hpos (P_mono hpos b1)
      have b3 : P c 3 ≤ P c (P c 2) := by rw [h.1.P2]
      exact_mod_cast (P_mono hpos hy.le).trans (b3.trans b2)
    have : Ex c y ≤ 25 * P c y := by unfold Ex; have : (0 : ℤ) ≤ y := by positivity
                                     linarith
    have : (0 : ℤ) ≤ 25 * 2 ^ p.s * (2 ^ p.s + 1) + 50 * (2 ^ p.s + 1) := by positivity
    linarith
  · obtain ⟨l, -, l1, l2⟩ := exists_par hpos y
    have l3 : l < y := by
      rcases Nat.lt_or_ge l 2 with e | e
      · omega
      · exact (h.1.lt_P e).trans_le l1
    have l4 := step l (ih l l3)
    have l5 := Ex_in_run h.1 l (q := y - P c l) (by rw [P_succ] at l2; omega)
    rw [show P c l + (y - P c l) = y by omega] at l5
    have l6 : (y - P c l : ℕ) ≤ 2 ^ p.s + 1 := by
      rw [P_succ] at l2; have := h.1.le_Q (by omega) l; omega
    have l7 : ((y - P c l : ℕ) : ℤ) * (25 * (c (P c l) : ℤ) - 43) ≤ B := by
      have a1 : (c (P c l) : ℤ) ≤ 2 ^ p.s + 1 := by exact_mod_cast h.1.le_Q (by omega) _
      have a2 : ((y - P c l : ℕ) : ℤ) ≤ 2 ^ p.s + 1 := by exact_mod_cast l6
      have a3 : (0 : ℤ) ≤ ((y - P c l : ℕ) : ℤ) := by positivity
      rw [hB]; nlinarith
    linarith

/-- **Display (4.6)**: the excess is bounded, for all cuts. -/
theorem balance : ∃ C : ℕ, ∀ y, |Ex c y| ≤ C := by
  obtain ⟨V, hV0, hV⟩ := Ex_low hp h
  obtain ⟨U, hU0, hU⟩ := Ex_up hp h
  refine ⟨(U + V).toNat, fun y => ?_⟩
  rw [Int.toNat_of_nonneg (by linarith), abs_le]
  exact ⟨by linarith [hV y], by linarith [hU y]⟩

end bal

end SR
end Kol
