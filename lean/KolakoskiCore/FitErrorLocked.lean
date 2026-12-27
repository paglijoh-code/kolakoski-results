/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.NoAffineTrendMain
import KolakoskiCore.FitErrorMoving

/-!
# fit-error-rate §4: the locked branch

Under a lock (`OnePhase L`), there are `c > 0` and `N₀` with `R_N(f) + V_N(f) ≥ c·log₂ N` for all
`N ≥ N₀` and every trend `f` (the note's (7)), modulo [CH] Proposition 5.1 (`CHDensity`, the mean
letter of long factors of `K`); Step 8 is `Kol.HM.no_pisot_in_band`.

* §4.1: the two returns `c₁ < c₂` of `two_returns`; every occurrence `x` of the window carries the
  choices `seqR x σ`, and on the copy of `τⁿ(w)` at `x` the sign choices give
  `Σ_{j<k} |d_{hj+s+1} − β d_{hj+s}| ≤ 4C` when every interval of the copy deviates by at most `2C`
  from the slope `β` (`sum_e_le`).
* §4.2: a window `[A_k, A_{k+8})` of small variation (pigeonhole), and inside it, for each residue
  `s`, a copy of depth `hm + s` whose own variation is at most `2^{m−k}` times that of the window
  (`halving`); the slope `b_s` is the first increment of `f` on that copy (`finite_locked`).
* §4.3: `moving_slope` (`FitErrorMoving.lean`), applied per residue with the annihilator
  `charpoly (Mᴴ)` of the integer sequence `d`.
* §4.4: `d_{n+1} − b d_n → 0`, the band from [CH], then Step 7 and the narrow [HM] as in
  no-affine-trend.
-/

namespace Kol.FER

open Kol Kol.NAT Finset Filter Topology Matrix

local notation "S" => Pisot.shift

/-! ### Interval sums, slopes and the displacement bound -/

/-- Interval sums `Σ_{lo ≤ i < hi} g i`. -/
def ivs (g : ℕ → ℝ) (lo hi : ℕ) : ℝ := ∑ i ∈ Ico lo hi, g i

lemma ivs_nonneg {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (lo hi : ℕ) : 0 ≤ ivs g lo hi :=
  sum_nonneg fun i _ => hg i

lemma ivs_mono {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) {lo lo' hi' hi : ℕ} (h1 : lo ≤ lo')
    (h3 : hi' ≤ hi) : ivs g lo' hi' ≤ ivs g lo hi :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico h1 h3) fun i _ _ => hg i

lemma ivs_add (g : ℕ → ℝ) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    ivs g a b + ivs g b c = ivs g a c :=
  sum_Ico_consecutive g h1 h2

lemma ivs_succ (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) : ivs g a (b + 1) = ivs g a b + g b :=
  sum_Ico_succ_top h g

lemma ivs_two {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) {lo a b c d hi : ℕ} (h1 : lo ≤ a) (h2 : a ≤ b)
    (h3 : b ≤ c) (h4 : c ≤ d) (h5 : d ≤ hi) : ivs g a b + ivs g c d ≤ ivs g lo hi := by
  have e1 := ivs_add g h2 h3
  have e2 := ivs_add g (h2.trans h3) h4
  have m : ivs g a d ≤ ivs g lo hi := ivs_mono hg h1 h5
  have := ivs_nonneg hg b c
  linarith

/-- First differences of a trend. -/
def slp (f : ℕ → ℝ) (i : ℕ) : ℝ := f (i + 1) - f i

/-- Sizes of second differences. -/
def sec2 (f : ℕ → ℝ) (i : ℕ) : ℝ := |slp f (i + 1) - slp f i|

lemma sec2_nonneg (f : ℕ → ℝ) (i : ℕ) : 0 ≤ sec2 f i := abs_nonneg _

lemma slope_diff (f : ℕ → ℝ) {x y : ℕ} (h : x ≤ y) : |slp f y - slp f x| ≤ ivs (sec2 f) x y := by
  induction y, h using Nat.le_induction with
  | base => simp [ivs]
  | succ y hxy ih =>
    rw [ivs_succ _ hxy]
    calc |slp f (y + 1) - slp f x| = |(slp f (y + 1) - slp f y) + (slp f y - slp f x)| := by
          ring_nf
      _ ≤ |slp f (y + 1) - slp f y| + |slp f y - slp f x| := abs_add_le _ _
      _ ≤ ivs (sec2 f) x y + sec2 f y := by rw [sec2]; linarith

lemma slope_close (f : ℕ → ℝ) {lo hi x y : ℕ} (hx : lo ≤ x) (hy : lo ≤ y) (hx' : x ≤ hi)
    (hy' : y ≤ hi) : |slp f x - slp f y| ≤ ivs (sec2 f) lo hi := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm]; exact (slope_diff f h).trans (ivs_mono (sec2_nonneg f) hx hy')
  · exact (slope_diff f h).trans (ivs_mono (sec2_nonneg f) hy hx')

/-- **Displacement.** `f` stays within `(x − lo)·var` of the line through `f lo` with slope the
first increment at `lo`. -/
lemma displacement (f : ℕ → ℝ) {lo x : ℕ} (h : lo ≤ x) :
    |f x - f lo - ((x : ℝ) - lo) * slp f lo| ≤ ((x : ℝ) - lo) * ivs (sec2 f) lo x := by
  induction x, h using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    have hs := slope_diff f hx
    have hx' : (lo : ℝ) ≤ x := by exact_mod_cast hx
    have hn := sec2_nonneg f x
    have hv := ivs_nonneg (sec2_nonneg f) lo x
    have e : f (x + 1) - f lo - (((x + 1 : ℕ) : ℝ) - lo) * slp f lo =
        (f x - f lo - ((x : ℝ) - lo) * slp f lo) + (slp f x - slp f lo) := by
      simp only [slp]; push_cast; ring
    rw [e, ivs_succ _ hx]
    calc _ ≤ |f x - f lo - ((x : ℝ) - lo) * slp f lo| + |slp f x - slp f lo| := abs_add_le _ _
      _ ≤ ((x : ℝ) - lo) * ivs (sec2 f) lo x + ivs (sec2 f) lo x := add_le_add ih hs
      _ ≤ (((x + 1 : ℕ) : ℝ) - lo) * (ivs (sec2 f) lo x + sec2 f x) := by push_cast; nlinarith

/-- On a copy `[lo, hi]`, a range bound `R` for `P − f` and the displacement bound give
`|Δ(u, v)| ≤ R + 2δ` for the slope `slp f lo`, with `δ = (hi − lo)·var[lo, hi)`. -/
lemma Dv_copy (f : ℕ → ℝ) {R : ℝ} {N lo hi u v : ℕ}
    (hR : ∀ u v, u ≤ N → v ≤ N → |((P v : ℝ) - f v) - ((P u : ℝ) - f u)| ≤ R)
    (hlo : lo ≤ u) (huv : u ≤ v) (hv : v ≤ hi) (hN : hi ≤ N) :
    |Dv (slp f lo) u v| ≤ R + 2 * (((hi : ℝ) - lo) * ivs (sec2 f) lo hi) := by
  have hb : ∀ z, lo ≤ z → z ≤ hi →
      ((z : ℝ) - lo) * ivs (sec2 f) lo z ≤ ((hi : ℝ) - lo) * ivs (sec2 f) lo hi := by
    intro z h1 h2
    have : (z : ℝ) ≤ hi := by exact_mod_cast h2
    have : (lo : ℝ) ≤ z := by exact_mod_cast h1
    exact mul_le_mul (by linarith) (ivs_mono (sec2_nonneg f) le_rfl h2)
      (ivs_nonneg (sec2_nonneg f) _ _) (by linarith)
  have e : Dv (slp f lo) u v = (((P v : ℝ) - f v) - ((P u : ℝ) - f u)) +
      ((f v - f lo - ((v : ℝ) - lo) * slp f lo) - (f u - f lo - ((u : ℝ) - lo) * slp f lo)) := by
    unfold Dv; ring
  rw [e, abs_le]
  have h1 := abs_le.1 (hR u v (by omega) (by omega))
  have h2 := abs_le.1 ((displacement f hlo).trans (hb u hlo (huv.trans hv)))
  have h3 := abs_le.1 ((displacement f (hlo.trans huv)).trans (hb v (hlo.trans huv) hv))
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### Growth of `P` -/

lemma P_gap_two {x y : ℕ} (h : x ≤ y) : P y - P x ≤ 2 * (y - x) := by
  have e := P_sub_seg h
  have := valsum_le (seg x y)
  rw [length_seg] at this; omega

lemma Pn_gap_two (n : ℕ) {x y : ℕ} (h : x ≤ y) : Pn n y - Pn n x ≤ 2 ^ n * (y - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Pn_succ, Pn_succ, pow_succ]
    calc _ ≤ 2 * (Pn n y - Pn n x) := P_gap_two (Pn_mono n h)
      _ ≤ 2 * (2 ^ n * (y - x)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma Pn_zero (n : ℕ) : Pn n 0 = 0 := Function.iterate_fixed P_zero n

lemma Pn_le (n x : ℕ) : Pn n x ≤ 2 ^ n * x := by
  have := Pn_gap_two n (Nat.zero_le x); rw [Pn_zero] at this; simpa using this

lemma P_ge (x : ℕ) : x + x / 3 ≤ P x := by
  have := Kol.FC.run_grow 0 x; simpa [P_zero] using this

lemma Pn4_ge {x : ℕ} (hx : 12 ≤ x) : 2 * x ≤ Pn 4 x := by
  have h1 := P_ge x
  have h2 := P_ge (P x)
  have h3 := P_ge (P (P x))
  have h4 := P_ge (P (P (P x)))
  show 2 * x ≤ P (P (P (P x)))
  omega

lemma Pn_growth (t : ℕ) {x : ℕ} (hx : 12 ≤ x) : 2 ^ t * x ≤ Pn (4 * t) x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 4 * (t + 1) = 4 + 4 * t by ring, Pn_add, pow_succ]
    have := Pn4_ge (show 12 ≤ Pn (4 * t) x from le_trans hx (le_P_iter _ _))
    calc 2 ^ t * 2 * x = 2 * (2 ^ t * x) := by ring
      _ ≤ 2 * Pn (4 * t) x := by omega
      _ ≤ _ := this

/-! ### The trend measures -/

/-- `R_N(f)`: the range of `P − f` on cuts `0, …, N`. -/
noncomputable def RN (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (range (N + 1)).sup' ⟨0, mem_range.2 (Nat.succ_pos N)⟩ (fun x => (P x : ℝ) - f x) -
    (range (N + 1)).inf' ⟨0, mem_range.2 (Nat.succ_pos N)⟩ (fun x => (P x : ℝ) - f x)

/-- `V_N(f) = Σ_{i=1}^{N−1} |f(i+1) − 2 f(i) + f(i−1)|`. -/
def VN (N : ℕ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ Ico 1 N, |f (i + 1) - 2 * f i + f (i - 1)|

lemma abs_le_RN {N u v : ℕ} (f : ℕ → ℝ) (hu : u ≤ N) (hv : v ≤ N) :
    |((P v : ℝ) - f v) - ((P u : ℝ) - f u)| ≤ RN N f := by
  have mu : u ∈ range (N + 1) := mem_range.2 (by omega)
  have mv : v ∈ range (N + 1) := mem_range.2 (by omega)
  have a1 := le_sup' (fun x => (P x : ℝ) - f x) mu
  have a2 := le_sup' (fun x => (P x : ℝ) - f x) mv
  have b1 := inf'_le (fun x => (P x : ℝ) - f x) mu
  have b2 := inf'_le (fun x => (P x : ℝ) - f x) mv
  rw [RN, abs_le]
  constructor <;> linarith

lemma RN_nonneg (N : ℕ) (f : ℕ → ℝ) : 0 ≤ RN N f :=
  (abs_nonneg _).trans (abs_le_RN f (Nat.zero_le N) (Nat.zero_le N))

lemma VN_eq (N : ℕ) (f : ℕ → ℝ) : VN N f = ivs (sec2 f) 0 (N - 1) := by
  rcases N with _ | N
  · simp [VN, ivs]
  · rw [VN, ivs, Nat.add_sub_cancel, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
      Nat.add_sub_cancel, Nat.sub_zero]
    refine sum_congr rfl fun i _ => ?_
    simp only [sec2, slp]
    rw [show 1 + i - 1 = i by omega, show 1 + i = i + 1 by ring, zero_add]
    ring_nf

/-! ### The annihilator of a matrix sequence -/

lemma annihilate {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (y c : ι → ℤ) :
    Polynomial.aeval S (M.charpoly.map (Int.castRingHom ℂ))
      (fun n => ((y ⬝ᵥ (M ^ n) *ᵥ c : ℤ) : ℂ)) = 0 := by
  set p := M.charpoly
  have hdeg : (p.map (Int.castRingHom ℂ)).natDegree < p.natDegree + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ))]
    omega
  funext n
  rw [Pisot.aeval_shift_apply _ hdeg]
  have hcp : Polynomial.aeval M p = 0 := Matrix.aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range] at hcp
  have key : ∑ i ∈ range (p.natDegree + 1), p.coeff i * (y ⬝ᵥ (M ^ (n + i)) *ᵥ c) = 0 := by
    have : y ⬝ᵥ (M ^ n * ∑ i ∈ range (p.natDegree + 1), p.coeff i • M ^ i) *ᵥ c = 0 := by
      rw [hcp]; simp
    rw [Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, pow_add, smul_eq_mul]
  have := congrArg (fun z : ℤ => (z : ℂ)) key
  push_cast at this
  simpa [Polynomial.coeff_map] using this

/-! ### Residues -/

lemma tendsto_of_residues (e : ℕ → ℝ) {h : ℕ} (hh : 0 < h)
    (H : ∀ s < h, Tendsto (fun i => e (h * i + s)) atTop (𝓝 0)) : Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hall : ∀ᶠ i in atTop, ∀ s ∈ range h, e (h * i + s) ∈ Metric.ball (0 : ℝ) ε :=
    (eventually_all_finset _).2 fun s hs =>
      (H s (mem_range.1 hs)).eventually (Metric.ball_mem_nhds 0 hε)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hall
  refine ⟨h * J, fun n hn => ?_⟩
  have hd := Nat.div_add_mod n h
  have hi : J ≤ n / h := (Nat.le_div_iff_mul_le hh).2 (by rw [mul_comm]; exact hn)
  have := hJ (n / h) hi (n % h) (mem_range.2 (Nat.mod_lt n hh))
  rw [hd] at this
  exact this

/-! ### §4.1 and §4.2 on `K` -/

section Locked

variable {L : ℕ} (hL : 0 < L) (h3 : OnePhase L) {a h c₁ c₂ : ℕ}
  (hc₁ : Pn h a ≤ c₁) (h12 : c₁ < c₂) (hc₂ : c₂ < Pn h (a + 1))
  (hw₁ : win L c₁ = win L a) (hw₂ : win L c₂ = win L a)
include hL h3 hc₁ h12 hc₂ hw₁ hw₂

/-- The positions reached from an occurrence `x` by a sequence of choices. -/
def seqR (h a c₁ c₂ x : ℕ) (σ : ℕ → Bool) : ℕ → ℕ
  | 0 => x
  | j + 1 => Pn h (seqR h a c₁ c₂ x σ j) + off h a c₁ c₂ (σ j)

omit hw₁ hw₂ in
lemma off_lt_occ {x : ℕ} (hx : win L x = win L a) (b : Bool) :
    off h a c₁ c₂ b < Pn h (x + 1) - Pn h x := by
  have := (agw_occ (h := h) hL h3 hx).1
  have := off_lt hc₁ h12 hc₂ b
  omega

lemma seqR_win {x : ℕ} (hx : win L x = win L a) (σ : ℕ → Bool) (j : ℕ) :
    win L (seqR h a c₁ c₂ x σ j) = win L a := by
  induction j with
  | zero => exact hx
  | succ j ih => exact occ hL h3 hc₁ h12 hc₂ hw₁ hw₂ ih (σ j)

lemma seqR_bounds {x : ℕ} (hx : win L x = win L a) (σ : ℕ → Bool) (j : ℕ) :
    Pn (h * j) x ≤ seqR h a c₁ c₂ x σ j ∧ seqR h a c₁ c₂ x σ j < Pn (h * j) (x + 1) := by
  induction j with
  | zero => simp [seqR]
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hl := off_lt_occ hL h3 hc₁ h12 hc₂ (seqR_win hL h3 hc₁ h12 hc₂ hw₁ hw₂ hx σ j) (σ j)
    have hm := Pn_mono h (show seqR h a c₁ c₂ x σ j + 1 ≤ Pn (h * j) (x + 1) from ih2)
    have hm' := Pn_mono h (show seqR h a c₁ c₂ x σ j ≤ seqR h a c₁ c₂ x σ j + 1 by omega)
    rw [seqR, show h * (j + 1) = h + h * j by ring, Pn_add, Pn_add]
    constructor
    · exact le_trans (Pn_mono h ih1) (Nat.le_add_right _ _)
    · omega

/-- **Telescoping** from an occurrence `x`. -/
lemma Dv_seqR {x : ℕ} (hx : win L x = win L a) (β : ℝ) (σ : ℕ → Bool) (k : ℕ) : ∀ s,
    Dv β (Pn (h * k + s) x) (Pn s (seqR h a c₁ c₂ x σ k)) =
      ∑ j ∈ range k, G β h a c₁ c₂ (h * (k - 1 - j) + s) (σ j) := by
  induction k with
  | zero => intro s; simp [seqR, Dv_self]
  | succ k ih =>
    intro s
    rw [Dv_add β _ (Pn (s + h) (seqR h a c₁ c₂ x σ k)),
      show h * (k + 1) + s = h * k + (s + h) by ring, ih (s + h), sum_range_succ]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      congr 1
      rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, Nat.mul_succ]; ring
    · rw [show k + 1 - 1 - k = 0 by omega, Nat.mul_zero, Nat.zero_add, seqR, Pn_add, G]
      exact Dv_indep hL h3 hc₁ h12 hc₂ (seqR_win hL h3 hc₁ h12 hc₂ hw₁ hw₂ hx σ k) (σ k) s β

/-- **(8) on one copy.** If every interval of the copy of `τ^{hk+s}(w)` at the occurrence `x`
deviates from the slope `β` by at most `2C`, then `Σ_{j<k} |Δ(Pʲ c₁, Pʲ c₂)| ≤ 4C` over
`j ≡ s (mod h)`. -/
theorem sum_e_le {x : ℕ} (hx : win L x = win L a) (k s : ℕ) {β C : ℝ}
    (hP : ∀ u v : ℕ, Pn (h * k + s) x ≤ u → u ≤ v → v ≤ Pn (h * k + s) (x + 1) →
      |Dv β u v| ≤ 2 * C) :
    ∑ j ∈ range k, |Dv β (Pn (h * j + s) c₁) (Pn (h * j + s) c₂)| ≤ 4 * C := by
  have hsc := sign_choice (range k) (fun j => Dv β (Pn (h * (k - 1 - j) + s) c₁)
      (Pn (h * (k - 1 - j) + s) c₂))
    (∑ j ∈ range k, G β h a c₁ c₂ (h * (k - 1 - j) + s) false) C (fun t ht => by
      have e := Dv_seqR hL h3 hc₁ h12 hc₂ hw₁ hw₂ hx β (fun j => decide (j ∈ t)) k s
      have hb1 := seqR_bounds hL h3 hc₁ h12 hc₂ hw₁ hw₂ hx (fun j => decide (j ∈ t)) k
      have hle : Pn (h * k + s) x ≤ Pn s (seqR h a c₁ c₂ x (fun j => decide (j ∈ t)) k) := by
        rw [Nat.add_comm, Pn_add]; exact Pn_mono s hb1.1
      have hle2 : Pn s (seqR h a c₁ c₂ x (fun j => decide (j ∈ t)) k) ≤
          Pn (h * k + s) (x + 1) := by
        rw [Nat.add_comm, Pn_add]; exact Pn_mono s hb1.2.le
      have hb := hP _ _ le_rfl hle hle2
      rw [e] at hb
      have hf : (range k).filter (fun j => j ∈ t) = t := by
        ext j; simp only [mem_filter, mem_range]
        exact ⟨fun h => h.2, fun h => ⟨mem_range.1 (ht h), h⟩⟩
      have key : ∑ j ∈ range k, G β h a c₁ c₂ (h * (k - 1 - j) + s) (decide (j ∈ t)) =
          ∑ j ∈ range k, G β h a c₁ c₂ (h * (k - 1 - j) + s) false +
            ∑ j ∈ t, Dv β (Pn (h * (k - 1 - j) + s) c₁) (Pn (h * (k - 1 - j) + s) c₂) := by
        have hs : ∑ j ∈ t, Dv β (Pn (h * (k - 1 - j) + s) c₁) (Pn (h * (k - 1 - j) + s) c₂) =
            ∑ j ∈ range k, if j ∈ t then
              Dv β (Pn (h * (k - 1 - j) + s) c₁) (Pn (h * (k - 1 - j) + s) c₂) else 0 := by
          rw [← sum_filter, hf]
        rw [hs, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ t
        · simp only [hj, ↓reduceIte, decide_true]; exact G_true hc₁ h12 β _
        · simp only [hj, ↓reduceIte, decide_false, add_zero]
      rw [← key]; exact hb)
  rw [← sum_range_reflect] at hsc
  refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) hsc
  rw [mem_range] at hj
  rw [show k - 1 - (k - 1 - j) = j by omega, mul_comm]

/-- **Halving.** Below an occurrence `x`, at `t` levels of `h` steps, some occurrence `y` has a
copy of depth `n` inside the copy of depth `n + ht` at `x`, with at most `2^{−t}` of its
`g`-mass. -/
theorem halving {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (n : ℕ) : ∀ t x, win L x = win L a →
    ∃ y, win L y = win L a ∧ Pn (n + h * t) x ≤ Pn n y ∧ Pn n (y + 1) ≤ Pn (n + h * t) (x + 1) ∧
      2 ^ t * ivs g (Pn n y) (Pn n (y + 1)) ≤
        ivs g (Pn (n + h * t) x) (Pn (n + h * t) (x + 1)) := by
  intro t
  induction t with
  | zero => intro x hx; exact ⟨x, hx, by simp, by simp, by simp⟩
  | succ t ih =>
    intro x hx
    have hd : ∀ z, Pn (n + h * (t + 1)) z = Pn (n + h * t) (Pn h z) := fun z => by
      rw [show n + h * (t + 1) = (n + h * t) + h by ring, Pn_add]
    have l1 := off_lt_occ hL h3 hc₁ h12 hc₂ hx false
    have l2 := off_lt_occ hL h3 hc₁ h12 hc₂ hx true
    have hlt : off h a c₁ c₂ false < off h a c₁ c₂ true := by simp [off]; omega
    have hP1 := Pn_mono h (show x ≤ x + 1 by omega)
    obtain ⟨z, hz, hz1, hz2, hz3⟩ : ∃ z, win L z = win L a ∧ Pn h x ≤ z ∧ z + 1 ≤ Pn h (x + 1) ∧
        2 * ivs g (Pn (n + h * t) z) (Pn (n + h * t) (z + 1)) ≤
          ivs g (Pn (n + h * t) (Pn h x)) (Pn (n + h * t) (Pn h (x + 1))) := by
      have o1 := occ hL h3 hc₁ h12 hc₂ hw₁ hw₂ hx false
      have o2 := occ hL h3 hc₁ h12 hc₂ hw₁ hw₂ hx true
      have hs := ivs_two hg
        (Pn_mono (n + h * t) (show Pn h x ≤ Pn h x + off h a c₁ c₂ false by omega))
        (Pn_mono (n + h * t) (show Pn h x + off h a c₁ c₂ false ≤
          Pn h x + off h a c₁ c₂ false + 1 by omega))
        (Pn_mono (n + h * t) (show Pn h x + off h a c₁ c₂ false + 1 ≤
          Pn h x + off h a c₁ c₂ true by omega))
        (Pn_mono (n + h * t) (show Pn h x + off h a c₁ c₂ true ≤
          Pn h x + off h a c₁ c₂ true + 1 by omega))
        (Pn_mono (n + h * t) (show Pn h x + off h a c₁ c₂ true + 1 ≤ Pn h (x + 1) by omega))
      rcases le_total
        (ivs g (Pn (n + h * t) (Pn h x + off h a c₁ c₂ false))
          (Pn (n + h * t) (Pn h x + off h a c₁ c₂ false + 1)))
        (ivs g (Pn (n + h * t) (Pn h x + off h a c₁ c₂ true))
          (Pn (n + h * t) (Pn h x + off h a c₁ c₂ true + 1))) with hle | hle
      · exact ⟨_, o1, by omega, by omega, by linarith⟩
      · exact ⟨_, o2, by omega, by omega, by linarith⟩
    obtain ⟨y, hy, hy1, hy2, hy3⟩ := ih z hz
    refine ⟨y, hy, ?_, ?_, ?_⟩
    · rw [hd]; exact (Pn_mono _ hz1).trans hy1
    · rw [hd]; exact hy2.trans (Pn_mono _ hz2)
    · rw [hd, hd, pow_succ]
      calc 2 ^ t * 2 * ivs g (Pn n y) (Pn n (y + 1))
          = 2 * (2 ^ t * ivs g (Pn n y) (Pn n (y + 1))) := by ring
        _ ≤ 2 * ivs g (Pn (n + h * t) z) (Pn (n + h * t) (z + 1)) := by linarith
        _ ≤ _ := hz3

/-- `d n = Pⁿ c₂ − Pⁿ c₁`. -/
def dlen (c₁ c₂ n : ℕ) : ℝ := ((Pn n c₂ - Pn n c₁ : ℕ) : ℝ)

omit hL h3 hc₁ hc₂ hw₁ hw₂ in
lemma Dv_dlen (β : ℝ) (n : ℕ) :
    Dv β (Pn n c₁) (Pn n c₂) = dlen c₁ c₂ (n + 1) - β * dlen c₁ c₂ n := by
  rw [Dv_nat β (Pn_mono n h12.le), dlen, dlen, Pn_succ, Pn_succ]

lemma dlen_ge (j : ℕ) : (2 : ℝ) ^ j ≤ dlen c₁ c₂ (h * j) := by
  have hd := doubling hL h3 hc₁ h12 hc₂ hw₁ hw₂ j c₁ hw₁
  have := Pn_mono (h * j) (show c₁ + 1 ≤ c₂ by omega)
  rw [dlen]; exact_mod_cast (by omega : 2 ^ j ≤ Pn (h * j) c₂ - Pn (h * j) c₁)

omit hL h3 hc₁ hc₂ hw₁ hw₂ in
lemma dlen_succ_le (n : ℕ) : dlen c₁ c₂ (n + 1) ≤ 2 * dlen c₁ c₂ n := by
  have := P_gap_two (Pn_mono n h12.le)
  rw [dlen, dlen, Pn_succ, Pn_succ]; exact_mod_cast this

omit hL h3 hc₁ h12 hc₂ hw₁ hw₂ in
lemma dlen_nonneg (n : ℕ) : 0 ≤ dlen c₁ c₂ n := Nat.cast_nonneg _

/-- **The finite part of §4.2.** For `q ≥ 2h + 10` with `2^{2hq} c₂ < N`, there are `m ≥ 1` with
`q ≤ 4(h+1) m` and slopes `b_s` with `Σ_{j<m} |d_{hj+s+1} − b_s d_{hj+s}| ≤ 2R + 4V` for every
residue `s < h`, `⌊q/8⌋·|b_s − b_0| ≤ V`, and `m |b_0| ≤ 2m + 2R + 4V`. -/
theorem finite_locked (hh : 0 < h) {N q : ℕ} (f : ℕ → ℝ) {R V : ℝ}
    (hR : ∀ u v, u ≤ N → v ≤ N → |((P v : ℝ) - f v) - ((P u : ℝ) - f u)| ≤ R)
    (hV : ivs (sec2 f) 0 (N - 1) ≤ V) (hq : 2 * h + 10 ≤ q) (hN : 2 ^ (2 * h * q) * c₂ < N) :
    ∃ m : ℕ, 1 ≤ m ∧ q ≤ 4 * (h + 1) * m ∧ ∃ b : ℕ → ℝ,
      (∀ s < h, ∑ j ∈ range m, |dlen c₁ c₂ (h * j + s + 1) - b s * dlen c₁ c₂ (h * j + s)| ≤
        2 * R + 4 * V) ∧
      (∀ s < h, ((q / 8 : ℕ) : ℝ) * |b s - b 0| ≤ V) ∧
      (m : ℝ) * |b 0| ≤ 2 * m + 2 * R + 4 * V := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0 0 (Nat.zero_le _) (Nat.zero_le _))
  have hg := sec2_nonneg f
  set A : ℕ → ℕ := fun k => Pn (h * k) c₂ with hA
  have hAmono : Monotone A := monotone_nat_of_le_succ fun k => by
    simp only [hA, show h * (k + 1) = h + h * k by ring, Pn_add]; exact le_P_iter h _
  have hA2 : ∀ k, 2 ^ k ≤ A k := fun k => by
    have hd := doubling hL h3 hc₁ h12 hc₂ hw₁ hw₂ k c₁ hw₁
    have := Pn_mono (h * k) (show c₁ + 1 ≤ c₂ by omega)
    simp only [hA]; omega
  -- the copy at `c₂` is no longer than the one at the earlier occurrence `c₁`
  have hlen : ∀ n, Pn n (c₂ + 1) ≤ 2 * Pn n c₂ := fun n => by
    have e := (agw_iter hL h3 n (x := c₁) (x' := c₂) (m := 1)
      (fun j hj => by rw [show j = 0 by omega]; simpa using hw₁.trans hw₂.symm)).1
    have := Pn_mono n (show c₁ + 1 ≤ c₂ by omega)
    have := Pn_mono n (show c₁ ≤ c₁ + 1 by omega)
    have := Pn_mono n (show c₂ ≤ c₂ + 1 by omega)
    omega
  -- every big copy at level `k` lies in `[A k, A (k+8)]`
  have hbig : ∀ k s, 4 ≤ k → s < h →
      A k ≤ Pn (h * k + s) c₂ ∧ Pn (h * k + s) (c₂ + 1) ≤ A (k + 8) := by
    intro k s hk hs
    have e : ∀ z, Pn (h * k + s) z = Pn s (Pn (h * k) z) := fun z => by
      rw [Nat.add_comm, Pn_add]
    have h12' : 12 ≤ A k := le_trans (by
      calc 12 ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk) (hA2 k)
    constructor
    · rw [e]; exact le_P_iter s _
    · have g1 := hlen (h * k + s)
      have g2 := Pn_le s (A k)
      have g3 := Pn_growth (2 * h) h12'
      have g4 : 2 * 2 ^ s ≤ 2 ^ (2 * h) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : A (k + 8) = Pn (4 * (2 * h)) (A k) := by
        simp only [hA]; rw [← Pn_add]; congr 1; ring
      rw [e2]
      calc Pn (h * k + s) (c₂ + 1) ≤ 2 * Pn (h * k + s) c₂ := g1
        _ = 2 * Pn s (A k) := by rw [e]
        _ ≤ 2 * (2 ^ s * A k) := Nat.mul_le_mul_left _ g2
        _ = (2 * 2 ^ s) * A k := by ring
        _ ≤ 2 ^ (2 * h) * A k := Nat.mul_le_mul_right _ g4
        _ ≤ _ := g3
  -- the windows fit below `N`
  set I := q / 8 with hI
  have hI1 : 1 ≤ I := by omega
  have hAN : A (q + 8 * I) ≤ N - 1 := by
    have h1 := Pn_le (h * (q + 8 * I)) c₂
    have h2 : 2 ^ (h * (q + 8 * I)) ≤ 2 ^ (2 * h * q) :=
      Nat.pow_le_pow_right (by norm_num) (by
        have : 8 * I ≤ q := by omega
        nlinarith)
    have := Nat.mul_le_mul_right c₂ h2
    simp only [hA]; omega
  -- pigeonhole over the windows
  have htel : ∀ J, ∑ i ∈ range J, ivs (sec2 f) (A (q + 8 * i)) (A (q + 8 * (i + 1))) =
      ivs (sec2 f) (A q) (A (q + 8 * J)) := by
    intro J
    induction J with
    | zero => simp [ivs]
    | succ J ih =>
      rw [sum_range_succ, ih]
      exact ivs_add _ (hAmono (by omega)) (hAmono (by omega))
  have hWV : ivs (sec2 f) (A q) (A (q + 8 * I)) ≤ V :=
    (ivs_mono hg (Nat.zero_le _) hAN).trans hV
  obtain ⟨i, hi, hiv⟩ : ∃ i ∈ range I, ivs (sec2 f) (A (q + 8 * i)) (A (q + 8 * (i + 1))) ≤
      ivs (sec2 f) (A q) (A (q + 8 * I)) / I := by
    refine exists_le_of_sum_le (nonempty_range_iff.2 (by omega)) ?_
    rw [htel, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  rw [mem_range] at hi
  set k := q + 8 * i with hk
  have hk8 : q + 8 * (i + 1) = k + 8 := by omega
  rw [hk8] at hiv
  have hIpos : (0 : ℝ) < I := by exact_mod_cast hI1
  have hwin : (I : ℝ) * ivs (sec2 f) (A k) (A (k + 8)) ≤ V := by
    rw [le_div_iff₀ hIpos] at hiv; linarith
  have hwin' : ivs (sec2 f) (A k) (A (k + 8)) ≤ V := by
    have := ivs_nonneg hg (A k) (A (k + 8))
    have : (1 : ℝ) ≤ I := by exact_mod_cast hI1
    nlinarith
  have hkN : A (k + 8) ≤ N - 1 := (hAmono (by omega)).trans hAN
  -- the depth of the copies
  set m := k / (2 * h + 2) with hm
  have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hmk : (2 * h + 2) * m ≤ k := Nat.mul_div_le k (2 * h + 2)
  have hmk' : k < (2 * h + 2) * (m + 1) := Nat.lt_mul_div_succ k (by omega)
  have hqm : q ≤ 4 * (h + 1) * m := by nlinarith
  have hdepth : ∀ s < h, h * m + s + m ≤ k := fun s hs => by nlinarith
  -- for each residue, a copy with small variation
  have copy : ∀ s < h, ∃ y, win L y = win L a ∧ A k ≤ Pn (h * m + s) y ∧
      Pn (h * m + s) (y + 1) ≤ A (k + 8) ∧
      ((Pn (h * m + s) (y + 1) : ℝ) - Pn (h * m + s) y) *
        ivs (sec2 f) (Pn (h * m + s) y) (Pn (h * m + s) (y + 1)) ≤ V := by
    intro s hs
    obtain ⟨y, hy, hy1, hy2, hy3⟩ := halving hL h3 hc₁ h12 hc₂ hw₁ hw₂ hg (h * m + s) (k - m)
      c₂ hw₂
    have e : h * m + s + h * (k - m) = h * k + s := by
      have : h * (k - m) + h * m = h * k := by
        rw [← mul_add, Nat.sub_add_cancel (by nlinarith)]
      omega
    rw [e] at hy1 hy2 hy3
    obtain ⟨hb1, hb2⟩ := hbig k s (by omega) hs
    refine ⟨y, hy, hb1.trans hy1, hy2.trans hb2, ?_⟩
    have hl := Pn_gap_two (h * m + s) (show y ≤ y + 1 by omega)
    have hlr : ((Pn (h * m + s) (y + 1) : ℝ) - Pn (h * m + s) y) ≤ 2 ^ (k - m) := by
      have : Pn (h * m + s) (y + 1) - Pn (h * m + s) y ≤ 2 ^ (k - m) :=
        le_trans (by simpa using hl) (Nat.pow_le_pow_right (by norm_num)
          (by have := hdepth s hs; omega))
      have hmono := Pn_mono (h * m + s) (show y ≤ y + 1 by omega)
      rw [← Nat.cast_sub hmono]; exact_mod_cast this
    have hv0 := ivs_nonneg hg (Pn (h * m + s) y) (Pn (h * m + s) (y + 1))
    have hsub : ivs (sec2 f) (Pn (h * k + s) c₂) (Pn (h * k + s) (c₂ + 1)) ≤ V :=
      (ivs_mono hg hb1 hb2).trans hwin'
    have hcast : ((2 ^ (k - m) : ℕ) : ℝ) = (2 : ℝ) ^ (k - m) := by push_cast; ring
    have hy3' : (2 : ℝ) ^ (k - m) * ivs (sec2 f) (Pn (h * m + s) y) (Pn (h * m + s) (y + 1)) ≤
        ivs (sec2 f) (Pn (h * k + s) c₂) (Pn (h * k + s) (c₂ + 1)) := by
      exact_mod_cast hy3
    calc _ ≤ (2 : ℝ) ^ (k - m) * ivs (sec2 f) (Pn (h * m + s) y) (Pn (h * m + s) (y + 1)) :=
          mul_le_mul_of_nonneg_right hlr hv0
      _ ≤ V := hy3'.trans hsub
  choose! y hy hy1 hy2 hy3 using copy
  set b : ℕ → ℝ := fun s => slp f (Pn (h * m + s) (y s)) with hb
  -- the sums
  have hsum : ∀ s < h, ∑ j ∈ range m, |dlen c₁ c₂ (h * j + s + 1) - b s * dlen c₁ c₂ (h * j + s)|
      ≤ 2 * R + 4 * V := by
    intro s hs
    set lo := Pn (h * m + s) (y s)
    set hi := Pn (h * m + s) (y s + 1)
    have hlohi : lo ≤ hi := Pn_mono _ (Nat.le_succ _)
    have := sum_e_le hL h3 hc₁ h12 hc₂ hw₁ hw₂ (hy s hs) m s (β := b s)
      (C := (R + 2 * (((hi : ℝ) - lo) * ivs (sec2 f) lo hi)) / 2)
      (fun u v hu huv hv => by
        have := Dv_copy f hR hu huv hv (show hi ≤ N by have := hy2 s hs; omega)
        linarith)
    have hδ := hy3 s hs
    calc _ = ∑ j ∈ range m, |Dv (b s) (Pn (h * j + s) c₁) (Pn (h * j + s) c₂)| :=
          sum_congr rfl fun j _ => by rw [Dv_dlen h12]
      _ ≤ 4 * ((R + 2 * (((hi : ℝ) - lo) * ivs (sec2 f) lo hi)) / 2) := this
      _ ≤ 2 * R + 4 * V := by linarith
  refine ⟨m, hm1, hqm, b, hsum, fun s hs => ?_, ?_⟩
  · -- the slopes are close
    have h0 : 0 < h := hh
    have c1 := slope_close f (hy1 s hs) (hy1 0 h0)
      ((Pn_mono _ (Nat.le_succ _)).trans (hy2 s hs)) ((Pn_mono _ (Nat.le_succ _)).trans (hy2 0 h0))
    have := mul_le_mul_of_nonneg_left c1 hIpos.le
    simp only [hb]
    linarith
  · -- `b 0` is bounded
    have h0 := hsum 0 hh
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hm'] at h0 ⊢
    have hterm := single_le_sum (f := fun j =>
      |dlen c₁ c₂ (h * j + 0 + 1) - b 0 * dlen c₁ c₂ (h * j + 0)|)
      (fun j _ => abs_nonneg _) (mem_range.2 (Nat.lt_succ_self m'))
    simp only [add_zero] at hterm h0
    have hD := dlen_ge hL h3 hc₁ h12 hc₂ hw₁ hw₂ m'
    have hD2 := dlen_succ_le h12 (h * m')
    have hD0 := dlen_nonneg (c₁ := c₁) (c₂ := c₂) (h * m' + 1)
    have hm2 : ((m' + 1 : ℕ) : ℝ) ≤ 2 ^ m' := by
      have := Nat.lt_two_pow_self (n := m')
      exact_mod_cast (show m' + 1 ≤ 2 ^ m' by omega)
    set D := dlen c₁ c₂ (h * m')
    set D' := dlen c₁ c₂ (h * m' + 1)
    set E := 2 * R + 4 * V
    have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
    have hab : |b 0| * D ≤ 2 * D + E := by
      have e1 : |b 0| * D = |b 0 * D| := by rw [abs_mul, abs_of_pos hDpos]
      have e2 := abs_sub D' (D' - b 0 * D)
      rw [show D' - (D' - b 0 * D) = b 0 * D by ring, abs_of_nonneg hD0] at e2
      linarith
    have hE : 0 ≤ E := by
      have := ivs_nonneg hg 0 (N - 1); linarith
    set M : ℝ := ((m' + 1 : ℕ) : ℝ)
    have hmD : M ≤ D := hm2.trans hD
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have k1 : M * (|b 0| * D) ≤ M * (2 * D + E) := mul_le_mul_of_nonneg_left hab hM0
    have k2 : M * E ≤ D * E := mul_le_mul_of_nonneg_right hmD hE
    have key : (M * |b 0|) * D ≤ (2 * M + E) * D :=
      calc (M * |b 0|) * D = M * (|b 0| * D) := by ring
        _ ≤ M * (2 * D + E) := k1
        _ = 2 * M * D + M * E := by ring
        _ ≤ 2 * M * D + D * E := by linarith
        _ = (2 * M + E) * D := by ring
    have := le_of_mul_le_mul_right key hDpos
    simp only [E] at this
    linarith

/-- **The sequence from a failure of (7).** If `R + V < c log₂ N` for arbitrarily small `c` and
large `N`, then for every `j` there are `m ≥ j` and slopes with the bounds of `finite_locked`
scaled by `1/(j+1)`. -/
theorem seq_of_not (hh : 0 < h)
    (hneg : ∀ c > (0 : ℝ), ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ f : ℕ → ℝ,
      RN N f + VN N f < c * Real.logb 2 N) :
    ∃ K : ℝ, ∀ j : ℕ, ∃ m : ℕ, j ≤ m ∧ 1 ≤ m ∧ ∃ b : ℕ → ℝ,
      (∀ s < h, ∑ i ∈ range m, |dlen c₁ c₂ (h * i + s + 1) - b s * dlen c₁ c₂ (h * i + s)| ≤
        K * m / ((j : ℝ) + 1)) ∧
      (∀ s < h, |b s - b 0| ≤ K / ((j : ℝ) + 1)) ∧ |b 0| ≤ 2 + K := by
  set K₀ : ℕ := 2 * h * (4 * (h + 1) + 17) + c₂ + 1 with hK₀
  refine ⟨4 * K₀, fun j => ?_⟩
  set Q := 4 * (h + 1) * (j + 1) + 2 * h + 10 with hQ
  have hJ : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  obtain ⟨N, hN, f, hf⟩ := hneg (1 / ((j : ℝ) + 1)) (by positivity) (2 ^ (2 * h * Q + c₂))
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := 2 * h * Q + c₂); omega
  set n := Nat.log 2 N with hn
  have hnQ : 2 * h * Q + c₂ ≤ n := Nat.le_log_of_pow_le (by norm_num) hN
  set q := (n - c₂) / (2 * h) with hq
  have hqQ : Q ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega), mul_comm]; exact Nat.le_sub_of_add_le hnQ
  have hq1 : 2 * h * q ≤ n - c₂ := Nat.mul_div_le (n - c₂) (2 * h)
  have hq2 : n - c₂ < 2 * h * (q + 1) := Nat.lt_mul_div_succ (n - c₂) (by omega)
  have hNq : 2 ^ (2 * h * q) * c₂ < N := by
    have e1 : 2 ^ (2 * h * q) * c₂ < 2 ^ (2 * h * q) * 2 ^ c₂ :=
      Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
    have e2 : 2 ^ (2 * h * q) * 2 ^ c₂ ≤ 2 ^ n := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ n ≤ N := Nat.pow_log_le_self 2 hN0
    omega
  obtain ⟨m, hm1, hqm, b, hs, hsl, hb0⟩ := finite_locked hL h3 hc₁ h12 hc₂ hw₁ hw₂ hh f
    (fun u v hu hv => abs_le_RN f hu hv) (VN_eq N f).ge (by omega) hNq
  -- `log₂ N < n + 1`
  have hlog : Real.logb 2 N < (n : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
    rw [← hn] at this
    have : (N : ℝ) < ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast this
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    simpa using this
  have hR0 := RN_nonneg N f
  have hV0 : 0 ≤ VN N f := sum_nonneg fun i _ => abs_nonneg _
  have hRV : (RN N f + VN N f) * ((j : ℝ) + 1) < (n : ℝ) + 1 := by
    have := (lt_div_iff₀ hJ).1 (show RN N f + VN N f < Real.logb 2 N / ((j : ℝ) + 1) by
      rw [div_eq_inv_mul, ← one_div]; exact hf)
    linarith
  -- `n + 1 ≤ K₀ m` and `n + 1 ≤ K₀ ⌊q/8⌋`
  have hnm : n + 1 ≤ K₀ * m := by
    have t1 : 2 * h * q ≤ 2 * h * (4 * (h + 1) * m) := Nat.mul_le_mul_left _ hqm
    have t2 : h ≤ h * m := Nat.le_mul_of_pos_right h hm1
    have t3 : c₂ ≤ c₂ * m := Nat.le_mul_of_pos_right c₂ hm1
    have t4 : n < 2 * h * q + 2 * h + c₂ := by
      have : 2 * h * (q + 1) = 2 * h * q + 2 * h := by ring
      omega
    have e : K₀ * m = 2 * h * (4 * (h + 1) * m) + 34 * (h * m) + c₂ * m + m := by
      rw [hK₀]; ring
    omega
  have hq8 : 1 ≤ q / 8 := by omega
  have hnq : n + 1 ≤ K₀ * (q / 8) := by
    have t0 : q < 8 * (q / 8 + 1) := Nat.lt_mul_div_succ q (by norm_num)
    have t1 : 2 * h * q ≤ 2 * h * (8 * (q / 8 + 1)) := Nat.mul_le_mul_left _ t0.le
    have t2 : h ≤ h * (q / 8) := Nat.le_mul_of_pos_right h hq8
    have t3 : c₂ ≤ c₂ * (q / 8) := Nat.le_mul_of_pos_right c₂ hq8
    have t4 : n < 2 * h * q + 2 * h + c₂ := by
      have : 2 * h * (q + 1) = 2 * h * q + 2 * h := by ring
      omega
    have e1 : 2 * h * (8 * (q / 8 + 1)) = 16 * (h * (q / 8)) + 16 * h := by ring
    have e : K₀ * (q / 8) = 2 * h * (4 * (h + 1)) * (q / 8) + 34 * (h * (q / 8)) +
        c₂ * (q / 8) + q / 8 := by rw [hK₀]; ring
    have t5 : 0 ≤ 2 * h * (4 * (h + 1)) * (q / 8) := Nat.zero_le _
    omega
  have hnm' : (n : ℝ) + 1 ≤ (K₀ : ℝ) * m := by exact_mod_cast hnm
  have hnq' : (n : ℝ) + 1 ≤ (K₀ : ℝ) * ((q / 8 : ℕ) : ℝ) := by exact_mod_cast hnq
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hq8pos : (0 : ℝ) < ((q / 8 : ℕ) : ℝ) := by exact_mod_cast hq8
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  refine ⟨m, ?_, hm1, b, fun s hs' => ?_, fun s hs' => ?_, ?_⟩
  · have : 4 * (h + 1) * (j + 1) ≤ 4 * (h + 1) * m := by omega
    have := Nat.le_of_mul_le_mul_left this (by omega)
    omega
  · rw [le_div_iff₀ hJ]
    have p1 := mul_le_mul_of_nonneg_right (hs s hs') hJ.le
    have p2 : 0 ≤ RN N f * ((j : ℝ) + 1) := mul_nonneg hR0 hJ.le
    linear_combination p1 + 2 * p2 + 4 * hRV.le + 4 * hnm'
  · rw [le_div_iff₀ hJ]
    have p1 := mul_le_mul_of_nonneg_right (hsl s hs') hJ.le
    have p2 : 0 ≤ RN N f * ((j : ℝ) + 1) := mul_nonneg hR0 hJ.le
    have h2 : ((q / 8 : ℕ) : ℝ) * (|b s - b 0| * ((j : ℝ) + 1)) ≤
        ((q / 8 : ℕ) : ℝ) * (K₀ : ℝ) := by
      linear_combination p1 + p2 + hRV.le + hnq'
    have := le_of_mul_le_mul_left h2 hq8pos
    linarith
  · have p2 : 0 ≤ (RN N f + VN N f) * (j : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg j)
    have h3' : (m : ℝ) * |b 0| ≤ (m : ℝ) * (2 + 4 * (K₀ : ℝ)) := by
      linear_combination hb0 + 2 * hR0 + 4 * p2 + 4 * hRV.le + 4 * hnm'
    exact le_of_mul_le_mul_left h3' hmpos

omit hc₁ hc₂ hw₁ hw₂ in
/-- **§4.3.** Along a failure of (7), the increments `d_{n+1} − β d_n` tend to `0` for some
`β`: Bolzano–Weierstrass for the slopes, then `moving_slope` per residue with the annihilator
`charpoly (Mᴴ)`. -/
theorem slope_limit (hh : 0 < h) {K : ℝ}
    (H : ∀ j : ℕ, ∃ m : ℕ, j ≤ m ∧ 1 ≤ m ∧ ∃ b : ℕ → ℝ,
      (∀ s < h, ∑ i ∈ range m, |dlen c₁ c₂ (h * i + s + 1) - b s * dlen c₁ c₂ (h * i + s)| ≤
        K * m / ((j : ℝ) + 1)) ∧
      (∀ s < h, |b s - b 0| ≤ K / ((j : ℝ) + 1)) ∧ |b 0| ≤ 2 + K) :
    ∃ β : ℝ, Tendsto (fun n => dlen c₁ c₂ (n + 1) - β * dlen c₁ c₂ n) atTop (𝓝 0) := by
  choose m hjm hm1 b hsum hsl hb0 using H
  obtain ⟨β, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 2 + K)) (x := fun j => b j 0)
    (fun j => by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hb0 j)
  refine ⟨β, ?_⟩
  have hφJ : Tendsto (fun i => ((φ i : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hK0 : Tendsto (fun i => K / (((φ i : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hφJ
  refine tendsto_of_residues _ hh fun s hs => ?_
  -- the slopes of residue `s` converge to `β`
  have hbs : Tendsto (fun i => b (φ i) s) atTop (𝓝 β) := by
    have hz : Tendsto (fun i => b (φ i) s - b (φ i) 0) atTop (𝓝 0) :=
      squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact hsl (φ i) s hs) hK0
    have := hlim.add hz
    simp only [Function.comp_def, add_sub_cancel, add_zero] at this
    exact this
  -- the annihilator
  set qC := ((Mx L) ^ h).charpoly.map (Int.castRingHom ℂ)
  have hq : qC ≠ 0 := ((Matrix.charpoly_monic _).map _).ne_zero
  have hseq : ∀ t, (fun i => ((dlen c₁ c₂ (h * i + t) : ℝ) : ℂ)) =
      fun i =>
        ((Kol.NAT.cnt L c₁ c₂ ⬝ᵥ ((Mx L ^ h) ^ i) *ᵥ ((Mx L ^ t) *ᵥ fun _ => 1) : ℤ) : ℂ) := by
    intro t; funext i
    rw [Matrix.mulVec_mulVec, ← pow_mul, ← pow_add, ← d_eq_matrix hL h3 _ h12.le, dlen,
      Complex.ofReal_natCast, Int.cast_natCast]
  have hx : Polynomial.aeval S qC (fun i => ((dlen c₁ c₂ (h * i + s) : ℝ) : ℂ)) = 0 := by
    rw [hseq s]; exact annihilate _ _ _
  have hy : Polynomial.aeval S qC (fun i => ((dlen c₁ c₂ (h * i + s + 1) : ℝ) : ℂ)) = 0 := by
    have e := hseq (s + 1)
    simp only [← add_assoc] at e
    rw [e]; exact annihilate _ _ _
  have hm : Tendsto (fun i => m (φ i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hφ.id_le i).trans (hjm (φ i))) tendsto_id
  have hu : Tendsto (fun i => ((b (φ i) s : ℝ) : ℂ)) atTop (𝓝 (β : ℂ)) :=
    (Complex.continuous_ofReal.tendsto β).comp hbs
  have havg : Tendsto (fun i => (∑ k ∈ range (m (φ i)),
      ‖((dlen c₁ c₂ (h * k + s + 1) : ℝ) : ℂ) - ((b (φ i) s : ℝ) : ℂ) *
        ((dlen c₁ c₂ (h * k + s) : ℝ) : ℂ)‖) / (m (φ i) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) hK0
    have hmp : (0 : ℝ) < m (φ i) := by exact_mod_cast hm1 (φ i)
    rw [div_le_iff₀ hmp]
    have e : ∀ k, ‖((dlen c₁ c₂ (h * k + s + 1) : ℝ) : ℂ) - ((b (φ i) s : ℝ) : ℂ) *
        ((dlen c₁ c₂ (h * k + s) : ℝ) : ℂ)‖ =
        |dlen c₁ c₂ (h * k + s + 1) - b (φ i) s * dlen c₁ c₂ (h * k + s)| := fun k => by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [e]
    have := hsum (φ i) s hs
    calc _ ≤ K * m (φ i) / (((φ i : ℕ) : ℝ) + 1) := this
      _ = _ := by ring
  have hres := moving_slope hq hx hy hm hu havg
  have := (Complex.continuous_re.tendsto 0).comp hres
  simpa [Function.comp_def] using this

end Locked

/-- [CH] Proposition 5.1, in the form used in §7 of the note: long factors of `K` have mean
letter within `0.00008` of `3/2`, so `P y − P x` is within `(0.00008 + ε)(y − x)` of
`1.5 (y − x)` once `y − x` is large. -/
def CHDensity : Prop :=
  ∀ ε > (0 : ℝ), ∃ ℓ₀ : ℕ, ∀ x y : ℕ, x + ℓ₀ ≤ y →
    |((P y : ℝ) - P x) - 1.5 * ((y : ℝ) - x)| ≤ (0.00008 + ε) * ((y : ℝ) - x)

/-- **The band.** Under [CH], a limit slope of `d` lies in `[1.499, 1.501]`. -/
lemma band (hCH : CHDensity) {c₁ c₂ : ℕ} (h12 : c₁ ≤ c₂) {β : ℝ}
    (hd : Tendsto (fun n => dlen c₁ c₂ n) atTop atTop)
    (hdiff : Tendsto (fun n => dlen c₁ c₂ (n + 1) - β * dlen c₁ c₂ n) atTop (𝓝 0)) :
    1.499 ≤ β ∧ β ≤ 1.501 := by
  obtain ⟨ℓ₀, hℓ⟩ := hCH 0.0009 (by norm_num)
  have ev := (hd.eventually (eventually_ge_atTop ((ℓ₀ : ℝ) + 100000))).and
    (hdiff.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos))
  obtain ⟨n, hn1, hn2⟩ := ev.exists
  rw [dist_zero_right, Real.norm_eq_abs] at hn2
  set x := Pn n c₁
  set y := Pn n c₂
  have hxy : x ≤ y := Pn_mono n h12
  have hD : dlen c₁ c₂ n = (y : ℝ) - x := by rw [dlen, Nat.cast_sub hxy]
  have hD' : dlen c₁ c₂ (n + 1) = (P y : ℝ) - P x := by
    rw [dlen, Pn_succ, Pn_succ, Nat.cast_sub (P_mono hxy)]
  have hl : x + ℓ₀ ≤ y := by
    have : ((ℓ₀ : ℕ) : ℝ) ≤ (y : ℝ) - x := by rw [← hD]; linarith
    have : ((x + ℓ₀ : ℕ) : ℝ) ≤ y := by push_cast; linarith
    exact_mod_cast this
  have hc := abs_le.1 (hℓ x y hl)
  rw [← hD, ← hD'] at hc
  have hb := abs_lt.1 hn2
  set D := dlen c₁ c₂ n
  set D' := dlen c₁ c₂ (n + 1)
  have hD0 : (100000 : ℝ) ≤ D := by have := Nat.cast_nonneg (α := ℝ) ℓ₀; linarith
  constructor
  · by_contra hlt
    push Not at hlt
    have : 0.001 * D ≤ (1.5 - β) * D := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  · by_contra hlt
    push Not at hlt
    have : 0.001 * D ≤ (β - 1.5) * D := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith

/-- **(7) in the locked branch**, modulo [CH] Proposition 5.1: under a lock there are
`c > 0` and `N₀` with `c log₂ N ≤ R_N(f) + V_N(f)` for all `N ≥ N₀` and every trend `f`. -/
theorem locked_bound {L : ℕ} (hL : 0 < L) (h3 : OnePhase L) (hCH : CHDensity) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ → ℝ, c * Real.logb 2 N ≤ RN N f + VN N f := by
  by_contra hneg
  push Not at hneg
  obtain ⟨a, h, c₁, c₂, hh, h12, hc₁, hc₂, hw₁, hw₂⟩ := two_returns hL h3
  obtain ⟨K, H⟩ := seq_of_not hL h3 hc₁ h12 hc₂ hw₁ hw₂ hh hneg
  obtain ⟨β, hdiff⟩ := slope_limit hL h3 h12 hh H
  have hd : Tendsto (fun n => dlen c₁ c₂ n) atTop atTop :=
    tendsto_d hL h3 hc₁ h12 hc₂ hw₁ hw₂ hh
  obtain ⟨ha, hb'⟩ := band hCH h12.le hd hdiff
  have hdm : ∀ m, ((Kol.NAT.cnt L c₁ c₂ ⬝ᵥ ((Mx L ^ m) *ᵥ (fun _ => 1)) : ℤ) : ℝ) = dlen c₁ c₂ m :=
    fun m => by rw [← d_eq_matrix hL h3 m h12.le, dlen]; push_cast; rfl
  have hinf : Tendsto (fun n => ((Kol.NAT.cnt L c₁ c₂ ⬝ᵥ (Mx L ^ n) *ᵥ (fun _ => 1) : ℤ) : ℝ))
      atTop atTop := by simpa only [hdm] using hd
  have hdiff' : Tendsto (fun n =>
      ((Kol.NAT.cnt L c₁ c₂ ⬝ᵥ (Mx L ^ (n + 1)) *ᵥ (fun _ => 1) : ℤ) : ℝ) -
      β * (Kol.NAT.cnt L c₁ c₂ ⬝ᵥ (Mx L ^ n) *ᵥ (fun _ => 1) : ℤ)) atTop (𝓝 0) := by
    refine hdiff.congr fun m => ?_
    rw [hdm, hdm]
  obtain ⟨hint, -, hconj⟩ :=
    step7_pisot (Mx L) (Kol.NAT.cnt L c₁ c₂) (fun _ => 1) ha hb' hinf hdiff'
  exact Kol.HM.no_pisot_in_band ha hb' hint hconj


end Kol.FER
