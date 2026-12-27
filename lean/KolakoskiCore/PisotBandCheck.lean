/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import Mathlib

/-!
# The certificate checker for "no Pisot number in `[1.499, 1.501]`"

Integer sequences `u` with `u₀ = 1` and a parameter `θ` define
`acc₀ = u₀`, `acc_{n+1} = acc_n/θ + u_{n+1} − θ uₙ` and `S_N = ∑_{k≤N} acc_k²/θ²`. For a Pisot
number `θ` the coefficients of `P/P*` (minimal polynomial over its reverse) give such a `u` with
`S_N ≤ 1` for all `N` (`Kol.HM.PisotBand`). This file is the finite part: a certificate tree
over prefixes of `u` and subintervals `[p/D, q/D]` of `θ`, and a Boolean checker.

All checks are positivity of integer polynomials in `t ∈ [0, q − p]`, where `θ = (p + t)/D`,
by a Horner lower bound (`lb`). Along a prefix the checker keeps the polynomials
`E = D^{n+1} θⁿ accₙ`, `W = D^{2n+2} θ^{2n} ∑ acc_k²` and `Z = (Dθ)^{2n+2}` (`St`), so
`W − Z > 0` iff `S_n > 1`.
-/

namespace Kol.HM

/-- Polynomials with integer coefficients, lowest degree first. -/
abbrev Poly := List ℤ

/-- Sum of polynomials. -/
def padd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple. -/
def psmul (c : ℤ) : Poly → Poly
  | [] => []
  | a :: p => (c * a) :: psmul c p

/-- Product of polynomials. -/
def pmul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

/-- Horner lower bound of `p` on `[0, w]`. -/
def lb (w : ℤ) : Poly → ℤ
  | [] => 0
  | a :: p => a + min 0 (w * lb w p)

/-- The scale of the `θ` grid: `θ = (p + t)/D`. -/
def D : ℤ := 100000000

/-- Checker state along a prefix ending in `prev`: `Yn = Yⁿ` with `Y = p + t`, and `E`, `W`,
`Z` as in the module docstring. -/
structure St where
  /-- the last letter of the prefix -/
  prev : ℤ
  /-- `Yⁿ` -/
  Yn : Poly
  /-- `D^{n+1} θⁿ accₙ` -/
  E : Poly
  /-- `D^{2n+2} θ^{2n} ∑_{k≤n} acc_k²` -/
  W : Poly
  /-- `(Dθ)^{2n+2}` -/
  Z : Poly

/-- The state for the prefix `[u₀]`. -/
def St.init (p u0 : ℤ) : St :=
  ⟨u0, [1], [D * u0], [D * D * u0 * u0], pmul [p, 1] [p, 1]⟩

/-- Append the letter `v`. -/
def St.step (p : ℤ) (s : St) (v : ℤ) : St :=
  let Y : Poly := [p, 1]
  let Yn' := pmul s.Yn Y
  let E' := padd (padd (psmul D s.E) (psmul (v * D) Yn')) (psmul (-s.prev) (pmul Yn' Y))
  ⟨v, Yn', E', padd (pmul s.W (pmul Y Y)) (pmul E' E'), pmul s.Z (pmul Y Y)⟩

/-- The state of a prefix `u₀ :: rest`. -/
def stOf (p : ℤ) : List ℤ → St
  | [] => St.init p 1
  | u0 :: rest => rest.foldl (St.step p) (St.init p u0)

/-- Certificates. `leaf`: `S > 1` on the interval; `zero`: the prefix is `1, 0, 0, …, 0`
(at least two zeros), handled by a closed form; `split m l r`: cut the interval at `m`;
`branch lo ks`: the next letter is `≥ lo` (checked at `lo − 1`), then the chain `ks` lists the
children `lo, lo + 1, …` (`kid`) and ends with the upper check (`done`); `ext k`: the subtree is
job `k` of a separately checked job list. -/
inductive Cert
  | leaf
  | zero
  | split (m : ℤ) (l r : Cert)
  | branch (lo : ℤ) (ks : Cert)
  | kid (c next : Cert)
  | done
  | ext (k : ℕ)

/-- A job: a certificate with its prefix and interval `[p, q]`. -/
abbrev Job := Cert × List ℤ × ℤ × ℤ

/-- Whether `l` is `1, 0, …, 0` with at least two zeros. -/
def isZeroRun : List ℤ → Bool
  | 1 :: 0 :: 0 :: rest => rest.all (· == 0)
  | _ => false

/-- Chain nodes carry a lower bound `v` on the next letter. -/
def isChain : Cert → Bool
  | .kid _ _ => true
  | .done => true
  | _ => false

/-- The checker. `pre` is the prefix, `s = stOf p pre`, the interval is `[p, q]` (scaled by `D`),
in chain nodes `v` is the next child, and `js` is the job list for `ext` nodes. -/
def chk (js : List Job) : Cert → List ℤ → St → ℤ → ℤ → ℤ → Bool
  | .leaf, _, s, p, q, _ => decide (0 < lb (q - p) (padd s.W (psmul (-1) s.Z)))
  | .zero, pre, _, _, _, _ => isZeroRun pre
  | .split m l r, pre, s, p, q, _ =>
      decide (p < m) && decide (m < q) && !isChain l && !isChain r && chk js l pre s p m 0 &&
        chk js r pre (stOf m pre) m q 0
  | .branch lo ks, pre, s, p, q, _ =>
      let s' := St.step p s (lo - 1)
      decide (0 < lb (q - p) (padd s'.W (psmul (-1) s'.Z))) &&
        decide (0 < lb (q - p) (psmul (-1) s'.E)) && chk js ks pre s p q lo
  | .kid c next, pre, s, p, q, v =>
      !isChain c && chk js c (pre ++ [v]) (St.step p s v) p q 0 && chk js next pre s p q (v + 1)
  | .done, _, s, p, q, v =>
      let s' := St.step p s v
      decide (0 < lb (q - p) (padd s'.W (psmul (-1) s'.Z))) && decide (0 < lb (q - p) s'.E)
  | .ext k, pre, _, p, q, _ =>
      match js[k]? with
      | some j => j.2.1 == pre && j.2.2.1 == p && j.2.2.2 == q
      | none => false

/-- A job is checked on its own, with no jobs of its own. -/
abbrev JobOk (j : Job) : Prop :=
  (!isChain j.1 && chk [] j.1 j.2.1 (stOf j.2.2.1 j.2.1) j.2.2.1 j.2.2.2 0) = true

/-! ### Soundness -/

/-- Real value of a polynomial. -/
def ev (t : ℝ) : Poly → ℝ
  | [] => 0
  | a :: p => a + t * ev t p

@[simp] lemma ev_nil (t : ℝ) : ev t [] = 0 := rfl
@[simp] lemma ev_cons (t : ℝ) (a : ℤ) (p : Poly) : ev t (a :: p) = a + t * ev t p := rfl

@[simp] lemma ev_padd (t : ℝ) : ∀ p q : Poly, ev t (padd p q) = ev t p + ev t q
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by simp [padd, ev_padd t p q]; ring

@[simp] lemma ev_psmul (t : ℝ) (c : ℤ) : ∀ p : Poly, ev t (psmul c p) = c * ev t p
  | [] => by simp [psmul]
  | a :: p => by simp [psmul, ev_psmul t c p]; ring

@[simp] lemma ev_pmul (t : ℝ) : ∀ p q : Poly, ev t (pmul p q) = ev t p * ev t q
  | [], q => by simp [pmul]
  | a :: p, q => by simp [pmul, ev_pmul t p q]; ring

/-- The Horner bound is a lower bound on `[0, w]`. -/
lemma lb_le {w : ℤ} {t : ℝ} (ht0 : 0 ≤ t) (htw : t ≤ w) : ∀ p : Poly, (lb w p : ℝ) ≤ ev t p
  | [] => by simp [lb]
  | a :: p => by
    have ih := lb_le ht0 htw p
    simp only [lb, ev_cons, Int.cast_add, Int.cast_min, Int.cast_zero, Int.cast_mul]
    have : min 0 ((w : ℝ) * lb w p) ≤ t * ev t p := by
      rcases le_or_gt 0 (lb w p : ℝ) with h | h
      · exact (min_le_left _ _).trans (mul_nonneg ht0 (h.trans ih))
      · refine (min_le_right _ _).trans ?_
        nlinarith
    linarith

lemma pos_of_lb {w : ℤ} {t : ℝ} (ht0 : 0 ≤ t) (htw : t ≤ w) {p : Poly} (h : 0 < lb w p) :
    0 < ev t p := lt_of_lt_of_le (by exact_mod_cast h) (lb_le ht0 htw p)

/-- The real recursion: state `(last letter, accₙ, Sₙ)`. -/
noncomputable def stepR (θ : ℝ) (s : ℤ × ℝ × ℝ) (v : ℤ) : ℤ × ℝ × ℝ :=
  (v, s.2.1 / θ + v - θ * s.1, s.2.2 + (s.2.1 / θ + v - θ * s.1) ^ 2 / θ ^ 2)

/-- The real state of a prefix. -/
noncomputable def rOf (θ : ℝ) : List ℤ → ℤ × ℝ × ℝ
  | [] => (1, 1, 1 / θ ^ 2)
  | u0 :: rest => rest.foldl (stepR θ) (u0, u0, (u0 : ℝ) ^ 2 / θ ^ 2)

lemma rOf_append (θ : ℝ) {l : List ℤ} (hl : l ≠ []) (v : ℤ) :
    rOf θ (l ++ [v]) = stepR θ (rOf θ l) v := by
  obtain ⟨u0, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [rOf, List.foldl_append]

lemma stOf_append (p : ℤ) {l : List ℤ} (hl : l ≠ []) (v : ℤ) :
    stOf p (l ++ [v]) = St.step p (stOf p l) v := by
  obtain ⟨u0, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [stOf, List.foldl_append]

/-- The invariant linking the checker state and the real state at `θ = (p + t)/D`. -/
def Inv (θ t : ℝ) (n : ℕ) (s : St) (r : ℤ × ℝ × ℝ) : Prop :=
  s.prev = r.1 ∧ ev t s.Yn = (D * θ) ^ n ∧ ev t s.E = D * (D * θ) ^ n * r.2.1 ∧
    ev t s.W = (D * θ) ^ (2 * n + 2) * r.2.2 ∧ ev t s.Z = (D * θ) ^ (2 * n + 2)

lemma inv_step {θ t : ℝ} {p : ℤ} (hθ : 0 < θ) (hY : (p : ℝ) + t = D * θ) {n : ℕ} {s : St}
    {r : ℤ × ℝ × ℝ} (h : Inv θ t n s r) (v : ℤ) :
    Inv θ t (n + 1) (St.step p s v) (stepR θ r v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hD : (D : ℝ) ≠ 0 := by norm_num [D]
  have hθ' : θ ≠ 0 := hθ.ne'
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [St.step, stepR, ev_padd, ev_psmul, ev_pmul, ev_cons, ev_nil, h2, h3, h4, h5, h1,
      Int.cast_neg, Int.cast_mul, Int.cast_one, mul_zero, add_zero, mul_one]
  · rw [hY]; ring
  · rw [hY]; field_simp; ring
  · rw [hY]; field_simp; ring
  · rw [hY]; ring

lemma inv_stOf {θ t : ℝ} {p : ℤ} (hθ : 0 < θ) (hY : (p : ℝ) + t = D * θ) :
    ∀ l : List ℤ, l ≠ [] → Inv θ t (l.length - 1) (stOf p l) (rOf θ l) := by
  intro l hl
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l v ih =>
    rcases eq_or_ne l [] with rfl | hl'
    · have hD : (D : ℝ) ≠ 0 := by norm_num [D]
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp [stOf, St.init, rOf, hY] <;> field_simp
    · rw [stOf_append p hl', rOf_append θ hl']
      have := inv_step hθ hY (ih hl') v
      have hlen : (l ++ [v]).length - 1 = l.length - 1 + 1 := by
        have := List.length_pos_of_ne_nil hl'; simp; omega
      rwa [hlen]

/-- The prefix `u₀, …, u_{n−1}`. -/
def pfx (u : ℕ → ℤ) (n : ℕ) : List ℤ := (List.range n).map u

lemma pfx_succ (u : ℕ → ℤ) (n : ℕ) : pfx u (n + 1) = pfx u n ++ [u n] := by
  simp [pfx, List.range_succ]

@[simp] lemma pfx_length (u : ℕ → ℤ) (n : ℕ) : (pfx u n).length = n := by simp [pfx]

/-- `u` is admissible at `θ`: all partial sums `S_N` are at most `1`. -/
def Good (u : ℕ → ℤ) (θ : ℝ) : Prop := ∀ N, (rOf θ (pfx u (N + 1))).2.2 ≤ 1

/-- Positivity of `W − Z` means `S > 1`. -/
lemma S_gt {θ t : ℝ} {n : ℕ} {s : St} {r : ℤ × ℝ × ℝ} (hθ : 0 < θ) (h : Inv θ t n s r)
    (hp : 0 < ev t (padd s.W (psmul (-1) s.Z))) : 1 < r.2.2 := by
  obtain ⟨-, -, -, h4, h5⟩ := h
  simp only [ev_padd, ev_psmul, h4, h5, Int.cast_neg, Int.cast_one] at hp
  have hpos : 0 < (D * θ : ℝ) ^ (2 * n + 2) := pow_pos (mul_pos (by norm_num [D]) hθ) _
  nlinarith

/-- Positivity (negativity) of `E` is the sign of `acc`. -/
lemma acc_pos {θ t : ℝ} {n : ℕ} {s : St} {r : ℤ × ℝ × ℝ} (hθ : 0 < θ) (h : Inv θ t n s r)
    (hp : 0 < ev t s.E) : 0 < r.2.1 := by
  obtain ⟨-, -, h3, -, -⟩ := h
  rw [h3] at hp
  have hpos : 0 < (D : ℝ) * (D * θ : ℝ) ^ n := mul_pos (by norm_num [D]) (pow_pos (mul_pos
    (by norm_num [D]) hθ) _)
  exact pos_of_mul_pos_right hp hpos.le

lemma acc_neg {θ t : ℝ} {n : ℕ} {s : St} {r : ℤ × ℝ × ℝ} (hθ : 0 < θ) (h : Inv θ t n s r)
    (hp : 0 < ev t (psmul (-1) s.E)) : r.2.1 < 0 := by
  obtain ⟨-, -, h3, -, -⟩ := h
  simp only [ev_psmul, h3, Int.cast_neg, Int.cast_one] at hp
  have hpos : 0 < (D : ℝ) * (D * θ : ℝ) ^ n := mul_pos (by norm_num [D]) (pow_pos (mul_pos
    (by norm_num [D]) hθ) _)
  nlinarith

/-- Monotonicity in the last letter: past a letter with `acc > 0` (`< 0`) and `S > 1`, larger
(smaller) letters also have `S > 1`. -/
lemma S_mono_up (θ : ℝ) (r : ℤ × ℝ × ℝ) {v w : ℤ} (hvw : v ≤ w)
    (ha : 0 < (stepR θ r v).2.1) (hS : 1 < (stepR θ r v).2.2) : 1 < (stepR θ r w).2.2 := by
  simp only [stepR] at ha hS ⊢
  have : (v : ℝ) ≤ w := by exact_mod_cast hvw
  have h2 : (r.2.1 / θ + v - θ * r.1) ^ 2 ≤ (r.2.1 / θ + w - θ * r.1) ^ 2 := by nlinarith
  have := div_le_div_of_nonneg_right h2 (sq_nonneg θ)
  linarith

lemma S_mono_down (θ : ℝ) (r : ℤ × ℝ × ℝ) {v w : ℤ} (hvw : w ≤ v)
    (ha : (stepR θ r v).2.1 < 0) (hS : 1 < (stepR θ r v).2.2) : 1 < (stepR θ r w).2.2 := by
  simp only [stepR] at ha hS ⊢
  have : (w : ℝ) ≤ v := by exact_mod_cast hvw
  have h2 : (r.2.1 / θ + v - θ * r.1) ^ 2 ≤ (r.2.1 / θ + w - θ * r.1) ^ 2 := by nlinarith
  have := div_le_div_of_nonneg_right h2 (sq_nonneg θ)
  linarith

/-! ### The zero run `1, 0, 0, …` -/

/-- Closed form along `1, 0, …, 0` (`k ≥ 1` zeros). -/
lemma rOf_zeros {θ : ℝ} (hθ : 0 < θ) {u : ℕ → ℤ} (h0 : u 0 = 1) :
    ∀ k ≥ 1, (∀ i, 1 ≤ i → i ≤ k → u i = 0) →
      rOf θ (pfx u (k + 1)) = (0, -(θ ^ 2 - 1) / θ ^ k, 1 - (θ ^ 2 - 1) / θ ^ (2 * k + 2)) := by
  have hθ' : θ ≠ 0 := hθ.ne'
  intro k hk hz
  induction k, hk using Nat.le_induction with
  | base =>
    have : pfx u 2 = [1, 0] := by simp [pfx, List.range_succ, h0, hz 1 le_rfl le_rfl]
    rw [this]
    simp only [rOf, List.foldl, stepR, Prod.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩ <;> push_cast <;> field_simp <;> ring
  | succ k hk ih =>
    rw [pfx_succ, rOf_append θ (by simp [pfx]), ih (fun i h1 h2 => hz i h1 (by omega)),
      hz (k + 1) (by omega) le_rfl]
    simp only [stepR, Prod.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩ <;> push_cast <;> field_simp <;> ring

/-- The last step of the zero run: a nonzero letter after at least two zeros overshoots. -/
lemma zero_final {θ y : ℝ} (h1 : 1.499 ≤ θ) (h2 : θ ≤ 1.501) (hy0 : 0 < y)
    (hy : y * θ ^ 2 ≤ 1) {z : ℤ} (hz : z ≠ 0) :
    (θ ^ 2 - 1) * y ^ 2 < ((z : ℝ) - (θ ^ 2 - 1) * y / θ) ^ 2 := by
  have hθ : 0 < θ := by linarith
  set ε := (θ ^ 2 - 1) * y / θ with hε
  have hA : 0 < θ ^ 2 - 1 := by nlinarith
  have hy' : y ≤ 1 / θ ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hy
  have hθ2 : 2.247 ≤ θ ^ 2 := by nlinarith
  have hyb : y ≤ 0.4451 := hy'.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 0.38 := by
    rw [hε, div_le_iff₀ hθ]; nlinarith
  have hR : (θ ^ 2 - 1) * y ^ 2 ≤ 0.25 := by
    have : y ^ 2 ≤ 0.4451 * y := by nlinarith
    have : y * (θ ^ 2 - 1) ≤ 1 := by nlinarith
    nlinarith
  have hz' : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
  have : (0.62 : ℝ) ^ 2 ≤ ((z : ℝ) - ε) ^ 2 := by
    rcases le_or_gt 0 (z : ℝ) with hz0 | hz0
    · rw [abs_of_nonneg hz0] at hz'; nlinarith
    · rw [abs_of_neg hz0] at hz'; nlinarith
  linarith

/-- **The zero run dies.** If `u` starts `1, 0, 0`, is admissible at `θ ∈ [1.499, 1.501]` and has
a nonzero letter after `u₀`, contradiction. -/
theorem zero_run {θ : ℝ} (h1 : 1.499 ≤ θ) (h2 : θ ≤ 1.501) {u : ℕ → ℤ} (h0 : u 0 = 1)
    (hu1 : u 1 = 0) (hu2 : u 2 = 0) (hg : Good u θ) (hnz : ∃ n ≥ 1, u n ≠ 0) : False := by
  classical
  have hθ : 0 < θ := by linarith
  let m := Nat.find hnz
  have hm : m ≥ 1 ∧ u m ≠ 0 := Nat.find_spec hnz
  have hlt : ∀ i, 1 ≤ i → i < m → u i = 0 := fun i hi him => by
    by_contra h; exact Nat.find_min hnz him ⟨hi, h⟩
  have hm3 : 3 ≤ m := by
    by_contra h
    interval_cases hm' : m
    · omega
    · exact hm.2 hu1
    · exact hm.2 hu2
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk2 : 2 ≤ k := by omega
  have hz : ∀ i, 1 ≤ i → i ≤ k → u i = 0 := fun i hi hik => hlt i hi (by omega)
  have hS := hg m
  rw [pfx_succ, rOf_append θ (by simp [pfx]; omega), hk,
    rOf_zeros hθ h0 k (by omega) hz] at hS
  simp only [stepR] at hS
  have hθk : θ ^ 2 ≤ θ ^ k := pow_le_pow_right₀ (by linarith) hk2
  set y := 1 / θ ^ k with hy
  have hy0 : 0 < y := by positivity
  have hyθ : y * θ ^ 2 ≤ 1 := by
    rw [hy, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact hθk
  have key := zero_final h1 h2 hy0 hyθ (hk ▸ hm.2)
  have e1 : -(θ ^ 2 - 1) / θ ^ k / θ + (u (k + 1) : ℝ) - θ * ((0 : ℤ) : ℝ) =
      (u (k + 1) : ℝ) - (θ ^ 2 - 1) * y / θ := by rw [hy]; push_cast; ring
  have e2 : (θ ^ 2 - 1) / θ ^ (2 * k + 2) = (θ ^ 2 - 1) * y ^ 2 / θ ^ 2 := by
    rw [hy]; field_simp; ring
  rw [e1, e2] at hS
  have : (θ ^ 2 - 1) * y ^ 2 / θ ^ 2 < ((u (k + 1) : ℝ) - (θ ^ 2 - 1) * y / θ) ^ 2 / θ ^ 2 :=
    div_lt_div_of_pos_right key (by positivity)
  linarith

/-! ### Soundness of the checker -/

lemma isZeroRun_spec {pre : List ℤ} (h : isZeroRun pre = true) :
    ∃ rest, pre = 1 :: 0 :: 0 :: rest := by
  match pre, h with
  | 1 :: 0 :: 0 :: rest, _ => exact ⟨rest, rfl⟩

/-- The content of a job: no admissible `u` with its prefix, for `θ` in its interval. -/
def Sound (j : Job) : Prop :=
  ∀ (θ : ℝ) (u : ℕ → ℤ), j.2.1 ≠ [] → (j.2.2.1 : ℝ) ≤ D * θ → D * θ ≤ j.2.2.2 → 1.499 ≤ θ →
    θ ≤ 1.501 → pfx u j.2.1.length = j.2.1 → u 0 = 1 → Good u θ → (∃ n ≥ 1, u n ≠ 0) → False

/-- **Soundness.** A certificate accepted by `chk` excludes every admissible `u` with prefix
`pre` (and, in chain nodes, next letter at least `v`) for all `θ` in the interval. -/
theorem chk_sound (js : List Job) (hjs : ∀ j ∈ js, Sound j) :
    ∀ (c : Cert) (pre : List ℤ) (p q v : ℤ) (θ : ℝ) (u : ℕ → ℤ),
    pre ≠ [] → chk js c pre (stOf p pre) p q v = true → (p : ℝ) ≤ D * θ → D * θ ≤ q →
    1.499 ≤ θ → θ ≤ 1.501 → pfx u pre.length = pre → u 0 = 1 → Good u θ →
    (∃ n ≥ 1, u n ≠ 0) → (isChain c = true → v ≤ u pre.length) → False := by
  intro c
  induction c with
  | leaf =>
    intro pre p q v θ u hpre hc hp hq h1 h2 hu _ hg _ _
    have hθ : 0 < θ := by linarith
    simp only [chk, decide_eq_true_eq] at hc
    have hinv := inv_stOf hθ (show (p : ℝ) + (D * θ - p) = D * θ by ring) pre hpre
    have hS := S_gt hθ hinv (pos_of_lb (by linarith) (by push_cast; linarith) hc)
    have hl : pre.length = pre.length - 1 + 1 := by
      have := List.length_pos_of_ne_nil hpre; omega
    have := hg (pre.length - 1)
    rw [← hl, hu] at this
    linarith
  | zero =>
    intro pre p q v θ u hpre hc hp hq h1 h2 hu h0 hg hnz _
    obtain ⟨rest, rfl⟩ := isZeroRun_spec hc
    have e : ∀ i, i < 3 → u i = [1, 0, 0][i]! := fun i hi => by
      have := congrArg (fun l => l[i]!) hu
      simp only [pfx, List.length_cons] at this
      interval_cases i <;> simpa using this
    exact zero_run h1 h2 h0 (e 1 (by norm_num)) (e 2 (by norm_num)) hg hnz
  | split m l r ihl ihr =>
    intro pre p q v θ u hpre hc hp hq h1 h2 hu h0 hg hnz _
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨-, -⟩, hcl⟩, hcr⟩, hl⟩, hr⟩ := hc
    rcases le_or_gt (D * θ) (m : ℝ) with h | h
    · exact ihl pre p m 0 θ u hpre hl hp h h1 h2 hu h0 hg hnz (by simp_all)
    · exact ihr pre m q 0 θ u hpre hr h.le hq h1 h2 hu h0 hg hnz (by simp_all)
  | branch lo ks ihks =>
    intro pre p q v θ u hpre hc hp hq h1 h2 hu h0 hg hnz _
    have hθ : 0 < θ := by linarith
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hS, hE⟩, hks⟩ := hc
    have hY : (p : ℝ) + (D * θ - p) = D * θ := by ring
    have ht0 : (0 : ℝ) ≤ D * θ - p := by linarith
    have htw : D * θ - p ≤ ((q - p : ℤ) : ℝ) := by push_cast; linarith
    have hinv := inv_step hθ hY (inv_stOf hθ hY pre hpre) (lo - 1)
    have hS' := S_gt hθ hinv (pos_of_lb ht0 htw hS)
    have hE' := acc_neg hθ hinv (pos_of_lb ht0 htw hE)
    rcases le_or_gt lo (u pre.length) with hlo | hlo
    · exact ihks pre p q lo θ u hpre hks hp hq h1 h2 hu h0 hg hnz (fun _ => hlo)
    · have := S_mono_down θ (rOf θ pre) (show u pre.length ≤ lo - 1 by omega) hE' hS'
      have hg' := hg pre.length
      rw [pfx_succ, hu, rOf_append θ hpre] at hg'
      linarith
  | kid c next ihc ihn =>
    intro pre p q v θ u hpre hc hp hq h1 h2 hu h0 hg hnz hv
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨hcc, hc1⟩, hc2⟩ := hc
    rcases eq_or_lt_of_le (hv rfl) with he | hlt
    · rw [← stOf_append p hpre] at hc1
      refine ihc (pre ++ [v]) p q 0 θ u (by simp) hc1 hp hq h1 h2 ?_ h0 hg hnz
        (by simp_all)
      rw [List.length_append, List.length_singleton, pfx_succ, hu, he]
    · exact ihn pre p q (v + 1) θ u hpre hc2 hp hq h1 h2 hu h0 hg hnz (fun _ => by omega)
  | done =>
    intro pre p q v θ u hpre hc hp hq h1 h2 hu _ hg _ hv
    have hθ : 0 < θ := by linarith
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hS, hE⟩ := hc
    have hY : (p : ℝ) + (D * θ - p) = D * θ := by ring
    have ht0 : (0 : ℝ) ≤ D * θ - p := by linarith
    have htw : D * θ - p ≤ ((q - p : ℤ) : ℝ) := by push_cast; linarith
    have hinv := inv_step hθ hY (inv_stOf hθ hY pre hpre) v
    have hS' := S_gt hθ hinv (pos_of_lb ht0 htw hS)
    have hE' := acc_pos hθ hinv (pos_of_lb ht0 htw hE)
    have := S_mono_up θ (rOf θ pre) (hv rfl) hE' hS'
    have hg' := hg pre.length
    rw [pfx_succ, hu, rOf_append θ hpre] at hg'
    linarith
  | ext k =>
    intro pre p q v θ u hpre hc hp hq h1 h2 hu h0 hg hnz _
    simp only [chk] at hc
    split at hc
    · rename_i j hj
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hpre', hp'⟩, hq'⟩ := hc
      refine hjs j (List.mem_of_getElem? hj) θ u ?_ ?_ ?_ h1 h2 ?_ h0 hg hnz <;>
        simp only [hpre', hp', hq'] <;> assumption
    · exact absurd hc (by simp)

/-- A checked job is sound. -/
theorem JobOk.sound {j : Job} (h : JobOk j) : Sound j := by
  intro θ u hpre hp hq h1 h2 hu h0 hg hnz
  simp only [JobOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact chk_sound [] (by simp) j.1 j.2.1 j.2.2.1 j.2.2.2 0 θ u hpre h.2 hp hq h1 h2 hu h0 hg hnz
    (fun hc => absurd hc (by simp [h.1]))

end Kol.HM
