/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.BiasedFixed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Biased fixed laws: types with infinite rays, path counts, and the converse (Theorem 1(b))

A type is a letter with an infinite ray of phase bits (`IT`); equality is equality of the whole
ray. `kidsI` lists its children, `word n t` is the word of the `n`-tile and `L n t` its length.

For a root `e`, `lev e j` lists the ends of the paths of length `j` from `e` that do not visit `e`
at times `1, …, j`, with multiplicity. So `s_{j,t} = count t (lev e j)`, and
`fr e j = f_{j+1}` counts the first returns at time `j + 1`.

* `CondR`, `CondS`, `CondV`: the tests (R), (S), (V) at `z = 1/b`.
* `lam_kids`: the eigenrow `qM = bq` (Step 1 of Theorem 1(a)), as an identity of functionals.
* `converse`: **Theorem 1(b)** from the conclusions (N1), (N2) of Proposition 4.1.
-/

namespace Kol
namespace BFL

open List Filter Topology Kol.Pack
open scoped ENNReal

/-- A type: a letter (`true` = 2) and an infinite ray of phase bits. -/
abbrev IT := Bool × (ℕ → Bool)

/-- The shift on rays. -/
def sh (x : ℕ → Bool) : ℕ → Bool := fun n => x (n + 1)

/-- The map `g_c` on rays; its first `n` bits are `g_c` of the first `n` bits. -/
def gr (c : Bool) (x : ℕ → Bool) : ℕ → Bool := fun n => (Bf [c] (pref (n + 1) x)).getD n false

/-- The ordered children of a type. -/
def kidsI (t : IT) : List IT :=
  if t.1 then [(t.2 0, sh t.2), (t.2 0, gr (t.2 0) (sh t.2))] else [(t.2 0, sh t.2)]

/-- The word of the `n`-tile of a type. -/
def word (n : ℕ) (t : IT) : List Bool := Wf [t.1] (pref n t.2)

/-- The length of the `n`-tile. -/
def L (n : ℕ) (t : IT) : ℕ := (word n t).length

lemma length_pref (n : ℕ) (x : ℕ → Bool) : (pref n x).length = n := by simp [pref]

lemma pref_succ (n : ℕ) (x : ℕ → Bool) : pref (n + 1) x = x 0 :: pref n (sh x) := by
  simp [pref, List.ofFn_succ, sh]

lemma pref_succ_last (n : ℕ) (x : ℕ → Bool) : pref (n + 1) x = pref n x ++ [x n] := by
  rw [pref, pref, List.ofFn_succ_last]; simp

lemma Bf_take : ∀ (n : ℕ) (w ts : List Bool), Bf w (ts.take n) = (Bf w ts).take n
  | 0, w, ts => by simp [Bf]
  | n + 1, w, [] => by simp [Bf]
  | n + 1, w, t :: ts => by simp [Bf, Bf_take n]

lemma pref_take {m n : ℕ} (h : m ≤ n) (x : ℕ → Bool) : (pref n x).take m = pref m x := by
  apply List.ext_getElem
  · simp [length_pref, h]
  · intro i h1 h2; simp [pref]

lemma pref_gr (n : ℕ) (c : Bool) (x : ℕ → Bool) : pref n (gr c x) = Bf [c] (pref n x) := by
  apply List.ext_getElem
  · rw [length_pref, BF.length_Bf', length_pref]
  · intro i h1 h2
    rw [length_pref] at h1
    have e : Bf [c] (pref (i + 1) x) = (Bf [c] (pref n x)).take (i + 1) := by
      rw [← Bf_take, pref_take h1]
    simp only [pref, List.getElem_ofFn, gr]
    change (Bf [c] (pref (i + 1) x)).getD i false = _
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self i),
      List.getElem?_eq_getElem h2]
    rfl

lemma ext_pref {x y : ℕ → Bool} (h : ∀ n, pref n x = pref n y) : x = y := by
  funext n
  have := h (n + 1)
  rw [pref_succ_last, pref_succ_last, h n] at this
  simpa using this

/-- The note's recursion `g_i(c,y) = (1 - c, g_{1+c}^i y)`. -/
theorem gr_rec (i : Bool) (x : ℕ → Bool) :
    gr i x 0 = !x 0 ∧ sh (gr i x) = (gr (x 0))^[val i] (sh x) := by
  have h : ∀ n, pref (n + 1) (gr i x) = (!x 0) :: Bf (replicate (val i) (x 0)) (pref n (sh x)) := by
    intro n
    rw [pref_gr, pref_succ, Bf]
    simp [E]
  refine ⟨by have := h 0; rw [pref_succ] at this; exact (List.cons.inj this).1, ext_pref fun n => ?_⟩
  have h2 := h n
  rw [pref_succ] at h2
  rw [(List.cons.inj h2).2]
  cases i
  · simp [val, pref_gr]
  · simp only [val, ↓reduceIte, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, pref_gr]
    rw [show replicate 2 (x 0) = [x 0] ++ [x 0] from rfl, Bf_append]

lemma word_zero (t : IT) : word 0 t = [t.1] := by simp [word, pref, Wf]

lemma word_succ_last (n : ℕ) (t : IT) : word (n + 1) t = E (t.2 n) (word n t) := by
  rw [word, pref_succ_last, Wf_tsapp]; rfl

lemma word_succ (n : ℕ) (t : IT) : word (n + 1) t = (kidsI t).flatMap (word n) := by
  obtain ⟨a, x⟩ := t
  cases a
  · simp [word, kidsI, pref_succ, Wf, E, val]
  · simp only [word, kidsI, pref_succ, Wf, E, val, ↓reduceIte, append_nil, flatMap_cons,
      flatMap_nil]
    rw [show replicate 2 (x 0) = [x 0] ++ [x 0] from rfl, Wf_append, pref_gr]

/-- The level-`m` descendants, in order. -/
def desc (m : ℕ) (t : IT) : List IT := (fun l => l.flatMap kidsI)^[m] [t]

lemma flatMap_iter (n : ℕ) : ∀ (m : ℕ) (l : List IT),
    ((fun l => l.flatMap kidsI)^[m] l).flatMap (word n) = l.flatMap (word (n + m))
  | 0, l => rfl
  | m + 1, l => by
    rw [Function.iterate_succ_apply, flatMap_iter n m, flatMap_assoc]
    congr 1; funext t; rw [← word_succ]; rfl

/-- The `(k+m)`-tile is the concatenation of the `k`-tiles of the level-`m` descendants. -/
lemma word_desc (k m : ℕ) (t : IT) : word (k + m) t = (desc m t).flatMap (word k) := by
  rw [desc, flatMap_iter]; simp

lemma L_zero (t : IT) : L 0 t = 1 := by simp [L, word_zero]

lemma L_one (t : IT) : L 1 t = val t.1 := by simp [L, word_succ_last, word_zero, E]

lemma L_succ (n : ℕ) (t : IT) : L (n + 1) t = ((kidsI t).map (L n)).sum := by
  rw [L, word_succ, length_flatMap]; rfl

/-! ### Functionals on lists -/

lemma sum_flatMap (F : IT → ℝ≥0∞) (l : List IT) :
    ((l.flatMap kidsI).map F).sum = (l.map fun t => ((kidsI t).map F).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [flatMap_cons, ih]

open Classical in
lemma tsum_count (F : IT → ℝ≥0∞) (l : List IT) :
    ∑' u, (l.count u : ℝ≥0∞) * F u = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : ∀ u, ((a :: l).count u : ℝ≥0∞) * F u =
        (l.count u : ℝ≥0∞) * F u + if u = a then F u else 0 := by
      intro u
      rw [count_cons]
      by_cases h : u = a
      · subst h; simp [add_mul]
      · have h' : ¬ a = u := fun h' => h h'.symm
        simp [h, h']
    simp_rw [e]
    rw [_root_.tsum_add, ih, tsum_ite_eq, map_cons, sum_cons, add_comm]

lemma sum_mul_left (c : ℝ≥0∞) (F : IT → ℝ≥0∞) (l : List IT) :
    (l.map fun t => c * F t).sum = c * (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

lemma sum_mono {F G : IT → ℝ≥0∞} {l : List IT} (h : ∀ t ∈ l, F t ≤ G t) :
    (l.map F).sum ≤ (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [map_cons, sum_cons]
    exact add_le_add (h a (by simp)) (ih fun t ht => h t (by simp [ht]))

/-! ### Paths from a root -/

section Paths
open Classical

/-- Ends of the paths of length `j` from `e` with no visit to `e` at times `1, …, j`. -/
noncomputable def lev (e : IT) : ℕ → List IT
  | 0 => [e]
  | j + 1 => ((lev e j).flatMap kidsI).filter fun t => t ≠ e

/-- `fr e j = f_{j+1}`: paths from `e` that return to `e` at time `j + 1` for the first time. -/
noncomputable def fr (e : IT) (j : ℕ) : ℕ := ((lev e j).flatMap kidsI).count e

/-- `∑_j z^j ∑_t s_{j,t} F(t)`. -/
noncomputable def lam (e : IT) (z : ℝ≥0∞) (F : IT → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' j, z ^ j * ((lev e j).map F).sum

/-- **(R)** `∑_{j ≥ 1} f_j z^j = 1`. -/
def CondR (e : IT) (z : ℝ≥0∞) : Prop := ∑' j, (fr e j : ℝ≥0∞) * z ^ (j + 1) = 1

/-- `S = ∑_j s_j z^j`. -/
noncomputable def SS (e : IT) (z : ℝ≥0∞) : ℝ≥0∞ := ∑' j, ((lev e j).length : ℝ≥0∞) * z ^ j

/-- **(S)** `S < ∞`. -/
def CondS (e : IT) (z : ℝ≥0∞) : Prop := SS e z ≠ ∞

/-- The probability row `q_t = S⁻¹ ∑_j s_{j,t} z^j`. -/
noncomputable def qrow (e : IT) (z : ℝ≥0∞) (t : IT) : ℝ≥0∞ :=
  (SS e z)⁻¹ * ∑' j, ((lev e j).count t : ℝ≥0∞) * z ^ j

/-- `|L_{k+1}(t) - b L_k(t)|`. -/
noncomputable def dev (b : ℝ) (k : ℕ) (t : IT) : ℝ≥0∞ :=
  ENNReal.ofReal |(L (k + 1) t : ℝ) - b * L k t|

/-- `D_k = b^{-k} ∑_t q_t |L_{k+1}(t) - b L_k(t)|`, with `z = 1/b`. -/
noncomputable def Dk (e : IT) (b : ℝ) (z : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  z ^ k * ∑' t, qrow e z t * dev b k t

/-- **(V)** `∑_k D_k < ∞`. -/
def CondV (e : IT) (b : ℝ) (z : ℝ≥0∞) : Prop := ∑' k, Dk e b z k ≠ ∞

variable {e : IT} {z : ℝ≥0∞}

lemma lam_one : lam e z (fun _ => 1) = SS e z := by
  simp only [lam, SS, map_const', sum_replicate, nsmul_eq_mul, mul_one]
  exact tsum_congr fun j => mul_comm _ _

lemma lam_mul (c : ℝ≥0∞) (F : IT → ℝ≥0∞) : lam e z (fun t => c * F t) = c * lam e z F := by
  simp only [lam, sum_mul_left]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun j => by ring

lemma lam_mono {F G : IT → ℝ≥0∞} (h : ∀ t, F t ≤ G t) : lam e z F ≤ lam e z G :=
  _root_.tsum_le_tsum fun _ => mul_le_mul_right (sum_mono fun t _ => h t) _

lemma lam_add (F G : IT → ℝ≥0∞) : lam e z (fun t => F t + G t) = lam e z F + lam e z G := by
  simp only [lam, ← _root_.tsum_add, ← mul_add]
  congr 1; funext j; congr 1
  induction lev e j with
  | nil => simp
  | cons a l ih => simp only [map_cons, sum_cons, ih]; ring

/-- The functional of the row `q`. -/
lemma tsum_qrow (F : IT → ℝ≥0∞) : ∑' t, qrow e z t * F t = (SS e z)⁻¹ * lam e z F := by
  simp only [qrow, lam, mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  simp_rw [← ENNReal.tsum_mul_right]
  rw [_root_.tsum_comm]
  refine tsum_congr fun j => ?_
  rw [← tsum_count, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun t => by ring

lemma sum_filter_ne (F : IT → ℝ≥0∞) (l : List IT) :
    (l.map F).sum = ((l.filter fun t => t ≠ e).map F).sum + l.count e * F e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = e
    · subst h; simp only [map_cons, sum_cons, ih, count_cons_self]; simp; ring
    · simp only [map_cons, sum_cons, ih, count_cons_of_ne h]
      rw [filter_cons_of_pos (by simpa using h)]; simp; ring

/-- **Step 1, the eigenrow** `qM = bq`, as an identity of functionals. -/
theorem lam_kids (hR : CondR e z) (F : IT → ℝ≥0∞) :
    z * lam e z (fun t => ((kidsI t).map F).sum) = lam e z F := by
  have h1 : z * lam e z (fun t => ((kidsI t).map F).sum) =
      ∑' j, (z ^ (j + 1) * ((lev e (j + 1)).map F).sum + fr e j * z ^ (j + 1) * F e) := by
    rw [lam, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [← sum_flatMap, sum_filter_ne (e := e)]
    rw [lev, fr]; ring
  have h0 : z ^ 0 * ((lev e 0).map F).sum = F e := by simp [lev]
  have h2 : lam e z F = F e + ∑' j, z ^ (j + 1) * ((lev e (j + 1)).map F).sum := by
    rw [lam, tsum_eq_zero_add' CompleteLattice.summable, h0]
  rw [h1, h2, _root_.tsum_add, ENNReal.tsum_mul_right, hR, one_mul, add_comm]

lemma lam_kids_iter (hR : CondR e z) (F : IT → ℝ≥0∞) (m : ℕ) :
    z ^ m * lam e z (fun t => ((desc m t).map F).sum) = lam e z F := by
  induction m generalizing F with
  | zero => simp [desc]
  | succ m ih =>
    have h : ∀ t, ((desc (m + 1) t).map F).sum =
        ((desc m t).map fun u => ((kidsI u).map F).sum).sum := fun t => by
      rw [desc, Function.iterate_succ_apply', sum_flatMap]; rfl
    simp_rw [h]
    rw [pow_succ', mul_assoc, ih, lam_kids hR]

/-- `(qM)_u = b q_u` for every type `u`, written `z ∑_t q_t M_{tu} = q_u`. -/
theorem qrow_eigen (hR : CondR e z) (u : IT) :
    z * ∑' t, qrow e z t * ((kidsI t).count u : ℝ≥0∞) = qrow e z u := by
  have h1 : ∀ t, ((kidsI t).count u : ℝ≥0∞) =
      ((kidsI t).map fun v => if v = u then (1 : ℝ≥0∞) else 0).sum := fun t => by
    rw [← tsum_count]; simp
  have h2 : ∀ t, qrow e z t = qrow e z t * 1 := fun t => (mul_one _).symm
  simp_rw [h1]
  rw [tsum_qrow, mul_left_comm, lam_kids hR, ← tsum_qrow]
  simp

lemma lam_L (hR : CondR e z) (n : ℕ) : z ^ n * lam e z (fun t => (L n t : ℝ≥0∞)) = SS e z := by
  rw [← lam_one, ← lam_kids_iter hR (fun _ => 1) n]
  congr 2; funext t
  have := congrArg List.length (word_desc 0 n t)
  rw [zero_add] at this
  rw [L, this, length_flatMap]
  simp only [word_zero, length_singleton, map_const', sum_replicate, smul_eq_mul, mul_one,
    nsmul_eq_mul]

/-! ### Theorem 1(b): from Proposition 4.1 to (R), (S), (V) -/

/-- The conclusions (N1), (N2) of the imported Proposition 4.1, for the law `Q` of the marked type
at the origin (a purely atomic probability on types) and the limits `H`; `z = 1/b`. -/
structure Prop41 (b : ℝ) (z : ℝ≥0∞) (Q H : IT → ℝ≥0∞) : Prop where
  sum_Q : ∑' t, Q t = 1
  eigen : ∀ u, z * ∑' t, Q t * ((kidsI t).count u : ℝ≥0∞) = Q u
  summ : ∑' k, z ^ k * ∑' t, Q t * dev b k t ≠ ∞
  lim : ∀ t, Q t ≠ 0 → Tendsto (fun n => z ^ n * (L n t : ℝ≥0∞)) atTop (𝓝 (H t))
  sum_QH : ∑' t, Q t * H t = 1
  harm : ∀ t, Q t ≠ 0 → z * ((kidsI t).map H).sum = H t

variable {b : ℝ} {Q H : IT → ℝ≥0∞}

lemma Prop41.functional (h : Prop41 b z Q H) (F : IT → ℝ≥0∞) :
    z * ∑' t, Q t * ((kidsI t).map F).sum = ∑' u, Q u * F u := by
  have h1 : ∀ u, Q u * F u = ∑' t, z * (Q t * (((kidsI t).count u : ℝ≥0∞) * F u)) := fun u => by
    conv_lhs => rw [← h.eigen u]
    rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => by ring
  simp_rw [h1]
  rw [_root_.tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_count]

lemma Prop41.kid (h : Prop41 b z Q H) (hz : z ≠ 0) {t u : IT} (ht : Q t ≠ 0) (hu : u ∈ kidsI t) :
    Q u ≠ 0 := by
  rw [← h.eigen u]
  refine mul_ne_zero hz fun h0 => ?_
  rcases mul_eq_zero.mp (tsum_eq_zero_iff.mp h0 t) with h1 | h1
  · exact ht h1
  · exact List.count_eq_zero.mp (Nat.cast_eq_zero.mp h1) hu

lemma Prop41.H_ne_top (h : Prop41 b z Q H) {t : IT} (ht : Q t ≠ 0) : H t ≠ ∞ := by
  intro hH
  have : Q t * H t ≤ 1 := h.sum_QH ▸ _root_.le_tsum (fun t => Q t * H t) t
  rw [hH, ENNReal.mul_top ht] at this
  simp at this

/-- An active double exists. -/
lemma Prop41.exists_double (h : Prop41 b z Q H) (hz : z ≠ 0) (hz1 : z < 1) :
    ∃ e : IT, e.1 = true ∧ Q e ≠ 0 ∧ H e ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ : ∃ t, Q t * H t ≠ 0 := by
    by_contra h0; push Not at h0
    have := h.sum_QH; simp [h0] at this
  have hQ : Q t ≠ 0 := left_ne_zero_of_mul ht
  have hH : H t ≠ 0 := right_ne_zero_of_mul ht
  have hL : ∀ n, ∀ u, Q u ≠ 0 → H u ≠ 0 → L n u = 1 := by
    intro n
    induction n with
    | zero => intro u _ _; exact L_zero u
    | succ n ih =>
      intro u hu hHu
      obtain ⟨a, x⟩ := u
      cases a
      · have hk : kidsI (false, x) = [(x 0, sh x)] := rfl
        have h1 := h.harm _ hu
        rw [hk] at h1
        rw [L_succ, hk]
        simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero] at h1 ⊢
        refine ih _ (h.kid hz hu (by rw [hk]; simp)) fun h0 => hHu ?_
        rw [← h1, h0, mul_zero]
      · exact absurd (hcon _ rfl hu) hHu
  have h1 := h.lim t hQ
  simp_rw [fun n => hL n t hQ hH, Nat.cast_one, mul_one] at h1
  exact hH (tendsto_nhds_unique h1 (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hz1))

/-- Weight of the paths from `t` that avoid `e` at times `1, …, j`, with end weight `H`. -/
noncomputable def av (e : IT) (z : ℝ≥0∞) (H : IT → ℝ≥0∞) : ℕ → IT → ℝ≥0∞
  | 0 => H
  | j + 1 => fun t => z * ((kidsI t).map fun u => if u = e then 0 else av e z H j u).sum

lemma sum_filter_ite (F : IT → ℝ≥0∞) (l : List IT) :
    ((l.filter fun t => t ≠ e).map F).sum = (l.map fun u => if u = e then 0 else F u).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = e
    · subst h; simpa using ih
    · rw [filter_cons_of_pos (by simpa using h)]; simp only [map_cons, sum_cons, ih, h, ↓reduceIte]

lemma lev_av (i j : ℕ) :
    z ^ j * ((lev e j).map (av e z H i)).sum = av e z H (i + j) e := by
  induction j generalizing i with
  | zero => simp [lev]
  | succ j ih =>
    rw [show i + (j + 1) = (i + 1) + j by ring, ← ih (i + 1), lev, sum_filter_ite, sum_flatMap]
    simp only [av, sum_mul_left]; ring

/-- `Q_e ∑_j P(no return before time j) ≤ 1`: the finite mean return time (Kac). -/
lemma Prop41.kac (h : Prop41 b z Q H) (J : ℕ) :
    ∑' t, Q t * av e z H J t + Q e * ∑ j ∈ Finset.range J, av e z H j e = 1 := by
  induction J with
  | zero => simpa [av] using h.sum_QH
  | succ J ih =>
    rw [← ih, Finset.sum_range_succ, mul_add, add_comm (Q e * _) (Q e * av e z H J e), ← add_assoc]
    congr 1
    have h1 : ∑' t, Q t * av e z H (J + 1) t =
        ∑' u, Q u * if u = e then 0 else av e z H J u := by
      rw [← h.functional (fun u => if u = e then 0 else av e z H J u), ← ENNReal.tsum_mul_left]
      exact tsum_congr fun t => by simp only [av]; ring
    rw [h1, ← tsum_ite_eq e (fun u => Q u * av e z H J u), ← _root_.tsum_add]
    refine tsum_congr fun u => ?_
    by_cases hu : u = e <;> simp [hu]

lemma Prop41.lev_atom (h : Prop41 b z Q H) (hz : z ≠ 0) (he : Q e ≠ 0) (j : ℕ) :
    ∀ t ∈ lev e j, Q t ≠ 0 := by
  induction j with
  | zero => intro t ht; simp only [lev, mem_singleton] at ht; rwa [ht]
  | succ j ih =>
    intro t ht
    simp only [lev, mem_filter, mem_flatMap] at ht
    obtain ⟨⟨u, hu, hk⟩, -⟩ := ht
    exact h.kid hz (ih u hu) hk

/-- **(R)** at an active state. -/
theorem Prop41.condR (h : Prop41 b z Q H) (hz : z ≠ 0) (he : Q e ≠ 0) (hH : H e ≠ 0) :
    CondR e z := by
  have hbal : ∀ J, av e z H J e + (∑ j ∈ Finset.range J, (fr e j : ℝ≥0∞) * z ^ (j + 1)) * H e
      = H e := by
    intro J
    induction J with
    | zero => simp [av]
    | succ J ih =>
      conv_rhs => rw [← ih]
      rw [Finset.sum_range_succ, add_mul, add_comm (_ * H e) (_ * H e), ← add_assoc]
      congr 1
      have e1 := lev_av (e := e) (z := z) (H := H) 0 J
      have e2 := lev_av (e := e) (z := z) (H := H) 0 (J + 1)
      rw [zero_add] at e1 e2
      rw [← e1, ← e2]
      have : ((lev e J).map (av e z H 0)).sum =
          z * ((lev e J).map fun t => ((kidsI t).map H).sum).sum := by
        rw [← sum_mul_left]
        congr 1
        exact map_congr_left fun t ht => (h.harm t (h.lev_atom hz he J t ht)).symm
      rw [this, ← sum_flatMap, sum_filter_ne (e := e) H, lev, fr, av]
      ring
  have hsum : ∑' j, av e z H j e ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (Q e)⁻¹) (ENNReal.inv_ne_top.mpr he) ?_
    refine ENNReal.tsum_le_of_sum_range_le fun J => ?_
    have h1 : Q e * ∑ j ∈ Finset.range J, av e z H j e ≤ 1 := by
      rw [← h.kac (e := e) J]; exact le_add_self
    rwa [ENNReal.le_inv_iff_mul_le, mul_comm]
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum
  have h2 : Tendsto (fun J => av e z H J e +
      (∑ j ∈ Finset.range J, (fr e j : ℝ≥0∞) * z ^ (j + 1)) * H e) atTop
      (𝓝 (0 + (∑' j, (fr e j : ℝ≥0∞) * z ^ (j + 1)) * H e)) :=
    h0.add (ENNReal.Tendsto.mul_const (ENNReal.tendsto_nat_tsum _) (Or.inr (h.H_ne_top he)))
  simp_rw [hbal, zero_add] at h2
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  exact (ENNReal.mul_left_inj hH (h.H_ne_top he)).mp (h3.trans (one_mul _).symm)

/-- `Q_e ∑_j b^{-j} s_{j,t} ≤ Q_t`. -/
lemma Prop41.taboo (h : Prop41 b z Q H) (u : IT) :
    Q e * ∑' j, ((lev e j).count u : ℝ≥0∞) * z ^ j ≤ Q u := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_of_sum_range_le fun J => ?_
  induction J generalizing u with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ']
    by_cases hu : u = e
    · subst hu
      have : ∀ j, (lev u (j + 1)).count u = 0 := fun j => by simp [lev, count_eq_zero]
      rw [Finset.sum_eq_zero fun j _ => by rw [this]; simp]
      simp [lev]
    · have h0 : (lev e 0).count u = 0 := by simp [lev, count_eq_zero, hu]
      have hs : ∀ j, ((lev e (j + 1)).count u : ℝ≥0∞) =
          ∑' t, ((lev e j).count t : ℝ≥0∞) * (kidsI t).count u := by
        intro j
        rw [lev, count_filter (by simpa using hu), count_flatMap, tsum_count, Nat.cast_list_sum,
          List.map_map]
        rfl
      rw [h0]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      calc ∑ j ∈ Finset.range J, Q e * (((lev e (j + 1)).count u : ℝ≥0∞) * z ^ (j + 1))
          = z * ∑' t, (∑ j ∈ Finset.range J, Q e * (((lev e j).count t : ℝ≥0∞) * z ^ j)) *
              (kidsI t).count u := by
            simp_rw [Finset.sum_mul]
            rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hs, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun t => by ring
        _ ≤ z * ∑' t, Q t * (kidsI t).count u := by
            gcongr with t; exact ih t
        _ = Q u := h.eigen u

lemma one_le_SS : 1 ≤ SS e z := by
  refine le_trans ?_ (_root_.le_tsum _ 0); simp [lev]

/-- **(S)**. -/
theorem Prop41.condS (h : Prop41 b z Q H) (he : Q e ≠ 0) : CondS e z := by
  refine ne_top_of_le_ne_top (b := (Q e)⁻¹) (ENNReal.inv_ne_top.mpr he) ?_
  rw [ENNReal.le_inv_iff_mul_le, mul_comm, ← lam_one]
  have : lam e z (fun _ => 1) = ∑' u, ∑' j, ((lev e j).count u : ℝ≥0∞) * z ^ j := by
    rw [_root_.tsum_comm, lam]
    refine tsum_congr fun j => ?_
    rw [← tsum_count, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => by ring
  rw [this, ← ENNReal.tsum_mul_left, ← h.sum_Q]
  exact _root_.tsum_le_tsum fun u => h.taboo u

/-- **(V)**. -/
theorem Prop41.condV (h : Prop41 b z Q H) (he : Q e ≠ 0) : CondV e b z := by
  have hq : ∀ t, qrow e z t ≤ (Q e)⁻¹ * Q t := by
    intro t
    have hQt : Q e ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (h.sum_Q ▸ _root_.le_tsum _ e)
    calc qrow e z t ≤ 1 * ∑' j, ((lev e j).count t : ℝ≥0∞) * z ^ j := by
          rw [qrow]; gcongr; exact ENNReal.inv_le_one.mpr one_le_SS
      _ = (Q e)⁻¹ * (Q e * ∑' j, ((lev e j).count t : ℝ≥0∞) * z ^ j) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel he hQt]
      _ ≤ _ := by gcongr; exact h.taboo t
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr he) h.summ) ?_
  rw [← ENNReal.tsum_mul_left]
  refine _root_.tsum_le_tsum fun k => ?_
  rw [Dk, mul_left_comm]
  refine mul_le_mul_right ?_ (z ^ k)
  rw [← ENNReal.tsum_mul_left]
  refine _root_.tsum_le_tsum fun t => ?_
  change _ ≤ (Q e)⁻¹ * (Q t * dev b k t)
  rw [← mul_assoc]
  exact mul_le_mul_left (hq t) _

/-- **Theorem 1(b), the deduction from Proposition 4.1.** -/
theorem converse (h : Prop41 b z Q H) (hz : z ≠ 0) (hz1 : z < 1) :
    ∃ e : IT, e.1 = true ∧ CondR e z ∧ CondS e z ∧ CondV e b z := by
  obtain ⟨e, h1, h2, h3⟩ := h.exists_double hz hz1
  exact ⟨e, h1, h.condR hz h2 h3, h.condS h2, h.condV h2⟩

end Paths

end BFL
end Kol
