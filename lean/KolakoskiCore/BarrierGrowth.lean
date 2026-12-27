import KolakoskiCore.Kseq
import KolakoskiCore.Theorems

/-!
# Barrier theorem §3.3, uniform growth (2)

A history from the seed `T` under the phase sequence `c : ℕ → Bool` is
`hist c T 0 = T`, `hist c T (j+1) = E (c j) (hist c T j)`. The note's Case B assumes that
every infinite history from a seed of length 3 to 5 is balanced: its row means
`valsum Tⱼ / |Tⱼ|` tend to `3/2`. Under this assumption, (2) gives for every `1 < a < 3/2`
a constant `c_a > 0` with `|T_h| ≥ c_a aʰ |T₀|` for every seed of length at least 3, every
phase sequence and every `h` (`uniform_growth`).

The proof follows the note.
* For each history some `h > 0` has `|T_h| ≥ aʰ|T₀|` (`exists_good_step`).
* By compactness of `ℕ → Bool` and finiteness of the seeds there is a common bound `H`
  (`exists_uniform_H`).
* Split into seeds of length 3 to 5 (`hist_append`), and induct on the remaining time
  (`growth_aux`).
-/

namespace Kol
namespace BG

open Filter Topology

/-- The history of the seed `T` under the phases `c`. -/
def hist (c : ℕ → Bool) (T : List Bool) : ℕ → List Bool
  | 0 => T
  | j + 1 => E (c j) (hist c T j)

/-- The row mean `valsum T / |T|`. -/
noncomputable def mean (T : List Bool) : ℝ := (valsum T : ℝ) / T.length

lemma hist_shift (c : ℕ → Bool) (T : List Bool) (h m : ℕ) :
    hist c T (h + m) = hist (fun i => c (h + i)) (hist c T h) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc]; simp only [hist]; rw [ih]

lemma hist_congr {c c' : ℕ → Bool} (T : List Bool) {h : ℕ} (hc : ∀ i < h, c i = c' i) :
    hist c T h = hist c' T h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [hist, ih (fun i hi => hc i (by omega)), hc h (by omega)]

lemma length_hist_mono (c : ℕ → Bool) (T : List Bool) {m n : ℕ} (h : m ≤ n) :
    (hist c T m).length ≤ (hist c T n).length := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    simp only [hist, length_E]; exact ih.trans (length_le_valsum _)

/-- The phases inherited by the second block of a concatenation. -/
def shiftPh (c : ℕ → Bool) (A : List Bool) : ℕ → Bool :=
  fun i => c i ^^ (hist c A i).length.bodd

/-- **Splitting.** The images of a concatenation are the concatenated images, with inherited
phases on the second block. -/
lemma hist_append (c : ℕ → Bool) (A B : List Bool) (n : ℕ) :
    hist c (A ++ B) n = hist c A n ++ hist (shiftPh c A) B n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [hist, ih, E_append, shiftPh]

/-! ### One good step for each history -/

lemma length_succ (c : ℕ → Bool) (T : List Bool) (j : ℕ) (hT : T ≠ []) :
    ((hist c T (j + 1)).length : ℝ) = mean (hist c T j) * (hist c T j).length := by
  have hpos : 0 < (hist c T j).length := by
    have := length_hist_mono c T (Nat.zero_le j)
    simp only [hist] at this
    exact lt_of_lt_of_le (List.length_pos_of_ne_nil hT) this
  simp only [hist, length_E, mean]
  field_simp

/-- In a balanced history some `h > 0` has `|T_h| ≥ aʰ |T₀|`. -/
lemma exists_good_step {a : ℝ} (ha1 : 1 < a) (ha2 : a < 3 / 2) (c : ℕ → Bool) (T : List Bool)
    (hT : T ≠ []) (hbal : Tendsto (fun j => mean (hist c T j)) atTop (𝓝 (3 / 2))) :
    ∃ h, 0 < h ∧ a ^ h * T.length ≤ (hist c T h).length := by
  set a' := (a + 3 / 2) / 2 with ha'
  have ha'1 : a < a' := by rw [ha']; linarith
  have ha'2 : a' < 3 / 2 := by rw [ha']; linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hbal.eventually (Ici_mem_nhds ha'2))
  -- from `J` on, each row is at least `a'` times the previous one
  have grow : ∀ m, a' ^ m * (hist c T J).length ≤ (hist c T (J + m)).length := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, length_succ c T _ hT, pow_succ]
      have hm := hJ (J + m) (by omega)
      have h0 : (0 : ℝ) ≤ (hist c T (J + m)).length := by positivity
      have h0' : (0 : ℝ) ≤ a' ^ m * (hist c T J).length := by
        have : 0 < a' := by linarith
        positivity
      calc a' ^ m * a' * (hist c T J).length = a' * (a' ^ m * (hist c T J).length) := by ring
        _ ≤ a' * (hist c T (J + m)).length := by
          apply mul_le_mul_of_nonneg_left ih; linarith
        _ ≤ mean (hist c T (J + m)) * (hist c T (J + m)).length :=
          mul_le_mul_of_nonneg_right hm h0
  -- choose `m` with `(a'/a)^m ≥ a^J`
  have hr : 1 < a' / a := by rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (a ^ J) hr
  refine ⟨J + (m + 1), by omega, ?_⟩
  have hT0 : (T.length : ℝ) ≤ (hist c T J).length := by
    have := length_hist_mono c T (Nat.zero_le J); simp only [hist] at this; exact_mod_cast this
  have hapos : 0 < a := by linarith
  have key : a ^ (J + (m + 1)) ≤ a' ^ (m + 1) := by
    have hm' : a ^ J < (a' / a) ^ (m + 1) :=
      hm.trans_le (pow_le_pow_right₀ hr.le (by omega))
    rw [div_pow, lt_div_iff₀ (by positivity)] at hm'
    rw [pow_add]; exact hm'.le
  calc a ^ (J + (m + 1)) * T.length ≤ a' ^ (m + 1) * (hist c T J).length := by
        apply mul_le_mul key hT0 (by positivity) (by positivity)
    _ ≤ (hist c T (J + (m + 1))).length := grow (m + 1)

/-! ### Compactness -/

lemma isOpen_good (T : List Bool) (a : ℝ) (h : ℕ) :
    IsOpen {c : ℕ → Bool | a ^ h * T.length ≤ (hist c T h).length} := by
  rw [isOpen_iff_forall_mem_open]
  intro c hc
  refine ⟨⋂ i ∈ Finset.range h, (fun c' : ℕ → Bool => c' i) ⁻¹' {c i}, ?_, ?_, ?_⟩
  · intro c' hc'
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_range] at hc'
    simp only [Set.mem_ofPred_eq] at hc ⊢
    rwa [hist_congr T (fun i hi => hc' i hi)]
  · exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)
  · simp

/-- **Compactness.** A common bound `H` on the first good step, for all seeds of length 3 to 5
and all phase sequences. -/
lemma exists_uniform_H {a : ℝ} (ha1 : 1 < a) (ha2 : a < 3 / 2)
    (hbal : ∀ T : List Bool, 3 ≤ T.length → T.length ≤ 5 → ∀ c : ℕ → Bool,
      Tendsto (fun j => mean (hist c T j)) atTop (𝓝 (3 / 2))) :
    ∃ H, ∀ T : List Bool, 3 ≤ T.length → T.length ≤ 5 → ∀ c : ℕ → Bool,
      ∃ h, 0 < h ∧ h ≤ H ∧ a ^ h * T.length ≤ (hist c T h).length := by
  -- one seed at a time
  have one : ∀ T : List Bool, 3 ≤ T.length → T.length ≤ 5 → ∃ H, ∀ c : ℕ → Bool,
      ∃ h, 0 < h ∧ h ≤ H ∧ a ^ h * T.length ≤ (hist c T h).length := by
    intro T h3 h5
    have hT : T ≠ [] := by intro e; simp [e] at h3
    have cover : (Set.univ : Set (ℕ → Bool)) ⊆
        ⋃ i : ℕ, {c : ℕ → Bool | a ^ (i + 1) * T.length ≤ (hist c T (i + 1)).length} := by
      intro c _
      obtain ⟨h, hh, hg⟩ := exists_good_step ha1 ha2 c T hT (hbal T h3 h5 c)
      obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
      exact Set.mem_iUnion.mpr ⟨i, hg⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun i => isOpen_good T a (i + 1))
      cover
    refine ⟨t.sup id + 1, fun c => ?_⟩
    have := ht (Set.mem_univ c)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at this
    obtain ⟨i, hi, hg⟩ := this
    exact ⟨i + 1, by omega, by have := Finset.le_sup (f := id) hi; simp at this; omega, hg⟩
  choose! Hf hHf using one
  -- finitely many seeds
  have hfin : {T : List Bool | T.length ≤ 5}.Finite := List.finite_length_le Bool 5
  obtain ⟨M, hM⟩ := (hfin.image Hf).bddAbove
  refine ⟨M, fun T h3 h5 c => ?_⟩
  obtain ⟨h, hh, hH, hg⟩ := hHf T h3 h5 c
  exact ⟨h, hh, hH.trans (hM ⟨T, h5, rfl⟩), hg⟩

/-! ### Induction on the remaining time -/

lemma growth_aux {a : ℝ} (ha1 : 1 < a) (H : ℕ)
    (hH : ∀ T : List Bool, 3 ≤ T.length → T.length ≤ 5 → ∀ c : ℕ → Bool,
      ∃ h, 0 < h ∧ h ≤ H ∧ a ^ h * T.length ≤ (hist c T h).length) :
    ∀ n (T : List Bool), 3 ≤ T.length → ∀ c : ℕ → Bool,
      a ^ n * T.length ≤ a ^ H * (hist c T n).length := by
  have ha0 : 0 < a := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  suffices ∀ L (T : List Bool), T.length = L → 3 ≤ L → ∀ c : ℕ → Bool,
      a ^ n * T.length ≤ a ^ H * (hist c T n).length from fun T h3 c => this _ T rfl h3 c
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ihL =>
  intro T hTL h3 c
  rcases le_or_gt L 5 with h5 | h6
  · -- a seed: take a good step, then use the induction on time
    obtain ⟨h, hh, hH', hg⟩ := hH T (by omega) (by omega) c
    rcases le_or_gt h n with hn | hn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hlen : 3 ≤ (hist c T h).length :=
        (by omega : 3 ≤ T.length).trans (by simpa [hist] using length_hist_mono c T (Nat.zero_le h))
      have := ihn m (by omega) (hist c T h) hlen (fun i => c (h + i))
      rw [← hist_shift] at this
      calc a ^ (h + m) * T.length = a ^ m * (a ^ h * T.length) := by rw [pow_add]; ring
        _ ≤ a ^ m * (hist c T h).length := mul_le_mul_of_nonneg_left hg (by positivity)
        _ ≤ a ^ H * (hist c T (h + m)).length := this
    · have hT : (T.length : ℝ) ≤ (hist c T n).length := by
        have := length_hist_mono c T (Nat.zero_le n); simp only [hist] at this; exact_mod_cast this
      calc a ^ n * T.length ≤ a ^ H * T.length :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha1.le (by omega)) (by positivity)
        _ ≤ a ^ H * (hist c T n).length := mul_le_mul_of_nonneg_left hT (by positivity)
  · -- split off a seed of length 3
    have hsplit := hist_append c (T.take 3) (T.drop 3) n
    rw [List.take_append_drop] at hsplit
    have hA := ihL 3 (by omega) (T.take 3) (by simp; omega) le_rfl c
    have hB := ihL (L - 3) (by omega) (T.drop 3) (by simp; omega) (by omega)
      (shiftPh c (T.take 3))
    have e1 : (T.length : ℝ) = (T.take 3).length + (T.drop 3).length := by
      rw [← Nat.cast_add, ← List.length_append, List.take_append_drop]
    rw [hsplit, List.length_append, Nat.cast_add, e1]
    linarith

/-- **Uniform growth (2).** In Case B, for every `1 < a < 3/2` there is `c_a > 0` with
`|T_h| ≥ c_a aʰ |T₀|` for every seed of length at least 3, every phase sequence and every `h`. -/
theorem uniform_growth {a : ℝ} (ha1 : 1 < a) (ha2 : a < 3 / 2)
    (hbal : ∀ T : List Bool, 3 ≤ T.length → T.length ≤ 5 → ∀ c : ℕ → Bool,
      Tendsto (fun j => mean (hist c T j)) atTop (𝓝 (3 / 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : List Bool, 3 ≤ T.length → ∀ (c : ℕ → Bool) (h : ℕ),
      C * a ^ h * T.length ≤ (hist c T h).length := by
  obtain ⟨H, hH⟩ := exists_uniform_H ha1 ha2 hbal
  have hpos : 0 < a ^ H := pow_pos (by linarith) H
  refine ⟨1 / a ^ H, by positivity, fun T h3 c h => ?_⟩
  have := growth_aux ha1 H hH h T h3 c
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
  linarith

end BG
end Kol
