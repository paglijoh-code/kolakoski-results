/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KcWord
import KcTen

/-!
# Theorem 14: bounded walks have a finite budget

`results/measures/keane-criteria`, Theorem 14 and its proof in Appendix B.4.
-/

namespace Kol
namespace Kc

open Finset Filter Topology MeasureTheory Kol.Keane
open Kol.FG

/-- The limiting length mass `p_{n+1}(S)` of a set of masked types. -/
noncomputable def ms (n : ℕ) (S : Set (List Bool)) : ℝ := by
  classical exact ∑ t ∈ KS n with t ∈ S, (lw t : ℝ) / 3 ^ (n + 1)

lemma ms_nonneg (n : ℕ) (S : Set (List Bool)) : 0 ≤ ms n S := by
  unfold ms; positivity

lemma ms_univ (n : ℕ) : ms n Set.univ = 1 := by
  classical
  have h : KS n = keysF n := by ext y; rw [mem_KS, mem_keysF]
  have := sum_lw n
  simp only [ms, Set.mem_univ, Finset.filter_true]
  rw [← Finset.sum_div, h, div_eq_one_iff_eq (by positivity)]
  exact_mod_cast this

lemma ms_mono (n : ℕ) {S S' : Set (List Bool)} (h : S ⊆ S') : ms n S ≤ ms n S' := by
  classical
  unfold ms
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun t ht => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, h (Finset.mem_filter.1 ht).2⟩)
    fun _ _ _ => by positivity

lemma lw_two {t : List Bool} (ht : t ≠ []) :
    (lw (t ++ [false]) : ℝ) + lw (t ++ [true]) = 3 * lw t := by
  have := valsum_E_add (Wty t) false
  rw [Bool.not_false] at this
  rw [lw, lw, Wty_snoc ht, Wty_snoc ht, lw]
  exact_mod_cast this

/-- The laws `p_n` are consistent. -/
lemma ms_ext (n : ℕ) (S : Set (List Bool)) (j : ℕ) :
    ms (n + j) {t | t.take (n + 1) ∈ S} = ms n S := by
  classical
  induction j with
  | zero =>
    unfold ms
    refine Finset.sum_congr (Finset.filter_congr fun t ht => ?_) fun _ _ => rfl
    have := mem_KS.1 ht
    rw [Set.mem_ofPred_eq, List.take_of_length_le (by omega)]
  | succ j ih =>
    rw [← ih, ms, ms, Finset.sum_filter, ← Nat.add_assoc, sum_KS_succ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hl := mem_KS.1 ht
    have e : ∀ b : Bool, (t ++ [b]).take (n + 1) = t.take (n + 1) := fun b =>
      List.take_append_of_le_length (by omega)
    have h2 := lw_two (t := t) (by rintro rfl; simp at hl)
    simp only [Set.mem_ofPred_eq, e]
    split_ifs
    · rw [← add_div, h2, pow_succ _ (n + j + 1), mul_comm (3 : ℝ), mul_div_mul_right _ _
        (by norm_num : (3 : ℝ) ≠ 0)]
    · rw [add_zero]

/-- The masked types whose phases are fixed by `v` with the next bit flipped. -/
def BadT (v : List (Bool × Bool)) : Set (List Bool) := {t | Bad v t.tail}

/-- **Each word is charged at most `1` over all depths.** -/
theorem word_budget (v : List (Bool × Bool)) (H : ℕ) : ∑ n ∈ range H, ms n (BadT v) ≤ 1 := by
  classical
  have h1 : ∀ n ∈ range H, ms n (BadT v) = ms H {t | t.take (n + 1) ∈ BadT v} := by
    intro n hn
    have := Finset.mem_range.1 hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le this.le
    exact (ms_ext n _ j).symm
  rw [Finset.sum_congr rfl h1, ← ms_univ H]
  unfold ms
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => by
      obtain ⟨n, -, h⟩ := Finset.mem_biUnion.1 ht
      simp only [Finset.mem_filter, Set.mem_univ, and_true]
      exact (Finset.mem_filter.1 h).1)
      fun _ _ _ => by positivity
  · have key : ∀ n n' t, n < n' → n' < H → t ∈ KS H → t.take (n + 1) ∈ BadT v →
        t.take (n' + 1) ∈ BadT v → False := by
      intro n n' t hn hn' ht a b
      have hl := mem_KS.1 ht
      cases t with
      | nil => simp at hl
      | cons c t =>
        rw [List.length_cons] at hl
        change Bad v (t.take n) at a
        change Bad v (t.take n') at b
        refine bad_disjoint a b (by simp only [List.length_take]; omega) ?_
        exact List.take_prefix_take_left hn.le
    intro n hn n' hn' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t a b
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 a
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 b
    rcases lt_or_gt_of_ne hne with h | h
    · exact key n n' t h (Finset.mem_range.1 hn') a1 a2 b2
    · exact key n' n t h (Finset.mem_range.1 hn) a1 b2 a2

/-! ### The row side -/

/-- The share of the row `s + n + 1` covered by tiles with masked type in `S`. -/
noncomputable def Lm (n s : ℕ) (S : Set (List Bool)) : ℝ := by
  classical exact (∑ x ∈ row s with keyK n x ∈ S, (lw (keyK n x) : ℝ)) / N (s + (n + 1))

lemma Lm_rho (n s : ℕ) (S : Set (List Bool)) :
    Lm n s S = (rho (s + (n + 1))).real {x | kz (n + 1) x ∈ {y | y.take (n + 1) ∈ S}} := by
  classical
  rw [rho_kz, Lm]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun x _ => ?_
  · change keyK n x ∈ S ↔ (keyK (n + 1) x).take (n + 1) ∈ S
    rw [take_keyK (Nat.le_succ n)]
  · rw [← TL_succ]; rfl

lemma Lm_univ (n s : ℕ) : Lm n s Set.univ = 1 := by
  rw [Lm_rho]
  have : {x : ℤ → Bool | kz (n + 1) x ∈ {y : List Bool | y.take (n + 1) ∈ Set.univ}} = Set.univ := by
    ext; simp
  rw [this]
  exact probReal_univ

lemma isClopen_kzS (n : ℕ) (S : Set (List Bool)) : IsClopen {x | kz n x ∈ S} := by
  classical
  have : {x | kz n x ∈ S} = ⋃ y ∈ (KS n).filter (· ∈ S), {x | kz n x = y} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun h => ⟨_, ⟨kz_mem_KS n x, h⟩, rfl⟩, fun ⟨y, h, e⟩ => by rw [e]; exact h.2⟩
  rw [this]
  exact isClopen_biUnion_finset fun y _ => isClopen_kz n y

/-- `ν`-mass of the masked types. -/
lemma nu_ms (n : ℕ) (S : Set (List Bool)) :
    nu.real {x | kz (n + 1) x ∈ {y | y.take (n + 1) ∈ S}} = ms n S := by
  classical
  have := nu_mem.1
  have e : {x | kz (n + 1) x ∈ {y | y.take (n + 1) ∈ S}} =
      ⋃ y ∈ (KS (n + 1)).filter (fun y => y.take (n + 1) ∈ S), {x | kz (n + 1) x = y} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun h => ⟨_, ⟨kz_mem_KS _ x, h⟩, rfl⟩, fun ⟨y, h, e⟩ => by rw [e]; exact h.2⟩
  rw [e, measureReal_biUnion_finset (fun a _ b _ hab => Set.disjoint_left.2 fun x h h' =>
    hab (Eq.trans (Eq.symm h) h')) fun y _ => measurableSet_kz_eq _ y]
  rw [Finset.sum_congr rfl fun y hy => nu_kz (Finset.mem_filter.1 hy).1, Finset.sum_filter,
    sum_KS_succ, ms, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hl := mem_KS.1 ht
  have e : ∀ b : Bool, (t ++ [b]).take (n + 1) = t := fun b => by
    rw [← hl, List.take_left]
  obtain ⟨l1, l2⟩ := L_flip (t := t) (by rintro rfl; simp at hl)
  simp only [e]
  split_ifs
  · rw [HH, HH, l1, l2]; ring
  · rw [add_zero]

lemma Lm_lim (hG : Generic nu) (n : ℕ) (S : Set (List Bool)) :
    Tendsto (fun s => Lm n s S) atTop (𝓝 (ms n S)) := by
  obtain ⟨ν, e, hν⟩ := rows_of_generic hG
  have h1 : Tendsto (fun r => (rho r).real {x | kz (n + 1) x ∈ {y | y.take (n + 1) ∈ S}}) atTop
      (𝓝 (ms n S)) := by
    rw [← nu_ms, ← e]; exact BD.tendsto_real hν (isClopen_kzS _ _)
  refine (h1.comp (tendsto_add_atTop_nat (n + 1))).congr fun s => (Lm_rho n s S).symm

lemma lw_pos (n x : ℕ) : 0 < lw (keyK n x) := by
  rw [← TL_succ]; exact Lty_pos _ (keyK_ne_nil _ _)

lemma lnw_M (n k' q : ℕ) (A : {x // x ∈ row q}) : 0 < (lnw n k' q).M A := by
  classical
  have h1 : parent k' (P^[k'] A.1) = A.1 := parent_eq le_rfl (P_iter_lt k' _)
  have h2 := ((Tgt.mem_children (k := k') (x := P^[k'] A.1) A.2).2
    (Finset.mem_Ico.2 ⟨le_rfl, P_iter_lt k' _⟩)).1
  refine Finset.sum_pos' (fun i _ => (lnw n k' q).w0 i) ⟨⟨P^[k'] A.1, h2⟩, ?_, ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext h1⟩
  · change (0 : ℝ) < lw (keyK n (P^[k'] A.1))
    exact_mod_cast lw_pos _ _

lemma N_pos' (r : ℕ) : (0 : ℝ) < N r := by exact_mod_cast N_pos r

lemma lnw_W (n k' q : ℕ) : (lnw n k' q).W = N (q + k' + (n + 1)) := by
  classical
  have h := Lm_univ n (q + k')
  rw [Lm, div_eq_one_iff_eq (N_pos' _).ne'] at h
  simp only [Set.mem_univ, Finset.filter_true] at h
  rw [← h]
  exact Finset.sum_coe_sort (row (q + k')) fun x => (lw (keyK n x) : ℝ)

/-- The words of length at most `L`. -/
noncomputable def words (L : ℕ) : Finset (List (Bool × Bool)) :=
  (List.finite_length_le (Bool × Bool) L).toFinset

lemma mem_words {L : ℕ} {v : List (Bool × Bool)} : v ∈ words L ↔ v.length ≤ L :=
  Set.Finite.mem_toFinset _

/-- The union of the events over the words of length at most `L`. -/
def BadL (L : ℕ) : Set (List Bool) := {t | ∃ v ∈ words L, t ∈ BadT v}

lemma ms_union (n L : ℕ) : ms n (BadL L) ≤ ∑ v ∈ words L, ms n (BadT v) := by
  classical
  simp only [ms, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  have h0 : ∀ v ∈ words L, 0 ≤ if t ∈ BadT v then (lw t : ℝ) / 3 ^ (n + 1) else 0 := fun v _ => by
    split_ifs <;> positivity
  split_ifs with h
  · obtain ⟨v, hv, hb⟩ := h
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 hv)
    rw [ite_eq_left hb]
  · exact Finset.sum_nonneg h0

/-- The length mass on which the walk of `m` steps cancels is covered by the word events. -/
lemma R_cover (n k' q m : ℕ) :
    (lnw n k' q).R m ≤ Lm n (q + k') (BadL ((2 * m + 2) * (2 ^ k' - 1))) := by
  classical
  set S := BadL ((2 * m + 2) * (2 ^ k' - 1))
  rw [Web.R, Lm, lnw_W, Finset.sum_filter,
    ← Finset.sum_coe_sort (row (q + k')) fun x => if keyK n x ∈ S then (lw (keyK n x) : ℝ) else 0,
    ← Finset.sum_fiberwise _ (fun x => (lnw n k' q).par x), Finset.sum_div]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (N_pos' _).le
  have h0 : 0 ≤ ∑ x : {x // x ∈ row (q + k')} with (lnw n k' q).par x = A,
      if keyK n x ∈ S then (lw (keyK n x) : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  rcases ((lnw n k' q).eta_nonneg m A).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact h0
  · refine (mul_le_of_le_one_right ((lnw n k' q).M_nonneg A) ((lnw n k' q).eta_le_one m A)).trans ?_
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨v, hv, hb⟩ := eta_word (lnw_M n k' q) h x.1
      (congrArg Subtype.val (Finset.mem_filter.1 hx).2)
    rw [ite_eq_left (show keyK n x ∈ S from ⟨v, mem_words.2 hv, hb⟩)]
    exact le_rfl

lemma Rlen_nonneg (r d k' m : ℕ) : 0 ≤ Rlen r d k' m := Web.R_nonneg _ _

lemma Rlen_le {r n k' m : ℕ} (h : n + 1 + k' ≤ r) :
    Rlen r (n + 1) k' m ≤ Lm n (r - (n + 1)) (BadL ((2 * m + 2) * (2 ^ k' - 1))) := by
  have := R_cover n k' (r - (n + 1) - k') m
  exact this.trans_eq (by rw [show r - (n + 1) - k' + k' = r - (n + 1) by omega])

/-- `limsup_r R^len_{r,d,k}(m)` is at most the `p_d`-mass of the word events, `d = n + 1`. -/
lemma limsup_Rlen (hG : Generic nu) (n k' m : ℕ) :
    0 ≤ limsup (fun r => Rlen r (n + 1) k' m) atTop ∧
    limsup (fun r => Rlen r (n + 1) k' m) atTop ≤
      ms n (BadL ((2 * m + 2) * (2 ^ k' - 1))) := by
  have h1 : Tendsto (fun r => Lm n (r - (n + 1)) (BadL ((2 * m + 2) * (2 ^ k' - 1)))) atTop
      (𝓝 (ms n (BadL ((2 * m + 2) * (2 ^ k' - 1))))) :=
    (Lm_lim hG n _).comp (tendsto_sub_atTop_nat (n + 1))
  have h2 : (fun r => Rlen r (n + 1) k' m) ≤ᶠ[atTop]
      fun r => Lm n (r - (n + 1)) (BadL ((2 * m + 2) * (2 ^ k' - 1))) := by
    filter_upwards [eventually_ge_atTop (n + 1 + k')] with r hr using Rlen_le hr
  have h3 : IsBoundedUnder (· ≤ ·) atTop fun r => Rlen r (n + 1) k' m :=
    h1.isBoundedUnder_le.mono_le h2
  have h4 : IsCoboundedUnder (· ≤ ·) atTop fun r => Rlen r (n + 1) k' m :=
    (isBoundedUnder_of ⟨0, fun r => Rlen_nonneg r _ _ _⟩ :
      IsBoundedUnder (· ≥ ·) atTop fun r => Rlen r (n + 1) k' m).isCoboundedUnder_le
  refine ⟨le_limsup_of_frequently_le (Frequently.of_forall fun r => Rlen_nonneg r _ _ _) h3, ?_⟩
  exact (limsup_le_limsup h2 h4 h1.isBoundedUnder_le).trans h1.limsup_eq.le

/-- **Theorem 14**, with an explicit budget: if `K` is generic for `ν`, then for walk lengths
`m_d ≤ M` the sum over `1 ≤ d ≤ H` of `limsup_r R^len_{r,d,k}(m_d)` is at most the number of words
of length at most `(2M+2)(2^k − 1)`. -/
theorem theorem14_bound (hG : Generic nu) (k' M : ℕ) (m : ℕ → ℕ) (hm : ∀ d, m d ≤ M) (H : ℕ) :
    ∑ n ∈ range H, limsup (fun r => Rlen r (n + 1) k' (m (n + 1))) atTop ≤
      #(words ((2 * M + 2) * (2 ^ k' - 1))) := by
  have h1 : ∀ n ∈ range H, limsup (fun r => Rlen r (n + 1) k' (m (n + 1))) atTop ≤
      ∑ v ∈ words ((2 * M + 2) * (2 ^ k' - 1)), ms n (BadT v) := by
    intro n _
    refine ((limsup_Rlen hG n k' _).2.trans (ms_mono n ?_)).trans (ms_union n _)
    rintro t ⟨v, hv, h⟩
    refine ⟨v, mem_words.2 ((mem_words.1 hv).trans ?_), h⟩
    exact Nat.mul_le_mul_right _ (by have := hm (n + 1); omega)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun v _ => word_budget v H).trans ?_
  simp

/-- **Theorem 14 (bounded cycles have a finite budget)**, for a bounded sequence of walk
lengths; the term with index `n` is the one at age `d = n + 1`. -/
theorem theorem14 (hG : Generic nu) (k' M : ℕ) (m : ℕ → ℕ) (hm : ∀ d, m d ≤ M) :
    Summable fun n => limsup (fun r => Rlen r (n + 1) k' (m (n + 1))) atTop :=
  summable_of_sum_range_le (fun n => (limsup_Rlen hG n k' _).1) (theorem14_bound hG k' M m hm)

end Kc
end Kol
