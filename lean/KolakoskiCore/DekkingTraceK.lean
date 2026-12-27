/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.DekkingWalk
import KolakoskiCore.DekkingTrace
import KolakoskiCore.DekkingRaw

/-!
# The trace estimate on K, and `TraceTest10' → Dekking` modulo (13)

* `gap_sum_le`: the return gaps of `I_g` in one direction sum to at most `K_{g,m} N_g`.
* `trace_K`: **(9) on K**: for `g ≥ k` and `w > 0`,
  `1 − R_{g,m} ≤ √((2w + 2^k) h_{g,m}) + (m+1)(K_{g,m} + 2^k)/w`.
* `dekking_of_traceTest10'`: `(∀ h, Omitted h → ∀ k, PairBoundU k) → TraceTest10' → Dekking`.
-/

namespace Kol.Dek

open Finset Filter Kol.Tgt

-- `disp_K` at block depth 0: the gaps of each direction sum to at most `K N`.
#guard (List.range' 2 6).all fun g => (List.range 4).all fun m => [true, false].all fun d =>
  (∑ i ∈ row g, (max i (mate g m (i, d)).1 - min i (mate g m (i, d)).1)) ≤ Kgm g m * N g

/-! ### Return gaps -/

/-- The interval between a cut and its neighbour in direction `d` (empty for a hold). -/
def itv (g m : ℕ) (d : Bool) (i : ℕ) : Finset ℕ :=
  Ico (min i (mate g m (i, d)).1) (max i (mate g m (i, d)).1)

lemma itv_sub {g m i : ℕ} {d : Bool} (hi : i ∈ row g) : itv g m d i ⊆ row g := by
  have h := mem_hedges.1 (mate_mem (m := m) (e := (i, d)) (mem_hedges.2 hi))
  intro z hz
  simp only [itv, row, mem_Ico] at *
  omega

lemma itv_disj {g m i i' : ℕ} {d : Bool} (_hi : i ∈ row g) (_hi' : i' ∈ row g) (hlt : i < i')
    (hk : keyK m i = keyK m i') : Disjoint (itv g m d i) (itv g m d i') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [itv, mem_Ico, mate] at hz hz'
  cases d
  · simp only [nbr, Bool.false_eq_true, ite_false] at hz hz'
    cases h' : prevF g m i' with
    | none => simp [h'] at hz'; omega
    | some j' =>
      obtain ⟨h1, h2, h3, h4⟩ := prevF_iff.1 h'
      have hj : i ≤ j' := by
        by_contra hc
        exact h4 i (by omega) hlt hk
      cases h : prevF g m i with
      | none => simp [h] at hz; omega
      | some j =>
        have := (prevF_iff.1 h).2.1
        simp only [h, h'] at hz hz'; omega
  · simp only [nbr, ite_true] at hz hz'
    cases h : nextF g m i with
    | none => simp [h] at hz; omega
    | some j =>
      obtain ⟨h1, h2, h3, h4⟩ := nextF_iff.1 h
      have hj : j ≤ i' := by
        by_contra hc
        exact h4 i' hlt (by omega) hk.symm
      cases h' : nextF g m i' with
      | none => simp [h'] at hz'; omega
      | some j' =>
        have := (nextF_iff.1 h').1
        simp only [h, h'] at hz hz'; omega

lemma Kgm_eq (g m : ℕ) : Kgm g m = ((row g).image (keyK m)).card := by
  rw [Kgm, ← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  congr 1
  ext t
  simp only [List.toFinset_dedup, List.mem_toFinset, List.mem_map, List.mem_range'_1, mem_image, row,
    mem_Ico, N]
  refine exists_congr fun i => and_congr_left fun _ => ?_
  have := u_lt_succ g; omega

lemma row_card (g : ℕ) : (row g).card = N g := by simp [row, N]

/-- **Return gaps.** In one direction they sum to at most `K_{g,m} N_g`. -/
theorem gap_sum_le (g m : ℕ) (d : Bool) :
    ∑ i ∈ row g, (itv g m d i).card ≤ Kgm g m * N g := by
  rw [← sum_fiberwise_of_maps_to (g := keyK m) (t := (row g).image (keyK m))
    (fun i hi => mem_image_of_mem _ hi), Kgm_eq, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun t _ => ?_
  rw [← card_biUnion, ← row_card]
  · refine card_le_card (biUnion_subset.2 fun i hi => itv_sub (mem_filter.1 hi).1)
  · intro i hi i' hi' hne
    have hi := mem_filter.1 hi
    have hi' := mem_filter.1 hi'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact itv_disj hi.1 hi'.1 h (hi.2.trans hi'.2.symm)
    · exact (itv_disj hi'.1 hi.1 h (hi'.2.trans hi.2.symm)).symm

/-! ### The trace estimate -/

/-- The first cut of block `a`. -/
noncomputable def bst (g k a : ℕ) : ℝ := (P^[k] (u (g - k) + a) : ℕ)

lemma bst_le {g k i : ℕ} (hk : k ≤ g) (hi : i ∈ row g) :
    bst g k (blockOf g k i) ≤ i ∧ (i : ℝ) + 1 ≤ bst g k (blockOf g k i) + 2 ^ k := by
  have h1 := (mem_cutsOf (k := k) hk (blockOf_lt hk hi)).2 ⟨hi, rfl⟩
  have h2 := cutsOf_length_le g k (blockOf g k i)
  rw [cutsOf_length] at h2
  simp only [cutsOf, List.mem_range'_1] at h1
  unfold bst
  constructor
  · exact_mod_cast h1.1
  · have : i + 1 ≤ P^[k] (u (g - k) + blockOf g k i) + 2 ^ k := by omega
    exact_mod_cast this

lemma itv_card (g m : ℕ) (d : Bool) (i : ℕ) :
    ((itv g m d i).card : ℝ) = |((mate g m (i, d)).1 : ℝ) - i| := by
  rw [itv, Nat.card_Ico]
  rcases le_total i (mate g m (i, d)).1 with h | h
  · rw [min_eq_left h, max_eq_right h, Nat.cast_sub h, abs_of_nonneg]
    have : (i : ℝ) ≤ (mate g m (i, d)).1 := by exact_mod_cast h
    linarith
  · rw [min_eq_right h, max_eq_left h, Nat.cast_sub h, abs_of_nonpos, neg_sub]
    have : ((mate g m (i, d)).1 : ℝ) ≤ i := by exact_mod_cast h
    linarith

lemma disp_K {g m k : ℕ} (hk : k ≤ g) :
    ∑ e ∈ hedges g, |bst g k (blockOf g k (mate g m e).1) - bst g k (blockOf g k e.1)| ≤
      (2 * N g) * (Kgm g m + 2 ^ k : ℝ) := by
  have hterm : ∀ i ∈ row g, ∀ d, |bst g k (blockOf g k (mate g m (i, d)).1) -
      bst g k (blockOf g k i)| ≤ (itv g m d i).card + 2 ^ k := by
    intro i hi d
    have h1 := bst_le hk hi
    have h2 := bst_le hk (mem_hedges.1 (mate_mem (m := m) (e := (i, d)) (mem_hedges.2 hi)))
    rw [itv_card, abs_le]
    have h3 := le_abs_self (((mate g m (i, d)).1 : ℝ) - i)
    have h4 := neg_abs_le (((mate g m (i, d)).1 : ℝ) - i)
    constructor <;> linarith
  have hg : ∀ d, (∑ i ∈ row g, ((itv g m d i).card : ℝ)) ≤ Kgm g m * N g := fun d => by
    exact_mod_cast gap_sum_le g m d
  rw [sum_hedges]
  calc _ ≤ ∑ i ∈ row g, (((itv g m true i).card + 2 ^ k : ℝ) + ((itv g m false i).card + 2 ^ k)) :=
        sum_le_sum fun i hi => add_le_add (hterm i hi true) (hterm i hi false)
    _ = (∑ i ∈ row g, ((itv g m true i).card : ℝ)) + (∑ i ∈ row g, ((itv g m false i).card : ℝ))
          + 2 * N g * 2 ^ k := by
        simp only [sum_add_distrib, sum_const, row_card, nsmul_eq_mul]; ring
    _ ≤ _ := by have := hg true; have := hg false; linarith

lemma window_K {g k : ℕ} (hk : k ≤ g) (w : ℝ) (hw : 0 < w) (a : Fin (N (g - k))) :
    ∑ b ∈ univ.filter (fun b : Fin (N (g - k)) => |bst g k b - bst g k a| ≤ w),
      ((cutsOf g k b).length : ℝ) ≤ 2 * w + 2 ^ k := by
  set F := univ.filter (fun b : Fin (N (g - k)) => |bst g k b - bst g k a| ≤ w)
  set A := F.biUnion fun b => (cutsOf g k b).toFinset with hA
  have hcard : (∑ b ∈ F, ((cutsOf g k b).length : ℝ)) = A.card := by
    rw [hA, card_biUnion]
    · push_cast
      exact sum_congr rfl fun b _ => by rw [List.toFinset_card_of_nodup (cutsOf_nodup _ _ _)]
    · intro b _ b' _ hne
      refine Finset.disjoint_left.2 fun i h1 h2 => ?_
      rw [List.mem_toFinset, mem_cutsOf hk (Fin.is_lt _)] at h1 h2
      exact hne (Fin.ext (h1.2.symm.trans h2.2))
  rw [hcard]
  have hsub : A ⊆ Icc ⌈bst g k a - w⌉₊ ⌊bst g k a + w + 2 ^ k - 1⌋₊ := by
    intro i hi
    obtain ⟨b, hb, hi⟩ := mem_biUnion.1 hi
    rw [List.mem_toFinset, mem_cutsOf hk b.2] at hi
    have h1 := bst_le hk hi.1
    rw [hi.2] at h1
    have h2 := abs_le.1 (mem_filter.1 hb).2
    rw [mem_Icc]
    exact ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  have h1 := card_le_card hsub
  rw [Nat.card_Icc] at h1
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hp1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hb0 : 0 ≤ bst g k a := Nat.cast_nonneg _
  rcases Nat.lt_or_ge (⌊bst g k a + w + 2 ^ k - 1⌋₊ + 1) ⌈bst g k a - w⌉₊ with h | h
  · have : A.card = 0 := by omega
    rw [this]; push_cast; linarith
  · have h2 : (A.card : ℝ) ≤ ((⌊bst g k a + w + 2 ^ k - 1⌋₊ + 1 - ⌈bst g k a - w⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_sub h] at h2
    have h3 := Nat.floor_le (show 0 ≤ bst g k a + w + 2 ^ k - 1 by linarith)
    have h4 := Nat.le_ceil (bst g k a - w)
    push_cast at h2; linarith

/-- **The trace estimate (9), on K.** -/
theorem trace_K {g m k : ℕ} (hk : k ≤ g) (w : ℝ) (hw : 0 < w) :
    1 - (Rgm g m k : ℝ) ≤ √((2 * w + 2 ^ k) * hgm g m k) +
      (m + 1) * (Kgm g m + 2 ^ k) / w := by
  set W := kw g m k hk
  have hN : (0 : ℝ) < N g := by exact_mod_cast N_pos g
  have : Nonempty (Fin (N (g - k))) := ⟨⟨0, N_pos _⟩⟩
  have hM : ∀ a, 0 < W.mass a := fun a => by
    rw [kw_mass]; have := cutsOf_length_pos g k a; positivity
  have hsum : ∑ a, W.mass a = 2 * N g := by
    simp_rw [W, kw_mass]; rw [← mul_sum, sum_cuts hk]
  have key := trace_estimate W.mass hM (fun a => bst g k a) W.uns.T W.T W.uns_nonneg
    (fun a => W.uns_rowsum a (hM a)) (fun a b => W.uns.rev a b) W.abs_T_le W.rev
    (Kgm g m + 2 ^ k) (by rw [W.displacement (bst g k), hsum]; exact disp_K hk)
    w (2 * (2 * w + 2 ^ k)) hw (by positivity)
    (fun a => by
      simp_rw [W, kw_mass]; rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (window_K hk w hw a) (by norm_num)) (m + 1)
  rw [hsum] at key
  have e1 : (∑ a, W.mass a * ∑ b, |(W.T ^ (m + 1)) a b|) / (2 * N g) = 1 - (Rgm g m k : ℝ) := by
    rw [Rgm_eq hk]
    have h1 : ∑ a, W.mass a * ∑ b, |(W.T ^ (m + 1)) a b| =
        2 * (N g - ∑ a : Fin (N (g - k)), ((cutsOf g k a).length : ℝ) * rb g m k hk a) := by
      rw [← sum_cuts hk, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [rb, kw_mass]; ring
    rw [h1]; field_simp
  have e2 : 2 * (2 * w + 2 ^ k) * (Matrix.trace (W.T ^ (2 * (m + 1))) / (2 * N g)) =
      (2 * w + 2 ^ k) * (hgm g m k : ℝ) := by
    rw [hgm_eq hk]; field_simp; rfl
  rw [e1, e2] at key
  simpa using key

lemma hgm_nonneg {g m k : ℕ} (hk : k ≤ g) : 0 ≤ (hgm g m k : ℝ) := by
  rw [hgm_eq hk, Matrix.trace]
  refine div_nonneg (sum_nonneg fun a _ => ?_) (Nat.cast_nonneg _)
  exact diag_nonneg _ (fun a => by
    rw [kw_mass]; have := cutsOf_length_pos g k a; positivity) _ (kw g m k hk).rev (m + 1) a

/-! ### `0 ≤ r ≤ 1` -/

lemma kw_mass_pos {g m k : ℕ} (hk : k ≤ g) (a : Fin (N (g - k))) : 0 < (kw g m k hk).mass a := by
  rw [kw_mass]; have := cutsOf_length_pos g k a; positivity

lemma rb_le_one {g m k : ℕ} (hk : k ≤ g) (a : Fin (N (g - k))) : rb g m k hk a ≤ 1 :=
  sub_le_self _ (sum_nonneg fun _ _ => abs_nonneg _)

lemma rb_nonneg {g m k : ℕ} (hk : k ≤ g) (a : Fin (N (g - k))) : 0 ≤ rb g m k hk a := by
  set W := kw g m k hk
  have h1 := pow_rowsum W.uns.T (fun a => W.uns_rowsum a (kw_mass_pos hk a)) (m + 1) a
  have h2 : ∑ b, |(W.T ^ (m + 1)) a b| ≤ ∑ b, (W.uns.T ^ (m + 1)) a b :=
    sum_le_sum fun b _ => abs_pow_le W.T W.uns.T W.abs_T_le (m + 1) a b
  rw [h1] at h2
  exact sub_nonneg.2 h2

lemma Rgm_nonneg {g m k : ℕ} (hk : k ≤ g) : 0 ≤ (Rgm g m k : ℝ) := by
  rw [Rgm_eq hk]
  exact div_nonneg (sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (rb_nonneg hk a))
    (Nat.cast_nonneg _)

lemma Rgm_le_one {g m k : ℕ} (hk : k ≤ g) : (Rgm g m k : ℝ) ≤ 1 := by
  rw [Rgm_eq hk]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  rw [← sum_cuts hk]
  exact sum_le_sum fun a _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (rb_le_one hk a)

/-- The first conjunct of `PairBoundU`. -/
lemma Rgm_bdd (m k : ℕ) : IsBoundedUnder (· ≥ ·) atTop fun g => (Rgm g (m + 1) k : ℝ) :=
  isBoundedUnder_of_eventually_ge (a := 0)
    ((eventually_ge_atTop k).mono fun _ hg => Rgm_nonneg hg)

/-! ### The trace test -/

/-- Corollary (10′) with slack: `X h ≤ 0.005` still gives `1 − R ≤ 0.445`. -/
lemma corollary_10_slack (oneR h X L : ℝ) (hh : 0 ≤ h) (hX : 0 < X) (hLX : L ≤ X)
    (h9 : ∀ w > 0, oneR ≤ √((2 * w + L) * h) + X / w) (hXh : X * h ≤ 0.005) :
    oneR ≤ 0.445 := by
  have hw : (0 : ℝ) < X / 0.2 := by positivity
  have := h9 (X / 0.2) hw
  have hb : X / (X / 0.2) = 0.2 := by field_simp
  rw [hb] at this
  have hs : (2 * (X / 0.2) + L) * h ≤ 0.06 := by
    have hLh : L * h ≤ X * h := mul_le_mul_of_nonneg_right hLX hh
    have : (2 * (X / 0.2) + L) * h = 10 * (X * h) + L * h := by ring
    linarith
  have hsq : √((2 * (X / 0.2) + L) * h) ≤ 0.245 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  linarith

/-- On K, the trace test at age `m` keeps `R_{g,m} ≥ 0.555` for large `g`. -/
theorem Rgm_ge_of_trace {m k : ℕ}
    (h : ∀ᶠ g in atTop, (((m + 1) * (Kgm g m + 2 ^ k) * hgm g m k : ℚ) : ℝ) ≤ 0.005) :
    ∀ᶠ g in atTop, 0.555 ≤ (Rgm g m k : ℝ) := by
  filter_upwards [h, eventually_ge_atTop k] with g hg hk
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hK : (0 : ℝ) ≤ Kgm g m := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have := corollary_10_slack (1 - Rgm g m k) (hgm g m k) ((m + 1) * (Kgm g m + 2 ^ k)) (2 ^ k)
    (hgm_nonneg hk) (by positivity) (by nlinarith) (fun w hw => trace_K hk w hw)
    (by push_cast at hg; exact hg)
  linarith

/-- **The trace test (10′) proves Dekking, given (13) under omission.** -/
theorem dekking_of_traceTest10' (h13 : ∀ h, Omitted h → ∀ k, PairBoundU k)
    (hT : TraceTest10') : Dekking := by
  rw [dekking_iff_B]
  by_contra hD
  obtain ⟨h, hh⟩ := omitted_of_not_dekking hD
  obtain ⟨k, E, hE, hEm⟩ := hT
  have hs := rawScore_sum_finite k (h13 h hh k) 0.001 (by norm_num)
  apply hE
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (hs.mul_left 100)
  · exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hm : (0 : ℝ) < m + 2 := by positivity
  by_cases hmE : m + 1 ∈ E
  · rw [Set.indicator_of_mem hmE]
    have h1 := (hEm _ hmE).2 0.001 (by norm_num)
    have h2 : ∀ᶠ g in atTop, 0.555 ≤ (Rgm g (m + 1) k : ℝ) :=
      Rgm_ge_of_trace (h1.mono fun g hg => hg.trans (by norm_num))
    have h3 : 0.555 ≤ liminf (fun g => (Rgm g (m + 1) k : ℝ)) atTop :=
      le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of_eventually_le (a := 1)
        ((eventually_ge_atTop k).mono fun _ hg => Rgm_le_one hg))) h2
    have h4 := margin_10'
    have h5 : (0.01 : ℝ) ≤ max 0 (liminf (fun g => (Rgm g (m + 1) k : ℝ)) atTop -
        √5 / (2 + √5) - 0.001) := le_max_of_le_right (by linarith)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hm]
    push_cast
    nlinarith
  · rw [Set.indicator_of_notMem hmE]; positivity

end Kol.Dek
