/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.DekkingLocal
import KolakoskiCore.DekkingSingle

/-!
# The trace test (16) on K: `TraceTest16 → Dekking`

* `cross_le`: at most `K_{g,m} · N_g / W` cuts have a return (in one direction) that leaves its
  window of `W` consecutive `k`-blocks.
* `local_K`: **(17)–(18) on K** for a set of coordinates carried with the sign.
* `two_rows`: at a cheap age one of the rows `g`, `g+1` has a constant share of carried mass.
* `trace_lower`: under an omission there are `c > 1/2` and `η > 0` such that, at every large age `m`
  and every `g ≥ k`, small normalized costs force `max(h_{g,m}, h_{g+1,m}) > c^m`.
* `dekking_of_traceTest16Avg`, `dekking_of_traceTest16`, `dekking_of_traceTest10`.
-/

namespace Kol.Dek

open Finset Kol.Tgt Filter Topology

-- `cross_le`, tested with the executable definitions
#guard (List.range' 4 5).all fun g => (List.range 4).all fun m => (List.range' 1 5).all fun W =>
  [true, false].all fun d => ((List.range' (u g) (N g)).filter fun i =>
    blockOf g 1 i / W != blockOf g 1 (mate g m (i, d)).1 / W).length ≤ Kgm g m * (N (g - 1) / W)

/-! ### Crossing returns -/

/-- In one direction the return intervals cover any point at most `K_{g,m}` times. -/
lemma itv_inter_le (g m : ℕ) (d : Bool) (Z : Finset ℕ) :
    ∑ i ∈ row g, (itv g m d i ∩ Z).card ≤ Kgm g m * Z.card := by
  rw [← sum_fiberwise_of_maps_to (g := keyK m) (t := (row g).image (keyK m))
    (fun i hi => mem_image_of_mem _ hi), Kgm_eq, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun t _ => ?_
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.2 fun i _ => inter_subset_right)
  · intro i hi i' hi' hne
    have hi := mem_filter.1 hi
    have hi' := mem_filter.1 hi'
    refine Disjoint.mono inter_subset_left inter_subset_left ?_
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact itv_disj hi.1 hi'.1 h (hi.2.trans hi'.2.symm)
    · exact (itv_disj hi'.1 hi.1 h (hi'.2.trans hi.2.symm)).symm

/-- A change of window between two cuts passes a window boundary. -/
lemma boundary {g k W : ℕ} (hk : k ≤ g) {x y : ℕ} (hx : x ∈ row g) (hy : y ∈ row g) (hxy : x ≤ y)
    (h : blockOf g k x / W ≠ blockOf g k y / W) :
    ∃ t ∈ Icc 1 (N (g - k) / W), P^[k] (u (g - k) + t * W) - 1 ∈ Ico x y := by
  have hW : 0 < W := by
    rcases Nat.eq_zero_or_pos W with h0 | h0
    · simp [h0] at h
    · exact h0
  have p1 := row_sub hk hx
  have p2 := row_sub hk hy
  rw [row, mem_Ico] at p1 p2
  have hmono : parent k x ≤ parent k y := by
    by_contra hc
    have a1 := P_iter_mono k (show parent k y + 1 ≤ parent k x by omega)
    have a2 := parent_spec k x
    have a3 := lt_parent_succ k y
    omega
  have ex : blockOf g k x = parent k x - u (g - k) := rfl
  have ey : blockOf g k y = parent k y - u (g - k) := rfl
  have hb : blockOf g k x ≤ blockOf g k y := by omega
  have hlt : blockOf g k x / W < blockOf g k y / W :=
    lt_of_le_of_ne (Nat.div_le_div_right hb) h
  refine ⟨blockOf g k y / W, mem_Icc.2 ⟨Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hlt),
    Nat.div_le_div_right (blockOf_lt hk hy).le⟩, ?_⟩
  have t1 : blockOf g k y / W * W ≤ blockOf g k y := Nat.div_mul_le_self _ _
  have t2 : blockOf g k x < blockOf g k y / W * W := (Nat.div_lt_iff_lt_mul hW).1 hlt
  set z := u (g - k) + blockOf g k y / W * W
  have z1 : z ≤ parent k y := by simp only [z]; omega
  have z2 : parent k x + 1 ≤ z := by simp only [z]; omega
  have b1 := P_iter_mono k z1
  have b2 := P_iter_mono k z2
  have b3 := parent_spec k y
  have b4 := lt_parent_succ k x
  rw [mem_Ico]; omega

/-- **Crossing returns.** -/
lemma cross_le {g k : ℕ} (hk : k ≤ g) (m W : ℕ) (d : Bool) :
    ((row g).filter fun i => blockOf g k i / W ≠ blockOf g k (mate g m (i, d)).1 / W).card ≤
      Kgm g m * (N (g - k) / W) := by
  set Z := (Icc 1 (N (g - k) / W)).image fun t => P^[k] (u (g - k) + t * W) - 1
  have hZ : Z.card ≤ N (g - k) / W := card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  refine le_trans ?_ ((itv_inter_le g m d Z).trans (Nat.mul_le_mul_left _ hZ))
  rw [card_filter]
  refine sum_le_sum fun i hi => ?_
  split_ifs with h
  · have hj : (mate g m (i, d)).1 ∈ row g :=
      mem_hedges.1 (mate_mem (m := m) (e := (i, d)) (mem_hedges.2 hi))
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
    rcases le_total i (mate g m (i, d)).1 with hle | hle
    · obtain ⟨t, ht, h1⟩ := boundary hk hi hj hle h
      refine ⟨_, mem_inter.2 ⟨?_, mem_image_of_mem _ ht⟩⟩
      rwa [itv, min_eq_left hle, max_eq_right hle]
    · obtain ⟨t, ht, h1⟩ := boundary hk hj hi hle (Ne.symm h)
      refine ⟨_, mem_inter.2 ⟨?_, mem_image_of_mem _ ht⟩⟩
      rwa [itv, min_eq_right hle, max_eq_left hle]
  · exact Nat.zero_le _

lemma N_sub_le {g k : ℕ} (hk : k ≤ g) : N (g - k) ≤ N g := by
  have h := sum_cuts hk
  have h2 : ∑ _a : Fin (N (g - k)), (1 : ℝ) ≤ ∑ a : Fin (N (g - k)), ((cutsOf g k a).length : ℝ) :=
    sum_le_sum fun a _ => by exact_mod_cast cutsOf_length_pos g k a
  rw [h] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  exact_mod_cast h2

lemma cross_half {g k : ℕ} (hk : k ≤ g) (m W : ℕ) :
    ((((kw g m k hk).S.filter fun e => (kw g m k hk).β e / W ≠
      (kw g m k hk).β ((kw g m k hk).μ e) / W).card : ℕ) : ℝ) ≤ 2 * (Kgm g m * (N g / W)) := by
  have h : ∀ d, ((((row g).filter fun i =>
      blockOf g k i / W ≠ blockOf g k (mate g m (i, d)).1 / W).card : ℕ) : ℝ) ≤
        Kgm g m * (N g / W) := fun d => by
    have h1 : ((((row g).filter fun i =>
      blockOf g k i / W ≠ blockOf g k (mate g m (i, d)).1 / W).card : ℕ) : ℝ) ≤
        ((Kgm g m * (N (g - k) / W) : ℕ) : ℝ) := by exact_mod_cast cross_le hk m W d
    refine h1.trans ?_
    rw [Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left (Nat.cast_div_le.trans ?_) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast N_sub_le hk) (Nat.cast_nonneg _)
  have e : ((((kw g m k hk).S.filter fun e => (kw g m k hk).β e / W ≠
      (kw g m k hk).β ((kw g m k hk).μ e) / W).card : ℕ) : ℝ) =
      (((row g).filter fun i =>
        blockOf g k i / W ≠ blockOf g k (mate g m (i, true)).1 / W).card : ℕ) +
      (((row g).filter fun i =>
        blockOf g k i / W ≠ blockOf g k (mate g m (i, false)).1 / W).card : ℕ) := by
    rw [card_filter, card_filter, card_filter]
    push_cast
    change ∑ e ∈ hedges g, (if blockOf g k e.1 / W ≠ blockOf g k (mate g m e).1 / W then (1 : ℝ)
      else 0) = _
    rw [sum_hedges, sum_add_distrib]
  rw [e]; have := h true; have := h false; linarith

/-- The mass of a window of `W` blocks. -/
lemma window_mass {g k : ℕ} (hk : k ≤ g) (m : ℕ) {W : ℕ} (hW : 0 < W) (t : ℕ) :
    ∑ b ∈ univ.filter (fun b : Fin (N (g - k)) => (b : ℕ) / W = t), (kw g m k hk).mass b ≤
      2 * 2 ^ k * W := by
  have h1 : ∀ b ∈ univ.filter (fun b : Fin (N (g - k)) => (b : ℕ) / W = t),
      (kw g m k hk).mass b ≤ 2 * 2 ^ k := fun b _ => by
    rw [kw_mass]
    have : ((cutsOf g k b).length : ℝ) ≤ 2 ^ k := by exact_mod_cast cutsOf_length_le g k b
    linarith
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : (univ.filter fun b : Fin (N (g - k)) => (b : ℕ) / W = t).card ≤ W := by
    calc _ ≤ (Ico (t * W) (t * W + W)).card := by
          refine card_le_card_of_injOn (fun b => (b : ℕ)) (fun b hb => ?_)
            (fun a _ b _ h => Fin.ext h)
          have hb := (mem_filter.1 hb).2
          have a1 := Nat.div_mul_le_self (b : ℕ) W
          have a2 := Nat.lt_div_mul_add (a := (b : ℕ)) hW
          rw [hb] at a1 a2
          exact mem_coe.2 (mem_Ico.2 ⟨a1, a2⟩)
      _ = W := by simp
  exact_mod_cast this

/-! ### (17)–(18) on K -/

/-- Energy of block constants close to a carried function. -/
lemma edge_energy {g m k : ℕ} (hk : k ≤ g) (F c : ℕ → ℝ)
    (hF : ∀ e ∈ hedges g, F e.1 = (esgn g m e : ℝ) * F (mate g m e).1) :
    ∑ e ∈ (kw g m k hk).S, (c ((kw g m k hk).β e) -
      (kw g m k hk).s e * c ((kw g m k hk).β ((kw g m k hk).μ e))) ^ 2 ≤
        8 * ∑ i ∈ row g, (F i - c (blockOf g k i)) ^ 2 := by
  set w := kw g m k hk
  set d : ℕ × Bool → ℝ := fun e => (F e.1 - c (blockOf g k e.1)) ^ 2
  calc _ ≤ ∑ e ∈ w.S, (2 * d e + 2 * d (w.μ e)) := by
        refine sum_le_sum fun e he => ?_
        have a1 := hF e he
        have a2 := w.s_sq e he
        show (c (blockOf g k e.1) - w.s e * c (blockOf g k (mate g m e).1)) ^ 2 ≤
          2 * (F e.1 - c (blockOf g k e.1)) ^ 2 +
            2 * (F (mate g m e).1 - c (blockOf g k (mate g m e).1)) ^ 2
        have a3 : F e.1 = w.s e * F (mate g m e).1 := a1
        set s := w.s e
        set x := F e.1; set y := F (mate g m e).1
        set p := c (blockOf g k e.1); set q := c (blockOf g k (mate g m e).1)
        have e1 : p - s * q = -(x - p) + s * (y - q) := by rw [a3]; ring
        have e2 : (s * (y - q)) ^ 2 = (y - q) ^ 2 := by
          rw [mul_pow, pow_two s, a2, one_mul]
        rw [e1]
        nlinarith [sq_nonneg ((x - p) + s * (y - q))]
    _ = 4 * ∑ e ∈ w.S, d e := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, w.sum_μ d]; ring
    _ = _ := by
        show 4 * ∑ e ∈ hedges g, d e = _
        rw [sum_hedges, ← sum_congr rfl fun i _ => two_mul (d (i, true)), ← mul_sum]
        simp only [d]; ring

variable {n : ℕ} (D : PhiD n)

/-- **(17)–(18) on K.** Coordinates `A` carried with the sign, with mass at least `N/16`, at cost
`e ≤ ηN` and `K ≤ ηW`. -/
theorem local_K (hom : Omitted n) {g m k M : ℕ} (hk : k ≤ g) (A : Finset D.κ)
    (h7 : ∀ O ∈ A, ∀ e ∈ hedges g, Y D (row g) (phs M) M e.1 O =
      (esgn g m e : ℝ) * Y D (row g) (phs M) M (mate g m e).1 O)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 192) (hcost : eB D g k M hk ≤ η * N g)
    (hmass : (N g : ℝ) / 16 ≤ ∑ i ∈ row g, ∑ O ∈ A, Y D (row g) (phs M) M i O ^ 2)
    {W : ℕ} (hW : 0 < W) (hK : (Kgm g m : ℝ) ≤ η * W) :
    (1 - 192 * η) ^ (2 * (m + 1)) ≤ 64 * 2 ^ k * W * hgm g m k := by
  have hN : (0 : ℝ) < N g := by exact_mod_cast N_pos g
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  set w := kw g m k hk with hw
  set Y' : ℕ → D.κ → ℝ := Y D (row g) (fun j => (phs M j, cellTag (blockCells g k hk) j)) M with hY'
  set F : D.κ → ℕ → ℝ := fun O a => Y' (P^[k] (u (g - k) + a)) O with hF
  have hFb : ∀ i ∈ row g, ∀ O, Y' i O = F O (blockOf g k i) := fun i hi O => Y_block D hk M hi O
  have hF1 : ∀ a < N (g - k), ∑ O ∈ A, F O a ^ 2 ≤ 1 := by
    intro a ha
    have hmem : P^[k] (u (g - k) + a) ∈ row g := by
      refine ((mem_cutsOf (k := k) hk ha).1 ?_).1
      have := cutsOf_length_pos g k a
      rw [cutsOf_length] at this
      simp only [cutsOf, List.mem_range'_1]; omega
    exact (sum_le_univ_sum_of_nonneg fun O => sq_nonneg _).trans (Y_unit D hom _ _ M hmem).le
  set μ' := ∑ i ∈ row g, ∑ O ∈ A, F O (blockOf g k i) ^ 2 with hμ'
  have hmu : ∑ a : Fin (N (g - k)), w.mass a * ∑ O ∈ A, F O a ^ 2 = 2 * μ' :=
    sum_mass_mul (m := m) hk fun a => ∑ O ∈ A, F O a ^ 2
  -- the block constants keep half the mass
  have hdiff : ∑ i ∈ row g, ∑ O ∈ A, (Y D (row g) (phs M) M i O - F O (blockOf g k i)) ^ 2 ≤
      eB D g k M hk := by
    refine sum_le_sum fun i hi => ?_
    refine (sum_le_univ_sum_of_nonneg fun O => sq_nonneg _).trans (le_of_eq ?_)
    refine sum_congr rfl fun O _ => ?_
    rw [← hFb i hi O]; ring
  have hμ1 : (N g : ℝ) / 64 ≤ μ' := by
    have h1 : ∑ i ∈ row g, ∑ O ∈ A, Y D (row g) (phs M) M i O ^ 2 ≤ 2 * μ' +
        2 * ∑ i ∈ row g, ∑ O ∈ A, (Y D (row g) (phs M) M i O - F O (blockOf g k i)) ^ 2 := by
      rw [hμ', mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun O _ => ?_
      nlinarith [sq_nonneg (Y D (row g) (phs M) M i O - 2 * F O (blockOf g k i))]
    have h2 : η * N g ≤ 1 / 192 * N g := mul_le_mul_of_nonneg_right hη hN.le
    linarith
  -- the energy
  have hen : ∑ e ∈ w.S, ∑ O ∈ A, (F O (w.β e) - w.s e * F O (w.β (w.μ e))) ^ 2 ≤
      8 * (η * N g) := by
    rw [sum_comm]
    refine (sum_le_sum fun O hO => edge_energy hk (fun i => Y D (row g) (phs M) M i O) (F O)
      (h7 O hO)).trans ?_
    rw [← mul_sum, sum_comm]
    exact mul_le_mul_of_nonneg_left (hdiff.trans hcost) (by norm_num)
  have hcr := cross_half hk m W
  have hcr2 : (Kgm g m : ℝ) * (N g / W) ≤ η * N g := by
    calc (Kgm g m : ℝ) * (N g / W) ≤ η * W * (N g / W) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ = η * N g := by field_simp
  have key := w.local_trace (fun a => kw_mass_pos hk a) A F (fun a => a / W) hF1 (2 * 2 ^ k * W)
    (fun t => window_mass hk m hW t) (x := 192 * η) (by linarith) (by
      rw [hmu]
      have h3 : η * ((N g : ℝ) / 64) ≤ η * μ' := mul_le_mul_of_nonneg_left hμ1 hη0.le
      refine (add_le_add hen (mul_le_mul_of_nonneg_left hcr (by norm_num))).trans ?_
      linarith) (m + 1)
  rw [hmu] at key
  have hh : Matrix.trace (w.T ^ (2 * (m + 1))) = hgm g m k * N g := by
    rw [hgm_eq hk]; field_simp; rfl
  rw [hh] at key
  have hr : 0 ≤ (1 - 192 * η) ^ (2 * (m + 1)) := pow_nonneg (by linarith) _
  have h4 := mul_le_mul_of_nonneg_left hμ1 hr
  refine le_of_mul_le_mul_right (a := (N g : ℝ)) ?_ hN
  linarith

/-- The normalized costs of one generation and one age. -/
noncomputable def err (g k M : ℕ) (hk : k ≤ g) : ℝ :=
  eB D g k (M + 1) hk / N g + eB D (g + 1) k M (by omega) / N (g + 1) + eV D g M / N (g + 1)

lemma N_succ_le (g : ℕ) : (N (g + 1) : ℝ) ≤ 2 * N g := by
  rw [← sum_val_row, ← card_row, mul_comm, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ => by exact_mod_cast val_le_two (Kol.k i)

/-- **The two rows.** -/
lemma two_rows (g M : ℕ) :
    (N g : ℝ) ≤ ∑ i ∈ row g, (1 - th D (row g) (M + 1) i) +
      2 * ∑ j ∈ row (g + 1), th D (row (g + 1)) M j + 2 * eV D g M := by
  have h : ∑ i ∈ row g, th D (row g) (M + 1) i ≤
      2 * ∑ j ∈ row (g + 1), th D (row (g + 1)) M j + 2 * eV D g M := by
    rw [← sum_children_row g fun j => th D (row (g + 1)) M j, eV, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    have h0 : (0 : ℕ) ∈ range (val (Kol.k i)) := mem_range.2 (val_pos _)
    refine (th_child D (row g) (row (g + 1)) M i (P i + 0)).trans ?_
    exact single_le_sum (f := fun q => 2 * th D (row (g + 1)) M (P i + q) +
      2 * ∑ O, (Y D (row g) (phs (M + 1)) (M + 1) i O - Y D (row (g + 1)) (phs M) M (P i + q) O) ^ 2)
      (fun q _ => add_nonneg (mul_nonneg zero_le_two (th_nonneg D _ _ _))
        (mul_nonneg zero_le_two (sum_nonneg fun _ _ => sq_nonneg _))) h0
  rw [sum_sub_distrib, sum_const, card_row, nsmul_eq_mul, mul_one]
  linarith

/-- At a cheap age, one of the two rows has a large trace. -/
theorem trace_or (hom : Omitted n) {g k : ℕ} (hk : k ≤ g) (M : ℕ) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / 192) (he : err D g k M hk ≤ η) {W : ℕ} (hW : 0 < W)
    (hK : ∀ g, (Kgm g (M + 1) : ℝ) ≤ η * W) :
    (1 - 192 * η) ^ (2 * (M + 2)) ≤ 64 * 2 ^ k * W * hgm g (M + 1) k ∨
      (1 - 192 * η) ^ (2 * (M + 2)) ≤ 64 * 2 ^ k * W * hgm (g + 1) (M + 1) k := by
  have hn : (0 : ℝ) < N g := by exact_mod_cast N_pos g
  have hn' : (0 : ℝ) < N (g + 1) := by exact_mod_cast N_pos (g + 1)
  have b1 : 0 ≤ eB D g k (M + 1) hk / N g := div_nonneg (eB_nonneg _ _ _ _ _) hn.le
  have b2 : 0 ≤ eB D (g + 1) k M (by omega) / N (g + 1) := div_nonneg (eB_nonneg _ _ _ _ _) hn'.le
  have b3 : 0 ≤ eV D g M / N (g + 1) := div_nonneg (eV_nonneg _ _ _) hn'.le
  unfold err at he
  have c1 : eB D g k (M + 1) hk ≤ η * N g := (div_le_iff₀ hn).1 (by linarith)
  have c2 : eB D (g + 1) k M (by omega) ≤ η * N (g + 1) := (div_le_iff₀ hn').1 (by linarith)
  have c3 : eV D g M ≤ η * N (g + 1) := (div_le_iff₀ hn').1 (by linarith)
  have h2 := two_rows D g M
  have h3 := N_succ_le g
  have h4 : η * N (g + 1) ≤ 1 / 192 * N (g + 1) := mul_le_mul_of_nonneg_right hη hn'.le
  by_cases hc : (N g : ℝ) / 16 ≤ ∑ i ∈ row g, (1 - th D (row g) (M + 1) i)
  · left
    refine local_K D hom (m := M + 1) (M := M + 1) hk (univ.filter fun O => ¬(D.l O).2 = 1)
      (fun O hO e he => by
        rw [esgn_ret]
        exact ret_top D (row g) (mate_phs he) (l_top D (mem_filter.1 hO).2)) hη0 hη c1 ?_ hW (hK g)
    refine hc.trans (le_of_eq (sum_congr rfl fun i hi => ?_))
    rw [← split_unit D hom (row g) (phs (M + 1)) (M + 1) hi, th, add_sub_cancel_left]
  · right
    refine local_K D hom (m := M + 1) (M := M) (show k ≤ g + 1 by omega) (low D)
      (fun O hO e he => by
        rw [esgn_ret]
        exact ret_low D (row (g + 1)) (mate_phs he) (mem_filter.1 hO).2) hη0 hη c2 ?_ hW (hK (g + 1))
    change _ ≤ ∑ i ∈ row (g + 1), th D (row (g + 1)) M i
    linarith

/-- **The lower bound of Theorem 3.** -/
theorem trace_lower (hom : Omitted n) (k : ℕ) : ∃ c > (1 / 2 : ℝ), ∃ η > (0 : ℝ), ∃ M0 : ℕ,
    ∀ M ≥ M0, ∀ g, ∀ hk : k ≤ g, err D g k M hk ≤ η →
      c ^ (M + 1) ≤ hgm g (M + 1) k ∨ c ^ (M + 1) ≤ hgm (g + 1) (M + 1) k := by
  set ρ : ℝ := ((2 : ℝ) ^ (n + 2) - 1) ^ ((1 : ℝ) / (n + 2 : ℕ)) with hρ
  have hρ2 : ρ < 2 := rho_lt_two (n + 2) (by omega)
  have hρ1 : 1 ≤ ρ := by
    refine Real.one_le_rpow ?_ (by positivity)
    have : (2 : ℝ) ≤ 2 ^ (n + 2) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hρ0 : 0 < ρ := by linarith
  -- choose `r < 1` with `r² / ρ > 1/2`
  have hcont : Tendsto (fun η : ℝ => (1 - 192 * η) ^ 2 / ρ) (𝓝[>] 0) (𝓝 (1 / ρ)) := by
    have : Continuous fun η : ℝ => (1 - 192 * η) ^ 2 / ρ := by fun_prop
    have h := this.tendsto 0
    norm_num at h
    rw [one_div]
    exact h.mono_left nhdsWithin_le_nhds
  have hhalf : 1 / 2 < 1 / ρ := one_div_lt_one_div_of_lt hρ0 hρ2
  obtain ⟨η, h1, h2, h3⟩ := ((hcont.eventually (lt_mem_nhds hhalf)).and
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 192 by norm_num))))).exists
  have h2 : 0 < η := h2
  have h3 : η < 1 / 192 := h3
  set r := 1 - 192 * η with hr
  have hr0 : 0 < r := by linarith
  obtain ⟨c, hc1, hc2⟩ := exists_between h1
  have hc0 : 0 < c := by linarith
  set C0 : ℝ := 2 ^ (n + 2) / η + 1 with hC0
  have hC0p : 0 < C0 := by positivity
  set q := r ^ 2 / ρ with hq
  -- `q/c > 1` beats the constant
  have hqc : 1 < q / c := (one_lt_div hc0).2 hc2
  obtain ⟨M0, hM0⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hqc).eventually_ge_atTop
    (64 * 2 ^ k * C0 / r ^ 2)).exists_forall_of_atTop
  refine ⟨c, hc1, η, h2, M0, fun M hM g hk he => ?_⟩
  set W := ⌈2 ^ (n + 2) * ρ ^ (M + 1) / η⌉₊ with hWdef
  have hx : 0 < 2 ^ (n + 2) * ρ ^ (M + 1) / η := by positivity
  have hW0 : 0 < W := Nat.ceil_pos.2 hx
  have hW0' : (0 : ℝ) < W := by exact_mod_cast hW0
  have hW1 : (W : ℝ) ≤ C0 * ρ ^ (M + 1) := by
    have a1 := (Nat.ceil_lt_add_one hx.le).le
    have a2 : 1 ≤ ρ ^ (M + 1) := one_le_pow₀ hρ1
    have a3 : C0 * ρ ^ (M + 1) = 2 ^ (n + 2) * ρ ^ (M + 1) / η + ρ ^ (M + 1) := by
      rw [hC0]; ring
    rw [a3]; exact a1.trans (by linarith)
  have hK : ∀ g, (Kgm g (M + 1) : ℝ) ≤ η * W := by
    intro g
    rw [Kgm_eq]
    refine (typeCount_le_real hom (M + 1) (row g)).trans ?_
    have a1 := Nat.le_ceil (2 ^ (n + 2) * ρ ^ (M + 1) / η)
    rw [div_le_iff₀ h2] at a1
    linarith
  have hfin : ∀ h : ℝ, r ^ (2 * (M + 2)) ≤ 64 * 2 ^ k * W * h → c ^ (M + 1) ≤ h := by
    intro h hh
    have hb := (hM0 (M + 1) (by omega))
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), hq, div_pow] at hb
    have hh0 : 0 ≤ h := by
      by_contra hneg
      have p1 : 0 < r ^ (2 * (M + 2)) := by positivity
      have p2 : 64 * 2 ^ k * W * h < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
    have d1 : r ^ (2 * (M + 2)) ≤ 64 * 2 ^ k * (C0 * ρ ^ (M + 1)) * h :=
      hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW1 (by positivity)) hh0)
    have hρp : 0 < ρ ^ (M + 1) := by positivity
    have d2 : 64 * 2 ^ k * C0 * c ^ (M + 1) * ρ ^ (M + 1) ≤ r ^ (2 * (M + 2)) := by
      have e : (r ^ 2) ^ (M + 1) / ρ ^ (M + 1) * r ^ 2 = r ^ (2 * (M + 2)) / ρ ^ (M + 1) := by
        rw [div_mul_eq_mul_div, ← pow_succ, ← pow_mul]
      rw [e, le_div_iff₀ hρp] at hb
      exact hb
    refine le_of_mul_le_mul_left (a := 64 * 2 ^ k * C0 * ρ ^ (M + 1)) ?_ (by positivity)
    linarith
  rcases trace_or D hom hk M h2 h3.le he hW0 hK with h | h
  · exact Or.inl (hfin _ h)
  · exact Or.inr (hfin _ h)

/-! ### The averaged contradiction -/

lemma hgm_le_one {g m k : ℕ} (hk : k ≤ g) : (hgm g m k : ℝ) ≤ 1 := by
  set W := kw g m k hk
  rw [hgm_eq hk, div_le_one (by exact_mod_cast N_pos g), Matrix.trace]
  have h : ∀ a ∈ (univ : Finset (Fin (N (g - k)))), (W.T ^ (2 * (m + 1))).diag a ≤ (1 : ℝ) := by
    intro a _
    refine (le_abs_self _).trans ((abs_pow_le W.T W.uns.T W.abs_T_le _ a a).trans ?_)
    rw [← pow_rowsum W.uns.T (fun a => W.uns_rowsum a (kw_mass_pos hk a)) (2 * (m + 1)) a]
    refine single_le_sum (f := fun b => (W.uns.T ^ (2 * (m + 1))) a b) (fun b _ => ?_) (mem_univ a)
    exact (abs_nonneg _).trans (abs_pow_le W.T W.uns.T W.abs_T_le _ a b)
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast N_sub_le hk

theorem no_trace16Avg (hom : Omitted n) : ¬ TraceTest16Avg := by
  rintro ⟨k, a, len, hlen, hT⟩
  obtain ⟨D⟩ := nonempty_phiD n
  obtain ⟨c, hc, η, hη, M0, hlow⟩ := trace_lower D hom k
  obtain ⟨C, hC, herr⟩ := errors_sum D hom k
  have hc0 : 0 < c := by linarith
  set c' := 1 / 2 + (c - 1 / 2) / 2 with hc'
  have hc'0 : 0 < c' := by linarith
  have hc'c : c' < c := by linarith
  obtain ⟨M1, hM1⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc'0.le hc0.le)
    ((div_lt_one hc0).2 hc'c)).eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)
      ).exists_forall_of_atTop
  -- infinitely many good ages
  set G : Set ℕ := {M | M0 ≤ M ∧ M1 ≤ M ∧
    ∀ᶠ j in atTop, (avgRows (fun g => hgm g (M + 1) k) (a j) (len j) : ℝ) ≤ c' ^ (M + 1)} with hG
  have hGinf : G.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun M => ?_
    obtain ⟨m, hm, h⟩ := hT ((c - 1 / 2) / 2) (by linarith) (M + M0 + M1 + 2)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact ⟨m', ⟨by omega, by omega, h⟩, by omega⟩
  obtain ⟨T, hTC⟩ := exists_nat_gt (2 * (C / η + 1))
  obtain ⟨S, hSG, hScard⟩ := hGinf.exists_subset_card_eq T
  -- pointwise Markov
  set f : ℕ → ℝ := fun g => T - C / η -
    ∑ M ∈ S, ((hgm g (M + 1) k : ℝ) + hgm (g + 1) (M + 1) k) / c ^ (M + 1) with hf
  have hf0 : ∀ g, k ≤ g → f g ≤ 0 := by
    intro g hg
    have h1 : ∀ M ∈ S, 1 ≤ err D g k M hg / η +
        ((hgm g (M + 1) k : ℝ) + hgm (g + 1) (M + 1) k) / c ^ (M + 1) := by
      intro M hM
      have hcp : 0 < c ^ (M + 1) := by positivity
      have p1 := hgm_nonneg (m := M + 1) hg
      have p2 := hgm_nonneg (m := M + 1) (show k ≤ g + 1 by omega)
      have p3 : 0 ≤ err D g k M hg := add_nonneg (add_nonneg
        (div_nonneg (eB_nonneg _ _ _ _ _) (Nat.cast_nonneg _))
        (div_nonneg (eB_nonneg _ _ _ _ _) (Nat.cast_nonneg _)))
        (div_nonneg (eV_nonneg _ _ _) (Nat.cast_nonneg _))
      by_cases he : err D g k M hg ≤ η
      · have : 1 ≤ ((hgm g (M + 1) k : ℝ) + hgm (g + 1) (M + 1) k) / c ^ (M + 1) := by
          rw [one_le_div hcp]
          rcases hlow M (hSG hM).1 g hg he with h | h <;> linarith
        have := div_nonneg p3 hη.le
        linarith
      · have : 1 ≤ err D g k M hg / η := (one_le_div hη).2 (not_le.1 he).le
        have := div_nonneg (add_nonneg p1 p2) hcp.le
        linarith
    have h2 := card_nsmul_le_sum S _ 1 h1
    rw [hScard, nsmul_eq_mul, mul_one, sum_add_distrib, ← sum_div] at h2
    have h3 : ∑ M ∈ S, err D g k M hg ≤ C := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range (S.sup id + 1)) (fun M hM =>
        mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hM))) fun M _ _ => ?_) (herr g hg _)
      exact add_nonneg (add_nonneg
        (div_nonneg (eB_nonneg _ _ _ _ _) (Nat.cast_nonneg _))
        (div_nonneg (eB_nonneg _ _ _ _ _) (Nat.cast_nonneg _)))
        (div_nonneg (eV_nonneg _ _ _) (Nat.cast_nonneg _))
    have h4 := div_le_div_of_nonneg_right h3 hη.le
    simp only [hf]; linarith
  set b : ℕ → ℝ := fun M => 1 + ∑ g ∈ range k, |(hgm g (M + 1) k : ℝ)| with hb
  set B : ℝ := ∑ g ∈ range k, |f g| + ∑ M ∈ S, b M / c ^ (M + 1) with hB
  have e1 : ∀ᶠ j in atTop, ∀ M ∈ S,
      (avgRows (fun g => hgm g (M + 1) k) (a j) (len j) : ℝ) ≤ c' ^ (M + 1) :=
    (eventually_all_finset _).2 fun M hM => (hSG hM).2.2
  obtain ⟨j, hj1, hj2, hj3⟩ := (e1.and (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hlen
    |>.eventually_ge_atTop B).and (hlen.eventually_ge_atTop (k + 1)))).exists
  have hj2 : B ≤ len j := hj2
  have hl : (0 : ℝ) < len j := by exact_mod_cast (show 0 < len j by omega)
  have h5 := avg_bound k f (fun _ => 0) (fun _ => le_rfl) hf0 (a j) (len j)
  rw [sum_const_zero, zero_add] at h5
  -- each age
  have h6 : ∀ M ∈ S, ∑ g ∈ Ico (a j) (a j + len j),
      ((hgm g (M + 1) k : ℝ) + hgm (g + 1) (M + 1) k) / c ^ (M + 1) ≤
        len j * (1 / 4) + b M / c ^ (M + 1) := by
    intro M hM
    have hcp : 0 < c ^ (M + 1) := by positivity
    have s1 : ∀ x l, ∑ g ∈ Ico x (x + l), (hgm (g + 1) (M + 1) k : ℝ) =
        ∑ g ∈ Ico x (x + l), (hgm g (M + 1) k : ℝ) + hgm (x + l) (M + 1) k - hgm x (M + 1) k := by
      intro x l
      induction l with
      | zero => simp
      | succ l ih =>
        rw [← add_assoc, sum_Ico_succ_top (Nat.le_add_right _ _),
          sum_Ico_succ_top (Nat.le_add_right _ _), ih]; ring
    have s2 : (hgm (a j + len j) (M + 1) k : ℝ) ≤ 1 := hgm_le_one (by omega)
    have s3 : -(hgm (a j) (M + 1) k : ℝ) ≤ ∑ g ∈ range k, |(hgm g (M + 1) k : ℝ)| := by
      have s0 : 0 ≤ ∑ g ∈ range k, |(hgm g (M + 1) k : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
      by_cases h : k ≤ a j
      · have := hgm_nonneg (m := M + 1) h; linarith
      · refine (neg_le_abs _).trans (single_le_sum (f := fun g => |(hgm g (M + 1) k : ℝ)|)
          (fun _ _ => abs_nonneg _) (mem_range.2 (by omega)))
    have s4 := hj1 M hM
    rw [avgRows_cast, div_le_iff₀ hl] at s4
    have s5 : c' ^ (M + 1) ≤ 1 / 8 * c ^ (M + 1) := by
      have := hM1 (M + 1) (by have := (hSG hM).2.1; omega)
      rwa [div_pow, div_le_iff₀ hcp] at this
    have s6 := mul_le_mul_of_nonneg_right s5 hl.le
    rw [← sum_div, sum_add_distrib, s1, div_le_iff₀ hcp, add_mul, div_mul_cancel₀ _ hcp.ne']
    simp only [hb]; linarith
  have h7 : ∑ g ∈ Ico (a j) (a j + len j), f g = len j * (T - C / η) -
      ∑ M ∈ S, ∑ g ∈ Ico (a j) (a j + len j),
        ((hgm g (M + 1) k : ℝ) + hgm (g + 1) (M + 1) k) / c ^ (M + 1) := by
    simp only [hf]
    rw [sum_sub_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, sum_comm]
  have h8 := sum_le_sum h6
  rw [sum_add_distrib, sum_const, hScard, nsmul_eq_mul] at h8
  have h9 : (len j : ℝ) * (T - C / η) ≤ T * (len j * (1 / 4)) + len j := by
    rw [h7] at h5; linarith
  have h10 : (T : ℝ) - C / η ≤ T / 4 + 1 := by
    refine le_of_mul_le_mul_left ?_ hl
    linarith
  have : 0 ≤ C / η := div_nonneg hC hη.le
  linarith

/-! ### The targets -/

/-- **The trace test (16), averaged: `TraceTest16Avg → Dekking`**, no hypothesis left. -/
theorem dekking_of_traceTest16Avg (hT : TraceTest16Avg) : Dekking := by
  rw [dekking_iff_B]
  by_contra hD
  obtain ⟨h, hh⟩ := omitted_of_not_dekking hD
  exact no_trace16Avg hh hT

theorem traceTest16Avg_of (hT : TraceTest16) : TraceTest16Avg := by
  obtain ⟨k, h⟩ := hT
  refine ⟨k, fun j => j, fun j => j + 1, tendsto_add_atTop_nat 1, fun ε hε M => ?_⟩
  obtain ⟨m, hm, h1⟩ := h ε hε M
  exact ⟨m, hm, avg_window_le h1⟩

/-- **The trace test (16): `TraceTest16 → Dekking`**, no hypothesis left. -/
theorem dekking_of_traceTest16 (hT : TraceTest16) : Dekking :=
  dekking_of_traceTest16Avg (traceTest16Avg_of hT)

/-- Theorem 3 contains the harmonic trace test. -/
theorem traceTest16_of (hT : TraceTest10) : TraceTest16 := by
  obtain ⟨k, E, hE, h⟩ := hT
  refine ⟨k, fun ε hε M => ?_⟩
  have hinf : ∀ M', ∃ m ≥ M', m ∈ E := by
    by_contra hc
    push Not at hc
    obtain ⟨M', hM'⟩ := hc
    refine hE (summable_of_ne_finset_zero (s := range M') fun m hm => ?_)
    exact Set.indicator_of_notMem (hM' m (by simpa using hm)) _
  obtain ⟨M2, hM2⟩ := eventually_atTop.1 (h (ε / 2) (by linarith))
  obtain ⟨m, hm, hmE⟩ := hinf (M + M2 + 1)
  refine ⟨m, by omega, ?_⟩
  have hlt : (1 / 2 + ε / 2) ^ m < (1 / 2 + ε) ^ m :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  exact (hM2 m (by omega) hmE _ (sub_pos.2 hlt)).mono fun g hg => hg.trans (by linarith)

/-- **`TraceTest10 → Dekking`**, no hypothesis left. -/
theorem dekking_of_traceTest10 (hT : TraceTest10) : Dekking :=
  dekking_of_traceTest16 (traceTest16_of hT)

end Kol.Dek
