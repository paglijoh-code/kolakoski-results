/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.DekkingPair

/-!
# Theorem A: a single age suffices, `SingleAgeScore → Dekking`

* `Qgm`: the letter-tilted row score `E_g(c r)/λ_g`; `Sgm_eq`: `S = (R + Q)/2`.
* `single_ineq`: `Q_{g,m} + R_{g+1,m} − 1 ≤` errors, from `s + s' − 1 ≤ min(s, s') ≤ s u² + s' v²`.
* `single_sum`: **(12)**, the excesses have harmonic mass bounded uniformly in the generation.
* `avg_bound`: averages over a window of rows of length `len`, up to `O(1/len)`.
* `singleAvg_sum_finite`: **(2)** for averages; `dekking_of_singleAge`, `dekking_of_singleAgeAvg`.
-/

namespace Kol.Dek

open Finset Kol.Tgt Filter Topology

-- `S = (R + Q)/2`
#guard (List.range' 3 6).all fun g => (List.range 4).all fun m =>
  Sgm g m 1 == (Rgm g m 1 + (((rBlock g m 1).zipIdx.map fun e =>
    ((cutsOf g 1 e.2).map fun i => (val (k i) : ℚ)).sum * e.1).sum) / N (g + 1)) / 2

/-! ### `S` as the mean of two row scores -/

/-- The letter-tilted row score. -/
noncomputable def Qgm (g m k : ℕ) : ℝ :=
  (∑ i ∈ row g, (val (Kol.k i) : ℝ) * rc g m k i) / N (g + 1)

lemma rBlock_getD {g m k : ℕ} (hk : k ≤ g) (a : Fin (N (g - k))) :
    (((rBlock g m k).getD a 0 : ℚ) : ℝ) = rb g m k hk a := by
  obtain ⟨hs, he⟩ := mpow_Tmat (m := m) hk (m + 1)
  have ha : (a : ℕ) < (mpow (Tmat g m k) (m + 1)).length := by rw [hs.1]; exact a.2
  unfold rBlock rb
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ha), List.getElem_map, sum_list_getD,
    List.length_map, hs.2 _ (List.getElem_mem ha), Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ((((mpow (Tmat g m k) (m + 1))[(a : ℕ)].map fun q => |q|).getD i 0 : ℚ) : ℝ))]
  refine sum_congr rfl fun b _ => ?_
  have hb : (b : ℕ) < (mpow (Tmat g m k) (m + 1))[(a : ℕ)].length := by
    rw [hs.2 _ (List.getElem_mem ha)]; exact b.2
  rw [← he, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hb), List.getElem_map,
    Rat.cast_abs, ent, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]

theorem Sgm_eq {g m k : ℕ} (hk : k ≤ g) :
    (Sgm g m k : ℝ) = ((Rgm g m k : ℝ) + Qgm g m k) / 2 := by
  have hn : (0 : ℝ) < N g := by exact_mod_cast N_pos g
  have hn' : (0 : ℝ) < N (g + 1) := by exact_mod_cast N_pos (g + 1)
  have hs := (mpow_Tmat (m := m) hk (m + 1)).1
  have hl : (rBlock g m k).length = N (g - k) := by simp [rBlock, hs.1]
  have key : (((rBlock g m k).zipIdx.map fun e => ((cutsOf g k e.2).map fun i =>
      (1 + (if Kol.k i then 2 else 1) * (N g : ℚ) / N (g + 1)) * e.1).sum).sum : ℚ) =
      ∑ a : Fin (N (g - k)), ∑ i ∈ row g, if blockOf g k i = a then
        (1 + (val (Kol.k i) : ℚ) * (N g : ℚ) / N (g + 1)) * (rBlock g m k).getD a 0 else 0 := by
    rw [sum_zipIdx _ (0 : ℚ), hl, ← Fin.sum_univ_eq_sum_range
      (fun a => ((cutsOf g k a).map fun i =>
        (1 + (if Kol.k i then 2 else 1) * (N g : ℚ) / N (g + 1)) * (rBlock g m k).getD a 0).sum)]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_list_cuts hk a.2]
    refine sum_congr rfl fun i _ => ?_
    cases Kol.k i <;> simp [val]
  have key2 : (((rBlock g m k).zipIdx.map fun e => ((cutsOf g k e.2).map fun i =>
      (1 + (if Kol.k i then 2 else 1) * (N g : ℚ) / N (g + 1)) * e.1).sum).sum : ℚ) =
      ∑ i ∈ row g, (1 + (val (Kol.k i) : ℝ) * N g / N (g + 1)) * rc g m k i := by
    rw [key, Rat.cast_sum]
    simp only [Rat.cast_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single (⟨_, blockOf_lt hk hi⟩ : Fin (N (g - k)))]
    · rw [ite_eq_left rfl, Rat.cast_mul, rBlock_getD hk, rc, dite_eq_left hk]
      congr 1
      · push_cast; rfl
      exact (congrFun (HWalk.ext_coe (rb g m k hk)) ⟨_, blockOf_lt hk hi⟩).symm
    · intro b _ hb
      rw [ite_eq_right fun h => hb (Fin.ext h.symm), Rat.cast_zero]
    · simp
  unfold Sgm Qgm
  rw [Rat.cast_div, key2, Rgm_eq_rc hk]
  have e : ∑ i ∈ row g, (1 + (val (Kol.k i) : ℝ) * N g / N (g + 1)) * rc g m k i =
      ∑ i ∈ row g, rc g m k i +
        N g / N (g + 1) * ∑ i ∈ row g, (val (Kol.k i) : ℝ) * rc g m k i := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]; push_cast; field_simp

lemma Qgm_nonneg (g m k : ℕ) : 0 ≤ Qgm g m k :=
  div_nonneg (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (rc_nonneg g m k i))
    (Nat.cast_nonneg _)

lemma Qgm_le_one (g m k : ℕ) : Qgm g m k ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  rw [← sum_val_row]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (rc_le_one g m k i)

/-! ### (12) -/

variable {n : ℕ} (D : PhiD n)

lemma th_nonneg (I : Finset ℕ) (M i : ℕ) : 0 ≤ th D I M i := sum_nonneg fun _ _ => sq_nonneg _

lemma th_le_one (hom : Omitted n) (I : Finset ℕ) (M : ℕ) {i : ℕ} (hi : i ∈ I) :
    th D I M i ≤ 1 :=
  (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (Y_unit D hom I _ M hi).le

lemma child_mem {g i q : ℕ} (hi : i ∈ row g) (hq : q ∈ range (val (k i))) :
    P i + q ∈ row (g + 1) := by
  rw [row, mem_Ico] at hi
  have a1 := P_mono hi.1
  have a2 := P_mono (show i + 1 ≤ u (g + 1) from hi.2)
  have a3 := mem_range.1 hq
  rw [P_succ] at a2
  rw [row_succ_eq, mem_Ico]; omega

lemma sum_children_row (g : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ row g, ∑ q ∈ range (val (k i)), F (P i + q) = ∑ j ∈ row (g + 1), F j := by
  have h1 := sum_children (u g) (u (g + 1)) (u_le_succ g) F
  rwa [← row_succ_eq] at h1

/-- The masses in the low coordinates at a parent and at a child. -/
lemma th_child (I I' : Finset ℕ) (M i j : ℕ) :
    th D I (M + 1) i ≤ 2 * th D I' M j +
      2 * ∑ O, (Y D I (phs (M + 1)) (M + 1) i O - Y D I' (phs M) M j O) ^ 2 := by
  have h : ∑ O ∈ low D, (Y D I (phs (M + 1)) (M + 1) i O - Y D I' (phs M) M j O) ^ 2 ≤
      ∑ O, (Y D I (phs (M + 1)) (M + 1) i O - Y D I' (phs M) M j O) ^ 2 :=
    sum_le_univ_sum_of_nonneg fun O => sq_nonneg _
  have h2 : th D I (M + 1) i ≤ 2 * th D I' M j +
      2 * ∑ O ∈ low D, (Y D I (phs (M + 1)) (M + 1) i O - Y D I' (phs M) M j O) ^ 2 := by
    unfold th
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun O _ => ?_
    set x := Y D I (phs (M + 1)) (M + 1) i O
    set y := Y D I' (phs M) M j O
    nlinarith [sq_nonneg (x - 2 * y)]
  linarith

/-- Row `g`, coordinates `(1,0)`: `Σ r (1 − θ) ≤ 6(M+1) e`. -/
lemma cost_top (hom : Omitted n) {g k : ℕ} (hk : k ≤ g) (M : ℕ) :
    ∑ i ∈ row g, rc g M k i * (1 - th D (row g) M i) ≤ 6 * (M + 1) * eB D g k M hk := by
  have h := ret_coords D (m := M) (M := M) hk (univ.filter fun O => ¬(D.l O).2 = 1)
    (fun O hO e he => by
      rw [esgn_ret]
      exact ret_top D (row g) (mate_phs he) (l_top D (mem_filter.1 hO).2))
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) h
  have h1 := split_unit D hom (row g) (phs M) M hi
  rw [← h1, th, add_sub_cancel_left]

/-- Coordinates `ℓ₂ = 1` at the lower age: `Σ r θ' ≤ 6(M+2) e`. -/
lemma cost_low {g k : ℕ} (hk : k ≤ g) (M : ℕ) :
    ∑ i ∈ row g, rc g (M + 1) k i * th D (row g) M i ≤ 6 * (M + 2) * eB D g k M hk := by
  have h := ret_coords D (m := M + 1) (M := M) hk (low D)
    (fun O hO e he => by
      rw [esgn_ret]
      exact ret_low D (row g) (mate_phs he) (mem_filter.1 hO).2)
  push_cast at h
  rwa [show (M : ℝ) + 1 + 1 = M + 2 by ring] at h

/-- **(12), one generation and one age.** -/
theorem single_ineq (hom : Omitted n) {g k : ℕ} (hk : k ≤ g) (M : ℕ) :
    Qgm g (M + 1) k + (Rgm (g + 1) (M + 1) k : ℝ) - 1 ≤
      12 * (M + 2) * (eB D g k (M + 1) hk / N g + eB D (g + 1) k M (by omega) / N (g + 1)) +
        2 * (eV D g M / N (g + 1)) := by
  have hn : (0 : ℝ) < N g := by exact_mod_cast N_pos g
  have hn' : (0 : ℝ) < N (g + 1) := by exact_mod_cast N_pos (g + 1)
  have h1 := cost_top D hom hk (M + 1)
  have h2 := cost_low D (show k ≤ g + 1 by omega) M
  push_cast at h1
  rw [show (M : ℝ) + 1 + 1 = M + 2 by ring] at h1
  set s := rc g (M + 1) k
  set s' := rc (g + 1) (M + 1) k
  have key : ∑ i ∈ row g, (val (Kol.k i) : ℝ) * s i + ∑ j ∈ row (g + 1), s' j - N (g + 1) ≤
      2 * ∑ i ∈ row g, s i * (1 - th D (row g) (M + 1) i) +
        2 * ∑ j ∈ row (g + 1), s' j * th D (row (g + 1)) M j + 2 * eV D g M := by
    rw [← sum_val_row, ← sum_children_row g s',
      ← sum_children_row g fun j => s' j * th D (row (g + 1)) M j, eV, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have s0 := rc_nonneg g (M + 1) k i
    have s1 := rc_le_one g (M + 1) k i
    have t0 := th_nonneg D (row g) (M + 1) i
    have t1 := th_le_one D hom (row g) (M + 1) hi
    have e1 : (val (Kol.k i) : ℝ) * s i + ∑ q ∈ range (val (Kol.k i)), s' (P i + q) -
        (val (Kol.k i) : ℝ) = ∑ q ∈ range (val (Kol.k i)), (s i + s' (P i + q) - 1) := by
      rw [sum_sub_distrib, sum_add_distrib]; simp
    have hv : ((val (Kol.k i) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast val_le_two (Kol.k i)
    have e2 : ∑ q ∈ range (val (Kol.k i)), s i * (1 - th D (row g) (M + 1) i) ≤
        2 * (s i * (1 - th D (row g) (M + 1) i)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hv (mul_nonneg s0 (by linarith))
    rw [e1]
    refine le_trans ?_ (add_le_add_left (add_le_add_left e2 _) _)
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have r0 := rc_nonneg (g + 1) (M + 1) k (P i + q)
    have r1 := rc_le_one (g + 1) (M + 1) k (P i + q)
    have h3 := th_child D (row g) (row (g + 1)) M i (P i + q)
    set d := ∑ O, (Y D (row g) (phs (M + 1)) (M + 1) i O -
      Y D (row (g + 1)) (phs M) M (P i + q) O) ^ 2
    have hd : 0 ≤ d := sum_nonneg fun _ _ => sq_nonneg _
    set θ := th D (row g) (M + 1) i
    set θ' := th D (row (g + 1)) M (P i + q)
    change s i + s' (P i + q) - 1 ≤ _
    have a0 : 0 ≤ s i := s0
    have a1 : s i ≤ 1 := s1
    have b0 : 0 ≤ s' (P i + q) := r0
    have b1 : s' (P i + q) ≤ 1 := r1
    have c1 := mul_le_mul_of_nonneg_left h3 b0
    have c2 := mul_le_of_le_one_left hd b1
    nlinarith [mul_nonneg t0 (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 b1)]
  rw [Qgm, Rgm_eq_rc (show k ≤ g + 1 by omega)]
  have e : (∑ i ∈ row g, (val (Kol.k i) : ℝ) * s i) / N (g + 1) +
      (∑ j ∈ row (g + 1), s' j) / N (g + 1) - 1 =
      (∑ i ∈ row g, (val (Kol.k i) : ℝ) * s i + ∑ j ∈ row (g + 1), s' j - N (g + 1)) /
        N (g + 1) := by field_simp
  change (∑ i ∈ row g, (val (Kol.k i) : ℝ) * s i) / N (g + 1) +
      (∑ j ∈ row (g + 1), s' j) / N (g + 1) - 1 ≤ _
  rw [e]
  have hB := eB_nonneg D g k (M + 1) hk
  have f1 : eB D g k (M + 1) hk / N (g + 1) ≤ eB D g k (M + 1) hk / N g :=
    div_le_div_of_nonneg_left hB hn (N_mono_succ g)
  have hM : (0 : ℝ) ≤ 12 * (M + 2) := by positivity
  calc _ ≤ (12 * (M + 2) * (eB D g k (M + 1) hk + eB D (g + 1) k M (by omega)) +
        2 * eV D g M) / N (g + 1) := by
        apply div_le_div_of_nonneg_right _ hn'.le; linarith
    _ = 12 * (M + 2) * (eB D g k (M + 1) hk / N (g + 1) +
          eB D (g + 1) k M (by omega) / N (g + 1)) + 2 * (eV D g M / N (g + 1)) := by ring
    _ ≤ _ := by gcongr

/-- The three error terms of one generation have bounded total over all ages. -/
theorem errors_sum (hom : Omitted n) (k : ℕ) : ∃ C ≥ 0, ∀ g, ∀ hk : k ≤ g, ∀ T,
    ∑ m ∈ range T, (eB D g k (m + 1) hk / N g + eB D (g + 1) k m (by omega) / N (g + 1) +
      eV D g m / N (g + 1)) ≤ C := by
  obtain ⟨K2, hK2, h2⟩ := cell_cost D hom (2 ^ k)
  obtain ⟨K3, hK3, h3⟩ := vert_cost D hom
  refine ⟨K2 + K2 + K3, by positivity, fun g hk T => ?_⟩
  have hn : (0 : ℝ) < N g := by exact_mod_cast N_pos g
  have hn' : (0 : ℝ) < N (g + 1) := by exact_mod_cast N_pos (g + 1)
  have s2 : ∑ m ∈ range T, eB D g k (m + 1) hk ≤ K2 * N g := by
    have h := h2 (row g) (blockCells g k hk) (T + 1)
    rw [card_row, sum_range_succ'] at h
    exact (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans h
  have s3 : ∑ m ∈ range T, eB D (g + 1) k m (by omega) ≤ K2 * N (g + 1) := by
    have h := h2 (row (g + 1)) (blockCells (g + 1) k (by omega)) T
    rw [card_row] at h; exact h
  have s4 : ∑ m ∈ range T, eV D g m ≤ K3 * N (g + 1) := by
    have h := h3 (u g) (u (g + 1)) (u_le_succ g) T
    rw [← row_succ_eq, card_row] at h; exact h
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div]
  exact add_le_add (add_le_add ((div_le_iff₀ hn).2 s2) ((div_le_iff₀ hn').2 s3))
    ((div_le_iff₀ hn').2 s4)

lemma eV_nonneg (g M : ℕ) : 0 ≤ eV D g M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- **(12)**, uniformly in the generation. -/
theorem single_sum {n : ℕ} (hom : Omitted n) (k : ℕ) : ∃ C ≥ 0, ∀ g, k ≤ g → ∀ T,
    ∑ m ∈ range T, max 0 (Qgm g (m + 1) k + (Rgm (g + 1) (m + 1) k : ℝ) - 1) / (m + 2) ≤ C := by
  obtain ⟨D⟩ := nonempty_phiD n
  obtain ⟨C, hC, h⟩ := errors_sum D hom k
  refine ⟨12 * C, by positivity, fun g hk T => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h g hk T) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hm : (0 : ℝ) < m + 2 := by positivity
  have b1 : 0 ≤ eB D g k (m + 1) hk / N g := div_nonneg (eB_nonneg _ _ _ _ _) (Nat.cast_nonneg _)
  have b2 : 0 ≤ eB D (g + 1) k m (by omega) / N (g + 1) :=
    div_nonneg (eB_nonneg _ _ _ _ _) (Nat.cast_nonneg _)
  have b3 : 0 ≤ eV D g m / N (g + 1) := div_nonneg (eV_nonneg _ _ _) (Nat.cast_nonneg _)
  rw [div_le_iff₀ hm]
  refine max_le (by positivity) ((single_ineq D hom hk m).trans ?_)
  have hm1 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith [mul_nonneg b3 hm1]

/-! ### Averages over windows of rows -/

lemma avgRows_cast (f : ℕ → ℚ) (a len : ℕ) :
    ((avgRows f a len : ℚ) : ℝ) = (∑ g ∈ Ico a (a + len), (f g : ℝ)) / len := by
  have h : ((List.range' a len).map f).sum = ∑ g ∈ Ico a (a + len), f g := by
    rw [← List.sum_toFinset _ (List.nodup_range' (s := a) (n := len))]
    refine sum_congr ?_ fun _ _ => rfl
    ext i; simp [List.mem_range'_1]
  rw [avgRows, h]; push_cast; rfl

/-- Cofinitely valid pointwise bounds average up to `B/len`. -/
lemma avg_bound (k : ℕ) (f X : ℕ → ℝ) (hX : ∀ g, 0 ≤ X g) (h : ∀ g, k ≤ g → f g ≤ X g) (a len : ℕ) :
    ∑ g ∈ Ico a (a + len), f g ≤ ∑ g ∈ Ico a (a + len), X g + ∑ g ∈ range k, |f g| := by
  have h1 : ∀ g ∈ Ico a (a + len), f g ≤ X g + if g ∈ range k then |f g| else 0 := by
    intro g _
    split_ifs with hg
    · have := hX g; have := le_abs_self (f g); linarith
    · rw [add_zero]; exact h g (by simpa using hg)
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib]
  refine add_le_add_right ?_ _
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun g hg => (mem_filter.1 hg).2) fun _ _ _ => abs_nonneg _

/-- **(2) for averages.** Under an omission the averaged single-age sum is finite. -/
theorem singleAvg_sum_finite (hom : Omitted n) (k : ℕ) (a len : ℕ → ℕ)
    (hlen : Tendsto len atTop atTop) : Summable fun m : ℕ =>
      max 0 (liminf (fun j => (avgRows (fun g => Sgm g (m + 1) k) (a j) (len j) : ℝ)) atTop
        - 1 / 2) / (m + 2) := by
  obtain ⟨C, hC, h12⟩ := single_sum hom k
  refine summable_of_sum_range_le (c := C + 2) (fun m => by positivity) fun T => ?_
  -- pointwise pieces
  set X : ℕ → ℕ → ℝ := fun m g => if k ≤ g then
    max 0 (Qgm g (m + 1) k + (Rgm (g + 1) (m + 1) k : ℝ) - 1) else 0 with hXdef
  have hX0 : ∀ m g, 0 ≤ X m g := fun m g => by
    simp only [hXdef]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  set W : ℕ → ℕ → ℝ := fun m g => if k ≤ g then (Rgm g (m + 1) k : ℝ) else 0 with hWdef
  have hW : ∀ m g, 0 ≤ W m g ∧ W m g ≤ 1 := fun m g => by
    simp only [hWdef]; split_ifs with h
    · exact ⟨Rgm_nonneg h, Rgm_le_one h⟩
    · exact ⟨le_rfl, zero_le_one⟩
  set f : ℕ → ℕ → ℝ := fun m g => (Sgm g (m + 1) k : ℝ) - 1 / 2 - (W m g - W m (g + 1)) / 2 with hf
  have hfX : ∀ m g, k ≤ g → f m g ≤ X m g / 2 := fun m g hg => by
    have e1 : W m g = Rgm g (m + 1) k := ite_eq_left hg
    have e2 : W m (g + 1) = Rgm (g + 1) (m + 1) k := ite_eq_left (by omega)
    have e3 : X m g = max 0 (Qgm g (m + 1) k + (Rgm (g + 1) (m + 1) k : ℝ) - 1) := ite_eq_left hg
    have := le_max_right 0 (Qgm g (m + 1) k + (Rgm (g + 1) (m + 1) k : ℝ) - 1)
    simp only [hf]
    rw [e1, e2, e3, Sgm_eq hg]; linarith
  set B : ℕ → ℝ := fun m => ∑ g ∈ range k, |f m g| + 1 with hB
  have hB0 : ∀ m, 0 ≤ B m := fun m => by
    have : 0 ≤ ∑ g ∈ range k, |f m g| := sum_nonneg fun _ _ => abs_nonneg _
    simp only [hB]; linarith
  have tele : ∀ m a l, ∑ g ∈ Ico a (a + l), (W m g - W m (g + 1)) / 2 ≤ 1 := by
    intro m a l
    have : ∑ g ∈ Ico a (a + l), (W m g - W m (g + 1)) = W m a - W m (a + l) := by
      induction l with
      | zero => simp
      | succ l ih => rw [← add_assoc, sum_Ico_succ_top (Nat.le_add_right _ _), ih]; ring
    rw [← sum_div, this]
    have := (hW m a).2; have := (hW m (a + l)).1; linarith
  have main : ∀ m a l, 0 < l → (avgRows (fun g => Sgm g (m + 1) k) a l : ℝ) - 1 / 2 ≤
      (∑ g ∈ Ico a (a + l), X m g) / l + B m / l := by
    intro m a l hl
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have h1 := avg_bound k (f m) (fun g => X m g / 2) (fun g => by have := hX0 m g; positivity)
      (hfX m) a l
    have h2 := tele m a l
    have h3 : ∑ g ∈ Ico a (a + l), f m g = ∑ g ∈ Ico a (a + l), (Sgm g (m + 1) k : ℝ) - l * (1 / 2) -
        ∑ g ∈ Ico a (a + l), (W m g - W m (g + 1)) / 2 := by
      simp only [hf]
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.add_sub_cancel_left]
    have h4 : 0 ≤ ∑ g ∈ Ico a (a + l), X m g := sum_nonneg fun g _ => hX0 m g
    rw [← sum_div] at h1
    rw [avgRows_cast, ← add_div, div_sub' hl'.ne', div_le_div_iff_of_pos_right hl']
    simp only [hB]; linarith
  -- lower bound for the averages, to handle the `liminf`
  have hbdd : ∀ m, IsBoundedUnder (· ≥ ·) atTop
      fun j => (avgRows (fun g => Sgm g (m + 1) k) (a j) (len j) : ℝ) := by
    intro m
    refine isBoundedUnder_of_eventually_ge (a := -∑ g ∈ range k, |-(Sgm g (m + 1) k : ℝ)|)
      ((hlen.eventually_ge_atTop 1).mono fun j hj => ?_)
    have hl' : (1 : ℝ) ≤ len j := by exact_mod_cast hj
    have h1 := avg_bound k (fun g => -(Sgm g (m + 1) k : ℝ)) (fun _ => 0) (fun _ => le_rfl)
      (fun g hg => by
        have := Sgm_eq (m := m + 1) hg
        have := Rgm_nonneg (m := m + 1) hg
        have := Qgm_nonneg g (m + 1) k
        linarith) (a j) (len j)
    rw [sum_neg_distrib, sum_const_zero, zero_add] at h1
    have h0 : 0 ≤ ∑ g ∈ range k, |-(Sgm g (m + 1) k : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
    rw [avgRows_cast, le_div_iff₀ (by linarith)]
    nlinarith
  set η : ℝ := 1 / (T + 1) with hη
  have hη0 : 0 < η := by positivity
  have e1 : ∀ᶠ j in atTop, ∀ m ∈ range T,
      liminf (fun j => (avgRows (fun g => Sgm g (m + 1) k) (a j) (len j) : ℝ)) atTop - η <
        avgRows (fun g => Sgm g (m + 1) k) (a j) (len j) :=
    (eventually_all_finset _).2 fun m _ => eventually_lt_of_lt_liminf (by linarith) (hbdd m)
  have e2 : ∀ᶠ j in atTop, ∑ m ∈ range T, B m ≤ len j :=
    (tendsto_natCast_atTop_atTop.comp hlen).eventually_ge_atTop _
  obtain ⟨j, hj1, hj2, hj3⟩ := (e1.and (e2.and (hlen.eventually_ge_atTop 1))).exists
  have hl' : (0 : ℝ) < len j := by exact_mod_cast hj3
  have step : ∀ m ∈ range T, max 0 (liminf (fun j =>
      (avgRows (fun g => Sgm g (m + 1) k) (a j) (len j) : ℝ)) atTop - 1 / 2) / (m + 2) ≤
      (∑ g ∈ Ico (a j) (a j + len j), X m g / (m + 2)) / len j + B m / len j + η := by
    intro m hm
    have h1 := hj1 m hm
    have h2 := main m (a j) (len j) hj3
    have hm2 : (1 : ℝ) ≤ m + 2 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith
    have h4 : 0 ≤ (∑ g ∈ Ico (a j) (a j + len j), X m g) / len j :=
      div_nonneg (sum_nonneg fun g _ => hX0 m g) hl'.le
    have h5 : 0 ≤ B m / len j := div_nonneg (hB0 m) hl'.le
    rw [← sum_div, div_right_comm, div_le_iff₀ (by linarith), add_mul, add_mul,
      div_mul_cancel₀ _ (by linarith)]
    refine max_le (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_left hm2 h5, mul_le_mul_of_nonneg_left hm2 hη0.le]
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, sum_const, card_range, nsmul_eq_mul,
    sum_comm]
  have f1 : (∑ g ∈ Ico (a j) (a j + len j), ∑ m ∈ range T, X m g / (m + 2)) / len j ≤ C := by
    rw [div_le_iff₀ hl']
    have : ∀ g ∈ Ico (a j) (a j + len j), ∑ m ∈ range T, X m g / (m + 2) ≤ C := by
      intro g _
      by_cases hg : k ≤ g
      · refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) (h12 g hg T)
        simp only [hXdef, ite_eq_left hg]
      · refine le_trans (le_of_eq (sum_eq_zero fun m _ => ?_)) hC
        simp only [hXdef, ite_eq_right hg, zero_div]
    refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_comm]
  have f2 : (∑ m ∈ range T, B m) / len j ≤ 1 := div_le_one_of_le₀ hj2 hl'.le
  have f3 : (T : ℝ) * η ≤ 1 := by
    rw [hη, mul_one_div]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  linarith

/-! ### The targets -/

/-- **`SingleAgeScoreAvg → Dekking`**, no hypothesis left. -/
theorem dekking_of_singleAgeAvg (hS : SingleAgeScoreAvg) : Dekking := by
  rw [dekking_iff_B]
  by_contra hD
  obtain ⟨h, hh⟩ := omitted_of_not_dekking hD
  obtain ⟨k, a, len, hlen, hns⟩ := hS
  exact hns (singleAvg_sum_finite hh k a len hlen)

/-- Lower bounds pass to averages over `[j, 2j+1)`. -/
lemma avg_window_ge {f : ℕ → ℚ} {c : ℝ} (h : ∀ᶠ g in atTop, c ≤ (f g : ℝ)) :
    ∀ᶠ j in atTop, c ≤ (avgRows f j (j + 1) : ℝ) := by
  obtain ⟨G, hG⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop G] with j hj
  rw [avgRows_cast, le_div_iff₀ (by positivity)]
  have := card_nsmul_le_sum (Ico j (j + (j + 1))) (fun g => (f g : ℝ)) c fun g hg =>
    hG g (hj.trans (mem_Ico.1 hg).1)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at this
  linarith

lemma avg_window_le {f : ℕ → ℚ} {c : ℝ} (h : ∀ᶠ g in atTop, (f g : ℝ) ≤ c) :
    ∀ᶠ j in atTop, (avgRows f j (j + 1) : ℝ) ≤ c := by
  obtain ⟨G, hG⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop G] with j hj
  rw [avgRows_cast, div_le_iff₀ (by positivity)]
  have := sum_le_card_nsmul (Ico j (j + (j + 1))) (fun g => (f g : ℝ)) c fun g hg =>
    hG g (hj.trans (mem_Ico.1 hg).1)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at this
  linarith

lemma Sgm_mem {g m k : ℕ} (hk : k ≤ g) : 0 ≤ (Sgm g m k : ℝ) ∧ (Sgm g m k : ℝ) ≤ 1 := by
  have := Sgm_eq (m := m) hk
  have := Rgm_nonneg (m := m) hk; have := Rgm_le_one (m := m) hk
  have := Qgm_nonneg g m k; have := Qgm_le_one g m k
  constructor <;> linarith

/-- The averaged test contains the plain one. -/
theorem singleAgeAvg_of (hS : SingleAgeScore) : SingleAgeScoreAvg := by
  obtain ⟨k, hns⟩ := hS
  refine ⟨k, fun j => j, fun j => j + 1, tendsto_add_atTop_nat 1, fun hs => hns ?_⟩
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hs
  refine div_le_div_of_nonneg_right (max_le_max le_rfl (sub_le_sub_right ?_ _)) (by positivity)
  have hb : IsBoundedUnder (· ≥ ·) atTop fun g => (Sgm g (m + 1) k : ℝ) :=
    isBoundedUnder_of_eventually_ge (a := 0)
      ((eventually_ge_atTop k).mono fun _ hg => (Sgm_mem hg).1)
  have hu := avg_window_le (f := fun g => Sgm g (m + 1) k) (c := 1)
    ((eventually_ge_atTop k).mono fun _ hg => (Sgm_mem hg).2)
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', h1, h2⟩ := exists_between hc
  refine h1.trans_le (le_liminf_of_le
    (IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of_eventually_le hu)) ?_)
  exact avg_window_ge ((eventually_lt_of_lt_liminf h2 hb).mono fun _ h => h.le)

/-- **Theorem A: `SingleAgeScore → Dekking`**, no hypothesis left. -/
theorem dekking_of_singleAge (hS : SingleAgeScore) : Dekking :=
  dekking_of_singleAgeAvg (singleAgeAvg_of hS)

end Kol.Dek
