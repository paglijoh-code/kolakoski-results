import KolakoskiCore.BlockDiscK
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Published note `density/block-discrepancy`: Theorem A

The sum of `|D(I)|` over a cutting is a variation sum of `h`, so Mathlib's `eVariationOn` does the
common subdivision of §5.

* `cells`: (22) summed over the consecutive cells of a finite set.
* `Phi_step`: one packet `(J^{24} N, N]`: the cuts inside it pull back to one finite subset of
  `[J N, N]`.
* `J_drop`: `|(J N, N]| ≤ (1 − q + ε) N + O(1)`, from the density bound (D).
* `Phi_bound`: the summation over `K` packets, for every finite set of cuts.
* `theoremA`: **Theorem A**, with the density-bound search (`DB.ThmA`, both signs) as hypothesis.
-/

namespace Kol
namespace BDK

open List Filter Topology
open scoped ENNReal

/-! ### Real sums inside `ℝ≥0∞` -/

lemma edist_h (a b : ℕ) : edist (h a) (h b) = ENNReal.ofReal |h a - h b| := by
  rw [edist_dist, Real.dist_eq]

lemma kap_pos : 0 < kap := by
  have h1 : (0 : ℝ) < BD.bnd := by rw [BD.bnd]; norm_num
  have h2 : 0 < 1 - (BD.rt : ℝ) ^ 24 := by rw [BD.rt_cast]; norm_num
  have h3 : 0 < 1 - (BD.qq : ℝ) := by rw [BD.qq]; norm_num
  unfold kap; positivity

/-- The variation of `h` over cuts in `[0, N]` is at most `N`. -/
lemma var_le {s : Set ℕ} {N : ℕ} (hs : ∀ x ∈ s, x ≤ N) : eVariationOn h s ≤ ENNReal.ofReal N := by
  refine iSup_le fun ⟨n, u, hu, us⟩ => ?_
  have t : ∀ i, edist (h (u (i + 1))) (h (u i)) ≤ ENNReal.ofReal ((u (i + 1) : ℝ) - u i) :=
    fun i => by rw [edist_h]; exact ENNReal.ofReal_le_ofReal (h_lip (hu (Nat.le_succ i)))
  refine (Finset.sum_le_sum fun i _ => t i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
    sub_nonneg.2 (Nat.cast_le.2 (hu (Nat.le_succ i))), Finset.sum_range_sub (fun i => (u i : ℝ))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (u n : ℝ) ≤ N := by exact_mod_cast hs _ (us n)
  have h2 : (0 : ℝ) ≤ u 0 := Nat.cast_nonneg _
  linarith

/-! ### (22) summed over cells -/

lemma cells {C : ℝ} (hC : 0 < C)
    (H : ∀ u v : ℕ, u ≤ v → ∑ j ∈ Finset.range 24, |D u v j| ≤ kap * (L u v 0 + C)) (T : Finset ℕ) :
    ∀ m M : ℕ, (∀ x ∈ T, m ≤ x) → (∀ x ∈ T, x ≤ M) → m ≤ M →
      ∑ j ∈ Finset.range 24, eVariationOn (h ∘ J^[j]) (T : Set ℕ) ≤
        ENNReal.ofReal (kap * ((M : ℝ) - m + C * T.card)) := by
  induction T using Finset.induction_on_max with
  | empty => intro m M _ _ _; simp
  | insert a T hlt ih =>
    intro m M hm hM hmM
    have hk := kap_pos
    have ham := hm a (Finset.mem_insert_self _ _)
    have haM := hM a (Finset.mem_insert_self _ _)
    have ham' : (m : ℝ) ≤ a := by exact_mod_cast ham
    have haM' : (a : ℝ) ≤ M := by exact_mod_cast haM
    have hcard : ((insert a T).card : ℝ) = T.card + 1 := by
      rw [Finset.card_insert_of_notMem fun h => lt_irrefl _ (hlt a h)]; push_cast; rfl
    rcases T.eq_empty_or_nonempty with rfl | hT
    · have : ∀ j, eVariationOn (h ∘ J^[j]) ((insert a ∅ : Finset ℕ) : Set ℕ) = 0 := fun j =>
        eVariationOn.subsingleton _ (by simp)
      simp [this]
    · set M' := T.max' hT with hM'
      have hMT : M' ∈ T := T.max'_mem hT
      have hMa : M' ≤ a := (hlt _ hMT).le
      have hmM' : m ≤ M' := hm _ (Finset.mem_insert_of_mem hMT)
      have ih' := ih m M' (fun x hx => hm x (Finset.mem_insert_of_mem hx))
        (fun x hx => T.le_max' x hx) hmM'
      have hsplit : ((insert a T : Finset ℕ) : Set ℕ) = (T : Set ℕ) ∪ {M', a} := by
        ext x; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.mem_union,
          Set.mem_singleton_iff]
        constructor
        · rintro (h | h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
        · rintro (h | h | h)
          · exact Or.inr h
          · exact Or.inr (h ▸ hMT)
          · exact Or.inl h
      have hj : ∀ j, eVariationOn (h ∘ J^[j]) ((insert a T : Finset ℕ) : Set ℕ) =
          eVariationOn (h ∘ J^[j]) (T : Set ℕ) + ENNReal.ofReal |D M' a j| := by
        intro j
        rw [hsplit, eVariationOn.union (x := M') _ ⟨hMT, fun x hx => T.le_max' x hx⟩
          ⟨by simp, by rintro x (rfl | rfl) <;> [exact le_rfl; exact hMa]⟩, eVariationOn.pair,
          Function.comp, Function.comp, edist_h, D, abs_sub_comm]
      rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib,
        ← ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
      have hMm : (m : ℝ) ≤ M' := by exact_mod_cast hmM'
      refine (add_le_add ih' (ENNReal.ofReal_le_ofReal (H M' a hMa))).trans ?_
      rw [← ENNReal.ofReal_add (by have := sub_nonneg.2 hMm; positivity)
        (mul_nonneg hk.le (add_nonneg (L_nonneg hMa 0) hC.le)), hcard]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      simp only [L, Function.iterate_zero, id]
      linarith

/-! ### Packets -/

open scoped Classical in
/-- The cut set `S`, cut off at `N`. -/
noncomputable def cut (S : Finset ℕ) (N : ℕ) : Finset ℕ := insert N (S.filter (· ≤ N))

/-- The variation over the cuts up to `N`. -/
noncomputable def Phi (S : Finset ℕ) (N : ℕ) : ℝ≥0∞ := eVariationOn h (cut S N : Set ℕ)

open scoped Classical in
/-- All cuts of a packet, pulled back to its first cell. -/
noncomputable def pull (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  insert (J N) (insert N ((Finset.range 24).biUnion fun j =>
    (S.filter fun s => J^[j + 1] N < s ∧ s ≤ J^[j] N).image P^[j]))

lemma card_pull (S : Finset ℕ) (N : ℕ) : (pull S N).card ≤ 24 * S.card + 2 := by
  classical
  have h1 : ((Finset.range 24).biUnion fun j =>
      (S.filter fun s => J^[j + 1] N < s ∧ s ≤ J^[j] N).image P^[j]).card ≤ 24 * S.card := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => S.card) fun j _ =>
      Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by simp))
  unfold pull
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_insert_le N ((Finset.range 24).biUnion fun j =>
      (S.filter fun s => J^[j + 1] N < s ∧ s ≤ J^[j] N).image P^[j])
  omega

lemma pull_mem {S : Finset ℕ} {N x : ℕ} (hx : x ∈ pull S N) : J N ≤ x ∧ x ≤ N := by
  classical
  simp only [pull, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hx
  rcases hx with rfl | rfl | ⟨j, _, s, ⟨_, h1, h2⟩, rfl⟩
  · exact ⟨le_rfl, J_le N⟩
  · exact ⟨J_le _, le_rfl⟩
  · refine ⟨?_, (P_iter_mono j h2).trans (PJ j N).1⟩
    by_contra hc; push Not at hc
    have := Ji_mono j hc.le
    rw [Ji_P, ← Function.iterate_succ_apply] at this
    exact absurd h1 (not_lt.2 this)

lemma Phi_one (S : Finset ℕ) (N : ℕ) {j : ℕ} (hj : j < 24) :
    Phi S (J^[j] N) ≤ Phi S (J^[j + 1] N) + eVariationOn (h ∘ J^[j]) (pull S N : Set ℕ) := by
  classical
  have hle : J^[j + 1] N ≤ J^[j] N := by
    rw [Function.iterate_succ_apply']; exact J_le _
  rw [eVariationOn.comp_eq_of_monotoneOn h J^[j] ((Ji_mono j).monotoneOn _)]
  set T' : Set ℕ := {x | x = J^[j + 1] N ∨ x = J^[j] N ∨
    (x ∈ S ∧ J^[j + 1] N < x ∧ x ≤ J^[j] N)} with hT'
  have hsub : T' ⊆ J^[j] '' (pull S N : Set ℕ) := by
    rintro x (rfl | rfl | ⟨h1, h2, h3⟩)
    · exact ⟨J N, by simp [pull], by rw [← Function.iterate_succ_apply]⟩
    · exact ⟨N, by simp [pull], rfl⟩
    · refine ⟨P^[j] x, ?_, Ji_P j x⟩
      simp only [pull, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact Or.inr (Or.inr ⟨j, hj, x, ⟨h1, h2, h3⟩, rfl⟩)
  refine le_trans ?_ (add_le_add le_rfl (eVariationOn.mono h hsub))
  rw [Phi, Phi, ← eVariationOn.union (x := J^[j + 1] N) h]
  · refine eVariationOn.mono h ?_
    intro x hx
    simp only [cut, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases le_or_gt x (J^[j + 1] N) with h3 | h3
      · left; simp only [cut, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_filter]; exact Or.inr ⟨h1, h3⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h3, h2⟩))
  · refine ⟨by simp [cut], fun x hx => ?_⟩
    simp only [cut, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨_, h2⟩
    · exact le_rfl
    · exact h2
  · refine ⟨Or.inl rfl, ?_⟩
    rintro x (rfl | rfl | ⟨_, h2, _⟩)
    · exact le_rfl
    · exact hle
    · exact h2.le

/-- One packet of 24 rows. -/
lemma Phi_step {C : ℝ} (hC : 0 < C)
    (H : ∀ u v : ℕ, u ≤ v → ∑ j ∈ Finset.range 24, |D u v j| ≤ kap * (L u v 0 + C))
    (S : Finset ℕ) (N : ℕ) :
    Phi S N ≤ Phi S (J^[24] N) +
      ENNReal.ofReal (kap * ((N : ℝ) - J N + C * (24 * S.card + 2))) := by
  have it : ∀ n ≤ 24, Phi S N ≤ Phi S (J^[n] N) +
      ∑ j ∈ Finset.range n, eVariationOn (h ∘ J^[j]) (pull S N : Set ℕ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      refine (ih (by omega)).trans ((add_le_add (Phi_one S N (by omega)) le_rfl).trans ?_)
      rw [Finset.sum_range_succ, add_assoc, add_comm (eVariationOn _ _)]
  refine (it 24 le_rfl).trans (add_le_add le_rfl ((cells hC H (pull S N) (J N) N
    (fun x hx => (pull_mem hx).1) (fun x hx => (pull_mem hx).2) (J_le N)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ kap_pos.le))))
  have : ((pull S N).card : ℝ) ≤ 24 * S.card + 2 := by exact_mod_cast card_pull S N
  have := mul_le_mul_of_nonneg_left this hC.le
  linarith

/-! ### The length of the first cell -/

/-- `|(J N, N]| ≤ (1 − q + 10⁻⁶) N + O(1)`. -/
lemma J_drop {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (_ : DB.ThmA (-1) B₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, (N : ℝ) - J N ≤ (1 - (BD.qq : ℝ) + 1 / 1000000) * N + C := by
  have hB1 : (0 : ℝ) ≤ B₁ := by exact_mod_cast DB.ThmA_nonneg h₁
  have t1 := DB.thmB (Or.inl rfl) h₁
  have ev := DB.eventually_log_le 2000000 ((B₁ : ℝ) + 1000000 * 2 ^ 29) (by positivity)
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  have hh : ∀ n : ℕ, h n ≤ (1 / 20000 + 1 / 1000000) * n + n₀ := by
    intro n
    rcases le_or_gt n₀ n with hn | hn
    · have a := hn₀ n hn
      have b := t1 n
      have b' : (1000000 * d (pre n) - 50 * n : ℝ) ≤
          2000000 + (B₁ + 1000000 * 2 ^ 29) * (Nat.log 2 n : ℝ) := by
        have := (Int.cast_le (R := ℝ)).2 b
        rw [DB.F] at this; push_cast at this; linarith
      have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
      rw [h]; linarith
    · have a := h_lip (Nat.zero_le n)
      rw [h_zero, sub_zero] at a
      have a' := (le_abs_self _).trans a
      have : (n : ℝ) ≤ n₀ := by exact_mod_cast hn.le
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      push_cast at a'
      nlinarith
  refine ⟨n₀ + 2, by positivity, fun N => ?_⟩
  have a := hh (J N)
  have b := P_h (J N)
  have c : (N : ℝ) ≤ P (J N) + 1 := by
    have h2 := (J_spec N).2
    have h3 := P_step (J N)
    exact_mod_cast (show N ≤ P (J N) + 1 by omega)
  have hq : (BD.qq : ℝ) = 40000 / 60001 := by rw [BD.qq]; norm_num
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hj : (J N : ℝ) ≤ N := by exact_mod_cast J_le N
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  rw [hq]
  linarith

/-! ### Summation -/

/-- `λ = κ (1 − q + 10⁻⁶)/(1 − r̃²⁴)`. -/
noncomputable def lam : ℝ := kap * (1 - (BD.qq : ℝ) + 1 / 1000000) / (1 - (BD.rt : ℝ) ^ 24)

lemma lam_le : 0 < lam ∧ lam ≤ 84808 / 1000000000 := by
  have hq : (BD.qq : ℝ) = 40000 / 60001 := by rw [BD.qq]; norm_num
  have h2 : 0 < 1 - (BD.rt : ℝ) ^ 24 := by rw [BD.rt_cast]; norm_num
  have e : lam = (BD.bnd : ℝ) / 1000000 * (1 - (BD.qq : ℝ) + 1 / 1000000) / (1 - (BD.qq : ℝ)) := by
    have h3 : (1 - (BD.qq : ℝ)) ≠ 0 := by rw [hq]; norm_num
    rw [lam, kap]; field_simp
  rw [e, hq, BD.bnd]; constructor <;> norm_num

set_option maxHeartbeats 1000000 in
/-- **Summation over `K` packets**, for every finite set of cuts. -/
theorem Phi_bound {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (N : ℕ),
      Phi S N ≤ ENNReal.ofReal (lam * N + ((BD.rt : ℝ) ^ 24) ^ K * N + C * (S.card + 1)) := by
  obtain ⟨C0, hC0, H0⟩ := cell_K h₁ h₂
  obtain ⟨C1, hC1, H1⟩ := J_drop h₁ h₂
  obtain ⟨C4, hC4, H4⟩ := L_geo h₁ h₂
  have hk := kap_pos
  have hl := lam_le.1
  set ρ : ℝ := (BD.rt : ℝ) ^ 24 with hρ
  have hρ0 : 0 < ρ := pow_pos rt_pos _
  have hρ1 : ρ < 1 := by rw [hρ, BD.rt_cast]; norm_num
  have hlam : lam * ρ + kap * (1 - (BD.qq : ℝ) + 1 / 1000000) = lam := by
    have : (1 - ρ) ≠ 0 := by linarith
    have e : lam * (1 - ρ) = kap * (1 - (BD.qq : ℝ) + 1 / 1000000) := by
      rw [lam, ← hρ]; field_simp
    linarith
  induction K with
  | zero =>
    refine ⟨0, le_rfl, fun S N => (var_le (N := N) fun x hx => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    · simp only [cut, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter] at hx
      rcases hx with rfl | ⟨_, h2⟩
      · exact le_rfl
      · exact h2
    · have : 0 ≤ lam * N := by positivity
      simp; linarith
  | succ K ih =>
    obtain ⟨C, hC, H⟩ := ih
    refine ⟨C + (lam + 1) * C4 + kap * C1 + 24 * (kap * C0), by positivity, fun S N => ?_⟩
    refine (Phi_step hC0 H0 S N).trans ((add_le_add (H S _) le_rfl).trans ?_)
    have hJN : (J N : ℝ) ≤ N := by exact_mod_cast J_le N
    rw [← ENNReal.ofReal_add (by positivity)
      (mul_nonneg hk.le (add_nonneg (sub_nonneg.2 hJN) (by positivity)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have a0 : ∀ n, (J^[n] N : ℝ) ≤ (BD.rt : ℝ) ^ n * N + C4 := by
      intro n
      have := H4 0 N (Nat.zero_le N) n
      rw [L, L, Ji_zero, Ji_zero, Nat.cast_zero, sub_zero, sub_zero] at this
      exact this
    have a : (J^[24] N : ℝ) ≤ ρ * N + C4 := a0 24
    generalize (J^[24] N : ℝ) = n24 at *
    have b := mul_le_mul_of_nonneg_left (H1 N) hk.le
    have a1 := mul_le_mul_of_nonneg_left a hl.le
    have hp : 0 < ρ ^ K := pow_pos hρ0 _
    have hp1 : ρ ^ K ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have a2 := mul_le_mul_of_nonneg_left a hp.le
    have a3 := mul_le_mul_of_nonneg_right hp1 hC4
    have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have e1 : lam * N = lam * ρ * N + kap * (1 - (BD.qq : ℝ) + 1 / 1000000) * N := by
      rw [← add_mul, hlam]
    have z1 : 0 ≤ ((lam + 1) * C4 + kap * C1) * S.card := by positivity
    have z2 : 0 ≤ kap * C0 := by positivity
    rw [pow_succ]
    linarith

/-! ### Theorem A -/

/-- `Σ_I |D(I)|` over the blocks `(c i, c (i+1)]`, `i < m`. -/
noncomputable def total (c : ℕ → ℕ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, |((d (seg (c i) (c (i + 1))) : ℤ) : ℝ)|

lemma total_nonneg (c : ℕ → ℕ) (m : ℕ) : 0 ≤ total c m := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma total_le_Phi {c : ℕ → ℕ} (hc : Monotone c) (m : ℕ) :
    ENNReal.ofReal (total c m) ≤ Phi ((Finset.range (m + 1)).image c) (c m) := by
  rw [total, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  have : ∀ i ∈ Finset.range m, ENNReal.ofReal |((d (seg (c i) (c (i + 1))) : ℤ) : ℝ)| =
      edist (h (c (i + 1))) (h (c i)) := fun i _ => by
    rw [d_seg_h (hc (Nat.le_succ i)), edist_h]
  rw [Finset.sum_congr rfl this]
  refine eVariationOn.sum_le_of_monotoneOn_Iic (hc.monotoneOn _) fun i hi => ?_
  simp only [cut, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_image, Finset.mem_range]
  exact Or.inr ⟨⟨i, by omega, rfl⟩, hc hi⟩

/-- **Theorem A, eventual form.** For partitions of `(0, N]` into `m N = o(N)` blocks (the block
boundaries are `0 = c N 0 ≤ c N 1 ≤ … ≤ c N (m N) = N`), eventually
`Σ_I |D(I)| ≤ 84.809·10⁻⁶ N`. -/
theorem theoremA_ev {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂)
    (c : ℕ → ℕ → ℕ) (m : ℕ → ℕ) (hc : ∀ N, Monotone (c N)) (hN : ∀ N, c N (m N) = N)
    (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, total (c N) (m N) / N ≤ 84809 / 1000000000 := by
  have hρ1 : (BD.rt : ℝ) ^ 24 < 1 := by rw [BD.rt_cast]; norm_num
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 10 ^ 10 by norm_num) hρ1
  obtain ⟨C, hC, H⟩ := Phi_bound h₁ h₂ K
  have e1 : Tendsto (fun N : ℕ => C * ((m N : ℝ) / N + 2 / N)) atTop (𝓝 0) := by
    simpa using (hm.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))).const_mul C
  filter_upwards [e1.eventually_lt_const (show (0 : ℝ) < 1 / 10 ^ 10 by norm_num),
    eventually_gt_atTop 0] with N hN1 hN0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have a := (total_le_Phi (hc N) (m N)).trans (H _ _)
  rw [hN] at a
  have hl := lam_le
  have hr := rt_pos
  rw [ENNReal.ofReal_le_ofReal_iff (by have := hl.1; positivity)] at a
  have cd : (((Finset.range (m N + 1)).image (c N)).card : ℝ) ≤ m N + 1 := by
    have : ((Finset.range (m N + 1)).image (c N)).card ≤ m N + 1 := by
      simpa using Finset.card_image_le (s := Finset.range (m N + 1)) (f := c N)
    exact_mod_cast this
  have cd' := mul_le_mul_of_nonneg_left cd hC
  have hN2 : C * (m N + 2) ≤ 1 / 10 ^ 10 * N := by
    rw [← add_div, mul_div_assoc', div_lt_iff₀ hNpos] at hN1; exact hN1.le
  have b1 := mul_le_mul_of_nonneg_right hl.2 hNpos.le
  have b2 := mul_le_mul_of_nonneg_right hK.le hNpos.le
  rw [div_le_iff₀ hNpos]
  linarith

/-- **Theorem A.** If `(0, N]` is cut into `m N = o(N)` consecutive blocks `I`, in any way, then
`limsup_N (1/N) Σ_I |D(I)| ≤ 84.81·10⁻⁶`. The hypotheses are the two density-bound searches. -/
theorem theoremA {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂)
    (c : ℕ → ℕ → ℕ) (m : ℕ → ℕ) (hc : ∀ N, Monotone (c N)) (hN : ∀ N, c N (m N) = N)
    (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0)) :
    limsup (fun N : ℕ => total (c N) (m N) / N) atTop ≤ 84.81 / 10 ^ 6 := by
  refine limsup_le_of_le ?_ ((theoremA_ev h₁ h₂ c m hc hN hm).mono fun N h => h.trans (by norm_num))
  exact isCoboundedUnder_le_of_le atTop (x := 0) fun N =>
    div_nonneg (total_nonneg _ _) (Nat.cast_nonneg _)

/-- **Lemma 3.** `|D(I)| ≤ 150·10⁻⁶ |I| + O(1)` for every interval `I = (u, v]`. -/
theorem lemma3 {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ C : ℝ, ∀ u v : ℕ, u ≤ v →
      |((d (seg u v) : ℤ) : ℝ)| ≤ 150 / 10 ^ 6 * ((v : ℝ) - u) + C := by
  obtain ⟨C, _, H⟩ := lemma3_K h₁ h₂
  refine ⟨C, fun u v huv => ?_⟩
  have := H u v huv 0
  simp only [D, L, Function.iterate_zero, id] at this
  rw [d_seg_h huv]; linarith

end BDK
end Kol
