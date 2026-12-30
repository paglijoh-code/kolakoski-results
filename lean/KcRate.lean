/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KcFull

/-!
# Theorem 11: positive switch rates

`results/measures/keane-criteria`, Theorem 11. The least switch rate of an age is positive for
arbitrarily large ages iff every row limit has full smooth support (`theorem11`).
-/

namespace Kol
namespace Kc

open Finset Filter Topology MeasureTheory Kol.Keane
open Kol.FG
open Kol.TZ (tl th)
open Kol.FL (kp_good Kp)
open Kol.TT (zsh MX Xs wd Dz Bs Palm Palm_apply)
open Kol.OM (cpl)

variable {μ : Measure (ℤ → Bool)}

/-- `c_t`: the number of copies of the masked type `t` in row `s`. -/
def ct (s n : ℕ) (t : List Bool) : ℕ := #{x ∈ row s | keyK n x = t}

lemma row_ne (s : ℕ) : (row s).Nonempty := Finset.card_pos.1 (by rw [FG.card_row]; exact N_pos s)

/-- The least switch rate `min_t s_t/c_t` over the types that occur among the cuts of row `s`. -/
noncomputable def rate (s n : ℕ) : ℝ :=
  ((row s).image (keyK n)).inf' ((row_ne s).image _) fun t => (sw s n t : ℝ) / ct s n t

/-- `m*_d = liminf_r m_{r,d}`; the masked type of age `d` is `keyK (d-1)`. -/
noncomputable def mstar (d : ℕ) : ℝ := liminf (fun r => rate (r - d) (d - 1)) atTop

/-! ### Switches and copies -/

lemma edges_sub (s n : ℕ) : edges s n ⊆ redges s n := fun e he => by
  have h := mem_edges.1 he
  exact mem_redges.2 ⟨h.1, h.2.1, h.2.2.1⟩

lemma sw_le_ct (s n : ℕ) (t : List Bool) : sw s n t ≤ ct s n t := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun e he => ?_) fun e he e' he' h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mem_edges.1 h1).1, h2⟩)
  · exact rnext_unique (edges_sub s n (Finset.mem_filter.1 he).1)
      (edges_sub s n (Finset.mem_filter.1 he').1) h

/-- Every switch uses a copy of each lift. -/
lemma sw_le_lift (s n : ℕ) (t : List Bool) (b : Bool) :
    sw s n t ≤ 2 * #{x ∈ row s | keyK (n + 1) x = t ++ [b]} := by
  classical
  set A := {x ∈ row s | keyK (n + 1) x = t ++ [b]}
  have h1 : #{e ∈ (edges s n).filter (fun e => keyK n e.1 = t) | hb n e.1 = b} ≤ #A := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun e he => ?_) fun e he e' he' h => ?_
    · obtain ⟨h0, h2⟩ := Finset.mem_filter.1 he
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h0
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mem_edges.1 h3).1, by rw [keyK_snoc, h4, h2]⟩)
    · exact rnext_unique (edges_sub s n (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1)
        (edges_sub s n (Finset.mem_filter.1 (Finset.mem_filter.1 he').1).1) h
  have h2 : #{e ∈ (edges s n).filter (fun e => keyK n e.1 = t) | ¬ hb n e.1 = b} ≤ #A := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun e he => ?_) fun e he e' he' h => ?_
    · obtain ⟨h0, h2⟩ := Finset.mem_filter.1 he
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h0
      have h5 := mem_edges.1 h3
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h5.2.1, ?_⟩)
      have h6 := h5.2.2.2
      rw [keyK_snoc, h5.2.2.1.2.1, h4]
      congr 2
      revert h2 h6; cases hb n e.1 <;> cases hb n e.2 <;> cases b <;> simp
    · exact rprev_unique (edges_sub s n (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1)
        (edges_sub s n (Finset.mem_filter.1 (Finset.mem_filter.1 he').1).1) h
  have := Finset.card_filter_add_card_filter_not (s := (edges s n).filter fun e => keyK n e.1 = t)
    (fun e => hb n e.1 = b)
  rw [sw, ← this]; omega

/-- Between two copies of a type with opposite hidden phases there is a switch. -/
lemma exists_switch (s n : ℕ) (t : List Bool) (y : ℕ) (hy : y ∈ row s) (ky : keyK n y = t) :
    ∀ m x, y - x ≤ m → x ∈ row s → x < y → keyK n x = t → hb n x ≠ hb n y →
      ∃ e ∈ (edges s n).filter (fun e => keyK n e.1 = t), x ≤ e.1 ∧ e.1 < y := by
  classical
  intro m
  induction m with
  | zero => intro x h1 _ h2; omega
  | succ m ih =>
    intro x hm hx hxy kx hne
    have hex : ∃ z, x < z ∧ z ∈ row s ∧ keyK n z = t := ⟨y, hxy, hy, ky⟩
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    set z := Nat.find hex
    have hzy : z ≤ y := Nat.find_min' hex ⟨hxy, hy, ky⟩
    have hn : IsNext s n x z := ⟨h1, h3.trans kx.symm, fun w hw a b c =>
      Nat.find_min hex b ⟨a, hw, c.trans kx⟩⟩
    by_cases hz : hb n x = hb n z
    · have hzy' : z ≠ y := fun e => hne (by rw [hz, e])
      obtain ⟨e, he, a, b⟩ := ih z (by omega) h2 (by omega) h3 (hz ▸ hne)
      exact ⟨e, he, by omega, b⟩
    · exact ⟨(x, z), Finset.mem_filter.2 ⟨mem_edges.2 ⟨hx, h2, hn, hz⟩, kx⟩, le_rfl, by
        change x < y; exact hxy⟩

lemma exists_switch' (s n : ℕ) (t : List Bool) {x y : ℕ} (hx : x ∈ row s) (hy : y ∈ row s)
    (kx : keyK n x = t) (ky : keyK n y = t) (h : hb n x ≠ hb n y) :
    ∃ e ∈ (edges s n).filter (fun e => keyK n e.1 = t), min x y ≤ e.1 ∧ e.1 < max x y := by
  rcases lt_trichotomy x y with g | g | g
  · obtain ⟨e, he, a, b⟩ := exists_switch s n t y hy ky _ x le_rfl hx g kx h
    exact ⟨e, he, by omega, by omega⟩
  · exact absurd (by rw [g]) h
  · obtain ⟨e, he, a, b⟩ := exists_switch s n t x hx kx _ y le_rfl hy g ky h.symm
    exact ⟨e, he, by omega, by omega⟩

/-! ### Switches near a site -/

/-- Both lifts of `t` are seen at distance at most `D` from the origin. -/
def Two (n : ℕ) (t : List Bool) (D : ℕ) : Set (ℤ → Bool) :=
  {x | ∀ b : Bool, ∃ i ∈ Finset.Icc (-(D : ℤ)) D, kz (n + 1) (zsh i x) = t ++ [b]}

lemma continuous_zsh (i : ℤ) : Continuous (zsh i) := continuous_pi fun _ => continuous_apply _

lemma isClopen_Two (n : ℕ) (t : List Bool) (D : ℕ) : IsClopen (Two n t D) := by
  have : Two n t D = ⋂ b : Bool, ⋃ i ∈ Finset.Icc (-(D : ℤ)) D,
      zsh i ⁻¹' {x | kz (n + 1) x = t ++ [b]} := by
    ext x; simp only [Two, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage,
      exists_prop]
  rw [this]
  exact isClopen_iInter_of_finite fun b => Set.Finite.isClopen_biUnion (Finset.finite_toSet _)
    fun i _ => (isClopen_kz _ _).preimage (continuous_zsh i)

lemma TL_nat (d a : ℕ) : P^[d] (a + 1) = P^[d] a + TL d a := by have := TL_cast d a; omega

lemma count_two (n q D : ℕ) (t : List Bool) [DecidablePred fun s : ℕ => zsh s Kz ∈ Two n t D] :
    #{s ∈ row (q + (n + 1)) | zsh ((s : ℕ) : ℤ) Kz ∈ Two n t D} ≤
      sw q n t * (2 * D + lw t) + 2 * D := by
  classical
  set r := q + (n + 1) with hr
  have hsub : {s ∈ row r | zsh ((s : ℕ) : ℤ) Kz ∈ Two n t D} ⊆
      (((edges q n).filter fun e => keyK n e.1 = t).biUnion fun e =>
        Finset.Ico (P^[n + 1] e.1 - D) (P^[n + 1] e.1 - D + (2 * D + lw t))) ∪
        (Finset.Ico (Kol.u r) (Kol.u r + D) ∪ Finset.Ico (Kol.u (r + 1) - D) (Kol.u (r + 1) - D + D)) := by
    intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    rw [row, Finset.mem_Ico] at h1
    by_cases hb1 : s < Kol.u r + D
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_Ico.2 ⟨h1.1, hb1⟩))
    by_cases hb2 : Kol.u (r + 1) ≤ s + D
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
    refine Finset.mem_union_left _ ?_
    have get : ∀ b, ∃ a ∈ row q, keyK (n + 1) a = t ++ [b] ∧ P^[n + 1] a ≤ s + D ∧
        s < P^[n + 1] (a + 1) + D := fun b => by
      obtain ⟨i, hi, hk⟩ := h2 b
      rw [Finset.mem_Icc] at hi
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = i + s := ⟨(i + s).toNat, by omega⟩
      rw [TT.zsh_zsh, ← hm] at hk
      have p1 := parent_spec (n + 1) m
      have p2 := lt_parent_succ (n + 1) m
      refine ⟨parent (n + 1) m, parent_mem_row (k := n + 1) ?_, ?_, by omega, by omega⟩
      · rw [← hr, row, Finset.mem_Ico]; omega
      · rw [← hk]; exact (kz_Kz (n + 1) ⟨p1, p2⟩).1.symm
    obtain ⟨a, ha, ka, a1, a2⟩ := get false
    obtain ⟨b, hb', kb, b1, b2⟩ := get true
    rw [keyK_snoc] at ka kb
    obtain ⟨ka, ka'⟩ := List.append_inj' ka rfl
    obtain ⟨kb, kb'⟩ := List.append_inj' kb rfl
    obtain ⟨e, he, e1, e2⟩ := exists_switch' q n t ha hb' ka kb
      (by rw [List.singleton_inj.1 ka', List.singleton_inj.1 kb']; decide)
    refine Finset.mem_biUnion.2 ⟨e, he, ?_⟩
    have g1 : P^[n + 1] e.1 ≤ s + D := by
      rcases le_total a b with g | g
      · exact (P_iter_mono (n + 1) (show e.1 ≤ b by omega)).trans b1
      · exact (P_iter_mono (n + 1) (show e.1 ≤ a by omega)).trans a1
    have g2 : s < P^[n + 1] (e.1 + 1) + D := by
      rcases le_total a b with g | g
      · have := P_iter_mono (n + 1) (show a + 1 ≤ e.1 + 1 by omega); omega
      · have := P_iter_mono (n + 1) (show b + 1 ≤ e.1 + 1 by omega); omega
    rw [TL_nat, TL_succ, (Finset.mem_filter.1 he).2] at g2
    rw [Finset.mem_Ico]; omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => ?_)
    ((Finset.card_union_le _ _).trans ?_)
  · rw [Nat.card_Ico]; omega
  · rw [Nat.card_Ico, Nat.card_Ico]; omega

/-- A clopen set of positive mass under every row limit has positive lower density in the rows. -/
lemma rows_pos {S : Set (ℤ → Bool)} (hS : IsClopen S) (h : ∀ μ ∈ LL, 0 < μ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in atTop, δ ≤ (rho r).real S := by
  by_contra hc
  push Not at hc
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently
    (P := fun m r => (rho r).real S < 1 / ((m : ℝ) + 1)) fun m => hc _ (by positivity)
  set U : Ultrafilter ℕ := (Ultrafilter.of atTop).map φ
  have hU : (U : Filter ℕ) ≤ atTop :=
    (Filter.map_mono (Ultrafilter.of_le _)).trans hφ.tendsto_atTop
  obtain ⟨ν, hν⟩ := FG.exists_lim U
  have hL := LL_iff.2 ⟨U, hU, hν⟩
  have h2 := BD.tendsto_real hν hS
  have h3 : Tendsto (fun r => (rho r).real S) U (𝓝 0) := by
    refine Filter.tendsto_map'_iff.2 ?_
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => (h1 m).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have h4 : (ν : Measure (ℤ → Bool)).real S = 0 := tendsto_nhds_unique h2 h3
  exact (ENNReal.toReal_pos (h _ hL).ne' (measure_ne_top _ _)).ne' h4

/-- **(ii) ⟹ (iv), for every type**: with full support the switches of a type have positive
density in the rows. -/
theorem sw_pos (h : ∀ μ ∈ LL, Full μ) {n : ℕ} {t : List Bool} (ht : t ∈ KS n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in atTop, δ * N (q + (n + 1)) ≤ sw q n t := by
  classical
  obtain ⟨μ, hμ⟩ := LL_nonempty
  have hM := LL_subset_MX hμ
  have hk : ∀ b : Bool, ∃ s : ℕ, kz (n + 1) (zsh s Kz) = t ++ [b] := fun b =>
    occurs hμ (isClopen_kz _ _) ((full_iff_keys hM).1 (h μ hμ) (n + 1) (t ++ [b])
      (mem_KS.2 (by simp [mem_KS.1 ht])))
  choose s hs using hk
  set D := (s true + s false) with hD
  have hx : zsh (s false : ℤ) Kz ∈ Two n t D := fun b => by
    refine ⟨(s b : ℤ) - s false, Finset.mem_Icc.2 ?_, ?_⟩
    · cases b <;> constructor <;> push_cast [hD] <;> omega
    · rw [TT.zsh_zsh, sub_add_cancel]; exact hs b
  obtain ⟨δ, hδ, h1⟩ := rows_pos (isClopen_Two n t D) fun ν hν =>
    open_ne (LL_subset_MX hν) (h ν hν) (isClopen_Two n t D).isOpen
      (TT.zsh_mem_Xs Kz_mem_Xs _) hx
  set C : ℝ := 2 * D + lw t + 1
  have hC : 0 < C := by positivity
  refine ⟨δ / (2 * C), by positivity, ?_⟩
  have h2 : ∀ᶠ r in atTop, 4 * (D : ℝ) / δ ≤ N r :=
    (tendsto_natCast_atTop_atTop.comp tendsto_N).eventually_ge_atTop _
  filter_upwards [(tendsto_add_atTop_nat (n + 1)).eventually h1,
    (tendsto_add_atTop_nat (n + 1)).eventually h2] with q g1 g2
  have hN := N_pos' (q + (n + 1))
  rw [rho_real _ (isClopen_Two n t D).isOpen.measurableSet, le_div_iff₀ hN] at g1
  rw [div_le_iff₀ hδ] at g2
  have g3 : ((#{s ∈ row (q + (n + 1)) | zsh ((s : ℕ) : ℤ) Kz ∈ Two n t D} : ℕ) : ℝ) ≤
      sw q n t * (2 * D + lw t) + 2 * D := by exact_mod_cast count_two n q D t
  have g4 := g1.trans g3
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ sw q n t := Nat.cast_nonneg _
  have e : (sw q n t : ℝ) * (2 * C) = 2 * (sw q n t * (2 * D + lw t)) + 2 * sw q n t := by
    simp only [C]; ring
  rw [e]; nlinarith

lemma N_up (q k : ℕ) : N q ≤ N (q + k) := by
  rw [← FG.card_row q, ← FG.card_row (q + k)]
  refine Finset.card_le_card_of_injOn (P^[k]) (fun x hx => ?_) fun x _ y _ h => ?_
  · have hx' := Finset.mem_Ico.1 (Finset.mem_coe.1 hx)
    rw [row_eq_Ico]
    exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨P_iter_mono k hx'.1,
      (P_iter_lt k x).trans_le (P_iter_mono k hx'.2)⟩)
  · rcases lt_trichotomy x y with g | g | g
    · have := (P_iter_lt k x).trans_le (P_iter_mono k g); omega
    · exact g
    · have := (P_iter_lt k y).trans_le (P_iter_mono k g); omega

lemma ct_le (q k n : ℕ) (t : List Bool) : ct q n t ≤ N (q + k) :=
  ((Finset.card_filter_le _ _).trans_eq (FG.card_row q)).trans (N_up q k)

lemma rate_nonneg (s n : ℕ) : 0 ≤ rate s n :=
  (Finset.le_inf'_iff _ _).2 fun t _ => by positivity

lemma rate_le (s n : ℕ) {t : List Bool} (h : 0 < ct s n t) : rate s n ≤ (sw s n t : ℝ) / ct s n t := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
  exact Finset.inf'_le (f := fun t => (sw s n t : ℝ) / ct s n t) (Finset.mem_image.2 ⟨x, h1, h2⟩)

lemma rate_le_one (s n : ℕ) : rate s n ≤ 1 := by
  obtain ⟨x, hx⟩ := row_ne s
  have h : 0 < ct s n (keyK n x) := Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  refine (rate_le s n h).trans ?_
  rw [div_le_one (by exact_mod_cast h)]
  exact_mod_cast sw_le_ct s n _

/-- **(ii) ⟹ (iii).** -/
theorem mstar_pos (h : ∀ μ ∈ LL, Full μ) (n : ℕ) : 0 < mstar (n + 1) := by
  classical
  have h1 : ∀ t, ∃ δ : ℝ, 0 < δ ∧ (t ∈ KS n → ∀ᶠ q in atTop, δ * N (q + (n + 1)) ≤ sw q n t) :=
    fun t => by
      by_cases ht : t ∈ KS n
      · obtain ⟨δ, a, b⟩ := sw_pos h ht; exact ⟨δ, a, fun _ => b⟩
      · exact ⟨1, one_pos, fun g => absurd g ht⟩
  choose δ hδ h2 using h1
  have hne : (KS n).Nonempty := ⟨kz n Kz, kz_mem_KS _ _⟩
  set c := (KS n).inf' hne δ
  have hc : 0 < c := (Finset.lt_inf'_iff _).2 fun t _ => hδ t
  have h3 : ∀ᶠ q in atTop, ∀ t ∈ KS n, δ t * N (q + (n + 1)) ≤ sw q n t :=
    (Finset.eventually_all _).2 fun t ht => h2 t ht
  refine hc.trans_le ?_
  refine le_liminf_of_le (isBoundedUnder_of ⟨1, fun r => rate_le_one _ _⟩ :
    IsBoundedUnder (· ≤ ·) atTop fun r => rate (r - (n + 1)) n).isCoboundedUnder_ge ?_
  filter_upwards [(tendsto_sub_atTop_nat (n + 1)).eventually h3] with r hr
  refine (Finset.le_inf'_iff _ _).2 fun t ht => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
  have hK : keyK n x ∈ KS n := mem_KS.2 (length_keyK' n x)
  have hp : 0 < ct (r - (n + 1)) n (keyK n x) :=
    Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  rw [le_div_iff₀ (by exact_mod_cast hp)]
  have g1 : c ≤ δ (keyK n x) := Finset.inf'_le _ hK
  have g2 : ((ct (r - (n + 1)) n (keyK n x) : ℕ) : ℝ) ≤ N (r - (n + 1) + (n + 1)) := by
    exact_mod_cast ct_le _ _ _ _
  refine le_trans ?_ (hr _ hK)
  exact mul_le_mul g1 g2 (Nat.cast_nonneg _) (hδ _).le

/-! ### Rates and laws -/

lemma rho_lift (q n : ℕ) {t : List Bool} (ht : t ≠ []) (b : Bool) :
    (rho (q + (n + 1))).real {x | kz (n + 1) x = t ++ [b]} =
      lw t * #{x ∈ row q | keyK (n + 1) x = t ++ [b]} / N (q + (n + 1)) := by
  classical
  have h := rho_kz (n + 1) q {t ++ [b]}
  simp only [Set.mem_singleton_iff] at h
  rw [h]; congr 1
  have : ∀ a ∈ (row q).filter fun a => keyK (n + 1) a = t ++ [b],
      (Lty (keyK (n + 1) a) : ℝ) = lw t := fun a ha => by
    rw [(Finset.mem_filter.1 ha).2]
    cases b
    · rw [(L_flip ht).1]
    · rw [(L_flip ht).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma ct_split (q n : ℕ) (t : List Bool) (b : Bool) :
    ct q n t = #{x ∈ row q | keyK (n + 1) x = t ++ [b]} +
      #{x ∈ row q | keyK (n + 1) x = t ++ [!b]} := by
  classical
  rw [ct, ← Finset.card_filter_add_card_filter_not (s := (row q).filter fun x => keyK n x = t)
    (fun x => hb n x = b), Finset.filter_filter, Finset.filter_filter]
  have e : ∀ x c, keyK (n + 1) x = t ++ [c] ↔ keyK n x = t ∧ hb n x = c := fun x c => by
    rw [keyK_snoc]
    constructor
    · intro h; obtain ⟨h1, h2⟩ := List.append_inj' h rfl; exact ⟨h1, List.singleton_inj.1 h2⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]
  congr 2
  · exact Finset.filter_congr fun x _ => (e x b).symm
  · refine Finset.filter_congr fun x _ => ?_
    rw [e]; cases hb n x <;> cases b <;> simp

/-- A key inside a tile: if the inner key has mass zero then so does the outer one. -/
lemma outer_null (hμ : μ ∈ MX) {m n : ℕ} (h : m ≤ n) {x : ℤ → Bool} (hx : x ∈ Xs)
    (h0 : μ {y | kz m y = kz m x} = 0) : μ {y | kz n y = kz n x} = 0 := by
  have h1 : μ (⋃ z : ℤ, zsh z ⁻¹' {y | kz m y = kz m x}) = 0 := measure_iUnion_null fun z => by
    rw [(TZ.mp_zsh hμ z).measure_preimage (measurableSet_kz_eq m _).nullMeasurableSet, h0]
  refine measure_mono_null_ae ?_ h1
  filter_upwards [TZ.ae_Xs hμ] with y hy hk
  have hk' : kz n y = kz n x := hk
  have a1 := TZ.tl_nonpos_th_pos n hx
  have a2 := TZ.tl_nonpos_th_pos n hy
  have l2 : th n y - tl n y = th n x - tl n x := by
    rw [ln_int n hy, ln_int n hx, hk']
  have hz : tl n y ≤ tl n y - tl n x ∧ tl n y - tl n x < th n y := by omega
  refine Set.mem_iUnion.2 ⟨tl n y - tl n x, ?_⟩
  exact (Sr.key_down h (TT.zsh_mem_Xs hy _) hx (by rw [kz_zsh n hy hz, hk'])
    (by rw [(TZ.tile_zsh n hy hz).1]; ring)).1

lemma DD_of_Bs {x : ℤ → Bool} (h : x ∈ Bs) : TZ.DD x = Dz x := by
  have h1 : ¬ x (-1) = x 0 := h
  have : TZ.hd x = x := by
    rw [TZ.hd, TZ.st, ite_eq_right h1]; funext z; simp
  rw [TZ.DD, this]

lemma pull_pos {S : Set (ℤ → Bool)} (hS : MeasurableSet S) (h : 0 < Palm μ S) :
    0 < μ (TZ.DD ⁻¹' S) := by
  rw [Palm_apply μ hS] at h
  have h1 : 0 < μ (Bs ∩ Dz ⁻¹' S) := by
    by_contra hc
    rw [show μ (Bs ∩ Dz ⁻¹' S) = 0 by simpa using hc] at h
    simp at h
  refine h1.trans_le (measure_mono fun x hx => ?_)
  change TZ.DD x ∈ S
  rw [DD_of_Bs hx.1]; exact hx.2

/-- **(i) ⟹ (ii).** If some row limit does not have full support, then `m*_d = 0` for every large
age `d`. -/
theorem mstar_zero (h : ¬ ∀ μ ∈ LL, Full μ) : ∃ H, ∀ n ≥ H, mstar (n + 1) ≤ 0 := by
  classical
  have hex : ∃ n, ∃ μ ∈ LL, ∃ y ∈ KS n, μ {x | kz n x = y} = 0 := by
    by_contra hc
    push Not at hc
    exact h fun μ hμ => (full_iff_keys (LL_subset_MX hμ)).2 fun n y hy =>
      pos_iff_ne_zero.2 (hc n μ hμ y hy)
  obtain ⟨μ, hμ, y, hy, h0⟩ := Nat.find_spec hex
  have hmin := fun n => Nat.find_min hex (m := n)
  set H := Nat.find hex
  have hM := LL_subset_MX hμ
  have hP := MX.prob hM
  obtain ⟨m, hm⟩ : ∃ m, H = m + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
    rw [e] at hy h0; exact (letter_pos hM hy).ne' h0
  rw [hm] at hy h0
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨u, b, rfl⟩ : ∃ u b, y = u ++ [b] := by
    have : y ≠ [] := List.ne_nil_of_length_pos (by rw [mem_KS.1 hy]; omega)
    exact ⟨_, _, (List.dropLast_append_getLast this).symm⟩
  have hu : u ∈ KS m := mem_KS.2 (by have := mem_KS.1 hy; simpa using this)
  have h1 : 0 < Palm μ {x | kz m x = u} := by
    by_contra hc
    exact hmin m (by omega) ⟨_, palm_mem_LL hμ, u, hu, by simpa using hc⟩
  have h2 := pull_pos (measurableSet_kz_eq m u) h1
  -- a type `t` of the containing tile
  obtain ⟨t, ht, h3⟩ : ∃ t ∈ KS n, 0 < μ (TZ.DD ⁻¹' ({x | kz m x = u} ∩ {x | kz n x = t})) := by
    by_contra hc
    push Not at hc
    refine h2.ne' (measure_mono_null (fun x hx => ?_) ((measure_biUnion_null_iff
      (Finset.countable_toSet (KS n))).2 fun t ht => le_antisymm (hc t ht) bot_le))
    exact Set.mem_biUnion (Finset.mem_coe.2 (kz_mem_KS n (TZ.DD x))) ⟨hx, rfl⟩
  have ht0 : t ≠ [] := List.ne_nil_of_length_pos (by rw [mem_KS.1 ht]; omega)
  obtain ⟨x, hx, hxu, hxt⟩ : ∃ x ∈ Xs, kz m (TZ.DD x) = u ∧ kz n (TZ.DD x) = t := by
    by_contra hc
    push Not at hc
    exact h3.ne' (measure_mono_null (t := Xsᶜ) (fun x hx hX => hc x hX hx.1 hx.2) hM.2.2)
  obtain ⟨x', hx', e1, β, e2⟩ : ∃ x' ∈ Xs, kz (m + 1) x' = u ++ [b] ∧
      ∃ β, kz (n + 1) x' = t ++ [β] := by
    by_cases hp : ph (m + 1) x = b
    · exact ⟨x, hx, by rw [kz_succ, hxu, hp], _, by rw [kz_succ, hxt]⟩
    · refine ⟨cpl x, cpl_mem_Xs hx, ?_, _, by rw [kz_cpl, hxt]⟩
      rw [kz_cpl, hxu]; congr 2
      revert hp; cases ph (m + 1) x <;> cases b <;> simp
  have z1 : μ {x | kz (n + 1) x = t ++ [β]} = 0 := by
    rw [← e2]; exact outer_null hM (Nat.succ_le_succ hn) hx' (by rw [e1]; exact h0)
  have z2 : 0 < μ {x | kz (n + 1) x = t ++ [!β]} := by
    refine lt_of_lt_of_le h3 ?_
    refine (measure_mono (t := {x | kz (n + 1) x = t ++ [β]} ∪ {x | kz (n + 1) x = t ++ [!β]})
      fun z hz => ?_).trans ((measure_union_le _ _).trans_eq (by rw [z1, zero_add]))
    have hz' : kz n (TZ.DD z) = t := hz.2
    by_cases hp : ph (n + 1) z = β
    · left; change kz (n + 1) z = _; rw [kz_succ, hz', hp]
    · right; change kz (n + 1) z = _; rw [kz_succ, hz']; congr 2
      revert hp; cases ph (n + 1) z <;> cases β <;> simp
  by_contra hc
  rw [not_le] at hc
  obtain ⟨U, hU, hT⟩ := LL_tables hμ
  have b0 : IsBoundedUnder (· ≥ ·) atTop fun r => rate (r - (n + 1)) n :=
    isBoundedUnder_of ⟨0, fun r => rate_nonneg _ _⟩
  have h5 : ∀ᶠ r in (U : Filter ℕ), mstar (n + 1) / 2 * (rho r).real {x | kz (n + 1) x = t ++ [!β]} ≤
      2 * (rho r).real {x | kz (n + 1) x = t ++ [β]} := by
    have g : mstar (n + 1) / 2 < liminf (fun r => rate (r - (n + 1)) n) atTop := by
      change _ < mstar (n + 1); linarith
    filter_upwards [hU (eventually_lt_of_lt_liminf g b0), hU (eventually_ge_atTop (n + 1))]
      with r g1 g2
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' g2
    rw [Nat.add_sub_cancel] at g1
    rw [rho_lift q n ht0, rho_lift q n ht0]
    have c1 : (sw q n t : ℝ) ≤ 2 * #{x ∈ row q | keyK (n + 1) x = t ++ [β]} := by
      exact_mod_cast sw_le_lift q n t β
    have c2 : (ct q n t : ℝ) = #{x ∈ row q | keyK (n + 1) x = t ++ [β]} +
        #{x ∈ row q | keyK (n + 1) x = t ++ [!β]} := by exact_mod_cast ct_split q n t β
    have c3 : mstar (n + 1) / 2 * ct q n t ≤ sw q n t := by
      rcases Nat.eq_zero_or_pos (ct q n t) with e | e
      · rw [e]; simp
      · have := g1.le.trans (rate_le q n e)
        rwa [le_div_iff₀ (by exact_mod_cast e)] at this
    have hN := N_pos' (q + (n + 1))
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hN]
    have hl : (0 : ℝ) ≤ lw t := Nat.cast_nonneg _
    have c4 : mstar (n + 1) / 2 * #{x ∈ row q | keyK (n + 1) x = t ++ [!β]} ≤
        2 * #{x ∈ row q | keyK (n + 1) x = t ++ [β]} := by
      refine le_trans ?_ (c3.trans c1)
      rw [c2]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
    have := mul_le_mul_of_nonneg_left c4 hl
    linarith
  have h6 := le_of_tendsto_of_tendsto ((hT _ (isClopen_kz (n + 1) (t ++ [!β]))).const_mul _)
    ((hT _ (isClopen_kz (n + 1) (t ++ [β]))).const_mul _) h5
  have z3 : 0 < μ.real {x | kz (n + 1) x = t ++ [!β]} :=
    ENNReal.toReal_pos z2.ne' (measure_ne_top _ _)
  rw [measureReal_def μ {x | kz (n + 1) x = t ++ [β]}, z1, ENNReal.toReal_zero, mul_zero] at h6
  exact absurd h6 (not_le.2 (by positivity))

/-! ### The anchor types -/

/-- The masked type `t_h = (2; 1, …, 1)` with `h` ones. -/
def tt (h : ℕ) : List Bool := true :: List.replicate h true

lemma tt_mem (h : ℕ) : tt h ∈ KS h := mem_KS.2 (by simp [tt])

lemma P_step (a m : ℕ) : P (a + m) ≤ P a + 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := P_succ (a + m)
    have h : val (k (a + m)) ≤ 2 := by cases k (a + m) <;> simp [val]
    rw [← Nat.add_assoc]; omega

lemma N_double (r : ℕ) : N (r + 1) ≤ 2 * N r := by
  have h := P_step (Kol.u r) (N r)
  have h1 := u_lt_succ r
  have e : Kol.u r + N r = Kol.u (r + 1) := by simp only [N]; omega
  have e1 : P (Kol.u r) = Kol.u (r + 1) := u_add r 1
  have e2 : P (Kol.u (r + 1)) = Kol.u (r + 1 + 1) := u_add (r + 1) 1
  rw [e, e1, e2] at h
  simp only [N] at h ⊢; omega

lemma u_ge (r : ℕ) : r ≤ Kol.u r := by
  induction r with
  | zero => simp
  | succ r ih => have := u_lt_succ r; omega

lemma Wty_tt (h : ℕ) : Wty (tt h ++ [true]) = seg 1 (Kol.u (h + 1)) := by
  have h1 : seg (P^[h + 1] 1) (P^[h + 1] (1 + 1)) = Wf [k 1] (phs (h + 1) 1) := by
    rw [← Wf_seg (h + 1) (Nat.le_succ 1), seg_single]
  have h2 : keyK (h + 1) 1 = tt h ++ [true] := by
    rw [keyK_one, tt, List.replicate_succ']; rfl
  have h3 : P^[h + 1] 1 = 1 := Function.iterate_fixed (by decide) _
  rw [h3] at h1
  rw [← h2]
  exact h1.symm

/-- `liminf_r s_{t_h}/N_{r-1}`, where the copies of `t_h` are the cuts of row `r - (h + 1)`. -/
noncomputable def anchorRate (h : ℕ) : ℝ :=
  liminf (fun r => (sw (r - (h + 1)) h (tt h) : ℝ) / N (r - 1)) atTop

/-- **(ii) ⟹ (iv).** -/
theorem anchorRate_pos (h : ∀ μ ∈ LL, Full μ) (m : ℕ) : 0 < anchorRate m := by
  obtain ⟨δ, hδ, h1⟩ := sw_pos h (tt_mem m)
  refine hδ.trans_le ?_
  have hb : ∀ᶠ r in atTop, (sw (r - (m + 1)) m (tt m) : ℝ) / N (r - 1) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (m + 1)] with r hr
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [Nat.add_sub_cancel, show q + (m + 1) - 1 = q + m by omega, div_le_one (N_pos' _)]
    exact_mod_cast (sw_le_ct q m _).trans (ct_le q m m _)
  refine le_liminf_of_le (isBoundedUnder_of_eventually_le hb).isCoboundedUnder_ge ?_
  filter_upwards [(tendsto_sub_atTop_nat (m + 1)).eventually h1, eventually_ge_atTop (m + 1)]
    with r h2 hr
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel] at h2 ⊢
  rw [show q + (m + 1) - 1 = q + m by omega, le_div_iff₀ (N_pos' _)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hδ.le) h2
  exact_mod_cast N_up (q + m) 1

/-- A positive anchor rate gives both lifts of `t_h` positive mass under every row limit. -/
lemma lift_pos {m : ℕ} (h : 0 < anchorRate m) (hμ : μ ∈ LL) (b : Bool) :
    0 < μ {x | kz (m + 1) x = tt m ++ [b]} := by
  classical
  have := MX.prob (LL_subset_MX hμ)
  obtain ⟨U, hU, hT⟩ := LL_tables hμ
  set c := anchorRate m / 2 with hc
  have hc0 : 0 < c := by positivity
  have hlt : c < liminf (fun r => (sw (r - (m + 1)) m (tt m) : ℝ) / N (r - 1)) atTop := by
    change _ < anchorRate m; linarith
  have b0 : IsBoundedUnder (· ≥ ·) atTop fun r => (sw (r - (m + 1)) m (tt m) : ℝ) / N (r - 1) :=
    isBoundedUnder_of ⟨0, fun r => by positivity⟩
  have h1 : ∀ᶠ r in (U : Filter ℕ), c / 4 ≤ (rho r).real {x | kz (m + 1) x = tt m ++ [b]} := by
    filter_upwards [hU (eventually_lt_of_lt_liminf hlt b0), hU (eventually_ge_atTop (m + 1))]
      with r g1 g2
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' g2
    rw [Nat.add_sub_cancel, show q + (m + 1) - 1 = q + m by omega, lt_div_iff₀ (N_pos' _)] at g1
    rw [rho_lift q m (by simp [tt]), le_div_iff₀ (N_pos' _)]
    have c1 : (sw q m (tt m) : ℝ) ≤ 2 * #{x ∈ row q | keyK (m + 1) x = tt m ++ [b]} := by
      exact_mod_cast sw_le_lift q m (tt m) b
    have c2 : (N (q + (m + 1)) : ℝ) ≤ 2 * N (q + m) := by exact_mod_cast N_double (q + m)
    have c3 : (1 : ℝ) ≤ lw (tt m) := by
      have h2 := (L_flip (t := tt m) (by simp [tt])).1
      have h3 := Lty_pos (tt m ++ [false]) (by simp)
      rw [h2] at h3; exact_mod_cast h3
    have c4 := le_mul_of_one_le_left
      (Nat.cast_nonneg (α := ℝ) #{x ∈ row q | keyK (m + 1) x = tt m ++ [b]}) c3
    have c5 := mul_le_mul_of_nonneg_left c2 hc0.le
    linarith
  have h2 := ge_of_tendsto (hT _ (isClopen_kz (m + 1) (tt m ++ [b]))) h1
  exact (ENNReal.toReal_pos_iff.1 (lt_of_lt_of_le (by positivity) h2)).1

/-- **(iv) ⟹ (ii).** -/
theorem full_of_anchor (h : ∀ H, ∃ m, H ≤ m ∧ 0 < anchorRate m) : ∀ μ ∈ LL, Full μ := by
  have hA : Dek.AnchorUnbounded := fun H => by
    obtain ⟨m, hm, h1⟩ := h H
    obtain ⟨μ, hμ⟩ := LL_nonempty
    obtain ⟨s, hs⟩ := occurs hμ (isClopen_kz _ _) (lift_pos h1 hμ false)
    obtain ⟨a, ha⟩ := FG.exists_anc (m + 1) s
    refine ⟨m, hm, a, ?_⟩
    rw [← (kz_Kz (m + 1) ha).1]; exact hs
  intro μ hμ w hw
  obtain ⟨a, ha, e⟩ := Dek.tail_of_smooth hA _ w rfl hw
  obtain ⟨m, hm, h1⟩ := h (a + w.length)
  refine tile_pos (LL_subset_MX hμ) (lift_pos h1 hμ true) ?_
  have h2 := u_ge (m + 1)
  rw [Wty_tt, ← seg_append ha (show a ≤ Kol.u (m + 1) by omega),
    ← seg_append (show a ≤ a + w.length by omega) (show a + w.length ≤ Kol.u (m + 1) by omega), e]
  exact ⟨_, _, List.append_assoc _ _ _⟩

/-- **Theorem 11 (positive switch rates).** The four conditions are equivalent. -/
theorem theorem11 : List.TFAE [
    ∀ D, ∃ d, D ≤ d ∧ 0 < mstar d,
    ∀ μ ∈ LL, Full μ,
    ∀ d, 1 ≤ d → 0 < mstar d,
    ∀ H, ∃ h, H ≤ h ∧ 0 < anchorRate h] := by
  tfae_have 1 → 2 := fun h => by
    by_contra hc
    obtain ⟨H, h1⟩ := mstar_zero hc
    obtain ⟨d, hd, h2⟩ := h (H + 1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
    exact absurd h2 (not_lt.2 (h1 n (by omega)))
  tfae_have 2 → 3 := fun h d hd => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
    exact mstar_pos h n
  tfae_have 3 → 1 := fun h D => ⟨D + 1, by omega, h _ (by omega)⟩
  tfae_have 2 → 4 := fun h H => ⟨H, le_rfl, anchorRate_pos h H⟩
  tfae_have 4 → 2 := full_of_anchor
  tfae_finish

/-- **Theorem 11, last sentence**: full support, hence each of the conditions, implies (Dek). -/
theorem theorem11_dek (h : ∀ μ ∈ LL, Full μ) : Tgt.Dekking := by
  obtain ⟨μ, hμ⟩ := LL_nonempty
  exact dek_of_full hμ (h μ hμ)

lemma nu_letter : nu.real {x : ℤ → Bool | x 0 = true} = 1 / 2 := by
  have := nu_mem.1
  have hm : MeasurableSet {x : ℤ → Bool | x 0 = true} :=
    (isClopen_discrete {true}).preimage (continuous_apply (0 : ℤ)) |>.isOpen.measurableSet
  have h1 : nu.real {x : ℤ → Bool | x 0 = true}ᶜ = nu.real {x : ℤ → Bool | x 0 = true} := by
    conv_rhs => rw [← nu_cpl]
    rw [map_measureReal_apply TZ.measurable_cpl hm]
    congr 1; ext x
    change ¬ x 0 = true ↔ (!x 0) = true
    simp
  have h2 := probReal_compl_eq_one_sub (μ := nu) hm
  linarith

/-- **`G` gives density `1/2`**: if `K` is generic for `ν`, half of its letters are 2. -/
theorem density_half (h : Generic nu) :
    Tendsto (fun N : ℕ => (#{i ∈ Finset.range (N + 1) | k i = true} : ℝ) / (N + 1 : ℕ)) atTop
      (𝓝 (1 / 2)) := by
  classical
  obtain ⟨ν, e, hν⟩ := h
  have hc : IsClopen {x : ℤ → Bool | x 0 = true} :=
    (isClopen_discrete {true}).preimage (continuous_apply 0)
  have h1 := BD.tendsto_real hν hc
  rw [e, nu_letter] at h1
  refine h1.congr fun N => ?_
  rw [BD.em_real _ _ hc.isOpen.measurableSet]
  congr 2
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  change Kz (0 + i) = true ↔ _
  rw [zero_add]; rfl

/-- (UE) gives `G`. -/
theorem gg_of_ue (h : UE) : GG := by
  have he : Ergodic (zsh 1) nu := (theorem5.out 2 1).1 (kp_good.mono fun ω hω => by
    rw [h _ hω.1, nu_cpl])
  refine G_of_sym fun μ hμ => ?_
  rw [h μ (LL_subset_MX hμ)]
  exact (sym_iff_cpl nu_mem he).2 nu_cpl

end Kc
end Kol
