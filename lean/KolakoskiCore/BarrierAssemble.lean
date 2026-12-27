import KolakoskiCore.BarrierRun
import KolakoskiCore.BarrierLemma1

/-!
# barrier-theorem §3: from rows to an infinite word

`assemble`: let `U₀ ⊂ U₁ ⊂ …` be prefixes of `Y` with `U_{k+1} = U_k ++ V_k` and
`|U_{k+1}| = valsum U_k`, so that `V_k` fills the current row of `W = E₁(Y)`. If the rows get
long, the numbers of mismatches between `V_k` and the row are `o(|V_k|)`, and infinitely many
`V_k` have mean at distance at least `δ` from `3/2`, then `W` reads itself off a set of
positions of density zero, and its prefix means do not tend to `3/2`. The number of mismatches in
`U_k` is at most `|U₀|` plus the mismatches of the rows. This is the end of the
note's §3.3 ("Summing completed rows …") and of §3.2.
-/

namespace Kol.BC

open Kol List Filter Topology Kol.BL Asymptotics
open scoped Classical

lemma noTriple_tail {x : Bool} {w : List Bool} (h : IG.NoTriple (x :: w)) : IG.NoTriple w := by
  match w, h with
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => exact h.2

lemma noTriple_drop (n : ℕ) {w : List Bool} (h : IG.NoTriple w) : IG.NoTriple (w.drop n) := by
  induction n generalizing w with
  | zero => simpa using h
  | succ n ih =>
    cases w with
    | nil => simpa using h
    | cons x w => simpa using ih (noTriple_tail h)

lemma valsum_sub_le_hd : ∀ {u v : List Bool}, u.length = v.length →
    valsum u ≤ valsum v + hd u v ∧ valsum v ≤ valsum u + hd u v
  | [], [], _ => by simp
  | x :: u, y :: v, h => by
    have := valsum_sub_le_hd (Nat.succ.inj h)
    simp only [valsum_cons, hd]
    cases x <;> cases y <;> simp [val] <;> omega

lemma hd_win (Y W : ℕ → Bool) (n : ℕ) :
    hd (win Y 0 n) (win W 0 n) = ((Finset.range n).filter fun i => Y i ≠ W i).card := by
  induction n with
  | zero => simp [win]
  | succ n ih =>
    rw [win_add, win_add, hd_append (by simp [length_win]), ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : Y n = W n
    · simp [win, h]
    · rw [ite_eq_left_of_eq_true _ _ (by simp [h]), Finset.card_insert_of_notMem (by simp)]
      simp [win, hd, h]

/-- The limit of an increasing chain of prefixes. -/
lemma win_limit {X : ℕ → List Bool} (hX : ∀ k, X k <+: X (k + 1)) (hl : ∀ k, k < (X k).length)
    {m k : ℕ} (hm : m ≤ (X k).length) :
    win (fun i => (X i).getD i false) 0 m = (X k).take m := by
  have hmono : ∀ {i j}, i ≤ j → X i <+: X j := fun {i j} h => by
    induction h with
    | refl => exact prefix_refl _
    | step _ ih => exact ih.trans (hX _)
  refine List.ext_getElem (by simp [length_win, hm]) fun i h1 h2 => ?_
  rw [length_win] at h1
  simp only [win, List.getElem_map, List.getElem_range, zero_add, List.getElem_take]
  rw [List.getD_eq_getElem _ _ (hl i)]
  rcases le_total i k with h | h
  · exact (hmono h).getElem (hl i)
  · exact ((hmono h).getElem (by omega)).symm

section
variable {U V : ℕ → List Bool} (hU : ∀ k, U (k + 1) = U k ++ V k)
  (hl : ∀ k, (U (k + 1)).length = valsum (U k)) (hV : ∀ k, 1 ≤ (V k).length)
  (h0 : 1 ≤ (U 0).length)
include hU

lemma len_succ (k : ℕ) : (U (k + 1)).length = (U k).length + (V k).length := by
  rw [hU, length_append]

lemma len_eq_sum (k : ℕ) :
    (U k).length = (U 0).length + ∑ j ∈ Finset.range k, (V j).length := by
  induction k with
  | zero => simp
  | succ k ih => rw [len_succ hU, ih, Finset.sum_range_succ]; omega

include hV h0 in
lemma lt_len (k : ℕ) : k < (U k).length := by
  induction k with
  | zero => omega
  | succ k ih => rw [len_succ hU]; have := hV k; omega

include hl in
lemma valsum_V (k : ℕ) : valsum (V k) = (V (k + 1)).length := by
  have h1 := hl (k + 1)
  rw [len_succ hU, hl, hU, valsum_append] at h1
  omega

include hl hV h0 in
/-- The limit words. -/
lemma limit_spec : ∃ W Y : ℕ → Bool, (∀ m, win W 0 (BL.P Y m) = E false (win Y 0 m)) ∧
    (∀ k, win Y 0 (U k).length = U k) ∧
    ∀ k, ((Finset.range (U k).length).filter fun i => Y i ≠ W i).card ≤
      (U 0).length + ∑ j ∈ Finset.range k, hd (V j) ((E false (U j)).drop (U j).length) := by
  have hpre : ∀ k, U k <+: U (k + 1) := fun k => ⟨V k, (hU k).symm⟩
  have hlt := lt_len hU hV h0
  have hlE : ∀ k, k < (E false (U k)).length := fun k => by
    rw [length_E]; exact (hlt k).trans_le (length_le_valsum _)
  have hY := fun {m k} => win_limit (m := m) (k := k) hpre hlt
  have hW := fun {m k} => win_limit (m := m) (k := k) (fun k => E_prefix (hpre k) false) hlE
  set Y := fun i => (U i).getD i false
  set W := fun i => (E false (U i)).getD i false
  have hYk : ∀ k, win Y 0 (U k).length = U k := fun k => by rw [hY le_rfl, take_length]
  have hWk : ∀ k, win W 0 (U (k + 1)).length = E false (U k) := fun k => by
    rw [hW (k := k) (by rw [length_E, hl]), hl, ← length_E false, take_length]
  refine ⟨W, Y, fun m => ?_, hYk, fun k => ?_⟩
  · have hm := (hlt m).le
    have hp : E false (win Y 0 m) <+: E false (U m) := by
      rw [hY hm]; exact E_prefix (take_prefix _ _) _
    have hlen : BL.P Y m = (E false (win Y 0 m)).length := by rw [length_E, BL.P]
    rw [hlen, hW hp.length_le]
    exact (prefix_iff_eq_take.1 hp).symm
  · induction k with
    | zero => simpa using (Finset.card_filter_le (Finset.range (U 0).length) _)
    | succ k ih =>
      rw [← hd_win, hYk] at ih ⊢
      have e : win W 0 (U (k + 1)).length =
          win W 0 (U k).length ++ (E false (U k)).drop (U k).length := by
        have hh : (U k).length ≤ (E false (U k)).length := by
          rw [length_E]; exact length_le_valsum _
        rw [hWk, hW hh, take_append_drop]
      rw [e, Finset.sum_range_succ, hU, hd_append (by simp [length_win])]
      omega

end

/-- **Assembly.** See the header. -/
theorem assemble {U V : ℕ → List Bool} (hU : ∀ k, U (k + 1) = U k ++ V k)
    (hl : ∀ k, (U (k + 1)).length = valsum (U k)) (hV : ∀ k, 1 ≤ (V k).length)
    (h0 : 1 ≤ (U 0).length) (hinf : Tendsto (fun k => (V k).length) atTop atTop)
    (hdef : (fun k => (hd (V k) ((E false (U k)).drop (U k).length) : ℝ)) =o[atTop]
      fun k => ((V k).length : ℝ))
    {δ : ℝ} (hδ : 0 < δ)
    (hb : ∃ᶠ k in atTop, δ * (V k).length ≤ |(valsum (V k) : ℝ) - 3 / 2 * (V k).length|) :
    ∃ W Y : ℕ → Bool, (∀ m, win W 0 (BL.P Y m) = E false (win Y 0 m)) ∧
      (Dens0 fun i => Y i ≠ W i) ∧
      (¬ Tendsto (fun N : ℕ => (valsum (win W 0 N) : ℝ) / N) atTop (𝓝 (3 / 2))) ∧
      ∀ k, ((Finset.range (U k).length).filter fun i => Y i ≠ W i).card ≤
        (U 0).length + ∑ j ∈ Finset.range k, hd (V j) ((E false (U j)).drop (U j).length) := by
  obtain ⟨W, Y, hE, hYk, hD⟩ := limit_spec hU hl hV h0
  have hlt := lt_len hU hV h0
  have hs := len_succ hU
  set d := fun k => hd (V k) ((E false (U k)).drop (U k).length)
  set D := fun N : ℕ => ((Finset.range N).filter fun i => Y i ≠ W i).card with hDdef
  -- total mismatches are `o` of the length
  have hUr : Tendsto (fun k => ((U k).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => (hlt k).le) tendsto_id)
  have hsum : (fun k => ∑ j ∈ Finset.range k, ((V j).length : ℝ)) =
      fun k => ((U k).length : ℝ) - (U 0).length := by
    funext k; rw [len_eq_sum hU k]; push_cast; ring
  have hDo : (fun k => (D (U k).length : ℝ)) =o[atTop] fun k => ((U k).length : ℝ) := by
    have h1 := hdef.sum_range (fun k => Nat.cast_nonneg _) (by
      rw [hsum]; exact tendsto_atTop_add_const_right _ _ hUr)
    have hO : (fun k => ((U k).length : ℝ) - (U 0).length) =O[atTop]
        fun k => ((U k).length : ℝ) := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun k => ?_)
      have : (U 0).length ≤ (U k).length := by rw [len_eq_sum hU k]; omega
      have : ((U 0).length : ℝ) ≤ (U k).length := by exact_mod_cast this
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
      linarith [(Nat.cast_nonneg (U 0).length : (0 : ℝ) ≤ _)]
    have h2 : (fun _ : ℕ => ((U 0).length : ℝ)) =o[atTop] fun k => ((U k).length : ℝ) :=
      isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hUr))
    rw [hsum] at h1
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun k => ?_))
      (h2.add (h1.trans_isBigO hO))
    have := hD k
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast this
  have hDmono : ∀ {a b : ℕ}, a ≤ b → D a ≤ D b := fun {a b} h =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))
  have hdens : Dens0 fun i => Y i ≠ W i := by
    rw [Dens0, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hDo.bound (show 0 < ε / 4 by linarith))
    refine ⟨(U k0).length, fun N hN => ?_⟩
    have hex : ∃ j, N < (U j).length := ⟨N, hlt N⟩
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
      have h1 := Nat.find_spec hex
      rw [h] at h1
      have : (U 0).length ≤ (U k0).length := by rw [len_eq_sum hU k0]; omega
      omega
    have h1 : N < (U (j + 1)).length := hj ▸ Nat.find_spec hex
    have h2 : (U j).length ≤ N := not_lt.1 (Nat.find_min hex (by omega))
    have hj0 : k0 ≤ j + 1 := by
      by_contra hc
      have : (U (j + 1)).length ≤ (U k0).length := by
        rw [len_eq_sum hU k0, len_eq_sum hU (j + 1)]
        have := Finset.sum_le_sum_of_subset (f := fun j => (V j).length)
          (Finset.range_subset_range.2 (show j + 1 ≤ k0 by omega))
        omega
      omega
    have h3 := hk0 (j + 1) hj0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h3
    have h4 : (U (j + 1)).length ≤ 2 * (U j).length := by rw [hl]; exact valsum_le _
    have h5 : (D N : ℝ) ≤ D (U (j + 1)).length := by exact_mod_cast hDmono h1.le
    have h6 : ((U (j + 1)).length : ℝ) ≤ 2 * N := by exact_mod_cast h4.trans (by omega)
    have hN0 : (0 : ℝ) < N := by have := hlt j; exact_mod_cast (show 0 < N by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hN0]
    change (D N : ℝ) < ε * N
    nlinarith
  refine ⟨W, Y, hE, hdens, fun hlim => ?_, hD⟩
  -- the prefix means of `Y` also tend to `3/2`
  have hYlim : Tendsto (fun N : ℕ => (BL.P Y N : ℝ) / N) atTop (𝓝 (3 / 2)) := by
    refine tendsto_of_tendsto_of_dist hlim ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hdens
    have := valsum_sub_le_hd (u := win Y 0 N) (v := win W 0 N) (by simp [length_win])
    rw [hd_win] at this
    rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
    gcongr
    have a1 : (valsum (win Y 0 N) : ℝ) ≤ valsum (win W 0 N) + D N := by exact_mod_cast this.1
    have a2 : (valsum (win W 0 N) : ℝ) ≤ valsum (win Y 0 N) + D N := by exact_mod_cast this.2
    exact abs_le.2 ⟨by change -(D N : ℝ) ≤ _; rw [BL.P]; linarith, by change _ ≤ (D N : ℝ); rw [BL.P]; linarith⟩
  -- rows eventually grow by the factor `1.1`
  have hgrow : ∀ᶠ k in atTop, (11 / 10 : ℝ) * (V k).length ≤ (V (k + 1)).length := by
    filter_upwards [hdef.bound (show (0 : ℝ) < 1 / 10 by norm_num),
      hinf.eventually_ge_atTop 100] with k hk hk'
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hk
    have hrl : (V k).length = ((E false (U k)).drop (U k).length).length := by
      rw [length_drop, length_E, ← hl, hs]; omega
    have h1 := (valsum_sub_le_hd hrl).2
    have h2 := BT.row_sum_lower _ (noTriple_drop (U k).length (BT.noTriple_E (U k) false).1)
    rw [← hrl] at h2
    have h3 : (valsum ((E false (U k)).drop (U k).length) : ℝ) ≤ valsum (V k) + d k := by
      exact_mod_cast h1
    have h4 : (100 : ℝ) ≤ (V k).length := by exact_mod_cast hk'
    rw [← valsum_V hU hl]
    linarith
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hgrow
  have hbd : ∀ k ≥ k0, ((U k).length : ℝ) ≤ (U k0).length + 10 * (V k).length := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => linarith [(Nat.cast_nonneg (V k0).length : (0 : ℝ) ≤ _)]
    | succ k hk ih =>
      have := hk0 k hk
      rw [hs]; push_cast; linarith
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 (hinf.eventually_ge_atTop (U k0).length)
  set k2 := max k0 k1
  have key := BT.not_tendsto_of_biased_rows (fun n : ℕ => (BL.P Y n : ℝ)) (L := 3 / 2)
    (θ := 1 / 12) (δ := δ) (by norm_num) hδ (fun i => (U (i + k2)).length)
    (fun i => (U (i + k2 + 1)).length) (fun i => (Nat.zero_le _).trans_lt (hlt _))
    (fun i => by rw [hs]; have := hV (i + k2); omega)
    (tendsto_atTop_mono (fun i => by have := hlt (i + k2); simp only [id]; omega) tendsto_id)
    (fun i => by
      have h1 := hbd (i + k2) (by omega)
      have h2 : ((U k0).length : ℝ) ≤ (V (i + k2)).length := by
        exact_mod_cast hk1 (i + k2) (by omega)
      rw [hs]; push_cast; linarith)
    (by
      have hb' := hb.and_eventually (eventually_ge_atTop k2)
      rw [frequently_atTop] at hb' ⊢
      intro n
      obtain ⟨k, hk, hb1, hb2⟩ := hb' (n + k2)
      refine ⟨k - k2, by omega, ?_⟩
      rw [show k - k2 + k2 = k by omega, BL.P, BL.P, hYk, hYk, hs, hU, valsum_append]
      have hpos : (0 : ℝ) < (V k).length := by exact_mod_cast hV k
      push_cast
      rw [add_sub_cancel_left, add_sub_cancel_left, div_sub' hpos.ne', abs_div,
        abs_of_pos hpos, le_div_iff₀ hpos, mul_comm ((V k).length : ℝ)]
      exact hb1)
  exact key hYlim

end Kol.BC
