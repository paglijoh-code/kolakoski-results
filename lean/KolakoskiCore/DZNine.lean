import KolakoskiCore.DZDouble

/-!
# dekking-zero-one §10.4: Theorem 9 (i)–(iii)

* `bounded_hitting`: **Lemma 10.4**.
* `theorem9i`, `theorem9ii`, `theorem9iii`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

lemma DD_zsh_orbit {x : ℤ → Bool} (hx : NoTri x) (m : ℤ) : ∃ k, DD (zsh m x) = zsh k (DD x) := by
  obtain ⟨k, hk⟩ := exists_inRun hx m
  exact ⟨k, hk.DD_eq hx⟩

lemma DD_iter_mem_Xs {x : ℤ → Bool} (hx : x ∈ Xs) (i : ℕ) : DD^[i] x ∈ Xs := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact DD_mem_Xs ih

lemma DD_iter_orbit {x : ℤ → Bool} (hx : x ∈ Xs) (i : ℕ) (m : ℤ) :
    ∃ k, DD^[i] (zsh m x) = zsh k (DD^[i] x) := by
  induction i with
  | zero => exact ⟨m, rfl⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk]
    exact DD_zsh_orbit (noTri_of_mem_Xs (DD_iter_mem_Xs hx i)) k

/-- **Lemma 10.4**, for one string. -/
theorem hit_string (hN : NoSub) {U : List Bool} (hU : U ∈ Lg Xs) (b : ℕ → Bool) :
    ∃ j, U <:+: Wt b j := by
  by_contra! hc
  let D : Set (ℤ → Bool) := {x | x ∈ Xs ∧ ∀ i : ℕ, ∀ a : ℤ, wd (DD^[i] x) a U.length ≠ U}
  have hcl : ∀ (i : ℕ) (a : ℤ), IsClosed {x : ℤ → Bool | wd (DD^[i] x) a U.length ≠ U} := fun i a =>
    (isClosed_wd a U.length (· ≠ U)).1.preimage (continuous_DD.iterate i)
  -- limits of centred rows
  have hne : D.Nonempty := by
    let F : ℕ → Set (ℤ → Bool) := fun n =>
      Xs ∩ ⋂ i : ℕ, ⋂ a : ℤ, {x | i ≤ n → -n ≤ a → a + U.length ≤ n + 1 →
        wd (DD^[i] x) a U.length ≠ U}
    have hF : ∀ n, IsClosed (F n) := fun n => isClosed_Xs.inter <| isClosed_iInter fun i =>
      isClosed_iInter fun a => by
        by_cases h : i ≤ n ∧ -(n : ℤ) ≤ a ∧ a + U.length ≤ n + 1
        · simpa [h.1, h.2.1, h.2.2] using hcl i a
        · have : {x : ℤ → Bool | i ≤ n → -(n : ℤ) ≤ a → a + U.length ≤ n + 1 →
              wd (DD^[i] x) a U.length ≠ U} = univ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
          rw [this]; exact isClosed_univ
    have hFne : ∀ n, (F n).Nonempty := by
      intro n
      -- a centred row
      obtain ⟨i₀, hi₀, h3⟩ := exists_path_to b 7 (x := 3) (by have := len7 b; omega)
      obtain ⟨p, hp1, hp2⟩ := hi₀.extend
      obtain ⟨w, hw, h0⟩ : ∃ w ∈ Xs, w 0 = true := ⟨cpl Kz, cpl_mem_Xs Kz_mem_Xs, by decide⟩
      obtain ⟨x, -, hE⟩ := exists_em b hw h0
      set N := 7 + 2 * n with hNn
      have hD : ∀ i ≤ N, DD^[i] (zsh (p N) (x N)) = zsh (p (N - i)) (x (N - i)) := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply', ih (by omega)]
          obtain ⟨j, hj⟩ : ∃ j, N - i = j + 1 := ⟨N - i - 1, by omega⟩
          rw [hj, hE.DD (hp2 N) (by omega), show N - (i + 1) = j by omega]
      refine ⟨zsh (p N) (x N), (inv_all Xs_inv _ _).2 (hE.mem_Xs N),
        Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun a h1 h2 h4 h5 => ?_⟩
      rw [hD i (by omega)] at h5
      have hm := margin (hp2 N) (d := 7) (by norm_num) (by rw [hp1 7 le_rfl, h3])
        (by rw [hp1 7 le_rfl, h3]; exact len7 b) (N - i - 7) (by omega)
      rw [show 7 + (N - i - 7) = N - i by omega] at hm
      have hg := mg_ge (N - i - 7)
      refine hc (N - i) (infix_of_window (hE.wd _) (c := p (N - i)) (L := n) (by omega) (by omega) ?_)
      rw [← h5, Bl]
      exact wd_infix _ h2 (by push_cast; omega)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun n x hx => ⟨hx.1, Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun a h1 h2 h3 =>
        Set.mem_iInter.1 (Set.mem_iInter.1 hx.2 i) a (by omega) (by push_cast; omega)
          (by push_cast; omega)⟩) hFne (hF 0).isCompact hF
    refine ⟨x, (Set.mem_iInter.1 hx 0).1, fun i a => ?_⟩
    exact Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hx
      (i + a.natAbs + U.length)).2 i) a (by omega) (by omega) (by omega)
  have hsub : IsSub BX D := by
    refine ⟨hne, ?_, fun x => ?_, fun x hx => hx.1⟩
    · have : D = Xs ∩ ⋂ i : ℕ, ⋂ a : ℤ, {x | wd (DD^[i] x) a U.length ≠ U} := by
        ext x; simp [D]
      rw [this]
      exact isClosed_Xs.inter (isClosed_iInter fun i => isClosed_iInter fun a => hcl i a)
    · have key : ∀ (m : ℤ) x, x ∈ D → zsh m x ∈ D := fun m x hx =>
        ⟨(inv_all Xs_inv _ _).2 hx.1, fun i a => by
          obtain ⟨k, hk⟩ := DD_iter_orbit hx.1 i m
          rw [hk, wd_zsh]; exact hx.2 _ _⟩
      refine ⟨fun h => ?_, key 1 x⟩
      have := key (-1) _ h
      rwa [zsh_zsh, show (-1 : ℤ) + 1 = 0 by norm_num, zsh_zero] at this
  have := hN D hsub (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨DD_mem_Xs hx.1, fun i a => by
      rw [← Function.iterate_succ_apply]; exact hx.2 (i + 1) a⟩)
  obtain ⟨x, hx, a, ha⟩ := hU
  rw [← this] at hx
  exact hx.2 0 a ha

lemma Wt_congr {b b' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, b i = b' i) : Wt b n = Wt b' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Wt, Wt, ih fun i hi => h i (by omega), h n (by omega)]

/-- **Lemma 10.4.** -/
theorem bounded_hitting (hN : NoSub) {U : List Bool} (hU : U ∈ Lg Xs) :
    ∃ H, ∀ b, ∃ j ≤ H, U <:+: Wt b j := by
  have ho : ∀ H : ℕ, IsOpen {b : ℕ → Bool | ∃ j ≤ H, U <:+: Wt b j} := by
    intro H
    have : {b : ℕ → Bool | ∃ j ≤ H, U <:+: Wt b j} = ⋃ j ∈ {j | j ≤ H}, {b | U <:+: Wt b j} := by
      ext b; simp
    rw [this]
    refine isOpen_biUnion fun j _ => ?_
    refine isOpen_iff_mem_nhds.2 fun b hb => ?_
    have h1 : ∀ᶠ b' in 𝓝 b, ∀ i ∈ Finset.range j, b' i = b i :=
      (Finset.eventually_all _).2 fun i _ =>
        ((isOpen_discrete {b i}).preimage (continuous_apply (A := fun _ : ℕ => Bool) i)).mem_nhds rfl
    filter_upwards [h1] with b' h
    rw [Wt_congr fun i hi => h i (Finset.mem_range.2 hi)]; exact hb
  obtain ⟨H, hH⟩ := isCompact_univ.elim_directed_cover _ ho
    (fun b _ => Set.mem_iUnion.2 ((hit_string hN hU b).imp fun j hj => ⟨j, le_rfl, hj⟩))
    (directed_of_isDirected_le fun m n hmn b ⟨j, hj, h⟩ => ⟨j, hj.trans hmn, h⟩)
  exact ⟨H, fun b => hH (Set.mem_univ b)⟩

/-- If `X` is minimal, every smooth word occurs in all tiles of large depth. -/
lemma tiles_of_minimal (hX : MinSub Xs) {U : List Bool} (hU : U ∈ Lg Xs) :
    ∃ s₀, ∀ s ≥ s₀, ∀ b, U <:+: Wt b s := by
  obtain ⟨R, hR⟩ := hX.closed.isCompact.elim_directed_cover
    (fun R : ℕ => ⋃ a ∈ {a : ℤ | -R ≤ a ∧ a ≤ R}, {x : ℤ → Bool | wd x a U.length = U})
    (fun R => isOpen_biUnion fun a _ => (isClosed_wd a U.length (· = U)).2)
    (fun x hx => by
      obtain ⟨a, ha⟩ := hX.occurs hU hx
      exact Set.mem_iUnion.2 ⟨a.natAbs, Set.mem_biUnion (show _ ∧ _ by omega) ha⟩)
    (directed_of_isDirected_le fun m n hmn => Set.biUnion_mono
      (fun a (ha : _ ∧ _) => show _ ∧ _ by omega) fun _ _ => subset_rfl)
  refine ⟨2 * R + U.length + 3, fun s hs b => ?_⟩
  obtain ⟨x, -, hE⟩ := exists_em b (cpl_mem_Xs Kz_mem_Xs) (show cpl Kz 0 = true by decide)
  have hl : s ≤ (Wt b s).length := by
    rw [Wt_eq_W]
    simpa using tile_ge_self (List.ofFn fun i : Fin s => b i) (by simp; omega)
  obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.1 (hR ((inv_all Xs_inv R _).2 (hE.mem_Xs s)))
  obtain ⟨h1, h2⟩ : -(R : ℤ) ≤ a ∧ a ≤ R := ha
  have h : wd (zsh R (x s)) a U.length = U := h
  rw [← h, wd_zsh, ← hE.wd s]
  exact wd_infix _ (by omega) (by omega)

/-- **Theorem 9(i).** -/
theorem theorem9i : MinSub Xs ↔ ∀ d, 1 ≤ d → ∃ t, ∀ r, Hit d t r := by
  refine ⟨fun hX d _ => ?_, minimal_of_hits⟩
  obtain ⟨s₀, hs⟩ := tiles_of_minimal hX (Ud_mem d)
  refine ⟨s₀ + 5, fun r => ?_⟩
  obtain ⟨a, ha, b, hb⟩ := marker_hit r
  obtain ⟨q, hq, h⟩ := hb d (s₀ + 5 - a + d) (hs _ (by omega) b)
  rwa [show a + q = s₀ + 5 by omega] at h

/-- **Theorem 9(iii).** -/
theorem theorem9iii : NoSub ↔ ∀ d, 1 ≤ d → ∀ r, ∃ t, Hit d t r := by
  refine ⟨fun hN d _ r => ?_, noSub_of_hits⟩
  obtain ⟨a, ha, b, hb⟩ := marker_hit r
  obtain ⟨j, hj⟩ := hit_string hN (Ud_mem d) b
  obtain ⟨q, -, h⟩ := hb d j hj
  exact ⟨_, h⟩

/-- In (iii) `t` is bounded by a function of `d` alone. -/
theorem theorem9iii_bounded (hN : NoSub) (d : ℕ) : ∃ T, ∀ r, ∃ t ≤ T, Hit d t r := by
  obtain ⟨H, hH⟩ := bounded_hitting hN (Ud_mem d)
  refine ⟨H + 5, fun r => ?_⟩
  obtain ⟨a, ha, b, hb⟩ := marker_hit r
  obtain ⟨j, hj, h⟩ := hH b
  obtain ⟨q, hq, h⟩ := hb d j h
  exact ⟨_, by omega, h⟩

lemma ms_le (d : ℕ) (r : R) (n : ℕ) : ms d r n + bU (Ud d) (n + d) ≤ n + d + 5 := by
  classical
  obtain ⟨a, ha, b, hb⟩ := marker_hit r
  have h1 := bU_le_oc (Ud d) b (n + d)
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (n + d))
    fun j => Ud d <:+: Wt b j
  rw [Finset.card_range] at h2
  have h3 : oc (Ud d) b (n + d) = ((Finset.range (n + d)).filter fun j => Ud d <:+: Wt b j).card := by
    rw [oc]
  have h4 : ms d r n ≤ ((Finset.range (n + d)).filter fun j => ¬ Ud d <:+: Wt b j).card + 5 := by
    have hsub : ((Finset.range n).filter fun t => ¬ Hit d t r) ⊆
        (((Finset.range (n + d)).filter fun j => ¬ Ud d <:+: Wt b j).image fun j => j + a - d) ∪
          Finset.range 5 := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_range]
      by_cases h5 : t < 5
      · exact .inr h5
      · refine .inl ⟨t - a + d, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun h => ?_⟩,
          by omega⟩
        obtain ⟨q, hq, h⟩ := hb d _ h
        exact ht.2 (by rwa [show a + q = t by omega] at h)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    have h6 : ms d r n = ((Finset.range n).filter fun t => ¬ Hit d t r).card := by rw [ms]
    rw [h6]
    exact this.trans (Nat.add_le_add_right Finset.card_image_le _)
  omega

/-- **Theorem 9(ii).** -/
theorem theorem9ii : AltI ↔ ∀ d, 1 ≤ d →
    TendstoUniformly (fun (n : ℕ) (r : R) => (ms d r n : ℝ) / n) 0 atTop := by
  refine ⟨fun hI d _ => ?_, fun H => altI_of_hits fun d hd r => by
    simpa using (H d hd).tendsto_at r⟩
  have h1 := (tendsto_bU (Ud d)).1
  rw [altI_dU hI (Ud_mem d)] at h1
  have h1' := h1.comp (tendsto_add_atTop_nat d)
  -- the bound `(n+d)/n * (1 - b/(n+d)) + 5/n`
  have h2 : Tendsto (fun n : ℕ => (1 + (d : ℝ) / n) * (1 - (bU (Ud d) (n + d) : ℝ) / ((n + d : ℕ) : ℝ))
      + 5 / n) atTop (𝓝 0) := by
    have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h1')
    simpa using h3.add (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h2.eventually_lt_const hε, eventually_ge_atTop 1] with n hn h1n r
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1n
  have hnd : (0 : ℝ) < ((n + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + d by omega)
  rw [Pi.zero_apply, dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ hn
  have h5 : (ms d r n : ℝ) + bU (Ud d) (n + d) ≤ n + d + 5 := by exact_mod_cast ms_le d r n
  have h6 : (1 + (d : ℝ) / n) * (1 - (bU (Ud d) (n + d) : ℝ) / ((n + d : ℕ) : ℝ)) + 5 / n =
      (n + d + 5 - bU (Ud d) (n + d)) / n := by
    push_cast at hnd ⊢
    field_simp
    ring
  rw [h6]
  exact div_le_div_of_nonneg_right (by linarith) hn0.le

end Ray
end DZ
end Kol
