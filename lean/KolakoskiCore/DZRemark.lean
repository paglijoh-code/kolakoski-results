import KolakoskiCore.DZOrbit

/-!
# dekking-zero-one, Remark 10.1

* `remark101a`: the one-sequence form of Theorem 9(i).
* `remark101b`: prefix counts of the orbit.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- **Remark 10.1(a).** The left-infinite sequence is `a_{d-i} = s i`. -/
theorem remark101a : ¬ MinSub Xs ↔ ∃ d, 1 ≤ d ∧ ∃ s : ℕ → Bool, ∀ t, ∀ r : R,
    (∀ i ≤ t + d, r i = s (t + d - i)) → ¬ Hit d t r := by
  constructor
  · intro h
    rw [theorem9i] at h
    push Not at h
    obtain ⟨d, hd, h⟩ := h
    refine ⟨d, hd, ?_⟩
    let F : ℕ → Set (ℕ → Bool) := fun t =>
      {s | ∀ r : R, (∀ i ≤ t + d, r i = s (t + d - i)) → ¬ Hit d t r}
    have hF : ∀ t, IsClosed (F t) := by
      intro t
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro s hs
      have h1 : ∀ᶠ s' in 𝓝 s, ∀ i ∈ Finset.range (t + d + 1), s' i = s i :=
        (Finset.eventually_all _).2 fun i _ =>
          ((isOpen_discrete {s i}).preimage (continuous_apply (A := fun _ : ℕ => Bool) i)).mem_nhds rfl
      filter_upwards [h1] with s' h1 hs'
      exact hs fun r hr => hs' r fun i hi => by
        rw [hr i hi, h1 _ (Finset.mem_range.2 (by omega))]
    obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun t s hs r hr hh => hs (cons (s (t + 1 + d)) r) (fun i hi => by
        cases i with
        | zero => rfl
        | succ i =>
          change r i = _
          rw [hr i (by omega)]; congr 1; omega)
        (by
          obtain ⟨u, hu, hb⟩ := hh
          exact ⟨u, Orb.tl_head (r := cons (s (t + 1 + d)) r) hu, hb⟩))
      (fun t => by
        obtain ⟨r, hr⟩ := h t
        refine ⟨fun i => r (t + d - i), fun r' h' hh => hr (Hit.congr hh fun i hi => ?_)⟩
        rw [h' i (by omega)]
        change r _ = r i
        congr 1; omega) (hF 0).isCompact hF
    exact ⟨s, fun t => Set.mem_iInter.1 hs t⟩
  · rintro ⟨d, hd, s, hs⟩ hX
    obtain ⟨t, ht⟩ := theorem9i.1 hX d hd
    exact hs t (fun i => s (t + d - i)) (fun _ _ => rfl) (ht _)

/-- The number of words of length `k` that begin members of the orbit. -/
noncomputable def pcount (r : R) (k : ℕ) : ℕ := ((pre k) '' OrbS r).ncard

lemma finite_pre (r : R) (k : ℕ) : ((pre k) '' OrbS r).Finite :=
  (List.finite_length_eq Bool k).subset (by rintro _ ⟨u, -, rfl⟩; simp [pre])

lemma OrbS.sh {r u : R} (h : u ∈ OrbS r) : tl u ∈ OrbS r := by
  obtain ⟨t, ht⟩ := h; exact ⟨_, ht.sh⟩

lemma both_letters (r : R) (c : Bool) : ∃ u ∈ OrbS r, u 0 = c := by
  by_contra! hc
  have h1 : ∀ u ∈ OrbS r, u 0 = !c := fun u hu => by
    have := hc u hu; revert this; cases u 0 <;> cases c <;> simp
  have h4 := h1 (Ups r) ⟨_, Orb.refl.up⟩
  have h6 := h1 (tl (tl r)) ⟨_, Orb.refl.sh.sh⟩
  have h : Ups r 0 = !(tl (tl r) 0) := by unfold Ups; split_ifs <;> rfl
  rw [h4, h6] at h
  cases c <;> simp at h

/-- **Remark 10.1(b).** -/
theorem remark101b (r : R) : (OrbS r).Finite ↔ ∃ k, 1 ≤ k ∧ pcount r k ≤ k := by
  constructor
  · intro h
    exact ⟨(OrbS r).ncard + 1, by omega, (ncard_image_le h).trans (Nat.le_succ _)⟩
  · rintro ⟨k, hk, hle⟩
    have h1 : 2 ≤ pcount r 1 := by
      obtain ⟨u, hu, hu0⟩ := both_letters r true
      obtain ⟨v, hv, hv0⟩ := both_letters r false
      have : ({pre 1 u, pre 1 v} : Set (List Bool)).ncard = 2 := by
        refine ncard_pair fun e => ?_
        have := pre_inj e 0 (by omega)
        rw [hu0, hv0] at this; exact absurd this (by simp)
      rw [← this]
      exact ncard_le_ncard (Set.insert_subset ⟨u, hu, rfl⟩ (Set.singleton_subset_iff.2 ⟨v, hv, rfl⟩))
        (finite_pre r 1)
    -- the count fails to increase
    obtain ⟨j, hj⟩ : ∃ j, pcount r (j + 1) ≤ pcount r j := by
      by_contra! hc
      have : ∀ j, j + 2 ≤ pcount r (j + 1) := by
        intro j
        induction j with
        | zero => exact h1
        | succ j ih => have := hc (j + 1); omega
      have := this (k - 1)
      rw [Nat.sub_add_cancel hk] at this; omega
    have himg : (fun w : List Bool => w.take j) '' (pre (j + 1) '' OrbS r) = pre j '' OrbS r := by
      rw [Set.image_image]
      refine Set.image_congr fun u _ => ?_
      rw [pre_succ, take_append_of_le_length (by simp [pre]), take_of_length_le (by simp [pre])]
    have hinj : Set.InjOn (fun w : List Bool => w.take j) (pre (j + 1) '' OrbS r) := by
      refine injOn_of_ncard_image_eq ?_ (finite_pre r _)
      refine le_antisymm (ncard_image_le (finite_pre r _)) ?_
      rw [himg]; exact hj
    have hu : ∀ u ∈ OrbS r, ∀ v ∈ OrbS r, pre j u = pre j v → pre (j + 1) u = pre (j + 1) v := by
      intro u hu v hv e
      refine hinj ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ?_
      simp only [pre_succ]
      rw [take_append_of_le_length (by simp [pre]), take_append_of_le_length (by simp [pre]), e]
    have hall : ∀ n, ∀ u ∈ OrbS r, ∀ v ∈ OrbS r, pre j u = pre j v → u n = v n := by
      intro n
      induction n with
      | zero =>
        intro u h1 v h2 e
        exact pre_inj (hu u h1 v h2 e) 0 (by omega)
      | succ n ih =>
        intro u h1 v h2 e
        refine ih (tl u) (OrbS.sh h1) (tl v) (OrbS.sh h2) ?_
        have := pre_inj (hu u h1 v h2 e)
        exact congrArg List.ofFn (funext fun i => this (i + 1) (by omega))
    exact Set.Finite.of_finite_image (finite_pre r j)
      fun u h1 v h2 e => funext fun n => hall n u h1 v h2 e

end Ray
end DZ
end Kol
