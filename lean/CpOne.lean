import CpMean

/-! two-copies, Theorem 1, for the word of the first n letters. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology

/-- o(n): the limit of the mean over 1 ≤ k ≤ K of ν(t_k is odd), for words of n letters. -/
noncomputable def om (n : ℕ) : ℝ := oo pI (pw n)

/-- The event that the k-th later copy of the first n letters is at an odd distance. -/
def Odt (n k : ℕ) : Set (ℤ → Bool) := {x | Odd (tm (pw n) k x)}

/-- **Theorem 1.** The means converge to o(n). -/
theorem one_exists (n : ℕ) : Tendsto (fun K : ℕ =>
    (∑ k ∈ Finset.Icc 1 K, nu.real (Odt n k))/(K:ℝ)) atTop (𝓝 (om n)) := by
  have := mean_exists (p := pI) (cl_pw n)
  simp only [od_index] at this
  exact this

/-- **Theorem 1 (a).** -/
theorem one_ergodic (he : Ergodic (zsh 1) nu) (n : ℕ) : om n = 1/2 :=
  one_a he (cl_pw n) (Kol.Ru.nu_zero he).1

/-- **Theorem 1 (b).** -/
theorem one_mixture (hn : ¬ Ergodic (zsh 1) nu) :
    Tendsto om atTop (𝓝 (bal/2)) ∧ bal/2 ≤ 81/404 := by
  refine ⟨?_,by linarith [theorem_b hn]⟩
  rw [← fm_bal hn]
  exact oo_lim cl_pw lo_pw

/-- **Theorem 1 (c).** For every ε > 0 and all large n, all ν(t_k is odd) are at most 𝔟+ε. -/
theorem one_sup (hn : ¬ Ergodic (zsh 1) nu) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k, nu.real (Odt n k) ≤ bal+ε := by
  filter_upwards [one_c (p := pI) cl_pw lo_pw hε] with n a k
  rw [← fm_bal hn]
  have := a fun _ => k
  change nu.real (Od pI (pw n) k) ≤ _ at this
  rwa [od_index] at this

/-- (c) as an upper limit of suprema. -/
theorem one_limsup (hn : ¬ Ergodic (zsh 1) nu) :
    limsup (fun n => ⨆ k, nu.real (Odt n k)) atTop ≤ bal ∧ bal ≤ 81/202 := by
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_,theorem_b hn⟩
  refine limsup_le_of_le ⟨0,?_⟩ ((one_sup hn hε).mono fun n h => ciSup_le h)
  rintro a ha
  obtain ⟨n,hn⟩ := (eventually_map.1 ha).exists
  exact (Real.iSup_nonneg fun k => measureReal_nonneg).trans hn

/-- o(n) ≥ 𝔟/2 for every n. -/
theorem om_ge (n : ℕ) : bal/2 ≤ om n := by
  by_cases he : Ergodic (zsh 1) nu
  · rw [one_ergodic he,bal_one he]
  · rw [← fm_bal he]; exact oo_ge (cl_pw n)

/-- **The test.** ν is ergodic exactly if o(n) ≥ 0.2006 for infinitely many n. -/
theorem test_mean : Ergodic (zsh 1) nu ↔ ∃ᶠ n in atTop, (2006:ℝ)/10000 ≤ om n := by
  constructor
  · intro he
    exact Frequently.of_forall fun n => by rw [one_ergodic he]; norm_num
  · intro h
    by_contra hn
    obtain ⟨a,b⟩ := one_mixture hn
    exact h ((a.eventually (gt_mem_nhds (show bal/2 < 2006/10000 by linarith))).mono
      fun n h => not_le.2 h)

/-- It is enough that infinitely often one ν(t_k is odd) is at least 0.401. -/
theorem test_one (h : ∃ᶠ n in atTop, ∃ k, (401:ℝ)/1000 ≤ nu.real (Odt n k)) :
    Ergodic (zsh 1) nu := by
  by_contra hn
  have b := theorem_b hn
  obtain ⟨n,⟨k,h1⟩,h2⟩ := (h.and_eventually
    (one_sup hn (show (0:ℝ) < 401/1000-81/202-1/1000000 by norm_num))).exists
  have := h2 k
  linarith

/-- If infinitely often o(n) or one ν(t_k is odd) is at least a fixed c > 0, then 𝔟 > 0. -/
theorem bal_pos_of {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ n in atTop, c ≤ om n ∨ ∃ k, c ≤ nu.real (Odt n k)) : 0 < bal := by
  by_cases he : Ergodic (zsh 1) nu
  · rw [bal_one he]; exact one_pos
  by_contra hb
  have hb : bal ≤ 0 := not_lt.1 hb
  obtain ⟨a,-⟩ := one_mixture he
  obtain ⟨n,h1,h2,h3⟩ := (h.and_eventually ((a.eventually
    (gt_mem_nhds (show bal/2 < c by linarith))).and (one_sup he (half_pos hc)))).exists
  rcases h1 with h1 | ⟨k,h1⟩
  · linarith
  · linarith [h3 k]
end Kol.Cp
