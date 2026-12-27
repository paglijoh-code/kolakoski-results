import KolakoskiCore.TileThmPalm

/-!
# smooth-hull Proposition 3.6: the hull has no periodic points

`X` is `Kol.TT.Xs`, the two-sided sequences all of whose factors are finite smooth. The proof is
the note's descent:
* shift so that a run starts at `0`;
* a period `p` is then a run start, `p = rs x q`, and `q` is a period of `D x` (`Dz_shift`);
* `q ≤ p`, and `q = p` forces every run to have length 1, so `D x` is constant, and a constant
  sequence has `111` or `222`.
-/

namespace Kol.SH

open Kol.TT

lemma rs_add_ge {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (a : ℤ) (j : ℕ) :
    rs x a + j ≤ rs x (a + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have := rs_lt_succ hx h0 (a + j)
      push_cast
      rw [show a + ((j : ℤ) + 1) = a + j + 1 by ring]; omega

lemma rs_ge_succ {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) {k n : ℕ} (hk : k < n)
    (hD : Dz x k = true) : (n : ℤ) + 1 ≤ rs x n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h1 := rs_succ_eq hx h0 k
  rw [hD] at h1
  have h2 := rs_add_ge hx h0 ((k : ℤ) + 1) t
  have h3 := rs_add_ge hx h0 0 k
  simp only [rs_zero, zero_add] at h3
  have hv : (val true : ℤ) = 2 := by simp [val]
  rw [hv] at h1
  push_cast
  rw [show (k : ℤ) + t + 1 = k + 1 + t by ring]
  omega

/-- **Proposition 3.6.** No sequence of the hull is periodic. -/
theorem no_periodic : ∀ (p : ℕ) (x : ℤ → Bool), x ∈ Xs → 0 < p → zsh p x ≠ x := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro x hx hp hper
  -- a run starts at `0` after at most one shift
  obtain ⟨y, hy, h0, hpy⟩ : ∃ y ∈ Xs, IsRS y 0 ∧ zsh p y = y := by
    by_cases h : IsRS x 0
    · exact ⟨x, hx, h, hper⟩
    · refine ⟨zsh 1 x, zsh_mem_Xs hx 1, isRS_zsh.mpr ?_, ?_⟩
      · have := noTri_of_mem_Xs hx (-1)
        simp only [IsRS, not_not] at h
        norm_num at this h ⊢
        exact fun e => this h (by simpa using e)
      · rw [zsh_zsh, add_comm, ← zsh_zsh, hper]
  have hT := noTri_of_mem_Xs hy
  have hyp : ∀ z, y (z + p) = y z := fun z => by
    have := congrFun hpy z; simpa using this
  -- `p` is a run start, so `p = rs y q`
  have hRp : IsRS y p := by
    have e1 := hyp (-1); have e0 := hyp 0
    simp only [IsRS] at h0 ⊢
    rw [show (p : ℤ) - 1 = -1 + p by ring, e1, show (p : ℤ) = 0 + p by ring, e0]; exact h0
  have hlt : (p : ℤ) < rs y (p + 1 : ℕ) := by
    have := rs_add_ge hT h0 0 (p + 1); simp at this; push_cast; omega
  obtain ⟨q, hq, hpq⟩ := exists_rs_of_isRS hT h0 hRp (by positivity) (p + 1) hlt
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hpq; omega
    · exact h
  -- `q` is a period of `D y`
  have hDper : zsh q (Dz y) = Dz y := by
    have := Dz_shift hT h0 q
    rw [← hpq, hpy] at this
    exact this.symm
  have hDX : Dz y ∈ Xs := Dz_mem_Xs hy h0
  rcases Nat.lt_or_ge q p with hqp | hqp
  · exact ih q hqp (Dz y) hDX hq0 hDper
  -- `q = p`: every run has length 1, so `D y` is constantly `false`
  have hqp' : q = p := by omega
  have hall : ∀ k < q, Dz y k = false := by
    intro k hk
    by_contra hne
    have := rs_ge_succ hT h0 hk (by simpa using hne)
    rw [← hpq, hqp'] at this; omega
  have hDq : ∀ z, Dz y (z + q) = Dz y z := fun z => by
    have := congrFun hDper z; simpa using this
  have hnat : ∀ z : ℕ, Dz y z = false := by
    intro z
    induction z using Nat.strong_induction_on with
    | _ z ihz =>
    rcases Nat.lt_or_ge z q with h | h
    · exact hall z h
    · have := hDq ((z - q : ℕ) : ℤ)
      rw [show ((z - q : ℕ) : ℤ) + q = z by push_cast [Nat.cast_sub h]; ring] at this
      rw [this]; exact ihz _ (by omega)
  have h3 := noTri_of_mem_Xs hDX 0
  have a0 := hnat 0; have a1 := hnat 1; have a2 := hnat 2
  norm_num at a0 a1 a2 h3
  exact h3 (by rw [a0, a1]) (by rw [a1, a2])

end Kol.SH
