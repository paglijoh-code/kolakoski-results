/-
dekking-zero-one, Theorem 7 (linearly recurrent smooth sequences), assembled.
-/
import KolakoskiCore.DZTransfer

/-!
* `theorem7`: the equivalence of (i), (ii), (iii), (iv).
* `theorem7_consequences`: an LR point gives alternative II, the failure of **N**, and a
  spatially invariant probability on `X` that is not balanced.
* `theorem7_growth`: without an LR point, `max_{h ≤ n} |K_h(x)| ≥ (1/4) log n / log log n` for
  every `x ∈ X` and `n ≥ 81`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- (i) `X` contains an LR point. -/
def T7i : Prop := ∃ x ∈ Xs, LR {x}

/-- (ii) For some `C₀` and arbitrarily large `n` some `x ∈ X` has `|K_h(x)| ≤ C₀` for `h ≤ n`. -/
def T7ii : Prop := ∃ C₀ : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ x ∈ Xs, ∀ h ≤ n, (K h x).ncard ≤ C₀

/-- (iii) A finite cycle (9.4) exists. -/
def T7iii : Prop := ∃ p, 1 ≤ p ∧ ∃ (V : Type) (_ : Finite V), Nonempty (Cy p V)

/-- (iv) There is a proper spatially minimal LR subshift `Z` with `T^p Z = Z`. -/
def T7iv : Prop :=
  ∃ (Z : Sh BX) (p : ℕ), 1 ≤ p ∧ MinSub Z.1 ∧ LR Z.1 ∧ Z.1 ≠ Xs ∧ T^[p] Z = Z

/-- **Theorem 7**, the equivalences. -/
theorem theorem7 : List.TFAE [T7i, T7ii, T7iii, T7iv] := by
  tfae_have 1 → 2 := by
    rintro ⟨x, hx, h⟩
    obtain ⟨C₀, hC⟩ := h.keys_le hx
    exact ⟨C₀, fun N => ⟨N, le_rfl, x, hx, fun h _ => hC h⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨C₀, H⟩
    obtain ⟨n, hn, x, hx, hK⟩ := H (Jc C₀ + 1)
    exact exists_cycle hx hK hn
  tfae_have 3 → 4 := by
    rintro ⟨p, hp, V, _, ⟨G⟩⟩
    obtain ⟨Z, q, -, hq, -, h1, h2, h3, h4, -⟩ := G.exists_LR hp 0
    exact ⟨Z, q, hq, h2, h1, h3, h4⟩
  tfae_have 4 → 1 := by
    rintro ⟨Z, p, -, -, h, -, -⟩
    obtain ⟨x, hx⟩ := Z.2.ne
    exact ⟨x, Z.2.sub hx, h.anti (singleton_subset_iff.2 hx)⟩
  tfae_finish

/-! ### Consequences -/

lemma DD_iter_mem {Y : Sh BX} {x : ℤ → Bool} (hx : x ∈ Y.1) (n : ℕ) : DD^[n] x ∈ (T^[n] Y).1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨_, ih, rfl⟩

/-- A proper `T`-periodic subshift gives a proper subshift `Y` with `ΔY ⊆ Y`. -/
theorem not_noSub {Z : Sh BX} {p : ℕ} (hp : 1 ≤ p) (hZ : T^[p] Z = Z) (hX : Z.1 ≠ Xs) :
    ¬ NoSub := by
  intro H
  have hne : ∀ i < p, (T^[i] Z).1 ≠ Xs := by
    intro i hi h
    have h1 : T^[i] Z = full BX := Subtype.ext h
    refine hX ?_
    have h2 : T^[(p - i) + i] Z = Z := by rw [Nat.sub_add_cancel hi.le, hZ]
    rw [Function.iterate_add_apply, h1, Function.iterate_fixed T_full] at h2
    rw [← h2]; rfl
  have hY : IsSub BX (⋃ i ∈ Finset.range p, (T^[i] Z).1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := Z.2.ne
      exact ⟨x, mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hp, hx⟩⟩
    · exact isClosed_biUnion_finset fun i _ => (T^[i] Z).2.closed
    · intro x
      simp only [mem_iUnion₂]
      exact exists_congr fun i => exists_congr fun _ => (T^[i] Z).2.inv x
    · exact iUnion₂_subset fun i _ => (T^[i] Z).2.sub
  have h1 := H _ hY (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    have h2 : DD x ∈ (T^[i + 1] Z).1 := by
      rw [Function.iterate_succ_apply']; exact ⟨x, hx, rfl⟩
    have hi := Finset.mem_range.1 hi
    rcases Nat.lt_or_ge (i + 1) p with h3 | h3
    · exact mem_iUnion₂.2 ⟨i + 1, Finset.mem_range.2 h3, h2⟩
    · rw [show i + 1 = p by omega, hZ] at h2
      exact mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hp, h2⟩)
  obtain ⟨x, ⟨-, hx⟩, hn⟩ := closed_deriv_iUnion (Finset.range p) (fun i => (T^[i] Z).1)
    (fun _ => p) (fun i hi => ⟨(T^[i] Z).2.closed, by
      by_contra! hcon
      exact hne i (Finset.mem_range.1 hi) (subset_antisymm (T^[i] Z).2.sub hcon), hp,
      fun x hx => by
        have := DD_iter_mem hx p
        rwa [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hZ] at this⟩)
    isOpen_univ (by rw [univ_inter]; exact nonempty_Xs)
  have hx : x ∈ Xs := hx
  rw [← h1] at hx
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
  exact hn i hi hx

/-- A proper minimal `T`-periodic subshift carries, somewhere on its cycle, a biased law. -/
theorem exists_unbalanced {Z : Sh BX} {p : ℕ} (hp : 1 ≤ p) (hm : MinSub Z.1) (hZ : T^[p] Z = Z)
    (hX : Z.1 ≠ Xs) : ∃ μ ∈ MX, freq μ ≠ 1 / 2 := by
  obtain ⟨-, μ, h2, -, -, i, -, -, h3⟩ := prop92 hp (cyc_add hp hZ) (minSub_cyc hp hZ hm) ⟨0, hX⟩
  obtain ⟨a, b, c⟩ := h2 i
  refine ⟨μ i, ⟨a, b, measure_mono_null (compl_subset_compl.2 ((cyc Z p hp hZ).1 i).2.sub) c⟩,
    fun h => h3 ?_⟩
  rw [freq] at h
  rw [bb, h]; norm_num

/-- **Proposition 9.2, last sentence**: uniform balance excludes every proper spatially minimal
`T`-periodic subshift. -/
theorem uniform_balance (H : ∀ μ ∈ MX, freq μ = 1 / 2) {Z : Sh BX} {p : ℕ} (hp : 1 ≤ p)
    (hm : MinSub Z.1) (hZ : T^[p] Z = Z) : Z.1 = Xs := by
  by_contra hX
  obtain ⟨μ, h1, h2⟩ := exists_unbalanced hp hm hZ hX
  exact h2 (H μ h1)

/-- **Theorem 7, consequences.** -/
theorem theorem7_consequences (h : T7i) :
    AltII ∧ (∃ Y, IsSub BX Y ∧ Y ≠ Xs ∧ DD '' Y ⊆ Y) ∧
      ∃ μ ∈ MX, freq μ ≠ 1 / 2 := by
  obtain ⟨Z, p, hp, hm, -, hX, hZ⟩ := (theorem7.out 1 4).1 h
  have h1 := not_noSub hp hZ hX
  refine ⟨?_, ?_, exists_unbalanced hp hm hZ hX⟩
  · by_contra h2
    exact h1 (noSub_of_altI (altI_iff_not_altII.2 h2))
  · rw [NoSub] at h1
    push Not at h1
    obtain ⟨Y, h1, h2, h3⟩ := h1
    exact ⟨Y, h1, h3, h2⟩

/-! ### Growth of the key counts -/

lemma Jc_le (C : ℕ) : Jc C ≤ (2 * C + 2) ^ (2 * C + 1) := by
  have h1 : Jc C ≤ ∑ _r ∈ Finset.Icc 1 C, (2 * C + 2) ^ (2 * C) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr := (Finset.mem_Icc.1 hr).2
    calc (4 * (r + 1) ^ 2) ^ r ≤ ((2 * C + 2) ^ 2) ^ r := by
          refine Nat.pow_le_pow_left ?_ r
          have := Nat.pow_le_pow_left (show 2 * (r + 1) ≤ 2 * C + 2 by omega) 2
          calc 4 * (r + 1) ^ 2 = (2 * (r + 1)) ^ 2 := by ring
            _ ≤ _ := this
      _ = (2 * C + 2) ^ (2 * r) := by rw [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at h1
  refine h1.trans ?_
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- **Theorem 7, the growth of the key counts**: if `X` contains no LR point, every `x ∈ X` has
`max_{h ≤ n} |K_h(x)| ≥ (1/4) log n / log log n` for `n ≥ 81`. -/
theorem theorem7_growth (h : ¬ T7i) {x : ℤ → Bool} (hx : x ∈ Xs) {n : ℕ} (hn : 81 ≤ n) :
    ∃ k ≤ n, 1 / 4 * (Real.log n / Real.log (Real.log n)) ≤ (K k x).ncard := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set L := Real.log n with hL
  have hL4 : 4 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hn0]
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [h1]
    calc Real.exp 1 ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h2 4
      _ = ((81 : ℕ) : ℝ) := by norm_num
      _ ≤ n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  set M := Real.log L with hM
  have hM1 : 1 ≤ M := by
    rw [hM, Real.le_log_iff_exp_le hL0]; linarith [Real.exp_one_lt_d9]
  have hM2 : M < L / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < L / 2 by linarith)
    rw [Real.log_div hL0.ne' two_ne_zero] at h1
    linarith [Real.log_two_lt_d9]
  have hM0 : 0 < M := by linarith
  set c := 1 / 4 * (L / M) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcM : c * M = L / 4 := by rw [hc]; field_simp
  have hcL : c ≤ L / 4 := by nlinarith
  set C := ⌊c⌋₊ with hC
  have hCc : (C : ℝ) ≤ c := Nat.floor_le hc0
  have hJ : Jc C < n := by
    refine (Jc_le C).trans_lt ?_
    have h1 : (0 : ℝ) < 2 * C + 2 := by positivity
    have h2 : Real.log ((2 * C + 2 : ℝ) ^ (2 * C + 1)) < Real.log n := by
      rw [Real.log_pow]
      push_cast
      have h3 : Real.log (2 * C + 2) ≤ M := Real.log_le_log h1 (by linarith)
      calc (2 * (C : ℝ) + 1) * Real.log (2 * C + 2) ≤ (2 * C + 1) * M :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (2 * c + 1) * M := by gcongr
        _ < L := by nlinarith
    have h4 := (Real.log_lt_log_iff (by positivity) hn0).1 h2
    exact_mod_cast h4
  by_contra! hcon
  refine h ((theorem7.out 1 3).2 (exists_cycle hx (C₀ := C) (n := n) (fun k hk => ?_) hJ))
  exact Nat.le_floor (hcon k hk).le

end DZ
end Kol
