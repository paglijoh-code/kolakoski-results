import KolakoskiCore.SRThm1
import KolakoskiCore.SRCplx

/-!
# Theorem 2 of the self-reader barrier

The packaged Theorem 2 of the published note `structure/self-reader-barrier`. One word with the
balancing policy switched on satisfies items 1 to 5, one of the two additions (all histories,
omission) and the polynomial-complexity option.
-/

namespace Kol
namespace SR

/-- With the balancing policy the exceptional runs and letters have density `O(1/2^s)`. -/
lemma sparse_bal {p : Pr} (hp : Bal p) {θ : ℕ → Bool} {c : ℕ → ℕ} (h : Ws p θ c) {ε : ℝ}
    (hε : 2 ≤ ε * 2 ^ p.s) :
    BanachLE {i | c (P c i) = 2 ^ p.s + 1} ε ∧ BanachLE {i | c i = 2 ^ p.s + 1} ε := by
  classical
  obtain ⟨C, hC⟩ := balance hp h
  have hq : (1 : ℝ) ≤ 2 ^ p.s := one_le_pow₀ (by norm_num)
  have hκ : (0 : ℝ) ≤ kap p c := by
    have : (0 : ℤ) ≤ kap p c := by unfold kap; positivity
    exact_mod_cast this
  have let1 : ∀ x y, x ≤ y → 5 * 2 ^ p.s * (nQ p.s c x y : ℝ) ≤ 4 * ((y : ℝ) - x) + 5 * kap p c :=
    fun x y hxy => by exact_mod_cast I1_all hp h y x y hxy le_rfl
  constructor
  · refine ⟨2 * C + kap p c, fun x M => ?_⟩
    have hle := P_mono h.1.pos (show x ≤ x + M by omega)
    have h1 : ((Finset.Ico x (x + M)).filter fun i => i ∈ {i | c (P c i) = 2 ^ p.s + 1}).card ≤
        nQ p.s c (P c x) (P c (x + M)) := by
      unfold nQ
      refine Finset.card_le_card_of_injOn (P c) (fun i hi => ?_)
        ((P_strictMono h.1.pos).injective.injOn)
      obtain ⟨a, b⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
      rw [Finset.mem_Ico] at a
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2
        ⟨P_mono h.1.pos a.1, P_strictMono h.1.pos a.2⟩, b⟩)
    have h2 := let1 _ _ hle
    have h3 : 25 * ((P c (x + M) : ℝ) - P c x) ≤ 43 * M + 2 * C := by
      have a1 := abs_le.1 (hC x); have a2 := abs_le.1 (hC (x + M))
      unfold Ex at a1 a2; push_cast at a1 a2
      have : 25 * ((P c (x + M) : ℤ) - P c x) ≤ 43 * M + 2 * C := by linarith [a1.1, a2.2]
      exact_mod_cast this
    set N := ((Finset.Ico x (x + M)).filter fun i => i ∈ {i | c (P c i) = 2 ^ p.s + 1}).card with hN
    have h4 : (N : ℝ) ≤ nQ p.s c (P c x) (P c (x + M)) := by exact_mod_cast h1
    have hC0 : (0 : ℝ) ≤ C := by positivity
    have hM : (0 : ℝ) ≤ M := by positivity
    have h5 : 2 ^ p.s * (N : ℝ) ≤ 2 ^ p.s * (ε * M + (2 * C + kap p c)) := by
      have b1 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 5 * 2 ^ p.s by positivity)
      have b2 := mul_le_mul_of_nonneg_right hε hM
      have b3 := mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ 2 * C + kap p c by linarith)
      nlinarith
    have := le_of_mul_le_mul_left h5 (by positivity)
    convert this
  · refine ⟨kap p c, fun x M => ?_⟩
    have h2 := let1 x (x + M) (by omega)
    push_cast at h2
    have hM : (0 : ℝ) ≤ M := by positivity
    have h5 : 2 ^ p.s * (nQ p.s c x (x + M) : ℝ) ≤ 2 ^ p.s * (ε * M + kap p c) := by
      have b2 := mul_le_mul_of_nonneg_right hε hM
      have b3 := mul_le_mul_of_nonneg_right hq hκ
      nlinarith
    have := le_of_mul_le_mul_left h5 (by positivity)
    unfold nQ at this
    convert this

/-- **Theorem 2 (linearly many opposite seeds).** For every prefix length `n` of `K`, depth `n₀`
and `ε > 0`, and for either choice of `om`, there are `s` with `2 s + 1 ≥ n₀` and a self-reader `c`
over `{1, 2, 2^s + 1}` with:

1. the prescribed prefix and the binary crossing rule of `K` on the first `n₀` bits at every cut;
2. exceptional runs and exceptional letters of upper Banach density at most `ε`;
3. no eventually periodic ray `X(i)`, `i ≥ 2`;
4. in every late row at least `N_g / C₀` cuts of seed 1 and as many of seed 2 on one infinite ray;
5. at the critical depth `n` of every late terminal row, histories with both seeds that span
   `F₂ⁿ` affinely, at least `2^⌈n/2⌉` of them;

* (all histories, `om = false`) at every depth at least `min (2^n) ⌊N_g / C₀⌋` histories carrying
  both seeds;
* (omission, `om = true`) a block `1^a 0` that occurs in no ray;
* (polynomial complexity, in both cases) at most `A (l + 1)^B` factors of length `l`, and
  `N_{g+1} = (43/25) N_g + O(1)`. -/
theorem thm2 (n n₀ : ℕ) (ε : ℝ) (hε : 0 < ε) (om : Bool) :
    ∃ s c, 3 ≤ s ∧ n₀ ≤ 2 * s + 1 ∧ Rd s c ∧
      -- 1
      (∀ y < n, c y = K y) ∧
      (∀ i, ∀ m < n₀, X c (i + 1) m = g (if c i = 2 then 2 else 1) (X c i) m) ∧
      -- 2
      BanachLE {i | c (P c i) = 2 ^ s + 1} ε ∧ BanachLE {i | c i = 2 ^ s + 1} ε ∧
      -- 3
      (∀ i, 2 ≤ i → ¬ ∃ q M, 0 < q ∧ ∀ m, M ≤ m → X c i (m + q) = X c i m) ∧
      -- 4
      (∃ C₀ : ℕ, 0 < C₀ ∧ ∃ g₀, ∀ r, g₀ ≤ r → ∃ x : ℕ → Bool, ∀ a, a = 1 ∨ a = 2 →
        Nr c r ≤ C₀ * {i ∈ (Row c r : Set ℕ) | X c i = x ∧ c i = a}.ncard) ∧
      -- 5
      (∃ r₀, ∀ r, r₀ ≤ r → ∀ d, d = crit (Nr c r) → d ≤ r ∧
        affineSpan (ZMod 2) (toF '' (Bth c (r - d) d : Set (Fin d → Bool))) = ⊤ ∧
        2 ^ ((d + 1) / 2) ≤ (Bth c (r - d) d).card) ∧
      -- all histories, omission
      (om = false → ∃ C₀ : ℕ, 0 < C₀ ∧ ∃ g₀, ∀ r, g₀ ≤ r → ∀ d,
        min (2 ^ d) (Nr c r / C₀) ≤ (Bth c r d).card) ∧
      (om = true → ∃ a, ∀ i m, ¬ ((∀ j < a, X c i (m + j) = true) ∧ X c i (m + a) = false)) ∧
      -- polynomial complexity and the growth of the rows
      (∃ A B : ℕ, ∀ l, (Fac c l).ncard ≤ A * (l + 1) ^ B) ∧
      ∃ C : ℕ, ∀ r, |25 * (Nr c (r + 1) : ℤ) - 43 * Nr c r| ≤ C := by
  classical
  obtain ⟨t, ht⟩ := exists_nat_ge (2 / ε)
  set s := t + n₀ + 8 with hs
  obtain ⟨p, hp, hps, hb, hu, hpol⟩ := exists_Good s n
    (100 * ((s + 1) * (2 ^ s + 2) * ((2 ^ s + 1) ^ 2 + 1))) (by omega) true
  have hB : Bal p := ⟨hp, by omega, by rw [hps]; exact hu, hpol⟩
  obtain ⟨θ, c, h, δ, hδ⟩ := programmed hp (Gp_causal p.s om)
  have hε2 : 2 ≤ ε * 2 ^ p.s := by
    rw [div_le_iff₀ hε] at ht
    have h1 : (t : ℝ) ≤ 2 ^ p.s := by
      have : t ≤ 2 ^ p.s := (Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    nlinarith
  obtain ⟨S1, S2⟩ := sparse_bal hB h hε2
  obtain ⟨C, hC⟩ := balance hB h
  refine ⟨p.s, c, hp.hs, by omega, h.1, fun y hy => prefix_K h y (by omega),
    fun i m hm => X_succ_binary h.1 i m (by omega), S1, S2, fun i hi => aperiodic h hδ hi, ?_,
    item5 hB h hδ, fun e => all_hist hp h hδ e, fun e => omits h hδ e,
    poly_complexity h hB hδ, 2 * C, fun r => by exact_mod_cast Nr_step h.1 hC r⟩
  obtain ⟨C0, h0, g0, hg⟩ := item4 hp h hδ
  refine ⟨C0, h0, g0, fun r hr => ?_⟩
  obtain ⟨x, hx⟩ := hg r hr
  refine ⟨x, fun a ha => (hx a ha).trans (le_of_eq ?_)⟩
  rw [← Set.ncard_coe_finset]
  congr 2; ext i; simp

end SR
end Kol
