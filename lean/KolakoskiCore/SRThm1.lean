import KolakoskiCore.SRBalance
import KolakoskiCore.RangeF4

/-!
# Theorem 1 of `structure/self-reader-barrier`: one deep bit, programmed
-/

namespace Kol
namespace SR

/-- The Kolakoski sequence `1, 2, 2, 1, 1, 2, …` as a sequence of integers. -/
def K (y : ℕ) : ℕ := val (k y)

lemma P_K (i : ℕ) : P K i = Kol.P i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [P_succ, ih, Kol.P_succ]; rfl

lemma K_run {i y : ℕ} (h1 : P K i ≤ y) (h2 : y < P K (i + 1)) : K y = 1 + i % 2 := by
  rw [P_K] at h1 h2
  unfold K; rw [k_run h1 h2]
  have := Nat.mod_two_of_bodd i
  cases e : i.bodd <;> simp_all [val]

lemma K_pos (y : ℕ) : 1 ≤ K y := by unfold K val; split_ifs <;> omega

lemma K_val (i : ℕ) : K (P K i) = 1 + i % 2 := K_run le_rfl (P_lt_succ K_pos i)

/-- `K` is a self-reader over `{1, 2, Q}` for every `Q`. -/
lemma K_Rd (s : ℕ) : Rd s K where
  h0 := by decide +kernel
  h1 := by decide +kernel
  pos := K_pos
  run := fun i y h1 h2 => by rw [K_run h1 h2, K_val]
  odd := fun i hi => by rw [K_val, hi]
  even := fun i hi => by left; rw [K_val, hi]

/-- Two self-readers with the same first run values have the same prefix. -/
lemma prefix_K {p : Pr} {θ : ℕ → Bool} {c : ℕ → ℕ} (h : Ws p θ c) : ∀ y < p.b₀, c y = K y := by
  have := agree h.1 (K_Rd p.s) p.b₀ fun i hi _ => by rw [h.2, dec_early _ _ _ hi, K_val]
  exact fun y hy => this y (hy.trans_le (le_P h.1.pos _))

open Classical in
/-- `S` has upper Banach density at most `ε`, with a bounded error: every interval of `M`
consecutive integers contains at most `ε M + C` elements of `S`. -/
def BanachLE (S : Set ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x M : ℕ, (((Finset.Ico x (x + M)).filter fun i => i ∈ S).card : ℝ) ≤ ε * M + C

/-- **Section 3.6**: without the balancing policy the exceptional runs and letters are sparse. -/
lemma sparse {p : Pr} (hp : Good p) (hpol : p.pol = false) {θ : ℕ → Bool} {c : ℕ → ℕ}
    (h : Ws p θ c) {ε : ℝ} (hε : 0 < ε)
    (hu : ((p.s + 1) * (2 ^ p.s + 2) * (2 ^ p.s + 1) : ℕ) ≤ ε * p.u) :
    BanachLE {i | c (P c i) = 2 ^ p.s + 1} ε ∧ BanachLE {i | c i = 2 ^ p.s + 1} ε := by
  classical
  have hs := hp.hs
  have pw := pow_ge hs
  have hcomp : ∀ i, c (P c i) = 2 ^ p.s + 1 → Cp p c i := by
    intro i hi
    have hb : p.b₀ ≤ i := by
      by_contra hb
      rw [h.2, dec_early _ _ _ (by omega)] at hi; omega
    rcases Q_cases hp h hb hi with a | a | ⟨a, -⟩
    · exact Or.inl a
    · exact Or.inr a
    · rw [hpol] at a; exact absurd a (by decide)
  have card_Cp : ∀ x M, ((Finset.Ico x (x + M)).filter fun i => Cp p c i).card ≤ cB p M := by
    intro x M; unfold Cp; convert card_comp hp h x M
  have hB : ∀ M : ℕ, ((2 ^ p.s + 1 : ℕ) : ℝ) * cB p M ≤ ε * M + (2 ^ p.s + 1 : ℕ) * C2 p := by
    intro M
    set m := M / (2 ^ p.s + 2 + p.u) with hm
    have h3 : m * (2 ^ p.s + 2 + p.u) ≤ M := Nat.div_mul_le_self _ _
    have h4 : (2 ^ p.s + 1) * cB p M =
        (p.s + 1) * (2 ^ p.s + 2) * (2 ^ p.s + 1) * m + (2 ^ p.s + 1) * C2 p := by
      unfold cB C2; rw [← hm]; ring
    have h5 : p.u * m ≤ M := by
      refine le_trans ?_ h3; rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have h6 : (((p.s + 1) * (2 ^ p.s + 2) * (2 ^ p.s + 1) : ℕ) : ℝ) * m ≤ ε * M := by
      calc _ ≤ ε * p.u * m := mul_le_mul_of_nonneg_right hu (by positivity)
        _ = ε * ((p.u * m : ℕ) : ℝ) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast h5) hε.le
    have h7 : ((2 ^ p.s + 1 : ℕ) : ℝ) * cB p M =
        (((p.s + 1) * (2 ^ p.s + 2) * (2 ^ p.s + 1) : ℕ) : ℝ) * m + (2 ^ p.s + 1 : ℕ) * C2 p := by
      exact_mod_cast h4
    rw [h7]; linarith
  have hQ1 : (1 : ℝ) ≤ (2 ^ p.s + 1 : ℕ) := by exact_mod_cast Nat.le_add_left _ _
  constructor
  · refine ⟨(2 ^ p.s + 1 : ℕ) * C2 p, fun x M => le_trans ?_ (hB M)⟩
    have h1 : ((Finset.Ico x (x + M)).filter fun i => i ∈ {i | c (P c i) = 2 ^ p.s + 1}).card ≤
        cB p M := (Finset.card_le_card fun i hi => by
          obtain ⟨a, b⟩ := Finset.mem_filter.1 hi
          exact Finset.mem_filter.2 ⟨a, hcomp i b⟩).trans (card_Cp x M)
    have h2 : (0 : ℝ) ≤ cB p M := by positivity
    calc _ ≤ (cB p M : ℝ) := Nat.cast_le.2 (by convert h1)
      _ ≤ _ := by nlinarith
  · refine ⟨ε + (2 ^ p.s + 1 : ℕ) * C2 p, fun x M => ?_⟩
    obtain ⟨l, hl⟩ := card_letters h.1 (by omega) x (x + M) (Cp p c)
    have h1 := hl ((Finset.Ico x (x + M)).filter fun i => i ∈ {i | c i = 2 ^ p.s + 1})
      (fun z hz => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hz
        obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 a
        obtain ⟨i, -, i1, i2⟩ := exists_par h.1.pos z
        exact ⟨a1, a2, i, i1, i2, hcomp i (by rw [← h.1.run i z i1 i2]; exact b)⟩)
      ((Finset.Ico l (l + (x + M - x) + 1)).filter fun i => Cp p c i)
      fun i hi hc => Finset.mem_filter.2 ⟨hi, hc⟩
    rw [show l + (x + M - x) + 1 = l + (M + 1) by omega] at h1
    have h2 := h1.trans (Nat.mul_le_mul_left _ (card_Cp l (M + 1)))
    have h3 := hB (M + 1)
    refine le_trans (b := (((2 ^ p.s + 1) * cB p (M + 1) : ℕ) : ℝ)) (Nat.cast_le.2 (by convert h2)) ?_
    push_cast at h3 ⊢; linarith

/-- Good parameters exist, with `u` as large as we like. -/
lemma exists_Good (s b v : ℕ) (hs : 3 ≤ s) (pol : Bool) :
    ∃ p : Pr, Good p ∧ p.s = s ∧ b ≤ p.b₀ ∧ v ≤ p.u ∧ p.pol = pol := by
  set u := v + (2 ^ s + 2) * ((2 ^ s + 1) * (2 ^ s + 5)) + 1 with hu
  refine ⟨⟨s, u, (2 ^ s + 1) ^ (u - 1) * (2 ^ s + 3) * (u + 3), b + 2, pol⟩,
    ⟨hs, by simp, ?_, le_rfl⟩, rfl, by simp, ?_, rfl⟩
  · show (2 ^ s + 2) * ((2 ^ s + 1) * (2 ^ s + 5)) ≤ u - 1; omega
  · show v ≤ u; omega

/-- **Theorem 1.** For every `s ≥ 3` (with `Q = 2^s + 1`, `H = 2s + 2`), every prefix length `n`
of `K` and every `ε > 0` there are `D > H` and a threshold `b` such that every causal rule `G` is
programmed at depth `D` by a self-reader `c` over `{1, 2, Q}` that agrees with `K` on `n` letters:
display (1.2) at every cut `≥ b`, display (1.3) at every birth `≥ b`, the binary crossing rule of
`K` on the first `H - 1` bits at every cut, and exceptional runs and letters of upper Banach
density at most `ε`. `Causal` lets `G k` depend on all letters left of `P (k + 1)`; these include
the rows containing `k` and `k + 1`. -/
theorem thm1 (s : ℕ) (hs : 3 ≤ s) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D b, 2 * s + 2 < D ∧ ∀ G : (ℕ → ℕ) → ℕ → Bool, Causal s G →
      ∃ c, Rd s c ∧ (∀ y < n, c y = K y) ∧
        (∃ δ : Bool, ∀ k, b ≤ k → X c k D = (G c k ^^ δ)) ∧
        (∀ k, b ≤ k → Bir c k → c (it c (D + 1) k) = 1 + it c D k % 2) ∧
        (∀ i, ∀ m < 2 * s + 1, X c (i + 1) m = g (if c i = 2 then 2 else 1) (X c i) m) ∧
        BanachLE {i | c (P c i) = 2 ^ s + 1} ε ∧ BanachLE {i | c i = 2 ^ s + 1} ε := by
  obtain ⟨v, hv⟩ := exists_nat_ge (((s + 1) * (2 ^ s + 2) * (2 ^ s + 1) : ℕ) / ε)
  obtain ⟨p, hp, rfl, hb, hu, hpol⟩ := exists_Good s n v hs false
  refine ⟨p.D, p.b₀, ?_, fun G hG => ?_⟩
  · have := hp.d1; have := hp.dd; unfold Pr.D; omega
  obtain ⟨θ, c, h, hδ⟩ := programmed hp hG
  refine ⟨c, h.1, fun y hy => prefix_K h y (by omega), hδ, fun k hk hB => seed_eq hp h hk hB,
    fun i => X_succ_binary h.1 i, sparse hp hpol h hε ?_⟩
  rw [div_le_iff₀ hε] at hv
  refine hv.trans ?_
  rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hε.le

end SR
end Kol
