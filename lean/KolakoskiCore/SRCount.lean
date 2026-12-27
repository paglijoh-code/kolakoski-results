import KolakoskiCore.SRPresc

/-!
# Theorem 2 of `structure/self-reader-barrier`: the counts

Sections 4.2 and 4.3 of the published note: births per row, items 4 and 5, all histories, and the
critical depth.
-/

namespace Kol
namespace SR

/-- The start of row `g`. -/
def R (c : ℕ → ℕ) (g : ℕ) : ℕ := it c g 2
/-- Row `g` is `I_g = [P^g 2, P^(g+1) 2)`. -/
def Row (c : ℕ → ℕ) (g : ℕ) : Finset ℕ := Finset.Ico (R c g) (R c (g + 1))
/-- The length of row `g`. -/
def Nr (c : ℕ → ℕ) (g : ℕ) : ℕ := R c (g + 1) - R c g
/-- The history of depth `n`. -/
def hist (c : ℕ → ℕ) (n i : ℕ) : Fin n → Bool := fun j => X c i j

open Classical in
/-- The histories of depth `n` that carry both seeds in row `g`. -/
noncomputable def Bth (c : ℕ → ℕ) (g n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun t =>
    (∃ i ∈ Row c g, hist c n i = t ∧ c i = 1) ∧ ∃ i ∈ Row c g, hist c n i = t ∧ c i = 2

lemma R_succ (c : ℕ → ℕ) (g : ℕ) : R c (g + 1) = P c (R c g) := it_succ c g 2

lemma R_add (c : ℕ → ℕ) (g v : ℕ) : R c (g + v) = it c v (R c g) := by
  unfold R; rw [add_comm, it_add]

section rows
variable {s : ℕ} {c : ℕ → ℕ} (h : Rd s c)
include h

lemma R_lt (g : ℕ) : R c g < R c (g + 1) ∧ 2 + g ≤ R c g := by
  have : 2 + g ≤ R c g := by
    induction g with
    | zero => exact le_rfl
    | succ g ih => rw [R_succ]; have := h.lt_P (i := R c g) (by omega); omega
  exact ⟨by rw [R_succ]; exact h.lt_P (by omega), this⟩

lemma rk_R (g : ℕ) : rk c (R c (g + 1)) = Nr c g := by rw [R_succ, rk_P h, Nr, R_succ]

lemma Nr_le (hs : 1 ≤ s) (g v : ℕ) : Nr c (g + v) ≤ (2 ^ s + 1) ^ v * Nr c g := by
  have h1 := it_add_le h hs v (R c g) (Nr c g)
  have h2 := (R_lt h g).1
  rw [show R c g + Nr c g = R c (g + 1) by unfold Nr; omega, ← R_add, ← R_add] at h1
  have : Nr c (g + v) = R c (g + 1 + v) - R c (g + v) := by
    unfold Nr; rw [show g + v + 1 = g + 1 + v by ring]
  omega

lemma Nr_ge (hs : 1 ≤ s) (g : ℕ) : Nr c g + Nr c g / (2 ^ s + 2) ≤ Nr c (g + 1) := by
  set n := Nr c g / (2 ^ s + 2) with hn
  have h0 : n * (2 ^ s + 2) ≤ Nr c g := Nat.div_mul_le_self _ _
  have h1 := it_gaps h hs 1 (R c g) n
  have h2 := (R_lt h g).1
  have h3 := P_add_ge h.pos (R c g + n * (2 ^ s + 2)) (Nr c g - n * (2 ^ s + 2))
  rw [show R c g + n * (2 ^ s + 2) + (Nr c g - n * (2 ^ s + 2)) = R c (g + 1) by
    unfold Nr at *; omega, ← R_succ] at h3
  change P c (R c g) + _ ≤ P c (R c g + _) at h1
  rw [← R_succ] at h1
  have h4 : n * (2 ^ s + 2 + 1) = n * (2 ^ s + 2) + n := by ring
  have : Nr c (g + 1) = R c (g + 1 + 1) - R c (g + 1) := rfl
  omega

/-- The births of row `p + 1` have the ranks `N_p, …, N_{p+1} - 1`. -/
lemma births {p b l v : ℕ} (hl : l < 4) (hv : v < 2) (h1 : Nr c p ≤ 8 * b)
    (h2 : 8 * b + 8 ≤ Nr c (p + 1)) :
    ∃ k, Bir c k ∧ k ∈ Row c (p + 1) ∧ rk c k = 8 * b + 2 * l + v := by
  obtain ⟨k, a1, a2, a3, a4⟩ := exists_rk c (ρ := 8 * b + 2 * l + v) (R_lt h (p + 1)).1.le
    (by rw [rk_R h]; omega) (by rw [rk_R h]; omega)
  exact ⟨k, a3, Finset.mem_Ico.2 ⟨a1, a2⟩, a4⟩

end rows

/-- The first and the last block of eight births of row `p + 1`, and their number. -/
def bl (c : ℕ → ℕ) (p : ℕ) : ℕ := Nr c p / 8 + 1
def kp (c : ℕ → ℕ) (p : ℕ) : ℕ := Nr c (p + 1) / 8 - bl c p

section counts
variable {p : Pr} (hp : Good p) {θ : ℕ → Bool} {c : ℕ → ℕ} (h : Ws p θ c) {om δ : Bool}
  (hδ : ∀ k, p.b₀ ≤ k → X c k p.D = (Gp om c k ^^ δ))
include hp h

lemma Nr_large (A : ℕ) : ∃ g0, ∀ g, g0 ≤ g → A ≤ Nr c g := by
  refine ⟨p.b₀ + A * (p.u + 3), fun g hg => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g', g = p.b₀ + g' := ⟨g - p.b₀, by omega⟩
  have h1 := R_lt h.1 p.b₀
  have h2 := tile_grow hp h (k := R c p.b₀) (by omega) A g (by omega)
  have h3 := (it_mono h.1.pos g).monotone (show R c p.b₀ + 1 ≤ R c (p.b₀ + 1) by omega)
  rw [← R_add] at h3
  rw [← R_add] at h2
  have h4 : Nr c (p.b₀ + g) = R c (p.b₀ + 1 + g) - R c (p.b₀ + g) := by
    unfold Nr; rw [show p.b₀ + g + 1 = p.b₀ + 1 + g by ring]
  have := Nat.lt_two_pow_self (n := A)
  omega

/-- **Counting births**: `κ ≥ c N_g`. -/
lemma kp_ge : ∃ C0 : ℕ, 0 < C0 ∧ ∃ q0, ∀ q, q0 ≤ q → Nr c (q + (p.D + 2)) ≤ C0 * kp c q := by
  have hs := hp.hs
  obtain ⟨q0, hq⟩ := Nr_large hp h (32 * (2 ^ p.s + 2))
  refine ⟨(2 ^ p.s + 1) ^ (p.D + 2) * (32 * (2 ^ p.s + 2)), by positivity, q0, fun q hq0 => ?_⟩
  refine (Nr_le h.1 (by omega) q _).trans ?_
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have h1 := Nr_ge h.1 (by omega) q
  have h2 := hq q hq0
  set E := 2 ^ p.s + 2 with hE
  have hEp : 0 < E := by positivity
  have h3 : 32 ≤ Nr c q / E := (Nat.le_div_iff_mul_le hEp).2 h2
  have h4 : Nr c q < E * (Nr c q / E + 1) := Nat.lt_mul_div_succ _ hEp
  have h5 : Nr c q / E + 1 ≤ 32 * kp c q := by unfold kp bl; omega
  calc Nr c q ≤ E * (Nr c q / E + 1) := h4.le
    _ ≤ E * (32 * kp c q) := Nat.mul_le_mul_left _ h5
    _ = _ := by ring

include hδ

/-- **Display (4.2)**: every block of births gives each channel with each seed. -/
lemma chan {q b l a : ℕ} (hq : p.b₀ ≤ q) (hl : l < 4) (ha : a = 1 ∨ a = 2)
    (hb : bl c q ≤ b) (hb' : b < bl c q + kp c q) :
    ∃ i ∈ Row c (q + (p.D + 2)), (∀ j, X c i j = ((em j ^^ wl om l b j) ^^ δ)) ∧ c i = a ∧
      ∃ k v, v < 2 ∧ Bir c k ∧ it c (p.D + 1) k = i ∧ rk c k = 8 * b + 2 * l + v := by
  obtain ⟨v, hv, hva⟩ : ∃ v < 2, (if (v.bodd ^^ δ) = true then 2 else 1) = a := by
    rcases ha with rfl | rfl <;> cases δ
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨0, by omega, rfl⟩
  obtain ⟨k, k1, k2, k3⟩ := births h.1 (p := q) (b := b) hl hv
    (by unfold bl at hb; omega) (by unfold kp at hb'; omega)
  obtain ⟨k4, k5⟩ := Finset.mem_Ico.1 k2
  have hk : p.b₀ ≤ k := by have := (R_lt h.1 (q + 1)).2; omega
  refine ⟨it c (p.D + 1) k, ?_, ?_, ?_, k, v, hv, k1, rfl, k3⟩
  · rw [show q + (p.D + 2) = q + 1 + (p.D + 1) by ring]
    refine Finset.mem_Ico.2 ⟨?_, ?_⟩
    · rw [R_add]; exact (it_mono h.1.pos _).monotone k4
    · rw [show q + 1 + (p.D + 1) + 1 = q + 1 + 1 + (p.D + 1) by ring, R_add]
      exact it_mono h.1.pos _ k5
  · intro j
    rw [ray h hδ k1 hk j, k3, show (8 * b + 2 * l + v) / 2 % 4 = l by omega,
      show (8 * b + 2 * l + v) / 8 = b by omega]
  · rw [seed hp h hδ k1 hk, k3, ← hva]
    have : (8 * b + 2 * l + v).bodd = v.bodd := by
      rw [show 8 * b + 2 * l + v = 2 * (4 * b + l) + v by ring]; simp
    rw [this]

open Classical in
/-- **Theorem 2, item 4.** -/
theorem item4 : ∃ C0 : ℕ, 0 < C0 ∧ ∃ g0, ∀ g, g0 ≤ g → ∃ x : ℕ → Bool, ∀ a, a = 1 ∨ a = 2 →
    Nr c g ≤ C0 * ((Row c g).filter fun i => X c i = x ∧ c i = a).card := by
  classical
  obtain ⟨C0, hC, q0, hq⟩ := kp_ge hp h
  refine ⟨C0, hC, q0 + p.b₀ + (p.D + 2), fun g hg => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, g = q + (p.D + 2) := ⟨g - (p.D + 2), by omega⟩
  refine ⟨fun j => (em j ^^ δ), fun a ha => (hq q (by omega)).trans (Nat.mul_le_mul_left _ ?_)⟩
  have key : ∀ b ∈ Finset.Ico (bl c q) (bl c q + kp c q), ∃ i ∈ Row c (q + (p.D + 2)),
      (∀ j, X c i j = ((em j ^^ wl om 0 b j) ^^ δ)) ∧ c i = a ∧
      ∃ k v, v < 2 ∧ Bir c k ∧ it c (p.D + 1) k = i ∧ rk c k = 8 * b + 2 * 0 + v := fun b hb =>
    chan hp h hδ (by omega) (by omega) ha (Finset.mem_Ico.1 hb).1 (Finset.mem_Ico.1 hb).2
  choose! f f1 f2 f3 f4 using key
  have : kp c q = (Finset.Ico (bl c q) (bl c q + kp c q)).card := by simp
  rw [this]
  refine Finset.card_le_card_of_injOn f (fun b hb => ?_) fun b hb b' hb' e => ?_
  · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨f1 b hb, ?_, f3 b hb⟩)
    funext j; rw [f2 b hb]; simp [wl]
  · obtain ⟨k, v, v1, v2, v3, v4⟩ := f4 b hb
    obtain ⟨k', v', w1, w2, w3, w4⟩ := f4 b' hb'
    have := (it_mono h.1.pos _).injective (v3.trans (e.trans w3.symm))
    subst this; omega

lemma mem_Bth {q b l n : ℕ} (hq : p.b₀ ≤ q) (hl : l < 4)
    (hb : bl c q ≤ b) (hb' : b < bl c q + kp c q) :
    (fun j : Fin n => ((em j ^^ wl om l b j) ^^ δ)) ∈ Bth c (q + (p.D + 2)) n := by
  classical
  obtain ⟨i, i1, i2, i3, -⟩ := chan hp h hδ hq hl (Or.inl rfl) hb hb'
  obtain ⟨i', j1, j2, j3, -⟩ := chan hp h hδ hq hl (Or.inr rfl) hb hb'
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, i1, funext fun j => i2 j, i3⟩,
    i', j1, funext fun j => j2 j, j3⟩

omit hp h hδ in
lemma testBit_inj {n B r r' : ℕ} (hr : r < 2 ^ n) (hr' : r' < 2 ^ n)
    (e : ∀ j < n, (B + r).testBit j = (B + r').testBit j) : r = r' := by
  have h1 : (B + r) % 2 ^ n = (B + r') % 2 ^ n := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < n
    · simp [hj, e j hj]
    · simp [hj]
  have h2 : r ≡ r' [MOD 2 ^ n] := Nat.ModEq.add_left_cancel' B h1
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h2

/-- **Theorem 2, all histories.** -/
theorem all_hist (hom : om = false) : ∃ C0 : ℕ, 0 < C0 ∧ ∃ g0, ∀ g, g0 ≤ g → ∀ n,
    min (2 ^ n) (Nr c g / C0) ≤ (Bth c g n).card := by
  classical
  subst hom
  obtain ⟨C0, hC, q0, hq⟩ := kp_ge hp h
  refine ⟨C0, hC, q0 + p.b₀ + (p.D + 2), fun g hg n => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, g = q + (p.D + 2) := ⟨g - (p.D + 2), by omega⟩
  have h1 : Nr c (q + (p.D + 2)) / C0 ≤ kp c q := Nat.div_le_of_le_mul (hq q (by omega))
  refine (min_le_min_left _ h1).trans ?_
  rw [← Finset.card_range (min (2 ^ n) (kp c q))]
  refine Finset.card_le_card_of_injOn
    (fun r => fun j : Fin n => ((em j ^^ wl false 1 (bl c q + r) j) ^^ δ)) (fun r hr => ?_)
    fun r hr r' hr' e => ?_
  · have := lt_min_iff.1 (Finset.mem_range.1 hr)
    exact mem_Bth hp h hδ (by omega) (by omega) (by omega) (by omega)
  · have a1 := (lt_min_iff.1 (Finset.mem_range.1 hr)).1
    have a2 := (lt_min_iff.1 (Finset.mem_range.1 hr')).1
    refine testBit_inj (B := bl c q) a1 a2 fun j hj => ?_
    have := congrFun e ⟨j, hj⟩
    simpa [wl] using this

/-- Channel 2 alone gives `2^⌈n/2⌉` histories with both seeds. -/
lemma card_chan2 {q n : ℕ} (hq : p.b₀ ≤ q) (hn : 2 ^ ((n + 1) / 2) ≤ kp c q) :
    2 ^ ((n + 1) / 2) ≤ (Bth c (q + (p.D + 2)) n).card := by
  classical
  rw [← Finset.card_range (2 ^ ((n + 1) / 2))]
  refine Finset.card_le_card_of_injOn
    (fun r => fun j : Fin n => ((em j ^^ wl om 2 (bl c q + r) j) ^^ δ)) (fun r hr => ?_)
    fun r hr r' hr' e => ?_
  · have := Finset.mem_range.1 hr
    exact mem_Bth hp h hδ hq (by omega) (by omega) (by omega)
  · refine testBit_inj (B := bl c q) (Finset.mem_range.1 hr) (Finset.mem_range.1 hr') fun j hj => ?_
    have := congrFun e ⟨2 * j, by omega⟩
    simpa [wl] using this

omit hp h hδ in
/-- `2^m` consecutive integers show every pattern of `m` low bits. -/
lemma exists_bits (B m r : ℕ) : ∃ b, B ≤ b ∧ b < B + 2 ^ m ∧
    ∀ j < m, b.testBit j = r.testBit j := by
  set M := 2 ^ m with hM
  have hpos : 0 < M := Nat.two_pow_pos m
  have h1 := Nat.div_add_mod B M
  have h2 := Nat.mod_lt B hpos
  have h3 := Nat.mod_lt r hpos
  have key : ∀ q, ∀ j < m, (M * q + r % M).testBit j = r.testBit j := by
    intro q j hj
    have e : (M * q + r % M) % M = r % M := by rw [Nat.mul_add_mod, Nat.mod_mod]
    have e2 : ((M * q + r % M) % M).testBit j = (r % M).testBit j := by rw [e]
    rw [hM, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at e2
    simpa only [hj, decide_true, Bool.true_and] using e2
  by_cases hc : B % M ≤ r % M
  · exact ⟨M * (B / M) + r % M, by omega, by omega, key _⟩
  · refine ⟨M * (B / M + 1) + r % M, ?_, ?_, key _⟩ <;> rw [mul_add, mul_one] <;> omega

/-- The bits of a history in `F₂`. -/
def toF {n : ℕ} (t : Fin n → Bool) : Fin n → ZMod 2 := fun j => if t j then 1 else 0

omit hp h hδ in
lemma bit_flip (x δ : Bool) : (if (x ^^ δ) = true then (1 : ZMod 2) else 0) + 1 =
    if ((x ^^ true) ^^ δ) = true then 1 else 0 := by
  cases x <;> cases δ <;> decide

/-- **Channels 2 and 3**: full affine span once `2^⌈n/2⌉ ≤ κ`. -/
lemma span_top {q n : ℕ} (hq : p.b₀ ≤ q) (hn : 2 ^ ((n + 1) / 2) ≤ kp c q) :
    affineSpan (ZMod 2) (toF '' (Bth c (q + (p.D + 2)) n : Set (Fin n → Bool))) = ⊤ := by
  classical
  set m := (n + 1) / 2 with hm
  set S := toF '' (Bth c (q + (p.D + 2)) n : Set (Fin n → Bool)) with hS
  have mem : ∀ l < 4, ∀ r : ℕ, ∃ b, (∀ j < m, b.testBit j = r.testBit j) ∧
      toF (fun j : Fin n => ((em j ^^ wl om l b j) ^^ δ)) ∈ S := by
    intro l hl r
    obtain ⟨b, b1, b2, b3⟩ := exists_bits (bl c q) m r
    exact ⟨b, b3, Set.mem_image_of_mem _ (mem_Bth hp h hδ hq hl b1 (by omega))⟩
  set τ : Fin n → ZMod 2 := toF fun j : Fin n => (em j ^^ δ) with hτ
  have h0 : τ ∈ S := by
    obtain ⟨b, b1, b2⟩ := mem 2 (by omega) 0
    convert b2 using 3 with j
    have : wl om 2 b j = false := by
      unfold wl; have := b1 (j / 2) (by have := j.2; omega); simp [this]
    rw [this]; simp
  have h1 : ∀ i : Fin n, τ + Pi.single i 1 ∈ S := by
    intro i
    obtain ⟨b, b1, b2⟩ := mem (2 + i % 2) (by omega) (2 ^ ((i : ℕ) / 2))
    convert b2 using 1
    funext j
    have hj := j.2
    have e := b1 (j / 2) (by omega)
    have hw : wl om (2 + i % 2) b j = decide (j = i) := by
      rw [Nat.testBit_two_pow] at e
      have hji : j = i ↔ (j : ℕ) = i := Fin.ext_iff
      rcases Nat.mod_two_eq_zero_or_one i with a | a <;> simp only [wl, a, e] <;>
        by_cases hh : (j : ℕ) = i
      · simp [hji, hh, a]
      · have : ¬ ((j : ℕ) % 2 = 0 ∧ (i : ℕ) / 2 = j / 2) := by omega
        simpa [hji, hh] using this
      · simp [hji, hh, a]
      · have : ¬ ((j : ℕ) % 2 = 1 ∧ (i : ℕ) / 2 = j / 2) := by omega
        simpa [hji, hh] using this
    simp only [toF, hτ, Pi.add_apply, hw]
    by_cases hh : j = i
    · subst hh; rw [Pi.single_eq_same, decide_eq_true rfl]
      convert bit_flip (em j) δ
    · rw [Pi.single_eq_of_ne hh]; simp [hh]
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty _ _ _ ⟨τ, h0⟩, eq_top_iff,
    ← (Pi.basisFun (ZMod 2) (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have := vsub_mem_vectorSpan (ZMod 2) (h1 i) h0
  simpa using this

end counts

/-! ### The critical depth -/

/-- The critical depth of a row of length `N`: the least `h` with `N ≤ 2 · 3^h`. -/
noncomputable def crit (N : ℕ) : ℕ := sInf {h | N ≤ 2 * 3 ^ h}

lemma crit_spec (N : ℕ) : N ≤ 2 * 3 ^ crit N :=
  Nat.sInf_mem (s := {h | N ≤ 2 * 3 ^ h})
    ⟨N, by have := Nat.lt_pow_self (n := N) (show 1 < 3 by norm_num); show N ≤ _; omega⟩

lemma crit_lt {N h : ℕ} (hh : h < crit N) : 2 * 3 ^ h < N := by
  have := Nat.notMem_of_lt_sInf hh
  exact not_le.1 this

/-- `25 N_{g+1} = 43 N_g + O(1)`: display (4.6), last part. -/
lemma Nr_step {s : ℕ} {c : ℕ → ℕ} (h : Rd s c) {C : ℕ} (hC : ∀ y, |Ex c y| ≤ C) (g : ℕ) :
    |25 * (Nr c (g + 1) : ℤ) - 43 * Nr c g| ≤ 2 * C := by
  have h1 := hC (R c g)
  have h2 := hC (R c (g + 1))
  have a1 := (R_lt h g).1
  have a2 := (R_lt h (g + 1)).1
  unfold Ex at h1 h2
  rw [← R_succ] at h1 h2
  unfold Nr
  rw [Nat.cast_sub a1.le, Nat.cast_sub a2.le]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

open Filter in
/-- **Section 4.3.** -/
lemma crit_late {s : ℕ} {c : ℕ → ℕ} (h : Rd s c) {C : ℕ} (hC : ∀ y, |Ex c y| ≤ C)
    (hN : ∀ A, ∃ g0, ∀ g, g0 ≤ g → A ≤ Nr c g) (C0 A : ℕ) :
    ∃ r0, ∀ r, r0 ≤ r → crit (Nr c r) ≤ r ∧ A ≤ r - crit (Nr c r) ∧
      C0 * 2 ^ ((crit (Nr c r) + 1) / 2) ≤ Nr c (r - crit (Nr c r)) := by
  set M : ℕ → ℝ := fun g => 18 * Nr c g + 2 * C with hM
  have hM0 : ∀ g, 0 ≤ M g := fun g => by simp only [hM]; positivity
  have step : ∀ g, M (g + 1) ≤ 43 / 25 * M g := by
    intro g
    have h1 := (abs_le.1 (Nr_step h hC g)).2
    have h2 : (25 * (Nr c (g + 1) : ℝ) - 43 * Nr c g) ≤ 2 * C := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ C := by positivity
    simp only [hM]; linarith
  have steps : ∀ g n, M (g + n) ≤ (43 / 25) ^ n * M g := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      calc M (g + (n + 1)) ≤ 43 / 25 * M (g + n) := step _
        _ ≤ 43 / 25 * ((43 / 25) ^ n * M g) := by linarith
        _ = _ := by ring
  have sq : ∀ n : ℕ, (2 : ℝ) ^ ((n + 1) / 2) ≤ 2 * (3 / 2) ^ n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => norm_num
    | one => norm_num
    | more n ih _ =>
      rw [show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega, pow_succ, pow_add (3 / 2 : ℝ)]
      have : (0 : ℝ) < (3 / 2) ^ n := by positivity
      nlinarith
  -- growth of the two comparison powers
  have t1 : Tendsto (fun n : ℕ => (75 / 43 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have t2 : Tendsto (fun n : ℕ => (50 / 43 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨r1, hr1⟩ := eventually_atTop.1 (t1.eventually_gt_atTop (M 0))
  set C1 := C0 + 1 with hC1
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (t2.eventually_ge_atTop ((36 * C1 + 2 * C : ℝ) / 12))
  set T := ∑ g ∈ Finset.range A, Nr c g with hT
  obtain ⟨r2, hr2⟩ := hN (2 * 3 ^ (n1 + 2 * T + 2) + 1)
  refine ⟨r1 + r2, fun r hr => ?_⟩
  set n := crit (Nr c r) with hn
  have hnl : n1 + 2 * T + 2 ≤ n := by
    by_contra hc
    have a1 := hr2 r (by omega)
    have a2 := crit_spec (Nr c r)
    rw [← hn] at a2
    have a3 := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show n ≤ n1 + 2 * T + 2 by omega)
    omega
  have hnr : n ≤ r := by
    by_contra hc
    have a1 := crit_lt (N := Nr c r) (h := r) (by omega)
    have a2 : (2 * 3 ^ r : ℝ) < Nr c r := by exact_mod_cast a1
    have a3 := steps 0 r
    rw [zero_add] at a3
    have a4 : (2 * 3 ^ r : ℝ) ≤ M r := by
      simp only [hM]; have : (0 : ℝ) ≤ C := by positivity
      have : (0 : ℝ) ≤ Nr c r := by positivity
      linarith
    have a5 := hr1 r (by omega)
    have a6 : (0 : ℝ) < (43 / 25) ^ r := by positivity
    have a7 : (3 : ℝ) ^ r = (43 / 25) ^ r * (75 / 43) ^ r := by rw [← mul_pow]; norm_num
    have a8 : (0 : ℝ) < 3 ^ r := by positivity
    nlinarith
  have main : C1 * 2 ^ ((n + 1) / 2) ≤ Nr c (r - n) := by
    have a1 := crit_lt (N := Nr c r) (h := n - 1) (by omega)
    have a2 : (2 * 3 ^ (n - 1) : ℝ) < Nr c r := by exact_mod_cast a1
    have a3 := steps (r - n) n
    rw [show r - n + n = r by omega] at a3
    have a4 : (3 : ℝ) ^ n = 3 * 3 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have a5 : (3 : ℝ) ^ n = (43 / 25) ^ n * (75 / 43) ^ n := by rw [← mul_pow]; norm_num
    have a6 : (0 : ℝ) < (43 / 25) ^ n := by positivity
    have a7 : 12 * (3 : ℝ) ^ n ≤ M r := by
      simp only [hM]; have : (0 : ℝ) ≤ C := by positivity
      linarith
    have a8 : 12 * (75 / 43 : ℝ) ^ n ≤ M (r - n) := by
      refine le_of_mul_le_mul_left ?_ a6
      calc _ = 12 * (3 : ℝ) ^ n := by rw [a5]; ring
        _ ≤ _ := a7.trans a3
    have a9 := hn1 n (by omega)
    have b1 : (75 / 43 : ℝ) ^ n = (3 / 2) ^ n * (50 / 43) ^ n := by rw [← mul_pow]; norm_num
    have b2 : (1 : ℝ) ≤ (3 / 2) ^ n := one_le_pow₀ (by norm_num)
    have b3 : (3 / 2 : ℝ) ^ n * (36 * C1 + 2 * C) ≤ M (r - n) := by
      refine le_trans ?_ a8
      rw [b1]
      have := mul_le_mul_of_nonneg_left a9 (show (0 : ℝ) ≤ 12 * (3 / 2) ^ n by positivity)
      calc _ = 12 * (3 / 2 : ℝ) ^ n * ((36 * C1 + 2 * C) / 12) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have b4 : (C1 : ℝ) * 2 ^ ((n + 1) / 2) ≤ C1 * (2 * (3 / 2) ^ n) :=
      mul_le_mul_of_nonneg_left (sq n) (by positivity)
    have b5 : (0 : ℝ) ≤ C := by positivity
    have b6 : (C1 : ℝ) * 2 ^ ((n + 1) / 2) ≤ Nr c (r - n) := by
      simp only [hM] at b3; nlinarith
    exact_mod_cast b6
  refine ⟨hnr, ?_, le_trans (Nat.mul_le_mul_right _ (by omega)) main⟩
  by_contra hc
  have a1 : Nr c (r - n) ≤ T :=
    Finset.single_le_sum (f := fun g => Nr c g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have a2 := Nat.lt_two_pow_self (n := (n + 1) / 2)
  have a3 : 2 ^ ((n + 1) / 2) ≤ C1 * 2 ^ ((n + 1) / 2) := Nat.le_mul_of_pos_left _ (by omega)
  omega

section final
variable {p : Pr} (hp : Bal p) {θ : ℕ → Bool} {c : ℕ → ℕ} (h : Ws p θ c) {om δ : Bool}
  (hδ : ∀ k, p.b₀ ≤ k → X c k p.D = (Gp om c k ^^ δ))
include hp h hδ

/-- **Theorem 2, item 5**, and the last statement of the omission option. -/
theorem item5 : ∃ r0, ∀ r, r0 ≤ r → ∀ n, n = crit (Nr c r) → n ≤ r ∧
    affineSpan (ZMod 2) (toF '' (Bth c (r - n) n : Set (Fin n → Bool))) = ⊤ ∧
    2 ^ ((n + 1) / 2) ≤ (Bth c (r - n) n).card := by
  obtain ⟨C, hC⟩ := balance hp h
  obtain ⟨C0, hC0, q0, hq⟩ := kp_ge hp.toGood h
  obtain ⟨r0, hr⟩ := crit_late h.1 hC (Nr_large hp.toGood h) C0 (q0 + p.b₀ + (p.D + 2))
  refine ⟨r0, fun r hr0 n hn => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hr r hr0
  rw [← hn] at a1 a2 a3
  obtain ⟨q, hqe⟩ : ∃ q, r - n = q + (p.D + 2) := ⟨r - n - (p.D + 2), by omega⟩
  rw [hqe] at a3 ⊢
  have a4 : 2 ^ ((n + 1) / 2) ≤ kp c q :=
    Nat.le_of_mul_le_mul_left (a3.trans (hq q (by omega))) hC0
  exact ⟨a1, span_top hp.toGood h hδ (by omega) a4, card_chan2 hp.toGood h hδ (by omega) a4⟩

end final

end SR
end Kol
