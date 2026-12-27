import KolakoskiCore.SRThm1

/-!
# The prescription of Theorem 2 and its rays

Sections 4.1, 4.2 and 4.4 of the published note `structure/self-reader-barrier`. Births are ranked
along the whole word instead of row by row, and the mask is indexed by the age: the births of one
row have consecutive ranks, which is all the counting needs.
-/

namespace Kol
namespace SR

/-! ### The mask and the channels -/

open Classical in
/-- `z_l = 1` exactly when `l` is a positive power of two. -/
noncomputable def zz (l : ℕ) : Bool := decide (∃ a, l = 2 ^ (a + 1))
/-- `f_{2l} = z_l`, `f_{2l+1} = 1 - z_l`. -/
noncomputable def ff (t : ℕ) : Bool := if t % 2 = 0 then zz (t / 2) else !zz (t / 2)
/-- The mask `e_{2t} = e_{2t+1} = f_t`. -/
noncomputable def em (j : ℕ) : Bool := ff (j / 2)

/-- The four channels; `om = true` is the omission version. -/
def wl (om : Bool) (l b j : ℕ) : Bool :=
  if l = 1 then !om && b.testBit j
  else if l = 2 then decide (j % 2 = 0) && b.testBit (j / 2)
  else if l = 3 then decide (j % 2 = 1) && b.testBit (j / 2)
  else false

/-- The prescribed bit at age `j` over the birth of rank `ρ` (display (4.1)). -/
noncomputable def gv (om : Bool) (ρ : ℕ) : ℕ → Bool
  | 0 => ρ.bodd
  | j + 1 => em j ^^ wl om (ρ / 2 % 4) (ρ / 8) j

lemma wl_tail (om : Bool) (l b : ℕ) {j : ℕ} (hj : 2 * b ≤ j) : wl om l b j = false := by
  have h1 : ∀ i, b ≤ i → b.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (hi.trans_lt Nat.lt_two_pow_self)
  unfold wl; rw [h1 j (by omega), h1 (j / 2) (by omega)]; simp

lemma em_four (l : ℕ) : em (4 * l) = zz l := by
  unfold em ff; rw [show 4 * l / 2 = 2 * l by omega]; simp

/-- The mask is not eventually periodic. -/
lemma em_aper {q M : ℕ} (hq : 0 < q) (h : ∀ m, M ≤ m → em (m + q) = em m) : False := by
  have h4 : ∀ m, M ≤ m → em (m + 4 * q) = em m := fun m hm => by
    rw [show m + 4 * q = m + q + q + q + q by ring, h _ (by omega), h _ (by omega),
      h _ (by omega), h _ hm]
  set a := M + q with ha
  have l1 : a < 2 ^ a := Nat.lt_two_pow_self
  have h5 := h4 (4 * 2 ^ (a + 1)) (by rw [pow_succ]; omega)
  rw [show 4 * 2 ^ (a + 1) + 4 * q = 4 * (2 ^ (a + 1) + q) by ring, em_four, em_four] at h5
  have h6 : zz (2 ^ (a + 1)) = true := by simp only [zz, decide_eq_true_eq]; exact ⟨a, rfl⟩
  rw [h6] at h5
  simp only [zz, decide_eq_true_eq] at h5
  obtain ⟨a', h7⟩ := h5
  have h8 : a + 1 < a' + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
  have h9 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show a + 2 ≤ a' + 1 by omega)
  rw [show a + 2 = a + 1 + 1 by rfl, pow_succ 2 (a + 1), pow_succ] at h9
  rw [pow_succ 2 a] at h7
  omega

lemma ff_ne (t : ℕ) : ¬ (ff t = ff (t + 1) ∧ ff (t + 1) = ff (t + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · unfold ff at h1
    rw [ite_eq_left e, ite_eq_right (show ¬ (t + 1) % 2 = 0 by omega),
      show (t + 1) / 2 = t / 2 by omega] at h1
    cases h : zz (t / 2) <;> simp [h] at h1
  · unfold ff at h2
    rw [ite_eq_left (show (t + 1) % 2 = 0 by omega), ite_eq_right (show ¬ (t + 2) % 2 = 0 by omega),
      show (t + 2) / 2 = (t + 1) / 2 by omega] at h2
    cases h : zz ((t + 1) / 2) <;> simp [h] at h2

/-- In the omission version no six consecutive slots carry equal bits. -/
lemma no_six (l b J : ℕ) (δ : Bool)
    (h : ∀ j < 6, ((em (J + j) ^^ wl true l b (J + j)) ^^ δ) = true) : False := by
  have key : ∀ r < 2, (∀ j, (j + r) % 2 = J % 2 → wl true l b j = false) → False := by
    intro r hr hw
    have a : ∀ i < 3, em (J + r + 2 * i) = !δ := by
      intro i hi
      have h1 := h (r + 2 * i) (by omega)
      rw [← add_assoc, hw _ (by omega)] at h1
      revert h1; cases em (J + r + 2 * i) <;> cases δ <;> decide
    have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega)
    unfold em at a0 a1 a2
    rw [show (J + r + 2 * 0) / 2 = (J + r) / 2 by omega] at a0
    rw [show (J + r + 2 * 1) / 2 = (J + r) / 2 + 1 by omega] at a1
    rw [show (J + r + 2 * 2) / 2 = (J + r) / 2 + 2 by omega] at a2
    exact ff_ne _ ⟨a0.trans a1.symm, a1.trans a2.symm⟩
  by_cases h2 : l = 2
  · refine key ((J + 1) % 2) (by omega) fun j hj => ?_
    have : ¬ j % 2 = 0 := by omega
    simp [wl, h2, this]
  by_cases h3 : l = 3
  · refine key (J % 2) (by omega) fun j hj => ?_
    have : ¬ j % 2 = 1 := by omega
    simp [wl, h3, this]
  · exact key 0 (by omega) fun j _ => by simp [wl, h2, h3]

/-! ### Ranks of births and the rule `G` -/

open Classical in
/-- The rank of a birth. -/
noncomputable def rk (c : ℕ → ℕ) (k : ℕ) : ℕ := ((Finset.range k).filter fun j => Bir c j).card

lemma rk_succ (c : ℕ → ℕ) (k : ℕ) [Decidable (Bir c k)] :
    rk c (k + 1) = rk c k + if Bir c k then 1 else 0 := by
  classical
  unfold rk
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma rk_mono (c : ℕ → ℕ) : Monotone (rk c) := by
  classical
  exact monotone_nat_of_le_succ fun k => by rw [rk_succ]; omega

lemma rk_congr {c c' : ℕ → ℕ} {n : ℕ} (hp : ∀ y, 1 ≤ c y) (hp' : ∀ y, 1 ≤ c' y)
    (h : ∀ y < n, c y = c' y) {k : ℕ} (hk : k ≤ n) : rk c k = rk c' k := by
  classical
  unfold rk; congr 1; apply Finset.filter_congr
  intro j hj; exact Bir_iff hp hp' h (by have := Finset.mem_range.1 hj; omega)

/-- Every rank between those of the ends is the rank of a birth. -/
lemma exists_rk (c : ℕ → ℕ) {a b ρ : ℕ} (hab : a ≤ b) (h1 : rk c a ≤ ρ) (h2 : ρ < rk c b) :
    ∃ k, a ≤ k ∧ k < b ∧ Bir c k ∧ rk c k = ρ := by
  classical
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hb ih =>
    by_cases h : ρ < rk c b
    · obtain ⟨k, k1, k2, k3⟩ := ih h; exact ⟨k, k1, by omega, k3⟩
    · rw [rk_succ] at h2
      split_ifs at h2 with hB
      · exact ⟨b, hb, by omega, hB, by omega⟩
      · omega

section base
variable {s : ℕ} {c : ℕ → ℕ} (h : Rd s c)
include h

/-- Every cut `≥ 2` lies over a birth. -/
lemma exists_base (i : ℕ) (hi : 2 ≤ i) : ∃ j k, Bir c k ∧ it c j k = i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  by_cases hB : Bir c i
  · exact ⟨0, i, hB, rfl⟩
  · obtain ⟨l, hl⟩ : ∃ l, P c l = i := by by_contra hc; exact hB ⟨hi, hc⟩
    have h2 : 2 ≤ l := by
      by_contra hc
      obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      · rw [P_zero] at hl; omega
      · rw [h.P1] at hl; omega
    obtain ⟨j, k, a, b⟩ := ih l (by have := h.lt_P h2; omega) h2
    exact ⟨j + 1, k, a, by rw [it_succ, b, hl]⟩

lemma base_unique {j j' k k' : ℕ} (hk : Bir c k) (hk' : Bir c k') (e : it c j k = it c j' k') :
    j = j' ∧ k = k' := by
  have key : ∀ {j j' k k'}, j < j' → Bir c k → it c j k = it c j' k' → False := by
    intro j j' k k' hlt hk e
    apply hk.2
    refine ⟨it c (j' - j - 1) k', ?_⟩
    apply (it_mono h.pos j).injective
    rw [e, ← it_succ, ← it_add, show j + (j' - j - 1 + 1) = j' by omega]
  rcases lt_trichotomy j j' with a | a | a
  · exact (key a hk e).elim
  · subst a; exact ⟨rfl, (it_mono h.pos j).injective e⟩
  · exact (key a hk' e.symm).elim

/-- The births below `P y`. -/
lemma rk_P (y : ℕ) : rk c (P c y) = P c y - y := by
  classical
  induction y with
  | zero => simp [rk]
  | succ y ih =>
    have hpos := h.pos y
    have key : ∀ n, n + 1 ≤ c y → rk c (P c y + (n + 1)) = rk c (P c y) + n := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [zero_add, rk_succ, ite_eq_right, add_zero]
        exact fun hB => hB.2 ⟨y, rfl⟩
      | succ n ihn =>
        intro hn
        rw [← add_assoc, rk_succ, ihn (by omega), ite_eq_left]
        · omega
        refine ⟨?_, ?_⟩
        · by_contra hc
          have h1 := le_P h.pos y
          have h0 : y = 0 := by omega
          rw [h0, h.h0] at hn; omega
        · rintro ⟨l, hl⟩
          have := par_unique h.pos (i := l) (j := y) (y := P c l) le_rfl (P_lt_succ h.pos l)
            (by omega) (by rw [P_succ]; omega)
          subst this; omega
    have h2 := key (c y - 1) (by omega)
    rw [show c y - 1 + 1 = c y by omega, ← P_succ, ih] at h2
    rw [h2, P_succ]
    have := le_P h.pos y; omega

end base

open Classical in
/-- The rule of display (4.1). -/
noncomputable def Gp (om : Bool) (c : ℕ → ℕ) (i : ℕ) : Bool :=
  if h : ∃ q : ℕ × ℕ, Bir c q.2 ∧ it c q.1 q.2 = i then gv om (rk c h.choose.2) h.choose.1 else false

lemma Gp_eq {s : ℕ} {c : ℕ → ℕ} (h : Rd s c) (om : Bool) {k : ℕ} (hk : Bir c k) (j : ℕ) :
    Gp om c (it c j k) = gv om (rk c k) j := by
  have hex : ∃ q : ℕ × ℕ, Bir c q.2 ∧ it c q.1 q.2 = it c j k := ⟨(j, k), hk, rfl⟩
  unfold Gp; rw [dite_eq_left hex]
  obtain ⟨a, b⟩ := hex.choose_spec
  obtain ⟨e1, e2⟩ := base_unique h a hk b
  rw [e1, e2]

lemma Gp_causal (s : ℕ) (om : Bool) : Causal s (Gp om) := by
  intro c c' h h' i hc
  have hi : i ≤ P c (i + 1) := (Nat.le_succ i).trans (le_P h.pos _)
  rcases Nat.lt_or_ge i 2 with e | e
  · have : ∀ c, Rd s c → Gp om c i = false := by
      intro c h
      unfold Gp; rw [dite_eq_right]
      rintro ⟨⟨j, k⟩, a, b⟩
      have := it_le h.pos j k
      have := a.1
      simp only at *; omega
    rw [this c h, this c' h']
  · obtain ⟨j, k, a, b⟩ := exists_base h i e
    have hki : k ≤ i := by rw [← b]; exact it_le h.pos j k
    have a' := (Bir_iff h.pos h'.pos hc (hki.trans hi)).1 a
    have b' := (it_eq_iff h.pos h'.pos hc hi j k).1 b
    have e1 := Gp_eq h om a j
    have e2 := Gp_eq h' om a' j
    rw [b] at e1; rw [b'] at e2
    rw [e1, e2, rk_congr h.pos h'.pos hc (hki.trans hi)]

/-! ### Rays -/

section rays
variable {p : Pr} (hp : Good p) {θ : ℕ → Bool} {c : ℕ → ℕ} (h : Ws p θ c) {om δ : Bool}
  (hδ : ∀ k, p.b₀ ≤ k → X c k p.D = (Gp om c k ^^ δ))
include h hδ

/-- **Display (4.2)**, the ray. -/
lemma ray {k : ℕ} (hB : Bir c k) (hk : p.b₀ ≤ k) (j : ℕ) :
    X c (it c (p.D + 1) k) j =
      ((em j ^^ wl om (rk c k / 2 % 4) (rk c k / 8) j) ^^ δ) := by
  have e : X c (it c (p.D + 1) k) j = X c (it c (j + 1) k) p.D := by
    show (it c j (it c (p.D + 1) k)).bodd = (it c p.D (it c (j + 1) k)).bodd
    rw [← it_add, ← it_add, show j + (p.D + 1) = p.D + (j + 1) by ring]
  rw [e, hδ _ (late h hk _), Gp_eq h.1 om hB]; rfl

include hp in
/-- **Display (4.2)**, the seed. -/
lemma seed {k : ℕ} (hB : Bir c k) (hk : p.b₀ ≤ k) :
    c (it c (p.D + 1) k) = if ((rk c k).bodd ^^ δ) = true then 2 else 1 := by
  rw [seed_eq hp h hk hB]
  have e := hδ k hk
  have e1 := Gp_eq h.1 om hB 0
  rw [it_zero] at e1
  rw [e1] at e
  change (it c p.D k).bodd = ((rk c k).bodd ^^ δ) at e
  rw [← e, Nat.mod_two_of_bodd]
  cases (it c p.D k).bodd <;> rfl

/-- The tail of every ray is a tail of the mask, changed by one channel. -/
lemma ray_tail {i : ℕ} (hi : 2 ≤ i) : ∃ l b J, ∀ m,
    X c i (p.D + p.b₀ + 1 + m) = ((em (J + m) ^^ wl om l b (J + m)) ^^ δ) := by
  obtain ⟨j, k, hB, rfl⟩ := exists_base h.1 i hi
  refine ⟨rk c k / 2 % 4, rk c k / 8, j + p.b₀, fun m => ?_⟩
  have e : X c (it c j k) (p.D + p.b₀ + 1 + m) = X c (it c (j + p.b₀ + m + 1) k) p.D := by
    show (it c (p.D + p.b₀ + 1 + m) (it c j k)).bodd = (it c p.D (it c (j + p.b₀ + m + 1) k)).bodd
    rw [← it_add, ← it_add]; congr 2; ring
  rw [e, hδ, Gp_eq h.1 om hB]
  · rfl
  · have : ∀ n, 2 + n ≤ it c n k := by
      intro n; induction n with
      | zero => exact hB.1
      | succ n ih =>
        rw [it_succ]; have := h.1.lt_P (i := it c n k) (by omega); omega
    have := this (j + p.b₀ + m + 1); omega

/-- **Theorem 2, item 3**: no ray of a cut `≥ 2` is eventually periodic. -/
theorem aperiodic {i : ℕ} (hi : 2 ≤ i) :
    ¬ ∃ q M, 0 < q ∧ ∀ m, M ≤ m → X c i (m + q) = X c i m := by
  rintro ⟨q, M, hq, hM⟩
  obtain ⟨l, b, J, hJ⟩ := ray_tail h hδ hi
  refine em_aper (M := J + M + 2 * b) hq fun m hm => ?_
  obtain ⟨m, rfl⟩ : ∃ m', m = J + m' := ⟨m - J, by omega⟩
  have e1 := hJ m
  have e2 := hJ (m + q)
  rw [wl_tail om l b (by omega)] at e1 e2
  have e3 := hM (p.D + p.b₀ + 1 + m) (by omega)
  rw [add_assoc _ m q, e1, e2, ← add_assoc J] at e3
  revert e3
  cases em (J + m + q) <;> cases em (J + m) <;> cases δ <;> decide

/-- **Theorem 2, omission**: a fixed block `1^a 0` occurs in no ray. -/
theorem omits (hom : om = true) : ∃ a, ∀ i m,
    ¬ ((∀ j < a, X c i (m + j) = true) ∧ X c i (m + a) = false) := by
  subst hom
  refine ⟨p.D + p.b₀ + 1 + 6, fun i m => ?_⟩
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_ge i 2 with e | e
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have : ∀ n, it c n 0 = 0 := Function.iterate_fixed (P_zero c)
      have h3 := h1 0 (by omega)
      change (it c _ 0).bodd = true at h3
      rw [this] at h3; exact absurd h3 (by decide)
    · have : ∀ n, it c n 1 = 1 := Function.iterate_fixed h.1.P1
      change (it c _ 1).bodd = false at h2
      rw [this] at h2; exact absurd h2 (by decide)
  · obtain ⟨l, b, J, hJ⟩ := ray_tail h hδ e
    refine no_six l b (J + m) δ fun j hj => ?_
    rw [add_assoc J, ← hJ, show p.D + p.b₀ + 1 + (m + j) = m + (p.D + p.b₀ + 1 + j) by ring]
    exact h1 _ (by omega)

end rays

end SR
end Kol
