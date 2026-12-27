import KolakoskiCore.SRRule

/-!
# Supply of marks, growth of tiles, and the programmed bit

Sections 3.2, 3.3, 3.5 and 3.6 of the published note `structure/self-reader-barrier`: Lemmas 3.1
and 3.2 in the form used by the row-free construction, displays (1.2), (1.3), (3.1), (3.3), and the
count of the compulsory runs of value `Q`.
-/

namespace Kol
namespace SR

@[simp] lemma it_zero (c : ℕ → ℕ) (k : ℕ) : it c 0 k = k := rfl

section rd
variable {s : ℕ} {c : ℕ → ℕ} (h : Rd s c)
include h

/-- Consecutive letters different from 2 lie in one run. -/
lemma run_of_ne_two {l i : ℕ} (h1 : P c i ≤ l) (h2 : l < P c (i + 1)) (n : ℕ)
    (hn : ∀ j, l ≤ j → j ≤ l + n → c j ≠ 2) : l + n < P c (i + 1) := by
  induction n with
  | zero => exact h2
  | succ n ih =>
    have ih := ih fun j a b => hn j a (by omega)
    by_contra hc
    have e : l + (n + 1) = P c (i + 1) := by omega
    have h3 := hn (l + n) (by omega) (by omega)
    rw [h.run i _ (by omega) ih] at h3
    rcases Nat.mod_two_eq_zero_or_one i with e' | e'
    · exact hn _ (by omega) le_rfl (by rw [e]; exact h.odd _ (by omega))
    · exact h3 (h.odd i e')

/-- Every `Q + 1` consecutive letters contain a 2. -/
lemma exists_two (hs : 1 ≤ s) (l : ℕ) : ∃ j, l ≤ j ∧ j ≤ l + (2 ^ s + 1) ∧ c j = 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨i, -, h1, h2⟩ := exists_par h.pos l
  have := run_of_ne_two h h1 h2 (2 ^ s + 1) hc
  have h3 := h.le_Q hs i
  rw [P_succ] at this; omega

/-- Even cuts with letter 2 are frequent. -/
lemma exists_even_two (hs : 1 ≤ s) (l : ℕ) :
    ∃ y, y % 2 = 0 ∧ c y = 2 ∧ P c l ≤ y ∧ y < P c (l + (2 ^ s + 4)) := by
  obtain ⟨j, h1, h2, h3⟩ := exists_two h hs (l + 1)
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hm := P_mono h.pos
  have m1 := hm (show l ≤ j by omega)
  have m2 := hm (show j + 3 ≤ l + (2 ^ s + 4) by omega)
  have e1 := P_succ c j
  have e2 := P_succ c (j + 1)
  have e3 := P_succ c (j + 2)
  have p1 := h.pos j
  have p3 := h.pos (j + 2)
  simp only [add_assoc, Nat.reduceAdd] at e1 e2 e3 m1 m2
  have two : ∀ i, i % 2 = 1 → 2 ≤ c i → ∃ y, y % 2 = 0 ∧ c y = 2 ∧ P c i ≤ y ∧ y < P c i + 2 := by
    intro i hi hc
    refine ⟨P c i + P c i % 2, by omega, ?_, by omega, by omega⟩
    rw [h.letter (by omega), h.odd i hi]
  rcases Nat.mod_two_eq_zero_or_one j with e | e
  · obtain ⟨y, a, b, d, f⟩ := two (j + 1) (by omega) (by omega)
    exact ⟨y, a, b, by omega, by omega⟩
  · rcases Nat.lt_or_ge (c j) 2 with hc | hc
    · rcases Nat.mod_two_eq_zero_or_one (P c j) with e' | e'
      · exact ⟨P c j, e', h.odd j e, by omega, by omega⟩
      · exact ⟨P c (j + 2), by omega, h.odd _ (by omega), by omega, by omega⟩
    · obtain ⟨y, a, b, d, f⟩ := two j e hc
      exact ⟨y, a, b, by omega, by omega⟩

lemma P_add_le (hs : 1 ≤ s) (x n : ℕ) : P c (x + n) ≤ P c x + (2 ^ s + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, P_succ]; have := h.le_Q hs (x + n); rw [Nat.mul_succ]; omega

lemma it_add_le (hs : 1 ≤ s) (v x n : ℕ) : it c v (x + n) ≤ it c v x + (2 ^ s + 1) ^ v * n := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [it_succ, it_succ]
    refine (P_mono h.pos ih).trans ((P_add_le h hs _ _).trans ?_)
    rw [pow_succ]; apply le_of_eq; ring

omit h in
lemma it_add_ge (hp : ∀ y, 1 ≤ c y) (v x n : ℕ) : it c v x + n ≤ it c v (x + n) := by
  induction v with
  | zero => simp
  | succ v ih => rw [it_succ, it_succ]; exact (P_add_ge hp _ _).trans (P_mono hp ih)

lemma it_gap (hs : 1 ≤ s) (v x : ℕ) :
    it c v x + (2 ^ s + 2 + v) ≤ it c v (x + (2 ^ s + 2)) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [it_succ, it_succ]
    refine le_trans ?_ (P_mono h.pos ih)
    set y := it c v x
    obtain ⟨j, h1, h2, h3⟩ := exists_two h hs y
    have a1 := P_add_ge h.pos y (j - y)
    have a2 := P_add_ge h.pos (j + 1) (y + (2 ^ s + 2 + v) - (j + 1))
    rw [show y + (j - y) = j by omega] at a1
    rw [show j + 1 + (y + (2 ^ s + 2 + v) - (j + 1)) = y + (2 ^ s + 2 + v) by omega, P_succ] at a2
    omega

lemma it_gaps (hs : 1 ≤ s) (v x n : ℕ) :
    it c v x + n * (2 ^ s + 2 + v) ≤ it c v (x + n * (2 ^ s + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := it_gap h hs v (x + n * (2 ^ s + 2))
    rw [Nat.succ_mul, Nat.succ_mul, ← add_assoc x]; omega

/-- Display (3.1): `S_v` is sparse. `T` is a set of cuts in a window of length `M`, each lying in
the `v`-tile of its own base `κ i`. -/
lemma card_tiles (hs : 1 ≤ s) (v x M : ℕ) (T : Finset ℕ) (κ : ℕ → ℕ)
    (hT : ∀ i ∈ T, x ≤ i ∧ i < x + M) (hκ : Set.InjOn κ T)
    (h1 : ∀ i ∈ T, it c v (κ i) ≤ i ∧ i < it c v (κ i + 1)) :
    T.card ≤ (2 ^ s + 2) * (M / (2 ^ s + 2 + v) + 1) + 2 := by
  classical
  have pw := Nat.two_pow_pos s
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  rw [← Finset.card_image_of_injOn hκ]
  have hne' := hne.image κ
  set k₁ := (T.image κ).min' hne' with hk₁
  set k₂ := (T.image κ).max' hne' with hk₂
  obtain ⟨i₁, hi₁, e₁⟩ := Finset.mem_image.1 ((T.image κ).min'_mem hne')
  obtain ⟨i₂, hi₂, e₂⟩ := Finset.mem_image.1 ((T.image κ).max'_mem hne')
  rw [← hk₁] at e₁; rw [← hk₂] at e₂
  have hsub : T.image κ ⊆ Finset.Icc k₁ k₂ := fun k hk =>
    Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  by_contra hc
  set q := M / (2 ^ s + 2 + v) with hq
  have hlt : M < (q + 1) * (2 ^ s + 2 + v) := by
    have := Nat.lt_mul_div_succ M (show 0 < 2 ^ s + 2 + v by omega)
    rw [hq, mul_comm]; exact this
  have a1 := it_gaps h hs v (k₁ + 1) (q + 1)
  have a2 := (it_mono h.pos v).monotone (show k₁ + 1 + (q + 1) * (2 ^ s + 2) ≤ k₂ by
    rw [mul_comm]; omega)
  have b1 := h1 i₁ hi₁; have b2 := h1 i₂ hi₂
  rw [e₁] at b1; rw [e₂] at b2
  have c1 := hT i₁ hi₁; have c2 := hT i₂ hi₂
  omega

/-- **Lemma 3.1**, row-free form: a long window contains an admissible first mark. -/
lemma exists_M0 {p : Pr} (_hps : p.s = s) (hs : 1 ≤ s)
    (hu : (2 ^ s + 2) * ((2 ^ s + 1) * (2 ^ s + 5)) ≤ p.u - 1) (a b : ℕ)
    (hab : a + (2 ^ s + 1) ^ (p.u - 1) * (2 ^ s + 3) ≤ b) : ∃ i, a ≤ i ∧ i < b ∧ M0 p c i := by
  classical
  have pw := Nat.two_pow_pos s
  set v := p.u - 1 with hv
  set Q := 2 ^ s + 1 with hQ
  have hex : ∃ x, a ≤ it c v x := ⟨a, it_le h.pos v a⟩
  set x := Nat.find hex with hx
  have x1 : a ≤ it c v x := Nat.find_spec hex
  have x2 : it c v x ≤ a + Q ^ v := by
    cases e : x with
    | zero =>
      have : it c v 0 = 0 := Function.iterate_fixed (P_zero c) v
      omega
    | succ y =>
      have h1 : it c v y < a := not_le.1 (Nat.find_min hex (by omega))
      have := it_add_le h hs v y 1; rw [mul_one, ← hQ] at this; omega
  have x3 := it_add_le h hs v x (Q + 1)
  rw [← hQ] at x3
  have x4 : a + Q ^ v + Q ^ v * (Q + 1) ≤ b := by
    refine le_trans (le_of_eq ?_) hab; rw [show 2 ^ s + 3 = Q + 2 by omega]; ring
  -- a long gap
  obtain ⟨j, hj, hg⟩ : ∃ j < Q + 1, it c v (x + j) + Q * (Q + 4) < it c v (x + (j + 1)) := by
    by_contra hc
    push Not at hc
    have : ∀ n ≤ Q + 1, it c v (x + n) ≤ it c v x + n * (Q * (Q + 4)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        intro hn; have := ih (by omega); have := hc n (by omega); rw [Nat.succ_mul]; omega
    have h1 := this _ le_rfl
    have h2 := it_gap h hs v x
    rw [show 2 ^ s + 2 = Q + 1 by omega] at h2 hu
    rw [show 2 ^ s + 5 = Q + 4 by omega] at hu
    have h3 : p.u - 1 = v := rfl
    omega
  set g₀ := it c v (x + j) with hg₀
  obtain ⟨l, -, l1, l2⟩ := exists_par h.pos g₀
  obtain ⟨y, y1, y2, y3, y4⟩ := exists_even_two h hs (l + 1)
  have l3 := P_add_le h hs (l + 1) (2 ^ s + 4)
  rw [← hQ] at l3
  have l4 := P_succ c l
  have l5 := h.le_Q hs l
  have y5 : y < g₀ + Q * (Q + 4) := by
    have : Q * (Q + 4) = Q + Q * (2 ^ s + 4) := by rw [show 2 ^ s + 4 = Q + 3 by omega]; ring
    omega
  have m1 := (it_mono h.pos v).monotone (show x + (j + 1) ≤ x + (Q + 1) by omega)
  have m2 := (it_mono h.pos v).monotone (show x ≤ x + j by omega)
  refine ⟨y, by omega, by omega, y1, y2, ?_⟩
  rintro ⟨k, hk⟩
  change it c v k = y at hk
  have a1 := (it_mono h.pos v).lt_iff_lt.1 (show it c v (x + j) < it c v k by omega)
  have a2 := (it_mono h.pos v).lt_iff_lt.1 (show it c v k < it c v (x + (j + 1)) by omega)
  omega

end rd

/-! ### Growth -/

/-- Admissible parameters. -/
structure Good (p : Pr) : Prop where
  hs : 3 ≤ p.s
  hb : 2 ≤ p.b₀
  hu : (2 ^ p.s + 2) * ((2 ^ p.s + 1) * (2 ^ p.s + 5)) ≤ p.u - 1
  hd : (2 ^ p.s + 1) ^ (p.u - 1) * (2 ^ p.s + 3) * (p.u + 3) ≤ p.d₀

namespace Good
variable {p : Pr} (hp : Good p)
include hp

lemma u1 : 1 ≤ p.u := by
  have := hp.hu
  have : 0 < (2 ^ p.s + 2) * ((2 ^ p.s + 1) * (2 ^ p.s + 5)) := by positivity
  omega
lemma d1 : p.u + 3 ≤ p.d₀ :=
  le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hp.hd
lemma dd : p.d₀ + 2 ≤ p.d := by have := hp.hs; unfold Pr.d; omega
lemma uD : p.u < p.D := by have := hp.d1; have := hp.dd; unfold Pr.D; omega
end Good

section ws
variable {p : Pr} (hp : Good p) {θ : ℕ → Bool} {c : ℕ → ℕ} (h : Ws p θ c)
include hp h

/-- The forcing rule (3.2). -/
lemma forced {i : ℕ} (hi : p.b₀ ≤ i) (hS : Sv c p.u i) (hD : ¬ Age c p.D i) : 2 ≤ c (P c i) := by
  rw [h.2 i]
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · have e1 : ¬ i % 2 = 1 := by omega
    have e2 : ¬ i < p.b₀ := by omega
    have := pow_ge hp.hs
    unfold dec; simp only [e1, e2, hS, hD, ite_true, ite_false]; omega
  · rw [dec_odd _ _ _ e]

omit hp in
lemma late {k : ℕ} (hk : p.b₀ ≤ k) (v : ℕ) : p.b₀ ≤ it c v k := hk.trans (it_le h.1.pos v k)

omit hp in
/-- A cut has at most one age. -/
lemma Age_uniq {D D' i : ℕ} (h1 : Age c D i) (h2 : Age c D' i) : D = D' := by
  have key : ∀ {D D' i}, D < D' → Age c D i → Age c D' i → False := by
    rintro D D' i hlt ⟨k, ⟨-, hk⟩, e⟩ ⟨k', -, e'⟩
    apply hk
    refine ⟨it c (D' - D - 1) k', ?_⟩
    apply (it_mono h.1.pos D).injective
    rw [e, ← it_succ, ← it_add, show D + (D' - D - 1 + 1) = D' by omega, e']
  rcases lt_trichotomy D D' with e | e | e
  · exact (key e h1 h2).elim
  · exact e
  · exact (key e h2 h1).elim

omit hp h in
lemma Age_succ {D i : ℕ} (h1 : Age c D i) : Age c (D + 1) (P c i) := by
  obtain ⟨k, hk, e⟩ := h1; exact ⟨k, hk, by rw [it_succ, e]⟩

/-- **Lemma 3.2**, first claim. -/
lemma tile_two {k : ℕ} (hk : p.b₀ ≤ k) : it c (p.u + 3) k + 2 ≤ it c (p.u + 3) (k + 1) := by
  have hpos := h.1.pos
  have grow : ∀ v, 2 ≤ c (it c v k) → it c (v + 1) k + 2 ≤ it c (v + 1) (k + 1) := by
    intro v hv
    have a1 := it_add_ge hpos v k 1
    have a2 := P_mono hpos a1
    rw [P_succ] at a2; rw [it_succ, it_succ]; omega
  have more : ∀ v, it c v k + 2 ≤ it c v (k + 1) → it c (v + 1) k + 2 ≤ it c (v + 1) (k + 1) := by
    intro v hv; rw [it_succ, it_succ]
    exact (P_add_ge hpos _ 2).trans (P_mono hpos hv)
  by_cases hD : Age c p.D (it c p.u k)
  · have h2 : ¬ Age c p.D (it c (p.u + 1) k) := fun e => by
      have := Age_uniq h e (by rw [it_succ]; exact Age_succ hD); omega
    have h3 := forced hp h (late h hk (p.u + 1)) ⟨it c 1 k, by rw [← it_add]⟩ h2
    rw [← it_succ] at h3
    exact grow _ h3
  · have h3 := forced hp h (late h hk p.u) ⟨k, rfl⟩ hD
    rw [← it_succ] at h3
    exact more _ (grow _ h3)

lemma tile_twice {k : ℕ} (hk : p.b₀ ≤ k) (n : ℕ) :
    it c (p.u + 3) k + 2 * n ≤ it c (p.u + 3) (k + n) := by
  induction n with
  | zero => simp
  | succ n ih => have := tile_two hp h (show p.b₀ ≤ k + n by omega); rw [← add_assoc]; omega

/-- **Lemma 3.2**: late tiles grow exponentially. -/
lemma tile_grow {k : ℕ} (hk : p.b₀ ≤ k) (j v : ℕ) (hv : j * (p.u + 3) ≤ v) :
    it c v k + 2 ^ j ≤ it c v (k + 1) := by
  have key : it c (j * (p.u + 3)) k + 2 ^ j ≤ it c (j * (p.u + 3)) (k + 1) := by
    clear hv
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, add_comm (j * _), it_add c _ _ k, it_add c _ _ (k + 1), pow_succ, mul_comm (2 ^ j)]
      exact (tile_twice hp h (late h hk _) _).trans ((it_mono h.1.pos _).monotone ih)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hv
  rw [it_add, it_add]
  exact (it_add_ge h.1.pos w _ _).trans ((it_mono h.1.pos _).monotone key)

/-- Every late base has its marks. -/
lemma mark_exists {k : ℕ} (hk : p.b₀ ≤ k) : ∃ i, Mk p c k 0 i := by
  classical
  have h1 := tile_grow hp h hk _ _ hp.hd
  have h2 := (Nat.lt_two_pow_self (n := (2 ^ p.s + 1) ^ (p.u - 1) * (2 ^ p.s + 3))).le
  have hex := exists_M0 h.1 (p := p) rfl (by have := hp.hs; omega) hp.hu (it c p.d₀ k)
    (it c p.d₀ (k + 1)) (by omega)
  have h3 := Nat.find_spec hex
  exact ⟨Nat.find hex, late h hk _, h3.1, h3.2.1, h3.2.2, fun j hj hj' h4 =>
    Nat.find_min hex hj ⟨hj', by omega, h4⟩⟩

/-- **Display (1.3)**: the letter over the image of depth `D + 1` of a late birth. -/
theorem seed_eq {k : ℕ} (hk : p.b₀ ≤ k) (hB : Bir c k) :
    c (it c (p.D + 1) k) = 1 + it c p.D k % 2 := by
  rw [it_succ, h.2]
  rcases Nat.mod_two_eq_zero_or_one (it c p.D k) with e | e
  · rw [e]
    have e1 : ¬ it c p.D k % 2 = 1 := by omega
    have e2 : ¬ it c p.D k < p.b₀ := by have := late h hk p.D; omega
    have e3 : Sv c p.u (it c p.D k) :=
      ⟨it c (p.D - p.u) k, by rw [← it_add, show p.u + (p.D - p.u) = p.D by have := hp.uD; omega]⟩
    have e4 : Age c p.D (it c p.D k) := ⟨k, hB, rfl⟩
    unfold dec; simp only [e1, e2, e3, e4, ite_true, ite_false]
  · rw [dec_odd _ _ _ e, e]

/-- The runs of value `Q`. -/
lemma Q_cases {i : ℕ} (hi : p.b₀ ≤ i) (hQ : c (P c i) = 2 ^ p.s + 1) :
    Sv c p.u i ∨ (∃ t ≤ p.s - 1, ∃ k, Mk p c k t i) ∨
      (p.pol = true ∧ c i ≤ 2 ∧ Za p c i < 0 ∧ i % 2 = 0) := by
  have := pow_ge hp.hs
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3⟩ := hc
  rw [h.2] at hQ
  have a1 : ¬ i % 2 = 1 := fun e => by rw [dec_odd _ _ _ e] at hQ; omega
  have a2 : ¬ i < p.b₀ := by omega
  have a3 : ¬ ∃ k t, t + 3 ≤ p.s ∧ Mk p c k t i := by
    rintro ⟨k, t, ht, hm⟩; exact h2 t (by omega) k hm
  have a4 : ¬ ∃ k, Mk p c k (p.s - 2) i := by rintro ⟨k, hm⟩; exact h2 _ (by omega) k hm
  have a5 : ¬ ∃ k, Mk p c k (p.s - 1) i := by rintro ⟨k, hm⟩; exact h2 _ (by omega) k hm
  have a6 : ¬ (p.pol = true ∧ c i ≤ 2 ∧ Za p c i < 0) := by
    rintro ⟨b1, b2, b3⟩; exact h3 b1 b2 b3 (by omega)
  unfold dec at hQ; simp only [a1, a2, h1, a3, a4, a5, a6, ite_false] at hQ
  omega

/-- The bound for the compulsory runs in a window of `M` run indices. -/
def cB (p : Pr) (M : ℕ) : ℕ := (p.s + 1) * ((2 ^ p.s + 2) * (M / (2 ^ p.s + 2 + p.u) + 1) + 2)

open Classical in
/-- Section 3.6: the forced and the marked runs are sparse. -/
lemma card_comp (x M : ℕ) :
    ((Finset.Ico x (x + M)).filter fun i =>
      Sv c p.u i ∨ ∃ t ≤ p.s - 1, ∃ k, Mk p c k t i).card ≤ cB p M := by
  have hs := hp.hs
  have hpos := h.1.pos
  set B := (2 ^ p.s + 2) * (M / (2 ^ p.s + 2 + p.u) + 1) + 2 with hB
  have b1 : ((Finset.Ico x (x + M)).filter fun i => Sv c p.u i).card ≤ B := by
    refine card_tiles h.1 (by omega) p.u x M _ (fun i => if e : Sv c p.u i then e.choose else 0)
      (fun i hi => by simpa using (Finset.mem_filter.1 hi).1) ?_ ?_
    · intro i hi j hj e
      have hi := (Finset.mem_filter.1 hi).2; have hj := (Finset.mem_filter.1 hj).2
      simp only [hi, hj, dite_true] at e
      rw [← hi.choose_spec, ← hj.choose_spec, e]
    · intro i hi
      have hi := (Finset.mem_filter.1 hi).2
      simp only [hi, dite_true]
      refine ⟨hi.choose_spec.le, ?_⟩
      conv_lhs => rw [← hi.choose_spec]
      exact it_mono hpos _ (Nat.lt_succ_self _)
  have b2 : ∀ t ≤ p.s - 1,
      ((Finset.Ico x (x + M)).filter fun i => ∃ k, Mk p c k t i).card ≤ B := by
    intro t ht
    have : ((Finset.Ico x (x + M)).filter fun i => ∃ k, Mk p c k t i).card ≤
        (2 ^ p.s + 2) * (M / (2 ^ p.s + 2 + (p.d₀ + t)) + 1) + 2 := by
      refine card_tiles h.1 (by omega) (p.d₀ + t) x M _
        (fun i => if e : ∃ k, Mk p c k t i then e.choose else 0)
        (fun i hi => by simpa using (Finset.mem_filter.1 hi).1) ?_ ?_
      · intro i hi j hj e
        have hi := (Finset.mem_filter.1 hi).2; have hj := (Finset.mem_filter.1 hj).2
        simp only [hi, hj, dite_true] at e
        have a := hi.choose_spec; rw [e] at a
        exact Mk_fun _ _ _ _ a hj.choose_spec
      · intro i hi
        have hi := (Finset.mem_filter.1 hi).2
        simp only [hi, dite_true]
        have := Mk_spec hs hp.u1 h t (by omega) _ _ hi.choose_spec
        exact ⟨this.lo, this.hi⟩
    refine this.trans ?_
    have := Nat.div_le_div_left (c := 2 ^ p.s + 2 + p.u) (b := 2 ^ p.s + 2 + (p.d₀ + t)) (a := M)
      (by have := hp.d1; omega) (by positivity)
    rw [hB]; gcongr
  have hsub : ((Finset.Ico x (x + M)).filter fun i =>
      Sv c p.u i ∨ ∃ t ≤ p.s - 1, ∃ k, Mk p c k t i) ⊆
      ((Finset.Ico x (x + M)).filter fun i => Sv c p.u i) ∪
        (Finset.range p.s).biUnion fun t =>
          (Finset.Ico x (x + M)).filter fun i => ∃ k, Mk p c k t i := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    rcases h2 with h2 | ⟨t, ht, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨t, Finset.mem_range.2 (by omega), Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have b3 := Finset.card_biUnion_le_card_mul (Finset.range p.s)
    (fun t => (Finset.Ico x (x + M)).filter fun i => ∃ k, Mk p c k t i) B
    fun t ht => b2 t (by have := Finset.mem_range.1 ht; omega)
  rw [Finset.card_range] at b3
  have : cB p M = p.s * B + B := by unfold cB; rw [← hB]; ring
  omega

end ws

/-! ### The programmed bit -/

/-- A rule for the bit `G k`, known once the letters below `P (k + 1)` are written. -/
def Causal (s : ℕ) (G : (ℕ → ℕ) → ℕ → Bool) : Prop :=
  ∀ c c', Rd s c → Rd s c' → ∀ k, (∀ y < P c (k + 1), c y = c' y) → G c k = G c' k

/-- **Theorem 1, displays (3.3) and (1.2)**. -/
theorem programmed {p : Pr} (hp : Good p) {G : (ℕ → ℕ) → ℕ → Bool} (hG : Causal p.s G) :
    ∃ θ c, Ws p θ c ∧ ∃ δ : Bool, ∀ k, p.b₀ ≤ k → X c k p.D = (G c k ^^ δ) := by
  have hs := hp.hs
  have hu := hp.u1
  have hb := hp.hb
  have hd := hp.dd
  choose W hW using exists_Ws p hb
  have cau : ∀ θ θ' k, 2 ≤ k → (∀ j < k, θ j = θ' j) →
      X (W θ) k p.D = X (W θ') k p.D ∧ (G (W θ) k = G (W θ') k) := by
    intro θ θ' k hk hj
    have ag := agree_block hs hu (hW θ) (hW θ') hb k hj
    have hpos := (hW θ).1.pos
    have a1 : k + 1 ≤ it (W θ) p.d k := by
      obtain ⟨e, he⟩ : ∃ e, p.d = e + 1 := ⟨p.d - 1, by omega⟩
      rw [he, it_succ]
      exact ((hW θ).1.lt_P hk).trans_le (P_mono hpos (it_le hpos e k))
    constructor
    · unfold Pr.D
      have a2 : it (W θ') p.d k = it (W θ) p.d k := it_congr hpos ag _ _ (le_P hpos _)
      rw [X_add _ k p.d, X_add _ k p.d, X_H (hW θ).1, X_H (hW θ').1]
      show Y _ (P _ (it (W θ) p.d k)) _ = Y _ (P _ (it (W θ') p.d k)) _
      rw [a2, ← P_congr ag (le_P hpos _), Y_congr ag]
    · exact hG _ _ (hW θ).1 (hW θ').1 k fun y hy => ag y (hy.trans_le (P_mono hpos a1))
  obtain ⟨θ, hθ⟩ := exists_theta
    (fun θ k => p.b₀ ≤ k →
      (X (W θ) (k + 1) p.D ^^ X (W θ) k p.D) = (G (W θ) (k + 1) ^^ G (W θ) k))
    (fun θ θ' k hj h1 hk => by
      obtain ⟨a1, a2⟩ := cau θ θ' (k + 1) (by omega) fun j h => hj j (by omega)
      obtain ⟨a3, a4⟩ := cau θ θ' k (by omega) fun j h => hj j (by omega)
      rw [← a1, ← a2, ← a3, ← a4]; exact h1 hk)
    (fun θ k => by
      by_cases hk : p.b₀ ≤ k
      swap
      · exact ⟨false, fun e => (hk e).elim⟩
      set θ₀ := Function.update θ k false
      set θ₁ := Function.update θ k true
      have e0 : ∀ j < k, θ₀ j = θ₁ j := fun j hj => by
        simp [θ₀, θ₁, Function.update_of_ne (show j ≠ k by omega)]
      have fl := flip hs hu (hW θ₀) (hW θ₁) hb (k := k) (by omega) e0 (by simp [θ₀]) (by simp [θ₁])
        (mark_exists hp (hW θ₀) hk)
      have a2 : it (W θ₁) p.d (k + 1) = it (W θ₀) p.d (k + 1) := by
        have hpos := (hW θ₀).1.pos
        refine it_congr hpos (agree_block hs hu (hW θ₀) (hW θ₁) hb k e0) _ _ ?_
        calc it (W θ₀) p.d (k + 1) ≤ it (W θ₀) p.d (P (W θ₀) k) :=
              (it_mono hpos _).monotone ((hW θ₀).1.lt_P (by omega))
          _ = P (W θ₀) (it (W θ₀) p.d k) := by rw [← it_succ, it_add]; rfl
      have fl' : X (W θ₁) (k + 1) p.D = !X (W θ₀) (k + 1) p.D := by
        unfold Pr.D; rw [X_add _ (k + 1) p.d, X_add _ (k + 1) p.d]
        show X _ (it (W θ₁) p.d (k + 1)) _ = !X _ (it (W θ₀) p.d (k + 1)) _
        rw [a2]; exact fl
      obtain ⟨a3, a4⟩ := cau θ₀ θ₁ k (by omega) e0
      have a5 : G (W θ₀) (k + 1) = G (W θ₁) (k + 1) := by
        refine hG _ _ (hW θ₀).1 (hW θ₁).1 (k + 1) ?_
        have ag := agree_block hs hu (hW θ₀) (hW θ₁) hb k e0
        have hpos := (hW θ₀).1.pos
        intro y hy
        refine ag y (hy.trans_le (P_mono hpos ?_))
        obtain ⟨e, he⟩ : ∃ e, p.d = e + 2 := ⟨p.d - 2, by omega⟩
        rw [he, show e + 2 = e + 1 + 1 by rfl, it_succ, it_succ]
        have b1 := (hW θ₀).1.lt_P (show 2 ≤ k by omega)
        have b2 := (hW θ₀).1.lt_P (show 2 ≤ P (W θ₀) k by omega)
        have b3 := P_mono hpos (P_mono hpos (it_le hpos e k))
        omega
      by_cases hE : (X (W θ₀) (k + 1) p.D ^^ X (W θ₀) k p.D) = (G (W θ₀) (k + 1) ^^ G (W θ₀) k)
      · exact ⟨false, fun _ => hE⟩
      · refine ⟨true, fun _ => ?_⟩
        show (X (W θ₁) (k + 1) p.D ^^ X (W θ₁) k p.D) = _
        rw [fl', ← a3]
        show _ = (G (W θ₁) (k + 1) ^^ G (W θ₁) k)
        rw [← a5, ← a4]
        revert hE
        generalize X (W θ₀) (k + 1) p.D = a
        generalize X (W θ₀) k p.D = b
        generalize G (W θ₀) (k + 1) = d
        generalize G (W θ₀) k = e
        revert a b d e; decide)
  refine ⟨θ, W θ, hW θ, (X (W θ) p.b₀ p.D ^^ G (W θ) p.b₀), fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => cases X (W θ) p.b₀ p.D <;> cases G (W θ) p.b₀ <;> rfl
  | succ k hk ih =>
    have := hθ k hk
    rw [ih] at this
    revert this
    generalize (X (W θ) p.b₀ p.D ^^ G (W θ) p.b₀) = a
    generalize X (W θ) (k + 1) p.D = b
    generalize G (W θ) (k + 1) = d
    generalize G (W θ) k = e
    revert a b d e; decide

end SR
end Kol
