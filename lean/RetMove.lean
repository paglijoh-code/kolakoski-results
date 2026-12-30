import KolakoskiCore.RangeRate

/-!
# The range theorem inside an arbitrary moving interval (fourth generation, Lemma 7)

`Sys.moving`: for `B ≥ 1` and `b - a ≥ 4·2^J`, where `J = JJ B`, one of the intervals
`[σ^ℓ a, σ^ℓ b]`, `ℓ < 2J`, contains two cuts whose heights differ by more than `B`.
`K_moving` is the case of the Kolakoski sequence, `JJ_le` the bound `4J + 6 ≤ 2^(6150 B)`.

The proof follows `lemma7_gen` and `range_note`, with the local maxima clipped to the interval of
the row in question.
-/

namespace Kol
namespace RG
namespace Sys

open Finset

variable (S : Sys)

/-- Maximum of `h` over `[y - b, y + b] ∩ [A, Z]`. -/
def Hc (A Z b y : ℕ) : ℤ := S.top (max A (y - b)) (min Z (y + b) - max A (y - b))

/-- Average of the clipped maxima over the cuts of `[A, Z)`. -/
def av (A Z b : ℕ) : ℚ := ((∑ y ∈ Ico A Z, S.Hc A Z b y : ℤ) : ℚ) / ((Z : ℚ) - A)

/-- Deficit of the start `a + x`, with blocks of length `2^I` counted from `a`. -/
def δl (m I a j x : ℕ) : ℤ := S.δ m I (a + 2 ^ I * (x / 2 ^ I)) j (a + x)

variable {S}

lemma Hc_mono {A Z b b' : ℕ} (hb : b ≤ b') {y : ℕ} (h1 : A ≤ y) (h2 : y ≤ Z) :
    S.Hc A Z b y ≤ S.Hc A Z b' y :=
  S.top_mono (by omega) (by omega)

lemma δl_nonneg (m I a j x : ℕ) : 0 ≤ S.δl m I a j x := by
  have := chunk_bounds (2 ^ I) x (by positivity)
  exact δ_nonneg (by omega) (by omega)

lemma chunks_loc {m I a : ℕ} (W : Finset (Fin (3 * m) → Bool)) (θ : ℕ)
    (hcnt : (2 : ℚ) * (W.card * (16 ^ θ * (16 / 15) ^ I)) < 2 ^ I) (K : ℕ)
    (hW : ∀ x < K * 2 ^ I, S.window m (a + x) ∈ W) :
    ((K * 2 ^ I : ℕ) : ℤ) * ((θ + 1 : ℕ) : ℤ) ≤
      2 * ∑ x ∈ range (K * 2 ^ I), ∑ j ∈ range I, S.δl m I a j x := by
  set T := 2 ^ I
  have hT : 0 < T := by positivity
  have hTc : ((T : ℕ) : ℤ) = 2 ^ I := by simp [T]
  induction K with
  | zero => simp
  | succ K ih =>
    have ih := ih fun x hx => hW x (by rw [add_mul]; omega)
    rw [show (K + 1) * T = K * T + T by ring, sum_range_add]
    have hc : (2 ^ I * ((θ + 1 : ℕ) : ℤ) : ℤ) ≤
        2 * ∑ x ∈ Ico (a + T * K) (a + T * K + T), ∑ j ∈ range I, S.δ m I (a + T * K) j x :=
      chunk_sum_gen (S := S) (c := a + T * K) W
        (fun x hx => by
          rw [mem_Ico] at hx
          have := hW (x - a) (by rw [add_mul, mul_comm K]; omega)
          rwa [show a + (x - a) = x by omega] at this) θ hcnt
    have e : ∑ x ∈ range T, ∑ j ∈ range I, S.δl m I a j (K * T + x) =
        ∑ x ∈ Ico (a + T * K) (a + T * K + T), ∑ j ∈ range I, S.δ m I (a + T * K) j x := by
      rw [sum_Ico_eq_sum_range, show a + T * K + T - (a + T * K) = T by omega]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
      have hq : (K * T + i) / T = K := by
        rw [show K * T + i = i + T * K by ring, Nat.add_mul_div_left _ _ hT,
          Nat.div_eq_of_lt (mem_range.mp hi), zero_add]
      unfold δl
      rw [show (2 : ℕ) ^ I = T from rfl, hq, show a + (K * T + i) = a + T * K + i by ring]
    rw [e, Nat.cast_add, hTc]
    linarith

/-- Pointwise transfer with clipped windows. -/
lemma pointwise_loc {m I R a b : ℕ} (h3 : 3 * m ≤ 2 ^ I) (hR : (2 ^ I) ^ 2 ≤ R) {j x y : ℕ}
    (hj : j < I) (hb : a + 2 ^ I * (x / 2 ^ I) + 2 ^ I + 3 * m ≤ b)
    (hy1 : S.it j (a + x + m) ≤ y) (hy2 : y < S.it j (a + x + 2 * m)) :
    S.δl m I a j x ≤ S.Hc (S.it j a) (S.it j b) R y - S.Hc (S.it j a) (S.it j b) m y := by
  have hT : 0 < 2 ^ I := by positivity
  have hcb := chunk_bounds (2 ^ I) x hT
  obtain ⟨c, hc⟩ : ∃ c, c = a + 2 ^ I * (x / 2 ^ I) := ⟨_, rfl⟩
  rw [← hc] at hb
  have hc1 : c ≤ a + x := by omega
  have hc2 : a + x < c + 2 ^ I := by omega
  have a1 := (S.it_F3i j (show a + x ≤ a + x + m by omega)).1
  have a2 := (S.it_F3i j (show a + x + 2 * m ≤ a + x + 3 * m by omega)).1
  have a3 := S.it_mono j hc1
  have a4 := S.it_mono j (show a + x + 2 * m ≤ c + 2 ^ I + 3 * m by omega)
  have a5 := S.it_mono j (show c ≤ c + 2 ^ I + 3 * m by omega)
  have a6 := S.it_mono j (show a ≤ c by omega)
  have a7 := S.it_mono j hb
  have wl := window_len_gen (S := S) (c := c) h3 hj
  have hO : S.Hc (S.it j a) (S.it j b) m y ≤ S.Otop m j (a + x) := S.top_mono (by omega) (by omega)
  have hL : S.Ltop m I c j ≤ S.Hc (S.it j a) (S.it j b) R y := S.top_mono (by omega) (by omega)
  unfold δl δ
  rw [← hc]
  linarith

/-- The local estimate over `[a, a + M]`. -/
theorem local_est (B m I R a M θ : ℕ) (W : Finset (Fin (3 * m) → Bool)) (hm : 1 ≤ m)
    (hmB : 2 * B ≤ m) (h3 : 3 * m ≤ 2 ^ I) (hR : (2 ^ I) ^ 2 ≤ R) (hM : 4 * 2 ^ I ≤ M)
    (hWin : ∀ x < a + M, S.window m x ∈ W)
    (hcnt : (2 : ℚ) * (W.card * (16 ^ θ * (16 / 15) ^ I)) < 2 ^ I)
    (hW : ∀ i < I, ∀ p ∈ Icc (S.it i a) (S.it i (a + M)), ∀ q ∈ Icc (S.it i a) (S.it i (a + M)),
      S.h p - S.h q ≤ B) :
    ((θ + 1 : ℕ) : ℚ) / 16 ≤ ∑ j ∈ range I,
      (S.av (S.it j a) (S.it j (a + M)) R - S.av (S.it j a) (S.it j (a + M)) m) := by
  set T := 2 ^ I
  have hT : 0 < T := by positivity
  set K := M / T - 1
  have h4 : 4 ≤ M / T := (Nat.le_div_iff_mul_le hT).mpr (by linarith)
  have hK : M ≤ K * T + 2 * T := by
    have := Nat.lt_div_mul_add (a := M) hT
    simp only [K]; rw [Nat.sub_mul]; omega
  have hK2 : K * T + T ≤ M := by
    have := Nat.div_mul_le_self M T
    have : T ≤ M / T * T := Nat.le_mul_of_pos_left _ (by omega)
    simp only [K]; rw [Nat.sub_mul]; omega
  set X := range (K * T)
  have hsum : ((K * T : ℕ) : ℤ) * ((θ + 1 : ℕ) : ℤ) ≤
      2 * ∑ x ∈ X, ∑ j ∈ range I, S.δl m I a j x :=
    chunks_loc (S := S) W θ hcnt K (fun x hx => hWin _ (by have hx' : x < K * T := hx; omega))
  have hXM : ∀ x ∈ X, a + x + 2 * m ≤ a + M := fun x hx => by
    simp only [X, mem_range] at hx; omega
  have hXc : ∀ x ∈ X, a + 2 ^ I * (x / 2 ^ I) + 2 ^ I + 3 * m ≤ a + M := fun x hx => by
    simp only [X, mem_range] at hx
    have h1 : x / T < K := (Nat.div_lt_iff_lt_mul hT).mpr hx
    have h2 : T * (x / T + 1) ≤ T * K := Nat.mul_le_mul_left T h1
    rw [Nat.mul_succ, mul_comm T K] at h2
    change a + T * (x / T) + T + 3 * m ≤ a + M
    omega
  have habs : ∀ {i p q}, i < I → a ≤ p → p ≤ a + M → a ≤ q → q ≤ a + M →
      |S.h (S.it i p) - S.h (S.it i q)| ≤ B := fun {i p q} hi hp hp' hq hq' => by
    have m1 := mem_Icc.mpr ⟨S.it_mono i hp, S.it_mono i hp'⟩
    have m2 := mem_Icc.mpr ⟨S.it_mono i hq, S.it_mono i hq'⟩
    exact abs_le.mpr ⟨by linarith [hW i hi _ m2 _ m1], hW i hi _ m1 _ m2⟩
  -- per level
  have level : ∀ j < I, (∑ x ∈ X, S.δl m I a j x : ℚ) ≤
      4 * M * (S.av (S.it j a) (S.it j (a + M)) R - S.av (S.it j a) (S.it j (a + M)) m) := by
    intro j hj
    set A := S.it j a
    set Z := S.it j (a + M)
    have hAZ : A ≤ Z := S.it_mono j (by omega)
    obtain ⟨Y, hYZ⟩ : ∃ Y, Z = A + Y := ⟨Z - A, by omega⟩
    have hY : M ≤ Y := by
      have := (S.it_F3i j (show a ≤ a + M by omega)).1
      simp only [A, Z] at hYZ; omega
    have hYpos : (0 : ℚ) < Y := by
      have : 0 < M := by omega
      exact_mod_cast (show 0 < Y by omega)
    set G : ℕ → ℤ := fun y => if A ≤ y then S.Hc A Z R y - S.Hc A Z m y else 0
    have hG : ∀ y < Z, 0 ≤ G y := fun y hyZ => by
      have := Hc_mono (S := S) (A := A) (Z := Z) (show m ≤ R by
        have : m ≤ T := by omega
        nlinarith) (y := y)
      simp only [G]; split_ifs with h
      · linarith [this h hyZ.le]
      · exact le_rfl
    -- sizes
    have size : ∀ x ∈ X, 3 ^ j * (m : ℤ) ≤ 2 * 2 ^ j * ((S.it j (a + x + 2 * m) : ℤ) - S.it j (a + x + m)) := by
      intro x hx
      have f := (S.F3ii B (a + x + m) (a + x + 2 * m) j fun i hi =>
        habs (by omega) (by omega) (hXM x hx) (by omega) (by have := hXM x hx; omega)).1
      have p1 : (2 : ℤ) ^ j ≤ 3 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have p0 : (0 : ℤ) ≤ 2 ^ j := by positivity
      push_cast at f
      have hB : (2 * B : ℤ) ≤ m := by exact_mod_cast hmB
      nlinarith
    -- Σ_x |Y_x| δ ≤ m ΣG
    have mult := multiplicity X (fun x => S.it j (a + x + m)) (fun x => S.it j (a + x + 2 * m)) G Z m
      (fun y hy => hG y (by simpa using hy)) (fun x hx => S.it_mono j (hXM x hx))
      (fun x1 _ x2 _ y h1 h2 h12 => by
        have := lt_of_le_of_lt h1 h2
        have := (S.it_strictMono j).lt_iff_lt.mp this
        omega)
    have chain : (3 ^ j * m : ℤ) * ∑ x ∈ X, S.δl m I a j x ≤
        2 * 2 ^ j * (m * ∑ y ∈ range Z, G y) := by
      calc (3 ^ j * m : ℤ) * ∑ x ∈ X, S.δl m I a j x
          = ∑ x ∈ X, (3 ^ j * m : ℤ) * S.δl m I a j x := by rw [mul_sum]
        _ ≤ ∑ x ∈ X, 2 * 2 ^ j * (((S.it j (a + x + 2 * m) : ℤ) - S.it j (a + x + m)) * S.δl m I a j x) := by
          refine sum_le_sum fun x hx => ?_
          have hδ : 0 ≤ S.δl m I a j x := δl_nonneg m I a j x
          nlinarith [size x hx]
        _ = 2 * 2 ^ j * ∑ x ∈ X, ∑ y ∈ Ico (S.it j (a + x + m)) (S.it j (a + x + 2 * m)), S.δl m I a j x := by
          rw [← mul_sum]; congr 1
          refine sum_congr rfl fun x hx => ?_
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
          have := S.it_mono j (show a + x + m ≤ a + x + 2 * m by omega)
          push_cast [Nat.cast_sub this]; ring
        _ ≤ 2 * 2 ^ j * ∑ x ∈ X, ∑ y ∈ Ico (S.it j (a + x + m)) (S.it j (a + x + 2 * m)), G y := by
          gcongr with x hx y hy
          simp only [mem_Ico] at hy
          have hAy : A ≤ y := (S.it_mono j (show a ≤ a + x + m by omega)).trans hy.1
          simp only [G]; rw [ite_eq_left hAy]
          exact pointwise_loc h3 hR hj (hXc x hx) hy.1 hy.2
        _ ≤ _ := by gcongr
    have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
    have chain2 : (3 ^ j : ℤ) * ∑ x ∈ X, S.δl m I a j x ≤ 2 * 2 ^ j * ∑ y ∈ range Z, G y := by
      have : (m : ℤ) * (3 ^ j * ∑ x ∈ X, S.δl m I a j x) ≤ m * (2 * 2 ^ j * ∑ y ∈ range Z, G y) := by
        linarith [chain]
      exact le_of_mul_le_mul_left this hm0
    -- 2^j Y ≤ 2·3^j M
    have hYb : (2 ^ j * Y : ℤ) ≤ 2 * 3 ^ j * M := by
      have f := (S.F3ii B a (a + M) j fun i hi => habs (by omega) (by omega) le_rfl le_rfl (by omega)).2
      have f' : (2 : ℤ) ^ j * Y ≤ 3 ^ j * M + B * (3 ^ j - 2 ^ j) := by
        have e1 : (S.it j (a + M) : ℤ) - S.it j a = Y := by
          have : (Z : ℤ) = A + Y := by exact_mod_cast hYZ
          linarith
        rw [e1] at f; push_cast at f; linarith
      have p1 : (2 : ℤ) ^ j ≤ 3 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have p0 : (0 : ℤ) ≤ 2 ^ j := by positivity
      have hBM : (B : ℤ) ≤ M := by exact_mod_cast (show B ≤ M by omega)
      have k1 : (B : ℤ) * (3 ^ j - 2 ^ j) ≤ M * 3 ^ j :=
        mul_le_mul hBM (by linarith) (by linarith) (by positivity)
      linarith
    have hFG : S.av A Z R - S.av A Z m = (∑ y ∈ range Z, G y : ℤ) / (Y : ℚ) := by
      have e : ∑ y ∈ range Z, G y = ∑ y ∈ Ico A Z, (S.Hc A Z R y - S.Hc A Z m y) := by
        simp only [G]
        rw [← sum_filter]
        congr 1; ext y; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [e, sum_sub_distrib]
      simp only [av]
      rw [show (Z : ℚ) - A = Y by rw [hYZ]; push_cast; ring]
      push_cast; ring
    rw [hFG]
    have hGs : (0 : ℤ) ≤ ∑ y ∈ range Z, G y := sum_nonneg fun y hy => hG y (by simpa using hy)
    set g : ℚ := ((∑ y ∈ range Z, G y : ℤ) : ℚ)
    set d : ℚ := ∑ x ∈ X, (S.δl m I a j x : ℚ)
    have c2 : (3 : ℚ) ^ j * d ≤ 2 * 2 ^ j * g := by simp only [d, g]; exact_mod_cast chain2
    have c3 : (2 : ℚ) ^ j * Y ≤ 2 * 3 ^ j * M := by exact_mod_cast hYb
    have hg : 0 ≤ g := by simp only [g]; exact_mod_cast hGs
    have p3 : (0 : ℚ) < 3 ^ j := by positivity
    show d ≤ 4 * M * (g / Y)
    rw [mul_div_assoc', le_div_iff₀ hYpos]
    nlinarith [mul_le_mul_of_nonneg_left c3 hg]
  -- sum over levels
  have hlev : ∑ j ∈ range I, ∑ x ∈ X, (S.δl m I a j x : ℚ) ≤
      ∑ j ∈ range I, 4 * (M : ℚ) * (S.av (S.it j a) (S.it j (a + M)) R - S.av (S.it j a) (S.it j (a + M)) m) :=
    sum_le_sum fun j hj => by exact_mod_cast level j (mem_range.mp hj)
  rw [← mul_sum, sum_comm] at hlev
  have hsumQ : ((K * T : ℕ) : ℚ) * ((θ + 1 : ℕ) : ℚ) ≤
      2 * ∑ x ∈ X, ∑ j ∈ range I, (S.δl m I a j x : ℚ) := by
    have h1 := (Int.cast_le (R := ℚ)).mpr hsum
    push_cast at h1 ⊢
    exact h1
  have hKT : (M : ℚ) ≤ 2 * ((K * T : ℕ) : ℚ) := by exact_mod_cast (show M ≤ 2 * (K * T) by omega)
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hprod : (M : ℚ) / 2 * ((θ + 1 : ℕ) : ℚ) ≤ ((K * T : ℕ) : ℚ) * ((θ + 1 : ℕ) : ℚ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have : (M : ℚ) * (((θ + 1 : ℕ) : ℚ) / 16) ≤
      M * ∑ j ∈ range I, (S.av (S.it j a) (S.it j (a + M)) R - S.av (S.it j a) (S.it j (a + M)) m) := by
    nlinarith
  exact le_of_mul_le_mul_left this hMpos

lemma av_sub_le (B : ℤ) {A Z R m : ℕ} (hAZ : A < Z)
    (hW : ∀ p ∈ Icc A Z, ∀ q ∈ Icc A Z, S.h p - S.h q ≤ B) : S.av A Z R - S.av A Z m ≤ B := by
  have hpos : (0 : ℚ) < (Z : ℚ) - A := by
    have : (A : ℚ) < Z := by exact_mod_cast hAZ
    linarith
  have hG : ∑ y ∈ Ico A Z, S.Hc A Z R y - ∑ y ∈ Ico A Z, S.Hc A Z m y ≤ ((Z : ℤ) - A) * B := by
    rw [← sum_sub_distrib]
    refine (sum_le_card_nsmul _ _ B fun y hy => ?_).trans_eq ?_
    · rw [mem_Ico] at hy
      obtain ⟨t, ht, e1⟩ := S.top_attained (max A (y - R)) (min Z (y + R) - max A (y - R))
      obtain ⟨u, hu, e2⟩ := S.top_attained (max A (y - m)) (min Z (y + m) - max A (y - m))
      unfold Hc; rw [e1, e2]
      exact hW _ (mem_Icc.mpr (by omega)) _ (mem_Icc.mpr (by omega))
    · rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hAZ.le]
  unfold av
  rw [← sub_div, div_le_iff₀ hpos]
  have := (Int.cast_le (R := ℚ)).mpr hG
  push_cast at this ⊢
  linarith

lemma av_mono {A Z m R : ℕ} (h : m ≤ R) (hAZ : A ≤ Z) : S.av A Z m ≤ S.av A Z R := by
  have hpos : (0 : ℚ) ≤ (Z : ℚ) - A := by
    have : (A : ℚ) ≤ Z := by exact_mod_cast hAZ
    linarith
  have := (Int.cast_le (R := ℚ)).mpr (sum_le_sum (s := Ico A Z) fun y hy =>
    Hc_mono (S := S) h (mem_Ico.mp hy).1 (mem_Ico.mp hy).2.le)
  unfold av
  exact div_le_div_of_nonneg_right this hpos

/-- **Lemma 7**, for every system whose words satisfy the complexity bound. -/
theorem moving (hC : S.Cplx) (B : ℕ) (hB : 1 ≤ B) {a b : ℕ} (hab : a + 4 * 2 ^ JJ B ≤ b) :
    ∃ l < 2 * JJ B, ∃ p ∈ Icc (S.it l a) (S.it l b), ∃ q ∈ Icc (S.it l a) (S.it l b),
      (B : ℤ) < S.h p - S.h q := by
  by_contra hcon
  push Not at hcon
  set s := sc B
  set J := JJ B
  have hJe : J = 32 * uu B (s - 1) := rfl
  have hJ : 32 ≤ J := by have := uu_pos B (s - 1); omega
  have hlen : ∀ l, S.it l a + 4 * 2 ^ J ≤ S.it l b := fun l => by
    have := (S.it_F3i l (show a ≤ b by omega)).1; omega
  have hTJ : 0 < 2 ^ J := by positivity
  set f : ℕ → ℕ → ℚ := fun i l => S.av (S.it l a) (S.it l b) (mm B i) with hf
  have hD0 : ∀ i l, 0 ≤ f (i + 1) l - f i l := fun i l => by
    have : mm B i ≤ mm B (i + 1) := by
      have a := mm_le_pow B i
      have b : 2 ^ uu B i ≤ 2 ^ (2 + 64 * uu B i) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [mm] at *; omega
    have := av_mono (S := S) this (show S.it l a ≤ S.it l b by have := hlen l; omega)
    simp only [hf]; linarith
  have stepB : ∀ i < s, (J : ℚ) / 256 ≤ ∑ l ∈ range (2 * J), (f (i + 1) l - f i l) := by
    intro i hi
    set mi := mm B i with hmidef
    set ui := uu B i
    set Ii := 32 * ui with hIi
    have hmi : 16 * (B + 1) ≤ mi := mm_ge B i
    have hmu : mi ≤ 2 ^ ui := mm_le_pow B i
    have hu1 : 1 ≤ ui := uu_pos B i
    have hIJ : Ii ≤ J := by
      have := uu_mono B (show i ≤ s - 1 by omega); omega
    have h3 : 3 * mi ≤ 2 ^ Ii := by
      have : 2 ^ ui * 4 ≤ 2 ^ Ii := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hR : (2 ^ Ii) ^ 2 ≤ mm B (i + 1) := by
      rw [mm_succ]; have : (2 ^ Ii) ^ 2 = (2 ^ (32 * uu B i)) ^ 2 := rfl; omega
    have per : ∀ k < J, ((Ii : ℕ) : ℚ) / 256 ≤
        ∑ j ∈ range Ii, (f (i + 1) (j + k) - f i (j + k)) := by
      intro k hk
      obtain ⟨M, hMe⟩ : ∃ M, S.it k b = S.it k a + M :=
        ⟨S.it k b - S.it k a, by have := hlen k; omega⟩
      have hM : 4 * 2 ^ Ii ≤ M := by
        have a : 2 ^ Ii ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hIJ
        have := hlen k
        omega
      have hWc := hC (3 * mi) (S.it k a + M) (by omega)
      have l7 := local_est (S := S) B mi Ii (mm B (i + 1)) (S.it k a) M (2 * ui)
        ((range (S.it k a + M)).image (S.window mi)) (by omega) (by omega) h3 hR hM
        (fun x hx => mem_image_of_mem _ (mem_range.mpr hx))
        (count_note (by omega) hmu hWc) (by
          intro j hj
          rw [← hMe, it_add, it_add]
          exact hcon (j + k) (by omega))
      rw [← hMe] at l7
      simp only [it_add] at l7
      refine le_trans ?_ l7
      simp only [hIi]; push_cast; linarith
    have h1 : ∑ k ∈ range J, ((Ii : ℕ) : ℚ) / 256 ≤
        ∑ k ∈ range J, ∑ j ∈ range Ii, (f (i + 1) (j + k) - f i (j + k)) :=
      sum_le_sum fun k hk => per k (mem_range.mp hk)
    rw [sum_comm] at h1
    have h3' : ∀ j ∈ range Ii, ∑ k ∈ range J, (f (i + 1) (j + k) - f i (j + k)) ≤
        ∑ l ∈ range (2 * J), (f (i + 1) l - f i l) := by
      intro j hj
      have : ∑ k ∈ range J, (f (i + 1) (j + k) - f i (j + k)) =
          ∑ l ∈ Ico j (j + J), (f (i + 1) l - f i l) := by
        rw [sum_Ico_eq_sum_range, show j + J - j = J by omega]
      rw [this]
      refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hD0 i l
      simp only [mem_Ico, mem_range] at hl hj ⊢; omega
    have h4 := sum_le_sum h3'
    rw [sum_const, card_range, nsmul_eq_mul] at h1 h4
    have hIq : (0 : ℚ) < Ii := by exact_mod_cast (show 0 < Ii by omega)
    have : (Ii : ℚ) * (J / 256) ≤ Ii * ∑ l ∈ range (2 * J), (f (i + 1) l - f i l) := by
      linarith
    exact le_of_mul_le_mul_left this hIq
  have tele : ∑ i ∈ range s, ∑ l ∈ range (2 * J), (f (i + 1) l - f i l) =
      ∑ l ∈ range (2 * J), (f s l - f 0 l) := by
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_range_sub (fun i => f i l) s
  have upper : ∑ l ∈ range (2 * J), (f s l - f 0 l) ≤ ∑ l ∈ range (2 * J), (B : ℚ) := by
    refine sum_le_sum fun l hl => ?_
    have := av_sub_le (S := S) (B : ℤ) (R := mm B s) (m := mm B 0)
      (show S.it l a < S.it l b by have := hlen l; omega) (hcon l (mem_range.mp hl))
    exact_mod_cast this
  have lower := sum_le_sum fun i hi => stepB i (mem_range.mp hi)
  rw [tele] at lower
  have := lower.trans upper
  rw [sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul] at this
  have hJq : (32 : ℚ) ≤ J := by exact_mod_cast hJ
  have hBq : (1 : ℚ) ≤ B := by exact_mod_cast hB
  simp only [s, sc] at this
  push_cast at this
  nlinarith

end Sys

open Finset

/-- **Lemma 7** for the Kolakoski sequence. -/
theorem K_moving (B : ℕ) (hB : 1 ≤ B) {a b : ℕ} (hab : a + 4 * 2 ^ JJ B ≤ b) :
    ∃ l < 2 * JJ B, ∃ p ∈ Icc (P^[l] a) (P^[l] b), ∃ q ∈ Icc (P^[l] a) (P^[l] b),
      (B : ℤ) < ht k p - ht k q :=
  Sys.moving (S := KSys) K_cplx B hB hab

/-- `J` is at most exponential in `B`. -/
theorem JJ_le (B : ℕ) (hB : 1 ≤ B) : 4 * JJ B + 6 ≤ 2 ^ (6150 * B) := Sys.log_NB B hB

end RG
end Kol

#print axioms Kol.RG.K_moving
#print axioms Kol.RG.JJ_le
