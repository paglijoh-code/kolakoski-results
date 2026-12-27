import KolakoskiCore.RangeCode

/-!
# The range theorem: from aligned starts to all positions (Lemma 7)

- `Hb b y` = max of h on [y − b, y + b] ∩ ℕ.
- `Gs b Y` = Σ_{y<Y} Hb b y.
- `F b Y` = Gs b Y / Y.

`lemma7_gen`: for any chunk exponent I with 3m ≤ T = 2^I, threshold θ and word set W (all windows
below M lie in W, with `2 |W| 16^θ (16/15)^I < 2^I`), m ≥ 2B, R ≥ T², M ≥ 4T, and range ≤ B on
[0, σ^{I−1}(M)]: `Σ_{j<I} (F_R − F_m)(σ^j M) ≥ (θ+1)/16`.
`lemma7` is the instance I = 8m, θ = ⌊m/2⌋, W = all words: `Σ ≥ m/32` (the note's I/256).
`δg m I j x` is the deficit with the chunk read off from x; `δc` is its instance I = 8m.
-/

namespace Kol
namespace RG
namespace Sys

open Finset

variable (S : Sys)

def Hb (b y : ℕ) : ℤ := S.top (y - b) (y + b - (y - b))

def Gs (b Y : ℕ) : ℤ := ∑ y ∈ range Y, S.Hb b y

def F (b Y : ℕ) : ℚ := (S.Gs b Y : ℚ) / Y

/-- Deficit with the chunk (of length 2^I) read off from x. -/
def δg (m I j x : ℕ) : ℤ := S.δ m I (2 ^ I * (x / 2 ^ I)) j x

variable {S}

lemma Hb_mono {b b' : ℕ} (hb : b ≤ b') (y : ℕ) : S.Hb b y ≤ S.Hb b' y :=
  S.top_mono (by omega) (by omega)

lemma h_le_Hb (b y : ℕ) : S.h y ≤ S.Hb b y := by
  have := S.le_top (a := y - b) (len := y + b - (y - b)) (t := y - (y - b)) (by omega)
  rwa [show y - b + (y - (y - b)) = y by omega] at this

lemma Hb_le_of_range {b y N : ℕ} (B : ℤ) (hN : y + b ≤ N) (hW : ∀ p ≤ N, ∀ q ≤ N, S.h p - S.h q ≤ B) :
    S.Hb b y ≤ S.h y + B := by
  obtain ⟨t, ht, he⟩ := S.top_attained (y - b) (y + b - (y - b))
  unfold Hb; rw [he]
  have := hW (y - b + t) (by omega) y (by omega)
  linarith

lemma le_σ (n : ℕ) : n ≤ S.σ n := by have := S.F3i (Nat.zero_le n); simp [σ_zero] at this; omega

lemma it_le_it (n : ℕ) {i i' : ℕ} (h : i ≤ i') : S.it i n ≤ S.it i' n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc, it_succ]; exact (ih (by omega)).trans (le_σ _)

lemma le_it (j n : ℕ) : n ≤ S.it j n := it_le_it (S := S) n (Nat.zero_le j)

/-! ### Multiplicity -/

lemma card_window (X : Finset ℕ) (a b : ℕ → ℕ) (m y : ℕ)
    (hsep : ∀ x1 ∈ X, ∀ x2 ∈ X, a x2 ≤ y → y < b x1 → x1 ≤ x2 → x2 < x1 + m) :
    (X.filter fun x => y ∈ Ico (a x) (b x)).card ≤ m := by
  set Fs := X.filter fun x => y ∈ Ico (a x) (b x)
  rcases Fs.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  · have hsub : Fs ⊆ Ico (Fs.min' hne) (Fs.min' hne + m) := by
      intro x hx
      have h0 := mem_filter.mp (Fs.min'_mem hne)
      have hle := Fs.min'_le x hx
      have hx' := mem_filter.mp hx
      rw [mem_Ico] at h0 hx'
      rw [mem_Ico]
      exact ⟨hle, hsep _ h0.1 x hx'.1 hx'.2.1 h0.2.2 hle⟩
    simpa using card_le_card hsub

lemma multiplicity (X : Finset ℕ) (a b : ℕ → ℕ) (G : ℕ → ℤ) (Y m : ℕ)
    (hG : ∀ y < Y, 0 ≤ G y) (hb : ∀ x ∈ X, b x ≤ Y)
    (hsep : ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ y, a x2 ≤ y → y < b x1 → x1 ≤ x2 → x2 < x1 + m) :
    ∑ x ∈ X, ∑ y ∈ Ico (a x) (b x), G y ≤ m * ∑ y ∈ range Y, G y := by
  have e1 : ∀ x ∈ X, ∑ y ∈ Ico (a x) (b x), G y =
      ∑ y ∈ range Y, if y ∈ Ico (a x) (b x) then G y else 0 := by
    intro x hx
    rw [← sum_filter]
    congr 1; ext y; simp only [mem_filter, mem_range, mem_Ico]
    have := hb x hx; omega
  rw [sum_congr rfl e1, sum_comm, mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc := card_window X a b m y fun x1 h1 x2 h2 => hsep x1 h1 x2 h2 y
  have := hG y (mem_range.mp hy)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) this

/-! ### Lemma 7 -/

section L7
variable (m R M : ℕ)

/-- Deficit with the chunk read off from x (I = 8m). -/
def δc (j x : ℕ) : ℤ := S.δg m (8 * m) j x

variable {m R M}

lemma chunks_gen {m I : ℕ} (W : Finset (Fin (3 * m) → Bool)) (θ : ℕ)
    (hcnt : (2 : ℚ) * (W.card * (16 ^ θ * (16 / 15) ^ I)) < 2 ^ I) (K : ℕ)
    (hW : ∀ x < K * 2 ^ I, S.window m x ∈ W) :
    ((K * 2 ^ I : ℕ) : ℤ) * ((θ + 1 : ℕ) : ℤ) ≤
      2 * ∑ x ∈ range (K * 2 ^ I), ∑ j ∈ range I, S.δg m I j x := by
  set T := 2 ^ I
  have hT : 0 < T := by positivity
  have hTc : ((T : ℕ) : ℤ) = 2 ^ I := by simp [T]
  induction K with
  | zero => simp
  | succ K ih =>
    have ih := ih fun x hx => hW x (by rw [add_mul]; omega)
    rw [show (K + 1) * T = K * T + T by ring, sum_range_add]
    have hc : (2 ^ I * ((θ + 1 : ℕ) : ℤ) : ℤ) ≤
        2 * ∑ x ∈ Ico (T * K) (T * K + T), ∑ j ∈ range I, S.δ m I (T * K) j x :=
      chunk_sum_gen (S := S) (c := T * K) W
        (fun x hx => hW x (by rw [mem_Ico] at hx; rw [add_mul]; nlinarith)) θ hcnt
    have e : ∑ x ∈ range T, ∑ j ∈ range I, S.δg m I j (K * T + x) =
        ∑ x ∈ Ico (T * K) (T * K + T), ∑ j ∈ range I, S.δ m I (T * K) j x := by
      rw [sum_Ico_eq_sum_range, show T * K + T - T * K = T by omega]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
      have hq : (K * T + i) / T = K := by
        rw [show K * T + i = i + T * K by ring, Nat.add_mul_div_left _ _ hT,
          Nat.div_eq_of_lt (mem_range.mp hi), zero_add]
      unfold δg
      rw [show (2 : ℕ) ^ I = T from rfl, hq, show K * T + i = T * K + i by ring]
    rw [e, Nat.cast_add, hTc]
    linarith

lemma chunks (hm : 1 ≤ m) (K : ℕ) :
    ((K * 2 ^ (8 * m) : ℕ) : ℤ) * ((m / 2 + 1 : ℕ) : ℤ) ≤
      2 * ∑ x ∈ range (K * 2 ^ (8 * m)), ∑ j ∈ range (8 * m), δc (S := S) m j x := by
  refine chunks_gen (S := S) (m := m) (I := 8 * m) univ (m / 2) ?_ K (fun _ _ => mem_univ _)
  have hc : (univ : Finset (Fin (3 * m) → Bool)).card = 2 ^ (3 * m) := by simp
  rw [hc]; push_cast
  exact consts m hm

lemma chunk_bounds (T x : ℕ) (hT : 0 < T) : T * (x / T) ≤ x ∧ x < T * (x / T) + T :=
  ⟨Nat.mul_div_le x T, by have := Nat.lt_mul_div_succ x hT; rwa [Nat.mul_succ] at this⟩

lemma δg_nonneg (m I j x : ℕ) : 0 ≤ S.δg m I j x :=
  δ_nonneg (chunk_bounds _ x (by positivity)).1 (chunk_bounds _ x (by positivity)).2

lemma δc_nonneg (j x : ℕ) : 0 ≤ δc (S := S) m j x := δg_nonneg m (8 * m) j x

lemma window_len_gen {m I : ℕ} (h3 : 3 * m ≤ 2 ^ I) {j c : ℕ} (hj : j < I) :
    S.it j (c + 2 ^ I + 3 * m) - S.it j c ≤ (2 ^ I) ^ 2 := by
  have := (S.it_F3i j (show c ≤ c + 2 ^ I + 3 * m by omega)).2
  have hp : 2 ^ j * 2 ≤ 2 ^ I := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hj
  have : 2 ^ j * (c + 2 ^ I + 3 * m - c) ≤ (2 ^ I) ^ 2 := by
    rw [show c + 2 ^ I + 3 * m - c = 2 ^ I + 3 * m by omega, sq]
    nlinarith
  omega

lemma window_len (_hm : 1 ≤ m) {j c : ℕ} (hj : j < 8 * m) :
    S.it j (c + 2 ^ (8 * m) + 3 * m) - S.it j c ≤ (2 ^ (8 * m)) ^ 2 :=
  window_len_gen (by have := Nat.lt_two_pow_self (n := 8 * m); omega) hj

/-- Step 2 of Lemma 7: pointwise transfer. -/
lemma pointwise_gen {m I R : ℕ} (h3 : 3 * m ≤ 2 ^ I) (hR : (2 ^ I) ^ 2 ≤ R) {j x y : ℕ}
    (hj : j < I) (hy1 : S.it j (x + m) ≤ y) (hy2 : y < S.it j (x + 2 * m)) :
    S.δg m I j x ≤ S.Hb R y - S.Hb m y := by
  have hT : 0 < 2 ^ I := by positivity
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ I * (x / 2 ^ I) := ⟨_, rfl⟩
  have hc1 : c ≤ x := hc ▸ (chunk_bounds _ x hT).1
  have hc2 : x < c + 2 ^ I := hc ▸ (chunk_bounds _ x hT).2
  have a1 := (S.it_F3i j (show x ≤ x + m by omega)).1
  have a2 := (S.it_F3i j (show x + 2 * m ≤ x + 3 * m by omega)).1
  have a3 := S.it_mono j hc1
  have a4 := S.it_mono j (show x + 2 * m ≤ c + 2 ^ I + 3 * m by omega)
  have a5 := S.it_mono j (show c ≤ c + 2 ^ I + 3 * m by omega)
  have wl := window_len_gen (S := S) (c := c) h3 hj
  have hO : S.Hb m y ≤ S.Otop m j x := S.top_mono (by omega) (by omega)
  have hL : S.Ltop m I c j ≤ S.Hb R y := S.top_mono (by omega) (by omega)
  unfold δg δ
  rw [← hc]
  linarith

lemma pointwise (hm : 1 ≤ m) (hR : (2 ^ (8 * m)) ^ 2 ≤ R) {j x y : ℕ} (hj : j < 8 * m)
    (hy1 : S.it j (x + m) ≤ y) (hy2 : y < S.it j (x + 2 * m)) :
    δc (S := S) m j x ≤ S.Hb R y - S.Hb m y :=
  pointwise_gen (by have := Nat.lt_two_pow_self (n := 8 * m); omega) hR hj hy1 hy2

end L7

/-- **Lemma 7, general form.** -/
theorem lemma7_gen (B m I R M θ : ℕ) (W : Finset (Fin (3 * m) → Bool)) (hm : 1 ≤ m)
    (hmB : 2 * B ≤ m) (h3 : 3 * m ≤ 2 ^ I) (hR : (2 ^ I) ^ 2 ≤ R) (hM : 4 * 2 ^ I ≤ M)
    (hWin : ∀ x < M, S.window m x ∈ W)
    (hcnt : (2 : ℚ) * (W.card * (16 ^ θ * (16 / 15) ^ I)) < 2 ^ I)
    (hW : ∀ p ≤ S.it (I - 1) M, ∀ q ≤ S.it (I - 1) M, S.h p - S.h q ≤ B) :
    ((θ + 1 : ℕ) : ℚ) / 16 ≤ ∑ j ∈ range I, (S.F R (S.it j M) - S.F m (S.it j M)) := by
  have hI : 1 ≤ I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h; simp at h3; omega
    · exact h
  set T := 2 ^ I
  have hT : 0 < T := by positivity
  have h2m : 2 * m ≤ T := by omega
  set K := M / T - 1
  have hK : M ≤ K * T + 2 * T := by
    have := Nat.lt_div_mul_add (a := M) hT
    have : 4 ≤ M / T := (Nat.le_div_iff_mul_le hT).mpr (by linarith)
    simp only [K]; rw [Nat.sub_mul]; omega
  have hK2 : K * T + T ≤ M := by
    have := Nat.div_mul_le_self M T
    have : 4 ≤ M / T := (Nat.le_div_iff_mul_le hT).mpr (by linarith)
    simp only [K]; rw [Nat.sub_mul]; omega
  set X := range (K * T)
  have hsum : ((K * T : ℕ) : ℤ) * ((θ + 1 : ℕ) : ℤ) ≤
      2 * ∑ x ∈ X, ∑ j ∈ range I, S.δg m I j x :=
    chunks_gen (S := S) W θ hcnt K (fun x hx => hWin x (by have hx' : x < K * T := hx; omega))
  have hXM : ∀ x ∈ X, x + 2 * m ≤ M := fun x hx => by simp only [X, mem_range] at hx; omega
  -- range facts
  have hrange : ∀ {i n}, i < I → n ≤ M → S.it i n ≤ S.it (I - 1) M := fun {i n} hi hn =>
    (S.it_mono i hn).trans (it_le_it M (by omega))
  have habs : ∀ {i p q}, i < I → p ≤ M → q ≤ M →
      |S.h (S.it i p) - S.h (S.it i q)| ≤ B := fun {i p q} hi hp hq =>
    abs_le.mpr ⟨by linarith [hW _ (hrange hi hq) _ (hrange hi hp)], hW _ (hrange hi hp) _ (hrange hi hq)⟩
  -- per level
  have level : ∀ j < I, (∑ x ∈ X, S.δg m I j x : ℚ) ≤
      4 * M * (S.F R (S.it j M) - S.F m (S.it j M)) := by
    intro j hj
    set Y := S.it j M
    have hY : M ≤ Y := le_it j M
    have hYpos : (0 : ℚ) < Y := by
      have : 0 < M := by omega
      exact_mod_cast (show 0 < Y by omega)
    set G : ℕ → ℤ := fun y => S.Hb R y - S.Hb m y
    have hG : ∀ y, 0 ≤ G y := fun y => by
      have := Hb_mono (S := S) (show m ≤ R by
        have : m ≤ T := by omega
        nlinarith) y
      simp only [G]; linarith
    -- sizes
    have size : ∀ x ∈ X, 3 ^ j * (m : ℤ) ≤ 2 * 2 ^ j * ((S.it j (x + 2 * m) : ℤ) - S.it j (x + m)) := by
      intro x hx
      have f := (S.F3ii B (x + m) (x + 2 * m) j fun i hi =>
        habs (by omega) (hXM x hx) (by linarith [hXM x hx])).1
      have p1 : (2 : ℤ) ^ j ≤ 3 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have p0 : (0 : ℤ) ≤ 2 ^ j := by positivity
      push_cast at f
      have hB : (2 * B : ℤ) ≤ m := by exact_mod_cast hmB
      nlinarith
    -- Σ_x |Y_x| δ ≤ m ΣG
    have mult := multiplicity X (fun x => S.it j (x + m)) (fun x => S.it j (x + 2 * m)) G Y m
      (fun y _ => hG y) (fun x hx => S.it_mono j (hXM x hx))
      (fun x1 _ x2 _ y h1 h2 h12 => by
        have := lt_of_le_of_lt h1 h2
        have := (S.it_strictMono j).lt_iff_lt.mp this
        omega)
    have chain : (3 ^ j * m : ℤ) * ∑ x ∈ X, S.δg m I j x ≤
        2 * 2 ^ j * (m * ∑ y ∈ range Y, G y) := by
      calc (3 ^ j * m : ℤ) * ∑ x ∈ X, S.δg m I j x
          = ∑ x ∈ X, (3 ^ j * m : ℤ) * S.δg m I j x := by rw [mul_sum]
        _ ≤ ∑ x ∈ X, 2 * 2 ^ j * (((S.it j (x + 2 * m) : ℤ) - S.it j (x + m)) * S.δg m I j x) := by
          refine sum_le_sum fun x hx => ?_
          have hδ : 0 ≤ S.δg m I j x := δg_nonneg m I j x
          nlinarith [size x hx]
        _ = 2 * 2 ^ j * ∑ x ∈ X, ∑ y ∈ Ico (S.it j (x + m)) (S.it j (x + 2 * m)), S.δg m I j x := by
          rw [← mul_sum]; congr 1
          refine sum_congr rfl fun x hx => ?_
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
          have := S.it_mono j (show x + m ≤ x + 2 * m by omega)
          push_cast [Nat.cast_sub this]; ring
        _ ≤ 2 * 2 ^ j * ∑ x ∈ X, ∑ y ∈ Ico (S.it j (x + m)) (S.it j (x + 2 * m)), G y := by
          gcongr with x hx y hy
          simp only [mem_Ico] at hy
          exact pointwise_gen h3 hR (by omega) hy.1 hy.2
        _ ≤ _ := by gcongr
    have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
    have chain2 : (3 ^ j : ℤ) * ∑ x ∈ X, S.δg m I j x ≤ 2 * 2 ^ j * ∑ y ∈ range Y, G y := by
      have : (m : ℤ) * (3 ^ j * ∑ x ∈ X, S.δg m I j x) ≤ m * (2 * 2 ^ j * ∑ y ∈ range Y, G y) := by
        linarith [chain]
      exact le_of_mul_le_mul_left this hm0
    -- 2^j Y ≤ 2·3^j M
    have hYb : (2 ^ j * Y : ℤ) ≤ 2 * 3 ^ j * M := by
      have f := (S.F3ii B 0 M j fun i hi => habs (by omega) (le_refl M) (Nat.zero_le M)).2
      simp only [it_zero, Nat.cast_zero, sub_zero] at f
      have f' : (2 : ℤ) ^ j * Y ≤ 3 ^ j * M + B * (3 ^ j - 2 ^ j) := f
      have p1 : (2 : ℤ) ^ j ≤ 3 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have p0 : (0 : ℤ) ≤ 2 ^ j := by positivity
      have hBM : (B : ℤ) ≤ M := by exact_mod_cast (show B ≤ M by omega)
      have k1 : (B : ℤ) * (3 ^ j - 2 ^ j) ≤ M * 3 ^ j :=
        mul_le_mul hBM (by linarith) (by linarith) (by positivity)
      linarith
    have hFG : S.F R Y - S.F m Y = (∑ y ∈ range Y, G y : ℤ) / (Y : ℚ) := by
      simp only [F, Gs, G, sum_sub_distrib]; push_cast; ring
    rw [hFG]
    have hGs : (0 : ℤ) ≤ ∑ y ∈ range Y, G y := sum_nonneg fun y _ => hG y
    set g : ℚ := ((∑ y ∈ range Y, G y : ℤ) : ℚ)
    set d : ℚ := ∑ x ∈ X, (S.δg m I j x : ℚ)
    have c2 : (3 : ℚ) ^ j * d ≤ 2 * 2 ^ j * g := by simp only [d, g]; exact_mod_cast chain2
    have c3 : (2 : ℚ) ^ j * Y ≤ 2 * 3 ^ j * M := by exact_mod_cast hYb
    have hg : 0 ≤ g := by simp only [g]; exact_mod_cast hGs
    have p3 : (0 : ℚ) < 3 ^ j := by positivity
    show d ≤ 4 * M * (g / Y)
    rw [mul_div_assoc', le_div_iff₀ hYpos]
    nlinarith [mul_le_mul_of_nonneg_left c3 hg]
  -- sum over levels
  have hlev : ∑ j ∈ range I, ∑ x ∈ X, (S.δg m I j x : ℚ) ≤
      ∑ j ∈ range I, 4 * (M : ℚ) * (S.F R (S.it j M) - S.F m (S.it j M)) :=
    sum_le_sum fun j hj => by exact_mod_cast level j (mem_range.mp hj)
  rw [← mul_sum, sum_comm] at hlev
  have hsumQ : ((K * T : ℕ) : ℚ) * ((θ + 1 : ℕ) : ℚ) ≤
      2 * ∑ x ∈ X, ∑ j ∈ range I, (S.δg m I j x : ℚ) := by
    have h1 := (Int.cast_le (R := ℚ)).mpr hsum
    push_cast at h1 ⊢
    exact h1
  have hKT : (M : ℚ) ≤ 2 * ((K * T : ℕ) : ℚ) := by exact_mod_cast (show M ≤ 2 * (K * T) by omega)
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hprod : (M : ℚ) / 2 * ((θ + 1 : ℕ) : ℚ) ≤ ((K * T : ℕ) : ℚ) * ((θ + 1 : ℕ) : ℚ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have : (M : ℚ) * (((θ + 1 : ℕ) : ℚ) / 16) ≤
      M * ∑ j ∈ range I, (S.F R (S.it j M) - S.F m (S.it j M)) := by
    nlinarith
  exact le_of_mul_le_mul_left this hMpos

/-- **Lemma 7, (3).** -/
theorem lemma7 (B m R M : ℕ) (hm : 1 ≤ m) (hmB : 2 * B ≤ m) (hR : (2 ^ (8 * m)) ^ 2 ≤ R)
    (hM : 4 * 2 ^ (8 * m) ≤ M)
    (hW : ∀ p ≤ S.it (8 * m - 1) M, ∀ q ≤ S.it (8 * m - 1) M, S.h p - S.h q ≤ B) :
    (m : ℚ) / 32 ≤ ∑ j ∈ range (8 * m), (S.F R (S.it j M) - S.F m (S.it j M)) := by
  have h3 : 3 * m ≤ 2 ^ (8 * m) := by have := Nat.lt_two_pow_self (n := 8 * m); omega
  have hcnt : (2 : ℚ) * ((univ : Finset (Fin (3 * m) → Bool)).card * (16 ^ (m / 2) * (16 / 15) ^ (8 * m))) < 2 ^ (8 * m) := by
    have hc : (univ : Finset (Fin (3 * m) → Bool)).card = 2 ^ (3 * m) := by simp
    rw [hc]; push_cast
    exact consts m hm
  have := lemma7_gen (S := S) B m (8 * m) R M (m / 2) univ hm hmB h3 hR hM (fun _ _ => mem_univ _) hcnt hW
  have hq : (m : ℚ) / 32 ≤ ((m / 2 + 1 : ℕ) : ℚ) / 16 := by
    have : (m : ℚ) ≤ 2 * ((m / 2 + 1 : ℕ) : ℚ) := by exact_mod_cast (show m ≤ 2 * (m / 2 + 1) by omega)
    linarith
  linarith

end Sys
end RG
end Kol
