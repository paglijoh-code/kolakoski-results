/-
dekking-zero-one, §9.7, (i) ⟹ (ii): padded markers. An LR point has boundedly many keys.
-/
import KolakoskiCore.DZLR

/-!
* `cu h y m`: the position in `y` of the `m`-th cut of `Δ^h y`, for an `h`-start `0` of `y`.
* `marker`: the key of an `h`-start is certified by a window inside seven consecutive `h`-tiles.
* `LR.keys_le`: if `x` is LR with constant `C` then `|K_h(x)| ≤ 49 C²` for all `h`.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- The position in `y` of the cut `m` of `Δ^h y`. -/
noncomputable def cu : ℕ → (ℤ → Bool) → ℤ → ℤ
  | 0, _, m => m
  | h + 1, y, m => rs y (cu h (Dz y) m)

lemma strictMono_cu : ∀ {h : ℕ} {y : ℤ → Bool}, y ∈ Xs → St h y → StrictMono (cu h y)
  | 0, _, _, _ => strictMono_id
  | _ + 1, _, hy, hS => (strictMono_rs (noTri_of_mem_Xs hy) hS.1).comp
      (strictMono_cu (Dz_mem_Xs hy hS.1) hS.2)

@[simp] lemma cu_zero : ∀ (h : ℕ) (y : ℤ → Bool), cu h y 0 = 0
  | 0, _ => rfl
  | h + 1, y => by rw [cu, cu_zero h, rs_zero]

lemma St_cu : ∀ {h : ℕ} {y : ℤ → Bool}, y ∈ Xs → St h y → ∀ m, St h (zsh (cu h y m) y) ∧
    Dz^[h] (zsh (cu h y m) y) = zsh m (Dz^[h] y)
  | 0, _, _, _, _ => ⟨trivial, rfl⟩
  | h + 1, y, hy, hS, m => by
    have hN := noTri_of_mem_Xs hy
    obtain ⟨h1, h2⟩ := St_cu (Dz_mem_Xs hy hS.1) hS.2 m
    rw [cu]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [isRS_zsh, zero_add]; exact isRS_rs hN hS.1 _
    · rw [Dz_shift hN hS.1]; exact h1
    · rw [Function.iterate_succ_apply, Dz_shift hN hS.1, h2]; rfl

lemma cu_shift : ∀ {h : ℕ} {y : ℤ → Bool}, y ∈ Xs → St h y → ∀ m j,
    cu h (zsh (cu h y m) y) j = cu h y (m + j) - cu h y m
  | 0, _, _, _, _, _ => by simp [cu]
  | h + 1, y, hy, hS, m, j => by
    have hN := noTri_of_mem_Xs hy
    have h1 := cu_shift (Dz_mem_Xs hy hS.1) hS.2 m j
    simp only [cu]
    rw [Dz_shift hN hS.1, h1, rs_shift hN hS.1]
    congr 2; ring

/-- Every `h`-start of `y` is a cut. -/
lemma exists_cu : ∀ {h : ℕ} {y : ℤ → Bool}, y ∈ Xs → St h y → ∀ a, St h (zsh a y) →
    ∃ m, a = cu h y m
  | 0, _, _, _, a, _ => ⟨a, rfl⟩
  | h + 1, y, hy, hS, a, ha => by
    have hN := noTri_of_mem_Xs hy
    have h1 := ha.1
    rw [isRS_zsh, zero_add] at h1
    obtain ⟨n, rfl⟩ := exists_rs_eq hN hS.1 h1
    have h2 := ha.2
    rw [Dz_shift hN hS.1] at h2
    obtain ⟨m, rfl⟩ := exists_cu (Dz_mem_Xs hy hS.1) hS.2 n h2
    exact ⟨m, rfl⟩

/-- Three consecutive runs have total length at least four. -/
lemma four_le_rs {y : ℤ → Bool} (hy : y ∈ Xs) (h0 : IsRS y 0) (k : ℤ) :
    rs y k + 4 ≤ rs y (k + 3) := by
  have hN := noTri_of_mem_Xs hy
  have hD := noTri_of_mem_Xs (Dz_mem_Xs hy h0)
  have e1 := rs_succ_eq hN h0 k
  have e2 := rs_succ_eq hN h0 (k + 1)
  have e3 := rs_succ_eq hN h0 (k + 1 + 1)
  have h3 := three_mem hD k (le_refl 3)
  rw [wd, List.mem_ofFn] at h3
  obtain ⟨i, hi⟩ := h3
  rw [show k + 3 = k + 1 + 1 + 1 by ring, e3, e2, e1]
  have hv : ∀ b, (1 : ℤ) ≤ val b := fun b => by cases b <;> simp [val]
  have := hv (Dz y k); have := hv (Dz y (k + 1)); have := hv (Dz y (k + 1 + 1))
  have ht : (val true : ℤ) = 2 := rfl
  obtain ⟨i, hi3⟩ := i
  interval_cases i
  · simp only [Nat.cast_zero, add_zero] at hi; rw [hi]; omega
  · simp only [Nat.cast_one] at hi; rw [hi]; omega
  · rw [show k + ((2 : ℕ) : ℤ) = k + 1 + 1 by push_cast; ring] at hi; rw [hi]; omega

/-- Agreement on a window gives agreement of the run starts inside it. -/
lemma rs_agree {y y' : ℤ → Bool} (hy : NoTri y) (hy' : NoTri y') (h0 : IsRS y 0) {α β : ℤ}
    (hα : α ≤ 0) (hβ : 0 ≤ β) (h : ∀ k, rs y α - 1 ≤ k → k < rs y β + 1 → y' k = y k) :
    IsRS y' 0 ∧ ∀ k, α ≤ k → k ≤ β → rs y' k = rs y k := by
  have hm := strictMono_rs hy h0
  have a0 : rs y α ≤ 0 := by have := hm.monotone hα; rwa [rs_zero] at this
  have b0 : 0 ≤ rs y β := by have := hm.monotone hβ; rwa [rs_zero] at this
  have hRS : ∀ q, rs y α ≤ q → q ≤ rs y β → (IsRS y' q ↔ IsRS y q) := fun q h1 h2 => by
    rw [IsRS, IsRS, h _ (by omega) (by omega), h _ (by omega) (by omega)]
  have h0' : IsRS y' 0 := (hRS 0 a0 b0).2 h0
  have hm' := strictMono_rs hy' h0'
  refine ⟨h0', ?_⟩
  have fwd : ∀ n : ℕ, (n : ℤ) ≤ β → rs y' n = rs y n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ih := ih (by push_cast at hn; omega)
      push_cast at hn ⊢
      have l1 := hm (show (n : ℤ) < n + 1 by omega)
      have l1' := hm' (show (n : ℤ) < n + 1 by omega)
      have l2 := hm.monotone hn
      have l3 := hm.monotone (show (0 : ℤ) ≤ n by omega)
      rw [rs_zero] at l3
      obtain ⟨j, hj⟩ := exists_rs_eq hy' h0' ((hRS (rs y (n + 1)) (by omega) l2).2 (isRS_rs hy h0 _))
      have j1 : (n : ℤ) < j := hm'.lt_iff_lt.1 (by omega)
      have l4 := hm'.monotone (show (n : ℤ) + 1 ≤ j by omega)
      obtain ⟨i, hi⟩ := exists_rs_eq hy h0 ((hRS (rs y' (n + 1)) (by omega) (by omega)).1
        (isRS_rs hy' h0' _))
      have i1 : (n : ℤ) < i := hm.lt_iff_lt.1 (by omega)
      have l5 := hm.monotone (show (n : ℤ) + 1 ≤ i by omega)
      omega
  have bwd : ∀ n : ℕ, α ≤ -(n : ℤ) → rs y' (-(n : ℤ)) = rs y (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ih := ih (by push_cast at hn; omega)
      set c : ℤ := -((n + 1 : ℕ) : ℤ) with hc
      have hc1 : -(n : ℤ) = c + 1 := by rw [hc]; push_cast; ring
      rw [hc1] at ih
      have l1 := hm (show c < c + 1 by omega)
      have l1' := hm' (show c < c + 1 by omega)
      have l2 := hm.monotone hn
      have l3 := hm.monotone (show c + 1 ≤ 0 by omega)
      rw [rs_zero] at l3
      obtain ⟨j, hj⟩ := exists_rs_eq hy' h0' ((hRS (rs y c) l2 (by omega)).2 (isRS_rs hy h0 _))
      have j1 : j < c + 1 := hm'.lt_iff_lt.1 (by omega)
      have l4 := hm'.monotone (show j ≤ c by omega)
      obtain ⟨i, hi⟩ := exists_rs_eq hy h0 ((hRS (rs y' c) (by omega) (by omega)).1
        (isRS_rs hy' h0' _))
      have i1 : i < c + 1 := hm.lt_iff_lt.1 (by omega)
      have l5 := hm.monotone (show i ≤ c by omega)
      omega
  intro k h1 h2
  rcases le_total 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk; exact fwd n h2
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have e : k = -(n : ℤ) := by omega
    subst e; exact bwd n h1

/-- **Padded markers**: a window inside the seven tiles around an `h`-start, with three letters to
spare on each side, certifies the start and its key. -/
lemma marker : ∀ (h : ℕ) {y : ℤ → Bool}, y ∈ Xs → St h y → ∃ α β : ℤ, 0 ≤ α ∧ 1 ≤ β ∧
    α + 3 ≤ -cu h y (-3) ∧ β + 3 ≤ cu h y 4 ∧
    ∀ y' ∈ Xs, (∀ k, -α ≤ k → k < β → y' k = y k) →
      St h y' ∧ kp h y' = kp h y ∧ Dz^[h] y' 0 = Dz^[h] y 0
  | 0, y, _, _ => ⟨0, 1, le_rfl, le_rfl, by simp [cu], by simp [cu], fun y' _ h =>
      ⟨trivial, rfl, h 0 (by norm_num) (by norm_num)⟩⟩
  | h + 1, y, hy, hS => by
    have hN := noTri_of_mem_Xs hy
    have hD := Dz_mem_Xs hy hS.1
    have hm := strictMono_rs hN hS.1
    obtain ⟨α, β, h1, h2, h3, h4, H⟩ := marker h hD hS.2
    have a0 := hm.monotone (show -α ≤ 0 by omega)
    have b0 := hm (show 0 < β by omega)
    rw [rs_zero] at a0 b0
    refine ⟨1 - rs y (-α), rs y β + 1, by omega, by omega, ?_, ?_, fun y' hy' hag => ?_⟩
    · have := hm.monotone (show cu h (Dz y) (-3) ≤ -α - 3 by omega)
      have h5 := four_le_rs hy hS.1 (-α - 3)
      rw [sub_add_cancel] at h5
      rw [cu]; omega
    · have := hm.monotone h4
      have h5 := four_le_rs hy hS.1 β
      rw [cu]; omega
    · have hN' := noTri_of_mem_Xs hy'
      obtain ⟨h0', hr⟩ := rs_agree (α := -α) (β := β) hN hN' hS.1 (by omega) (by omega)
        fun k k1 k2 => hag k (by omega) k2
      obtain ⟨g1, g2, g3⟩ := H (Dz y') (Dz_mem_Xs hy' h0') fun k k1 k2 => by
        have e1 := rs_succ_eq hN hS.1 k
        have e2 := rs_succ_eq hN' h0' k
        rw [hr k k1 (by omega), hr (k + 1) (by omega) (by omega)] at e2
        have : (val (Dz y' k) : ℤ) = val (Dz y k) := by omega
        revert this; cases Dz y' k <;> cases Dz y k <;> simp [val]
      refine ⟨⟨h0', g1⟩, ?_, ?_⟩
      · rw [kp, kp, g2, hag 0 (by omega) (by omega)]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact g3

/-- The key of the `h`-start `a` of `x`. -/
noncomputable def ky (h : ℕ) (x : ℤ → Bool) (a : ℤ) : Bool × List Bool :=
  (Dz^[h] (zsh a x) 0, kp h (zsh a x))

lemma Lg_zsh_single (a : ℤ) (x : ℤ → Bool) : Lg {zsh a x} = Lg {x} := by
  ext w; constructor
  · rintro ⟨_, rfl, b, hb⟩; rw [wd_zsh] at hb; exact ⟨x, rfl, _, hb⟩
  · rintro ⟨_, rfl, b, hb⟩
    exact ⟨_, rfl, b - a, by rw [wd_zsh]; convert hb using 2; ring⟩

/-- An occurrence of a window of `x` inside another one, as an equality of letters. -/
lemma occ_window {x : ℤ → Bool} {s t : ℤ} {l L : ℕ} (h : wd x s l <:+: wd x t L) :
    ∃ r : ℤ, t ≤ r ∧ r + l ≤ t + L ∧ ∀ i : ℤ, 0 ≤ i → i < l → x (r + i) = x (s + i) := by
  obtain ⟨A, D, e⟩ := h
  have hl := congrArg List.length e
  simp only [length_append, length_wd] at hl
  refine ⟨t + A.length, by omega, by push_cast [← hl]; omega, fun i h0 h1 => ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < l := by omega
  have e1 := congrArg (fun w : List Bool => w[A.length + n]?) e
  beta_reduce at e1
  rw [append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hn), wd, wd, List.getElem?_ofFn,
    List.getElem?_ofFn, dite_eq_left hn, dite_eq_left (by omega)] at e1
  simp only [Option.some.injEq] at e1
  rw [e1]; congr 1; push_cast; ring

/-- **(i) ⟹ (ii)**: an LR point has at most `49 C²` keys at every depth. -/
theorem LR.keys_le {x : ℤ → Bool} (hx : x ∈ Xs) (h : LR {x}) : ∃ C₀, ∀ n, (K n x).ncard ≤ C₀ := by
  classical
  obtain ⟨C, hC, H⟩ := h
  refine ⟨49 * C ^ 2, fun n => ?_⟩
  -- we may take `0` to be an `n`-start
  obtain ⟨⟨_, a, hSa, -⟩⟩ : Nonempty (K n x) :=
    ((ncard_pos (finite_K n x)).1 (one_le_K hx)).to_subtype
  rw [← K_zsh n x a]
  rw [← Lg_zsh_single a x] at H
  have hy : zsh a x ∈ Xs := zsh_mem_Xs hx a
  generalize zsh a x = y at hSa H hy
  clear hx
  have hocc : ∀ (l : ℕ), 1 ≤ l → ∀ s t : ℤ, ∃ r : ℤ, t ≤ r ∧ r + l ≤ t + (C * l : ℕ) ∧
      ∀ i : ℤ, 0 ≤ i → i < l → y (r + i) = y (s + i) := fun l hl s t =>
    occ_window (H l hl _ (wd_mem_Lg rfl t (C * l)) (length_wd _ _ _) _ (wd_mem_Lg rfl s l)
      (length_wd _ _ _))
  set c := cu n y with hc
  have hcm : StrictMono c := strictMono_cu hy hSa
  have hS : ∀ m, St n (zsh (c m) y) := fun m => (St_cu hy hSa m).1
  have hmk := fun m => marker n (zsh_mem_Xs hy (c m)) (hS m)
  choose α β h1 h2 h3 h4 h5 using hmk
  have h3' : ∀ m, α m + 3 ≤ c m - c (m - 3) := fun m => by
    have := h3 m; rw [hc, cu_shift hy hSa] at this; rw [sub_eq_add_neg m 3]; rw [hc]; omega
  have h4' : ∀ m, β m + 3 ≤ c (m + 4) - c m := fun m => by
    have := h4 m; rwa [hc, cu_shift hy hSa] at this
  -- a copy of the marker window gives a start with the same key
  have copy : ∀ m r, (∀ i : ℤ, 0 ≤ i → i < α m + β m → y (r + i) = y (c m - α m + i)) →
      ∃ j, r + α m = c j ∧ ky n y (c j) = ky n y (c m) := by
    intro m r hr
    obtain ⟨g1, g2, g3⟩ := h5 m (zsh (r + α m) y) (zsh_mem_Xs hy _) fun k k1 k2 => by
      rw [zsh_apply, zsh_apply]
      have := hr (k + α m) (by omega) (by omega)
      rw [show k + (r + α m) = r + (k + α m) by ring, this]; congr 1; ring
    obtain ⟨j, hj⟩ := exists_cu hy hSa _ g1
    refine ⟨j, hj, ?_⟩
    have hj' : c j = r + α m := hj.symm
    rw [ky, ky, hj', g2, g3]
  -- the shortest marker
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∀ m, α m₀ + β m₀ ≤ α m + β m := by
    have hne : (range fun m => (α m + β m).toNat).Nonempty := range_nonempty _
    obtain ⟨m₀, h⟩ := Nat.sInf_mem hne
    refine ⟨m₀, fun m => ?_⟩
    have h6 := Nat.sInf_le (s := range fun m => (α m + β m).toNat) ⟨m, rfl⟩
    rw [← h] at h6
    have := h1 m; have := h2 m; have := h1 m₀; have := h2 m₀
    beta_reduce at h6; omega
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ α m₀ + β m₀ by
    have := h1 m₀; have := h2 m₀; omega)
  have hl1 : 1 ≤ l := by have := h1 m₀; have := h2 m₀; omega
  -- tiles are short
  have tile : ∀ m, c (m + 1) - c m ≤ (C * l : ℕ) := by
    intro m
    by_contra hcon
    obtain ⟨r, r1, r2, r3⟩ := hocc l hl1 (c m₀ - α m₀) (c m + 1)
    obtain ⟨j, hj, -⟩ := copy m₀ r fun i i1 i2 => r3 i i1 (by omega)
    have := h1 m₀; have := h2 m₀
    have j1 : m < j := hcm.lt_iff_lt.1 (by omega)
    have j2 : j < m + 1 := hcm.lt_iff_lt.1 (by omega)
    omega
  have tiles : ∀ m (k : ℕ), c (m + k) - c m ≤ k * (C * l : ℕ) := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have := tile (m + k)
      push_cast at this ih ⊢
      rw [← add_assoc]; linarith
  -- seven tiles are long
  have seven : ∀ m, (l : ℤ) ≤ c (m + 7) - c m := by
    intro m
    have e1 := h3' (m + 3); have e2 := h4' (m + 3); have e3 := hm₀ (m + 3)
    rw [add_sub_cancel_right] at e1
    rw [show m + 3 + 4 = m + 7 by ring] at e2
    omega
  have sevens : ∀ k : ℕ, (k : ℤ) * l ≤ c (7 * k) := by
    intro k
    induction k with
    | zero => simp [hc]
    | succ k ih =>
      have := seven (7 * k)
      push_cast; rw [mul_add, mul_one]; linarith
  -- all keys occur among the first cuts
  have hsub : K n y ⊆ ((Finset.range (49 * C ^ 2)).image fun j : ℕ => ky n y (c j) : Finset _) := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨m, rfl⟩ := exists_cu hy hSa b hb
    change ky n y (c m) ∈ _
    have hlen : α m + β m ≤ (7 * (C * l) : ℕ) := by
      have e1 := h3' m; have e2 := h4' m
      have e3 := tiles (m - 3) 7
      rw [show m - 3 + ((7 : ℕ) : ℤ) = m + 4 by push_cast; ring] at e3
      push_cast at e3 ⊢; omega
    obtain ⟨r, r1, r2, r3⟩ := hocc (7 * (C * l)) (by nlinarith) (c m - α m) 0
    obtain ⟨j, hj, hk⟩ := copy m r fun i i1 i2 => r3 i i1 (by omega)
    have := h1 m; have := h2 m
    have j0 : 0 ≤ j := hcm.le_iff_le.1 (by
      have : c 0 = 0 := cu_zero _ _
      omega)
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le j0
    rw [Finset.coe_image]
    refine ⟨i, ?_, hk⟩
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hi
    push Not at hi
    have e1 := sevens (7 * C ^ 2)
    have e2 := hcm.monotone (show 7 * ((7 * C ^ 2 : ℕ) : ℤ) ≤ i by
      have hi' : (49 * C ^ 2 : ℤ) ≤ i := by exact_mod_cast hi
      push_cast; linarith)
    have e3 : c i < (C * (7 * (C * l)) : ℕ) := by omega
    push_cast at e1 e2 e3
    nlinarith
  refine (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

end DZ
end Kol
