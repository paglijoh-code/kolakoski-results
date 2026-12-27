import KolakoskiCore.DZRemark

/-!
# dekking-zero-one, Theorem 10(c)

* `theorem10c`: in a minimal `T`-periodic cycle other than `A_K` the strings of equal consecutive
  first-child colours are bounded.
* `theorem10c_growth`: every `h`-fold expansion in the cycle has length at least `c′(71/50)^h`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- A point whose first `m` first-child colours are all `c` is `E_c^m` of its `m`-th derivative. -/
lemma lf_iter_of_kp (c : Bool) : ∀ {m : ℕ} {y : ℤ → Bool}, y ∈ Xs → St m y →
    kp m y = replicate m c → y = (lf c)^[m] (Dz^[m] y)
  | 0, _, _, _, _ => rfl
  | m + 1, y, hy, hS, hk => by
    rw [kp, replicate_succ'] at hk
    obtain ⟨h1, h2⟩ := List.append_inj hk (by simp)
    have h2 : y 0 = c := by simpa using h2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      ← lf_iter_of_kp c (Dz_mem_Xs hy hS.1) hS.2 h1]
    exact (lf_Dz ⟨hy, hS.1, h2⟩).symm

lemma lf_true_iter {y : ℤ → Bool} (hy : y ∈ Xs) (m : ℕ) :
    (lf true)^[m] y = rf ((lf false)^[m] (rf y)) := by
  induction m with
  | zero => exact (rf_rf y).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      ← lf_rf (lf_iter_mem (rf_mem_Xs hy) false m) false]; rfl

/-- A subshift with arbitrarily long strings of equal first-child colours contains `z_K`. -/
lemma Kz_mem_of_strings {Y : Sh BX}
    (H : ∀ m, ∃ m' ≥ m, ∃ y ∈ Y.1, ∃ c, St m' y ∧ kp m' y = replicate m' c) : Kz ∈ Y.1 := by
  refine mem_of_agree fun n => ?_
  obtain ⟨m, hm, y, hy, c, hS, hk⟩ := H (n + 3)
  have hX := Y.2.sub hy
  have e := lf_iter_of_kp c hX hS hk
  have hD := St.iter hX hS
  cases c with
  | false =>
    refine ⟨y, hy, 0, fun k h1 h2 => ?_⟩
    rw [add_zero, e]
    exact lf_iter_agree hD (by omega) k (by omega) (by omega)
  | true =>
    refine ⟨y, hy, -1, fun k h1 h2 => ?_⟩
    rw [e, lf_true_iter hD]
    change (lf false)^[m] _ (-1 - (k + -1)) = _
    rw [show -1 - (k + -1) = -k by ring, lf_iter_agree (rf_mem_Xs hD) (by omega) _ (by omega)
      (by omega), Kz_symm]

/-- **Theorem 10(c), first part.** -/
theorem theorem10c {h : Hi BX} {p : ℕ} (hp : 1 ≤ p) (hper : ∀ i, h.1 (i + p) = h.1 i)
    (hm : ∀ i, MinSub (h.1 i).1) (hA : ∀ i, h.1 i ≠ AK) : ∃ n : ℕ, ∀ i, ∀ y ∈ (h.1 i).1, ∀ m c,
      St m y → kp m y = replicate m c → m ≤ n := by
  have h1 : ∀ i, ∃ n : ℕ, ∀ y ∈ (h.1 i).1, ∀ m c, St m y → kp m y = replicate m c → m ≤ n := by
    intro i
    by_contra! hc
    have : Kz ∈ (h.1 i).1 := Kz_mem_of_strings fun m => by
      obtain ⟨y, hy, m', c, h2, h3, h4⟩ := hc m
      exact ⟨m', h4.le, y, hy, c, h2, h3⟩
    exact hA i (MinSub_eq (hm i) (AK_sub this)).symm
  choose N hN using h1
  refine ⟨(Finset.range p).sup N, fun i y hy m c h2 h3 => ?_⟩
  have e : ∀ k i, h.1 (i + p * k) = h.1 i := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih => intro i; rw [mul_add, mul_one, ← add_assoc, hper, ih]
  have e2 := e (i / p) (i % p)
  rw [Nat.mod_add_div] at e2
  rw [e2] at hy
  exact (hN _ y hy m c h2 h3).trans
    (Finset.le_sup (f := N) (Finset.mem_range.2 (Nat.mod_lt _ hp)))

/-- The first `j` colours of the key are those of an iterated derivative. -/
lemma kp_add : ∀ (m j : ℕ) (y : ℤ → Bool), kp (j + m) y = kp j (Dz^[m] y) ++ kp m y
  | 0, j, y => by simp [kp]
  | m + 1, j, y => by
    rw [← add_assoc, kp, kp_add m j, kp, Function.iterate_succ_apply, append_assoc]

lemma St_add : ∀ {m j : ℕ} {y : ℤ → Bool}, St (j + m) y → St j (Dz^[m] y)
  | 0, _, _, h => h
  | m + 1, _, y, h => St_add (m := m) (y := Dz y) h.2

lemma St_mono : ∀ {k j : ℕ} {y : ℤ → Bool}, St (j + k) y → St k y
  | 0, _, _, _ => trivial
  | k + 1, _, y, h => ⟨h.1, St_mono (k := k) (y := Dz y) h.2⟩

lemma iter_mem : ∀ {k : ℕ} {Y : Sh BX} {y : ℤ → Bool}, y ∈ Y.1 → St k y → Dz^[k] y ∈ (T^[k] Y).1
  | 0, _, _, hy, _ => hy
  | k + 1, Y, y, hy, hS => iter_mem (k := k) (Y := T Y) (y := Dz y)
      ⟨y, hy, DD_of_isRS hS.1⟩ hS.2

/-- A `1` keeps a single descendant while its colours are `1`. -/
lemma W_false (ts : List Bool) : (∃ j, ts = replicate j false ∧ W false ts = [false]) ∨
    ∃ j ts', ts = replicate j false ++ true :: ts' ∧ W false ts = W true ts' := by
  induction ts with
  | nil => exact .inl ⟨0, rfl, rfl⟩
  | cons t ts ih =>
    cases t with
    | true => exact .inr ⟨0, ts, rfl, rfl⟩
    | false =>
      have e : W false (false :: ts) = W false ts := rfl
      rw [e]
      rcases ih with ⟨j, h1, h2⟩ | ⟨j, ts', h1, h2⟩
      · exact .inl ⟨j + 1, by rw [h1]; rfl, h2⟩
      · exact .inr ⟨j + 1, ts', by rw [h1]; rfl, h2⟩

/-- **Theorem 10(c), second part.** Every `h`-fold expansion of a letter in the cycle, even of a
`1`, has length at least `c′(71/50)^h`. -/
theorem theorem10c_growth {h : Hi BX} {p : ℕ} (hp : 1 ≤ p) (hper : ∀ i, h.1 (i + p) = h.1 i)
    (hm : ∀ i, MinSub (h.1 i).1) (hA : ∀ i, h.1 i ≠ AK) : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ y ∈ (h.1 i).1,
      ∀ m, St m y → c * (71 / 50) ^ m ≤ (W (Dz^[m] y 0) (kp m y)).length := by
  obtain ⟨n, hn⟩ := theorem10c hp hper hm hA
  obtain ⟨c, hc, H⟩ := fr_29.tile_ge (by norm_num)
  norm_num at H
  have hq : (1 : ℝ) ≤ 71 / 50 := by norm_num
  have hpos : (0 : ℝ) < (71 / 50) ^ (n + 1) := by positivity
  refine ⟨min c 1 / (71 / 50) ^ (n + 1), by positivity, fun i y hy m hS => ?_⟩
  have hX := (h.1 i).2.sub hy
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have key : ∀ ts : List Bool, m ≤ ts.length + (n + 1) →
      min c 1 * (71 / 50 : ℝ) ^ m ≤ (W true ts).length * (71 / 50) ^ (n + 1) := by
    intro ts hl
    calc min c 1 * (71 / 50 : ℝ) ^ m ≤ c * (71 / 50) ^ (ts.length + (n + 1)) :=
          mul_le_mul (min_le_left _ _) (pow_le_pow_right₀ hq hl) (by positivity) hc.le
      _ = c * (71 / 50) ^ ts.length * (71 / 50) ^ (n + 1) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (H ts) hpos.le
  have hl : (kp m y).length = m := length_kp _ _
  cases hb : Dz^[m] y 0 with
  | true => exact key _ (by omega)
  | false =>
    have hle : ∀ j ts', kp m y = replicate j false ++ ts' → j ≤ n := by
      intro j ts' e
      have hj : j + ts'.length = m := by rw [← hl, e]; simp
      obtain ⟨k, rfl⟩ : ∃ k, m = j + k := ⟨m - j, by omega⟩
      rw [kp_add] at e
      obtain ⟨e1, -⟩ := List.append_inj e (by simp)
      have hS' : St (j + k) y := hS
      have e2 : ∀ q, h.1 (i + p * q) = h.1 i := fun q => by
        induction q with
        | zero => rfl
        | succ q ih => rw [mul_add, mul_one, ← add_assoc, hper, ih]
      have hk : k ≤ p * k := Nat.le_mul_of_pos_left k hp
      rw [← e2 k, show i + p * k = (i + p * k - k) + k by omega] at hy
      have h3 := iter_mem hy (St_mono hS')
      rw [T_iter] at h3
      exact hn _ _ h3 j false (St_add hS') e1
    rcases W_false (kp m y) with ⟨j, h1, h2⟩ | ⟨j, ts', h1, h2⟩
    · rw [h2]
      have := hle j [] (by simpa using h1)
      have hj : m = j := by rw [← hl, h1]; simp
      simp only [length_singleton, Nat.cast_one, one_mul]
      calc min c 1 * (71 / 50 : ℝ) ^ m ≤ 1 * (71 / 50) ^ (n + 1) :=
          mul_le_mul (min_le_right _ _) (pow_le_pow_right₀ hq (by omega)) (by positivity) one_pos.le
        _ = _ := one_mul _
    · rw [h2]
      refine key _ ?_
      have := hle j _ h1
      have : j + (ts'.length + 1) = m := by rw [← hl, h1]; simp
      omega

end Ray
end DZ
end Kol
