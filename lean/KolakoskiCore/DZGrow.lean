import KolakoskiCore.DZHull
import KolakoskiCore.DekkingAnchor

/-!
# dekking-zero-one §9.2: lengths of expansions (Lemma 9.2)

* `Bnd r`: letter counts of smooth words are at most `r|u| + O(1)`.
* `fr_step`: `Bnd r → Bnd (1/2 + r/(4(2-r)²))`; `fr_29`: `Bnd (29/50)`.
* `Bnd.length_le`, `Bnd.le_length`: `(2-r)|v| - C ≤ |E_b v| ≤ (1+r)|v| + C`.
* `Bnd.tile_ge`, `Bnd.iter_le`: tile lengths. Input (9.0) of the note is `Bnd 0.50008`.
-/

namespace Kol
namespace DZ
open List TT TZ OM Set FG

/-! ### Smooth words from their derivatives -/

lemma smooth_Dw {u : List Bool} (h : DB.Smooth u) : DB.Smooth (DB.Dw u) := fun k n hn =>
  h (k + 1) n (by rwa [Function.iterate_succ_apply])

lemma dl_split (r : List ℕ) : ∃ q : List ℕ, q.length ≤ 1 ∧ r = DB.dl r ++ q := by
  unfold DB.dl
  split_ifs with h
  · refine ⟨[1], by simp, ?_⟩
    have hne : r ≠ [] := by rintro rfl; simp at h
    rw [getLast?_eq_some_getLast hne] at h
    conv_lhs => rw [← dropLast_append_getLast hne, Option.some.inj h]
  · exact ⟨[], by simp, by simp⟩

lemma d1_split (r : List ℕ) : ∃ p : List ℕ, p.length ≤ 1 ∧ r = p ++ DB.d1 r := by
  unfold DB.d1
  split_ifs with h
  · cases r with
    | nil => simp at h
    | cons a r => exact ⟨[a], by simp, by simp⟩
  · exact ⟨[], by simp, by simp⟩

/-- A smooth word is an expansion of its derivative with at most one more run at each end. -/
theorem smooth_form {u : List Bool} (h : DB.Smooth u) :
    ∃ b p q, p.length ≤ 1 ∧ q.length ≤ 1 ∧ u = E b (p ++ DB.Dw u ++ q) := by
  cases u with
  | nil => exact ⟨true, [], [], by simp, by simp, rfl⟩
  | cons a t =>
    obtain ⟨p, hp, e1⟩ := d1_split (DB.rl (a :: t))
    obtain ⟨q, hq, e2⟩ := dl_split (DB.d1 (DB.rl (a :: t)))
    refine ⟨a, p.map (· == 2), q.map (· == 2), by simpa, by simpa, ?_⟩
    rw [DB.Dw, ← map_append, ← map_append, append_assoc, ← e2, ← e1, Dek.E_unrl, map_map]
    conv_lhs => rw [← Dek.unrl_rl a t]
    congr 1
    conv_lhs => rw [← map_id (DB.rl (a :: t))]
    refine map_congr_left fun n hn => ?_
    have h1 := Dek.rl_pos _ n hn
    have h2 := h 0 n hn
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · rfl
    · rfl

/-! ### Counts -/

lemma length_E' (b : Bool) (w : List Bool) : (E b w).length = w.length + w.count true := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih => cases x <;> simp [E, ih, val] <;> omega

lemma count_add (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp <;> omega

lemma abs_d_le (w : List Bool) : |d w| ≤ w.length := by
  have := count_add w
  rw [abs_le, d]; constructor <;> omega

/-- The two colours of an expansion have counts within a factor two. -/
lemma count_E (b : Bool) (w : List Bool) : (E b w).count b ≤ 2 * (E b w).count (!b) + 2 ∧
    (E b w).count (!b) ≤ 2 * (E b w).count b := by
  induction w generalizing b with
  | nil => simp [E]
  | cons x w ih =>
    have := ih (!b)
    rw [Bool.not_not] at this
    cases x <;> cases b <;> simp [E, val] at this ⊢ <;> omega

/-- Second lift: the discrepancy of `E_b E_c v` is at most half the number of ones of `v`. -/
lemma d_EE (b c : Bool) (v : List Bool) : -(v.count false : ℤ) ≤ 2 * (eps b * d (E b (E c v))) ∧
    2 * (eps b * d (E b (E c v))) ≤ 3 + v.count false := by
  induction v generalizing b c with
  | nil => simp [E, d]
  | cons a v ih =>
    cases a
    · have h := ih (!b) (!c)
      have e : d (E b (E c (false :: v))) = eps b * val c + d (E (!b) (E (!c) v)) := by
        simp [E, val, d_append, d_replicate]
      rw [e, mul_add, ← mul_assoc]
      rw [eps_not] at h
      have : eps b * eps b = 1 := by cases b <;> rfl
      rw [this]
      simp only [count_cons_self, Nat.cast_add, Nat.cast_one]
      have hc : (val c : ℤ) = 1 ∨ (val c : ℤ) = 2 := by cases c <;> simp [val]
      constructor <;> rcases hc with hc | hc <;> rw [hc] <;> linarith [h.1, h.2]
    · have h := ih b (!c)
      have e : d (E b (E c (true :: v))) = d (E b (E (!c) v)) := by
        simp only [E, val, d_append, d_replicate, eps_not, replicate_succ, replicate_zero,
          cons_append, nil_append, ite_true, Bool.not_not]
        cases c <;> simp
      rw [e]
      simpa using h

lemma abs_d_EE (b c : Bool) (v : List Bool) : 2 * |d (E b (E c v))| ≤ 3 + v.count false := by
  have h := d_EE b c v
  have : (0 : ℤ) ≤ v.count false := by positivity
  rcases (by cases b <;> simp [eps] : eps b = 1 ∨ eps b = -1) with hb | hb <;> rw [hb] at h <;>
    rcases abs_cases (d (E b (E c v))) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> linarith [h.1, h.2]

/-- `|#₂ - #₁|` of a smooth word is at most half the ones of its second derivative, up to `O(1)`. -/
lemma abs_d_smooth {u : List Bool} (h : DB.Smooth u) :
    2 * |d u| ≤ 13 + (DB.Dw (DB.Dw u)).count false := by
  obtain ⟨b, p, q, hp, hq, e⟩ := smooth_form h
  obtain ⟨c, p', q', hp', hq', e'⟩ := smooth_form (smooth_Dw h)
  set w := DB.Dw u
  set v := DB.Dw w
  have h1 := abs_d_EE (b ^^ p.length.bodd) c (p' ++ v ++ q')
  rw [← e'] at h1
  have c1 : ∀ (z : Bool) (l : List Bool), l.length ≤ 1 → |d (E z l)| ≤ 2 := fun z l hl => by
    refine (abs_d_le _).trans ?_
    have := length_E' z l
    have := count_add l
    omega
  have h2 := c1 b p hp
  have h3 := c1 (b ^^ (p ++ w).length.bodd) q hq
  have h4 : (p' ++ v ++ q').count false ≤ v.count false + 2 := by
    rw [count_append, count_append]
    have := count_le_length (a := false) (l := p')
    have := count_le_length (a := false) (l := q')
    omega
  have h5 : d u = d (E b p) + d (E (b ^^ p.length.bodd) w)
      + d (E (b ^^ (p ++ w).length.bodd) q) := by
    conv_lhs => rw [e]
    rw [E_append, E_append, d_append, d_append]
  have h6 := abs_add_three (d (E b p)) (d (E (b ^^ p.length.bodd) w))
    (d (E (b ^^ (p ++ w).length.bodd) q))
  rw [← h5] at h6
  omega

/-- Letter counts of smooth words are at most `r|u| + O(1)`. -/
def Bnd (r : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ u, DB.Smooth u → ∀ c, (u.count c : ℝ) ≤ r * u.length + C

lemma fr_zero : Bnd (2 / 3) := by
  refine ⟨2, by norm_num, fun u hu c => ?_⟩
  obtain ⟨b, p, q, -, -, e⟩ := smooth_form hu
  have h := count_E b (p ++ DB.Dw u ++ q)
  rw [← e] at h
  have h2 := count_add u
  have : 3 * u.count c ≤ 2 * u.length + 2 := by cases b <;> cases c <;> simp at h <;> omega
  have : (3 : ℝ) * u.count c ≤ 2 * u.length + 2 := by exact_mod_cast this
  linarith

/-- `|v| ≤ |u|/(2-r) + O(1)` for `v = D(u)`. -/
lemma Bnd.dw_le {r : ℝ} (hr : r < 2) {C : ℝ}
    (H : ∀ u, DB.Smooth u → ∀ c, (u.count c : ℝ) ≤ r * u.length + C) {u : List Bool}
    (hu : DB.Smooth u) : ((DB.Dw u).length : ℝ) ≤ (u.length + C) / (2 - r) := by
  rw [le_div_iff₀ (by linarith)]
  obtain ⟨b, p, q, -, -, e⟩ := smooth_form hu
  have h1 := H _ (smooth_Dw hu) false
  have h2 := count_add (DB.Dw u)
  have h3 : (DB.Dw u).length + (DB.Dw u).count true ≤ u.length := by
    conv_rhs => rw [e, length_E']
    simp only [length_append, count_append]; omega
  have h4 : ((DB.Dw u).length : ℝ) + (DB.Dw u).count true ≤ u.length := by exact_mod_cast h3
  have h5 : ((DB.Dw u).count true : ℝ) + (DB.Dw u).count false = (DB.Dw u).length := by
    exact_mod_cast h2
  linarith

theorem fr_step {r : ℝ} (h0 : 0 ≤ r) (hr : r < 2) (h : Bnd r) :
    Bnd (1 / 2 + r / (4 * (2 - r) ^ 2)) := by
  obtain ⟨C, hC, H⟩ := h
  have hp : 0 < 2 - r := by linarith
  refine ⟨13 / 4 + (r * ((C / (2 - r) + C) / (2 - r)) + C) / 4, by positivity, fun u hu c => ?_⟩
  have h1 := abs_d_smooth hu
  have h2 := H _ (smooth_Dw (smooth_Dw hu)) false
  have h3 := Bnd.dw_le hr H hu
  have h4 := Bnd.dw_le hr H (smooth_Dw hu)
  have h5 : ((DB.Dw (DB.Dw u)).length : ℝ) ≤ ((u.length + C) / (2 - r) + C) / (2 - r) :=
    h4.trans (by gcongr)
  have h6 : (2 : ℝ) * |(d u : ℝ)| ≤ 13 + (DB.Dw (DB.Dw u)).count false := by exact_mod_cast h1
  have h7 : 2 * (u.count c : ℝ) ≤ u.length + |(d u : ℝ)| := by
    have a := count_add u
    have : 2 * (u.count c : ℤ) ≤ u.length + |d u| := by
      have h8 := le_abs_self (d u)
      have h9 := neg_abs_le (d u)
      have h10 : d u = (u.count true : ℤ) - u.count false := rfl
      cases c <;> omega
    exact_mod_cast this
  have h8 := mul_le_mul_of_nonneg_left h5 h0
  have h9 : r * (((u.length + C) / (2 - r) + C) / (2 - r)) =
      4 * (r / (4 * (2 - r) ^ 2)) * u.length + r * ((C / (2 - r) + C) / (2 - r)) := by
    field_simp; ring
  rw [h9] at h8
  linarith

lemma Bnd.mono {r r' : ℝ} (h : Bnd r) (hr : r ≤ r') : Bnd r' := by
  obtain ⟨C, hC, H⟩ := h
  exact ⟨C, hC, fun u hu c => (H u hu c).trans (by gcongr)⟩

/-- **Lemma 9.2**, the numbers `r₁ = 19/32` and `r₂ < 29/50`. -/
theorem fr_29 : Bnd (29 / 50) := by
  have h1 : Bnd (19 / 32) := by
    have := fr_step (by norm_num) (by norm_num) fr_zero
    norm_num at this ⊢; exact this
  exact (fr_step (by norm_num) (by norm_num) h1).mono (by norm_num)

theorem Bnd.length_le {r : ℝ} (h : Bnd r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, DB.Smooth v → ∀ b,
    (2 - r) * v.length - C ≤ (E b v).length ∧ ((E b v).length : ℝ) ≤ (1 + r) * v.length + C := by
  obtain ⟨C, hC, H⟩ := h
  refine ⟨C, hC, fun v hv b => ?_⟩
  have h1 := H v hv true
  have h2 := H v hv false
  have h3 : ((E b v).length : ℝ) = v.length + v.count true := by exact_mod_cast length_E' b v
  have h4 : (v.count true : ℝ) + v.count false = v.length := by exact_mod_cast count_add v
  constructor <;> linarith

/-! ### Tiles -/

lemma smooth_Wf (ts : List Bool) : ∀ {w : List Bool}, DB.Smooth w → DB.Smooth (Wf w ts) := by
  induction ts with
  | nil => exact fun h => h
  | cons t ts ih => exact fun h => ih (DB.smooth_E h t)

lemma smooth_single (c : Bool) : DB.Smooth [c] := by
  rw [← mem_Lg_Xs]
  obtain ⟨x, hx⟩ := nonempty_Xs
  have hQ := lf_mem hx c
  have := wd_mem_Lg hQ.1 0 1
  have e : wd (lf c x) 0 1 = [c] := by simp [wd, hQ.2.2]
  rwa [e] at this

lemma smooth_W (c : Bool) (ts : List Bool) : DB.Smooth (W c ts) := smooth_Wf ts (smooth_single c)

/-- A smooth word of length at least three contains a `2`. -/
lemma two_mem {u : List Bool} (hu : DB.Smooth u) (h : 3 ≤ u.length) : 1 ≤ u.count true := by
  by_contra h0
  have h1 : ∀ x ∈ u, x = false := fun x hx => by
    cases x
    · rfl
    · exact absurd (count_pos_iff.2 hx) (by omega)
  have h2 : u = replicate u.length false := eq_replicate_iff.2 ⟨rfl, h1⟩
  have h3 : [false, false, false] <:+: u := by
    rw [h2]; refine ⟨[], replicate (u.length - 3) false, ?_⟩
    rw [nil_append, show [false, false, false] = replicate 3 false from rfl, ← replicate_add]
    congr 1; omega
  have := DB.smooth_infix h3 hu 0 3 (by decide)
  omega

lemma tile_ge_self (ts : List Bool) (h : 3 ≤ ts.length) : ts.length ≤ (W true ts).length := by
  induction ts using reverseRecOn with
  | nil => simp at h
  | append_singleton ts t ih =>
    rw [W, Wf_snoc, length_E', length_append, length_singleton]
    rw [length_append, length_singleton] at h
    by_cases h3 : 3 ≤ ts.length
    · have := ih h3
      have := two_mem (smooth_W true ts) (h3.trans this)
      rw [W] at *; omega
    · obtain ⟨a, b, rfl⟩ := length_eq_two.1 (show ts.length = 2 by omega)
      revert a b; decide

lemma one_le_W (c : Bool) (ts : List Bool) : 1 ≤ (W c ts).length := by
  induction ts using reverseRecOn with
  | nil => simp [W, Wf]
  | append_singleton ts t ih => rw [W, Wf_snoc, length_E']; rw [W] at ih; omega

/-- **Lemma 9.2**: tiles of a `2` have length at least `c(2-r)ⁿ`. -/
theorem Bnd.tile_ge {r : ℝ} (h : Bnd r) (hr : r < 1) : ∃ c : ℝ, 0 < c ∧ ∀ ts,
    c * (2 - r) ^ ts.length ≤ (W true ts).length := by
  obtain ⟨C, hC, H⟩ := h.length_le
  have ha : 1 < 2 - r := by linarith
  have ha0 : 0 < 1 - r := by linarith
  set K := C / (1 - r) with hK
  have hKC : K * (1 - r) = C := div_mul_cancel₀ _ ha0.ne'
  set M := ⌈K⌉₊ + 3
  have hM : K + 1 ≤ M := by
    have := Nat.le_ceil K
    push_cast [M]; linarith
  have key : ∀ i, ∀ ts : List Bool, ts.length = M + i →
      K + (2 - r) ^ i ≤ (W true ts).length := by
    intro i
    induction i with
    | zero =>
      intro ts hts
      have := tile_ge_self ts (by omega)
      have h1 : (M : ℝ) ≤ (W true ts).length := by rw [hts] at this; exact_mod_cast this
      simpa using hM.trans h1
    | succ i ih =>
      intro ts hts
      obtain ⟨ts, t, rfl⟩ : ∃ s t, ts = s ++ [t] :=
        ⟨_, _, (dropLast_append_getLast (by rintro rfl; simp at hts)).symm⟩
      have h1 := ih ts (by simpa [← add_assoc] using hts)
      have h2 := (H _ (smooth_W true ts) t).1
      rw [W, Wf_snoc]
      rw [W] at h1 h2
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 - r)
      rw [pow_succ]
      nlinarith
  refine ⟨((2 - r) ^ M)⁻¹, by positivity, fun ts => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  rcases le_total M ts.length with h1 | h1
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h1
    have h2 := key i ts hi
    rw [hi, pow_add]
    have : 0 ≤ K := by positivity
    gcongr; linarith
  · have h2 : (1 : ℝ) ≤ (W true ts).length := by exact_mod_cast one_le_W true ts
    calc (2 - r) ^ ts.length ≤ (2 - r) ^ M := pow_le_pow_right₀ ha.le h1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h2

/-- **Lemma 9.2**, upper bound: affine growth with rate `1 + r`. -/
lemma affine_iter {b C : ℝ} (hb : 1 < b) (hC : 0 ≤ C) {L : ℕ → ℝ}
    (h : ∀ n, L (n + 1) ≤ b * L n + C) (n : ℕ) : L n ≤ b ^ n * (L 0 + C / (b - 1)) := by
  have hb' : 0 < b - 1 := by linarith
  have key : L n + C / (b - 1) ≤ b ^ n * (L 0 + C / (b - 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := h n
      have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ b)
      have h3 : C / (b - 1) * (b - 1) = C := div_mul_cancel₀ _ hb'.ne'
      rw [pow_succ]; nlinarith
  have : 0 ≤ C / (b - 1) := by positivity
  linarith

theorem Bnd.tile_le {r : ℝ} (h : Bnd r) (h0 : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ c ts,
    ((W c ts).length : ℝ) ≤ C * (1 + r) ^ ts.length := by
  obtain ⟨C, hC, H⟩ := h.length_le
  refine ⟨1 + C / (1 + r - 1), by simp; positivity, fun c ts => ?_⟩
  have := affine_iter (L := fun n => ((W c (ts.take n)).length : ℝ) ⊔ 0) (b := 1 + r) (C := C)
    (by linarith) hC (fun n => ?_) ts.length
  · simp only [take_length, take_zero] at this
    rw [mul_comm]
    refine (le_max_left _ _).trans (this.trans ?_)
    simp [W, Wf]
  · simp only [Nat.cast_nonneg, sup_of_le_left]
    by_cases hn : n < ts.length
    · rw [take_succ_eq_append_getElem hn, W, Wf_snoc]
      exact (H _ (smooth_W c _) _).2
    · rw [take_of_length_le (by omega), take_of_length_le (by omega)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (W c ts).length]

end DZ
end Kol
