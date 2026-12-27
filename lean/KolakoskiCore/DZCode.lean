import KolakoskiCore.DZState

/-!
# dekking-zero-one §10.7: states, labels and closed paths

* `can v = c₀([v])`; functions on states are the `f` with `f (rho v) = f v`.
* `chi (j, i) = χ_{j+1,i}`; `chi_edge`: every edge is `x = χ_{k,i}(y)` for exactly one `i`.
* `cmpL l`: the composition along a list of labels, `cmpL_agr` (closing), `fx l` its fixed point,
  `fx_unique`.
* `SL φ l y`: the sum of `φ` over the first `|l|` states of the path with labels `l` ending at `y`.
* `mane`: a function `u` with `φ x + u y ≤ u x` along every edge, if the path sums are bounded.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- `c₀`: the member of the state with second letter `1`. -/
def can (v : R) : R := if v 1 then rho v else v

lemma can_one (v : R) : can v 1 = false := by
  rw [can]; split_ifs with h
  · simp [h]
  · simpa using h

@[simp] lemma can_zero (v : R) : can v 0 = v 0 := by rw [can]; split_ifs <;> simp

lemma can_of_one {v : R} (h : v 1 = false) : can v = v := by rw [can, h]; rfl

@[simp] lemma can_can (v : R) : can (can v) = can v := can_of_one (can_one v)

@[simp] lemma can_rho (v : R) : can (rho v) = can v := by
  cases h : v 1 <;> simp [can, h]

lemma can_eq_or (v : R) : can v = v ∨ can v = rho v := by rw [can]; split_ifs <;> simp

lemma can_eq_iff {v w : R} : can v = can w ↔ v = w ∨ v = rho w := by
  constructor
  · intro h
    rcases can_eq_or v with a | a <;> rcases can_eq_or w with b | b <;> rw [a, b] at h
    · exact .inl h
    · exact .inr h
    · exact .inr (by rw [← h, rho_rho])
    · exact .inl (by rw [← rho_rho v, h, rho_rho])
  · rintro (rfl | rfl) <;> simp

/-- Functions on states. -/
def IsSt {α : Type*} (f : R → α) : Prop := ∀ v, f (rho v) = f v

lemma IsSt.can {α : Type*} {f : R → α} (h : IsSt f) (v : R) : f (can v) = f v := by
  rcases can_eq_or v with a | a <;> rw [a]
  exact h v

lemma can_congr {n : ℕ} {v w : R} (h : Agr (n + 2) v w) : Agr (n + 2) (can v) (can w) := by
  rw [can, can, h 1 (by omega)]; split_ifs
  · exact rho_congr h
  · exact h

lemma can_congr_one {v w : R} (h : v 0 = w 0) : Agr 2 (can v) (can w) := fun k hk => by
  interval_cases k
  · simpa using h
  · rw [can_one, can_one]

/-- `1^j 2 y`. -/
def put : ℕ → R → R
  | 0, y => cons true y
  | j + 1, y => cons false (put j y)

lemma beg_put (j : ℕ) (y : R) : Beg j (put j y) := by
  induction j with
  | zero => exact ⟨fun i hi => absurd hi (by omega), rfl⟩
  | succ j ih =>
    refine ⟨fun i hi => ?_, ih.2⟩
    cases i with
    | zero => rfl
    | succ i => exact ih.1 i (by omega)

lemma tl_put (j : ℕ) (y : R) : tl^[j + 1] (put j y) = y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih

lemma put_tl {j : ℕ} : ∀ {w : R}, Beg j w → put j (tl^[j + 1] w) = w := by
  induction j with
  | zero => intro w h; change cons true (tl w) = w; rw [← h.2, cons_tl]
  | succ j ih =>
    intro w h
    have h1 : put j (tl^[j + 1] (tl w)) = tl w :=
      ih ⟨fun i hi => h.1 (i + 1) (by omega), h.2⟩
    rw [Function.iterate_succ_apply, put, h1, ← h.1 0 (by omega), cons_tl]

lemma put_congr {n : ℕ} (j : ℕ) {y y' : R} (h : Agr n y y') : Agr (n + (j + 1)) (put j y) (put j y') := by
  induction j with
  | zero => exact agr_succ.2 ⟨rfl, h⟩
  | succ j ih => exact agr_succ.2 ⟨rfl, ih⟩

lemma put_zero (j : ℕ) (y y' : R) : put j y 0 = put j y' 0 := by cases j <;> rfl

/-- `c_i(y)`: `c₀`, or `c₁ = ρ c₀`. -/
def ci (i : Bool) (y : R) : R := if i then rho (can y) else can y

lemma ci_one (i : Bool) (y : R) : ci i y 1 = i := by cases i <;> simp [ci, can_one]

lemma ci_self (y : R) : ci (y 1) y = y := by
  cases h : y 1
  · simp [ci, can_of_one h]
  · simp [ci, can, h]

lemma can_ci (i : Bool) (y : R) : can (ci i y) = can y := by cases i <;> simp [ci]

lemma ci_can (i : Bool) (y : R) : ci i (can y) = ci i y := by cases i <;> simp [ci]

lemma ci_congr {n : ℕ} (i : Bool) {y y' : R} (h : Agr n (can y) (can y')) :
    Agr n (ci i y) (ci i y') := by cases i; exacts [h, rho_congr h]

/-- `χ_{k,i}` with `k = a.1 + 1`, as the canonical member. -/
def chi (a : ℕ × Bool) (y : R) : R := can (put a.1 (ci a.2 y))

@[simp] lemma can_chi (a : ℕ × Bool) (y : R) : can (chi a y) = chi a y := can_can _

lemma chi_can (a : ℕ × Bool) (y : R) : chi a (can y) = chi a y := by rw [chi, chi, ci_can]

/-- **Every edge is `x = χ_{k,i}(y)` for exactly one `i`.** -/
theorem chi_edge {j : ℕ} {w : R} (h : Beg j w) (i : Bool) :
    put j (ci i (tl^[j + 1] w)) = w ↔ i = (tl^[j + 1] w) 1 := by
  constructor
  · intro e
    have := congrArg (fun r => (tl^[j + 1] r) 1) e
    simp only [tl_put, ci_one] at this
    exact this
  · rintro rfl; rw [ci_self, put_tl h]

lemma chi_of_beg {j : ℕ} {w : R} (h : Beg j w) :
    chi (j, (tl^[j + 1] w) 1) (tl^[j + 1] w) = can w := by
  rw [chi, (chi_edge h _).2 rfl]

lemma chi_congr {n : ℕ} (a : ℕ × Bool) {y y' : R} (h : Agr (n + 1) (can y) (can y')) :
    Agr (n + 2) (chi a y) (chi a y') := by
  refine can_congr ?_
  exact (put_congr a.1 (ci_congr a.2 h)).mono (by omega)

lemma chi_congr' {n : ℕ} (a : ℕ × Bool) {y y' : R} (h : Agr n (can y) (can y')) :
    Agr (n + a.1 + 1) (chi a y) (chi a y') := by
  rcases Nat.lt_or_ge (n + a.1 + 1) 2 with h2 | h2
  · exact (can_congr_one (put_zero _ _ _)).mono (by omega)
  · obtain ⟨m, hm⟩ : ∃ m, n + a.1 + 1 = m + 2 := ⟨n + a.1 + 1 - 2, by omega⟩
    rw [hm]
    exact can_congr ((put_congr a.1 (ci_congr a.2 h)).mono (by omega))

/-- The composition along a list of labels. -/
def cmpL : List (ℕ × Bool) → R → R
  | [], y => y
  | a :: l, y => chi a (cmpL l y)

lemma cmpL_append (l l' : List (ℕ × Bool)) (y : R) : cmpL (l ++ l') y = cmpL l (cmpL l' y) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons_append, cmpL, cmpL, ih]

lemma can_cmpL {l : List (ℕ × Bool)} (h : l ≠ []) (y : R) : can (cmpL l y) = cmpL l y := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact can_chi _ _

/-- **Closing.** The images under a composition of `l ≥ 1` maps agree on `l + 1` letters. -/
lemma cmpL_agr {l : List (ℕ × Bool)} (h : l ≠ []) (y y' : R) :
    Agr (l.length + 1) (cmpL l y) (cmpL l y') := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    rcases eq_or_ne l [] with rfl | hl
    · exact can_congr_one (put_zero _ _ _)
    · refine chi_congr a ?_
      rw [can_cmpL hl, can_cmpL hl]; exact ih hl

/-- The solution of the closed path with labels `l`. -/
def fx (l : List (ℕ × Bool)) : R := fun n => (cmpL l)^[n + 1] (fun _ => false) n

lemma iter_cmpL (l : List (ℕ × Bool)) (n : ℕ) (y : R) :
    (cmpL l)^[n] y = cmpL (List.replicate n l).flatten y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, replicate_succ, flatten_cons, cmpL_append]

lemma iter_agr {l : List (ℕ × Bool)} (h : l ≠ []) (n : ℕ) (y y' : R) :
    Agr n ((cmpL l)^[n] y) ((cmpL l)^[n] y') := by
  cases n with
  | zero => exact fun k hk => absurd hk (by omega)
  | succ n =>
    rw [iter_cmpL, iter_cmpL]
    have h1 : (List.replicate (n + 1) l).flatten ≠ [] := by
      rw [replicate_succ, flatten_cons]; simp [h]
    refine (cmpL_agr h1 y y').mono ?_
    have : 1 ≤ l.length := List.length_pos_iff.2 h
    simp only [length_flatten, map_replicate, sum_replicate, smul_eq_mul]
    nlinarith

lemma fx_agr {l : List (ℕ × Bool)} (h : l ≠ []) (n : ℕ) (y : R) : Agr n (fx l) ((cmpL l)^[n] y) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + m + 1 = (k + 1) + m by ring, Function.iterate_add_apply]
  exact iter_agr h (k + 1) _ _ k (by omega)

/-- **A cyclic list of labels has exactly one solution.** -/
theorem fx_spec {l : List (ℕ × Bool)} (h : l ≠ []) : cmpL l (fx l) = fx l := by
  refine eq_of_agr fun n => ?_
  have h1 := fx_agr h (n + 1) (fx l)
  refine Agr.trans ?_ (h1.symm.mono (Nat.le_succ n))
  rw [Function.iterate_succ_apply']
  have h2 := fx_agr h n (fx l)
  obtain ⟨a, l, rfl⟩ : ∃ a l', l = a :: l' := List.exists_cons_of_ne_nil h
  have : ∀ (l : List (ℕ × Bool)) (y y' : R), Agr n (can y) (can y') → Agr n (can (cmpL l y)) (can (cmpL l y')) := by
    intro l y y' h
    induction l with
    | nil => exact h
    | cons a l ih => rw [cmpL, cmpL, can_chi, can_chi]; exact (chi_congr' a ih).mono (by omega)
  have h3 : ∀ m, can ((cmpL (a :: l))^[m + 1] (fx (a :: l))) = (cmpL (a :: l))^[m + 1] (fx (a :: l)) :=
    fun m => by rw [Function.iterate_succ_apply']; exact can_chi _ _
  have h4 : can (fx (a :: l)) = fx (a :: l) := by
    refine can_of_one ?_
    have := fx_agr h 2 (fx (a :: l)) 1 (by omega)
    rw [this, ← h3 1, can_one]
  cases n with
  | zero => exact fun k hk => absurd hk (by omega)
  | succ n =>
    have := this (a :: l) (fx (a :: l)) ((cmpL (a :: l))^[n + 1] (fx (a :: l)))
      (by rw [h4, h3 n]; exact h2)
    rwa [can_cmpL h, can_cmpL h] at this

theorem fx_unique {l : List (ℕ × Bool)} (h : l ≠ []) {y : R} (hy : cmpL l y = y) : y = fx l :=
  eq_of_agr fun n => by
    have := fx_agr h n y
    rw [Function.iterate_fixed hy] at this; exact this.symm

lemma can_fx {l : List (ℕ × Bool)} (h : l ≠ []) : can (fx l) = fx l := by
  rw [← fx_spec h, can_cmpL h]

/-! ### Path sums -/

/-- The sum of `φ` over the first `|l|` states of the path with labels `l` ending at `y`. -/
noncomputable def SL (φ : R → ℝ) : List (ℕ × Bool) → R → ℝ
  | [], _ => 0
  | a :: l, y => φ (cmpL (a :: l) y) + SL φ l y

lemma SL_append (φ : R → ℝ) (l l' : List (ℕ × Bool)) (y : R) :
    SL φ (l ++ l') y = SL φ l (cmpL l' y) + SL φ l' y := by
  induction l with
  | nil => simp [SL]
  | cons a l ih => rw [cons_append, SL, SL, ih, ← cons_append, cmpL_append]; ring

lemma SL_sub (φ : R → ℝ) (D : ℝ) (l : List (ℕ × Bool)) (y : R) :
    SL (fun v => φ v - D) l y = SL φ l y - l.length * D := by
  induction l with
  | nil => simp [SL]
  | cons a l ih => rw [SL, SL, ih, length_cons]; push_cast; ring

lemma SL_neg (φ : R → ℝ) (l : List (ℕ × Bool)) (y : R) :
    SL (fun v => - φ v) l y = - SL φ l y := by
  induction l with
  | nil => simp [SL]
  | cons a l ih => rw [SL, SL, ih]; ring

lemma SL_abs_le {φ : R → ℝ} {M : ℝ} (h : ∀ v, |φ v| ≤ M) (l : List (ℕ × Bool)) (y : R) :
    |SL φ l y| ≤ l.length * M := by
  induction l with
  | nil => simp [SL]
  | cons a l ih =>
    rw [SL, length_cons]; push_cast
    linarith [abs_add_le (φ (cmpL (a :: l) y)) (SL φ l y), h (cmpL (a :: l) y)]

/-- Two paths with the same labels have almost the same sums. -/
lemma SL_close {φ : R → ℝ} {K : ℝ}
    (h : ∀ n x x', Agr n (can x) (can x') → |φ x - φ x'| ≤ K * (2 / 3) ^ n)
    (l : List (ℕ × Bool)) (y y' : R) : |SL φ l y - SL φ l y'| ≤ 2 * K * (1 - (2 / 3) ^ l.length) := by
  induction l with
  | nil => simp [SL]
  | cons a l ih =>
    have h1 := h _ (cmpL (a :: l) y) (cmpL (a :: l) y')
      (by rw [can_cmpL (by simp), can_cmpL (by simp)]
          exact (cmpL_agr (l := a :: l) (by simp) y y').mono (Nat.le_succ _))
    rw [length_cons] at h1 ⊢
    have h2 := abs_add_le (φ (cmpL (a :: l) y) - φ (cmpL (a :: l) y')) (SL φ l y - SL φ l y')
    rw [SL, SL, show φ (cmpL (a :: l) y) + SL φ l y - (φ (cmpL (a :: l) y') + SL φ l y') =
      φ (cmpL (a :: l) y) - φ (cmpL (a :: l) y') + (SL φ l y - SL φ l y') by ring]
    refine h2.trans ((add_le_add h1 ih).trans (le_of_eq ?_))
    rw [pow_succ]; ring

/-- **(10.11).** Path sums are controlled by the averages over closed paths. -/
lemma SL_le {φ : R → ℝ} {K D : ℝ} (hK : 0 ≤ K)
    (h : ∀ n x x', Agr n (can x) (can x') → |φ x - φ x'| ≤ K * (2 / 3) ^ n)
    (hD : ∀ l, l ≠ [] → |SL φ l (fx l)| ≤ l.length * D) (l : List (ℕ × Bool)) (y : R) :
    |SL φ l y| ≤ l.length * D + 2 * K := by
  rcases eq_or_ne l [] with rfl | hl
  · simpa [SL] using hK
  · have h1 := SL_close h l y (fx l)
    have h2 := hD l hl
    have h3 : 2 * K * (1 - (2 / 3 : ℝ) ^ l.length) ≤ 2 * K := by
      have : (0 : ℝ) ≤ (2 / 3) ^ l.length := by positivity
      nlinarith
    have h4 := abs_add_le (SL φ l y - SL φ l (fx l)) (SL φ l (fx l))
    rw [sub_add_cancel] at h4
    linarith

/-- **A sub-action.** If all path sums of `φ` are at most `C`, some bounded function `u` on states
satisfies `φ x + u y ≤ u x` along every edge `x → y`. -/
theorem mane {φ : R → ℝ} (hφ : IsSt φ) {C : ℝ} (hC : ∀ l y, SL φ l y ≤ C) :
    ∃ u : R → ℝ, IsSt u ∧ (∀ v, 0 ≤ u v ∧ u v ≤ C) ∧
      ∀ (j : ℕ) (w : R), Beg j w → φ w + u (tl^[j + 1] w) ≤ u w := by
  set S : R → Set ℝ := fun v => {s | ∃ l y, cmpL l y = can v ∧ SL φ l y = s} with hS
  have hb : ∀ v, BddAbove (S v) := fun v => ⟨C, by rintro _ ⟨l, y, _, rfl⟩; exact hC l y⟩
  have h0 : ∀ v, (0 : ℝ) ∈ S v := fun v => ⟨[], can v, rfl, rfl⟩
  refine ⟨fun v => sSup (S v), fun v => by simp only [hS, can_rho], fun v =>
    ⟨le_csSup (hb v) (h0 v), csSup_le ⟨0, h0 v⟩ (by rintro _ ⟨l, y, _, rfl⟩; exact hC l y)⟩, ?_⟩
  intro j w hw
  rw [← le_sub_iff_add_le']
  refine csSup_le ⟨0, h0 _⟩ ?_
  rintro _ ⟨l, y, h1, rfl⟩
  rw [le_sub_iff_add_le']
  have h2 : cmpL ((j, (tl^[j + 1] w) 1) :: l) y = can w := by
    rw [cmpL, h1, chi_can, chi_of_beg hw]
  refine le_csSup (hb w) ⟨(j, (tl^[j + 1] w) 1) :: l, y, h2, ?_⟩
  rw [SL, h2, hφ.can]

end Ray
end DZ
end Kol
