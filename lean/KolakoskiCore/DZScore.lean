/-
dekking-zero-one, §1.1 and §2.1: paths, hits, scores, `Γ`, and Proposition 2.1.
-/
import KolakoskiCore.DZRank

/-!
Rows are `Wt t j = W_j(2; t₀ … t_{j-1})`, positions are numbered from `0`, and
`Ps w i` is the sum of the first `i` values of `w`.

* `IsPt t n i`: `i 0 = 0` and `Ps (Wt t j) (i j) ≤ i (j+1) < Ps (Wt t j) (i j + 1)` for `j < n`.
* `Hit w M c`: the block of radius `M` at `c` fits in `w` and occurs, fitting, at a site of the
  opposite parity.
* `Sm t M n i = Σ_{j ≤ n-2} e_j e_{j+1}`, `CM M n`, `AM M n`, `Gam`.
* `prop21a`, `prop21b`, `prop21c`: Proposition 2.1.
-/

namespace Kol
namespace DZ

open List Filter Topology

/-! ### Rows and paths -/

/-- The row `W_j(2; t₀ … t_{j-1})`. -/
def Wt (t : ℕ → Bool) : ℕ → List Bool
  | 0 => [true]
  | j + 1 => E (t j) (Wt t j)

lemma Wt_eq_W (t : ℕ → Bool) (n : ℕ) : Wt t n = W true (List.ofFn fun i : Fin n => t i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Wt, ih, List.ofFn_succ_last, W, W, Wf_snoc]; rfl

/-- `P(i)`: the sum of the first `i` values. -/
def Ps (w : List Bool) (i : ℕ) : ℕ := ((w.take i).map val).sum

lemma val_pos (b : Bool) : 1 ≤ val b := by cases b <;> decide
lemma val_le (b : Bool) : val b ≤ 2 := by cases b <;> decide

@[simp] lemma Ps_zero (w : List Bool) : Ps w 0 = 0 := by simp [Ps]

lemma Ps_succ {w : List Bool} {i : ℕ} (h : i < w.length) : Ps w (i + 1) = Ps w i + val w[i] := by
  rw [Ps, take_succ_eq_append_getElem h, map_append, sum_append]; simp only [map_cons, map_nil,
    sum_cons, sum_nil, add_zero]; rfl

lemma Ps_of_le {w : List Bool} {i : ℕ} (h : w.length ≤ i) : Ps w i = Ps w w.length := by
  simp [Ps, take_of_length_le h]

lemma len_E (b : Bool) (w : List Bool) : (E b w).length = Ps w w.length := by
  induction w generalizing b with
  | nil => simp [E]
  | cons x w ih => simp [E, ih, Ps]

lemma Ps_mono (w : List Bool) : Monotone (Ps w) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rcases lt_or_ge i w.length with h | h
  · rw [Ps_succ h]; omega
  · rw [Ps_of_le h, Ps_of_le (i := i + 1) (by omega)]

lemma Ps_append (x w : List Bool) (i : ℕ) : Ps (x ++ w) (x.length + i) = Ps x x.length + Ps w i := by
  simp [Ps, take_length_add_append]

lemma Ps_append_left (x w : List Bool) {i : ℕ} (h : i ≤ x.length) : Ps (x ++ w) i = Ps x i := by
  rw [Ps, take_append_of_le_length h]; rfl

/-- A path through levels `0, …, n`. -/
def IsPt (t : ℕ → Bool) (n : ℕ) (i : ℕ → ℕ) : Prop :=
  i 0 = 0 ∧ ∀ j < n, Ps (Wt t j) (i j) ≤ i (j + 1) ∧ i (j + 1) < Ps (Wt t j) (i j + 1)

lemma IsPt.mono {t : ℕ → Bool} {n m : ℕ} {i : ℕ → ℕ} (h : IsPt t n i) (hm : m ≤ n) :
    IsPt t m i := ⟨h.1, fun j hj => h.2 j (hj.trans_le hm)⟩

lemma IsPt.lt {t : ℕ → Bool} {n : ℕ} {i : ℕ → ℕ} (h : IsPt t n i) :
    ∀ j ≤ n, i j < (Wt t j).length := by
  intro j hj
  induction j with
  | zero => rw [h.1]; simp [Wt]
  | succ j ih =>
    rw [Wt, len_E]
    exact (h.2 j hj).2.trans_le (Ps_mono _ (ih (by omega)))

/-- The parent of a site. -/
lemma exists_parent {w : List Bool} {x : ℕ} (hx : x < Ps w w.length) :
    ∃ i < w.length, Ps w i ≤ x ∧ x < Ps w (i + 1) := by
  classical
  have hex : ∃ i, x < Ps w (i + 1) := ⟨w.length, by rwa [Ps_of_le (by omega)]⟩
  have h1 := Nat.find_spec hex
  set i := Nat.find hex
  have h2 : Ps w i ≤ x := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h]; simp
    · have := Nat.find_min hex (show i - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel h] at this; omega
  refine ⟨i, ?_, h2, h1⟩
  by_contra h
  rw [Ps_of_le (by omega)] at h2; omega

/-- Every site of `W_n` is the end of a path. -/
lemma exists_path_to (t : ℕ → Bool) (n : ℕ) {x : ℕ} (hx : x < (Wt t n).length) :
    ∃ i, IsPt t n i ∧ i n = x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => 0, ⟨rfl, by simp⟩, by simp [Wt] at hx; exact hx.symm⟩
  | succ n ih =>
    rw [Wt, len_E] at hx
    obtain ⟨p, hp, h1, h2⟩ := exists_parent hx
    obtain ⟨i, hi, hin⟩ := ih hp
    refine ⟨Function.update i (n + 1) x, ⟨?_, fun j hj => ?_⟩, by simp⟩
    · rw [Function.update_of_ne (by omega)]; exact hi.1
    · rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · rw [Function.update_of_ne (by omega)]; exact hi.2 j h
      · simp only [Function.update_self, hin]; exact ⟨h1, h2⟩

/-- The parent map is monotone and 1-Lipschitz. -/
lemma parent_lip {w : List Bool} {i i' x x' : ℕ} (h : Ps w i ≤ x ∧ x < Ps w (i + 1))
    (h' : Ps w i' ≤ x' ∧ x' < Ps w (i' + 1)) (hi' : i' < w.length) (hx : x ≤ x') :
    i ≤ i' ∧ i' - i ≤ x' - x := by
  have h1 : i ≤ i' := by
    by_contra hc
    have := Ps_mono w (show i' + 1 ≤ i by omega); omega
  refine ⟨h1, ?_⟩
  have key : ∀ k, i + 1 + k ≤ w.length → Ps w (i + 1) + k ≤ Ps w (i + 1 + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      rw [← add_assoc (i + 1) k 1, Ps_succ (i := i + 1 + k) (by omega)]
      have := ih (by omega); have := val_pos (w[i + 1 + k]'(by omega)); omega
  rcases eq_or_lt_of_le h1 with rfl | h2
  · omega
  · have := key (i' - i - 1) (by omega)
    rw [show i + 1 + (i' - i - 1) = i' by omega] at this; omega

/-- Two paths stay as close as their ends. -/
lemma path_close {t : ℕ → Bool} {n : ℕ} {i i' : ℕ → ℕ} (h : IsPt t n i) (h' : IsPt t n i')
    {r : ℕ} (h1 : i n ≤ i' n + r) (h2 : i' n ≤ i n + r) :
    ∀ j ≤ n, i j ≤ i' j + r ∧ i' j ≤ i j + r := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => exact ⟨h1, h2⟩
  | of_succ j hj ih =>
    rcases le_total (i (j + 1)) (i' (j + 1)) with hle | hle
    · have := parent_lip (h.2 j hj) (h'.2 j hj) (h'.lt j hj.le) hle; omega
    · have := parent_lip (h'.2 j hj) (h.2 j hj) (h.lt j hj.le) hle; omega

/-! ### Hits and scores -/

/-- `e = 1`: the radius-`M` block at `c` fits and occurs, fitting, at a site of the other parity. -/
def Hit (w : List Bool) (M c : ℕ) : Prop :=
  M ≤ c ∧ c + M < w.length ∧ ∃ p, M ≤ p ∧ p + M < w.length ∧ p.bodd ≠ c.bodd ∧
    ∀ k ≤ 2 * M, w[c - M + k]? = w[p - M + k]?

open Classical in
/-- `e_j(M)`. -/
noncomputable def ej (w : List Bool) (M c : ℕ) : ℕ := if Hit w M c then 1 else 0

lemma ej_le (w : List Bool) (M c : ℕ) : ej w M c ≤ 1 := by unfold ej; split_ifs <;> simp

lemma ej_mono {w w' : List Bool} {M M' c c' : ℕ} (h : Hit w M c → Hit w' M' c') :
    ej w M c ≤ ej w' M' c' := by
  unfold ej; split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · simp
  · simp

/-- Restriction to a smaller radius, recentring by at most the difference. -/
lemma Hit.move {w : List Bool} {M r c c' : ℕ} (h : Hit w (M + r) c) (h1 : c ≤ c' + r)
    (h2 : c' ≤ c + r) : Hit w M c' := by
  obtain ⟨a1, a2, p, b1, b2, b3, b4⟩ := h
  refine ⟨by omega, by omega, p + c' - c, by omega, by omega, ?_, fun k hk => ?_⟩
  · have e : (p + c' - c + c).bodd = (p + c').bodd := by congr 1; omega
    rw [Nat.bodd_add, Nat.bodd_add] at e
    revert e b3
    cases (p + c' - c).bodd <;> cases p.bodd <;> cases c.bodd <;> cases c'.bodd <;> simp
  · have := b4 (c' + r - c + k) (by omega)
    rw [show c - (M + r) + (c' + r - c + k) = c' - M + k by omega,
      show p - (M + r) + (c' + r - c + k) = p + c' - c - M + k by omega] at this
    exact this

lemma Hit.of_le {w : List Bool} {M M' c : ℕ} (h : Hit w M' c) (hM : M ≤ M') : Hit w M c := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
  exact h.move (by omega) (by omega)

/-- Hits survive in a longer word. -/
lemma Hit.append {w : List Bool} {M c : ℕ} (h : Hit w M c) (x y : List Bool) :
    Hit (x ++ w ++ y) M (x.length + c) := by
  obtain ⟨a1, a2, p, b1, b2, b3, b4⟩ := h
  refine ⟨by omega, by simp; omega, x.length + p, by omega, by simp; omega, ?_, fun k hk => ?_⟩
  · rw [Nat.bodd_add, Nat.bodd_add]
    revert b3; cases p.bodd <;> cases c.bodd <;> cases x.length.bodd <;> simp
  · have e : ∀ q, M ≤ q → q + M < w.length →
        (x ++ w ++ y)[x.length + q - M + k]? = w[q - M + k]? := by
      intro q h1 h2
      rw [append_assoc, show x.length + q - M + k = x.length + (q - M + k) by omega,
        getElem?_append_right (by omega), Nat.add_sub_cancel_left, getElem?_append_left (by omega)]
    rw [e c a1 a2, e p b1 b2]; exact b4 k hk

/-- `S_M = Σ_{j=0}^{n-2} e_j e_{j+1}`. -/
noncomputable def Sm (t : ℕ → Bool) (M n : ℕ) (i : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n - 1), ej (Wt t j) M (i j) * ej (Wt t (j + 1)) M (i (j + 1))

lemma Sm_le (t : ℕ → Bool) (M n : ℕ) (i : ℕ → ℕ) : Sm t M n i ≤ n - 1 := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
  exact Nat.mul_le_mul (ej_le _ _ _) (ej_le _ _ _)

/-- The scores of all paths. -/
def Sc (t : ℕ → Bool) (M n : ℕ) : Set ℕ := {s | ∃ i, IsPt t n i ∧ s = Sm t M n i}

/-- The scores of the paths ending at a `2`. -/
def Sc2 (t : ℕ → Bool) (M n : ℕ) : Set ℕ :=
  {s | ∃ i, IsPt t n i ∧ (Wt t n)[i n]? = some true ∧ s = Sm t M n i}

/-- `C_M(n) = min_t max_paths S_M`. -/
noncomputable def CM (M n : ℕ) : ℕ := sInf (Set.range fun t => sSup (Sc t M n))

/-- `A_M(n) = min_t max_{paths ending at a 2} S_M`. -/
noncomputable def AM (M n : ℕ) : ℕ := sInf (Set.range fun t => sSup (Sc2 t M n))

/-- `Γ = lim_M limsup_n C_M(n)/n` (that the outer limit exists is part of `prop21c`). -/
noncomputable def Gam : ℝ := limUnder atTop fun M : ℕ => limsup (fun n : ℕ => (CM M n : ℝ) / n) atTop

lemma Sc_ne (t : ℕ → Bool) (M n : ℕ) : (Sc t M n).Nonempty := by
  have : 0 < (Wt t n).length := by
    induction n with
    | zero => simp [Wt]
    | succ n ih =>
      rw [Wt, len_E]
      have h1 := Ps_mono (Wt t n) (show 1 ≤ (Wt t n).length from ih)
      rw [show 1 = 0 + 1 from rfl, Ps_succ ih] at h1
      have := val_pos ((Wt t n)[0]); omega
  obtain ⟨i, hi, -⟩ := exists_path_to t n this
  exact ⟨_, i, hi, rfl⟩

lemma le_CM {M n k : ℕ} : k ≤ CM M n ↔ ∀ t, ∃ i, IsPt t n i ∧ k ≤ Sm t M n i := by
  have hb : ∀ t, BddAbove (Sc t M n) := fun t => ⟨n - 1, by rintro _ ⟨i, -, rfl⟩; exact Sm_le _ _ _ _⟩
  constructor
  · intro h t
    obtain ⟨i, hi, he⟩ := Nat.sSup_mem (Sc_ne t M n) (hb t)
    exact ⟨i, hi, he ▸ h.trans (Nat.sInf_le ⟨t, rfl⟩)⟩
  · intro h
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi, hk⟩ := h t
    exact hk.trans (le_csSup (hb t) ⟨i, hi, rfl⟩)

/-! ### Twos in rows -/

lemma noThree_E (b : Bool) (w : List Bool) (p : ℕ) (hp : p + 2 < (E b w).length)
    (h1 : (E b w)[p]? = some false) (h2 : (E b w)[p + 1]? = some false) :
    (E b w)[p + 2]? = some true := by
  induction w generalizing b p with
  | nil => simp [E] at hp
  | cons x w ih =>
    have hd : ∀ y w', w = y :: w' → (E (!b) w)[0]? = some (!b) := by
      rintro y w' rfl; cases y <;> simp [E, val, replicate_succ]
    cases x
    · -- a run of length one
      have e : E b (false :: w) = b :: E (!b) w := by simp [E, val]
      rw [e] at hp h1 h2 ⊢
      cases p with
      | succ p => exact ih (!b) p (by simp at hp; omega) (by simpa using h1) (by simpa using h2)
      | zero =>
        cases w with
        | nil => simp [E] at hp
        | cons y w =>
          have := hd y w rfl
          simp only [getElem?_cons_zero, getElem?_cons_succ, zero_add] at h1 h2 this
          rw [this] at h2; simp_all
    · have e : E b (true :: w) = b :: b :: E (!b) w := by simp [E, val, replicate_succ]
      rw [e] at hp h1 h2 ⊢
      cases p with
      | zero =>
        cases w with
        | nil => simp [E] at hp
        | cons y w =>
          have := hd y w rfl
          simp only [getElem?_cons_zero, getElem?_cons_succ, zero_add] at h1 h2 ⊢
          rw [this]; simp_all
      | succ p =>
        cases p with
        | succ p =>
          exact ih (!b) p (by simp at hp; omega) (by simpa using h1) (by simpa using h2)
        | zero =>
          cases w with
          | nil => simp [E] at hp
          | cons y w =>
            have := hd y w rfl
            simp only [getElem?_cons_zero, getElem?_cons_succ, zero_add] at h1 h2 this
            rw [this] at h2; simp_all

/-- Every site of `W_n`, `n ≥ 2`, is within distance `2` of a letter `2`. -/
lemma two_near (t : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) {x : ℕ} (hx : x < (Wt t n).length) :
    ∃ y, (Wt t n)[y]? = some true ∧ x ≤ y + 2 ∧ y ≤ x + 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases h3 : 3 ≤ (Wt t (m + 1)).length
  · obtain ⟨p, hp1, hp2, hp3⟩ : ∃ p, p + 2 < (Wt t (m + 1)).length ∧ p ≤ x ∧ x ≤ p + 2 := by
      rcases le_or_gt x 2 with h | h
      · exact ⟨0, by omega, by omega, by omega⟩
      · exact ⟨x - 2, by omega, by omega, by omega⟩
    have g : ∀ q, q < (Wt t (m + 1)).length → (Wt t (m + 1))[q]? = some true ∨
        (Wt t (m + 1))[q]? = some false := fun q hq => by
      rw [getElem?_eq_getElem hq]; cases (Wt t (m + 1))[q] <;> simp
    rcases g p (by omega) with h | h
    · exact ⟨p, h, by omega, by omega⟩
    rcases g (p + 1) (by omega) with h' | h'
    · exact ⟨p + 1, h', by omega, by omega⟩
    exact ⟨p + 2, noThree_E _ _ p hp1 h h', by omega, by omega⟩
  · -- the short rows
    have hmono : ∀ k, (Wt t k).length ≤ (Wt t (k + 1)).length := by
      intro k
      rw [Wt, len_E]
      have : ∀ i ≤ (Wt t k).length, i ≤ Ps (Wt t k) i := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          intro hi; rw [Ps_succ hi]; have := ih (by omega); have := val_pos ((Wt t k)[i]); omega
      exact this _ le_rfl
    have hm : m = 1 := by
      by_contra hne
      have h33 : 3 ≤ (Wt t 3).length := by
        simp only [Wt]; cases t 0 <;> cases t 1 <;> cases t 2 <;> decide
      have := monotone_nat_of_le_succ hmono (show 3 ≤ m + 1 by omega)
      exact h3 (h33.trans this)
    subst hm
    revert hx h3
    simp only [Wt]
    cases t 0 <;> cases t 1 <;> simp [E, val, replicate_succ] <;> intro hx
    · exact ⟨1, by simp, by omega, by omega⟩
    · exact ⟨0, by simp, by omega, by omega⟩

lemma Sc2_ne (t : ℕ → Bool) (M : ℕ) {n : ℕ} (hn : 2 ≤ n) : (Sc2 t M n).Nonempty := by
  obtain ⟨_, i, hi, -⟩ := Sc_ne t M n
  obtain ⟨y, hy, -⟩ := two_near t hn (hi.lt n le_rfl)
  obtain ⟨i', hi', he⟩ := exists_path_to t n (List.getElem?_eq_some_iff.1 hy).1
  exact ⟨_, i', hi', by rw [he]; exact hy, rfl⟩

lemma le_AM {M n k : ℕ} (hn : 2 ≤ n) :
    k ≤ AM M n ↔ ∀ t, ∃ i, IsPt t n i ∧ (Wt t n)[i n]? = some true ∧ k ≤ Sm t M n i := by
  have hb : ∀ t, BddAbove (Sc2 t M n) :=
    fun t => ⟨n - 1, by rintro _ ⟨i, -, -, rfl⟩; exact Sm_le _ _ _ _⟩
  constructor
  · intro h t
    obtain ⟨i, hi, h2, he⟩ := Nat.sSup_mem (Sc2_ne t M hn) (hb t)
    exact ⟨i, hi, h2, he ▸ h.trans (Nat.sInf_le ⟨t, rfl⟩)⟩
  · intro h
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨i, hi, h2, hk⟩ := h t
    exact hk.trans (le_csSup (hb t) ⟨i, hi, h2, rfl⟩)

/-! ### Proposition 2.1 -/

/-- **Proposition 2.1 (a).** -/
theorem prop21a (M : ℕ) {n : ℕ} (hn : 2 ≤ n) : CM (M + 2) n ≤ AM M n ∧ AM M n ≤ CM M n := by
  constructor
  · rw [le_AM hn]
    intro t
    obtain ⟨i, hi, hk⟩ := le_CM.1 (le_refl (CM (M + 2) n)) t
    obtain ⟨y, hy, h1, h2⟩ := two_near t hn (hi.lt n le_rfl)
    obtain ⟨i', hi', he⟩ := exists_path_to t n (List.getElem?_eq_some_iff.1 hy).1
    refine ⟨i', hi', by rw [he]; exact hy, hk.trans (Finset.sum_le_sum fun j hj => ?_)⟩
    have hj := Finset.mem_range.1 hj
    have hc := path_close hi hi' (r := 2) (by omega) (by omega)
    exact Nat.mul_le_mul
      (ej_mono fun h => h.move (hc j (by omega)).1 (hc j (by omega)).2)
      (ej_mono fun h => h.move (hc (j + 1) (by omega)).1 (hc (j + 1) (by omega)).2)
  · rw [le_CM]
    intro t
    obtain ⟨i, hi, -, hk⟩ := (le_AM hn).1 (le_refl (AM M n)) t
    exact ⟨i, hi, hk⟩

/-- **Restart**: the descendants of a letter `2` of `W_n` form rows `W_j(2; s)`. -/
lemma restart (t : ℕ → Bool) (n : ℕ) {e : ℕ} (he : (Wt t n)[e]? = some true) :
    ∃ (s : ℕ → Bool) (x : ℕ → List Bool), (x 0).length = e ∧
      (∀ j, (x (j + 1)).length = Ps (x j) (x j).length) ∧
      ∀ j, ∃ y, Wt t (n + j) = x j ++ Wt s j ++ y := by
  let F : ℕ → List Bool × List Bool := fun j =>
    Nat.rec ((Wt t n).take e, [true]) (fun j p =>
      (E (t (n + j)) p.1, E (t (n + j) ^^ p.1.length.bodd) p.2)) j
  let s : ℕ → Bool := fun j => t (n + j) ^^ (F j).1.length.bodd
  have hF : ∀ j, (F j).2 = Wt s j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Wt, ← ih]
  obtain ⟨hel, hee⟩ := List.getElem?_eq_some_iff.1 he
  refine ⟨s, fun j => (F j).1, by simp [F]; omega, fun j => len_E _ _, fun j => ?_⟩
  rw [← hF]
  induction j with
  | zero =>
    refine ⟨(Wt t n).drop (e + 1), ?_⟩
    change Wt t n = (Wt t n).take e ++ [true] ++ (Wt t n).drop (e + 1)
    conv_lhs => rw [← take_append_drop e (Wt t n), drop_eq_getElem_cons hel, hee]
    simp
  | succ j ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨E (t (n + j) ^^ ((F j).1 ++ (F j).2).length.bodd) y, ?_⟩
    change E (t (n + j)) (Wt t (n + j)) = _
    rw [hy, E_append, E_append]

/-- Paths of the restarted rows continue a path ending at the letter. -/
lemma glue {t s : ℕ → Bool} {n m : ℕ} {x : ℕ → List Bool} {i i' : ℕ → ℕ} (hi : IsPt t n i)
    (h0 : (x 0).length = i n) (hx : ∀ j, (x (j + 1)).length = Ps (x j) (x j).length)
    (hW : ∀ j, ∃ y, Wt t (n + j) = x j ++ Wt s j ++ y) (hi' : IsPt s m i') :
    IsPt t (n + m) (fun j => if j < n then i j else (x (j - n)).length + i' (j - n)) := by
  have hv : ∀ j ≤ n, (if j < n then i j else (x (j - n)).length + i' (j - n)) = i j := by
    intro j hj
    split_ifs with h
    · rfl
    · obtain rfl : j = n := by omega
      simp [h0, hi'.1]
  refine ⟨(hv 0 (by omega)).trans hi.1, fun j hj => ?_⟩
  beta_reduce
  rcases lt_or_ge j n with h | h
  · rw [hv j h.le, hv (j + 1) h]; exact hi.2 j h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show n + k + 1 - n = k + 1 by omega,
      Nat.add_sub_cancel_left]
    obtain ⟨y, hy⟩ := hW k
    have h1 := hi'.2 k (by omega)
    have h2 := hi'.lt k (by omega)
    rw [hy, append_assoc, add_assoc, Ps_append, Ps_append, Ps_append_left _ _ h2.le,
      Ps_append_left _ _ (show i' k + 1 ≤ _ from h2), hx]
    omega

/-- **Proposition 2.1 (b).** -/
theorem prop21b (M : ℕ) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) : AM M n + AM M m ≤ AM M (n + m) := by
  rw [le_AM (by omega)]
  intro t
  obtain ⟨i, hi, h2, hk⟩ := (le_AM hn).1 (le_refl (AM M n)) t
  obtain ⟨s, x, h0, hx, hW⟩ := restart t n h2
  obtain ⟨i', hi', h2', hk'⟩ := (le_AM hm).1 (le_refl (AM M m)) s
  have hg := glue hi h0 hx hW hi'
  refine ⟨_, hg, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hW m
    have hl := hi'.lt m le_rfl
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hy, append_assoc,
      getElem?_append_right (by omega), Nat.add_sub_cancel_left, getElem?_append_left hl]
    exact h2'
  · refine (Nat.add_le_add hk hk').trans ?_
    unfold Sm
    rw [show n + m - 1 = (n - 1) + 1 + (m - 1) by omega, Finset.sum_range_add,
      Finset.sum_range_succ]
    refine Nat.add_le_add ((Finset.sum_le_sum fun j hj => ?_).trans (Nat.le_add_right _ _))
      (Finset.sum_le_sum fun j hj => ?_)
    · have hj := Finset.mem_range.1 hj
      have e1 : (if j < n then i j else (x (j - n)).length + i' (j - n)) = i j :=
        ite_eq_left (by omega)
      have e2 : (if j + 1 < n then i (j + 1) else (x (j + 1 - n)).length + i' (j + 1 - n)) =
          i (j + 1) := ite_eq_left (by omega)
      beta_reduce; rw [e1, e2]
    · have key : ∀ k, ej (Wt s k) M (i' k) ≤ ej (Wt t (n + k)) M
          (if n + k < n then i (n + k) else (x (n + k - n)).length + i' (n + k - n)) := by
        intro k
        obtain ⟨y, hy⟩ := hW k
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hy]
        exact ej_mono fun h => h.append _ _
      have := Nat.mul_le_mul (key j) (key (j + 1))
      rwa [← add_assoc, show n + j = n - 1 + 1 + j by omega] at this

/-- **Fekete's lemma** for sequences superadditive from `2` on. -/
lemma fekete {a : ℕ → ℕ} (hb : ∀ n, a n ≤ n) (h : ∀ n m, 2 ≤ n → 2 ≤ m → a n + a m ≤ a (n + m)) :
    Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 (⨆ H : {H : ℕ // 2 ≤ H}, (a H : ℝ) / H)) := by
  have hbd : BddAbove (Set.range fun H : {H : ℕ // 2 ≤ H} => (a H : ℝ) / H) :=
    ⟨1, by rintro _ ⟨H, rfl⟩; exact div_le_one_of_le₀ (by exact_mod_cast hb _) (by positivity)⟩
  have : Nonempty {H : ℕ // 2 ≤ H} := ⟨⟨2, le_rfl⟩⟩
  have key : ∀ H k r, 2 ≤ H → 2 ≤ r → k * a H ≤ a (k * H + r) := by
    intro H k r hH hr
    induction k with
    | zero => simp
    | succ k ih =>
      have := h H (k * H + r) hH (by omega)
      rw [show (k + 1) * H + r = H + (k * H + r) by ring, add_mul, one_mul]; omega
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨⟨H, hH⟩, hS⟩ := exists_lt_of_lt_ciSup
    (show (⨆ H : {H : ℕ // 2 ≤ H}, (a H : ℝ) / H) - ε / 2 < ⨆ H : {H : ℕ // 2 ≤ H}, (a H : ℝ) / H
      by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((H + 2 : ℝ) / (ε / 2))
  refine ⟨N + 2, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have h1 : (a n : ℝ) / n ≤ ⨆ H : {H : ℕ // 2 ≤ H}, (a H : ℝ) / H :=
    le_ciSup (f := fun H : {H : ℕ // 2 ≤ H} => (a H : ℝ) / H) hbd ⟨n, by omega⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  refine ⟨by linarith, ?_⟩
  have h2 := key H ((n - 2) / H) ((n - 2) % H + 2) hH (by omega)
  rw [← add_assoc, Nat.div_add_mod', Nat.sub_add_cancel (by omega)] at h2
  have h3 : n < (n - 2) / H * H + H + 2 := by
    have := Nat.lt_div_mul_add (a := n - 2) (show 0 < H by omega); omega
  have h2' : ((n - 2) / H : ℕ) * (a H : ℝ) ≤ a n := by exact_mod_cast h2
  have h3' : (n : ℝ) < ((n - 2) / H : ℕ) * (H : ℝ) + H + 2 := by exact_mod_cast h3
  have h4 : (H + 2 : ℝ) / n < ε / 2 := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ (by positivity)] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    nlinarith
  have h5 : (a H : ℝ) / H - (H + 2 : ℝ) / n ≤ a n / n := by
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hH0 hn0]
    have ha : (a H : ℝ) ≤ H := by exact_mod_cast hb H
    have ha0 : (0 : ℝ) ≤ a H := by positivity
    nlinarith
  linarith

lemma AM_le (M : ℕ) (n : ℕ) : AM M n ≤ n := by
  rcases lt_or_ge n 2 with h | h
  · refine (Nat.sInf_le (Set.mem_range_self fun _ => true)).trans (csSup_le' ?_)
    rintro _ ⟨i, -, -, rfl⟩; exact (Sm_le _ _ _ _).trans (by omega)
  · obtain ⟨i, -, -, hk⟩ := (le_AM h).1 (le_refl (AM M n)) fun _ => true
    exact hk.trans ((Sm_le _ _ _ _).trans (by omega))

lemma CM_le (M : ℕ) (n : ℕ) : CM M n ≤ n := by
  obtain ⟨i, -, hk⟩ := le_CM.1 (le_refl (CM M n)) fun _ => true
  exact hk.trans ((Sm_le _ _ _ _).trans (by omega))

/-- `a_M = lim_n A_M(n)/n = sup_{H ≥ 2} A_M(H)/H`. -/
noncomputable def aM (M : ℕ) : ℝ := ⨆ H : {H : ℕ // 2 ≤ H}, (AM M H : ℝ) / H

/-- **Proposition 2.1 (c)**, first part. -/
theorem prop21c_lim (M : ℕ) : Tendsto (fun n => (AM M n : ℝ) / n) atTop (𝓝 (aM M)) :=
  fekete (AM_le M) fun _ _ => prop21b M

lemma Sm_anti {M M' : ℕ} (h : M ≤ M') (t : ℕ → Bool) (n : ℕ) (i : ℕ → ℕ) :
    Sm t M' n i ≤ Sm t M n i := Finset.sum_le_sum fun _ _ =>
  Nat.mul_le_mul (ej_mono fun h' => h'.of_le h) (ej_mono fun h' => h'.of_le h)

lemma AM_anti {M M' : ℕ} (h : M ≤ M') {n : ℕ} (hn : 2 ≤ n) : AM M' n ≤ AM M n := by
  rw [le_AM hn]; intro t
  obtain ⟨i, hi, h2, hk⟩ := (le_AM hn).1 (le_refl (AM M' n)) t
  exact ⟨i, hi, h2, hk.trans (Sm_anti h _ _ _)⟩

lemma aM_anti : Antitone aM := fun M M' h =>
  le_of_tendsto_of_tendsto (prop21c_lim M') (prop21c_lim M) (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast AM_anti h hn) (by positivity))

lemma aM_nonneg (M : ℕ) : 0 ≤ aM M := ge_of_tendsto' (prop21c_lim M) fun _ => by positivity
lemma aM_le_one (M : ℕ) : aM M ≤ 1 := le_of_tendsto' (prop21c_lim M) fun n =>
  div_le_one_of_le₀ (by exact_mod_cast AM_le M n) (by positivity)

/-- `limsup_n C_M(n)/n` and `liminf_n C_M(n)/n` lie between `a_M` and `a_{M-2}`. -/
lemma CM_bounds (M : ℕ) : aM (M + 2) ≤ liminf (fun n : ℕ => (CM (M + 2) n : ℝ) / n) atTop ∧
    liminf (fun n : ℕ => (CM (M + 2) n : ℝ) / n) atTop ≤
      limsup (fun n : ℕ => (CM (M + 2) n : ℝ) / n) atTop ∧
    limsup (fun n : ℕ => (CM (M + 2) n : ℝ) / n) atTop ≤ aM M := by
  have hb1 : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => (CM (M + 2) n : ℝ) / n :=
    isBoundedUnder_of ⟨1, fun n => div_le_one_of_le₀ (by exact_mod_cast CM_le _ n) (by positivity)⟩
  have hb2 : IsBoundedUnder (· ≥ ·) atTop fun n : ℕ => (CM (M + 2) n : ℝ) / n :=
    isBoundedUnder_of ⟨0, fun n => by positivity⟩
  refine ⟨?_, liminf_le_limsup hb1 hb2, ?_⟩
  · rw [← (prop21c_lim (M + 2)).liminf_eq]
    refine liminf_le_liminf ?_ (prop21c_lim _).isBoundedUnder_ge hb1.isCoboundedUnder_ge
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast (prop21a _ hn).2) (by positivity)
  · rw [← (prop21c_lim M).limsup_eq]
    refine limsup_le_limsup ?_ hb2.isCoboundedUnder_le (prop21c_lim _).isBoundedUnder_le
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast (prop21a M hn).1) (by positivity)

lemma tendsto_aM : Tendsto aM atTop (𝓝 (⨅ M, aM M)) :=
  tendsto_atTop_ciInf aM_anti ⟨0, by rintro _ ⟨M, rfl⟩; exact aM_nonneg M⟩

/-- The outer limit defining `Γ` exists. -/
theorem tendsto_Gam_limsup :
    Tendsto (fun M : ℕ => limsup (fun n : ℕ => (CM M n : ℝ) / n) atTop) atTop (𝓝 (⨅ M, aM M)) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ((tendsto_add_atTop_iff_nat 2).2 tendsto_aM)
    tendsto_aM (fun M => (CM_bounds M).1.trans (CM_bounds M).2.1) fun M => (CM_bounds M).2.2

/-- **Proposition 2.1 (c)**, (2.1). -/
theorem prop21c : Gam = (⨅ M, aM M) ∧
    Tendsto (fun M : ℕ => limsup (fun n : ℕ => (CM M n : ℝ) / n) atTop) atTop (𝓝 Gam) ∧
    Tendsto (fun M : ℕ => liminf (fun n : ℕ => (CM M n : ℝ) / n) atTop) atTop (𝓝 Gam) := by
  have h : Gam = ⨅ M, aM M := tendsto_Gam_limsup.limUnder_eq
  refine ⟨h, h ▸ tendsto_Gam_limsup, ?_⟩
  rw [h, ← tendsto_add_atTop_iff_nat 2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ((tendsto_add_atTop_iff_nat 2).2 tendsto_aM)
    tendsto_aM (fun M => (CM_bounds M).1) fun M => (CM_bounds M).2.1.trans (CM_bounds M).2.2

/-- The statement **(F)** for a given density. -/
def FF (δ : ℝ) : Prop := ∀ M ≥ 1, ∃ H ≥ 2, ∀ t, ∃ i, IsPt t H i ∧ (Wt t H)[i H]? = some true ∧
  δ * H ≤ Sm t M H i

lemma le_Gam_of_FF {δ : ℝ} (h : FF δ) : δ ≤ Gam := by
  rw [prop21c.1]
  refine le_ciInf fun M => ?_
  obtain ⟨H, hH, hF⟩ := h (M + 1) (by omega)
  have h1 : δ * H ≤ AM (M + 1) H := by
    have : ⌈δ * H⌉₊ ≤ AM (M + 1) H := (le_AM hH).2 fun t => by
      obtain ⟨i, h1, h2, h3⟩ := hF t; exact ⟨i, h1, h2, Nat.ceil_le.2 h3⟩
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have h2 : (AM (M + 1) H : ℝ) / H ≤ aM (M + 1) := le_ciSup (f := fun H : {H : ℕ // 2 ≤ H} =>
    (AM (M + 1) H : ℝ) / H) ⟨1, by
      rintro _ ⟨H, rfl⟩; exact div_le_one_of_le₀ (by exact_mod_cast AM_le _ _) (by positivity)⟩
    ⟨H, hH⟩
  have h3 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  exact ((le_div_iff₀ h3).2 h1).trans (h2.trans (aM_anti (by omega)))

lemma FF_of_lt_Gam {δ : ℝ} (h : δ < Gam) : FF δ := by
  intro M _
  have h1 : δ < aM M := h.trans_le (prop21c.1 ▸ ciInf_le ⟨0, by
    rintro _ ⟨M, rfl⟩; exact aM_nonneg M⟩ M)
  have : Nonempty {H : ℕ // 2 ≤ H} := ⟨⟨2, le_rfl⟩⟩
  obtain ⟨⟨H, hH⟩, h2⟩ := exists_lt_of_lt_ciSup h1
  refine ⟨H, hH, fun t => ?_⟩
  obtain ⟨i, hi, h3, hk⟩ := (le_AM hH).1 (le_refl (AM M H)) t
  have h4 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  exact ⟨i, hi, h3, ((lt_div_iff₀ h4).1 h2).le.trans (by exact_mod_cast hk)⟩

/-- `(F)` is the statement `Γ > 0`. -/
theorem F_iff : (∃ δ > 0, FF δ) ↔ 0 < Gam :=
  ⟨fun ⟨_, h0, h⟩ => h0.trans_le (le_Gam_of_FF h), fun h => ⟨Gam / 2, by linarith,
    FF_of_lt_Gam (by linarith)⟩⟩

lemma Gam_nonneg : 0 ≤ Gam := prop21c.1 ▸ le_ciInf aM_nonneg
lemma Gam_le_one : Gam ≤ 1 := prop21c.1 ▸ (ciInf_le ⟨0, by
  rintro _ ⟨M, rfl⟩; exact aM_nonneg M⟩ 0).trans (aM_le_one 0)

end DZ
end Kol
