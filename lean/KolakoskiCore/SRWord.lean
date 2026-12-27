import KolakoskiCore.SRAlg
import Mathlib.Data.List.GetD

/-!
# Self-readers over `{1, 2, 2^s + 1}`: words, rays, shallow agreement and the toggle

Sections 2.1, 2.3 and 2.4 of the published note `structure/self-reader-barrier`.
-/

namespace Kol
namespace SR

open List

/-- Partial sums: run `i` of a self-reader occupies the cuts `[P c i, P c (i+1))`. -/
def P (c : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, c j

@[simp] lemma P_zero (c : ℕ → ℕ) : P c 0 = 0 := rfl
lemma P_succ (c : ℕ → ℕ) (i : ℕ) : P c (i + 1) = P c i + c i := Finset.sum_range_succ _ _

lemma P_congr {c c' : ℕ → ℕ} {n i : ℕ} (h : ∀ y < n, c y = c' y) (hi : i ≤ n) : P c i = P c' i :=
  Finset.sum_congr rfl fun j hj => h j (by have := Finset.mem_range.1 hj; omega)

/-- A self-reader over `{1, 2, Q}`, `Q = 2^s + 1`: run `i` occupies `[P i, P (i+1))`, so it has
length `c i`; its value is 2 for odd `i` and 1 or `Q` for even `i`. -/
structure Rd (s : ℕ) (c : ℕ → ℕ) : Prop where
  h0 : c 0 = 1
  h1 : c 1 = 2
  pos : ∀ y, 1 ≤ c y
  run : ∀ i y, P c i ≤ y → y < P c (i + 1) → c y = c (P c i)
  odd : ∀ i, i % 2 = 1 → c (P c i) = 2
  even : ∀ i, i % 2 = 0 → c (P c i) = 1 ∨ c (P c i) = 2 ^ s + 1

section basic
variable {c : ℕ → ℕ} (hp : ∀ y, 1 ≤ c y)
include hp

lemma P_lt_succ (i : ℕ) : P c i < P c (i + 1) := by rw [P_succ]; have := hp i; omega
lemma P_strictMono : StrictMono (P c) := strictMono_nat_of_lt_succ (P_lt_succ hp)
lemma P_mono : Monotone (P c) := (P_strictMono hp).monotone
lemma le_P (i : ℕ) : i ≤ P c i := (P_strictMono hp).le_apply
lemma P_add_ge (i n : ℕ) : P c i + n ≤ P c (i + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc i, P_succ]; have := hp (i + n); omega

/-- Every cut lies in a run. -/
lemma exists_par (y : ℕ) : ∃ i ≤ y, P c i ≤ y ∧ y < P c (i + 1) := by
  classical
  have h : ∃ n, y < P c n := ⟨y + 1, le_P hp _⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find h = i + 1 :=
    ⟨Nat.find h - 1, by have : Nat.find h ≠ 0 := fun e => by have := Nat.find_spec h; simp [e] at this
                        omega⟩
  have h1 : P c i ≤ y := not_lt.1 (Nat.find_min h (by omega))
  exact ⟨i, (le_P hp i).trans h1, h1, hi ▸ Nat.find_spec h⟩

lemma par_unique {i j y : ℕ} (h1 : P c i ≤ y) (h2 : y < P c (i + 1)) (h3 : P c j ≤ y)
    (h4 : y < P c (j + 1)) : i = j := by
  have a := (P_strictMono hp).lt_iff_lt.1 (h1.trans_lt h4)
  have b := (P_strictMono hp).lt_iff_lt.1 (h3.trans_lt h2)
  omega

end basic

namespace Rd
variable {s : ℕ} {c : ℕ → ℕ} (h : Rd s c)
include h

lemma P1 : P c 1 = 1 := by rw [P_succ, P_zero, h.h0]
lemma P2 : P c 2 = 3 := by rw [P_succ, h.P1, h.h1]

lemma lt_P {i : ℕ} (hi : 2 ≤ i) : i < P c i := by
  have := P_add_ge h.pos 2 (i - 2); rw [h.P2, show 2 + (i - 2) = i by omega] at this; omega

lemma letter {i q : ℕ} (hq : q < c i) : c (P c i + q) = c (P c i) :=
  h.run i _ (by omega) (by rw [P_succ]; omega)

lemma vals (y : ℕ) : c y = 1 ∨ c y = 2 ∨ c y = 2 ^ s + 1 := by
  obtain ⟨i, -, h1, h2⟩ := exists_par h.pos y
  rw [h.run i y h1 h2]
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · rcases h.even i e with e | e <;> simp [e]
  · simp [h.odd i e]

lemma le_Q (hs : 1 ≤ s) (y : ℕ) : c y ≤ 2 ^ s + 1 := by
  have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  rcases h.vals y with e | e | e <;> omega

end Rd

/-! ### Rays -/

/-- The ray of a cut. -/
def X (c : ℕ → ℕ) (i : ℕ) : Bits := fun m => ((P c)^[m] i).bodd

lemma X_zero (c : ℕ → ℕ) (i : ℕ) : X c i 0 = i.bodd := rfl
lemma tl_X (c : ℕ → ℕ) (i : ℕ) : tl (X c i) = X c (P c i) := rfl
lemma X_add (c : ℕ → ℕ) (i m n : ℕ) : X c i (m + n) = X c ((P c)^[m] i) n := by
  unfold X; rw [add_comm, Function.iterate_add_apply]

/-- The ray computed from the letters to the left (display (2.3)). -/
def Y (c : ℕ → ℕ) (i : ℕ) : Bits := act ((List.range i).map c) (fun _ => false)

lemma Y_succ (c : ℕ → ℕ) (i : ℕ) : Y c (i + 1) = g (c i) (Y c i) := by
  unfold Y g; rw [List.range_succ, map_append, act_append]; rfl

lemma Y_congr {c c' : ℕ → ℕ} {i : ℕ} (h : ∀ y < i, c y = c' y) : Y c i = Y c' i := by
  unfold Y; congr 1; apply map_congr_left; intro y hy; exact h y (by simpa using hy)

lemma act_low {V : List ℕ} {x y : Bits} {n : ℕ} (h : ∀ m < n, x m = y m) :
    ∀ m < n, act V x m = act V y m := fun _ hm => act_congr V fun i hi => h i (by omega)

lemma lt_bodd {i : ℕ} (hi : i % 2 = 1) : lt i.bodd = 2 := by
  have := Nat.mod_two_of_bodd i; cases e : i.bodd <;> simp_all [lt]
lemma lt_bodd0 {i : ℕ} (hi : i % 2 = 0) : lt i.bodd = 1 := by
  have := Nat.mod_two_of_bodd i; cases e : i.bodd <;> simp_all [lt]

/-- `g_Q` and `g_1` have the same iterates below bit `2s + 1`. -/
lemma g_Q_iter (s n : ℕ) {x y : Bits} (h : ∀ m < 2 * s + 1, x m = y m) :
    ∀ m < 2 * s + 1, (g (2 ^ s + 1))^[n] x m = (g 1)^[n] y m := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih fun m hm => (g_Q s x m hm).trans (g_congr 1 h m hm)

/-- **Lemma 2.2**: crossing the letter `c i` acts on the first `H = 2s + 2` bits as `g_(c i)`. -/
theorem X_succ {s : ℕ} {c : ℕ → ℕ} (h : Rd s c) :
    ∀ n ≤ 2 * s + 2, ∀ i, ∀ m < n, X c (i + 1) m = g (c i) (X c i) m := by
  intro n
  induction n with
  | zero => intro _ _ m hm; omega
  | succ n ih =>
    intro hn i m hm
    cases m with
    | zero => rw [g_zero, X_zero, X_zero, Nat.bodd_succ]
    | succ m =>
      show X c (P c (i + 1)) m = act [c i] (X c i) (m + 1)
      rw [show act [c i] (X c i) (m + 1) = tl (act [c i] (X c i)) m from rfl, tl_act, E_singleton,
        tl_X, act_rep, X_zero]
      have key : ∀ q ≤ c i, ∀ m < n, X c (P c i + q) m = (g (c (P c i)))^[q] (X c (P c i)) m := by
        intro q
        induction q with
        | zero => intro _ m _; rfl
        | succ q iq =>
          intro hq m hm
          rw [← add_assoc, ih (by omega) (P c i + q) m hm, h.letter (by omega),
            Function.iterate_succ_apply']
          exact g_congr _ (iq (by omega)) m hm
      rw [P_succ, key _ le_rfl m (by omega)]
      rcases Nat.mod_two_eq_zero_or_one i with e | e
      · rw [lt_bodd0 e]
        rcases h.even i e with e | e
        · rw [e]
        · rw [e]; exact g_Q_iter s _ (fun _ _ => rfl) m (by omega)
      · rw [lt_bodd e, h.odd i e]

/-- **Lemma 2.2**, second part: `K`'s binary rule on the first `H - 1` bits, with `Q` read as 1. -/
theorem X_succ_binary {s : ℕ} {c : ℕ → ℕ} (h : Rd s c) (i : ℕ) :
    ∀ m < 2 * s + 1, X c (i + 1) m = g (if c i = 2 then 2 else 1) (X c i) m := by
  intro m hm
  rw [X_succ h _ le_rfl i m (by omega)]
  rcases h.vals i with e | e | e
  · simp [e]
  · simp [e]
  · rw [e]; split_ifs with e'
    · rw [e']
    · exact g_Q s _ m hm

/-- Display (2.3): the first `H` bits are computed from the left. -/
theorem X_eq_Y {s : ℕ} {c : ℕ → ℕ} (h : Rd s c) (i : ℕ) : ∀ m < 2 * s + 2, X c i m = Y c i m := by
  induction i with
  | zero =>
    intro m _
    have : ∀ m, (P c)^[m] 0 = 0 := fun m => Function.iterate_fixed (P_zero c) m
    simp [X, this, Y]
  | succ i ih =>
    intro m hm
    rw [X_succ h _ le_rfl i m hm, Y_succ]; exact g_congr _ ih m hm

/-- The rays inside a run of odd value, below bit `2s + 1`. -/
theorem X_run {s : ℕ} {c : ℕ → ℕ} (h : Rd s c) {i q : ℕ} (hi : i % 2 = 0) (hq : q ≤ c i) :
    ∀ m < 2 * s + 1, X c (P c i + q) m = (g 1)^[q] (tl (X c i)) m := by
  induction q with
  | zero => intro m _; rfl
  | succ q ih =>
    intro m hm
    rw [← add_assoc, X_succ_binary h _ m hm, h.letter (by omega), Function.iterate_succ_apply']
    have : c (P c i) ≠ 2 ∨ s = 0 := by
      rcases h.even i hi with e | e
      · left; omega
      · rcases Nat.eq_zero_or_pos s with e0 | e0
        · right; exact e0
        · left
          have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) e0
          omega
    rcases this with e | rfl
    · rw [ite_eq_right e]; exact g_congr _ (ih (by omega)) m hm
    · obtain rfl : m = 0 := by omega
      rw [g_zero, g_zero, ih (by omega) 0 (by omega)]

/-! ### The toggle -/

/-- Crossing `n` letters `Q` or `n` letters `1`: the first difference is at bit `2s + 1`, and it
is the sum of `A_s` over the cuts crossed (Lemma 2.3(a)). -/
lemma rep_toggle (s : ℕ) (hs : 1 ≤ s) (n : ℕ) (x : Bits) :
    (act (replicate n (2 ^ s + 1)) x (2 * s + 1) ^^ act (replicate n 1) x (2 * s + 1)) =
      xs n fun q => A s ((g 1)^[q] x) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [act_rep, act_rep]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [xs_succ, ← ih, Function.iterate_succ_apply', Function.iterate_succ_apply']
    set y := (g (2 ^ (t + 1) + 1))^[n] x with hy
    set z := (g 1)^[n] x with hz
    have hyz : ∀ m < 2 * (t + 1) + 1, y m = z m := g_Q_iter (t + 1) n fun _ _ => rfl
    show ((y _ ^^ (S [2 ^ (t + 1) + 1] y _).length.bodd) ^^ (z _ ^^ (S [1] z _).length.bodd)) = _
    rw [S_congr _ hyz]
    have := S_Q (t + 1) hs z
    rw [← this]
    cases y (2 * (t + 1) + 1) <;> cases z (2 * (t + 1) + 1) <;>
      cases (S [2 ^ (t + 1) + 1] z (2 * (t + 1) + 1)).length.bodd <;>
      cases (S [1] z (2 * (t + 1) + 1)).length.bodd <;> rfl

/-- A difference first showing at bit `n` survives any common crossing word. -/
lemma act_diff (V : List ℕ) {x y : Bits} {n : ℕ} (h : ∀ m < n, x m = y m) :
    (act V x n ^^ act V y n) = (x n ^^ y n) := by
  unfold act; rw [S_congr V h]
  cases x n <;> cases y n <;> cases (S V y n).length.bodd <;> rfl

/-- Bit `H` of a cut is bit `H - 1` of its image. -/
lemma X_H {s : ℕ} {c : ℕ → ℕ} (h : Rd s c) (i : ℕ) :
    X c i (2 * s + 2) = Y c (P c i) (2 * s + 1) := by
  rw [← X_eq_Y h _ _ (by omega)]; rfl

lemma map_range_add (c : ℕ → ℕ) (a b : ℕ) :
    (List.range (a + b)).map c = (List.range a).map c ++ (List.range b).map fun q => c (a + q) := by
  rw [List.range_add, map_append, map_map]; rfl

/-- **Lemma 2.3(a)**: two self-readers whose letters agree on the runs before run `r`, whose runs
`r` have the values 1 and `Q`, and which agree on the runs after it up to `e`. If the sum
`C_s(r)` is odd, bit `H` of the cut `e` changes. -/
theorem toggle {s : ℕ} (hs : 1 ≤ s) {c c' : ℕ → ℕ} (h : Rd s c) (h' : Rd s c') {r e : ℕ}
    (hre : r < e) (hc : ∀ y < e, c y = c' y) (hl : ∀ y < P c r, c y = c' y)
    (h1 : c (P c r) = 1) (hQ : c' (P c r) = 2 ^ s + 1)
    (ht : ∀ y, P c (r + 1) ≤ y → y < P c e → c y = c' y)
    (hC : C s (X c r) (c r) = true) :
    X c' e (2 * s + 2) = !X c e (2 * s + 2) := by
  have hP : ∀ i ≤ e, P c i = P c' i := fun i hi => P_congr hc hi
  rw [X_H h, X_H h', ← hP e le_rfl]
  obtain ⟨n, hn⟩ : ∃ n, P c e = P c r + (c r + n) :=
    ⟨P c e - P c (r + 1), by have := P_mono h.pos hre; rw [Nat.succ_eq_add_one] at this
                             have := P_succ c r; omega⟩
  have e1 : ∀ d : ℕ → ℕ, Y d (P c e) =
      act ((List.range n).map fun q => d (P c r + (c r + q)))
        (act ((List.range (c r)).map fun q => d (P c r + q)) (Y d (P c r))) := by
    intro d; unfold Y; rw [hn, map_range_add, map_range_add, act_append, act_append]
  have e2 : ((List.range n).map fun q => c' (P c r + (c r + q))) =
      (List.range n).map fun q => c (P c r + (c r + q)) := by
    apply map_congr_left; intro q hq
    have := List.mem_range.1 hq
    exact (ht _ (by rw [P_succ]; omega) (by omega)).symm
  have e3 : ((List.range (c r)).map fun q => c (P c r + q)) = replicate (c r) 1 := by
    rw [List.eq_replicate_iff]; refine ⟨by simp, ?_⟩
    intro b hb; simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨q, hq, rfl⟩ := hb; rw [h.letter hq, h1]
  have e4 : ((List.range (c r)).map fun q => c' (P c r + q)) = replicate (c r) (2 ^ s + 1) := by
    rw [List.eq_replicate_iff]; refine ⟨by simp, ?_⟩
    intro b hb; simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨q, hq, rfl⟩ := hb
    rw [hP r hre.le, h'.letter (by rwa [← hc r hre]), ← hP r hre.le, hQ]
  have e5 : Y c' (P c r) = Y c (P c r) := Y_congr fun y hy => (hl y hy).symm
  rw [e1 c, e1 c', e2, e3, e4, e5]
  set y := Y c (P c r)
  have d1 := act_diff ((List.range n).map fun q => c (P c r + (c r + q)))
    (x := act (replicate (c r) (2 ^ s + 1)) y) (y := act (replicate (c r) 1) y) (n := 2 * s + 1)
    (by rw [act_rep, act_rep]; exact g_Q_iter s _ fun _ _ => rfl)
  rw [rep_toggle s hs] at d1
  have d2 : (xs (c r) fun q => A s ((g 1)^[q] y)) = true := by
    rw [← hC]; unfold C
    apply xs_congr; intro q _
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    apply A_congr; intro m hm
    refine g_iter_congr 1 q (n := 2 * t + 1) ?_ m hm
    intro m hm
    show Y c _ m = X c (P c r) m
    exact (X_eq_Y h _ m (by omega)).symm
  rw [d2] at d1
  generalize act _ _ _ = a at d1 ⊢
  generalize act _ _ _ = b at d1 ⊢
  revert a b; decide

/-! ### Words from causal rules -/

/-- The word `c` with its letters from `n` on replaced by 1. -/
def cut (n : ℕ) (c : ℕ → ℕ) : ℕ → ℕ := fun y => if y < n then c y else 1

/-- The first `i` runs written by the rule `f`. -/
def pre (f : (ℕ → ℕ) → ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => pre f i ++ replicate ((pre f i).getD i (f (fun y => (pre f i).getD y 1) i))
      (f (fun y => (pre f i).getD y 1) i)

lemma pre_prefix (f : (ℕ → ℕ) → ℕ → ℕ) (i n : ℕ) : pre f i <+: pre f (i + n) := by
  induction n with
  | zero => exact prefix_rfl
  | succ n ih => exact ih.trans (by rw [← add_assoc, pre]; exact prefix_append _ _)

lemma getD_prefix {l l' : List ℕ} (h : l <+: l') {y : ℕ} (hy : y < l.length) (d d' : ℕ) :
    l.getD y d = l'.getD y d' := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hy, List.getD_eq_getElem _ _ hy, List.getD_eq_getElem _ _ hy]

/-- Every rule writes a word: run `i` has value `f (letters written so far) i`. -/
theorem exists_word (f : (ℕ → ℕ) → ℕ → ℕ) (hf : ∀ c i, 1 ≤ f c i) (f0 : ∀ c, f c 0 = 1)
    (f1 : ∀ c, f c 1 = 2) :
    ∃ c : ℕ → ℕ, c 0 = 1 ∧ c 1 = 2 ∧ (∀ y, 1 ≤ c y) ∧
      ∀ i y, P c i ≤ y → y < P c (i + 1) → c y = f (cut (P c i) c) i := by
  set c : ℕ → ℕ := fun y => (pre f (y + 1)).getD y 1 with hcdef
  have p1 : pre f 1 = [1] := by simp [pre, f0]
  have p2 : pre f 2 = [1, 2, 2] := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, pre, p1, f1]; rfl
  have pos1 : ∀ i, ∀ y ∈ pre f i, 1 ≤ y := by
    intro i; induction i with
    | zero => simp [pre]
    | succ i ih =>
      intro y hy; rw [pre, List.mem_append] at hy
      rcases hy with hy | hy
      · exact ih y hy
      · rw [List.eq_of_mem_replicate hy]; exact hf _ _
  have len : ∀ i, i < (pre f (i + 2)).length ∧ i + 2 < (pre f (i + 2)).length := by
    intro i; induction i with
    | zero => rw [p2]; simp
    | succ i ih =>
      rw [show i + 1 + 2 = i + 2 + 1 by ring, pre, List.length_append, List.length_replicate,
        List.getD_eq_getElem _ _ ih.2]
      have := pos1 _ _ (List.getElem_mem ih.2)
      omega
  have len' : ∀ y, y < (pre f (y + 1)).length := by
    intro y; cases y with
    | zero => rw [p1]; simp
    | succ y => have := (len y).2; rw [show y + 1 + 1 = y + 2 by ring]; omega
  have hc : ∀ i y, y < (pre f i).length → (pre f i).getD y 1 = c y := by
    intro i y hy
    rcases Nat.le_total i (y + 1) with h | h
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      show _ = (pre f (y + 1)).getD y 1
      rw [hn]; exact getD_prefix (pre_prefix f i n) hy _ _
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      rw [hn]; exact (getD_prefix (pre_prefix f (y + 1) n) (len' y) _ _).symm
  have hcnt : ∀ i, (pre f i).getD i (f (fun y => (pre f i).getD y 1) i) = c i := by
    intro i
    rcases Nat.lt_or_ge i 2 with h | h
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · show f _ 0 = _; rw [f0]; show _ = (pre f 1).getD 0 1; rw [p1]; rfl
      · rw [p1]; show f _ 1 = (pre f 2).getD 1 1; rw [f1, p2]; rfl
    · have h1 := (len (i - 2)).2
      rw [show i - 2 + 2 = i by omega] at h1
      rw [← hc i i h1]; exact getD_prefix prefix_rfl h1 _ _
  have hlen : ∀ i, (pre f i).length = P c i := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => rw [pre, hcnt, List.length_append, List.length_replicate, ih, P_succ]
  have hcut : ∀ i, (fun y => (pre f i).getD y 1) = cut (P c i) c := by
    intro i; funext y; unfold cut; rw [← hlen]
    split_ifs with h
    · exact hc i y h
    · exact List.getD_eq_default _ _ (by omega)
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · show (pre f 1).getD 0 1 = 1; rw [p1]; rfl
  · show (pre f 2).getD 1 1 = 2; rw [p2]; rfl
  · intro y; show 1 ≤ (pre f (y + 1)).getD y 1
    rw [List.getD_eq_getElem _ _ (len' y)]; exact pos1 _ _ (List.getElem_mem _)
  · intro i y h1 h2
    have h3 : y < (pre f (i + 1)).length := by rw [hlen]; exact h2
    rw [← hc (i + 1) y h3, pre, hcnt, hcut, List.getD_append_right _ _ _ _ (by rw [hlen]; exact h1),
      hlen]
    rw [P_succ] at h2
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]

end SR
end Kol
