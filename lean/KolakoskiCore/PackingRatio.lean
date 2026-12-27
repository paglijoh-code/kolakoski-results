import KolakoskiCore.TileThm
import KolakoskiCore.Crossing

/-!
# Published note `returns/packing-ratio`: the type tree and Theorem 2

The note *The packing ratio of the Kolakoski tree* defines a tree of types `e = (a, x)` (a letter and a
phase ray) whose children are `(v, σx)` and, for a double, `(v, g_v σx)`, with `v = 1 + x₀` and the
crossing permutations `g_i(b, y) = (1 − b, g_{1+b}^i y)`. It puts `W_n(e) = |τⁿ e| λ^{-n}`
(`λ = 3/2`), `C = sup W_n`, `c = inf_{doubles} W_n` and `R = C/c`.

This file formalizes:
* the type tree `kids`/`tau` exactly as in the note, with `g c = Bf [c]` (`Kol.g`, whose recursion
  `g_cons` is the note's formula for `g_i`);
* the spelling lemma `tau_iter_typesOf`: `τⁿ` of the types of a word is the type list of its `n`-fold
  run expansion (the note: "iterating `τ` by concatenation spells successive run expansions");
* hence `Wn_eq`: `W_n(a, x) = |Wf [a] (x₀ … x_{n−1})| · (2/3)ⁿ`;
* **Theorem 2**: the two literal lengths `1326821` (33 levels) and `8412` (24 levels) as kernel
  certificates, and `R ≥ 169833088/41393349 > 4.1029` (`thm2`, `thm2_num`);
* the value `W₂ = 8/9` used in Theorem 1 (`W2_witness`);
* the rational audits of Theorem 3 and the integer power comparisons of the Theorem 4 table.

The long expansion (1,326,821 letters) is split after 13 levels into 29 chunks, each checked by
`decide +kernel`, and joined by `Wf_append`. No `native_decide`.
-/

namespace Kol.Pack

open Kol Kol.TT List

/-! ### Kernel-friendly forms -/

/-- `Wf` by structural recursion (kernel evaluation). -/
def Wk (w ts : List Bool) : List Bool :=
  List.rec (motive := fun _ => List Bool → List Bool) (fun w => w) (fun t _ ih w => ih (Ek w t)) ts w

/-- Parity of the length, by structural recursion. -/
def park (w : List Bool) : Bool := List.rec false (fun _ _ ih => !ih) w

/-- `Bf` by structural recursion (kernel evaluation). -/
def Bk (w ts : List Bool) : List Bool :=
  List.rec (motive := fun _ => List Bool → List Bool) (fun _ => [])
    (fun t _ ih w => (t ^^ park w) :: ih (Ek w t)) ts w

lemma Wk_eq : ∀ (ts w : List Bool), Wk w ts = Wf w ts
  | [], _ => rfl
  | t :: ts, w => by
    show Wk (Ek w t) ts = Wf (E t w) ts
    rw [Wk_eq ts, Ek_eq]

lemma park_eq (w : List Bool) : park w = w.length.bodd := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    show (!park w) = _
    rw [ih, length_cons, Nat.bodd_succ]

lemma Bk_eq : ∀ (ts w : List Bool), Bk w ts = Bf w ts
  | [], _ => rfl
  | t :: ts, w => by
    show (t ^^ park w) :: Bk (Ek w t) ts = (t ^^ w.length.bodd) :: Bf (E t w) ts
    rw [Bk_eq ts, Ek_eq, park_eq]

lemma cert_conv {u ts ts' : List Bool} {n : ℕ} (h : vsk (Wk u ts) = n ∧ Bk u ts = ts') :
    valsum (Wf u ts) = n ∧ Bf u ts = ts' := by
  rwa [vsk_eq, Wk_eq, Bk_eq] at h

lemma comb (u v ts ts' : List Bool) (n m : ℕ) (h1 : valsum (Wf u ts) = n ∧ Bf u ts = ts')
    (h2 : valsum (Wf v ts') = m) : valsum (Wf (u ++ v) ts) = n + m := by
  rw [Wf_append, valsum_append, h1.1, h1.2, h2]

lemma Wf_tsapp : ∀ (ts₁ w ts₂ : List Bool), Wf w (ts₁ ++ ts₂) = Wf (Wf w ts₁) ts₂
  | [], _, _ => rfl
  | t :: ts₁, w, ts₂ => Wf_tsapp ts₁ (E t w) ts₂

/-! ### The type tree -/

/-- A finite type: a letter (`true` = 2) and the first phase bits of its ray. -/
abbrev Ty := Bool × List Bool

/-- The children `τe` of a type: `(v, σx)` and, for a double, `(v, g_v σx)`; here `v` is the
phase bit `x₀` read as a letter. A type with no phase bits left has no children (truncation). -/
def kids : Ty → List Ty
  | (_, []) => []
  | (a, t :: ts) => if a then [(t, ts), (t, g t ts)] else [(t, ts)]

/-- One generation: concatenate the children. -/
def tau (L : List Ty) : List Ty := L.flatMap kids

/-- The types of the letters of `w` when the first letter has phases `ts`: each next letter's
phases are crossed by `g` of the previous letter. -/
def typesOf : List Bool → List Bool → List Ty
  | [], _ => []
  | x :: w, ts => (x, ts) :: typesOf w (g x ts)

lemma length_typesOf : ∀ (w ts : List Bool), (typesOf w ts).length = w.length
  | [], _ => rfl
  | x :: w, ts => by simp [typesOf, length_typesOf w]

lemma typesOf_append : ∀ (u v ts : List Bool), typesOf (u ++ v) ts = typesOf u ts ++ typesOf v (Bf u ts)
  | [], v, ts => by simp [typesOf, Bf_nil_left]
  | x :: u, v, ts => by
    have hB : Bf (x :: u) ts = Bf u (g x ts) := by rw [← singleton_append, Bf_append]; rfl
    simp only [cons_append, typesOf, typesOf_append u v, hB]

lemma typesOf_rep (a t : Bool) (ts : List Bool) :
    typesOf (replicate (val a) t) ts = kids (a, t :: ts) := by
  cases a <;> rfl

lemma tau_typesOf : ∀ (w : List Bool) (t : Bool) (ts : List Bool),
    tau (typesOf w (t :: ts)) = typesOf (E t w) ts
  | [], _, _ => rfl
  | x :: w, t, ts => by
    rw [typesOf, tau, flatMap_cons, ← tau, g_cons, tau_typesOf w, E, typesOf_append, typesOf_rep,
      Bf_replicate]

/-- **Spelling lemma.** `τⁿ` of the types of `w` are the types of the `n`-fold expansion. -/
lemma tau_iter_typesOf : ∀ (n : ℕ) (w ts : List Bool), n ≤ ts.length →
    tau^[n] (typesOf w ts) = typesOf (Wf w (ts.take n)) (ts.drop n)
  | 0, w, ts, _ => by simp
  | n + 1, w, [], h => by simp at h
  | n + 1, w, t :: ts, h => by
    rw [Function.iterate_succ_apply, tau_typesOf, tau_iter_typesOf n _ _ (by simpa using h)]
    rfl

/-- The first `n` bits of a ray. -/
def pref (n : ℕ) (x : ℕ → Bool) : List Bool := List.ofFn (fun i : Fin n => x i)

/-- `W_n(a, x) = |τⁿ (a, x)| · λ^{-n}`, `λ = 3/2`. -/
noncomputable def Wn (n : ℕ) (a : Bool) (x : ℕ → Bool) : ℝ :=
  ((tau^[n] [(a, pref n x)]).length : ℝ) * (2 / 3) ^ n

lemma Wn_eq (n : ℕ) (a : Bool) (x : ℕ → Bool) :
    Wn n a x = ((Wf [a] (pref n x)).length : ℝ) * (2 / 3) ^ n := by
  have h1 : [(a, pref n x)] = typesOf [a] (pref n x) := rfl
  have hl : (pref n x).length = n := by simp [pref]
  rw [Wn, h1, tau_iter_typesOf n _ _ hl.ge, length_typesOf, show (pref n x).take n = pref n x by
    rw [take_of_length_le hl.le]]

/-! ### Theorem 2: the two literal expansions -/

/-- The 33 starting bits of the first witness. -/
def bits1 : List Bool := [true,false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true,false]
/-- The 24 starting bits of the second witness. -/
def bits2 : List Bool := [false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,true,true,false,true,false,true,true,false]

set_option maxRecDepth 100000 in
/-- Kernel certificate: the 23-level expansion of `2` along `bits2` has value sum `8412`. -/
theorem len2_cert : vsk (Wk [true] (bits2.take 23)) = 8412 := by decide +kernel

/-- `|W₂₄(2; bits2)| = 8412`. -/
theorem len2 : (Wf [true] bits2).length = 8412 := by
  have hb : bits2 = bits2.take 23 ++ [false] := by decide
  rw [hb, Wf_tsapp, show Wf (Wf [true] (bits2.take 23)) [false] = E false (Wf [true] (bits2.take 23))
    from rfl, length_E, ← vsk_eq, ← Wk_eq]
  exact len2_cert

/-- Chunk 0: 15 letters, final length 45400. -/
def cw0 : List Bool := [false,false,true,false,true,true,false,false,true,false,false,true,true,false,true]
/-- Phases entering chunk 0. -/
def cp0 : List Bool := [false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,false,true,false,true]

/-- Chunk 1: 13 letters, final length 46334. -/
def cw1 : List Bool := [true,false,true,false,false,true,true,false,true,true,false,false,true]
/-- Phases entering chunk 1. -/
def cp1 : List Bool := [true,false,true,false,false,true,true,true,false,true,true,true,true,true,false,true,false,true,false]

/-- Chunk 2: 13 letters, final length 45072. -/
def cw2 : List Bool := [false,true,true,false,true,true,false,false,true,false,false,true,true]
/-- Phases entering chunk 2. -/
def cp2 : List Bool := [false,false,true,true,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false]

/-- Chunk 3: 15 letters, final length 46549. -/
def cw3 : List Bool := [false,true,false,false,true,false,true,true,false,false,true,false,false,true,false]
/-- Phases entering chunk 3. -/
def cp3 : List Bool := [true,false,false,true,false,false,false,true,false,false,false,false,false,false,true,true,true,true,false]

/-- Chunk 4: 13 letters, final length 45895. -/
def cw4 : List Bool := [true,true,false,true,true,false,false,true,false,true,true,false,true]
/-- Phases entering chunk 4. -/
def cp4 : List Bool := [false,true,false,false,true,true,true,false,true,false,true,true,true,true,true,false,true,true,true]

/-- Chunk 5: 14 letters, final length 46230. -/
def cw5 : List Bool := [false,false,true,false,false,true,true,false,true,true,false,false,true,false]
/-- Phases entering chunk 5. -/
def cp5 : List Bool := [true,false,true,true,false,false,false,false,true,false,false,true,true,false,false,false,true,true,true]

/-- Chunk 6: 13 letters, final length 48810. -/
def cw6 : List Bool := [true,true,false,true,false,false,true,true,false,true,true,false,true]
/-- Phases entering chunk 6. -/
def cp6 : List Bool := [true,false,false,false,true,true,false,true,false,false,false,true,true,false,true,false,false,true,false]

/-- Chunk 7: 16 letters, final length 50425. -/
def cw7 : List Bool := [false,false,true,false,true,true,false,false,true,false,false,true,true,false,true,true]
/-- Phases entering chunk 7. -/
def cp7 : List Bool := [false,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true]

/-- Chunk 8: 13 letters, final length 45014. -/
def cw8 : List Bool := [false,true,false,false,true,true,false,true,true,false,false,true,false]
/-- Phases entering chunk 8. -/
def cp8 : List Bool := [false,true,true,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,false]

/-- Chunk 9: 14 letters, final length 47514. -/
def cw9 : List Bool := [true,true,false,true,true,false,false,true,false,false,true,false,true,true]
/-- Phases entering chunk 9. -/
def cp9 : List Bool := [true,false,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,false,false]

/-- Chunk 10: 15 letters, final length 51001. -/
def cw10 : List Bool := [false,true,false,false,true,true,false,true,true,false,false,true,false,false,true]
/-- Phases entering chunk 10. -/
def cp10 : List Bool := [true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false]

/-- Chunk 11: 14 letters, final length 47452. -/
def cw11 : List Bool := [false,true,true,false,false,true,false,false,true,true,false,true,false,false]
/-- Phases entering chunk 11. -/
def cp11 : List Bool := [false,false,false,false,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true]

/-- Chunk 12: 14 letters, final length 45915. -/
def cw12 : List Bool := [true,false,true,true,false,true,true,false,false,true,false,false,true,false]
/-- Phases entering chunk 12. -/
def cp12 : List Bool := [false,false,true,true,true,false,true,false,false,false,false,false,false,false,false,true,true,false,false]

/-- Chunk 13: 14 letters, final length 47558. -/
def cw13 : List Bool := [true,true,false,false,true,false,false,true,true,false,true,true,false,true]
/-- Phases entering chunk 13. -/
def cp13 : List Bool := [false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,true,true,true,true]

/-- Chunk 14: 14 letters, final length 45216. -/
def cw14 : List Bool := [false,false,true,false,true,true,false,false,true,false,false,true,false,true]
/-- Phases entering chunk 14. -/
def cp14 : List Bool := [false,true,true,false,false,true,true,false,true,true,true,false,true,false,false,true,false,true,false]

/-- Chunk 15: 14 letters, final length 47192. -/
def cw15 : List Bool := [true,false,true,true,false,false,true,false,true,true,false,true,false,false]
/-- Phases entering chunk 15. -/
def cp15 : List Bool := [false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false]

/-- Chunk 16: 14 letters, final length 49146. -/
def cw16 : List Bool := [true,true,false,true,true,false,false,true,false,false,true,false,true,true]
/-- Phases entering chunk 16. -/
def cp16 : List Bool := [false,false,false,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,true]

/-- Chunk 17: 16 letters, final length 50341. -/
def cw17 : List Bool := [false,false,true,false,false,true,true,false,true,false,false,true,false,false,true,true]
/-- Phases entering chunk 17. -/
def cp17 : List Bool := [false,false,true,true,true,true,false,true,true,true,true,false,true,true,true,false,false,true,false]

/-- Chunk 18: 14 letters, final length 47259. -/
def cw18 : List Bool := [false,true,true,false,false,true,false,true,true,false,true,false,false,true]
/-- Phases entering chunk 18. -/
def cp18 : List Bool := [false,true,true,true,false,true,true,false,true,false,false,true,true,false,true,false,false,false,false]

/-- Chunk 19: 14 letters, final length 45559. -/
def cw19 : List Bool := [true,false,true,true,false,true,false,false,true,false,false,true,true,false]
/-- Phases entering chunk 19. -/
def cp19 : List Bool := [false,false,true,true,false,false,true,false,false,false,false,true,true,false,false,true,false,true,true]

/-- Chunk 20: 14 letters, final length 46546. -/
def cw20 : List Bool := [true,false,false,true,false,true,true,false,true,true,false,false,true,false]
/-- Phases entering chunk 20. -/
def cp20 : List Bool := [false,true,false,false,true,false,false,true,true,false,true,false,false,true,false,false,false,true,false]

/-- Chunk 21: 14 letters, final length 46812. -/
def cw21 : List Bool := [false,true,true,false,true,false,false,true,false,false,true,true,false,true]
/-- Phases entering chunk 21. -/
def cp21 : List Bool := [false,false,true,true,true,false,false,true,true,false,true,false,false,false,false,true,false,false,false]

/-- Chunk 22: 15 letters, final length 48158. -/
def cw22 : List Bool := [true,false,true,false,false,true,false,true,true,false,false,true,false,false,true]
/-- Phases entering chunk 22. -/
def cp22 : List Bool := [false,true,true,true,true,true,false,true,true,false,false,true,false,true,true,true,true,true,true]

/-- Chunk 23: 13 letters, final length 46035. -/
def cw23 : List Bool := [true,false,true,false,false,true,false,false,true,true,false,true,true]
/-- Phases entering chunk 23. -/
def cp23 : List Bool := [true,true,true,true,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true]

/-- Chunk 24: 14 letters, final length 45903. -/
def cw24 : List Bool := [false,true,false,false,true,true,false,true,true,false,false,true,false,false]
/-- Phases entering chunk 24. -/
def cp24 : List Bool := [false,true,false,true,false,false,false,true,false,false,false,false,true,true,true,false,true,true,true]

/-- Chunk 25: 13 letters, final length 46734. -/
def cw25 : List Bool := [true,false,true,true,false,true,false,false,true,true,false,true,true]
/-- Phases entering chunk 25. -/
def cp25 : List Bool := [false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,false,false]

/-- Chunk 26: 15 letters, final length 50506. -/
def cw26 : List Bool := [false,false,true,false,true,true,false,true,true,false,false,true,false,false,true]
/-- Phases entering chunk 26. -/
def cp26 : List Bool := [true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,true]

/-- Chunk 27: 15 letters, final length 48383. -/
def cw27 : List Bool := [true,false,true,false,false,true,false,true,true,false,true,true,false,false,true]
/-- Phases entering chunk 27. -/
def cp27 : List Bool := [false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false]

/-- Chunk 28: 1 letters, final length 3862. -/
def cw28 : List Bool := [false]
/-- Phases entering chunk 28. -/
def cp28 : List Bool := [true,true,true,false,false,true,true,true,false,false,true,true,false,true,false,true,true,true,true]

/-- Phases after the last chunk. -/
def cp29 : List Bool := [false,false,true,false,false,false,true,false,true,true,false,true,true,true,false,true,false,true,false]

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 0. -/
theorem chunk0 : vsk (Wk cw0 cp0) = 45400 ∧ Bk cw0 cp0 = cp1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 1. -/
theorem chunk1 : vsk (Wk cw1 cp1) = 46334 ∧ Bk cw1 cp1 = cp2 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 2. -/
theorem chunk2 : vsk (Wk cw2 cp2) = 45072 ∧ Bk cw2 cp2 = cp3 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 3. -/
theorem chunk3 : vsk (Wk cw3 cp3) = 46549 ∧ Bk cw3 cp3 = cp4 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 4. -/
theorem chunk4 : vsk (Wk cw4 cp4) = 45895 ∧ Bk cw4 cp4 = cp5 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 5. -/
theorem chunk5 : vsk (Wk cw5 cp5) = 46230 ∧ Bk cw5 cp5 = cp6 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 6. -/
theorem chunk6 : vsk (Wk cw6 cp6) = 48810 ∧ Bk cw6 cp6 = cp7 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 7. -/
theorem chunk7 : vsk (Wk cw7 cp7) = 50425 ∧ Bk cw7 cp7 = cp8 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 8. -/
theorem chunk8 : vsk (Wk cw8 cp8) = 45014 ∧ Bk cw8 cp8 = cp9 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 9. -/
theorem chunk9 : vsk (Wk cw9 cp9) = 47514 ∧ Bk cw9 cp9 = cp10 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 10. -/
theorem chunk10 : vsk (Wk cw10 cp10) = 51001 ∧ Bk cw10 cp10 = cp11 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 11. -/
theorem chunk11 : vsk (Wk cw11 cp11) = 47452 ∧ Bk cw11 cp11 = cp12 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 12. -/
theorem chunk12 : vsk (Wk cw12 cp12) = 45915 ∧ Bk cw12 cp12 = cp13 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 13. -/
theorem chunk13 : vsk (Wk cw13 cp13) = 47558 ∧ Bk cw13 cp13 = cp14 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 14. -/
theorem chunk14 : vsk (Wk cw14 cp14) = 45216 ∧ Bk cw14 cp14 = cp15 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 15. -/
theorem chunk15 : vsk (Wk cw15 cp15) = 47192 ∧ Bk cw15 cp15 = cp16 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 16. -/
theorem chunk16 : vsk (Wk cw16 cp16) = 49146 ∧ Bk cw16 cp16 = cp17 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 17. -/
theorem chunk17 : vsk (Wk cw17 cp17) = 50341 ∧ Bk cw17 cp17 = cp18 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 18. -/
theorem chunk18 : vsk (Wk cw18 cp18) = 47259 ∧ Bk cw18 cp18 = cp19 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 19. -/
theorem chunk19 : vsk (Wk cw19 cp19) = 45559 ∧ Bk cw19 cp19 = cp20 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 20. -/
theorem chunk20 : vsk (Wk cw20 cp20) = 46546 ∧ Bk cw20 cp20 = cp21 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 21. -/
theorem chunk21 : vsk (Wk cw21 cp21) = 46812 ∧ Bk cw21 cp21 = cp22 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 22. -/
theorem chunk22 : vsk (Wk cw22 cp22) = 48158 ∧ Bk cw22 cp22 = cp23 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 23. -/
theorem chunk23 : vsk (Wk cw23 cp23) = 46035 ∧ Bk cw23 cp23 = cp24 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 24. -/
theorem chunk24 : vsk (Wk cw24 cp24) = 45903 ∧ Bk cw24 cp24 = cp25 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 25. -/
theorem chunk25 : vsk (Wk cw25 cp25) = 46734 ∧ Bk cw25 cp25 = cp26 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 26. -/
theorem chunk26 : vsk (Wk cw26 cp26) = 50506 ∧ Bk cw26 cp26 = cp27 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 27. -/
theorem chunk27 : vsk (Wk cw27 cp27) = 48383 ∧ Bk cw27 cp27 = cp28 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel certificate for chunk 28. -/
theorem chunk28 : vsk (Wk cw28 cp28) = 3862 ∧ Bk cw28 cp28 = cp29 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The 13-level expansion of `2` along `bits1` is the concatenation of the 29 chunks. -/
theorem split13 : Wk [true] (bits1.take 13) = cw0 ++ (cw1 ++ (cw2 ++ (cw3 ++ (cw4 ++ (cw5 ++ (cw6 ++ (cw7 ++ (cw8 ++ (cw9 ++ (cw10 ++ (cw11 ++ (cw12 ++ (cw13 ++ (cw14 ++ (cw15 ++ (cw16 ++ (cw17 ++ (cw18 ++ (cw19 ++ (cw20 ++ (cw21 ++ (cw22 ++ (cw23 ++ (cw24 ++ (cw25 ++ (cw26 ++ (cw27 ++ (cw28)))))))))))))))))))))))))))) := by decide +kernel

/-- The phases entering chunk 0 are bits 13–31 of `bits1`. -/
theorem cp0_eq : bits1 = bits1.take 13 ++ cp0 ++ [false] := by decide

/-- `|W₃₃(2; bits1)| = 1326821`. -/
theorem len1 : (Wf [true] bits1).length = 1326821 := by
  have h := comb _ _ _ _ _ _ (cert_conv chunk0) (comb _ _ _ _ _ _ (cert_conv chunk1) (comb _ _ _ _ _ _ (cert_conv chunk2) (comb _ _ _ _ _ _ (cert_conv chunk3) (comb _ _ _ _ _ _ (cert_conv chunk4) (comb _ _ _ _ _ _ (cert_conv chunk5) (comb _ _ _ _ _ _ (cert_conv chunk6) (comb _ _ _ _ _ _ (cert_conv chunk7) (comb _ _ _ _ _ _ (cert_conv chunk8) (comb _ _ _ _ _ _ (cert_conv chunk9) (comb _ _ _ _ _ _ (cert_conv chunk10) (comb _ _ _ _ _ _ (cert_conv chunk11) (comb _ _ _ _ _ _ (cert_conv chunk12) (comb _ _ _ _ _ _ (cert_conv chunk13) (comb _ _ _ _ _ _ (cert_conv chunk14) (comb _ _ _ _ _ _ (cert_conv chunk15) (comb _ _ _ _ _ _ (cert_conv chunk16) (comb _ _ _ _ _ _ (cert_conv chunk17) (comb _ _ _ _ _ _ (cert_conv chunk18) (comb _ _ _ _ _ _ (cert_conv chunk19) (comb _ _ _ _ _ _ (cert_conv chunk20) (comb _ _ _ _ _ _ (cert_conv chunk21) (comb _ _ _ _ _ _ (cert_conv chunk22) (comb _ _ _ _ _ _ (cert_conv chunk23) (comb _ _ _ _ _ _ (cert_conv chunk24) (comb _ _ _ _ _ _ (cert_conv chunk25) (comb _ _ _ _ _ _ (cert_conv chunk26) (comb _ _ _ _ _ _ (cert_conv chunk27) ((cert_conv chunk28).1))))))))))))))))))))))))))))
  rw [cp0_eq, Wf_tsapp, Wf_tsapp, show ∀ u, Wf u [false] = E false u from fun _ => rfl, length_E,
    ← Wk_eq (bits1.take 13) [true], split13, h]

/-- The witness rays (bits, then zeros). -/
def ray1 (i : ℕ) : Bool := bits1.getD i false
/-- The second witness ray. -/
def ray2 (i : ℕ) : Bool := bits2.getD i false

lemma pref_ray1 : pref 33 ray1 = bits1 := by decide
lemma pref_ray2 : pref 24 ray2 = bits2 := by decide

theorem W33_ray1 : Wn 33 true ray1 = 1326821 * (2 / 3) ^ 33 := by
  rw [Wn_eq, pref_ray1, len1]; norm_num

theorem W24_ray2 : Wn 24 true ray2 = 8412 * (2 / 3) ^ 24 := by
  rw [Wn_eq, pref_ray2, len2]; norm_num

/-- **Theorem 2.** `R = C/c ≥ 169833088/41393349`: for any finite upper bound `C` of all `W_n` and
any positive lower bound `c` of `W_n` on doubles, `C/c ≥ 169833088/41393349`. (If `C = ∞` or
`c = 0`, `R = ∞` by definition.) -/
theorem thm2 (C c : ℝ) (hC : ∀ n a x, Wn n a x ≤ C) (hc : ∀ n x, c ≤ Wn n true x) (hc0 : 0 < c) :
    (169833088 / 41393349 : ℝ) ≤ C / c := by
  rw [le_div_iff₀ hc0]
  have h1 := hC 33 true ray1
  have h2 := hc 24 ray2
  rw [W33_ray1] at h1
  rw [W24_ray2] at h2
  calc (169833088 / 41393349 : ℝ) * c ≤ 169833088 / 41393349 * (8412 * (2 / 3) ^ 24) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 1326821 * (2 / 3) ^ 33 := by norm_num
    _ ≤ C := h1

/-- The ratio of the two witnesses is exactly `169833088/41393349 > 4.1029`. -/
theorem thm2_num : Wn 33 true ray1 / Wn 24 true ray2 = 169833088 / 41393349 ∧
    (4.1029 : ℝ) < 169833088 / 41393349 := by
  rw [W33_ray1, W24_ray2]; constructor <;> norm_num

/-! ### Theorem 1: the double with `W₂ = 8/9` -/

/-- A double whose first two children are unary (phase rays starting `0, 0`) has `W₂ = 8/9`. -/
theorem W2_witness : Wn 2 true (fun _ => false) = 8 / 9 := by
  rw [Wn_eq, show pref 2 (fun _ => false) = [false, false] from rfl]
  norm_num [E, val]

/-! ### Rational audits of Theorem 3 -/

/-- Theorem 3's constants: `q > 3.0144`, `1 − s/q > 0.002`, `γ = 0.002 (2/3)^17 / s > 6·10⁻⁷`,
`a = 15 s (2/3)^30 < 236·10⁻⁶`, `B₀ − a > 0.002`, and the horizon `47·40000000 + 14`. -/
theorem thm3_audit :
    (3.0144 : ℚ) < 4782969 / 1586704 ∧ (0.002 : ℚ) < 1 - 3.007 / (4782969 / 1586704) ∧
    (6 / 10 ^ 7 : ℚ) < 0.002 * (2 / 3) ^ 17 / 3.007 ∧ 15 * 3.007 * (2 / 3 : ℚ) ^ 30 < 236 / 10 ^ 6 ∧
    (0.002 : ℚ) < 0.007 / 3 - 236 / 10 ^ 6 ∧ 47 * 40000000 + 14 = 1880000014 := by
  norm_num

/-- Theorem 3's Bernoulli step: if `N γ > 1` then `(1 + γ)^N > 2` (applied with `N = 2000000`,
`γ > 6·10⁻⁷`; see `thm3_groups`). -/
theorem thm3_bernoulli (γ : ℝ) (N : ℕ) (hγ : 0 ≤ γ) (h : 1 < N * γ) : 2 < (1 + γ) ^ N := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ γ by linarith) N
  linarith

/-- The group arithmetic of Theorem 3: `2000000 · 6·10⁻⁷ > 1`, twenty doublings of `0.002` exceed
`15 s`, and `20 · 2000000 = 40000000` steps. -/
theorem thm3_groups :
    (1 : ℚ) < 2000000 * (6 / 10 ^ 7) ∧ (15 * 3.007 : ℚ) < 2 ^ 20 * 0.002 ∧ 20 * 2000000 = 40000000 := by
  norm_num

/-! ### Integer power comparisons of the Theorem 4 table

With `m = 21` and `k = ⌊10⁶/21⌋ = 47619`, the bound `(2D(s − ½)/(s − D))(1 − b)^k` at height `10⁶` is at
most `10^{-e}`: equivalently `cst · (3²¹ − num)^k · 10^e ≤ 3^{21k}` with `cst = 2D(s−½)/(s−D)`. -/

theorem thm4_row1 : 1506 * (3 ^ 21 - 93801132) ^ 47619 * 10 ^ 183 ≤ 3 ^ (21 * 47619) := by
  decide +kernel
theorem thm4_row2 : 17344 * (3 ^ 21 - 44485524) ^ 47619 * 10 ^ 84 ≤ 10 * 3 ^ (21 * 47619) := by
  decide +kernel
theorem thm4_row3 : 18546 * (3 ^ 21 - 23640264) ^ 47619 * 10 ^ 43 ≤ 10 * 3 ^ (21 * 47619) := by
  decide +kernel
theorem thm4_row4 : 19788 * (3 ^ 21 - 9207462) ^ 47619 * 10 ^ 14 ≤ 10 * 3 ^ (21 * 47619) := by
  decide +kernel
theorem thm4_row5 : 2107 * (3 ^ 21 - 4872984) ^ 47619 * 10 ^ 6 ≤ 3 ^ (21 * 47619) := by
  decide +kernel

/-- The constants `2D(s − ½)/(s − D)` of the five rows. -/
theorem thm4_consts :
    2 * 3 * (3.01 - 1 / 2) / (3.01 - 3) = (1506 : ℚ) ∧
    2 * 3.2 * (3.21 - 1 / 2) / (3.21 - 3.2) = (17344 / 10 : ℚ) ∧
    2 * 3.3 * (3.31 - 1 / 2) / (3.31 - 3.3) = (18546 / 10 : ℚ) ∧
    2 * 3.4 * (3.41 - 1 / 2) / (3.41 - 3.4) = (19788 / 10 : ℚ) ∧
    2 * 3.5 * (3.51 - 1 / 2) / (3.51 - 3.5) = (2107 : ℚ) ∧ (10 ^ 6 / 21 : ℕ) = 47619 := by
  norm_num

end Kol.Pack
