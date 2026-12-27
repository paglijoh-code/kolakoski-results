import KolakoskiCore.SwitchRate
import KolakoskiCore.Crossing

/-!
# Exact identities on K behind Theorem A (`DekkingSingle.lean`)

Conventions:
- Cuts are counted from 0. The letter at cut `x` is `k x`, with `false = 1` and `true = 2`.
- `x_j(i) = (P^[j] i).bodd`, so `X_m(i) = phs m i`.
- `c_i = val (k i)`.
- The depth-`m` type is `keyK m i = k i :: phs m i`.
- The sign bit is `zb m i = x_m(i)`.

Contents:
1. Child letters: `child_letter`, `child_letter_second`.
2. Omission propagates to every column: `omission_key`.
3. The vertical step (8), its inverse, and the refined-bin bijection: `vert_step`, `vert_inv`,
   `bin_card`.
4. Bundle rigidity: `type_succ`, `sign_succ`, `bundle_transport`.
   The stronger claim "so is `i+1 → j+1`" is false when a return means the next occurrence of the
   type; `bundle_not_return` gives the smallest counterexample at `m = 1`.
-/

namespace Kol

open List Finset

/-! ### Item 1 -/

/-- `K_{P(l)+1} = 1 + (l mod 2)`: the first child letter of `l` is `1 + x_0(l)`. -/
theorem child_letter (l : ℕ) : k (P l) = l.bodd := k_P l

/-- The second child letter, present when `c_l = 2`, is also `1 + x_0(l)`. -/
theorem child_letter_second {l : ℕ} (h : k l = true) : k (P l + 1) = l.bodd := k_P_succ h

/-! ### Item 2 -/

/-- The sign bit `x_m(i)`. -/
def zb (m i : ℕ) : Bool := (P^[m] i).bodd

lemma phs_snoc (m x : ℕ) : phs (m + 1) x = phs m x ++ [zb m x] := by
  simp [phs, zb, List.range_succ]

-- the typed key `(2, 1^h, 0)` appears where the column reads `1^{h+1} 0`
#guard (List.range 200).all fun i => (List.range 4).all fun j => (List.range 3).all fun h =>
  !((List.range (h + 1)).all (fun t => (P^[j + t] i).bodd) && !(P^[j + h + 1] i).bodd) ||
    keyK (h + 1) (P^[j + 1] i) == true :: (replicate h true ++ [false])

/-- **Omission propagates to every column.** If `x_j(i), …, x_{j+h}(i) = 1, …, 1` and
`x_{j+h+1}(i) = 0`, then the typed key `(2, 1^h, 0)` occurs at the cut `P^{j+1}(i)`. -/
theorem omission_key (h j i : ℕ) (hone : ∀ t ≤ h, (P^[j + t] i).bodd = true)
    (hzero : (P^[j + h + 1] i).bodd = false) :
    keyK (h + 1) (P^[j + 1] i) = true :: (replicate h true ++ [false]) := by
  have it : ∀ t, P^[t] (P (P^[j] i)) = P^[j + 1 + t] i := fun t => by
    rw [← Function.iterate_succ_apply' P j i, ← Function.iterate_add_apply, Nat.add_comm]
  have h0 := hone 0 (Nat.zero_le _)
  rw [Nat.add_zero] at h0
  rw [keyK, phs_snoc, Function.iterate_succ_apply', child_letter, h0]
  congr 2
  · apply List.eq_replicate_iff.2
    refine ⟨length_phs _ _, fun b hb => ?_⟩
    simp only [phs, List.mem_map, List.mem_range] at hb
    obtain ⟨t, ht, rfl⟩ := hb
    rw [it, show j + 1 + t = j + (t + 1) by omega]
    exact hone _ (by omega)
  · rw [zb, it, show j + 1 + h = j + h + 1 by omega, hzero]

/-! ### Item 3 -/

lemma g_injective (c : Bool) : Function.Injective (g c) := fun _ _ h => (B_bijective c).1 h

lemma val_le_two (c : Bool) : val c ≤ 2 := by cases c <;> simp [val]

/-- **The vertical step (8).** For `q < c_i`, the child `j = P(i) + q` has
`X_{m−1}(j) = g_{1+x_0(i)}^q (x_1(i), …, x_{m−1}(i))`. -/
theorem vert_step (n i q : ℕ) (hq : q < val (k i)) :
    phs n (P i + q) = (g i.bodd)^[q] (phs n (P i)) := by
  rcases Nat.lt_or_ge q 1 with h | h
  · obtain rfl : q = 0 := by omega
    rfl
  · have h2 := val_le_two (k i)
    obtain rfl : q = 1 := by omega
    have hk : k i = true := by cases hc : k i <;> simp_all [val]
    rw [Function.iterate_one, ← B_phs, child_letter]
    rfl

/-- `(x_1(i), …, x_{m−1}(i)) = X_{m−1}(P i)`, so (8) in this notation. -/
lemma tail_phs (n i : ℕ) : (phs (n + 1) i).tail = phs n (P i) := by rw [phs_succ]; rfl

lemma ginv_iter_g (c : Bool) (q : ℕ) (t : List Bool) : (ginv c)^[q] ((g c)^[q] t) = t := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ginv_g, ih]

/-- **Inverse of (8).** Given the child tag `(x_0(i), c_i, q)`, the child recovers `X_m(i)`. -/
theorem vert_inv (n i q : ℕ) (hq : q < val (k i)) :
    phs (n + 1) i = i.bodd :: (ginv i.bodd)^[q] (phs n (P i + q)) := by
  rw [phs_succ, vert_step n i q hq, ginv_iter_g]

lemma parent_child {i q : ℕ} (hq : q < val (k i)) : parent 1 (P i + q) = i := by
  apply parent_eq <;> simp only [Function.iterate_one]
  · omega
  · rw [P_succ]; omega

/-- **Refined bins correspond with no counting distortion.** For `q < c`, the parents in
`[a, b)` with `c_i = c` and `X_{m}(i) = x_0 :: t` are in bijection, via `i ↦ P i + q`, with
the children in `[P a, P b)` whose tag is `(x_0, c, q)` and whose `X_{m−1}` is `g_{x_0}^q t`. -/
theorem bin_card (a b n q : ℕ) (c x0 : Bool) (t : List Bool) (hq : q < val c) :
    ((Finset.Ico a b).filter fun i => k i = c ∧ phs (n + 1) i = x0 :: t).card =
      ((Finset.Ico (P a) (P b)).filter fun j => k (parent 1 j) = c ∧ j = P (parent 1 j) + q ∧
        (parent 1 j).bodd = x0 ∧ phs n j = (g x0)^[q] t).card := by
  have hinj : Function.Injective (fun i => P i + q) := fun x y (h : P x + q = P y + q) =>
    P_strictMono_sr.injective (by omega)
  rw [← card_image_of_injective _ hinj]
  congr 1
  ext j
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨i, ⟨⟨hai, hib⟩, hc, hx⟩, rfl⟩
    have hq' : q < val (k i) := hc ▸ hq
    rw [parent_child hq']
    rw [phs_succ] at hx
    obtain ⟨h1, h2⟩ := List.cons.inj hx
    refine ⟨⟨?_, ?_⟩, hc, rfl, h1, ?_⟩
    · have := P_mono hai; omega
    · have := P_succ i; have := P_mono (show i + 1 ≤ b by omega); omega
    · rw [vert_step n i q hq', h2, h1]
  · rintro ⟨⟨h1, h2⟩, hc, hj, hx0, hphs⟩
    have hs := parent_spec 1 j
    have hl := lt_parent_succ 1 j
    simp only [Function.iterate_one] at hs hl
    generalize parent 1 j = i at *
    refine ⟨i, ⟨⟨?_, ?_⟩, hc, ?_⟩, hj.symm⟩
    · by_contra hh
      have := P_mono (show i + 1 ≤ a by omega); omega
    · by_contra hh
      have := P_mono (show b ≤ i by omega); omega
    · have hq' : q < val (k i) := hc ▸ hq
      rw [phs_succ, hx0]
      congr 1
      apply (g_injective x0).iterate q
      rw [← hphs, hj, vert_step n i q hq', hx0]

/-! ### Item 4 -/

/-- The type transition: `type_m(i+1)` from `type_m(i)` and `c_{i+1}`. -/
def stepT (y : List Bool) (c : Bool) : List Bool := c :: g (y.headD false) y.tail

/-- The sign transition: `x_m(i+1) − x_m(i)` from `type_m(i)`. -/
def sgnT (y : List Bool) : Bool := (Wf [y.headD false] y.tail).length.bodd

/-- **Bundle rigidity, types.** `type_m(i+1)` is a function of `(type_m(i), c_{i+1})`. -/
theorem type_succ (m i : ℕ) : keyK m (i + 1) = stepT (keyK m i) (k (i + 1)) := by
  simp [keyK, stepT, ← B_phs]; rfl

/-- **Bundle rigidity, signs.** `z_m(i) z_m(i+1)` depends only on `type_m(i)`. -/
theorem sign_succ (m i : ℕ) : zb m (i + 1) = (zb m i ^^ sgnT (keyK m i)) := by
  have h := B_phs (m + 1) i
  rw [phs_snoc, phs_snoc, B_eq_g, g, Bf_snoc] at h
  have := (List.append_inj' h rfl).2
  simp only [List.cons.injEq, and_true] at this
  simp [sgnT, keyK, this]

/-- **Bundle transport (corrected corollary).** If `type_m(i) = type_m(j)` and
`c_{i+1} = c_{j+1}`, then `type_m(i+1) = type_m(j+1)`, and the pair carries the same sign. -/
theorem bundle_transport {m i j : ℕ} (ht : keyK m i = keyK m j) (hc : k (i + 1) = k (j + 1)) :
    keyK m (i + 1) = keyK m (j + 1) ∧
      (zb m (i + 1) ^^ zb m (j + 1)) = (zb m i ^^ zb m j) := by
  refine ⟨by rw [type_succ, type_succ, ht, hc], ?_⟩
  rw [sign_succ, sign_succ, ht]
  cases zb m i <;> cases zb m j <;> cases sgnT (keyK m j) <;> rfl

/-- A same-type return: `j` is the next occurrence of the type of `i`. -/
def IsRet (m i j : ℕ) : Prop :=
  i < j ∧ keyK m i = keyK m j ∧ ∀ l ∈ Finset.Ioo i j, keyK m l ≠ keyK m i

instance (m i j : ℕ) : Decidable (IsRet m i j) := by unfold IsRet; infer_instance

#guard decide (IsRet 1 21 27 ∧ k 22 = k 28 ∧ ¬ IsRet 1 22 28)

/-- **The return part of the corollary is false.** `21 → 27` is a depth-1 return and
`c_22 = c_28`, but `22 → 28` is not a return: type `(1, 0)` recurs at `24`. This is the
smallest counterexample with `m ≥ 1` (search over `j < 200`). -/
theorem bundle_not_return : IsRet 1 21 27 ∧ k 22 = k 28 ∧ ¬ IsRet 1 22 28 := by decide

end Kol
