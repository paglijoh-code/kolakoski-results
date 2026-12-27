/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.Records
import KolakoskiCore.Parity
import KolakoskiCore.Crossing
import KolakoskiCore.InformationGap

/-!
# Address spectrum: the finite parts

Finite and algebraic parts of the published note `results/measures/address-spectrum/NOTE.md`.

* Lemma 2.2 (`addr_tile`, `tile_addr`): an unlabelled address (role list) determines the tile up to
  complement and the offset; complementing the origin letter flips only the last (level-0) boundary
  letter of the key (`enc_not`), and the tile word is complemented (`Wty_flipLast`).
* Theorem A(i) (`rearr_triple`): if every cell of `p` is replaced by three cells of a third of its
  mass, the decreasing step function is dilated: `f[q](x) = f[p](x/3)/3`.
* Theorem A(ii), the replacement cost (`replace_cost`, `replace_total`).
* Theorem B(a) (`rank_up`, `rank_down`): covering-rank monotonicity `R_m ≤ R_{m+1} ≤ 3 R_m` in
  feasibility form.
* Theorem B(d) (`collision_count`) and the density bound (7) (`bad_density`).
* `b ∈ [4/3, 5/3]` in finite form (`mean_letter_bounds`).
-/

open Kol List

namespace Kol.AS

/-! ### Lemma 2.2: address ⇔ tile up to complement -/

/-- Flip the last letter of a list. -/
def flipLast : List Bool → List Bool
  | [] => []
  | [a] => [!a]
  | a :: b :: l => a :: flipLast (b :: l)

lemma flipLast_cons {a : Bool} {y : List Bool} (hy : y ≠ []) : flipLast (a :: y) = a :: flipLast y := by
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil hy; rfl

lemma flipLast_snoc (y : List Bool) (t : Bool) : flipLast (y ++ [t]) = y ++ [!t] := by
  induction y with
  | nil => rfl
  | cons a y ih =>
    rw [List.cons_append, flipLast_cons (by simp), ih, List.cons_append]

/-- The tile word of the flipped key is the complement. -/
lemma Wty_flipLast : ∀ y : List Bool, Wty (flipLast y) = comp (Wty y)
  | [] => rfl
  | [c] => by simp [flipLast, Wty, W, Wf, comp]
  | c :: t :: ts => by
    obtain ⟨ts', t', h⟩ : ∃ ts' t', t :: ts = ts' ++ [t'] :=
      (List.eq_nil_or_concat' (l := t :: ts)).resolve_left (by simp)
    rw [flipLast_cons (by simp), h, flipLast_snoc, Wty, Wty, W, W, Wf_snoc, Wf_snoc, E_not]

lemma Lty_flipLast (y : List Bool) : Lty (flipLast y) = Lty y := by
  simp [Lty, Wty_flipLast, comp]

lemma Bty_flipLast : ∀ y : List Bool, Bty (flipLast y) = flipLast (Bty y)
  | [] => rfl
  | [c] => by simp [flipLast, Bty, B, Bf]
  | c :: t :: ts => by
    obtain ⟨ts', t', h⟩ : ∃ ts' t', t :: ts = ts' ++ [t'] :=
      (List.eq_nil_or_concat' (l := t :: ts)).resolve_left (by simp)
    rw [flipLast_cons (by simp), h, flipLast_snoc]
    simp only [Bty, B, Bf_snoc]
    rw [flipLast_cons (by simp), flipLast_snoc]
    simp

lemma Btyinv_flipLast (y : List Bool) : Btyinv (flipLast y) = flipLast (Btyinv y) := by
  apply Bty_injective
  rw [Bty_Btyinv, Bty_flipLast, Bty_Btyinv]

/-- Complementing the origin letter flips the last (level-0 boundary) letter of the key and keeps
the offset. -/
theorem enc_not (c : Bool) (ρ : List Role) :
    enc (!c) ρ = (flipLast (enc c ρ).1, (enc c ρ).2) := by
  induction ρ using List.reverseRecOn with
  | nil => rfl
  | append_singleton ρ a ih =>
    have hne := (valid_enc c ρ).ne_nil
    simp only [enc, upMany_snoc] at ih hne ⊢
    rw [ih]
    cases a
    · simp [up, flipLast_cons hne]
    · simp [up, flipLast_cons hne]
    · simp [up, Btyinv_flipLast, Lty_flipLast, flipLast_cons (Btyinv_ne_nil hne)]

/-- **Lemma 2.2 (address ⇒ tile).** The unlabelled address `ρ` determines the record up to
complement: with any origin letter `c'` the record is `enc c ρ` or its complement
(last key letter flipped, same offset); the tile word is then `Wty` or its complement. -/
theorem addr_tile (c c' : Bool) (ρ : List Role) :
    enc c' ρ = enc c ρ ∨ enc c' ρ = (flipLast (enc c ρ).1, (enc c ρ).2) := by
  cases c <;> cases c' <;> simp [← enc_not]

/-- **Lemma 2.2 (tile ⇒ address).** The tile up to complement and the offset determine the
unlabelled address. -/
theorem tile_addr {c c' : Bool} {ρ ρ' : List Role} (hl : ρ'.length = ρ.length)
    (ho : (enc c' ρ').2 = (enc c ρ).2)
    (hk : (enc c' ρ').1 = (enc c ρ).1 ∨ (enc c' ρ').1 = flipLast (enc c ρ).1) : ρ' = ρ := by
  have key : ∀ d, enc c' ρ' = enc d ρ → ρ' = ρ := by
    intro d h
    have h1 := dec_enc c' ρ'
    have h2 := dec_enc d ρ
    rw [hl, h] at h1
    rw [h1] at h2
    exact (Prod.mk.inj h2).2
  rcases hk with hk | hk
  · exact key c (Prod.ext hk ho)
  · exact key (!c) (by rw [enc_not]; exact Prod.ext hk ho)

/-! ### Theorem A(i): exact dilation by 3 of the decreasing rearrangement -/

/-- Decreasing sort of a probability list. -/
noncomputable def sortDesc (p : List ℝ) : List ℝ := p.mergeSort (fun a b => decide (a ≥ b))

/-- `f[p]`: the decreasing unit-step function of `p`, padded with zeros. -/
noncomputable def stepF (p : List ℝ) (x : ℝ) : ℝ := (sortDesc p).getD ⌊x⌋₊ 0

/-- A cell split into three cells of a third of its mass. -/
noncomputable def triple (a : ℝ) : List ℝ := [a / 3, a / 3, a / 3]

lemma getD_flatMap_triple (l : List ℝ) (i : ℕ) :
    (l.flatMap triple).getD i 0 = l.getD (i / 3) 0 / 3 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    match i with
    | 0 => simp [triple]
    | 1 => simp [triple]
    | 2 => simp [triple]
    | j + 3 =>
      rw [show triple a = [a / 3, a / 3, a / 3] from rfl,
        show [a / 3, a / 3, a / 3] ++ l.flatMap triple = a / 3 :: a / 3 :: a / 3 :: l.flatMap triple
          from rfl]
      simp only [List.getD_cons_succ, ih]
      rw [show (j + 3) / 3 = j / 3 + 1 by omega, List.getD_cons_succ]

lemma sortDesc_flatMap_triple (p : List ℝ) : sortDesc (p.flatMap triple) = (sortDesc p).flatMap triple := by
  have hperm : sortDesc (p.flatMap triple) ~ (sortDesc p).flatMap triple :=
    (List.mergeSort_perm _ _).trans ((List.mergeSort_perm _ _).symm.flatMap_right _)
  refine hperm.eq_of_pairwise' (r := (· ≥ ·)) (List.pairwise_mergeSort' _ _) ?_
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => by simp [triple], ?_⟩
  refine (List.pairwise_mergeSort' (· ≥ ·) p).imp fun {a b} hab => ?_
  intro x hx y hy
  simp only [triple, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx hy
  subst hx; subst hy
  linarith

/-- **Theorem A(i), dilation.** If every cell of `p` is replaced by three cells of a third of its
mass (the symmetric case: `p_{u,1} = p_{u,2} = p_u/2` and `b = 3/2`, `sym_cells`), then
`f[q] = D₃ f[p]`, i.e. `f[q](x) = f[p](x/3)/3`. -/
theorem rearr_triple (p : List ℝ) (x : ℝ) :
    stepF (p.flatMap triple) x = stepF p (x / 3) / 3 := by
  rw [stepF, stepF, sortDesc_flatMap_triple, getD_flatMap_triple, Nat.floor_div_ofNat]

/-- Proposition 2.1 in the symmetric case: the cells `p_{u,1}/b` (one) and `p_{u,2}/b` (two) are
three cells of mass `p_u/3` each. -/
theorem sym_cells (pu : ℝ) : (pu / 2) / (3 / 2) = pu / 3 := by ring

/-! ### Theorem A(ii): the replacement cost -/

/-- Replacing the rectangle (height `pπ/b`, width `a`) by (height `p/b`, width `aπ`) preserves the
integral, and with a common left endpoint the `L¹` cost `(h₂−h₁)w₂ + h₁(w₁−w₂)` is
`2a·p·π(1−π)/b`. -/
theorem replace_cost (a p π b : ℝ) (hb : b ≠ 0) :
    (p * π / b) * a = (p / b) * (a * π) ∧
    (p / b - p * π / b) * (a * π) + (p * π / b) * (a - a * π) = 2 * a * p * π * (1 - π) / b := by
  exact ⟨by field_simp, by field_simp; ring⟩

/-- Summing over `a ∈ {1, 2}` with `π₁ + π₂ = 1`: the cost is `6p·π₁π₂/b ≤ 6p·min(π₁,π₂)/b`. -/
theorem replace_total (p π₁ π₂ b : ℝ) (hp : 0 ≤ p) (hb : 0 < b) (h1 : 0 ≤ π₁) (h2 : 0 ≤ π₂)
    (hs : π₁ + π₂ = 1) :
    2 * 1 * p * π₁ * (1 - π₁) / b + 2 * 2 * p * π₂ * (1 - π₂) / b = 6 * p * π₁ * π₂ / b ∧
    6 * p * π₁ * π₂ / b ≤ 6 * p * min π₁ π₂ / b := by
  have e1 : 1 - π₁ = π₂ := by linarith
  have e2 : 1 - π₂ = π₁ := by linarith
  refine ⟨by rw [e1, e2]; ring, ?_⟩
  apply div_le_div_of_nonneg_right _ hb.le
  rcases le_total π₁ π₂ with h | h
  · rw [min_eq_left h]; nlinarith [mul_nonneg hp h1]
  · rw [min_eq_right h]; nlinarith [mul_nonneg hp h2]

/-! ### Theorem B(a): covering-rank monotonicity -/

section Rank

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
  (par : β → α) (p : α → ℝ) (q : β → ℝ)

/-- `p` is the push-forward of `q` along `par` (forgetting the last address digit). -/
def IsProj : Prop := ∀ v, p v = ∑ c ∈ Finset.univ.filter (fun c => par c = v), q c

/-- Mass at least `u` can be covered by a fractional selection of width at most `x`. -/
def Coverable (p : α → ℝ) (x u : ℝ) : Prop :=
  ∃ φ : α → ℝ, (∀ v, 0 ≤ φ v ∧ φ v ≤ 1) ∧ ∑ v, φ v ≤ x ∧ u ≤ ∑ v, φ v * p v

variable {par p q}

/-- Children inherit the parent's weight: width at most `3x` when every cylinder has at most three
children, same mass. Hence `R_{m+1} ≤ 3 R_m`. -/
theorem rank_up (hp : IsProj par p q) (h3 : ∀ v, (Finset.univ.filter fun c => par c = v).card ≤ 3)
    {x u : ℝ} (h : Coverable p x u) : Coverable q (3 * x) u := by
  obtain ⟨φ, hφ, hw, hm⟩ := h
  refine ⟨fun c => φ (par c), fun c => hφ (par c), ?_, ?_⟩
  · rw [← Finset.sum_fiberwise Finset.univ par (fun c => φ (par c))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 3))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.1 hc).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    have := (hφ v).1
    have h3' : ((Finset.univ.filter fun c => par c = v).card : ℝ) ≤ 3 := by exact_mod_cast h3 v
    nlinarith
  · rw [← Finset.sum_fiberwise Finset.univ par (fun c => φ (par c) * q c)]
    refine hm.trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    rw [hp v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]

/-- A parent takes the maximum weight of its children: width and mass do not get worse.
Hence `R_m ≤ R_{m+1}`. -/
theorem rank_down (hp : IsProj par p q) (hq : ∀ c, 0 ≤ q c) {x u : ℝ} (h : Coverable q x u) :
    Coverable p x u := by
  obtain ⟨ψ, hψ, hw, hm⟩ := h
  let F : α → Finset β := fun v => Finset.univ.filter fun c => par c = v
  let φ : α → ℝ := fun v => (F v).fold max 0 ψ
  have hle : ∀ c, ψ c ≤ φ (par c) := fun c =>
    (Finset.le_fold_max _).2 (Or.inr ⟨c, by simp [F], le_rfl⟩)
  have hsum : ∀ v, φ v ≤ ∑ c ∈ F v, ψ c := fun v =>
    (Finset.fold_max_le _).2 ⟨Finset.sum_nonneg fun c _ => (hψ c).1,
      fun c hc => Finset.single_le_sum (fun c _ => (hψ c).1) hc⟩
  refine ⟨φ, fun v => ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl),
    (Finset.fold_max_le _).2 ⟨zero_le_one, fun c _ => (hψ c).2⟩⟩, ?_, ?_⟩
  · calc ∑ v, φ v ≤ ∑ v, ∑ c ∈ F v, ψ c := Finset.sum_le_sum fun v _ => hsum v
      _ = ∑ c, ψ c := Finset.sum_fiberwise Finset.univ par ψ
      _ ≤ x := hw
  · refine hm.trans ?_
    rw [← Finset.sum_fiberwise Finset.univ par (fun c => ψ c * q c)]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hp v, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have : par c = v := (Finset.mem_filter.1 hc).2
    rw [← this]
    exact mul_le_mul_of_nonneg_right (hle c) (hq c)

/-- The covering rank `R(u) = inf {x ≥ 0 : mass u coverable with width x}`. -/
noncomputable def rank (p : α → ℝ) (u : ℝ) : ℝ := sInf {x | 0 ≤ x ∧ Coverable p x u}

/-- **Theorem B(a).** `R_m(u) ≤ R_{m+1}(u) ≤ 3 R_m(u)` (when the mass `u` is coverable at all). -/
theorem rank_mono (hp : IsProj par p q) (hq : ∀ c, 0 ≤ q c)
    (h3 : ∀ v, (Finset.univ.filter fun c => par c = v).card ≤ 3) {u : ℝ}
    (hne : ∃ x, 0 ≤ x ∧ Coverable q x u) : rank p u ≤ rank q u ∧ rank q u ≤ 3 * rank p u := by
  have hneP : ∃ x, 0 ≤ x ∧ Coverable p x u := by
    obtain ⟨x, hx, h⟩ := hne; exact ⟨x, hx, rank_down hp hq h⟩
  have hbP : BddBelow {x | 0 ≤ x ∧ Coverable p x u} := ⟨0, fun y hy => hy.1⟩
  have hbQ : BddBelow {x | 0 ≤ x ∧ Coverable q x u} := ⟨0, fun y hy => hy.1⟩
  constructor
  · exact csInf_le_csInf hbP hne fun x hx => ⟨hx.1, rank_down hp hq hx.2⟩
  · have : rank q u / 3 ≤ rank p u := by
      refine le_csInf hneP fun x hx => ?_
      have := csInf_le hbQ
        (show 3 * x ∈ {x | 0 ≤ x ∧ Coverable q x u} from
          ⟨by linarith [hx.1], rank_up hp h3 hx.2⟩)
      unfold rank; linarith
    linarith

end Rank

/-! ### Theorem B(d) and (7) -/

/-- **Theorem B(d), Cauchy–Schwarz step.** A set `S` of words carrying mass at least `c' ≥ 0`, with
`Σ_S ν² ≤ κ` and `κ > 0`, has at least `c'²/κ` elements (with `κ = c·n^{−s}`: `N ≥ c'² nˢ / c`). -/
theorem collision_count {ι : Type*} (S : Finset ι) (ν : ι → ℝ) {c' κ : ℝ} (hc' : 0 ≤ c')
    (hκ : 0 < κ) (hm : c' ≤ ∑ w ∈ S, ν w) (hcol : ∑ w ∈ S, ν w ^ 2 ≤ κ) :
    c' ^ 2 / κ ≤ S.card := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := S) (f := ν)
  rw [div_le_iff₀ hκ]
  calc c' ^ 2 ≤ (∑ w ∈ S, ν w) ^ 2 := pow_le_pow_left₀ hc' hm 2
    _ ≤ S.card * ∑ w ∈ S, ν w ^ 2 := h1
    _ ≤ S.card * κ := mul_le_mul_of_nonneg_left hcol (by positivity)

/-- **(7), averaging step.** If a fraction `δ ∈ [0,1]` of the `h`-increments is bad (capped by
`B = h log 3`) and the rest are good (capped by `A = h log b + C`), with `A < B`, and the average
increment is at least `G = h·s log g`, then `δ ≥ (G − A)/(B − A)`. -/
theorem bad_density {δ A B G : ℝ} (hAB : A < B) (h : G ≤ (1 - δ) * A + δ * B) :
    (G - A) / (B - A) ≤ δ := by
  rw [div_le_iff₀ (by linarith)]; linarith

/-- Dividing by `h`: `(G − A)/(B − A) = (s log g − log b − C/h)/(log 3 − log b − C/h)`. -/
theorem bad_density_ratio (h s lg lb l3 C : ℝ) (hh : h ≠ 0) :
    (h * (s * lg) - (h * lb + C)) / (h * l3 - (h * lb + C)) =
      (s * lg - lb - C / h) / (l3 - lb - C / h) := by
  rw [show h * (s * lg) - (h * lb + C) = h * (s * lg - lb - C / h) by field_simp; ring,
    show h * l3 - (h * lb + C) = h * (l3 - lb - C / h) by field_simp; ring, mul_div_mul_left _ _ hh]

/-! ### `b ∈ [4/3, 5/3]` (finite form) -/

/-- In a word with all runs of length `≤ 2`, the letter sum `Σ A` satisfies
`4|w| − 2 ≤ 3 Σ A ≤ 5|w| + 2`: the mean letter `b` lies in `[4/3, 5/3]` up to `O(1/|w|)`. -/
theorem mean_letter_bounds (w : List Bool) (h : Kol.IG.NoTriple w) :
    4 * w.length ≤ 3 * valsum w + 2 ∧ 3 * valsum w ≤ 5 * w.length + 2 := by
  have h1 := Kol.IG.count_ge true w h
  have h2 := Kol.IG.count_ge false w h
  have h3 := List.count_true_add_count_false w
  rw [valsum_eq]
  omega

end Kol.AS
