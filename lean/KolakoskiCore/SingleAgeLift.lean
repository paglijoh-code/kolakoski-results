import KolakoskiCore.SingleAge

/-!
# The exact role-marked lift

This formalises the unit-source signed block walk of `TargetsWalk.lean` on a source interval
`[lo, hi)`. It is defined by:
- a type function `τ` and a sign bit `z`;
- a block labelling `blk`, which can be any partition, consecutive or not;
- a cut weight `w`.

From a cut `x`, each direction has weight ½. The walk goes to the next (or previous) cut of the
same type inside the interval, with sign `z x · z y`. If there is no such cut, it holds
positively. `flux A B` is the weighted signed mass from block `A` to block `B`, and `mass A` is
the weight of `A`. The signed transition matrix is their ratio `T A B = flux A B / mass A`.

**Downstairs.** The interval is `[lo, hi)`, with:
- the ordinary typed index-`(m+1)` key `keyK (m+1)`;
- sign `zb (m+1)` (the last sign);
- unit weights.

**Upstairs.** The interval is the children `[P lo, P hi)`, with:
- the typed index-`m` key marked by run role, `tyU m j = (keyK m j, c_parent, offset)`;
- sign `zb m`;
- blocks lifted through the parent;
- child weight `1 / c_parent`.

`exact_lift` shows that flux and mass agree entrywise. So `T` agrees, and so do all its powers
(`lift_pow`). A `#guard` shows that dropping the role mark breaks the identity.
-/

namespace Kol

open Finset

/-! ### The walk -/

/-- The first (`up`) or last visit in `S`, through `f`, or `hold` when there is none. -/
def visitVal (S : Finset ℕ) (up : Bool) (f : ℕ → ℚ) (hold : ℚ) : ℚ :=
  if h : S.Nonempty then f (if up then S.min' h else S.max' h) else hold

def fwdS {α : Type} [DecidableEq α] (hi : ℕ) (τ : ℕ → α) (x : ℕ) : Finset ℕ :=
  (Ioo x hi).filter fun y => τ y = τ x

def bwdS {α : Type} [DecidableEq α] (lo : ℕ) (τ : ℕ → α) (x : ℕ) : Finset ℕ :=
  (Ico lo x).filter fun y => τ y = τ x

def edgeV (z : ℕ → Bool) (blk : ℕ → ℕ) (x B y : ℕ) : ℚ :=
  if blk y = B then (if z x = z y then 1 else -1) else 0

def holdV (blk : ℕ → ℕ) (x B : ℕ) : ℚ := if blk x = B then 1 else 0

/-- One step from cut `x` into block `B`: half forward, half backward. -/
def stepC {α : Type} [DecidableEq α] (lo hi : ℕ) (τ : ℕ → α) (z : ℕ → Bool) (blk : ℕ → ℕ)
    (x B : ℕ) : ℚ :=
  (visitVal (fwdS hi τ x) true (edgeV z blk x B) (holdV blk x B)
    + visitVal (bwdS lo τ x) false (edgeV z blk x B) (holdV blk x B)) / 2

/-- Weighted signed flux from block `A` to block `B`. -/
def flux {α : Type} [DecidableEq α] (lo hi : ℕ) (τ : ℕ → α) (z : ℕ → Bool) (blk : ℕ → ℕ)
    (w : ℕ → ℚ) (A B : ℕ) : ℚ :=
  ∑ x ∈ Ico lo hi, w x * (if blk x = A then stepC lo hi τ z blk x B else 0)

/-- Weight of block `A`. -/
def mass (lo hi : ℕ) (blk : ℕ → ℕ) (w : ℕ → ℚ) (A : ℕ) : ℚ :=
  ∑ x ∈ Ico lo hi, w x * (if blk x = A then 1 else 0)

/-- The signed transition matrix. -/
def Tw {α : Type} [DecidableEq α] (lo hi : ℕ) (τ : ℕ → α) (z : ℕ → Bool) (blk : ℕ → ℕ)
    (w : ℕ → ℚ) (A B : ℕ) : ℚ :=
  flux lo hi τ z blk w A B / mass lo hi blk w A

/-! ### Upstairs data -/

/-- The parent of a child cut. -/
def par (j : ℕ) : ℕ := parent 1 j

/-- The typed index-`m` key marked by run role: `(key, c_parent, offset)`. -/
def tyU (m j : ℕ) : List Bool × ℕ × ℕ := (keyK m j, val (k (par j)), j - P (par j))

/-- Child weight `1 / c_parent`. -/
def wU (j : ℕ) : ℚ := 1 / (val (k (par j)) : ℚ)

/-- The unit-weight downstairs walk, and the two upstairs walks (marked and unmarked). -/
def fluxD (m lo hi : ℕ) (blk : ℕ → ℕ) (A B : ℕ) : ℚ :=
  flux lo hi (keyK (m + 1)) (zb (m + 1)) blk (fun _ => 1) A B
def fluxU (m lo hi : ℕ) (blk : ℕ → ℕ) (A B : ℕ) : ℚ :=
  flux (P lo) (P hi) (tyU m) (zb m) (blk ∘ par) wU A B
def fluxU0 (m lo hi : ℕ) (blk : ℕ → ℕ) (A B : ℕ) : ℚ :=
  flux (P lo) (P hi) (keyK m) (zb m) (blk ∘ par) wU A B

/-! ### Executable checks (before the proofs) -/

/-- All block pairs agree on the rows `I_r`, using the block labelling `blk`. -/
def liftAgrees (m r : ℕ) (blk : ℕ → ℕ) (f : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ → ℚ) : Bool :=
  let lo := u r
  let hi := u (r + 1)
  let bs := ((List.range' lo (hi - lo)).map blk).dedup
  (bs.all fun A => bs.all fun B => f m lo hi blk A B == fluxD m lo hi blk A B) &&
    (bs.all fun A => mass (P lo) (P hi) (blk ∘ par) wU A == mass lo hi blk (fun _ => 1) A)

-- the role-marked lift is exact, on rows 3–6, depths 1–3, three partitions
#guard (List.range' 3 4).all fun r => (List.range' 1 3).all fun m =>
  liftAgrees m r (· / 2) fluxU && liftAgrees m r (· / 3) fluxU &&
    liftAgrees m r (fun i => i * 7 % 3) fluxU

-- control: dropping the role mark breaks it
#guard !(liftAgrees 1 5 (· / 2) fluxU0)
#guard !(liftAgrees 2 6 (· / 3) fluxU0)

/-! ### Children -/

lemma child_letter_q {l q : ℕ} (hq : q < val (k l)) : k (P l + q) = l.bodd := by
  rcases Nat.lt_or_ge q 1 with h | h
  · obtain rfl : q = 0 := by omega
    exact child_letter l
  · have := val_le_two (k l)
    obtain rfl : q = 1 := by omega
    exact child_letter_second (by cases hc : k l <;> simp_all [val])

lemma par_child {l q : ℕ} (hq : q < val (k l)) : par (P l + q) = l := parent_child hq

lemma child_decomp (y : ℕ) : ∃ l q, q < val (k l) ∧ y = P l + q := by
  have hs := parent_spec 1 y
  have hl := lt_parent_succ 1 y
  simp only [Function.iterate_one, P_succ] at hs hl
  exact ⟨parent 1 y, y - P (parent 1 y), by omega, by omega⟩

lemma val_inj {a b : Bool} (h : val a = val b) : a = b := by
  cases a <;> cases b <;> simp_all [val]

lemma keyK_child (m : ℕ) {l q : ℕ} (hq : q < val (k l)) :
    keyK m (P l + q) = l.bodd :: (g l.bodd)^[q] (phs m (P l)) := by
  rw [keyK, child_letter_q hq, vert_step m l q hq]

lemma tyU_child (m : ℕ) {l q : ℕ} (hq : q < val (k l)) :
    tyU m (P l + q) = (l.bodd :: (g l.bodd)^[q] (phs m (P l)), val (k l), q) := by
  rw [tyU, par_child hq, keyK_child m hq]
  simp

lemma keyK_succ_eq (m l : ℕ) : keyK (m + 1) l = k l :: l.bodd :: phs m (P l) := by
  rw [keyK, phs_succ]

lemma tyU_eq_iff (m : ℕ) {i l q q' : ℕ} (hq : q < val (k i)) (hq' : q' < val (k l)) :
    tyU m (P l + q') = tyU m (P i + q) ↔ q' = q ∧ keyK (m + 1) l = keyK (m + 1) i := by
  rw [tyU_child m hq, tyU_child m hq', keyK_succ_eq, keyK_succ_eq]
  simp only [Prod.mk.injEq, List.cons.injEq]
  constructor
  · rintro ⟨⟨hb, ht⟩, hc, rfl⟩
    rw [hb] at ht
    exact ⟨rfl, val_inj hc, hb, (g_injective _).iterate _ ht⟩
  · rintro ⟨rfl, hc, hb, ht⟩
    exact ⟨⟨hb, by rw [hb, ht]⟩, by rw [hc], rfl⟩

lemma val_lt_of_key {m i l q : ℕ} (hq : q < val (k i)) (h : keyK (m + 1) l = keyK (m + 1) i) :
    q < val (k l) := by
  rw [keyK_succ_eq, keyK_succ_eq] at h
  rw [(List.cons.inj h).1]; exact hq

lemma fwd_image (m hi : ℕ) {i q : ℕ} (hq : q < val (k i)) :
    fwdS (P hi) (tyU m) (P i + q) = (fwdS hi (keyK (m + 1)) i).image (fun l => P l + q) := by
  ext y
  simp only [fwdS, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ht⟩
    obtain ⟨l, q', hq', rfl⟩ := child_decomp y
    obtain ⟨rfl, hk⟩ := (tyU_eq_iff m hq hq').1 ht
    refine ⟨l, ⟨⟨?_, ?_⟩, hk⟩, rfl⟩
    · exact P_strictMono_sr.lt_iff_lt.1 (by omega)
    · exact P_strictMono_sr.lt_iff_lt.1 (by omega)
  · rintro ⟨l, ⟨⟨h1, h2⟩, hk⟩, rfl⟩
    have hq' := val_lt_of_key hq hk
    refine ⟨⟨?_, ?_⟩, (tyU_eq_iff m hq hq').2 ⟨rfl, hk⟩⟩
    · have := P_strictMono_sr h1; omega
    · have := P_succ l; have := P_mono (show l + 1 ≤ hi by omega); omega

lemma bwd_image (m lo : ℕ) {i q : ℕ} (hq : q < val (k i)) :
    bwdS (P lo) (tyU m) (P i + q) = (bwdS lo (keyK (m + 1)) i).image (fun l => P l + q) := by
  ext y
  simp only [bwdS, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ht⟩
    obtain ⟨l, q', hq', rfl⟩ := child_decomp y
    obtain ⟨rfl, hk⟩ := (tyU_eq_iff m hq hq').1 ht
    refine ⟨l, ⟨⟨?_, ?_⟩, hk⟩, rfl⟩
    · by_contra hh
      have := P_succ l; have := P_mono (show l + 1 ≤ lo by omega); omega
    · exact P_strictMono_sr.lt_iff_lt.1 (by omega)
  · rintro ⟨l, ⟨⟨h1, h2⟩, hk⟩, rfl⟩
    have hq' := val_lt_of_key hq hk
    refine ⟨⟨?_, ?_⟩, (tyU_eq_iff m hq hq').2 ⟨rfl, hk⟩⟩
    · have := P_mono h1; omega
    · have := P_strictMono_sr h2; omega

/-! ### Signs: the second-child correction depends only on the key at `P l` -/

lemma zb_child (m : ℕ) {l q : ℕ} (hq : q < val (k l)) :
    zb m (P l + q) = (zb (m + 1) l ^^ (decide (q = 1) && sgnT (keyK m (P l)))) := by
  have h0 : zb m (P l) = zb (m + 1) l := by
    simp [zb, Function.iterate_succ_apply]
  rcases Nat.lt_or_ge q 1 with h | h
  · obtain rfl : q = 0 := by omega
    simp [h0]
  · have := val_le_two (k l)
    obtain rfl : q = 1 := by omega
    rw [sign_succ, h0]; simp

lemma keyK_P_eq {m i l : ℕ} (h : keyK (m + 1) l = keyK (m + 1) i) :
    keyK m (P l) = keyK m (P i) := by
  rw [keyK_succ_eq, keyK_succ_eq] at h
  obtain ⟨-, hb, ht⟩ : k l = k i ∧ l.bodd = i.bodd ∧ phs m (P l) = phs m (P i) := by
    simp only [List.cons.injEq] at h; exact h
  rw [keyK, keyK, child_letter, child_letter, hb, ht]

/-! ### One step, then the sums -/

lemma visitVal_image (S : Finset ℕ) (up : Bool) (f : ℕ → ℚ) (hold : ℚ) {g : ℕ → ℕ}
    (hg : Monotone g) : visitVal (S.image g) up f hold = visitVal S up (f ∘ g) hold := by
  unfold visitVal
  by_cases h : S.Nonempty
  · have h' := h.image g
    simp only [h, h', ↓reduceDIte]
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte, Function.comp]; rw [max'_image hg]
    · simp only [↓reduceIte, Function.comp]; rw [min'_image hg]
  · have h' : ¬ (S.image g).Nonempty := by simpa using h
    simp only [h, h', ↓reduceDIte]

lemma visitVal_congr (S : Finset ℕ) (up : Bool) {f f' : ℕ → ℚ} (hold : ℚ)
    (h : ∀ y ∈ S, f y = f' y) : visitVal S up f hold = visitVal S up f' hold := by
  unfold visitVal
  split_ifs with hS hu
  · exact h _ (min'_mem _ _)
  · exact h _ (max'_mem _ _)
  · rfl

lemma P_add_mono (q : ℕ) : Monotone (fun l => P l + q) := fun _ _ h => by
  have := P_mono h; simp only; omega

/-- **One step lifts exactly**: from a child at offset `q`, the marked upstairs step equals
the downstairs step from its parent. -/
theorem stepC_child (m lo hi B : ℕ) (blk : ℕ → ℕ) {i q : ℕ} (hq : q < val (k i)) :
    stepC (P lo) (P hi) (tyU m) (zb m) (blk ∘ par) (P i + q) B =
      stepC lo hi (keyK (m + 1)) (zb (m + 1)) blk i B := by
  have key : ∀ l, keyK (m + 1) l = keyK (m + 1) i →
      (edgeV (zb m) (blk ∘ par) (P i + q) B ∘ fun l => P l + q) l =
        edgeV (zb (m + 1)) blk i B l := by
    intro l hl
    have hq' := val_lt_of_key hq hl
    simp only [Function.comp, edgeV, par_child hq', zb_child m hq, zb_child m hq',
      keyK_P_eq hl]
    cases zb (m + 1) i <;> cases zb (m + 1) l <;> cases (decide (q = 1) && sgnT (keyK m (P i)))
      <;> rfl
  have hold : holdV (blk ∘ par) (P i + q) B = holdV blk i B := by
    simp [holdV, par_child hq]
  unfold stepC
  rw [fwd_image m hi hq, bwd_image m lo hq, visitVal_image _ _ _ _ (P_add_mono q),
    visitVal_image _ _ _ _ (P_add_mono q), hold]
  congr 2
  · exact visitVal_congr _ _ _ fun y hy => key y (by unfold fwdS at hy; exact (mem_filter.1 hy).2)
  · exact visitVal_congr _ _ _ fun y hy => key y (by unfold bwdS at hy; exact (mem_filter.1 hy).2)

/-- Reindexing children: a weight `1/c_i` on each child of `i` restores one unit per parent. -/
lemma sum_children_wU {lo hi : ℕ} (hlh : lo ≤ hi) (F G : ℕ → ℚ)
    (hFG : ∀ i q, q < val (k i) → F (P i + q) = G i) :
    ∑ j ∈ Ico (P lo) (P hi), wU j * F j = ∑ i ∈ Ico lo hi, G i := by
  induction hi, hlh using Nat.le_induction with
  | base => simp
  | succ hi hlh ih =>
    rw [Finset.sum_Ico_succ_top hlh, ← ih, ← Finset.sum_Ico_consecutive _ (P_mono hlh)
      (P_mono (Nat.le_succ hi))]
    congr 1
    rw [P_succ, Finset.sum_Ico_eq_sum_range, show P hi + val (k hi) - P hi = val (k hi) by omega]
    have : ∀ q ∈ Finset.range (val (k hi)), wU (P hi + q) * F (P hi + q) =
        1 / (val (k hi) : ℚ) * G hi := fun q hq => by
      rw [Finset.mem_range] at hq
      rw [wU, par_child hq, hFG hi q hq]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (val (k hi) : ℚ) ≠ 0 := by cases k hi <;> simp [val]
    field_simp

/-- **The exact lift.** For every block labelling, the role-marked
upstairs walk on the children `[P lo, P hi)` with child weights `1/c` has the same signed
flux and the same block masses as the unit-weight typed index-`(m+1)` walk downstairs. -/
theorem exact_lift (m : ℕ) {lo hi : ℕ} (hlh : lo ≤ hi) (blk : ℕ → ℕ) (A B : ℕ) :
    fluxU m lo hi blk A B = fluxD m lo hi blk A B ∧
      mass (P lo) (P hi) (blk ∘ par) wU A = mass lo hi blk (fun _ => 1) A := by
  constructor
  · unfold fluxU fluxD flux
    rw [sum_children_wU hlh _ (fun i => 1 * (if blk i = A then
      stepC lo hi (keyK (m + 1)) (zb (m + 1)) blk i B else 0))]
    intro i q hq
    simp only [Function.comp, par_child hq, stepC_child m lo hi B blk hq, one_mul]
  · unfold mass
    rw [sum_children_wU hlh _ (fun i => 1 * (if blk i = A then 1 else 0))]
    intro i q hq
    simp only [Function.comp, par_child hq, one_mul]

/-- So the signed transition matrices agree entrywise, and with them every power. -/
theorem lift_pow (m : ℕ) {lo hi : ℕ} (hlh : lo ≤ hi) (blk : ℕ → ℕ) (nb : ℕ) (lab : Fin nb → ℕ)
    (n : ℕ) :
    (Matrix.of fun A B : Fin nb => Tw (P lo) (P hi) (tyU m) (zb m) (blk ∘ par) wU (lab A) (lab B))
        ^ n =
      (Matrix.of fun A B : Fin nb =>
        Tw lo hi (keyK (m + 1)) (zb (m + 1)) blk (fun _ => 1) (lab A) (lab B)) ^ n := by
  congr 2
  funext A B
  have h := exact_lift m hlh blk (lab A) (lab B)
  unfold fluxU fluxD at h
  rw [Tw, Tw, h.1, h.2]

end Kol
