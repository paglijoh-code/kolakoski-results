import KolakoskiCore.AnchorBook
import KolakoskiCore.DensityBound

/-!
# The anchor equivalence, forward direction

Public note `results/measures/keane-criteria`, Lemma B.1. Only the forward direction is proved
here.

**Statement formalised.** If the typed key `(2,1^h,0)` occurs in `K` for unbounded `h`, then every
finite smooth word is a factor of `K` (Dekking's conjecture `L(K) = C∞`).

**Conventions.**
* Cuts from 0, `k x = K_{x+1}`, `true` = letter 2 (`Kseq.lean`).
* "Smooth" is `Kol.DB.Smooth` (density-bound Lemma 1): no iterated derivative `D` (run lengths with
  a length-1 run deleted at each end) has a run of length `≥ 3`.
* "`(2,1^h,0)` occurs" is `keyK (h+1) i = anchorKey h` for some cut `i` (AnchorBook.lean).
* `DekkingB` is stated locally (the same statement is `Tgt.Dekking`, see `TargetsBridge.lean`):
  every smooth word `w` occurs as `seg a (a + |w|)`. The reverse inclusion is `smooth_seg`.

**Proof (as in the note, made explicit).**
1. `shift`: the anchor copy of `K[1,u_h)` sits at an even start `≥ 2` (`anchor_word`), while the
   copy at cut 1 has odd start; so every tail word `K[a,b)`, `a ≥ 1`, recurs at a start `≥ 2` of
   the opposite parity.
2. `occ_E`: the child segment of an occurrence at start `s` is the expansion with phase `s mod 2`
   (`E_seg`); with both parities available, both alternating expansions of a tail word are tail
   words.
3. `smooth_infix_E`: every nonempty smooth `w` is a factor of `E γ (x :: D(w) ++ [y])` for a phase
   `γ` depending only on `w` and *any* letters `x, y`; and `|D(w)| < |w|`.
4. Strong induction on `|w|`: `D(w)` is a tail word, it recurs at a start `s ≥ 2`, so the
   bordered word `K[s-1, s+|D w|+1)` is a tail word, its expansion with phase `γ` is a tail word,
   and `w` is a factor of it.

No measure theory; no `sorry`, no `native_decide`.
-/

namespace Kol.Dek

open Kol List Kol.DB

/-! ### Statements -/

/-- **Dekking's conjecture** (local form): every finite smooth word is a factor of `K`. -/
def DekkingB : Prop := ∀ w : List Bool, Smooth w → ∃ a, seg a (a + w.length) = w

/-- The typed key `(2,1^h,0)` occurs for unbounded `h` (the anchor). -/
def AnchorUnbounded : Prop := ∀ H, ∃ h, H ≤ h ∧ ∃ i, keyK (h + 1) i = anchorKey h

/-- `w` occurs in the tail of `K`, i.e. at a start `≥ 1`. -/
def TailOcc (w : List Bool) : Prop := ∃ a, 1 ≤ a ∧ seg a (a + w.length) = w

/-! ### Segment bookkeeping -/

lemma seg_sub {S x y T : ℕ} (hxy : x ≤ y) (hT : S + y ≤ T) :
    seg (S + x) (S + y) = ((seg S T).drop x).take (y - x) := by
  simp only [seg]
  rw [pre_take hT, List.drop_take, List.drop_drop]
  congr 1
  omega

lemma occ_infix {a : ℕ} {u w : List Bool} (hu : seg a (a + u.length) = u) (h : w <:+: u) :
    ∃ b, a ≤ b ∧ seg b (b + w.length) = w := by
  obtain ⟨p, q, rfl⟩ := h
  refine ⟨a + p.length, by omega, ?_⟩
  have := seg_sub (S := a) (x := p.length) (y := p.length + w.length)
    (T := a + (p ++ w ++ q).length) (by omega) (by simp only [length_append]; omega)
  rw [show a + p.length + w.length = a + (p.length + w.length) by omega, this, hu]
  simp [List.append_assoc]

lemma u_ge (r : ℕ) : r + 2 ≤ u r := by
  induction r with
  | zero => simp [u_zero]
  | succ r ih => have := u_lt_succ r; omega

/-! ### Step 1: every tail word recurs at the opposite parity, at a start `≥ 2` -/

-- executable check: tail words K[a,b), 1 ≤ a ≤ b ≤ 20, recur at a start `2 ≤ s < 3000` of the
-- opposite parity
#guard (List.range 20).all fun a => (List.range 21).all fun b =>
  a == 0 || b < a || (List.range 3000).any fun s =>
    2 ≤ s && s.bodd == !a.bodd && seg s (s + (b - a)) == seg a b

theorem shift (hA : AnchorUnbounded) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ s, 2 ≤ s ∧ s.bodd = !a.bodd ∧ seg s (s + (b - a)) = seg a b := by
  obtain ⟨h, hh, i, hk⟩ := hA b
  obtain ⟨hw, hev, h2, -, hl, -⟩ := anchor_word h i hk
  set S := P^[h] i
  set T := P^[h] (i + 1)
  have hST : T - S = u h - 1 := by
    have := congrArg List.length hw; rwa [length_seg, hl] at this
  have hle : S ≤ T := (Monotone.iterate P_mono h) (Nat.le_succ i)
  have hub := u_ge h
  refine ⟨S + (a - 1), by omega, ?_, ?_⟩
  · rw [Nat.bodd_add, hev, Bool.false_xor]
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    simp [Nat.bodd_succ]
  · have e1 := seg_sub (S := S) (x := a - 1) (y := b - 1) (T := T) (by omega) (by omega)
    have e2 := seg_sub (S := 1) (x := a - 1) (y := b - 1) (T := u h) (by omega) (by omega)
    rw [show S + (a - 1) + (b - a) = S + (b - 1) by omega, e1, hw, ← e2]
    congr 1 <;> omega

/-! ### Step 2: both alternating expansions of a tail word are tail words -/

theorem occ_E (hA : AnchorUnbounded) {v : List Bool} (hv : TailOcc v) (γ : Bool) :
    TailOcc (E γ v) := by
  obtain ⟨a, ha, hseg⟩ := hv
  obtain ⟨s, hs2, hsp, hss⟩ := shift hA (b := a + v.length) ha (by omega)
  rw [show a + v.length - a = v.length by omega, hseg] at hss
  -- pick the occurrence whose start has parity `γ`
  obtain ⟨t, ht1, htp, hts⟩ : ∃ t, 1 ≤ t ∧ t.bodd = γ ∧ seg t (t + v.length) = v := by
    by_cases hγ : a.bodd = γ
    · exact ⟨a, ha, hγ, hseg⟩
    · refine ⟨s, by omega, ?_, hss⟩
      rw [hsp]; cases γ <;> cases h : a.bodd <;> simp_all
  have hE := E_seg (Nat.le_add_right t v.length)
  rw [hts, htp] at hE
  refine ⟨P t, le_trans ht1 (le_P t), ?_⟩
  have hlen : (E γ v).length = P (t + v.length) - P t := by rw [hE, length_seg]
  have hmono : P t ≤ P (t + v.length) := P_mono (Nat.le_add_right _ _)
  rw [hlen, show P t + (P (t + v.length) - P t) = P (t + v.length) by omega, hE]

/-! ### Step 3: reconstruction of a word from its runs -/

/-- Rebuild a word from run lengths and the colour of the first run. -/
def unrl : Bool → List ℕ → List Bool
  | _, [] => []
  | c, n :: r => replicate n c ++ unrl (!c) r

lemma unrl_append (c : Bool) (r₁ r₂ : List ℕ) :
    unrl c (r₁ ++ r₂) = unrl c r₁ ++ unrl (c ^^ r₁.length.bodd) r₂ := by
  induction r₁ generalizing c with
  | nil => simp [unrl]
  | cons n r ih =>
    simp only [cons_append, unrl, ih, append_assoc, length_cons, Nat.bodd_succ]
    cases c <;> simp

lemma E_unrl (c : Bool) (v : List Bool) : E c v = unrl c (v.map val) := by
  induction v generalizing c with
  | nil => rfl
  | cons x v ih => simp [E, unrl, ih]

lemma unrl_rl (a : Bool) (t : List Bool) : unrl a (rl (a :: t)) = a :: t := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    rw [rl_cons]
    simp only [head?_cons, Option.some.injEq]
    obtain ⟨n, r, hr, hn⟩ := rl_head b t
    by_cases hab : b = a
    · subst hab
      have := ih b
      rw [hr] at this ⊢
      simp only [↓reduceIte, bump, unrl] at this ⊢
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [replicate_succ, cons_append] at this
      show b :: (b :: (replicate m b ++ unrl (!b) r)) = b :: b :: t
      rw [this]
    · simp only [hab, ↓reduceIte, unrl, replicate_one, singleton_append]
      have hb : (!a) = b := by cases a <;> cases b <;> simp_all
      rw [hb, ih]

lemma rl_pos : ∀ (w : List Bool), ∀ n ∈ rl w, 1 ≤ n
  | [], n, hn => by simp [rl] at hn
  | a :: t, n, hn => by
    rw [rl_cons] at hn
    split_ifs at hn
    · obtain ⟨m, r, hr, hm⟩ := rl_head a t |>.imp fun _ => id
      cases t with
      | nil => simp at *
      | cons b t =>
        obtain ⟨m, r, hr, hm⟩ := rl_head b t
        rw [hr] at hn
        simp only [bump, mem_cons] at hn
        rcases hn with rfl | hn
        · omega
        · exact rl_pos (b :: t) n (by rw [hr]; exact mem_cons_of_mem _ hn)
    · simp only [mem_cons] at hn
      rcases hn with rfl | hn
      · exact le_rfl
      · exact rl_pos t n hn

lemma length_unrl (c : Bool) (r : List ℕ) : (unrl c r).length = r.sum := by
  induction r generalizing c with
  | nil => rfl
  | cons n r ih => simp [unrl, ih]

lemma d1_spec (r : List ℕ) : ∃ l, (l = [] ∨ l = [1]) ∧ r = l ++ d1 r := by
  unfold d1
  split_ifs with h
  · cases r with
    | nil => simp at h
    | cons n r => simp at h; subst h; exact ⟨[1], Or.inr rfl, rfl⟩
  · exact ⟨[], Or.inl rfl, rfl⟩

lemma dl_spec (r : List ℕ) : ∃ l, (l = [] ∨ l = [1]) ∧ r = dl r ++ l := by
  unfold dl
  split_ifs with h
  · refine ⟨[1], Or.inr rfl, ?_⟩
    exact (List.dropLast_append_getLast? 1 h).symm
  · exact ⟨[], Or.inl rfl, by simp⟩

lemma map_val_two {l : List ℕ} (hl : ∀ n ∈ l, n = 1 ∨ n = 2) : (l.map (· == 2)).map val = l := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [map_cons, cons.injEq]
    refine ⟨?_, ih fun m hm => hl m (mem_cons_of_mem _ hm)⟩
    rcases hl n mem_cons_self with rfl | rfl <;> rfl

lemma sum_ge_length {l : List ℕ} (hl : ∀ n ∈ l, 1 ≤ n) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons n l ih =>
    simp only [length_cons, sum_cons]
    have := hl n mem_cons_self
    have := ih fun m hm => hl m (mem_cons_of_mem _ hm)
    omega

lemma smooth_Dw {w : List Bool} (hw : Smooth w) : Smooth (Dw w) := fun j => by
  rw [← Function.iterate_succ_apply]; exact hw (j + 1)

-- executable check of Step 3 on the factors of `K` of length `1..12` starting below 60
#guard (List.range 60).all fun a => (List.range 12).all fun l =>
  let w := seg a (a + l + 1)
  (Dw w).length < w.length && [false, true].any fun γ =>
    [false, true].all fun x => [false, true].all fun y => decide (w <:+: E γ (x :: Dw w ++ [y]))

/-- **Step 3.** A nonempty smooth word is a factor of `E γ (x :: D(w) ++ [y])` for one phase `γ`
and all letters `x, y`; and `D` strictly shortens it. -/
theorem smooth_infix_E {w : List Bool} (hw : Smooth w) (hne : w ≠ []) :
    (Dw w).length < w.length ∧ ∃ γ, ∀ x y : Bool, w <:+: E γ (x :: Dw w ++ [y]) := by
  obtain ⟨a, t, rfl⟩ : ∃ a t, w = a :: t := by
    cases w with
    | nil => exact absurd rfl hne
    | cons a t => exact ⟨a, t, rfl⟩
  set r := rl (a :: t) with hr
  have hpos : ∀ n ∈ r, 1 ≤ n := rl_pos (a :: t)
  have h12 : ∀ n ∈ r, n = 1 ∨ n = 2 := fun n hn => by
    have := hw 0 n hn; have := hpos n hn; omega
  have hrec : unrl a r = a :: t := unrl_rl a t
  obtain ⟨l₁, hl₁, e₁⟩ := d1_spec r
  obtain ⟨l₂, hl₂, e₂⟩ := dl_spec (d1 r)
  set m := dl (d1 r)
  have hDw : Dw (a :: t) = m.map (· == 2) := rfl
  have hm12 : ∀ n ∈ m, n = 1 ∨ n = 2 := fun n hn => h12 n (by
    rw [e₁, e₂]; simp [hn])
  have hmv : (Dw (a :: t)).map val = m := by rw [hDw]; exact map_val_two hm12
  have hsplit : r = l₁ ++ m ++ l₂ := by rw [e₁, e₂, append_assoc]
  refine ⟨?_, ?_⟩
  · -- length
    have hlen : (a :: t).length = r.sum := by rw [← hrec, length_unrl]
    rw [hlen, hDw, length_map]
    have hmr : m.length + l₁.length + l₂.length = r.length := by
      rw [hsplit]; simp; omega
    have hsum := sum_ge_length hpos
    rcases hl₁ with rfl | rfl
    · -- `d1 r = r`, so the first run has length 2
      obtain ⟨n, r', hr'⟩ : ∃ n r', r = n :: r' := by
        obtain ⟨n, r', h, -⟩ := rl_head a t; exact ⟨n, r', h⟩
      have hn2 : n ≠ 1 := by
        intro h1; subst h1
        have : d1 r = r' := by rw [hr']; simp [d1]
        rw [nil_append, this, hr'] at e₁
        have := congrArg List.length e₁; simp at this
      have hn : n = 2 := by
        rcases h12 n (by rw [hr']; exact mem_cons_self) with h | h
        · exact absurd h hn2
        · exact h
      have : r.length < r.sum := by
        rw [hr'] at hsum ⊢
        have hs' := sum_ge_length (l := r') fun q hq => hpos q (hr' ▸ mem_cons_of_mem _ hq)
        simp [hn]; omega
      simp at hmr; omega
    · simp at hmr; omega
  · -- the factor
    refine ⟨!(a ^^ l₁.length.bodd), fun x y => ?_⟩
    rw [E_unrl, map_append, map_cons, hmv, map_cons, map_nil, cons_append]
    set a' := a ^^ l₁.length.bodd
    have hw' : a :: t = unrl a l₁ ++ unrl a' m ++ unrl (a' ^^ m.length.bodd) l₂ := by
      rw [← hrec, hsplit, unrl_append, unrl_append, length_append, Nat.bodd_add]
      simp [a', append_assoc]
    have hE : unrl (!a') (val x :: (m ++ [val y])) =
        replicate (val x) (!a') ++ unrl a' m ++ replicate (val y) (a' ^^ m.length.bodd) := by
      rw [unrl, unrl_append, Bool.not_not]
      simp [unrl, append_assoc]
    rw [hw', hE]
    have hx := val_pos x
    have hy := val_pos y
    refine List.IsInfix.trans ?_ (infix_refl _)
    have h1 : unrl a l₁ <:+ replicate (val x) (!a') := by
      rcases hl₁ with rfl | rfl
      · exact nil_suffix
      · simp only [unrl, replicate_one, append_nil, a', length_singleton, Nat.bodd_one,
          Bool.xor_true, Bool.not_not]
        obtain ⟨p, hp⟩ : ∃ p, val x = p + 1 := ⟨val x - 1, by omega⟩
        rw [hp, replicate_succ']; exact suffix_append _ _
    have h2 : unrl (a' ^^ m.length.bodd) l₂ <+: replicate (val y) (a' ^^ m.length.bodd) := by
      rcases hl₂ with rfl | rfl
      · exact nil_prefix
      · simp only [unrl, replicate_one, append_nil]
        obtain ⟨p, hp⟩ : ∃ p, val y = p + 1 := ⟨val y - 1, by omega⟩
        rw [hp, replicate_succ]; exact prefix_append _ _
    obtain ⟨p, hp⟩ := h1
    obtain ⟨q, hq⟩ := h2
    exact ⟨p, q, by rw [← hp, ← hq]; simp [append_assoc]⟩

/-! ### Step 4: the induction -/

theorem tail_of_smooth (hA : AnchorUnbounded) : ∀ n, ∀ w : List Bool, w.length = n → Smooth w →
    TailOcc w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    by_cases hne : w = []
    · subst hne; exact ⟨1, le_rfl, by simp [seg_self]⟩
    obtain ⟨hlt, γ, hγ⟩ := smooth_infix_E hw hne
    set v := Dw w
    obtain ⟨a, ha, hva⟩ := ih v.length (hn ▸ hlt) v rfl (smooth_Dw hw)
    obtain ⟨s, hs2, -, hs⟩ := shift hA (b := a + v.length) ha (by omega)
    rw [show a + v.length - a = v.length by omega, hva] at hs
    -- the bordered word `K[s-1, s+|v|+1)`
    set x := k (s - 1)
    set y := k (s + v.length)
    have hbord : seg (s - 1) (s - 1 + (x :: v ++ [y]).length) = x :: v ++ [y] := by
      rw [show s - 1 + (x :: v ++ [y]).length = s + v.length + 1 by simp; omega,
        seg_cons (by omega), show s - 1 + 1 = s by omega, seg_snoc (by omega), hs]
      rfl
    obtain ⟨b, hb, hbE⟩ := occ_E hA ⟨s - 1, by omega, hbord⟩ γ
    obtain ⟨c, hc, hcw⟩ := occ_infix hbE (hγ x y)
    exact ⟨c, le_trans hb hc, hcw⟩

/-- **Anchor ⇒ Dekking** (keane-criteria Lemma B.1, forward direction). If the typed key `(2,1^h,0)`
occurs in `K` for unbounded `h`, every finite smooth word is a factor of `K` — in fact of the
tail `K[1,∞)`. -/
theorem dekking_of_anchor (hA : AnchorUnbounded) : DekkingB := fun w hw => by
  obtain ⟨a, -, h⟩ := tail_of_smooth hA w.length w rfl hw
  exact ⟨a, h⟩

-- the converse inclusion (every factor of `K` is smooth) is density-bound Lemma 1
example (a b : ℕ) : Smooth (seg a b) := smooth_seg a b

end Kol.Dek
