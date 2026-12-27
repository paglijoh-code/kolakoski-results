import KolakoskiCore.EntropySearch
import KolakoskiCore.OMRank
import KolakoskiCore.Theorems
import ReturnsNative

/-!
# `returns/prefix-returns`, Theorem 6 (isolation)

The note's tree of phase types, on rays. A *type* is a letter and a phase ray, `Ty`. Its ordered
children (`child`, flags `1`, `B`, `E`) are `(v, σx)` and, for letter 2, also `(v, g_v σx)`, with
`v = x₀` the next letter and `g_v = Bf [v]` the next-cut map. `desc y m` lists the descendants at
depth `m` in order, one entry per history of `m` flags.

* `desc_spec`: the depth-`m` descendants are the positions of the tile `Wf [a] (x₀ … x_{m−1})`,
  with the columns of consecutive cuts (`Bf`).
* `core`: from the verified search `isoOK` (`ReturnsNative.lean`), if two distinct histories of
  length 7 from some type meet at `z` (the endpoint of a depth-seven diamond), then no depth-`p`
  descendant of `z` agrees with `z` on its letter and first `d_p − p` column bits, `1 ≤ p ≤ 23`.
* `thm6`: such a `z` does not agree on its letter and first `d_p` column bits with any
  `p`-periodic type; `thm6_itinerary`: no downward itinerary from `z` begins with `d_p + 1` flags of
  period `p`.

The note's diamond also asks for a closed path back from `z` to the root, of total length `h ≥ 7`.
That path is not used, so the theorems hold for every pair of distinct depth-7 histories that meet.
-/

namespace Kol.IS
open Kol List

#guard RN.dps.length == 23
#guard RN.dps == [11, 13, 14, 15, 16, 18, 24, 24, 25, 25, 28, 28, 30, 33, 36, 37, 37, 37, 39, 44, 44, 44, 45]

/-! ### Columns as numbers -/

lemma enc_append (l₁ l₂ : List Bool) : EN.enc (l₁ ++ l₂) = EN.enc l₁ + 2 ^ l₁.length * EN.enc l₂ := by
  induction l₁ with
  | nil => simp [EN.enc]
  | cons b l ih => simp only [cons_append, EN.enc, ih, length_cons, pow_succ]; ring

lemma lenBf (w : List Bool) : ∀ ts : List Bool, (Bf w ts).length = ts.length := by
  intro ts; induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => simp [ih]

lemma dec_enc' {l : List Bool} {n : ℕ} (h : l.length = n) : EN.dec n (EN.enc l) = l := by
  subst h; exact EN.dec_enc l

lemma mod_two_mul (b e m : ℕ) (hb : b < 2) (hm : 0 < m) :
    (b + 2 * e) % (2 * m) = b + 2 * (e % m) := by
  conv_lhs => rw [← Nat.div_add_mod e m]
  rw [show b + 2 * (m * (e / m) + e % m) = (b + 2 * (e % m)) + (2 * m) * (e / m) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have := Nat.mod_lt e hm; omega

lemma enc_mod (l : List Bool) (n : ℕ) : EN.enc l % 2 ^ n = EN.enc (l.take n) := by
  induction l generalizing n with
  | nil => simp [EN.enc]
  | cons b l ih =>
    rcases n with _ | n
    · simp [EN.enc, Nat.mod_one]
    · simp only [EN.enc, take_succ_cons]
      rw [← ih n, pow_succ', mod_two_mul _ _ _ (by cases b <;> simp) (by positivity)]

lemma enc_inj {l l' : List Bool} (h : l.length = l'.length) (e : EN.enc l = EN.enc l') : l = l' := by
  rw [← EN.dec_enc l, ← EN.dec_enc l', e, h]

lemma dec_split : ∀ (p b y : ℕ), EN.dec (p + b) y = EN.dec p y ++ EN.dec b (y / 2 ^ p)
  | 0, b, y => by simp [EN.dec]
  | p + 1, b, y => by
    rw [show p + 1 + b = (p + b) + 1 by omega, EN.dec, EN.dec, dec_split p b (y / 2),
      Nat.div_div_eq_div_mul, ← pow_succ']
    rfl

lemma dec_mod : ∀ (b y : ℕ), EN.dec b (y % 2 ^ b) = EN.dec b y
  | 0, _ => rfl
  | b + 1, y => by
    rw [EN.dec, EN.dec, show y % 2 ^ (b + 1) / 2 = y / 2 % 2 ^ b by
      rw [pow_succ', Nat.mod_mul_right_div_self], dec_mod b (y / 2)]
    congr 1
    rw [pow_succ', Nat.mod_mul_right_mod]

/-! ### The program -/

lemma E_single (t c : Bool) : E t [c] = replicate (val c) t := by simp [E]

lemma Bf_single_cons (c t : Bool) (ts : List Bool) :
    Bf [c] (t :: ts) = (!t) :: (if c then Bf [t] (Bf [t] ts) else Bf [t] ts) := by
  rw [Bf, E_single]
  cases c <;> simp [val, ← Bf_append]

lemma stp_ok : ∀ (n y : ℕ) (c : Bool), y < 2 ^ n →
    RN.stp RN.T23 n y c = EN.enc (Bf [c] (EN.dec n y))
  | 0, _, _, _ => by simp [RN.stp, EN.dec, EN.enc]
  | n + 1, y, c, hy => by
    rw [RN.stp]
    by_cases h : n + 1 ≤ 23
    · rw [if_pos h, RN.T23, EN.raw_spec 23 y (lt_of_lt_of_le hy (Nat.pow_le_pow_right
        (by norm_num) h)) c, enc_mod, EN.Bf_take, EN.dec_take _ _ _ h]
    · rw [if_neg h]
      simp only []
      have hy2 : y / 2 < 2 ^ n := by rw [pow_succ] at hy; omega
      rw [stp_ok n (y / 2) _ hy2, EN.dec, Bf_single_cons]
      have hl : (Bf [y % 2 == 1] (EN.dec n (y / 2))).length = n := by
        rw [lenBf, EN.length_dec]
      cases c
      · simp only [Bool.false_eq_true, if_false, EN.enc]
        cases (y % 2 == 1) <;> simp; ring
      · simp only [if_true]
        rw [stp_ok n _ _ (by have := EN.enc_lt (Bf [y % 2 == 1] (EN.dec n (y / 2))); rwa [hl] at this)]
        rw [dec_enc' hl, EN.enc]
        cases (y % 2 == 1) <;> simp; ring

lemma enc_Bf_lt (w l : List Bool) {n : ℕ} (h : l.length = n) : EN.enc (Bf w l) < 2 ^ n := by
  have := EN.enc_lt (Bf w l); rwa [lenBf, h] at this

lemma walk_ok (n : ℕ) : ∀ (w : List Bool) (y : ℕ), y < 2 ^ n →
    RN.walk RN.T23 n w y = EN.enc (Bf w (EN.dec n y))
  | [], y, hy => by rw [RN.walk, Bf_nil_left, EN.enc_dec n y hy]
  | c :: w, y, hy => by
    rw [RN.walk, stp_ok n y c hy, walk_ok n w _ (enc_Bf_lt _ _ (EN.length_dec n y)),
      show c :: w = [c] ++ w from rfl, Bf_append]
    rw [dec_enc' (by rw [lenBf, EN.length_dec])]

lemma hit_ok (a : Bool) (b want : ℕ) : ∀ (w : List Bool) (v : ℕ), v < 2 ^ b →
    RN.hit RN.T23 a b want w v = false →
    ∀ j < w.length, ¬ (w.getD j false = a ∧ EN.enc (Bf (w.take j) (EN.dec b v)) = want)
  | [], _, _, _, j, hj => by simp at hj
  | c :: w, v, hv, h, j, hj => by
    rw [RN.hit, Bool.or_eq_false_iff] at h
    rcases j with _ | j
    · rintro ⟨h1, h2⟩
      simp only [getD_cons_zero, take_zero, Bf_nil_left, EN.enc_dec b v hv] at h1 h2
      simp [h1, h2] at h
    · have ih := hit_ok a b want w _ (by rw [stp_ok b v c hv]; exact enc_Bf_lt _ _ (EN.length_dec b v))
        h.2 j (by simpa using hj)
      rw [stp_ok b v c hv] at ih
      rw [dec_enc' (by rw [lenBf, EN.length_dec])] at ih
      rw [length_cons] at hj
      simp only [getD_cons_succ, take_succ_cons]
      rwa [show c :: w.take j = [c] ++ w.take j from rfl, Bf_append]

/-- The test of the program, for the `p`-tile (`p = i + 1`) of a column `q` at depth `d`. -/
def Pass (a : Bool) (i d q : ℕ) : Prop :=
  RN.hit RN.T23 a (d - (i + 1)) (q % 2 ^ (d - (i + 1))) (EN.tile (i + 1) q [a])
    (q / 2 ^ (i + 1) % 2 ^ (d - (i + 1))) = false

lemma pcheck_ok {a : Bool} {d : ℕ} {rays : List ℕ} (h : RN.pcheck RN.T23 a d rays = true) :
    ∀ i < 23, RN.dps.getD i 0 = d → ∀ q ∈ rays, Pass a i d q := by
  intro i hi hd q hq
  unfold RN.pcheck at h
  rw [List.all_eq_true] at h
  have := h i (mem_range.mpr hi)
  rw [hd, bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
  have := this q hq
  rw [Bool.not_eq_true'] at this
  exact this

/-- What `Pass` says about the column `l`. -/
lemma pass_list {a : Bool} {i : ℕ} {l : List Bool} (hp : i + 1 ≤ l.length)
    (h : Pass a i l.length (EN.enc l)) :
    ∀ j < (Wf [a] (l.take (i + 1))).length, ¬ ((Wf [a] (l.take (i + 1))).getD j false = a ∧
      Bf ((Wf [a] (l.take (i + 1))).take j) (l.drop (i + 1)) = l.take (l.length - (i + 1))) := by
  set p := i + 1
  set b := l.length - p
  have hD : l.length = p + b := by omega
  have e1 : EN.dec p (EN.enc l) = l.take p := by
    rw [← EN.dec_take _ _ _ hp, EN.dec_enc]
  have e2 : EN.dec b (EN.enc l / 2 ^ p % 2 ^ b) = l.drop p := by
    rw [dec_mod]
    have := dec_split p b (EN.enc l)
    rw [← hD, EN.dec_enc] at this
    have h2 := congrArg (List.drop p) this
    rw [drop_left' (EN.length_dec p _)] at h2
    exact h2.symm
  have ht : EN.tile p (EN.enc l) [a] = Wf [a] (l.take p) := by rw [EN.tile_eq, e1]
  intro j hj ⟨h1, h2⟩
  unfold Pass at h
  rw [ht] at h
  apply hit_ok a b _ _ _ (Nat.mod_lt _ (by positivity)) h j hj
  refine ⟨h1, ?_⟩
  rw [e2, h2, enc_mod]

lemma gapLoop_ok (u : List Bool) (a : Bool) : ∀ (fuel d : ℕ) (rays : List ℕ),
    RN.gapLoop RN.T23 u a fuel d rays = true → (∀ q ∈ rays, q < 2 ^ d) →
    (∀ l : List Bool, l.length = d → Bf u l = l → EN.enc l ∈ rays) →
    ∀ i < 23, d < RN.dps.getD i 0 → RN.dps.getD i 0 ≤ d + fuel →
    ∀ l : List Bool, l.length = RN.dps.getD i 0 → Bf u l = l → Pass a i (RN.dps.getD i 0) (EN.enc l)
  | 0, d, rays, _, _, _, i, _, h1, h2, _, _, _ => by omega
  | fuel + 1, d, rays, h, hlt, hcov, i, hi, h1, h2, l, hl, hfix => by
    generalize hD0 : RN.dps.getD i 0 = D at h1 h2 hl ⊢
    unfold RN.gapLoop at h
    simp only [] at h
    set rays' := (rays.flatMap fun r => [r, r + 2 ^ d]).filter
      fun q => RN.walk RN.T23 (d + 1) u q == q with hr
    have hlt' : ∀ q ∈ rays', q < 2 ^ (d + 1) := by
      intro q hq
      rw [hr, mem_filter, mem_flatMap] at hq
      obtain ⟨⟨r, hr1, hr2⟩, -⟩ := hq
      have := hlt r hr1
      rw [pow_succ]
      simp only [mem_cons, not_mem_nil, or_false] at hr2
      omega
    have hcov' : ∀ l : List Bool, l.length = d + 1 → Bf u l = l → EN.enc l ∈ rays' := by
      intro l hl hf
      have hft : Bf u (l.take d) = l.take d := by rw [← EN.Bf_take, hf]
      have hm := hcov (l.take d) (by simp [hl]) hft
      have hsplit : l = l.take d ++ l.drop d := (take_append_drop d l).symm
      obtain ⟨b, hb⟩ : ∃ b, l.drop d = [b] := by
        have : (l.drop d).length = 1 := by simp [hl]
        exact List.length_eq_one_iff.mp this
      have he : EN.enc l = EN.enc (l.take d) + 2 ^ d * b.toNat := by
        conv_lhs => rw [hsplit]
        rw [enc_append, hb]; simp [EN.enc, hl]
      rw [hr, mem_filter, mem_flatMap]
      refine ⟨⟨EN.enc (l.take d), hm, ?_⟩, ?_⟩
      · cases b <;> simp [he]
      · have hq : EN.enc l < 2 ^ (d + 1) := by have := EN.enc_lt l; rwa [hl] at this
        rw [walk_ok _ _ _ hq, dec_enc' hl, hf, beq_self_eq_true]
    by_cases he : rays'.isEmpty = true
    · exfalso
      have hl1 : (l.take (d + 1)).length = d + 1 := by simp [hl]; omega
      have := hcov' _ hl1 (by rw [← EN.Bf_take, hfix])
      rw [List.isEmpty_iff] at he
      rw [he] at this; simp at this
    · rw [if_neg he, Bool.and_eq_true] at h
      rcases Nat.lt_or_ge (d + 1) (RN.dps.getD i 0) with hlt2 | hge
      · have := gapLoop_ok u a fuel (d + 1) rays' h.2 hlt' hcov' i hi (by omega) (by omega) l
          (by omega) hfix
        rwa [hD0] at this
      · have hD : D = d + 1 := by omega
        rw [hD] at hl ⊢
        exact pcheck_ok h.1 i hi (hD0.trans hD) _ (hcov' l hl (by rw [hfix]))

lemma dps_ok : ∀ i < 23, i + 1 ≤ RN.dps.getD i 0 ∧ RN.dps.getD i 0 ≤ 45 := by
  intro i hi; interval_cases i <;> simp [RN.dps]

lemma tileOK_ok {a : Bool} {x : ℕ} (h : RN.tileOK RN.T23 a x = true) {i k : ℕ} (hik : i < k)
    (hk : k < (Wf [a] (EN.dec 7 x)).length)
    (he : (Wf [a] (EN.dec 7 x)).getD i false = (Wf [a] (EN.dec 7 x)).getD k false) :
    RN.gapLoop RN.T23 (((Wf [a] (EN.dec 7 x)).drop i).take (k - i))
      ((Wf [a] (EN.dec 7 x)).getD i false) 45 0 [0] = true := by
  unfold RN.tileOK at h
  rw [EN.tile_eq] at h
  generalize Wf [a] (EN.dec 7 x) = W at h hk he ⊢
  have h1 := List.all_eq_true.mp h i (mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 k (mem_range.mpr hk)
  rcases Bool.or_eq_true_iff.mp h2 with c | c
  · rw [decide_eq_true hik, he, beq_self_eq_true] at c
    exact absurd c (by decide)
  · exact c

lemma iso_ok (h : RN.isoOK = true) (a : Bool) {x : ℕ} (hx : x < 128) : RN.tileOK RN.T23 a x = true := by
  unfold RN.isoOK at h
  simp only [List.all_eq_true, mem_map, mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  have := h (2 * x + a.toNat) (by cases a <;> simp <;> omega)
  have e1 : ((2 * x + a.toNat) % 2 == 1) = a := by cases a <;> simp
  have e2 : (2 * x + a.toNat) / 2 = x := by cases a <;> simp; omega
  rw [e1, e2] at this
  exact this

/-- **The search, as a statement about gaps.** For a gap `u = W[i:k]` with `W[i] = W[k]` in a
depth-7 tile, every column `l` of length `d_p` fixed by `Bf u` passes the `p`-tile test. -/
theorem gap_pass (h : RN.isoOK = true) (a : Bool) (s : List Bool) (hs : s.length = 7) {i k : ℕ}
    (hik : i < k) (hk : k < (Wf [a] s).length) (he : (Wf [a] s).getD i false = (Wf [a] s).getD k false)
    (j : ℕ) (hj : j < 23) (l : List Bool) (hl : l.length = RN.dps.getD j 0)
    (hfix : Bf (((Wf [a] s).drop i).take (k - i)) l = l) :
    Pass ((Wf [a] s).getD i false) j (RN.dps.getD j 0) (EN.enc l) := by
  have hx : EN.enc s < 128 := by have := EN.enc_lt s; rwa [hs] at this
  have hd : EN.dec 7 (EN.enc s) = s := dec_enc' hs
  have := tileOK_ok (iso_ok h a hx) (i := i) (k := k) hik (by rwa [hd]) (by rwa [hd])
  rw [hd] at this
  exact gapLoop_ok _ _ 45 0 [0] this (by simp) (by
    intro l hl _; rw [List.eq_nil_of_length_eq_zero hl]; simp [EN.enc]) j hj
    (by have := dps_ok j hj; omega) (by have := dps_ok j hj; omega) l hl hfix

/-! ### Rays and the tree of types -/

/-- The first `n` bits of a ray. -/
def pre (n : ℕ) (x : ℕ → Bool) : List Bool := (List.range n).map x

/-- The shift `σ` of rays. -/
def sh (x : ℕ → Bool) : ℕ → Bool := fun l => x (l + 1)

/-- The next-cut map on rays: bit `l` of `Bf w` depends on the first `l + 1` input bits. -/
def BfR (w : List Bool) (x : ℕ → Bool) : ℕ → Bool := fun l => (Bf w (pre (l + 1) x)).getD l false

@[simp] lemma length_pre (n : ℕ) (x : ℕ → Bool) : (pre n x).length = n := by simp [pre]

lemma pre_succ (n : ℕ) (x : ℕ → Bool) : pre (n + 1) x = pre n x ++ [x n] := by
  simp [pre, List.range_succ]

lemma pre_succ' (n : ℕ) (x : ℕ → Bool) : pre (n + 1) x = x 0 :: pre n (sh x) := by
  simp [pre, List.range_succ_eq_map, sh, Function.comp_def]

lemma pre_add (m n : ℕ) (x : ℕ → Bool) : pre (m + n) x = pre m x ++ pre n (sh^[m] x) := by
  induction m generalizing x with
  | zero => simp [pre]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, pre_succ', ih, pre_succ', Function.iterate_succ_apply]
    rfl

lemma pre_take {m n : ℕ} (h : m ≤ n) (x : ℕ → Bool) : (pre n x).take m = pre m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add, take_left' (length_pre _ _)]

lemma pre_drop (m n : ℕ) (x : ℕ → Bool) : (pre (m + n) x).drop m = pre n (sh^[m] x) := by
  rw [pre_add, drop_left' (length_pre _ _)]

lemma Bf_snoc_take (w l : List Bool) (b : Bool) :
    Bf w (l ++ [b]) = Bf w l ++ [(Bf w (l ++ [b])).getD l.length false] := by
  have h1 : (Bf w (l ++ [b])).take l.length = Bf w l := by rw [EN.Bf_take, take_left' rfl]
  have h2 : (Bf w (l ++ [b])).length = l.length + 1 := by simp [lenBf]
  conv_lhs => rw [← take_append_drop l.length (Bf w (l ++ [b]))]
  rw [h1]
  congr 1
  apply List.ext_getElem (by simp [h2])
  intro j hj _
  simp only [length_drop, h2] at hj
  obtain rfl : j = 0 := by omega
  simp [getElem_drop, h2]

lemma pre_BfR (w : List Bool) (x : ℕ → Bool) : ∀ n, pre n (BfR w x) = Bf w (pre n x)
  | 0 => rfl
  | n + 1 => by
    rw [pre_succ, pre_BfR w x n, pre_succ, Bf_snoc_take w (pre n x) (x n), length_pre]
    simp only [BfR, pre_succ]

lemma drop_Bf : ∀ (m : ℕ) (u ts : List Bool), (Bf u ts).drop m = Bf (Wf u (ts.take m)) (ts.drop m)
  | 0, u, ts => by simp
  | m + 1, u, [] => by simp
  | m + 1, u, t :: ts => by
    rw [Bf_cons, drop_succ_cons, drop_Bf m, take_succ_cons, drop_succ_cons, Wf_cons]

lemma sh_BfR (w : List Bool) (x : ℕ → Bool) (m n : ℕ) :
    pre n (sh^[m] (BfR w x)) = Bf (Wf w (pre m x)) (pre n (sh^[m] x)) := by
  rw [← pre_drop, pre_BfR, drop_Bf, pre_take (by omega), pre_drop]

/-- A type: a letter (`false` = 1, `true` = 2) and a phase ray. -/
structure Ty where
  a : Bool
  x : ℕ → Bool

/-- The ordered children of a type: `(v, σx)` and, for letter 2, `(v, g_v σx)`, `v = x₀`. -/
def children (y : Ty) : List Ty :=
  if y.a then [⟨y.x 0, sh y.x⟩, ⟨y.x 0, BfR [y.x 0] (sh y.x)⟩] else [⟨y.x 0, sh y.x⟩]

/-- The descendants at depth `m`, in order, one per history of `m` flags. -/
def desc (y : Ty) : ℕ → List Ty
  | 0 => [y]
  | m + 1 => (children y).flatMap (desc · m)

/-- The typed cuts along a word `W` whose first cut has column `q`. -/
def tyl : List Bool → List Bool → List (Bool × List Bool)
  | [], _ => []
  | c :: W, q => (c, q) :: tyl W (Bf [c] q)

lemma tyl_append (u v q : List Bool) : tyl (u ++ v) q = tyl u q ++ tyl v (Bf u q) := by
  induction u generalizing q with
  | nil => simp [tyl, Bf_nil_left]
  | cons c u ih => rw [cons_append, tyl, tyl, ih, cons_append, show c :: u = [c] ++ u from rfl,
      Bf_append]

lemma length_tyl : ∀ (W q : List Bool), (tyl W q).length = W.length
  | [], _ => rfl
  | c :: W, q => by rw [tyl, length_cons, length_tyl, length_cons]

lemma tyl_get : ∀ (W q : List Bool) (j : ℕ) (hj : j < W.length),
    (tyl W q)[j]? = some (W[j], Bf (W.take j) q)
  | [], _, _, hj => by simp at hj
  | c :: W, q, 0, _ => by simp [tyl, Bf_nil_left]
  | c :: W, q, j + 1, hj => by
    rw [tyl, getElem?_cons_succ, tyl_get W _ j (by simpa using hj)]
    rw [take_succ_cons, show c :: W.take j = [c] ++ W.take j from rfl, Bf_append]
    rfl

/-- **The bridge.** The depth-`m` descendants of `y`, with `n` column bits, are the typed cuts of
the tile `Wf [a] (x₀ … x_{m−1})`. -/
theorem desc_spec (n : ℕ) : ∀ (m : ℕ) (y : Ty),
    (desc y m).map (fun z => (z.a, pre n z.x)) = tyl (Wf [y.a] (pre m y.x)) (pre n (sh^[m] y.x))
  | 0, y => rfl
  | m + 1, ⟨a, x⟩ => by
    simp only [desc, children, Function.iterate_succ_apply]
    rw [pre_succ', Wf_cons]
    cases a
    · simp only [Bool.false_eq_true, if_false, flatMap_cons, flatMap_nil, append_nil]
      rw [desc_spec n m]
      simp [E, val]
    · simp only [if_true, flatMap_cons, flatMap_nil, append_nil, map_append]
      rw [desc_spec n m, desc_spec n m]
      simp only [E, val, if_true, replicate, append_nil]
      rw [show [x 0, x 0] = [x 0] ++ [x 0] from rfl, Wf_append, tyl_append, pre_BfR, sh_BfR]

/-! ### Theorem 6 -/

/-- `z` is `p`-periodic: some history of `p` flags leads from `z` back to `z`. -/
def PPer (p : ℕ) (z : Ty) : Prop := z ∈ desc z p

/-- The depth `d_p` of the note, for `1 ≤ p ≤ 23`. -/
def dp (p : ℕ) : ℕ := RN.dps.getD (p - 1) 0

lemma get_desc {y z : Ty} {m j : ℕ} (h : (desc y m)[j]? = some z) (n : ℕ) :
    ∃ hj : j < (Wf [y.a] (pre m y.x)).length, z.a = (Wf [y.a] (pre m y.x))[j] ∧
      pre n z.x = Bf ((Wf [y.a] (pre m y.x)).take j) (pre n (sh^[m] y.x)) := by
  have e := congrArg (·[j]?) (desc_spec n m y)
  simp only [getElem?_map, h, Option.map_some] at e
  have hj : j < (Wf [y.a] (pre m y.x)).length := by
    have h1 := congrArg length (desc_spec n m y)
    rw [length_map, length_tyl] at h1
    rw [← h1]; exact (List.getElem?_eq_some_iff.mp h).1
  refine ⟨hj, ?_⟩
  rw [tyl_get _ _ _ hj] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact e

/-- A depth-seven diamond ends at `z`: two distinct histories of seven flags from `y` reach `z`. -/
def DiamondEnd (z : Ty) : Prop :=
  ∃ (y : Ty) (i k : ℕ), i < k ∧ (desc y 7)[i]? = some z ∧ (desc y 7)[k]? = some z

lemma dp_le {p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 23) : p ≤ dp p ∧ dp p ≤ 45 := by
  have := dps_ok (p - 1) (by omega); rw [dp]; omega

/-- **The search, for a diamond endpoint.** No depth-`p` descendant of a diamond endpoint `z`
agrees with `z` on its letter and first `d_p − p` column bits (`1 ≤ p ≤ 23`). -/
theorem core (hiso : RN.isoOK = true) {z : Ty} (hz : DiamondEnd z) {p : ℕ} (hp1 : 1 ≤ p)
    (hp : p ≤ 23) {j : ℕ} {w : Ty} (hj : (desc z p)[j]? = some w) (ha : w.a = z.a)
    (hx : pre (dp p - p) w.x = pre (dp p - p) z.x) : False := by
  obtain ⟨y, i, k, hik, hi, hk⟩ := hz
  set D := dp p with hD
  have hDp : p ≤ D ∧ D ≤ 45 := dp_le hp1 hp
  -- the diamond: the column `l` of `z` is fixed by the gap word
  obtain ⟨hi', hai, hli⟩ := get_desc hi D
  obtain ⟨hk', hak, hlk⟩ := get_desc hk D
  set W := Wf [y.a] (pre 7 y.x) with hW
  set l := pre D z.x with hl
  set u := (W.drop i).take (k - i) with hu
  have hWk : W.take k = W.take i ++ u := by
    rw [hu, ← take_add, show i + (k - i) = k by omega]
  have hfix : Bf u l = l := by
    conv_lhs => rw [hli]
    rw [← Bf_append, ← hWk, ← hlk]
  have hgi : W.getD i false = W.getD k false := by
    rw [getD_eq_getElem _ _ hi', getD_eq_getElem _ _ hk', ← hai, ← hak]
  have hpass := gap_pass hiso y.a (pre 7 y.x) (length_pre _ _) hik hk' hgi (p - 1) (by omega) l
    (length_pre _ _) hfix
  rw [getD_eq_getElem _ _ hi', ← hai] at hpass
  have hpl : p - 1 + 1 = p := by omega
  have key := pass_list (a := z.a) (l := l) (i := p - 1) (by rw [length_pre]; omega)
    (by rw [length_pre]; exact hpass)
  rw [hpl, length_pre] at key
  -- the descendant `w`
  obtain ⟨hj', haj, hxj⟩ := get_desc hj (D - p)
  have e1 : pre p z.x = l.take p := by rw [hl, pre_take hDp.1]
  have e2 : pre (D - p) (sh^[p] z.x) = l.drop p := by
    rw [hl, ← pre_drop, show p + (D - p) = D by omega]
  have e3 : pre (D - p) z.x = l.take (D - p) := by rw [hl, pre_take (by omega)]
  have haj' : (Wf [z.a] (pre p z.x)).getD j false = z.a := by
    rw [getD_eq_getElem _ _ hj', ← haj, ha]
  rw [e1] at hj' haj' hxj
  rw [e2, hx, e3] at hxj
  exact key j hj' ⟨haj', hxj.symm⟩

/-- Agreement on the letter and the first `k` column bits. -/
def Agr (k : ℕ) (y w : Ty) : Prop := y.a = w.a ∧ pre k y.x = pre k w.x

lemma agr_mono {k k' : ℕ} (h : k' ≤ k) {y w : Ty} (hy : Agr k y w) : Agr k' y w :=
  ⟨hy.1, by rw [← pre_take h, hy.2, pre_take h]⟩

/-- **Theorem 6** (`returns/prefix-returns`). The endpoint `z` of a depth-seven diamond does not
agree, on its letter and first `d_p` column bits, with any `p`-periodic type, `1 ≤ p ≤ 23`;
in particular it is not `p`-periodic. -/
theorem thm6 (hiso : RN.isoOK = true) {z : Ty} (hz : DiamondEnd z) {p : ℕ} (hp1 : 1 ≤ p)
    (hp : p ≤ 23) (z' : Ty) (hper : PPer p z') (hag : Agr (dp p) z' z) : False := by
  have hDp := dp_le hp1 hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hper
  -- the descendants at depth `p` see only the letter and the first `d_p` bits
  obtain ⟨hj', haj, hxj⟩ := get_desc hj (dp p - p)
  have e : pre p z'.x = pre p z.x := by rw [← pre_take hDp.1, hag.2, pre_take hDp.1]
  have e2 : pre (dp p - p) (sh^[p] z'.x) = pre (dp p - p) (sh^[p] z.x) := by
    rw [← pre_drop, show p + (dp p - p) = dp p by omega, hag.2, ← pre_drop,
      show p + (dp p - p) = dp p by omega]
  have hl : j < (desc z p).length := by
    have h1 := congrArg length (desc_spec 0 p z)
    rw [length_map, length_tyl] at h1
    rw [h1, ← hag.1, ← e]; exact hj'
  set w := (desc z p)[j] with hw
  obtain ⟨_, haw, hxw⟩ := get_desc (List.getElem?_eq_getElem hl) (dp p - p)
  refine core hiso hz hp1 hp (List.getElem?_eq_getElem hl) ?_ ?_
  · rw [haw]; simp only [← hag.1, ← e, ← haj]
  · rw [hxw]
    simp only [← hag.1, ← e, ← e2, ← hxj]
    exact (agr_mono (k' := dp p - p) (by omega) hag).2

/-! ### Itineraries -/

/-- Child flags: `1` (singleton), `B` (first of two), `E` (last of two). -/
inductive Flag | one | B | E
  deriving DecidableEq

/-- The child of `y` along flag `f`, if it exists. -/
def child : Flag → Ty → Option Ty
  | .one, ⟨false, x⟩ => some ⟨x 0, sh x⟩
  | .B, ⟨true, x⟩ => some ⟨x 0, sh x⟩
  | .E, ⟨true, x⟩ => some ⟨x 0, BfR [x 0] (sh x)⟩
  | _, _ => none

lemma child_mem {f : Flag} {y y' : Ty} (h : child f y = some y') : y' ∈ children y := by
  obtain ⟨a, x⟩ := y
  cases f <;> cases a <;> simp [child, children] at h ⊢ <;> simp [h]

lemma child_agr {f : Flag} {y y' w w' : Ty} (hy : child f y = some y') (hw : child f w = some w')
    {k : ℕ} (h : k = 0 ∨ Agr (k - 1) y' w') : Agr k y w := by
  obtain ⟨a, x⟩ := y
  obtain ⟨b, v⟩ := w
  rcases k with _ | k
  · cases f <;> cases a <;> cases b <;> simp [child] at hy hw <;> exact ⟨rfl, rfl⟩
  · simp only [Nat.succ_ne_zero, false_or, Nat.add_sub_cancel] at h
    obtain ⟨h1, h2⟩ := h
    cases f <;> cases a <;> cases b <;> simp [child] at hy hw <;> subst hy hw <;>
      simp only at h1 h2 <;> refine ⟨rfl, ?_⟩ <;> dsimp only <;> rw [pre_succ', pre_succ', h1]
    · rw [h2]
    · rw [h2]
    · rw [pre_BfR, pre_BfR, h1] at h2
      rw [OM.Bf_injective _ h2]

lemma chain_desc (f : ℕ → Flag) : ∀ (m : ℕ) (zs : ℕ → Ty),
    (∀ l < m, child (f l) (zs l) = some (zs (l + 1))) → zs m ∈ desc (zs 0) m
  | 0, zs, _ => by simp [desc]
  | m + 1, zs, h => by
    rw [desc, mem_flatMap]
    exact ⟨zs 1, child_mem (h 0 (by omega)),
      chain_desc (fun l => f (l + 1)) m (fun l => zs (l + 1)) (fun l hl => h (l + 1) (by omega))⟩

/-- **Theorem 6, itineraries.** No downward itinerary from a diamond endpoint begins with a block of
`d_p + 1` flags of period `p`, `1 ≤ p ≤ 23`. (So none starts with twelve `B`, twelve `E` or twelve
`1` flags, `d₁ = 11`, nor with fourteen alternating flags, `d₂ = 13`.) -/
theorem thm6_itinerary (hiso : RN.isoOK = true) {z : Ty} (hz : DiamondEnd z) {p : ℕ}
    (hp1 : 1 ≤ p) (hp : p ≤ 23) (f : ℕ → Flag) (zs : ℕ → Ty) (h0 : zs 0 = z)
    (hstep : ∀ l < dp p + 1, child (f l) (zs l) = some (zs (l + 1)))
    (hper : ∀ l, l + p < dp p + 1 → f (l + p) = f l) : False := by
  have hDp := dp_le hp1 hp
  set N := dp p + 1
  -- backward induction: `zs l` and `zs (l + p)` agree on `N − 1 − p − l` typed bits
  have hag : ∀ r, r ≤ N - 1 - p → Agr r (zs (N - 1 - p - r)) (zs (N - 1 - r)) := by
    intro r
    induction r with
    | zero =>
      intro _
      have e : N - 1 - 0 = N - 1 - p - 0 + p := by omega
      rw [e]
      exact child_agr (hstep _ (by omega)) (by have := hstep (N - 1 - p - 0 + p) (by omega); rwa [hper _ (by omega)] at this)
        (Or.inl rfl)
    | succ r ih =>
      intro hr
      have ih := ih (by omega)
      have e1 : N - 1 - p - r = (N - 1 - p - (r + 1)) + 1 := by omega
      have e2 : N - 1 - r = (N - 1 - p - (r + 1) + p) + 1 := by omega
      have e3 : N - 1 - (r + 1) = N - 1 - p - (r + 1) + p := by omega
      rw [e1, e2] at ih
      rw [e3]
      exact child_agr (hstep _ (by omega)) (by have := hstep (N - 1 - p - (r + 1) + p) (by omega); rwa [hper _ (by omega)] at this)
        (Or.inr (by simpa using ih))
  have h := hag (N - 1 - p) le_rfl
  rw [show N - 1 - p - (N - 1 - p) = 0 by omega, show N - 1 - (N - 1 - p) = p by omega, h0] at h
  have hm := chain_desc f p zs (fun l hl => hstep l (by omega))
  rw [h0] at hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  exact core hiso hz hp1 hp hj h.1.symm (by
    rw [show dp p - p = N - 1 - p by omega]; exact h.2.symm)

end Kol.IS
