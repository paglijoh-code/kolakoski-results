import KolakoskiCore.Theorems

/-!
# Records, upward roles and the counting core

A depth-`n` record is a key `y` (a string `c :: ts` of length `n + 1`) with an offset `o < L_n(y)`.
Going up one level, a record takes one of three roles:
* `S`: `y ↦ 1y`, same offset (the singleton);
* `F`: `y ↦ 2y`, same offset (first child of a double);
* `Z`: `y ↦ 2T⁻¹y`, offset shifted by `L(T⁻¹y)` (second child of a double).
Here `T = B` on keys (`Bty`), as the note says (`B(c,t) = (c, g_c t) = T(c,t)`).
Roles are listed bottom first: `enc c [ρ₁, …, ρₙ]` starts from the letter `c` at depth 0.
-/

namespace Kol

open List

/-! ### `W`, `L` on keys written as one string -/

/-- `W` on a key `c :: ts`. -/
def Wty : List Bool → List Bool
  | [] => []
  | c :: ts => W c ts

/-- `L_n(y) = |W_n(y)|`. -/
def Lty (y : List Bool) : ℕ := (Wty y).length

/-- Sum of the letter values of a word (`Σ_{c ∈ w} c`). -/
def valsum (w : List Bool) : ℕ := (w.map val).sum

lemma length_E (b : Bool) (w : List Bool) : (E b w).length = valsum w := by
  induction w generalizing b with
  | nil => simp [valsum]
  | cons x w ih => simp [valsum, ih]

lemma Wty_false {y : List Bool} (hy : y ≠ []) : Wty (false :: y) = Wty y := by
  cases y with
  | nil => exact absurd rfl hy
  | cons c ts => exact split_one c ts

lemma Wty_true {y : List Bool} (hy : y ≠ []) : Wty (true :: y) = Wty y ++ Wty (Bty y) := by
  cases y with
  | nil => exact absurd rfl hy
  | cons c ts => exact split_two c ts

lemma Lty_false {y : List Bool} (hy : y ≠ []) : Lty (false :: y) = Lty y := by
  simp [Lty, Wty_false hy]

lemma Lty_true {y : List Bool} (hy : y ≠ []) : Lty (true :: y) = Lty y + Lty (Bty y) := by
  simp [Lty, Wty_true hy]

lemma Lty_single (c : Bool) : Lty [c] = 1 := rfl

lemma Wty_snoc {z : List Bool} (hz : z ≠ []) (t : Bool) : Wty (z ++ [t]) = E t (Wty z) := by
  cases z with
  | nil => exact absurd rfl hz
  | cons c ts => simp [Wty, W, Wf_snoc]

lemma Lty_snoc {z : List Bool} (hz : z ≠ []) (t : Bool) : Lty (z ++ [t]) = valsum (Wty z) := by
  simp [Lty, Wty_snoc hz, length_E]

lemma length_Bty (y : List Bool) : (Bty y).length = y.length := by
  cases y with
  | nil => rfl
  | cons c ts => simp [Bty, B_length]

lemma Bty_ne_nil {y : List Bool} (hy : y ≠ []) : Bty y ≠ [] := by
  cases y with
  | nil => exact absurd rfl hy
  | cons c ts => simp [Bty]

lemma Btyinv_ne_nil {y : List Bool} (hy : y ≠ []) : Btyinv y ≠ [] := by
  cases y with
  | nil => exact absurd rfl hy
  | cons c ts => simp [Btyinv]

lemma Binv_take (c : Bool) (ts : List Bool) (k : ℕ) : (Binv c ts).take k = Binv c (ts.take k) := by
  unfold Binv
  generalize [c] = w
  induction ts generalizing w k with
  | nil => simp
  | cons t ts ih => cases k <;> simp [ih]

/-- `B⁻¹` (and `B`) on keys is triangular. -/
lemma Btyinv_take (y : List Bool) (k : ℕ) : (Btyinv y).take k = Btyinv (y.take k) := by
  cases y with
  | nil => simp [Btyinv]
  | cons c ts => cases k <;> simp [Btyinv, Binv_take]

/-! ### Roles and records -/

/-- The three upward roles. -/
inductive Role
  | S
  | F
  | Z
  deriving DecidableEq, Repr

/-- A record: key and offset. -/
abbrev Rec := List Bool × ℕ

/-- One upward step. -/
def up : Role → Rec → Rec
  | .S, (y, o) => (false :: y, o)
  | .F, (y, o) => (true :: y, o)
  | .Z, (y, o) => (true :: Btyinv y, Lty (Btyinv y) + o)

/-- Apply roles bottom first. -/
def upMany (ρ : List Role) (r : Rec) : Rec := ρ.foldl (fun r a => up a r) r

/-- The record of terminal letter `c` and roles `ρ` (bottom first). -/
def enc (c : Bool) (ρ : List Role) : Rec := upMany ρ ([c], 0)

/-- One downward step: the role taken and the record one level down. -/
def down : Rec → Role × Rec
  | (false :: y, o) => (.S, (y, o))
  | (true :: y, o) => if o < Lty y then (.F, (y, o)) else (.Z, (Bty y, o - Lty y))
  | ([], o) => (.S, ([], o))

/-- Decode a depth-`n` record into its terminal letter and roles (bottom first). -/
def dec : ℕ → Rec → Bool × List Role
  | 0, r => (r.1.headD false, [])
  | n + 1, r => ((dec n (down r).2).1, (dec n (down r).2).2 ++ [(down r).1])

/-- A valid depth-`n` record. -/
def Valid (n : ℕ) (r : Rec) : Prop := r.1.length = n + 1 ∧ r.2 < Lty r.1

lemma Valid.ne_nil {n : ℕ} {r : Rec} (h : Valid n r) : r.1 ≠ [] := by
  intro h'; have := h.1; rw [h'] at this; simp at this

lemma upMany_snoc (ρ : List Role) (a : Role) (r : Rec) :
    upMany (ρ ++ [a]) r = up a (upMany ρ r) := by
  simp [upMany]

lemma upMany_append (ρ σ : List Role) (r : Rec) :
    upMany (ρ ++ σ) r = upMany σ (upMany ρ r) := by
  simp [upMany]

lemma valid_up {n : ℕ} {r : Rec} (a : Role) (h : Valid n r) : Valid (n + 1) (up a r) := by
  obtain ⟨y, o⟩ := r
  have hne := h.ne_nil
  obtain ⟨hl, ho⟩ := h
  simp only at hl ho hne
  cases a
  · exact ⟨by simp [up, hl], by simp [up, Lty_false hne, ho]⟩
  · refine ⟨by simp [up, hl], ?_⟩
    simp only [up, Lty_true hne]; omega
  · refine ⟨by simp [up, length_Btyinv, hl], ?_⟩
    simp only [up, Lty_true (Btyinv_ne_nil hne), Bty_Btyinv]; omega

lemma down_up {n : ℕ} {r : Rec} (a : Role) (h : Valid n r) : down (up a r) = (a, r) := by
  obtain ⟨y, o⟩ := r
  obtain ⟨_, ho⟩ := h
  simp only at ho
  cases a
  · rfl
  · simp [up, down, ho]
  · simp [up, down, Bty_Btyinv]

lemma up_down {n : ℕ} {r : Rec} (h : Valid (n + 1) r) :
    up (down r).1 (down r).2 = r ∧ Valid n (down r).2 := by
  obtain ⟨y, o⟩ := r
  obtain ⟨hl, ho⟩ := h
  simp only at hl ho
  match y, hl, ho with
  | false :: y, hl, ho =>
    have hne : y ≠ [] := by rintro rfl; simp at hl
    rw [Lty_false hne] at ho
    exact ⟨rfl, show y.length = n + 1 by simpa using hl, ho⟩
  | true :: y, hl, ho =>
    have hne : y ≠ [] := by rintro rfl; simp at hl
    rw [Lty_true hne] at ho
    by_cases hoy : o < Lty y
    · simp only [down, hoy, ↓reduceIte]
      exact ⟨rfl, show y.length = n + 1 by simpa using hl, hoy⟩
    · simp only [down, hoy, ↓reduceIte, up, Btyinv_Bty]
      refine ⟨by simp; omega, ?_, ?_⟩
      · show (Bty y).length = n + 1
        rw [length_Bty]; simpa using hl
      · show o - Lty y < Lty (Bty y)
        omega

lemma valid_enc (c : Bool) (ρ : List Role) : Valid ρ.length (enc c ρ) := by
  induction ρ using List.reverseRecOn with
  | nil => exact ⟨rfl, show 0 < Lty [c] by rw [Lty_single]; exact Nat.one_pos⟩
  | append_singleton ρ a ih =>
    simpa [enc, upMany_snoc] using valid_up a ih

lemma dec_enc (c : Bool) (ρ : List Role) : dec ρ.length (enc c ρ) = (c, ρ) := by
  induction ρ using List.reverseRecOn with
  | nil => rfl
  | append_singleton ρ a ih =>
    have hv := valid_enc c ρ
    simp only [length_append, length_singleton, dec, enc, upMany_snoc]
    have h2 : upMany ρ ([c], 0) = enc c ρ := rfl
    rw [h2, down_up a hv]
    simp only [ih]

lemma enc_dec {n : ℕ} {r : Rec} (h : Valid n r) : enc (dec n r).1 (dec n r).2 = r := by
  induction n generalizing r with
  | zero =>
    obtain ⟨y, o⟩ := r
    obtain ⟨hl, ho⟩ := h
    match y, hl, ho with
    | [c], _, ho =>
      have : o = 0 := by simp [Lty_single] at ho; omega
      subst this; rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := up_down h
    simp only [dec, enc, upMany_snoc]
    have := ih h2
    simp only [enc] at this
    rw [this, h1]

lemma length_dec (n : ℕ) (r : Rec) : (dec n r).2.length = n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [dec, ih]

/-- **Part 1.2 (record encoding).** Depth-`n` records ↔ (terminal letter, `n` upward roles). -/
def recEquiv (n : ℕ) : Bool × {ρ : List Role // ρ.length = n} ≃ {r : Rec // Valid n r} where
  toFun p := ⟨enc p.1 p.2.1, by have := valid_enc p.1 p.2.1; rwa [p.2.2] at this⟩
  invFun r := ((dec n r.1).1, ⟨(dec n r.1).2, length_dec n r.1⟩)
  left_inv p := by
    obtain ⟨c, ρ, hρ⟩ := p
    subst hρ
    simp [dec_enc]
  right_inv r := by
    obtain ⟨r, hr⟩ := r
    simp [enc_dec hr]

/-! ### Enumerations -/

/-- All role lists of length `n`. -/
def allRoles : ℕ → List (List Role)
  | 0 => [[]]
  | n + 1 => [Role.S, Role.F, Role.Z].flatMap fun a => (allRoles n).map (a :: ·)

lemma mem_allRoles (n : ℕ) (ρ : List Role) : ρ ∈ allRoles n ↔ ρ.length = n := by
  induction n generalizing ρ with
  | zero => cases ρ <;> simp [allRoles]
  | succ n ih =>
    cases ρ with
    | nil => simp [allRoles]
    | cons a ρ => cases a <;> simp [allRoles, ih]

lemma nodup_allRoles (n : ℕ) : (allRoles n).Nodup := by
  induction n with
  | zero => simp [allRoles]
  | succ n ih =>
    simp only [allRoles, flatMap_cons, flatMap_nil, append_nil]
    have hm : ∀ a : Role, ((allRoles n).map (a :: ·)).Nodup :=
      fun a => ih.map (fun _ _ h => (cons.inj h).2)
    refine Nodup.append (hm _) (Nodup.append (hm _) (hm _) ?_) ?_
    · intro x h1 h2; simp only [mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; simp at h
    · intro x h1 h2; simp only [mem_map, mem_append] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp at h

lemma length_allRoles (n : ℕ) : (allRoles n).length = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allRoles, ih, pow_succ]; ring

/-- Splitting a role list into a first block and the rest. -/
lemma countP_allRoles_add (p : List Role → Bool) (a b : ℕ) :
    (allRoles (a + b)).countP p
      = ((allRoles a).map fun x => (allRoles b).countP fun z => p (x ++ z)).sum := by
  induction a generalizing p with
  | zero => simp [allRoles]
  | succ a ih =>
    rw [Nat.succ_add]
    simp [allRoles, countP_map, ih, Function.comp_def, flatMap_cons]

/-! ### Counting records with a given key property -/

/-- All (letter, role list) pairs of depth `n`. -/
def pairsF (n : ℕ) : Finset (Bool × List Role) := Finset.univ ×ˢ (allRoles n).toFinset

/-- All records whose key lies in `Y`. -/
def recF (Y : Finset (List Bool)) : Finset Rec :=
  Y.biUnion fun y => (Finset.range (Lty y)).image fun o => (y, o)

lemma mem_recF (Y : Finset (List Bool)) (r : Rec) : r ∈ recF Y ↔ r.1 ∈ Y ∧ r.2 < Lty r.1 := by
  obtain ⟨y, o⟩ := r
  simp only [recF, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨y', hy', o', ho', rfl, rfl⟩; exact ⟨hy', ho'⟩
  · rintro ⟨hy, ho⟩; exact ⟨y, hy, o, ho, rfl, rfl⟩

lemma card_recF (Y : Finset (List Bool)) : (recF Y).card = ∑ y ∈ Y, Lty y := by
  rw [recF, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
  · intro y _ y' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (Prod.mk.inj h).1.symm

lemma mem_pairsF (n : ℕ) (p : Bool × List Role) : p ∈ pairsF n ↔ p.2.length = n := by
  simp [pairsF, mem_allRoles]

/-- **Part 1.2 (counting form).** For any set `Y` of depth-`n` keys, the number of
(letter, roles) pairs whose record has key in `Y` is `Σ_{y ∈ Y} L_n(y)`. -/
theorem card_enc_mem (n : ℕ) (Y : Finset (List Bool)) (hY : ∀ y ∈ Y, y.length = n + 1) :
    ((pairsF n).filter fun p => (enc p.1 p.2).1 ∈ Y).card = ∑ y ∈ Y, Lty y := by
  rw [← card_recF]
  apply Finset.card_nbij' (fun p => enc p.1 p.2) (fun r => dec n r)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_pairsF] at hp
    rw [Finset.mem_coe, mem_recF]
    have := valid_enc p.1 p.2
    rw [hp.1] at this
    exact ⟨hp.2, this.2⟩
  · intro r hr
    rw [Finset.mem_coe, mem_recF] at hr
    have hv : Valid n r := ⟨hY _ hr.1, hr.2⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_pairsF, length_dec, true_and]
    rw [enc_dec hv]; exact hr.1
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_pairsF] at hp
    have := dec_enc p.1 p.2
    rw [hp.1] at this
    simp [this]
  · intro r hr
    rw [Finset.mem_coe, mem_recF] at hr
    exact enc_dec ⟨hY _ hr.1, hr.2⟩

lemma card_pairsF (n : ℕ) : (pairsF n).card = 2 * 3 ^ n := by
  simp [pairsF, Finset.card_product, List.toFinset_card_of_nodup (nodup_allRoles n),
    length_allRoles]

/-- All depth-`n` keys. -/
def keysF (n : ℕ) : Finset (List Bool) := (allLists (n + 1)).toFinset

lemma mem_keysF (n : ℕ) (y : List Bool) : y ∈ keysF n ↔ y.length = n + 1 := by
  simp [keysF, mem_allLists]

/-- **Part 1.2.** The fair count of depth-`n` records is `2·3ⁿ`, i.e. `Σ_y L_n(y) = 2·3ⁿ`. -/
theorem sum_Lty (n : ℕ) : ∑ y ∈ keysF n, Lty y = 2 * 3 ^ n := by
  rw [← card_enc_mem n (keysF n) (fun y hy => (mem_keysF n y).1 hy), ← card_pairsF]
  congr 1
  apply Finset.filter_true_of_mem
  intro p hp
  rw [mem_pairsF] at hp
  rw [mem_keysF, ← hp]
  exact (valid_enc p.1 p.2).1

/-! ### Part 1.3: block triangularity -/

/-- After `H` upward roles, the first `H` symbols of the key depend only on those roles. -/
theorem take_upMany (b : List Role) (r r' : Rec) :
    (upMany b r).1.take b.length = (upMany b r').1.take b.length := by
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton b a ih =>
    simp only [upMany_snoc, length_append, length_singleton]
    generalize upMany b r = R at ih ⊢
    generalize upMany b r' = R' at ih ⊢
    obtain ⟨y, o⟩ := R
    obtain ⟨y', o'⟩ := R'
    simp only at ih
    cases a <;> simp [up, take_succ_cons, ih, Btyinv_take]

/-- The depth-`h` key prefix produced by a block of `h + 1` roles. -/
def pat (h : ℕ) (b : List Role) : List Bool := (enc false b).1.take (h + 1)

lemma pat_eq (h : ℕ) (b : List Role) (hb : b.length = h + 1) (r : Rec) :
    pat h b = (upMany b r).1.take (h + 1) := by
  rw [pat, enc, ← hb, take_upMany]

lemma length_pat (h : ℕ) (b : List Role) (hb : b.length = h + 1) : (pat h b).length = h + 1 := by
  have := (valid_enc false b).1
  rw [pat, length_take, this, hb]; omega

/-- **Part 1.3 (count).** For a set `Z` of depth-`h` keys, the number of role blocks of length
`H = h + 1` whose key prefix lies in `Z` is `Σ_{z ∈ Z} Σ_{c ∈ W_h(z)} c`, i.e. `q·3^H`. -/
theorem card_blocks_in (h : ℕ) (Z : Finset (List Bool)) (hZ : ∀ z ∈ Z, z.length = h + 1) :
    ((allRoles (h + 1)).filter fun b => decide (pat h b ∈ Z)).toFinset.card
      = ∑ z ∈ Z, valsum (Wty z) := by
  -- the keys of length h+2 whose first h+1 symbols lie in Z
  set Y := Z.biUnion fun z => ({z ++ [false], z ++ [true]} : Finset (List Bool)) with hYdef
  have hY : ∀ y ∈ Y, y.length = h + 1 + 1 := by
    intro y hy
    simp only [hYdef, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hy
    obtain ⟨z, hz, rfl | rfl⟩ := hy <;> simp [hZ z hz]
  have key := card_enc_mem (h + 1) Y hY
  -- left side: the condition does not depend on the letter
  have hL : ((pairsF (h + 1)).filter fun p => (enc p.1 p.2).1 ∈ Y)
      = Finset.univ ×ˢ ((allRoles (h + 1)).filter fun b => decide (pat h b ∈ Z)).toFinset := by
    ext ⟨c, b⟩
    simp only [Finset.mem_filter, pairsF, Finset.mem_product, Finset.mem_univ, true_and,
      List.mem_toFinset, mem_allRoles, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hb, hy⟩
      refine ⟨hb, ?_⟩
      simp only [hYdef, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hy
      obtain ⟨z, hz, hz'⟩ := hy
      rw [pat_eq h b hb ([c], 0)]
      have : (upMany b ([c], 0)).1 = (enc c b).1 := rfl
      rw [this]
      rcases hz' with h' | h' <;> rw [h'] <;> simpa [hZ z hz] using hz
    · rintro ⟨hb, hz⟩
      refine ⟨hb, ?_⟩
      rw [pat_eq h b hb ([c], 0)] at hz
      have hlen := (valid_enc c b).1
      rw [hb] at hlen
      simp only [hYdef, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨_, hz, ?_⟩
      have hsplit := (take_append_drop (h + 1) (enc c b).1).symm
      have hd : (drop (h + 1) (enc c b).1).length = 1 := by simp [hlen]
      obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 hd
      change (enc c b).1 = _ ∨ (enc c b).1 = _
      rw [hsplit, ht]
      cases t <;> simp [upMany, enc]
  rw [hL, Finset.card_product, Finset.card_univ, Fintype.card_bool] at key
  -- right side: Σ over the two extensions
  have hR : ∑ y ∈ Y, Lty y = ∑ z ∈ Z, 2 * valsum (Wty z) := by
    rw [hYdef, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun z hz => ?_
      have hne : z ≠ [] := by intro h'; have := hZ z hz; rw [h'] at this; simp at this
      rw [Finset.sum_pair (by simp), Lty_snoc hne, Lty_snoc hne]; ring
    · intro z _ z' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply hne
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        exact (List.append_inj' h rfl).1
  rw [hR, ← Finset.mul_sum] at key
  omega

/-- `Q ≤ 3^H`, i.e. `q ≤ 1`, so `3^H − Q` in `ℕ` is the true difference. -/
lemma Q_le (h : ℕ) (Z : Finset (List Bool)) (hZ : ∀ z ∈ Z, z.length = h + 1) :
    ∑ z ∈ Z, valsum (Wty z) ≤ 3 ^ (h + 1) := by
  rw [← card_blocks_in h Z hZ, List.toFinset_card_of_nodup ((nodup_allRoles _).filter _),
    ← length_allRoles (h + 1)]
  exact length_filter_le _ _

/-! ### Part 1.4 (abstract core): blocks that avoid `Z` -/

/-- A role list is good if each successive block of `h + 1` roles (bottom first) avoids `bad`. -/
def goodB (bad : List Role → Bool) (h : ℕ) (ρ : List Role) : Bool :=
  if h + 1 ≤ ρ.length then !bad (ρ.take (h + 1)) && goodB bad h (ρ.drop (h + 1)) else true
termination_by ρ.length
decreasing_by simp; omega

lemma goodB_append (bad : List Role → Bool) (h : ℕ) (b ρ : List Role) (hb : b.length = h + 1) :
    goodB bad h (b ++ ρ) = (!bad b && goodB bad h ρ) := by
  rw [goodB]
  have h1 : h + 1 ≤ (b ++ ρ).length := by simp [hb]
  have h2 : (b ++ ρ).take (h + 1) = b := by rw [← hb]; simp
  have h3 : (b ++ ρ).drop (h + 1) = ρ := by rw [← hb]; simp
  simp only [h1, ↓reduceIte, h2, h3]

lemma goodB_short (bad : List Role → Bool) (h : ℕ) (ρ : List Role) (hρ : ρ.length < h + 1) :
    goodB bad h ρ = true := by
  rw [goodB]; simp [show ¬ h + 1 ≤ ρ.length by omega]

/-- Number of good role lists of length `n`: `g^⌊n/H⌋ · 3^(n mod H)`. -/
theorem countP_goodB (bad : List Role → Bool) (h n : ℕ) :
    (allRoles n).countP (goodB bad h)
      = ((allRoles (h + 1)).countP fun b => !bad b) ^ (n / (h + 1)) * 3 ^ (n % (h + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < h + 1
    · rw [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn, pow_zero, one_mul, ← length_allRoles]
      rw [countP_eq_length]
      intro ρ hρ
      rw [mem_allRoles] at hρ
      exact goodB_short bad h ρ (hρ ▸ hn)
    · obtain ⟨m, rfl⟩ : ∃ m, n = (h + 1) + m := ⟨n - (h + 1), by omega⟩
      rw [countP_allRoles_add]
      have hsum : ((allRoles (h + 1)).map fun x =>
            (allRoles m).countP fun z => goodB bad h (x ++ z))
          = (allRoles (h + 1)).map fun x =>
            (if bad x then 0 else 1) * (allRoles m).countP (goodB bad h) := by
        apply map_congr_left
        intro x hx
        rw [mem_allRoles] at hx
        simp only [goodB_append bad h x _ hx]
        cases bad x <;> simp
      rw [hsum, ih m (by omega), sum_map_mul_right]
      have hc : ∀ l : List (List Role), (l.map fun x => if bad x = true then 0 else 1).sum
          = l.countP fun b => !bad b := by
        intro l
        induction l with
        | nil => rfl
        | cons x l ihl => cases hx : bad x <;> simp [hx, ihl] <;> omega
      rw [hc]
      have : (h + 1 + m) / (h + 1) = m / (h + 1) + 1 := by
        rw [add_comm, Nat.add_div_right _ (Nat.succ_pos h)]
      rw [this, Nat.add_mod_left, pow_succ]; ring

/-! ### Descendants -/

/-- Depth-`(n - m)` descendant keys of a depth-`n` key, with multiplicity. -/
def descM : ℕ → List Bool → List (List Bool)
  | 0, y => [y]
  | m + 1, y => (constituents y).flatMap (descM m)

lemma mem_constituents_up (a : Role) (r : Rec) (hr : r.1 ≠ []) : r.1 ∈ constituents (up a r).1 := by
  obtain ⟨y, o⟩ := r
  simp only at hr
  obtain ⟨c, ts, rfl⟩ : ∃ c ts, y = c :: ts := by
    cases y with
    | nil => exact absurd rfl hr
    | cons c ts => exact ⟨c, ts, rfl⟩
  cases a
  · simp [up, constituents]
  · simp [up, constituents]
  · have : Btyinv (c :: ts) = c :: Binv c ts := rfl
    simp [up, constituents, this, Bty, B_Binv]

lemma upMany_ne_nil (σ : List Role) (r : Rec) (hr : r.1 ≠ []) : (upMany σ r).1 ≠ [] := by
  induction σ using List.reverseRecOn with
  | nil => exact hr
  | append_singleton σ a _ => rw [upMany_snoc]; cases a <;> simp [up]

lemma mem_descM_upMany (σ : List Role) (r : Rec) (hr : r.1 ≠ []) :
    r.1 ∈ descM σ.length (upMany σ r).1 := by
  induction σ using List.reverseRecOn with
  | nil => simp [upMany, descM]
  | append_singleton σ a ih =>
    rw [upMany_snoc, length_append, length_singleton, descM, mem_flatMap]
    exact ⟨_, mem_constituents_up a _ (upMany_ne_nil σ r hr), ih⟩

/-- Good role lists from good keys: if every depth-`jH` descendant of the final key avoids `Z`
in its first `H` symbols, the decoded roles are good. -/
lemma goodB_of_desc (h : ℕ) (Z : Finset (List Bool)) (ρ : List Role) (r : Rec) (hr : r.1 ≠ [])
    (hgood : ∀ k, h + 1 ≤ k → k ≤ ρ.length → (h + 1) ∣ k →
      (upMany (ρ.take k) r).1.take (h + 1) ∉ Z) :
    goodB (fun b => decide (pat h b ∈ Z)) h ρ = true := by
  induction hlen : ρ.length using Nat.strong_induction_on generalizing ρ r with
  | _ N ihN =>
    have ih : ∀ ρ' : List Role, ρ'.length < ρ.length → ∀ r' : Rec, r'.1 ≠ [] →
        (∀ k, h + 1 ≤ k → k ≤ ρ'.length → (h + 1) ∣ k →
          (upMany (ρ'.take k) r').1.take (h + 1) ∉ Z) →
        goodB (fun b => decide (pat h b ∈ Z)) h ρ' = true :=
      fun ρ' hρ' r' hr' hg' => ihN _ (hlen ▸ hρ') ρ' r' hr' hg' rfl
    by_cases hl : h + 1 ≤ ρ.length
    · have hsplit := (take_append_drop (h + 1) ρ).symm
      have hb : (ρ.take (h + 1)).length = h + 1 := by simp; omega
      rw [hsplit, goodB_append _ h _ _ hb]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨?_, ?_⟩
      · rw [pat_eq h _ hb r]
        have := hgood (h + 1) le_rfl hl dvd_rfl
        exact this
      · apply ih (ρ.drop (h + 1)) (by simp; omega) (upMany (ρ.take (h + 1)) r)
          (upMany_ne_nil _ r hr)
        intro k hk1 hk2 hk3
        have := hgood (h + 1 + k) (by omega) (by simp at hk2; omega) (dvd_add dvd_rfl hk3)
        rwa [List.take_add (l := ρ), upMany_append] at this
    · rw [goodB_short _ h ρ (by omega)]

/-- **Part 1.4 (abstract finite form of (19)).** Let `Z` be a set of depth-`h` keys, `H = h + 1`,
`Q = Σ_{z∈Z} Σ_{c∈W_h(z)} c`. If every depth-`jH` descendant (`1 ≤ j`, `jH ≤ n`) of every key in
`Y` avoids `Z` in its first `H` symbols, then `Σ_{y ∈ Y} L_n(y) ≤ 2·(3^H − Q)^⌊n/H⌋·3^(n mod H)`,
i.e. `≤ 2·3ⁿ·(1 − q)^⌊n/H⌋`. -/
theorem mass_bound (h n : ℕ) (Z : Finset (List Bool)) (hZ : ∀ z ∈ Z, z.length = h + 1)
    (Y : Finset (List Bool)) (hY : ∀ y ∈ Y, y.length = n + 1)
    (hgood : ∀ y ∈ Y, ∀ m, m + (h + 1) ≤ n → (h + 1) ∣ (n - m) →
      ∀ y' ∈ descM m y, y'.take (h + 1) ∉ Z) :
    ∑ y ∈ Y, Lty y ≤ 2 * (3 ^ (h + 1) - ∑ z ∈ Z, valsum (Wty z)) ^ (n / (h + 1)) * 3 ^ (n % (h + 1)) := by
  set bad : List Role → Bool := fun b => decide (pat h b ∈ Z)
  -- records with key in Y inject into good pairs
  have hinj : (recF Y).card ≤
      ((Finset.univ : Finset Bool) ×ˢ (((allRoles n).filter (goodB bad h)).toFinset)).card := by
    apply Finset.card_le_card_of_injOn (fun r => dec n r)
    · intro r hr
      rw [Finset.mem_coe, mem_recF] at hr
      have hv : Valid n r := ⟨hY _ hr.1, hr.2⟩
      have hed := enc_dec hv
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [List.mem_toFinset, List.mem_filter, mem_allRoles]
      refine ⟨length_dec n r, ?_⟩
      apply goodB_of_desc h Z _ ([(dec n r).1], 0) (by simp)
      intro k hk1 hk2 hk3
      rw [length_dec] at hk2
      -- the intermediate record at depth k is a descendant of the final key
      set ρ := (dec n r).2
      have hρ : ρ.length = n := length_dec n r
      have hfull : upMany (ρ.drop k) (upMany (ρ.take k) ([(dec n r).1], 0)) = r := by
        rw [← upMany_append, take_append_drop]; exact hed
      have hmem := mem_descM_upMany (ρ.drop k) (upMany (ρ.take k) ([(dec n r).1], 0))
        (upMany_ne_nil _ _ (by simp))
      rw [hfull, length_drop, hρ] at hmem
      exact hgood r.1 hr.1 (n - k) (by omega) (by rwa [Nat.sub_sub_self hk2]) _ hmem
    · intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_coe, mem_recF] at hr1 hr2
      rw [← enc_dec (⟨hY _ hr1.1, hr1.2⟩ : Valid n r1), ← enc_dec (⟨hY _ hr2.1, hr2.2⟩ : Valid n r2)]
      simp only at heq
      rw [heq]
  rw [card_recF, Finset.card_product, Finset.card_univ, Fintype.card_bool] at hinj
  have hcnt : (((allRoles n).filter (goodB bad h)).toFinset).card
      = (allRoles n).countP (goodB bad h) := by
    rw [List.toFinset_card_of_nodup ((nodup_allRoles n).filter _), countP_eq_length_filter]
  have hg : (allRoles (h + 1)).countP (fun b => !bad b)
      = 3 ^ (h + 1) - ∑ z ∈ Z, valsum (Wty z) := by
    have h1 := card_blocks_in h Z hZ
    rw [List.toFinset_card_of_nodup ((nodup_allRoles _).filter _),
      ← countP_eq_length_filter] at h1
    have h2 := length_eq_countP_add_countP (fun b => decide (pat h b ∈ Z)) (l := allRoles (h + 1))
    rw [length_allRoles] at h2
    have h3 : (allRoles (h + 1)).countP (fun b => !bad b)
        = (allRoles (h + 1)).countP (fun b => decide ¬ (decide (pat h b ∈ Z)) = true) := by
      congr 1
    omega
  rw [hcnt, countP_goodB, hg] at hinj
  linarith

end Kol
