import RetRay
import KolakoskiCore.DekkingAnchor
import Mathlib.Order.WellQuasiOrder

/-!
# The depth criterion for Conjecture A

A *marked step* expands an infinite word with a given first letter `u` and deletes the first letter
of the result if the mark `i` is set, which is allowed only when the word begins with 2.
`MarkedTest k` says that some `k` marked steps turn some eventually periodic word `ABBB⋯` into a
word that satisfies the two inequalities.

* `depth_criterion`: `ConjectureA` holds if and only if `MarkedTest k` holds for every `k ≥ 1`.
* `marked_test_iff`, `not_marked_test_iff`: each test, and its failure, has a finite certificate.
* `decideTest`: hence a program that decides `MarkedTest k` for given `k`.
-/

namespace Kol.Ret
open List

/-! ### Marked steps -/

/-- One marked step: expand with first letter `u`, then drop the first letter if `i` is set. -/
def mstep (p : Bool × Bool) (s : ℕ → Bool) : ℕ → Bool := fun n => img [p.1] s (n + p.2.toNat)

/-- The result of several marked steps, the head of the list first. -/
def outI : List (Bool × Bool) → (ℕ → Bool) → ℕ → Bool
  | [], s => s
  | p :: l, s => outI l (mstep p s)

/-- A mark is allowed only on a word that begins with 2. -/
def LegI : List (Bool × Bool) → (ℕ → Bool) → Prop
  | [], _ => True
  | p :: l, s => (p.2 = true → s 0 = true) ∧ LegI l (mstep p s)

/-- The infinite word `ABBB⋯`. -/
def per (A B : List Bool) (n : ℕ) : Bool :=
  if n < A.length then A.getD n false else B.getD ((n - A.length) % B.length) false

/-- The marked test at depth `k`. -/
def MarkedTest (k : ℕ) : Prop := ∃ l : List (Bool × Bool), l.length = k ∧ ∃ A B : List Bool,
  B ≠ [] ∧ LegI l (per A B) ∧ Balanced (outI l (per A B))

/-! ### The same on finite words -/

/-- One marked step on a finite word. -/
def mst (p : Bool × Bool) (w : List Bool) : List Bool := (ex p.1 w).drop p.2.toNat

/-- Several marked steps on a finite word. -/
def outs : List (Bool × Bool) → List Bool → List Bool
  | [], w => w
  | p :: l, w => outs l (mst p w)

/-- All marks are allowed. -/
def Leg : List (Bool × Bool) → List Bool → Prop
  | [], _ => True
  | p :: l, w => (p.2 = true → w.head? = some true) ∧ Leg l (mst p w)

/-- The letters of the next runs in all expansions, after a word has been read. -/
def st : List (Bool × Bool) → List Bool → List Bool
  | [], _ => []
  | p :: l, w => (p.1 ^^ w.length.bodd) :: st l (mst p w)

/-- The same for expansions without marks. -/
def sh : List Bool → List Bool → List Bool
  | [], _ => []
  | c :: α, w => (c ^^ w.length.bodd) :: sh α (ex c w)

lemma exs_app (α w z : List Bool) : exs α (w ++ z) = exs α w ++ exs (sh α w) z := by
  induction α generalizing w z with
  | nil => rfl
  | cons c α ih => rw [exs, ex_append, ih]; rfl

lemma sh_app (α w z : List Bool) : sh α (w ++ z) = sh (sh α w) z := by
  induction α generalizing w z with
  | nil => rfl
  | cons c α ih =>
    rw [sh, ex_append, ih, sh, sh, length_append, Nat.bodd_add, Bool.xor_assoc]

lemma mst_app (p : Bool × Bool) {w : List Bool} (hw : w ≠ []) (z : List Bool) :
    mst p (w ++ z) = mst p w ++ ex (p.1 ^^ w.length.bodd) z := by
  have h1 := le_length_ex p.1 w
  have h2 := length_pos_iff.mpr hw
  have h3 := Bool.toNat_le p.2
  rw [mst, ex_append, drop_append_of_le_length (by omega)]; rfl

lemma le_length_mst {p : Bool × Bool} {w : List Bool} (h : p.2 = true → w.head? = some true) :
    w.length ≤ (mst p w).length := by
  obtain ⟨u, i⟩ := p
  cases i
  · simpa [mst] using le_length_ex u w
  · have := h rfl
    cases w with
    | nil => simp at this
    | cons x w =>
      obtain rfl : x = true := by simpa using this
      have := le_length_ex (!u) w
      simp only [mst, ex, Bool.toNat_true, drop_one, tail_cons, length_cons]; omega

lemma mst_ne {p : Bool × Bool} {w : List Bool} (h : p.2 = true → w.head? = some true)
    (hw : w ≠ []) : mst p w ≠ [] := by
  have h1 := le_length_mst h
  have h2 := length_pos_iff.mpr hw
  exact length_pos_iff.mp (by omega)

lemma le_length_outs {l : List (Bool × Bool)} {w : List Bool} (h : Leg l w) :
    w.length ≤ (outs l w).length := by
  induction l generalizing w with
  | nil => exact le_rfl
  | cons p l ih => exact (le_length_mst h.1).trans (ih h.2)

lemma outs_app {l : List (Bool × Bool)} {w : List Bool} (h : Leg l w) (hw : w ≠ [])
    (z : List Bool) : outs l (w ++ z) = outs l w ++ exs (st l w) z := by
  induction l generalizing w z with
  | nil => rfl
  | cons p l ih => rw [outs, mst_app p hw, ih h.2 (mst_ne h.1 hw)]; rfl

lemma st_app {l : List (Bool × Bool)} {w : List Bool} (h : Leg l w) (hw : w ≠ [])
    (z : List Bool) : st l (w ++ z) = sh (st l w) z := by
  induction l generalizing w z with
  | nil => rfl
  | cons p l ih =>
    rw [st, mst_app p hw, ih h.2 (mst_ne h.1 hw), st, sh, length_append, Nat.bodd_add,
      Bool.xor_assoc]

lemma leg_app {l : List (Bool × Bool)} {w : List Bool} (hw : w ≠ []) (z : List Bool) :
    Leg l (w ++ z) ↔ Leg l w := by
  induction l generalizing w z with
  | nil => exact Iff.rfl
  | cons p l ih =>
    have e : (w ++ z).head? = w.head? := by cases w with
      | nil => exact absurd rfl hw
      | cons x w => rfl
    rw [Leg, Leg, e]
    refine and_congr_right fun h => ?_
    rw [mst_app p hw, ih (mst_ne h hw)]

lemma length_st (l : List (Bool × Bool)) (w : List Bool) : (st l w).length = l.length := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih => simp [st, ih]

lemma outs_append (l l' : List (Bool × Bool)) (w : List Bool) :
    outs (l ++ l') w = outs l' (outs l w) := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih => exact ih _

lemma st_append (l l' : List (Bool × Bool)) (w : List Bool) :
    st (l ++ l') w = st l w ++ st l' (outs l w) := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih => rw [cons_append, st, ih]; rfl

lemma leg_append (l l' : List (Bool × Bool)) (w : List Bool) :
    Leg (l ++ l') w ↔ Leg l w ∧ Leg l' (outs l w) := by
  induction l generalizing w with
  | nil => simp [Leg, outs]
  | cons p l ih => rw [cons_append, Leg, ih, Leg, outs, and_assoc]

lemma outI_append (l l' : List (Bool × Bool)) (s : ℕ → Bool) :
    outI (l ++ l') s = outI l' (outI l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih => exact ih _

lemma legI_append (l l' : List (Bool × Bool)) (s : ℕ → Bool) :
    LegI (l ++ l') s ↔ LegI l s ∧ LegI l' (outI l s) := by
  induction l generalizing s with
  | nil => simp [LegI, outI]
  | cons p l ih => rw [cons_append, LegI, ih, LegI, outI, and_assoc]

/-- The four expansions from `t` to `v`. -/
def F4 : List (Bool × Bool) := [(false, false), (false, false), (false, false), (false, false)]

lemma outs_F4 (l : List (Bool × Bool)) (w : List Bool) :
    outs (l ++ F4) w = exs [false, false, false, false] (outs l w) := by
  rw [outs_append]; rfl

lemma leg_F4 {l : List (Bool × Bool)} {w : List Bool} : Leg (l ++ F4) w ↔ Leg l w := by
  rw [leg_append]; simp [F4, Leg]

/-! ### Prefixes of infinite words -/

lemma pf_add (t : ℕ → Bool) (m n : ℕ) : pf t (m + n) = pf t m ++ pf (fun j => t (m + j)) n := by
  simp only [pf, range_add, map_append, map_map]; rfl

lemma drop_pf (t : ℕ → Bool) (i n : ℕ) : (pf t n).drop i = pf (fun j => t (j + i)) (n - i) := by
  rcases le_total n i with h | h
  · rw [drop_of_length_le (by simpa using h), Nat.sub_eq_zero_of_le h]; rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pf_add, drop_left' (by simp), Nat.add_sub_cancel_left]
    simp only [add_comm]

lemma pf_head (s : ℕ → Bool) {n : ℕ} (h : 1 ≤ n) : (pf s n).head? = some (s 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pf_add]; simp [pf]

lemma mst_pf (p : Bool × Bool) (s : ℕ → Bool) (n : ℕ) :
    mst p (pf s n) = pf (mstep p s) (mst p (pf s n)).length := by
  have h : mst p (pf s n) = pf (mstep p s) ((exs [p.1] (pf s n)).length - p.2.toNat) := by
    change (exs [p.1] (pf s n)).drop _ = _
    conv_lhs => rw [exs_pf, drop_pf]
    rfl
  rw [h, length_pf]

lemma leg_pf {l : List (Bool × Bool)} {s : ℕ → Bool} {n : ℕ} (hn : 1 ≤ n) :
    Leg l (pf s n) ↔ LegI l s := by
  induction l generalizing s n with
  | nil => exact Iff.rfl
  | cons p l ih =>
    rw [Leg, LegI, pf_head s hn, Option.some.injEq]
    refine and_congr_right fun h => ?_
    have h1 := le_length_mst (p := p) (w := pf s n) (by rwa [pf_head s hn, Option.some.injEq])
    rw [length_pf] at h1
    rw [mst_pf]; exact ih (by omega)

lemma outs_pf (l : List (Bool × Bool)) (s : ℕ → Bool) (n : ℕ) :
    outs l (pf s n) = pf (outI l s) (outs l (pf s n)).length := by
  induction l generalizing s n with
  | nil => simp [outs, outI]
  | cons p l ih => rw [outs, mst_pf]; exact ih _ _

lemma outs_F4_pf (l : List (Bool × Bool)) (s : ℕ → Bool) (n : ℕ) :
    outs (l ++ F4) (pf s n) = pf (v4 (outI l s)) (outs (l ++ F4) (pf s n)).length := by
  rw [outs_F4, outs_pf l s n]; exact exs_pf _ _ _

/-- `m` copies of a word. -/
def rpt (B : List Bool) (m : ℕ) : List Bool := (replicate m B).flatten

lemma rpt_succ (B : List Bool) (m : ℕ) : rpt B (m + 1) = B ++ rpt B m := by
  simp [rpt, replicate_succ]

lemma rpt_succ' (B : List Bool) (m : ℕ) : rpt B (m + 1) = rpt B m ++ B := by
  simp [rpt, replicate_succ']

lemma length_rpt (B : List Bool) (m : ℕ) : (rpt B m).length = m * B.length := by
  simp [rpt]

lemma pf_per (A : List Bool) {B : List Bool} (hB : B ≠ []) (m : ℕ) :
    pf (per A B) (A.length + m * B.length) = A ++ rpt B m := by
  have hb := length_pos_iff.mpr hB
  induction m with
  | zero =>
    rw [zero_mul, add_zero]
    refine ext_getElem (by simp [rpt]) fun i h1 _ => ?_
    have h : i < A.length := by simpa using h1
    simp [pf, per, h, rpt]
  | succ m ih =>
    rw [add_mul, one_mul, ← add_assoc, pf_add, ih, rpt_succ', ← append_assoc]
    congr 1
    refine ext_getElem (by simp) fun i h1 _ => ?_
    have h : i < B.length := by simpa using h1
    have e : (A.length + m * B.length + i - A.length) % B.length = i := by
      rw [show A.length + m * B.length + i - A.length = i + m * B.length by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
    have h' : ¬ A.length + m * B.length + i < A.length := by omega
    simp only [pf, getElem_map, getElem_range, per, h', ite_false, e]
    exact (getD_eq_getElem _ _ h)

/-! ### Finite certificates -/

/-- The two inequalities on what has been written so far. -/
def Ok (l : List (Bool × Bool)) (w : List Bool) : Prop :=
  (∀ r ≤ (outs l w).length, 1 ≤ r → 0 < hh ((outs l w).take r)) ∧
    ∀ r ≤ (outs (l ++ F4) w).length, 4 ≤ r → hh ((outs (l ++ F4) w).take r) ≤ 0

/-- After `A` and after `AB` all expansions are at the same letters, and neither height has got
closer to its bound. -/
def Cyc (l : List (Bool × Bool)) (A B : List Bool) : Prop :=
  4 ≤ A.length ∧ B ≠ [] ∧ Leg l A ∧ st (l ++ F4) (A ++ B) = st (l ++ F4) A ∧ Ok l (A ++ B) ∧
    hh (outs l A) ≤ hh (outs l (A ++ B)) ∧
      hh (outs (l ++ F4) (A ++ B)) ≤ hh (outs (l ++ F4) A)

lemma exs_rpt {σ B : List Bool} (h : sh σ B = σ) (m : ℕ) :
    exs σ (rpt B m) = rpt (exs σ B) m := by
  induction m with
  | zero =>
    have : ∀ α : List Bool, exs α [] = [] := by
      intro α; induction α with
      | nil => rfl
      | cons c α ih => exact ih
    exact this σ
  | succ m ih => rw [rpt_succ, exs_app, h, ih, rpt_succ]

lemma hh_rpt (Y : List Bool) (m : ℕ) : hh (rpt Y m) = m * hh Y := by
  induction m with
  | zero => simp [rpt, hh]
  | succ m ih => rw [rpt_succ', hh_append, ih]; push_cast; ring

/-- If a block does not lower the height, repeating it keeps the lower bound. -/
lemma repeat_bound {σ c : ℤ} {r0 : ℕ} {X Y : List Bool} (h0 : r0 ≤ X.length)
    (hY : 0 ≤ σ * hh Y)
    (h : ∀ r ≤ (X ++ Y).length, r0 ≤ r → c ≤ σ * hh ((X ++ Y).take r)) (m : ℕ) :
    ∀ r ≤ (X ++ rpt Y m).length, r0 ≤ r → c ≤ σ * hh ((X ++ rpt Y m).take r) := by
  induction m with
  | zero =>
    intro r hr h1
    have e : X ++ rpt Y 0 = X := by simp [rpt]
    rw [e] at hr ⊢
    have := h r (by rw [length_append]; omega) h1
    rwa [take_append_of_le_length hr] at this
  | succ m ih =>
    intro r hr h1
    rw [rpt_succ', ← append_assoc] at hr ⊢
    rcases le_total r (X ++ rpt Y m).length with h2 | h2
    · rw [take_append_of_le_length h2]; exact ih r h2 h1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [length_append (bs := Y)] at hr
      have h3 := h (X.length + j) (by rw [length_append]; omega) (by omega)
      rw [take_length_add_append, hh_append] at h3 ⊢
      rw [hh_append, hh_rpt]
      have h4 : 0 ≤ (m : ℤ) * (σ * hh Y) := mul_nonneg (Int.natCast_nonneg m) hY
      linarith [show σ * (hh X + m * hh Y + hh (Y.take j)) =
        σ * (hh X + hh (Y.take j)) + m * (σ * hh Y) by ring]

/-- A finite certificate gives a periodic witness. -/
theorem cyc_sound {l : List (Bool × Bool)} {A B : List Bool} (h : Cyc l A B) :
    LegI l (per A B) ∧ Balanced (outI l (per A B)) := by
  obtain ⟨h4, hB, hl, hs, ⟨o1, o2⟩, g1, g2⟩ := h
  have hA : A ≠ [] := length_pos_iff.mp (by omega)
  have hb := length_pos_iff.mpr hB
  have hl' := leg_F4.mpr hl
  rw [st_app hl' hA] at hs
  have hs1 : sh (st l A) B = st l A := by
    have e1 := st_app hl hA B
    have e2 := st_app hl' hA B
    rw [hs, st_append, st_append, e1] at e2
    exact (append_inj e2 (by rw [← e1, length_st, length_st])).1
  have hp0 := pf_per A hB 0
  have hleg : LegI l (per A B) := by
    rw [show A ++ rpt B 0 = A by simp [rpt], zero_mul, add_zero] at hp0
    rw [← leg_pf (n := A.length) (by omega), hp0]; exact hl
  have key1 : ∀ m, outs l (pf (per A B) (A.length + m * B.length)) =
      outs l A ++ rpt (exs (st l A) B) m := fun m => by
    rw [pf_per A hB, outs_app hl hA, exs_rpt hs1]
  have key2 : ∀ m, outs (l ++ F4) (pf (per A B) (A.length + m * B.length)) =
      outs (l ++ F4) A ++ rpt (exs (st (l ++ F4) A) B) m := fun m => by
    rw [pf_per A hB, outs_app hl' hA, exs_rpt hs]
  have len : ∀ (l' : List (Bool × Bool)), LegI l' (per A B) → ∀ r : ℕ,
      r ≤ (outs l' (pf (per A B) (A.length + r * B.length))).length := fun l' hl' r => by
    have h1 := le_length_outs ((leg_pf (n := A.length + r * B.length) (by omega)).mpr hl')
    rw [length_pf] at h1
    have := Nat.le_mul_of_pos_right r hb
    omega
  have hleg' : LegI (l ++ F4) (per A B) := by
    rw [legI_append]; exact ⟨hleg, by simp [F4, LegI]⟩
  rw [outs_app hl hA] at o1 g1
  rw [outs_app hl' hA] at o2 g2
  rw [hh_append] at g1 g2
  have tk : ∀ (t : ℕ → Bool) (r n : ℕ), r ≤ n → (pf t n).take r = pf t r := fun t r n h => by
    have := prefix_iff_eq_take.mp (pf_prefix t h); rw [length_pf] at this; exact this.symm
  refine ⟨hleg, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := len l hleg r
    have h2 := repeat_bound (σ := 1) (c := 1) (r0 := 1) (X := outs l A) (Y := exs (st l A) B)
      (by have := le_length_outs hl; omega) (by linarith)
      (fun r h1 h2 => by have := o1 r h1 h2; omega) r r (by rw [← key1]; exact h1) hr
    rw [← key1, outs_pf, tk _ _ _ h1] at h2
    omega
  · have h1 := len _ hleg' r
    have h2 := repeat_bound (σ := -1) (c := 0) (r0 := 4) (X := outs (l ++ F4) A)
      (Y := exs (st (l ++ F4) A) B)
      (by have := le_length_outs hl'; omega) (by linarith)
      (fun r h1 h2 => by have := o2 r h1 h2; omega) r r (by rw [← key2]; exact h1) hr
    rw [← key2, outs_F4_pf, tk _ _ _ h1] at h2
    omega

lemma ok_of_balanced {l : List (Bool × Bool)} {s : ℕ → Bool} (h : Balanced (outI l s)) (n : ℕ) :
    Ok l (pf s n) := by
  constructor
  · intro r hr h1
    rw [outs_pf] at hr ⊢
    rw [length_pf] at hr
    have := prefix_iff_eq_take.mp (pf_prefix (outI l s) hr)
    rw [length_pf] at this; rw [← this]; exact h.1 r h1
  · intro r hr h1
    rw [outs_F4_pf] at hr ⊢
    rw [length_pf] at hr
    have := prefix_iff_eq_take.mp (pf_prefix (v4 (outI l s)) hr)
    rw [length_pf] at this; rw [← this]; exact h.2 r h1

/-- Every infinite input that works has a finite certificate among its prefixes. -/
theorem cyc_exists {l : List (Bool × Bool)} {s : ℕ → Bool} (hl : LegI l s)
    (h : Balanced (outI l s)) : ∃ A B, Cyc l A B := by
  let f : ℕ → List.Vector Bool (l ++ F4).length × ℕ × ℕ := fun n =>
    (⟨st (l ++ F4) (pf s (n + 4)), length_st _ _⟩, (hh (outs l (pf s (n + 4)))).toNat,
      (-hh (outs (l ++ F4) (pf s (n + 4)))).toNat)
  have w := ((Finite.wellQuasiOrdered (α := List.Vector Bool (l ++ F4).length) (· = ·)).prod
    ((wellQuasiOrdered_le (α := ℕ)).prod (wellQuasiOrdered_le (α := ℕ))))
  obtain ⟨m, n, hmn, h1, h2, h3⟩ := w f
  have h1' : st (l ++ F4) (pf s (m + 4)) = st (l ++ F4) (pf s (n + 4)) :=
    congrArg Subtype.val h1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have e : pf s (m + d + 1 + 4) = pf s (m + 4) ++ pf (fun j => s (m + 4 + j)) (d + 1) := by
    rw [← pf_add]; congr 1; omega
  have ok := ok_of_balanced h
  have hL : Leg l (pf s (m + 4)) := (leg_pf (by omega)).mpr hl
  have a1 := le_length_outs hL
  have a2 := le_length_outs (leg_F4.mpr hL)
  have a3 := le_length_outs (leg_F4.mpr ((leg_pf (n := m + d + 1 + 4) (by omega)).mpr hl))
  rw [length_pf] at a1 a2 a3
  have b1 := (ok (m + 4)).1 _ le_rfl (by omega)
  have b2 := (ok (m + 4)).2 _ le_rfl (by omega)
  have b3 := (ok (m + d + 1 + 4)).2 _ le_rfl (by omega)
  have c1 : (hh (outs l (pf s (m + 4)))).toNat ≤ (hh (outs l (pf s (m + d + 1 + 4)))).toNat := h2
  have c2 : (-hh (outs (l ++ F4) (pf s (m + 4)))).toNat ≤
    (-hh (outs (l ++ F4) (pf s (m + d + 1 + 4)))).toNat := h3
  rw [take_length] at b1 b2 b3
  refine ⟨pf s (m + 4), pf (fun j => s (m + 4 + j)) (d + 1), by simp, ?_, hL, ?_, ?_, ?_, ?_⟩
  · exact length_pos_iff.mp (by simp)
  · rw [← e]; exact h1'.symm
  · rw [← e]; exact ok _
  · rw [← e]; omega
  · rw [← e]; omega

/-- **The test has a finite certificate.** -/
theorem marked_test_iff (k : ℕ) : MarkedTest k ↔ ∃ l : List (Bool × Bool), l.length = k ∧
    ∃ A B, Cyc l A B := by
  constructor
  · rintro ⟨l, hl, A, B, -, h1, h2⟩; exact ⟨l, hl, cyc_exists h1 h2⟩
  · rintro ⟨l, hl, A, B, h⟩; exact ⟨l, hl, A, B, h.2.1, cyc_sound h⟩

/-! ### Smooth rays as results of marked steps -/

lemma unstep {t : ℕ → Bool} (h : SmoothRay t) : ∃ (p : Bool × Bool) (s : ℕ → Bool),
    SmoothRay s ∧ (p.2 = true → s 0 = true) ∧ mstep p s = t := by
  let Q : Bool × Bool → List Bool → Prop := fun p w => ∀ N : ℕ, ∃ (S : Row 1 2) (q z : ℤ),
    S.In z ∧ wd (S.x 0) q N = pf t N ∧ q = S.r 0 z + p.2.toNat ∧ q < S.r 0 (z + 1) ∧
      S.x 0 (S.r 0 z) = p.1 ∧ wd (S.x 1) z w.length = w
  have mono : ∀ {T : ℤ → Bool} {q : ℤ} {M N : ℕ}, M ≤ N → wd T q N = pf t N →
      wd T q M = pf t M := fun {T q M N} hM h => by
    have := wd_pre (T := T) (q := q) (v := pf t N) (by rw [length_pf, h]) (pf_prefix t hM)
    rwa [length_pf] at this
  obtain ⟨p, hp⟩ : ∃ p, Q p [] := by
    by_contra hc
    simp only [not_exists, Q, not_forall] at hc
    choose N hN using hc
    obtain ⟨S, q, hq, hw⟩ := h (N (false, false) + N (false, true) + N (true, false) +
      N (true, true))
    obtain ⟨z, hz, h1, h2⟩ := Row.parent one_pos two_pos 0 hq
    have h3 := S.step 0 z hz
    have h4 : len 1 2 (S.x (0 + 1) z) ≤ 2 := by unfold len; split_ifs <;> omega
    obtain ⟨i, hi⟩ : ∃ i : Bool, q = S.r 0 z + i.toNat := by
      rcases (show q = S.r 0 z ∨ q = S.r 0 z + 1 by omega) with e | e
      · exact ⟨false, by simpa using e⟩
      · exact ⟨true, by simpa using e⟩
    refine hN (S.x 0 (S.r 0 z), i) S q z ⟨hz, mono ?_ hw, hi, h2, rfl, rfl⟩
    cases S.x 0 (S.r 0 z) <;> cases i <;> omega
  have hs : ∀ w, Q p w → ∃ b, Q p (w ++ [b]) := by
    intro w hw
    by_contra hc
    simp only [not_exists, Q, not_forall] at hc
    choose N hN using hc
    obtain ⟨S, q, z, hz, h1, h2, h3, h4, h5⟩ := hw (N false + N true)
    refine hN (S.x 1 (z + w.length)) S q z ⟨hz, mono ?_ h1, h2, h3, h4, ?_⟩
    · cases S.x 1 (z + w.length) <;> omega
    · rw [length_append, length_singleton, wd_succ, h5]
  obtain ⟨s, hs⟩ := konig hp hs
  refine ⟨p, s, fun n => ?_, fun hi => ?_, funext fun n => ?_⟩
  · obtain ⟨S, q, z, hz, -, -, -, -, h5⟩ := hs n 0
    rw [length_pf] at h5
    exact ⟨S.up 1, z, hz, h5⟩
  · obtain ⟨S, q, z, hz, -, h2, h3, -, h5⟩ := hs 1 0
    have h6 := S.step 0 z hz
    have h7 : S.x 1 z = s 0 := by simpa [pf, wd] using h5
    rw [zero_add, h7] at h6
    rw [hi, Bool.toNat_true] at h2
    cases e : s 0
    · rw [e] at h6; simp only [len, Bool.false_eq_true, ite_false] at h6; push_cast at h2 h6; omega
    · rfl
  · obtain ⟨S, q, z, hz, h1, h2, -, h4, h5⟩ := hs (n + 2) (n + 1)
    rw [length_pf] at h5
    have h6 := Row.wd_r (S := S) 0 (n + 2) hz
    rw [h4, zero_add, h5] at h6
    change exs [p.1] (pf s (n + 2)) = _ at h6
    have h7 := le_length_exs [p.1] (pf s (n + 2))
    rw [exs_pf] at h6
    generalize (exs [p.1] (pf s (n + 2))).length = L at h6 h7
    have h8 := congrArg length h6
    rw [length_pf, length_wd] at h8
    rw [← h8] at h6
    rw [length_pf] at h7
    have h9 := Bool.toNat_le p.2
    have g1 := congrArg (·.getD (n + p.2.toNat) false) h6
    have g2 := congrArg (·.getD n false) h1
    have i1 : n + p.2.toNat < L := by omega
    simp only [pf, wd, getD_eq_getElem?_getD, getElem?_map, getElem?_range i1,
      getElem?_range (Nat.lt_succ_self n), Option.map_some, Option.getD_some] at g1 g2
    change img [p.1] s (n + p.2.toNat) = t n
    rw [g1, ← g2, h2]; congr 1; push_cast; ring

/-- Every smooth ray is the result of any number of marked steps. -/
lemma represent (k : ℕ) : ∀ {t : ℕ → Bool}, SmoothRay t → ∃ l : List (Bool × Bool), l.length = k ∧
    ∃ s, LegI l s ∧ outI l s = t := by
  induction k with
  | zero => exact fun {t} _ => ⟨[], rfl, t, trivial, rfl⟩
  | succ k ih =>
    intro t ht
    obtain ⟨p, s, h1, h2, h3⟩ := unstep ht
    obtain ⟨l, h4, s', h5, h6⟩ := ih h1
    refine ⟨l ++ [p], by simp [h4], s', ?_, ?_⟩
    · rw [legI_append, h6]; exact ⟨h5, h2, trivial⟩
    · rw [outI_append, h6]; exact h3

/-! ### Limits of tests are smooth rays -/

lemma rl_len_le (w : List Bool) : (DB.rl w).length ≤ w.length ∧
    (w ≠ [] → (DB.rl w).head? = some 1 ∨ (DB.rl w).length < w.length) := by
  induction w with
  | nil => simp [DB.rl]
  | cons a w ih =>
      rw [DB.rl_cons]
      split_ifs with hw
      · cases w with
        | nil => simp at hw
        | cons b t =>
            obtain ⟨n, r, hr, -⟩ := DB.rl_head b t
            rw [hr] at ih ⊢
            simp only [DB.bump, length_cons] at ih ⊢
            refine ⟨by omega, fun _ => Or.inr (by omega)⟩
      · simp only [length_cons, head?_cons]
        exact ⟨by omega, fun _ => by simp⟩

lemma dw_lt {w : List Bool} (hw : w ≠ []) : (DB.Dw w).length < w.length := by
  obtain ⟨h1, h2⟩ := rl_len_le w
  have h3 := (DB.dl_prefix (DB.d1 (DB.rl w))).length_le
  simp only [DB.Dw, length_map]
  rcases h2 hw with h | h
  · cases e : DB.rl w with
    | nil => simp [e] at h
    | cons x r =>
        rw [e] at h h1 h3
        simp only [head?_cons, Option.some.injEq] at h
        subst h
        simp [DB.d1] at h3 ⊢
        simp only [length_cons] at h1
        omega
  · have := (DB.d1_suffix (DB.rl w)).length_le; omega

lemma smooth_of_step {w : List Bool} (h1 : ∀ n ∈ DB.rl w, n ≤ 2) (h2 : DB.Smooth (DB.Dw w)) :
    DB.Smooth w := fun j => by
  cases j with
  | zero => exact h1
  | succ j => rw [Function.iterate_succ_apply]; exact h2 j

/-- A finite word of the result of `k` steps passes the run test if it has at most `k` letters. -/
lemma smooth_out (l : List (Bool × Bool)) : ∀ (s : ℕ → Bool) (w : List Bool) (N : ℕ),
    w <:+: pf (outI l s) N → w.length ≤ l.length → DB.Smooth w := by
  have nil : DB.Smooth [] := (DB.smooth_pre 0 : DB.Smooth (pre 0))
  induction l using List.reverseRecOn with
  | nil =>
    intro s w N _ h
    rw [length_eq_zero_iff.mp (Nat.le_zero.mp h)]; exact nil
  | append_singleton l p ih =>
    intro s w N hw hl
    by_cases hne : w = []
    · rw [hne]; exact nil
    set s' := outI l s
    have h1 : w <:+: ex p.1 (pf s' (N + 1)) := by
      rw [outI_append] at hw
      refine hw.trans ?_
      have h2 := le_length_exs [p.1] (pf s' (N + 1))
      rw [length_pf] at h2
      have h3 := Bool.toNat_le p.2
      have h4 : pf (mstep p s') N <+: mst p (pf s' (N + 1)) := by
        rw [mst_pf]
        refine pf_prefix _ ?_
        change N ≤ ((exs [p.1] (pf s' (N + 1))).drop _).length
        rw [length_drop]; omega
      exact h4.isInfix.trans (drop_suffix _ _).isInfix
    have tf : ∀ i ∈ DB.rl (ex p.1 (pf s' (N + 1))), i ≤ 2 := by
      rw [ex_eq, DB.rl_E]; intro i hi
      obtain ⟨x, -, rfl⟩ := mem_map.mp hi; cases x <;> simp [val]
    have h5 := (Dw_infix h1 tf).trans (show DB.Dw (ex _ _) <:+: pf s' (N + 1) by
      rw [ex_eq]; exact DB.Dw_E_infix _ _)
    refine smooth_of_step (tf_infix h1 tf) (ih s _ _ h5 ?_)
    have h6 := dw_lt hne
    rw [length_append, length_singleton] at hl; omega

/-- A word that passes the run test occurs in a smooth row, as far to the right as we like. -/
theorem realize (n : ℕ) : ∀ {w : List Bool}, w.length ≤ n → DB.Smooth w → ∀ M : ℕ,
    ∃ (S : Row 1 2) (q : ℤ), (M : ℤ) ≤ q ∧ wd (S.x 0) q w.length = w := by
  induction n with
  | zero =>
    intro w h _ M
    rw [length_eq_zero_iff.mp (Nat.le_zero.mp h)]; exact ⟨KR, M, le_rfl, rfl⟩
  | succ n ih =>
    intro w hn hw M
    by_cases hne : w = []
    · rw [hne]; exact ⟨KR, M, le_rfl, rfl⟩
    obtain ⟨h1, γ, hγ⟩ := Dek.smooth_infix_E hw hne
    obtain ⟨S, z, hz, h2⟩ := ih (w := DB.Dw w) (by omega)
      (fun j => by simpa [Function.iterate_succ_apply] using hw (j + 1)) (M + 1)
    set S1 := S.down (γ ^^ (z - 1).bodd) with hS1
    have hI : S1.In (z - 1) := fun _ => by push_cast at hz; omega
    have h3 := Row.wd_r (S := S1) 0 ((DB.Dw w).length + 1 + 1) hI
    have h4 : S1.x 0 (S1.r 0 (z - 1)) = γ := by
      rw [hS1, Row.down_first]; cases γ <;> cases (z - 1).bodd <;> rfl
    have h5 : wd (S1.x (0 + 1)) (z - 1) ((DB.Dw w).length + 1 + 1) =
        S.x 0 (z - 1) :: DB.Dw w ++ [S.x 0 (z + (DB.Dw w).length)] := by
      change wd (S.x 0) (z - 1) ((DB.Dw w).length + 1 + 1) = _
      rw [wd_cons, sub_add_cancel, wd_succ, h2]; rfl
    rw [h4, h5, ex_eq] at h3
    have h6 := hγ (S.x 0 (z - 1)) (S.x 0 (z + (DB.Dw w).length))
    rw [h3] at h6
    obtain ⟨m, hm⟩ := wd_infix h6
    refine ⟨S1, _, ?_, hm.symm⟩
    have h7 := csum_le S.one_le_lens (show 0 ≤ z - 1 by omega)
    rw [csum_zero] at h7
    change (M : ℤ) ≤ csum S.lens (z - 1) + m
    push_cast at hz; omega

/-- **The depth criterion.** Conjecture A holds if and only if the marked test succeeds at every
depth. -/
theorem depth_criterion : ConjectureA ↔ ∀ k, 0 < k → MarkedTest k := by
  constructor
  · intro h k _
    obtain ⟨t, h1, h2⟩ := smooth_version.mp h
    obtain ⟨l, h3, s, h4, rfl⟩ := represent k h1
    exact (marked_test_iff k).mpr ⟨l, h3, cyc_exists h4 h2⟩
  · intro h
    let Q : List Bool → Prop := fun w => ∀ K : ℕ, ∃ l : List (Bool × Bool), K ≤ l.length ∧ ∃ s,
      Balanced (outI l s) ∧ pf (outI l s) w.length = w
    have q0 : Q [] := fun K => by
      obtain ⟨l, h1, A, B, -, -, h2⟩ := h (K + 1) (by omega)
      exact ⟨l, by omega, _, h2, rfl⟩
    have qs : ∀ w, Q w → ∃ b, Q (w ++ [b]) := by
      intro w hw
      by_contra hc
      simp only [not_exists, Q, not_forall] at hc
      choose N hN using hc
      obtain ⟨l, h1, s, h2, h3⟩ := hw (N false + N true)
      refine hN (outI l s w.length) l ⟨?_, s, h2, ?_⟩
      · cases outI l s w.length <;> omega
      · rw [length_append, length_singleton, pf_succ, h3]
    obtain ⟨t, ht⟩ := konig q0 qs
    refine smooth_version.mpr ⟨t, fun n => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨l, h1, s, -, h3⟩ := ht n n
      rw [length_pf] at h3
      have h4 : DB.Smooth (pf t n) := smooth_out l s _ n (by rw [h3]) (by simpa using h1)
      obtain ⟨S, q, h5, h6⟩ := realize n (by simp) h4 0
      exact ⟨S, q, fun _ => by simpa using h5, by simpa using h6⟩
    · obtain ⟨l, -, s, h2, h3⟩ := ht r 0
      rw [length_pf] at h3
      rw [← h3]; exact h2.1 r hr
    · obtain ⟨l, -, s, h2, h3⟩ := ht r 0
      rw [length_pf] at h3
      have h4 := v4_pre t r
      have h5 := v4_pre (outI l s) r
      rw [h3] at h5
      rw [(prefix_of_prefix_length_le h4 h5 (by simp)).eq_of_length (by simp)]
      exact h2.2 r hr

/-! ### Failed tests -/

lemma outs_prefix {l : List (Bool × Bool)} {w z : List Bool} (h : Leg l w) (hw : w ≠ []) :
    outs l w <+: outs l (w ++ z) := by
  rw [outs_app h hw]; exact prefix_append _ _

lemma take_of_prefix {u v : List Bool} (h : u <+: v) {r : ℕ} (hr : r ≤ u.length) :
    v.take r = u.take r := by
  obtain ⟨z, rfl⟩ := h; exact take_append_of_le_length hr

lemma ok_pre {l : List (Bool × Bool)} {w z : List Bool} (h : Leg l w) (hw : w ≠ [])
    (ho : Ok l (w ++ z)) : Ok l w := by
  have h1 := outs_prefix (z := z) h hw
  have h2 := outs_prefix (z := z) (leg_F4.mpr h) hw
  refine ⟨fun r hr h3 => ?_, fun r hr h3 => ?_⟩
  · rw [← take_of_prefix h1 hr]; exact ho.1 r (hr.trans h1.length_le) h3
  · rw [← take_of_prefix h2 hr]; exact ho.2 r (hr.trans h2.length_le) h3

lemma pf_take (t : ℕ → Bool) {r n : ℕ} (h : r ≤ n) : (pf t n).take r = pf t r := by
  have := prefix_iff_eq_take.mp (pf_prefix t h); rw [length_pf] at this; exact this.symm

lemma balanced_of_ok {l : List (Bool × Bool)} {s : ℕ → Bool} (hl : LegI l s)
    (h : ∀ n, Ok l (pf s (n + 1))) : Balanced (outI l s) := by
  have hL : ∀ r, Leg l (pf s (r + 1)) := fun r => (leg_pf (by omega)).mpr hl
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := le_length_outs (hL r)
    rw [length_pf] at h1
    have h2 := (h r).1 r (by omega) hr
    rw [outs_pf] at h1 h2
    rw [length_pf] at h1
    rwa [pf_take _ (by omega)] at h2
  · have h1 := le_length_outs (leg_F4.mpr (hL r))
    rw [length_pf] at h1
    have h2 := (h r).2 r (by omega) hr
    rw [outs_F4_pf] at h1 h2
    rw [length_pf] at h1
    rwa [pf_take _ (by omega)] at h2

/-- **A failed test has a finite certificate too**: a length at which no choice of steps and of a
finite word is still allowed. -/
theorem not_marked_test_iff (k : ℕ) : ¬ MarkedTest k ↔ ∃ n : ℕ, ∀ l : List (Bool × Bool),
    l.length = k → ∀ w : List Bool, w.length = n + 1 → ¬ (Leg l w ∧ Ok l w) := by
  constructor
  · intro hk
    by_contra hc
    push Not at hc
    let Q : List (Bool × Bool) → List Bool → Prop := fun l w => ∀ N : ℕ, ∃ z, N ≤ z.length ∧
      w ++ z ≠ [] ∧ Leg l (w ++ z) ∧ Ok l (w ++ z)
    obtain ⟨l, hl, h0⟩ : ∃ l : List (Bool × Bool), l.length = k ∧ Q l [] := by
      choose f hf w hw h1 h2 using hc
      have : Finite (List.Vector (Bool × Bool) k) := Fintype.finite inferInstance
      obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber (β := List.Vector (Bool × Bool) k)
        (fun n => (⟨f n, hf n⟩ : List.Vector (Bool × Bool) k))
      refine ⟨v.1, v.2, fun N => ?_⟩
      obtain ⟨n, hn, hN⟩ := (Set.infinite_coe_iff.mp hv).exists_gt N
      have e : f n = v.1 := congrArg Subtype.val (show _ = v from hn)
      refine ⟨w n, by rw [hw]; omega, length_pos_iff.mp (by rw [nil_append, hw]; omega), ?_, ?_⟩
      · rw [← e]; exact h1 n
      · rw [← e]; exact h2 n
    obtain ⟨s, hs⟩ := konig h0 (fun w hw => by
      by_contra hc
      simp only [not_exists, Q, not_forall] at hc
      choose N hN using hc
      obtain ⟨z, h1, h2, h3, h4⟩ := hw (N false + N true + 1)
      cases z with
      | nil => simp at h1
      | cons b z =>
        rw [append_cons] at h2 h3 h4
        rw [length_cons] at h1
        exact hN b z ⟨by cases b <;> omega, h2, h3, h4⟩)
    have key : ∀ n, Leg l (pf s (n + 1)) ∧ Ok l (pf s (n + 1)) := fun n => by
      obtain ⟨z, -, -, h3, h4⟩ := hs (n + 1) 0
      have hne : pf s (n + 1) ≠ [] := length_pos_iff.mp (by simp)
      have h5 := (leg_app hne z).mp h3
      exact ⟨h5, ok_pre h5 hne h4⟩
    have hL := (leg_pf (by omega)).mp (key 0).1
    exact hk ((marked_test_iff k).mpr ⟨l, hl, cyc_exists hL (balanced_of_ok hL fun n => (key n).2)⟩)
  · rintro ⟨n, hn⟩ ⟨l, hl, A, B, -, h1, h2⟩
    exact hn l hl (pf (per A B) (n + 1)) (by simp)
      ⟨(leg_pf (by omega)).mpr h1, ok_of_balanced h2 _⟩

/-! ### A program for each test -/

instance decLeg : ∀ (l : List (Bool × Bool)) (w : List Bool), Decidable (Leg l w)
  | [], _ => isTrue trivial
  | p :: l, w => haveI := decLeg l (mst p w); inferInstanceAs (Decidable (_ ∧ _))

instance (l : List (Bool × Bool)) (w : List Bool) : Decidable (Ok l w) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (l : List (Bool × Bool)) (A B : List Bool) : Decidable (Cyc l A B) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A certificate of size `n` that the test at depth `k` succeeds. -/
def Yes (k n : ℕ) : Prop := ∃ l : List.Vector (Bool × Bool) k, ∃ w : List.Vector Bool n,
  ∃ i : Fin (n + 1), Cyc l.1 (w.1.take i) (w.1.drop i)

/-- A certificate of size `n` that it fails. -/
def No (k n : ℕ) : Prop := ∀ l : List.Vector (Bool × Bool) k, ∀ w : List.Vector Bool (n + 1),
  ¬ (Leg l.1 w.1 ∧ Ok l.1 w.1)

instance (k n : ℕ) : Decidable (Yes k n) := inferInstanceAs (Decidable (∃ _, _))
instance (k n : ℕ) : Decidable (No k n) := inferInstanceAs (Decidable (∀ _, _))

lemma yes_iff (k : ℕ) : MarkedTest k ↔ ∃ n, Yes k n := by
  rw [marked_test_iff]
  constructor
  · rintro ⟨l, hl, A, B, h⟩
    refine ⟨(A ++ B).length, ⟨l, hl⟩, ⟨A ++ B, rfl⟩, ⟨A.length, by rw [length_append]; omega⟩, ?_⟩
    change Cyc l ((A ++ B).take A.length) ((A ++ B).drop A.length)
    rwa [take_left, drop_left]
  · rintro ⟨n, l, w, i, h⟩; exact ⟨l.1, l.2, _, _, h⟩

lemma no_iff (k : ℕ) : ¬ MarkedTest k ↔ ∃ n, No k n := by
  rw [not_marked_test_iff]
  exact exists_congr fun n => ⟨fun h l w => h l.1 l.2 w.1 w.2, fun h l hl w hw => h ⟨l, hl⟩ ⟨w, hw⟩⟩

lemma some_certificate (k : ℕ) : ∃ n, Yes k n ∨ No k n := by
  by_cases h : MarkedTest k
  · obtain ⟨n, hn⟩ := (yes_iff k).mp h; exact ⟨n, Or.inl hn⟩
  · obtain ⟨n, hn⟩ := (no_iff k).mp h; exact ⟨n, Or.inr hn⟩

/-- **Each test is decidable**: search for a certificate of either kind, by size. -/
instance decideTest (k : ℕ) : Decidable (MarkedTest k) :=
  if h : Yes k (Nat.find (some_certificate k)) then isTrue ((yes_iff k).mpr ⟨_, h⟩)
  else isFalse ((no_iff k).mpr ⟨_, (Nat.find_spec (some_certificate k)).resolve_left h⟩)

end Kol.Ret

#print axioms Kol.Ret.not_marked_test_iff
#print axioms Kol.Ret.decideTest
#print axioms Kol.Ret.depth_criterion
#print axioms Kol.Ret.marked_test_iff
