/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KcCyc
import KcWeb
import KolakoskiCore.OMRank

/-!
# Walks on the parent graph as words in the crossing maps

`results/measures/keane-criteria`, Appendix B.4. A word is a list of crossing maps `B c` and
their inverses. `Rel v x y`: the word `v` carries the phase string `x` to `y`. `Bad v h`: the
strings `p` of length `h` such that `v` fixes `p` and flips the next bit.
-/

namespace Kol
namespace Kc

open Finset Kol.Keane

/-- A word in the crossing maps (`true`) and their inverses (`false`) carries `x` to `y`. -/
def Rel : List (Bool × Bool) → List Bool → List Bool → Prop
  | [], x, y => x = y
  | (c, true) :: v, x, y => Rel v (B c x) y
  | (c, false) :: v, x, y => ∃ z, B c z = x ∧ Rel v z y

lemma B_inj (c : Bool) : Function.Injective (B c) := OM.Bf_injective [c]

lemma B_len (c : Bool) (x : List Bool) : (B c x).length = x.length := DB.length_Bf [c] x

lemma Rel.fn : ∀ {v : List (Bool × Bool)} {x y y' : List Bool}, Rel v x y → Rel v x y' → y = y'
  | [], _, _, _, h, h' => by
    simp only [Rel] at h h'; rw [← h, h']
  | (_, true) :: v, _, _, _, h, h' => Rel.fn (v := v) h h'
  | (c, false) :: v, _, _, _, ⟨z, e, h⟩, ⟨z', e', h'⟩ => by
    obtain rfl : z = z' := B_inj c (e.trans e'.symm)
    exact Rel.fn h h'

lemma Rel.len : ∀ {v : List (Bool × Bool)} {x y : List Bool}, Rel v x y → y.length = x.length
  | [], _, _, h => by simp only [Rel] at h; rw [h]
  | (c, true) :: v, x, _, h => by rw [Rel.len (v := v) h, B_len]
  | (c, false) :: v, _, _, ⟨z, e, h⟩ => by rw [Rel.len h, ← e, B_len]

lemma Rel.app : ∀ {v v' : List (Bool × Bool)} {x y z : List Bool}, Rel v x y → Rel v' y z →
    Rel (v ++ v') x z
  | [], _, _, _, _, h, h' => by simp only [Rel] at h; rw [h]; exact h'
  | (_, true) :: v, _, _, _, _, h, h' => Rel.app (v := v) h h'
  | (_, false) :: _, _, _, _, _, ⟨z, e, h⟩, h' => ⟨z, e, Rel.app h h'⟩

/-- The inverse word. -/
def wi (v : List (Bool × Bool)) : List (Bool × Bool) := (v.map fun e => (e.1, !e.2)).reverse

lemma wi_length (v : List (Bool × Bool)) : (wi v).length = v.length := by simp [wi]

lemma wi_cons (e : Bool × Bool) (v : List (Bool × Bool)) : wi (e :: v) = wi v ++ [(e.1, !e.2)] := by
  simp [wi]

lemma Rel.inv : ∀ {v : List (Bool × Bool)} {x y : List Bool}, Rel v x y → Rel (wi v) y x
  | [], _, _, h => by simp only [Rel] at h; rw [h]; simp [wi, Rel]
  | (c, true) :: v, x, _, h => by
    rw [wi_cons]
    exact (Rel.inv (v := v) h).app ⟨x, rfl, rfl⟩
  | (c, false) :: v, _, _, ⟨z, e, h⟩ => by
    rw [wi_cons]
    exact (Rel.inv h).app e

lemma Bf_take' : ∀ (m : ℕ) (w x : List Bool), Bf w (x.take m) = (Bf w x).take m
  | 0, _, _ => by simp
  | _ + 1, _, [] => by simp
  | m + 1, w, t :: x => by simp [Bf, Bf_take' m (E t w) x]

lemma P_iter_step (n : ℕ) : ∀ x, P^[n] (x + 1) ≤ P^[n] x + 2 ^ n := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    have h : ∀ a m, P (a + m) ≤ P a + 2 * m := by
      intro a m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [← Nat.add_assoc, P_succ]
        have : val (k (a + m)) ≤ 2 := by cases k (a + m) <;> decide
        omega
    have := P_mono (ih x)
    have := h (P^[n] x) (2 ^ n)
    omega

lemma P_iter_lt (n x : ℕ) : P^[n] x < P^[n] (x + 1) := by
  have h : StrictMono P := strictMono_nat_of_lt_succ fun a => by
    rw [P_succ]
    have : 1 ≤ val (k a) := by cases k a <;> decide
    omega
  exact h.iterate n (Nat.lt_succ_self x)

lemma B_take (c : Bool) (m : ℕ) (x : List Bool) : B c (x.take m) = (B c x).take m := by
  exact Bf_take' m [c] x

/-- The first letters of the image depend only on the first letters. -/
lemma Rel.take (m : ℕ) : ∀ {v : List (Bool × Bool)} {x y : List Bool}, Rel v x y →
    Rel v (x.take m) (y.take m)
  | [], _, _, h => by simp only [Rel] at h ⊢; rw [h]
  | (c, true) :: v, x, _, h => by
    change Rel v (B c (x.take m)) _
    rw [B_take]; exact Rel.take m (v := v) h
  | (c, false) :: v, _, _, ⟨z, e, h⟩ => ⟨z.take m, by rw [B_take, e], h.take m⟩

/-- `v` fixes `p` and flips the bit after it, whatever this bit is. -/
def Bad (v : List (Bool × Bool)) (p : List Bool) : Prop := ∀ z, Rel v (p ++ [z]) (p ++ [!z])

/-- For a fixed word the events are disjoint in the depth. -/
theorem bad_disjoint {v : List (Bool × Bool)} {p p' : List Bool} (h : Bad v p) (h' : Bad v p')
    (hl : p.length < p'.length) (hp : p <+: p') : False := by
  obtain ⟨q, rfl⟩ := hp
  cases q with
  | nil => simp at hl
  | cons a q =>
    have h1 := (h' false).take (p.length + 1)
    have e : ∀ z : Bool, (p ++ a :: q ++ [z]).take (p.length + 1) = p ++ [a] := by
      intro z; simp [List.take_append]
    rw [e, e] at h1
    have := h1.fn (h a)
    simp at this

/-! ### The words of the walks -/

/-- `v` carries the phases of `x` to those of `y` and changes the next bit by `b`. -/
def Tr (h : ℕ) (v : List (Bool × Bool)) (x y : ℕ) (b : Bool) : Prop :=
  ∀ z, Rel v (phs h x ++ [z]) (phs h y ++ [z ^^ b])

lemma Tr.app {h : ℕ} {v v' : List (Bool × Bool)} {x y y' : ℕ} {b b' : Bool}
    (h1 : Tr h v x y b) (h2 : Tr h v' y y' b') : Tr h (v ++ v') x y' (b ^^ b') := fun z => by
  have := (h1 z).app (h2 (z ^^ b))
  rwa [Bool.xor_assoc] at this

lemma Tr.inv {h : ℕ} {v : List (Bool × Bool)} {x y : ℕ} {b : Bool} (h1 : Tr h v x y b) :
    Tr h (wi v) y x b := fun z => by
  have := (h1 (z ^^ b)).inv
  rwa [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at this

lemma phs_succ' (h x : ℕ) : phs (h + 1) x = phs h x ++ [hb h x] := by
  simp [phs, hb, List.range_succ]

/-- One crossing. -/
lemma tr_one (h x : ℕ) : Tr h [(k x, true)] x (x + 1) (hb h x ^^ hb h (x + 1)) := by
  intro z
  change B (k x) (phs h x ++ [z]) = _
  have h1 := B_phs (h + 1) x
  rw [phs_succ', phs_succ', B, Bf_snoc] at h1
  have h2 := List.append_inj h1 (by rw [DB.length_Bf, length_phs, length_phs])
  have h3 : (hb h x ^^ (Wf [k x] (phs h x)).length.bodd) = hb h (x + 1) := by simpa using h2.2
  rw [B, Bf_snoc, h2.1, ← h3]
  congr 2
  generalize hb h x = a
  generalize (Wf [k x] (phs h x)).length.bodd = c
  revert z a c; decide

lemma tr_up (h x m : ℕ) : ∃ v, v.length = m ∧ Tr h v x (x + m) (hb h x ^^ hb h (x + m)) := by
  induction m with
  | zero => exact ⟨[], rfl, fun z => by simp [Rel]⟩
  | succ m ih =>
    obtain ⟨v, hv, h1⟩ := ih
    refine ⟨v ++ [(k (x + m), true)], by simp [hv], ?_⟩
    have := h1.app (tr_one h (x + m))
    rwa [show ((hb h x ^^ hb h (x + m)) ^^ (hb h (x + m) ^^ hb h (x + m + 1))) =
      (hb h x ^^ hb h (x + m + 1)) by
        generalize hb h x = a
        generalize hb h (x + m) = b
        generalize hb h (x + m + 1) = c
        revert a b c; decide] at this

lemma kids_near {k' x y : ℕ} (hp : parent k' x = parent k' y) (hxy : x ≤ y) :
    y - x ≤ 2 ^ k' - 1 := by
  have h1 := parent_spec k' x
  have h2 := lt_parent_succ k' y
  have h3 : P^[k'] (parent k' y + 1) ≤ P^[k'] (parent k' y) + 2 ^ k' := by
    have := P_iter_step k' (parent k' y)
    omega
  rw [hp] at h1
  have := Nat.one_le_two_pow (n := k')
  omega

/-- Moving between two children of one parent. -/
lemma tr_in {h k' x y : ℕ} (hp : parent k' x = parent k' y) : ∃ v, v.length ≤ 2 ^ k' - 1 ∧
    Tr h v x y (ofs h k' x ^^ ofs h k' y) := by
  have e : (ofs h k' x ^^ ofs h k' y) = (hb h x ^^ hb h y) := by
    rw [hb_split h k' x, hb_split h k' y, hp]
    generalize ofs h k' x = a
    generalize ofs h k' y = b
    generalize hb (h + k') (parent k' y) = c
    revert a b c; decide
  rw [e]
  rcases le_total x y with hxy | hxy
  · obtain ⟨v, hv, h1⟩ := tr_up h x (y - x)
    rw [Nat.add_sub_cancel' hxy] at h1
    exact ⟨v, hv.trans_le (kids_near hp hxy), h1⟩
  · obtain ⟨v, hv, h1⟩ := tr_up h y (x - y)
    rw [Nat.add_sub_cancel' hxy] at h1
    refine ⟨wi v, (wi_length v).trans_le (hv.trans_le (kids_near hp.symm hxy)), ?_⟩
    have := h1.inv
    rwa [Bool.xor_comm] at this

section
variable {n k' q : ℕ} {ω : List Bool → ℝ} {h0 : ∀ t, 0 ≤ ω t}

/-- **A walk of `m` steps is a word of length at most `(m+1)(2^k − 1)`**, for any choice of the
children at its two ends. -/
lemma walk_word (m : ℕ) : ∀ {A C : {x // x ∈ row q}} {b : Bool}, (web n k' q ω h0).Rch m A C b →
    ∀ x y, parent k' x = A.1 → parent k' y = C.1 →
    ∃ v, v.length ≤ (m + 1) * (2 ^ k' - 1) ∧ Tr n v x y ((ofs n k' x ^^ ofs n k' y) ^^ b) := by
  induction m with
  | zero =>
    rintro A C b ⟨rfl, rfl⟩ x y hx hy
    obtain ⟨v, hv, h1⟩ := tr_in (h := n) (hx.trans hy.symm)
    exact ⟨v, by simpa using hv, by rwa [Bool.xor_false]⟩
  | succ m ih =>
    have key : ∀ (C : {x // x ∈ row q}) (c b : Bool) (i j x y : ℕ), keyK n i = keyK n j →
        c = (ofs n k' i ^^ ofs n k' j) → parent k' x = parent k' i →
        (∃ v, v.length ≤ (m + 1) * (2 ^ k' - 1) ∧
          Tr n v j y ((ofs n k' j ^^ ofs n k' y) ^^ (c ^^ b))) →
        ∃ v, v.length ≤ (m + 1 + 1) * (2 ^ k' - 1) ∧
          Tr n v x y ((ofs n k' x ^^ ofs n k' y) ^^ b) := by
      rintro - c b i j x y hk hc hx ⟨v, hv, h1⟩
      obtain ⟨u, hu, h2⟩ := tr_in (h := n) hx
      have hph : phs n i = phs n j := (List.cons.inj hk).2
      have h3 : Tr n u x j (ofs n k' x ^^ ofs n k' i) := fun z => by rw [← hph]; exact h2 z
      refine ⟨u ++ v, by rw [List.length_append]; nlinarith, ?_⟩
      have := h3.app h1
      rwa [show ((ofs n k' x ^^ ofs n k' i) ^^ ((ofs n k' j ^^ ofs n k' y) ^^ (c ^^ b))) =
        ((ofs n k' x ^^ ofs n k' y) ^^ b) by
          rw [hc]
          generalize ofs n k' x = a1
          generalize ofs n k' y = a2
          generalize ofs n k' i = a3
          generalize ofs n k' j = a4
          cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases b <;> rfl] at this
    rintro A C b ⟨D, c, hs, hr⟩ x y hx hy
    rcases hs with ⟨e, he, a1, a2, rfl⟩ | ⟨e, he, a1, a2, rfl⟩ | ⟨rfl, rfl⟩
    · have hk := (mem_redges.1 (Finset.mem_filter.1 he).2).2.2.2.1
      exact key C _ b e.1 e.2 x y hk.symm rfl (hx.trans (congrArg Subtype.val a1).symm)
        (ih hr _ y (congrArg Subtype.val a2) hy)
    · have hk := (mem_redges.1 (Finset.mem_filter.1 he).2).2.2.2.1
      exact key C _ b e.2 e.1 x y hk (Bool.xor_comm _ _)
        (hx.trans (congrArg Subtype.val a1).symm) (ih hr _ y (congrArg Subtype.val a2) hy)
    · obtain ⟨v, hv, h1⟩ := ih hr x y hx hy
      exact ⟨v, hv.trans (by nlinarith), by rwa [Bool.false_xor] at h1⟩

/-- **If `η_m(A) > 0`, one word of length at most `(2m+2)(2^k − 1)` fixes the first `d − 1` phases
of every child of `A` and flips the next bit.** (One word for each child.) -/
theorem eta_word (hM : ∀ A, 0 < (web n k' q ω h0).M A) {m : ℕ} {A : {x // x ∈ row q}}
    (h : 0 < (web n k' q ω h0).eta m A) (x : ℕ) (hx : parent k' x = A.1) :
    ∃ v, v.length ≤ (2 * m + 2) * (2 ^ k' - 1) ∧ Bad v (phs n x) := by
  obtain ⟨C, h1, h2⟩ := Web.conflict _ hM h
  have hy : parent k' (P^[k'] C.1) = C.1 := parent_eq le_rfl (P_iter_lt k' _)
  obtain ⟨v, hv, t1⟩ := walk_word m h1 x _ hx hy
  obtain ⟨u, hu, t2⟩ := walk_word m h2 x _ hx hy
  refine ⟨v ++ wi u, ?_, fun z => ?_⟩
  · rw [List.length_append, wi_length]; nlinarith
  · have := (t1.app t2.inv) z
    rwa [show (z ^^ (((ofs n k' x ^^ ofs n k' (P^[k'] C.1)) ^^ false) ^^
      ((ofs n k' x ^^ ofs n k' (P^[k'] C.1)) ^^ true))) = !z by
        generalize (ofs n k' x ^^ ofs n k' (P^[k'] C.1)) = a
        cases a <;> cases z <;> rfl] at this
end

end Kc
end Kol
