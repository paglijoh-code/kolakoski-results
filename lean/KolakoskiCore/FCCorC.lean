/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FCThmB
import KolakoskiCore.ParityLock

/-!
# Finite changes: Corollary C for factors of K (NOTE.md §5, last sentence)

Under a parity lock of length `H` (`PL.Lock H`: every length-`H` factor of K occurs at one
parity only), two factors `AuB`, `AvB` of K as in Theorem B with flanks
`≥ max(H, f_{h+5})` have `(u, v)` a core state (`corC_pos`, `corC_factors`).

The proof is the note's. Theorem B puts `(u, v)` in the record list. If it is not a core seed, it
is on an exit path. The lock fixes the colour at each cut from the next `H` letters, so the pair
expands (`encode`) with both flanks kept, and every expansion passes the parity test
(`lock_par`). Each expansion is again a record (`exits_ext`), and the exit tree's own assertion
(`exits_ok`) keeps both expanded lengths positive. After 11 expansions the path has length
`≥ 11`, contradicting `depth_le_10`.
-/

namespace Kol
namespace FC

open List Kol.RO

/-! ### Segments, pointwise -/

lemma seg_ext {x y : ℕ} : ∀ L, (∀ i < L, k (x + i) = k (y + i)) →
    seg x (x + L) = seg y (y + L) := by
  intro L
  induction L with
  | zero => intro _; simp [seg_self]
  | succ L ih =>
    intro h
    rw [← add_assoc, ← add_assoc, seg_snoc (by omega), seg_snoc (by omega),
      ih (fun i hi => h i (by omega)), h L (by omega)]

lemma seg_getD {a b i : ℕ} (h : a + i < b) : (seg a b).getD i false = k (a + i) := by
  have e1 : seg a b = seg a (a + i) ++ seg (a + i) b := (seg_append (by omega) h.le).symm
  rw [e1, List.getD_append_right _ _ _ _ (by rw [length_seg]; omega), length_seg,
    seg_cons h]
  simp

lemma k_of_seg_eq {x y X Y : ℕ} (h : seg x X = seg y Y) {i : ℕ} (hi : x + i < X)
    (hi' : y + i < Y) : k (x + i) = k (y + i) := by
  rw [← seg_getD hi, ← seg_getD hi', h]

lemma k_P_pred' {x : ℕ} (hx : 1 ≤ x) : k (P x - 1) = (x - 1).bodd := by
  have h1 := P_lt_succ (x - 1)
  rw [Nat.sub_add_cancel hx] at h1
  exact k_run (by omega) (by rw [Nat.sub_add_cancel hx]; omega)

/-! ### What the lock gives -/

lemma lock_pt {H : ℕ} (hL : PL.Lock H) {x y : ℕ} (h : ∀ i < H, k (x + i) = k (y + i)) :
    x.bodd = y.bodd := hL x y (seg_ext H h)

/-- The lock fixes the colours of both cuts of a configuration with flanks `≥ H`, and the
parities of their images under `P`. -/
lemma lock_par {H : ℕ} (hL : PL.Lock H) {q : Pos} {α β : ℕ} (C : Cfg q α β) (hHα : H ≤ α)
    (hHβ : H ≤ β) :
    q.s.bodd = q.t.bodd ∧ q.e.bodd = q.f.bodd ∧ (P q.s).bodd = (P q.t).bodd ∧
      (P q.e).bodd = (P q.f).bodd ∧
      seg (P (q.s - α)) (P q.s) = seg (P (q.t - α)) (P q.t) ∧
      seg (P q.e) (P (q.e + β)) = seg (P q.f) (P (q.f + β)) := by
  obtain ⟨hse, htf, hαs, hαt, hLf, hR, -, -⟩ := C
  have c0 : (q.s - α).bodd = (q.t - α).bodd := lock_pt hL fun i hi => hLf i (by omega)
  have ce : q.e.bodd = q.f.bodd := lock_pt hL fun i hi => hR i (by omega)
  have cs : q.s.bodd = q.t.bodd := by
    have := bodd_sub (show q.s - α ≤ q.s by omega)
    have := bodd_sub (show q.t - α ≤ q.t by omega)
    rw [show q.s - (q.s - α) = α by omega] at *
    rw [show q.t - (q.t - α) = α by omega] at *
    simp_all
  have sL : seg (q.s - α) q.s = seg (q.t - α) q.t := by
    have := seg_ext (x := q.s - α) (y := q.t - α) α hLf
    rwa [Nat.sub_add_cancel hαs, Nat.sub_add_cancel hαt] at this
  have sR : seg q.e (q.e + β) = seg q.f (q.f + β) := seg_ext β hR
  have eL : seg (P (q.s - α)) (P q.s) = seg (P (q.t - α)) (P q.t) := by
    rw [← E_seg (by omega), ← E_seg (show q.t - α ≤ q.t by omega), sL, c0]
  have eR : seg (P q.e) (P (q.e + β)) = seg (P q.f) (P (q.f + β)) := by
    rw [← E_seg (by omega), ← E_seg (show q.f ≤ q.f + β by omega), sR, ce]
  have gL := run_grow (q.s - α) α
  rw [Nat.sub_add_cancel hαs] at gL
  have gL' := run_grow (q.t - α) α
  rw [Nat.sub_add_cancel hαt] at gL'
  have gR := run_grow q.e β
  have gR' := run_grow q.f β
  have mL := P_mono (show q.s - α ≤ q.s by omega)
  have mL' := P_mono (show q.t - α ≤ q.t by omega)
  have mR := P_mono (show q.e ≤ q.e + β by omega)
  have mR' := P_mono (show q.f ≤ q.f + β by omega)
  have lenL : P q.s - P (q.s - α) = P q.t - P (q.t - α) := by
    have := congrArg List.length eL; simpa [length_seg] using this
  have lenR : P (q.e + β) - P q.e = P (q.f + β) - P q.f := by
    have := congrArg List.length eR; simpa [length_seg] using this
  have pL : (P (q.s - α)).bodd = (P (q.t - α)).bodd := lock_pt hL fun i hi =>
    k_of_seg_eq eL (by omega) (by omega)
  have pR : (P q.e).bodd = (P q.f).bodd := lock_pt hL fun i hi =>
    k_of_seg_eq eR (by omega) (by omega)
  have pS : (P q.s).bodd = (P q.t).bodd := by
    have m1 := mod_of_bodd pL
    exact bodd_of_mod' (by omega)
  exact ⟨cs, ce, pS, pR, eL, eR⟩

/-! ### One expansion step -/

lemma last_pair {x y : ℕ} (_hx : 1 ≤ x) (hy : 1 ≤ y) (hc : (x - 1).bodd = (y - 1).bodd)
    (vx : P x = P (x - 1) + 2) (vy : P y = P (y - 1) + 1) (hy2 : 2 ≤ P y - 1) :
    k (P x - 1 - 1) ≠ k (P y - 1 - 1) := by
  have y2 : 1 ≤ y - 1 := by
    rcases Nat.eq_zero_or_pos (y - 1) with h0 | h0
    · rw [h0, P_zero] at vy; omega
    · exact h0
  rw [show P x - 1 - 1 = P (x - 1) by omega, show P y - 1 - 1 = P (y - 1) - 1 by omega, k_P,
    k_P_pred' y2, hc]
  have hb := Nat.bodd_succ (y - 1 - 1)
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel y2] at hb
  rw [hb]; cases (y - 1 - 1).bodd <;> simp

/-- The expanded configuration: cuts `P s + 1`, `P t + 1`, `P e − 1`, `P f − 1`. -/
def Pos.expand (q : Pos) : Pos := ⟨P q.s + 1, P q.t + 1, P q.e - 1, P q.f - 1⟩

/-- **One expansion step under the lock.** If both expanded centres are nonempty, the expansion
is again a configuration with the same flanks, and decodes back to `q`. -/
theorem encode {H : ℕ} (hL : PL.Lock H) {q : Pos} {α β : ℕ} (C : Cfg q α β) (hHα : H ≤ α)
    (hHβ : H ≤ β) (h1 : 2 ≤ α) (h2 : 1 ≤ β) (hp1 : P q.s + 2 < P q.e)
    (hp2 : P q.t + 2 < P q.f) : Cfg q.expand α β ∧ Up q.expand q := by
  obtain ⟨cs, ce, -, -, eL, eR⟩ := lock_par hL C hHα hHβ
  obtain ⟨hse, htf, hαs, hαt, hLf, hR, hfirst, hlast⟩ := C
  have gL := run_grow (q.s - α) α
  rw [Nat.sub_add_cancel hαs] at gL
  have gL' := run_grow (q.t - α) α
  rw [Nat.sub_add_cancel hαt] at gL'
  have gR := run_grow q.e β
  have gR' := run_grow q.f β
  have mL := P_mono (show q.s - α ≤ q.s by omega)
  have mL' := P_mono (show q.t - α ≤ q.t by omega)
  have lenL : P q.s - P (q.s - α) = P q.t - P (q.t - α) := by
    have := congrArg List.length eL; simpa [length_seg] using this
  have ls := le_P q.s
  have lt := le_P q.t
  have e1 : 1 ≤ q.e := by omega
  have f1 : 1 ≤ q.f := by omega
  have ce' : (q.e - 1).bodd = (q.f - 1).bodd := by
    have := bodd_sub (show 1 ≤ q.e by omega)
    have := bodd_sub (show 1 ≤ q.f by omega)
    simp_all
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, ?_, ?_, cs, ce⟩⟩
  · show P q.s + 1 < P q.e - 1; omega
  · show P q.t + 1 < P q.f - 1; omega
  · show α ≤ P q.s + 1; omega
  · show α ≤ P q.t + 1; omega
  · intro i hi
    show k (P q.s + 1 - α + i) = k (P q.t + 1 - α + i)
    rcases Nat.lt_or_ge i (α - 1) with hi1 | hi1
    · have := k_of_seg_eq eL (i := P q.s - P (q.s - α) + 1 - α + i) (by omega) (by omega)
      rwa [show P (q.s - α) + (P q.s - P (q.s - α) + 1 - α + i) = P q.s + 1 - α + i by omega,
        show P (q.t - α) + (P q.s - P (q.s - α) + 1 - α + i) = P q.t + 1 - α + i by omega]
        at this
    · rw [show P q.s + 1 - α + i = P q.s by omega, show P q.t + 1 - α + i = P q.t by omega,
        k_P, k_P, cs]
  · intro i hi
    show k (P q.e - 1 + i) = k (P q.f - 1 + i)
    have hPe := P_lt_succ (q.e - 1)
    rw [Nat.sub_add_cancel e1] at hPe
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [add_zero]; rw [k_P_pred' e1, k_P_pred' f1, ce']
    · have := k_of_seg_eq eR (i := i - 1) (by omega) (by omega)
      rwa [show P q.e + (i - 1) = P q.e - 1 + i by omega,
        show P q.f + (i - 1) = P q.f - 1 + i by omega] at this
  · show k (P q.s + 1) ≠ k (P q.t + 1)
    have vs := P_succ q.s
    have vt := P_succ q.t
    rcases Bool.eq_false_or_eq_true (k q.s) with ks | ks
    · have kt : k q.t = false := by revert hfirst; rw [ks]; cases k q.t <;> simp
      rw [k_P_succ ks]
      have : P q.t + 1 = P (q.t + 1) := by rw [vt, kt]; rfl
      rw [this, k_P, Nat.bodd_succ, cs]; cases q.t.bodd <;> simp
    · have kt : k q.t = true := by revert hfirst; rw [ks]; cases k q.t <;> simp
      rw [k_P_succ kt]
      have : P q.s + 1 = P (q.s + 1) := by rw [vs, ks]; rfl
      rw [this, k_P, Nat.bodd_succ, cs]; cases q.t.bodd <;> simp
  · show k (P q.e - 1 - 1) ≠ k (P q.f - 1 - 1)
    have ve := P_succ (q.e - 1)
    have vf := P_succ (q.f - 1)
    rw [Nat.sub_add_cancel e1] at ve
    rw [Nat.sub_add_cancel f1] at vf
    rcases Bool.eq_false_or_eq_true (k (q.e - 1)) with ke | ke
    · have kf : k (q.f - 1) = false := by revert hlast; rw [ke]; cases k (q.f - 1) <;> simp
      rw [ke] at ve; rw [kf] at vf
      exact last_pair e1 f1 ce' (by rw [ve]; rfl) (by rw [vf]; rfl) (by omega)
    · have kf : k (q.f - 1) = true := by revert hlast; rw [ke]; cases k (q.f - 1) <;> simp
      rw [ke] at ve; rw [kf] at vf
      exact (last_pair f1 e1 ce'.symm (by rw [vf]; rfl) (by rw [ve]; rfl) (by omega)).symm
  · show P q.e = P q.e - 1 + 1; omega
  · show P q.f = P q.f - 1 + 1; omega

/-! ### The exit tree continues past an equal-parity record -/

/-- If a record of the exit tree has equal-parity lengths and the fuel is not exhausted, the tree
contains its children for both colours. -/
lemma exits_ext (seed : Pair) : ∀ (F : ℕ) (path : List Bool) (st : Pair) (ch : List Bool)
    (r : Rec), r ∈ exits seed F path st ch → (r.a - r.b) % 2 = 0 →
    r.path.length < path.length + F → ∀ c : Bool,
    (⟨seed, r.path ++ [c], (lens r.z).1, (lens r.z).2, step r.z c⟩ : Rec) ∈
      exits seed F path st ch := by
  intro F
  induction F with
  | zero => intro _ _ _ r hr; simp [exits] at hr
  | succ F ih =>
    intro path st ch r hr hpar hlen c
    rw [exits, mem_flatMap] at hr ⊢
    obtain ⟨c', hc', hr⟩ := hr
    refine ⟨c', hc', ?_⟩
    simp only [mem_cons] at hr ⊢
    right
    rcases hr with rfl | hr
    · simp only at hpar hlen ⊢
      have hcnd : (((lens st).1 - (lens st).2) % 2 == 0) = true := by simpa using hpar
      simp only [hcnd, ↓reduceIte]
      obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp at hlen; omega⟩
      rw [exits, mem_flatMap]
      exact ⟨c, by cases c <;> simp, by simp⟩
    · by_cases hcnd : (((lens st).1 - (lens st).2) % 2 == 0) = true
      · simp only [hcnd, ↓reduceIte] at hr ⊢
        exact ih _ _ _ r hr hpar (by simp at hlen ⊢; omega) c
      · simp [hcnd] at hr

/-! ### Corollary C -/

lemma lens_pair (q : Pos) (h1 : q.s ≤ q.e) (h2 : q.t ≤ q.f) :
    lens q.pair = (((P q.e - P q.s : ℕ) : ℤ) - 2, ((P q.f - P q.t : ℕ) : ℤ) - 2) := by
  simp only [lens, Pos.pair, valsum_seg h1, valsum_seg h2]

/-- **Corollary C for factors, positional form.** Under a parity lock of length `H`, a pair as in
Theorem B whose flanks are at least `max(H, f_{h+5})` is a core state. -/
theorem corC_pos {H : ℕ} (hL : PL.Lock H) (p : Pos) (α β h : ℕ) (C : Cfg p α β) (hh : 1 ≤ h)
    (hu : p.e - p.s < bseq h) (hv : p.f - p.t < bseq h) (hα : fseq (h + 5) ≤ α)
    (hβ : fseq (h + 5) ≤ β) (hHα : H ≤ α) (hHβ : H ≤ β) : inCore p.pair = true := by
  obtain ⟨r0, hr0, hz0, ha0, hb0⟩ := thmB_pos p α β h C hh hu hv hα hβ
  have f2 : 2 ≤ fseq (h + 5) := fseq_two (h + 4)
  have hrec0 := hr0
  unfold records recordsF at hr0
  rw [mem_flatMap] at hr0
  obtain ⟨e, he, hr0⟩ := hr0
  rw [mem_cons] at hr0
  rcases hr0 with rfl | hr0
  · -- `(u, v)` is a core seed
    unfold inCore
    exact List.any_eq_true.mpr ⟨e, he, by simp at hz0; simp [← hz0]⟩
  · exfalso
    have hrec : ∀ r ∈ exits e.1 12 [] e.1 [!e.2.1], r ∈ records := by
      intro r hr; unfold records recordsF; rw [mem_flatMap]; exact ⟨e, he, by simp [hr]⟩
    have key : ∀ j : ℕ, ∃ q : Pos, ∃ r ∈ exits e.1 12 [] e.1 [!e.2.1], Cfg q α β ∧
        r.z = q.pair ∧ r.a = ((q.e - q.s : ℕ) : ℤ) ∧ r.b = ((q.f - q.t : ℕ) : ℤ) ∧
        r.path.length = r0.path.length + j := by
      intro j
      induction j with
      | zero => exact ⟨p, r0, hr0, C, hz0, ha0, hb0, rfl⟩
      | succ j ih =>
        obtain ⟨q, r, hr, Cq, hz, ha, hb, hl⟩ := ih
        obtain ⟨cs, ce, pS, pE, -, -⟩ := lock_par hL Cq hHα hHβ
        have hse := Cq.se
        have htf := Cq.tf
        have hpar : (r.a - r.b) % 2 = 0 := by
          have := mod_of_bodd cs; have := mod_of_bodd ce; rw [ha, hb]; omega
        have hdep := List.all_eq_true.mp depth_le_10 r (hrec r hr)
        simp only [decide_eq_true_eq] at hdep
        have hr' := exits_ext e.1 12 [] e.1 [!e.2.1] r hr hpar (by simp; omega) q.s.bodd
        have hok := List.all_eq_true.mp exits_ok _ (hrec _ hr')
        have mse := P_mono hse.le
        have mtf := P_mono htf.le
        have hpar' : ((lens r.z).1 - (lens r.z).2) % 2 = 0 := by
          rw [hz, lens_pair q hse.le htf.le]
          have := mod_of_bodd pS; have := mod_of_bodd pE; simp only; omega
        simp only [hpar', beq_iff_eq, bne_iff_ne, ne_eq, not_true_eq_false, false_or,
          Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hok
        obtain ⟨-, ⟨hpos1, hpos2⟩, -⟩ := hok
        rw [hz, lens_pair q hse.le htf.le] at hpos1 hpos2
        simp only at hpos1 hpos2
        have hp1 : P q.s + 2 < P q.e := by omega
        have hp2 : P q.t + 2 < P q.f := by omega
        obtain ⟨Cq', hU⟩ := encode hL Cq hHα hHβ (by omega) (by omega) hp1 hp2
        refine ⟨q.expand, _, hr', Cq', ?_, ?_, ?_,
          by simp only [List.length_append, List.length_singleton, hl]; omega⟩
        · simp only; rw [hz]
          exact step_up hU hse htf Cq'.se.le Cq'.tf.le
        · simp only; rw [hz, lens_up hU hse htf Cq'.se.le Cq'.tf.le]
        · simp only; rw [hz, lens_up hU hse htf Cq'.se.le Cq'.tf.le]
    obtain ⟨q, r, hr, -, -, -, -, hl⟩ := key 11
    have hdep := List.all_eq_true.mp depth_le_10 r (hrec r hr)
    simp only [decide_eq_true_eq] at hdep
    omega

/-- **Corollary C for factors** (NOTE.md §5, last sentence). If K has a parity lock of length `H`,
and `AuB`, `AvB` are factors of K as in Theorem B with flanks `|A|, |B| ≥ max(H, f_{h+5})`,
then `(u, v)` is a core state. -/
theorem corC_factors {H : ℕ} (hL : PL.Lock H) (p q h : ℕ) (A B u v : List Bool) (hu : u ≠ [])
    (hv : v ≠ [])
    (h1 : seg p (p + (A ++ u ++ B).length) = A ++ u ++ B)
    (h2 : seg q (q + (A ++ v ++ B).length) = A ++ v ++ B)
    (hfirst : u.head? ≠ v.head?) (hlast : u.getLast? ≠ v.getLast?)
    (hh : 1 ≤ h) (hd : max u.length v.length < bseq h)
    (hA : max H (fseq (h + 5)) ≤ A.length) (hB : max H (fseq (h + 5)) ≤ B.length) :
    inCore (u, v) = true := by
  obtain ⟨su, hAu⟩ := seg_split h1
  obtain ⟨sv, hAv⟩ := seg_split h2
  have hBu := seg_split_right h1
  have hBv := seg_split_right h2
  have lu : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have lv : 1 ≤ v.length := List.length_pos_iff.mpr hv
  let pos : Pos := ⟨p + A.length, q + A.length, p + A.length + u.length, q + A.length + v.length⟩
  have hf2 := fseq_two (h + 4)
  have C : Cfg pos A.length B.length := by
    refine ⟨by simp [pos]; omega, by simp [pos]; omega, by simp [pos], by simp [pos], ?_, ?_, ?_,
      ?_⟩
    · intro i hi
      have a1 := hAu i hi; have a2 := hAv i hi; rw [a1] at a2
      simp only [pos, Nat.add_sub_cancel]; exact (Option.some.inj a2)
    · intro i hi
      have b1 := hBu i hi; have b2 := hBv i hi; rw [b1] at b2
      exact Option.some.inj b2
    · intro hk
      apply hfirst
      rw [← su, ← sv, seg_head (by omega), seg_head (by omega)]
      simp only [pos] at hk; rw [hk]
    · intro hk
      apply hlast
      rw [← su, ← sv, seg_getLast (by omega), seg_getLast (by omega)]
      simp only [pos] at hk; rw [hk]
  have := corC_pos hL pos A.length B.length h C hh (by simp [pos]; omega) (by simp [pos]; omega)
    (le_of_max_le_right hA) (le_of_max_le_right hB) (le_of_max_le_left hA)
    (le_of_max_le_left hB)
  have e : pos.pair = (u, v) := by simp only [Pos.pair, pos, su, sv]
  rwa [e] at this

end FC
end Kol
