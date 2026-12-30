/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KcBud
import SrEnt
import EsBridge

/-!
# Odd observables on the tiles of a row: the inequality (B.2)

`results/measures/keane-criteria`, Appendix B.4. The observable is `φ = g ∘ kz j`, a function of
the typed key of the `j`-tile of the origin, with `φ (cpl x) = -φ x`.
-/

namespace Kol
namespace Kc

open Finset Kol.Keane
open Kol.FG
open Kol.TZ (tl th hd st tileAvg ln DD_cpl st_cpl hd_cpl)
open Kol.TT (zsh zsh_zsh)
open Kol.OM (cpl)
open Kol.Sr (pt pt_type)

variable {g : List Bool → ℝ} {j : ℕ}

/-- The observable attached to a function of `j`-keys. -/
noncomputable def ob (g : List Bool → ℝ) (j : ℕ) (x : ℤ → Bool) : ℝ := g (kz j x)

lemma avg_type (g : List Bool → ℝ) {d : ℕ} (h : j ≤ d) {x y : ℤ → Bool} (hx : x ∈ TT.Xs)
    (hy : y ∈ TT.Xs) (k : kz d x = kz d y) : tileAvg d (ob g j) x = tileAvg d (ob g j) y := by
  classical
  have e : ∀ x, tileAvg d (ob g j) x = ∑ v ∈ KS j, g v * pt j d v x := fun x => by
    simp only [pt, tileAvg, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single_of_mem (kz j (zsh z x)) (kz_mem_KS _ _)]
    · rw [Set.indicator_of_mem (by exact rfl), mul_one]; rfl
    · intro v _ hv
      rw [Set.indicator_of_notMem (fun h => hv (Eq.symm h)), mul_zero]
  rw [e, e]
  exact Finset.sum_congr rfl fun v _ => by rw [pt_type h hx hy k]

lemma th_cpl' (n : ℕ) (x : ℤ → Bool) : th n (cpl x) = th n x := by
  cases n with
  | zero => rfl
  | succ n => simp only [th, DD_cpl, st_cpl, hd_cpl, rs_cpl]

lemma avg_cpl (hg : ∀ x, ob g j (cpl x) = -ob g j x) (d : ℕ) (x : ℤ → Bool) :
    tileAvg d (ob g j) (cpl x) = -tileAvg d (ob g j) x := by
  rw [tileAvg, tileAvg, ln, ln, tl_cpl, th_cpl', ← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun z _ => hg _

/-- The point of the row at the left end of the `d`-tile of the cut `a`. -/
noncomputable def lp' (d a : ℕ) : ℤ → Bool := zsh ((P^[d] a : ℕ) : ℤ) Kz

lemma lp_mem (d a : ℕ) : lp' d a ∈ TT.Xs := TT.zsh_mem_Xs Kz_mem_Xs _

lemma P_it_lt (d a : ℕ) : P^[d] a < P^[d] (a + 1) := P_iter_lt d a

lemma lp_kz (d a : ℕ) : kz d (lp' d a) = keyK d a := (kz_Kz d ⟨le_rfl, P_it_lt d a⟩).1

/-- The average of the observable on the `d`-tile of `a`. -/
noncomputable def av (g : List Bool → ℝ) (j d a : ℕ) : ℝ := tileAvg d (ob g j) (lp' d a)

lemma TL_cast (d a : ℕ) : (TL d a : ℤ) = (P^[d] (a + 1) : ℕ) - (P^[d] a : ℕ) := by
  have h := kz_Kz d ⟨le_rfl, P_it_lt d a⟩
  have := ln_int d (lp_mem d a)
  rw [lp_kz] at this
  rw [TL, ← this, lp', h.2.1, h.2.2]; ring

lemma av_sum (g : List Bool → ℝ) (j d a : ℕ) :
    (TL d a : ℝ) * av g j d a =
      ∑ z ∈ Ico ((P^[d] a : ℕ) : ℤ) (P^[d] (a + 1) : ℕ), ob g j (zsh z Kz) := by
  have h := kz_Kz d ⟨le_rfl, P_it_lt d a⟩
  have hl : ln d (lp' d a) = TL d a := by rw [ln_eq d (lp_mem d a), lp_kz]; rfl
  have hp := TZ.ln_pos d (lp_mem d a)
  rw [av, tileAvg, hl, mul_div_cancel₀ _ (hl ▸ hp).ne', lp', h.2.1, h.2.2]
  have := Finset.sum_Ico_add' (fun z => ob g j (zsh z Kz)) (((P^[d] a : ℕ) : ℤ) - (P^[d] a : ℕ))
    (((P^[d] (a + 1) : ℕ) : ℤ) - (P^[d] a : ℕ)) ((P^[d] a : ℕ) : ℤ)
  rw [sub_add_cancel, sub_add_cancel] at this
  rw [← this]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [zsh_zsh]

lemma cells (F : ℤ → ℝ) (n k A : ℕ) :
    ∑ x ∈ Ico (P^[k] A) (P^[k] (A + 1)),
      ∑ z ∈ Ico ((P^[n] x : ℕ) : ℤ) (P^[n] (x + 1) : ℕ), F z =
      ∑ z ∈ Ico ((P^[n + k] A : ℕ) : ℤ) (P^[n + k] (A + 1) : ℕ), F z := by
  have h := Es.sum_Ico_cells F (fun l => ((P^[n] (P^[k] A + l) : ℕ) : ℤ))
    (fun l => by exact_mod_cast (P_it_lt n (P^[k] A + l)).le) (P^[k] (A + 1) - P^[k] A)
  rw [Finset.sum_Ico_eq_sum_range, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [Nat.add_sub_cancel' (P_it_lt k A).le, Nat.add_zero] at h
  exact h.symm

lemma sum_kids_av (g : List Bool → ℝ) (j n k A : ℕ) :
    ∑ x ∈ Ico (P^[k] A) (P^[k] (A + 1)), (TL n x : ℝ) * av g j n x =
      TL (n + k) A * av g j (n + k) A := by
  rw [av_sum, ← cells]
  exact Finset.sum_congr rfl fun x _ => av_sum g j n x

lemma sum_kids_TL (n k A : ℕ) :
    ∑ x ∈ Ico (P^[k] A) (P^[k] (A + 1)), (TL n x : ℝ) = TL (n + k) A := by
  have e : ∀ d a, (TL d a : ℝ) =
      ∑ z ∈ Ico ((P^[d] a : ℕ) : ℤ) (P^[d] (a + 1) : ℕ), (1 : ℝ) := fun d a => by
    rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one, ← TL_cast, Int.toNat_natCast]
  rw [e, ← cells]
  exact Finset.sum_congr rfl fun x _ => e n x

/-- The energy of a row of `d`-tiles. -/
noncomputable def Uf (g : List Bool → ℝ) (j d s : ℕ) : ℝ :=
  ∑ a ∈ row s, (TL d a : ℝ) * av g j d a ^ 2

lemma sum_fib (n k q : ℕ) (F : ℕ → ℝ) (A : {x // x ∈ row q}) :
    ∑ i : {x // x ∈ row (q + k)} with (lnw n k q).par i = A, F i =
      ∑ x ∈ Ico (P^[k] A.1) (P^[k] (A.1 + 1)), F x := by
  classical
  refine Finset.sum_bij (fun i _ => i.1) (fun i hi => ?_) (fun i _ i' _ h => Subtype.ext h)
    (fun x hx => ?_) fun _ _ => rfl
  · exact (Tgt.mem_children A.2).1 ⟨i.2, congrArg Subtype.val (Finset.mem_filter.1 hi).2⟩
  · obtain ⟨h1, h2⟩ := (Tgt.mem_children A.2).2 hx
    exact ⟨⟨x, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext h2⟩, rfl⟩

lemma lnw_w (n k q : ℕ) (i : {x // x ∈ row (q + k)}) : (lnw n k q).w i = TL (n + 1) i := by
  rw [TL_succ]; rfl

lemma lnw_Mval (n k q : ℕ) (A : {x // x ∈ row q}) : (lnw n k q).M A = TL (n + 1 + k) A := by
  rw [← sum_kids_TL, ← sum_fib n k q fun x => (TL (n + 1) x : ℝ)]
  exact Finset.sum_congr rfl fun i _ => lnw_w n k q i

/-- Conditional averaging. -/
lemma pyth (g : List Bool → ℝ) (j n k q : ℕ) :
    ∑ i : {x // x ∈ row (q + k)}, (lnw n k q).w i *
      (av g j (n + 1 + k) ((lnw n k q).par i) - av g j (n + 1) i) ^ 2 =
      Uf g j (n + 1) (q + k) - Uf g j (n + 1 + k) q := by
  classical
  have h1 : Uf g j (n + 1) (q + k) =
      ∑ i : {x // x ∈ row (q + k)}, (TL (n + 1) i : ℝ) * av g j (n + 1) i ^ 2 :=
    (Finset.sum_coe_sort (row (q + k)) fun a => (TL (n + 1) a : ℝ) * av g j (n + 1) a ^ 2).symm
  have h2 : Uf g j (n + 1 + k) q =
      ∑ A : {x // x ∈ row q}, (TL (n + 1 + k) A : ℝ) * av g j (n + 1 + k) A ^ 2 :=
    (Finset.sum_coe_sort (row q) fun a => (TL (n + 1 + k) a : ℝ) * av g j (n + 1 + k) a ^ 2).symm
  rw [h1, h2, ← Finset.sum_fiberwise _ (lnw n k q).par, ← Finset.sum_fiberwise _ (lnw n k q).par,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  have a1 := sum_kids_TL (n + 1) k A
  have a2 := sum_kids_av g j (n + 1) k A
  rw [← sum_fib n k q fun x => (TL (n + 1) x : ℝ)] at a1
  rw [← sum_fib n k q fun x => (TL (n + 1) x : ℝ) * av g j (n + 1) x] at a2
  set b := av g j (n + 1 + k) A with hb
  have e : ∀ i ∈ (Finset.univ.filter fun i => (lnw n k q).par i = A), (lnw n k q).w i *
      (av g j (n + 1 + k) ((lnw n k q).par i) - av g j (n + 1) i) ^ 2 =
      b ^ 2 * TL (n + 1) i - 2 * b * (TL (n + 1) i * av g j (n + 1) i) +
        TL (n + 1) i * av g j (n + 1) i ^ 2 := by
    intro i hi
    rw [lnw_w, (Finset.mem_filter.1 hi).2, ← hb]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, a1, a2]
  ring

/-- Two copies of a masked type have averages equal up to the hidden bit. -/
lemma av_copy (hg : ∀ x, ob g j (cpl x) = -ob g j x) {n a b : ℕ} (hj : j ≤ n + 1)
    (h : keyK n a = keyK n b) :
    av g j (n + 1) a = si (hb n a) * si (hb n b) * av g j (n + 1) b := by
  have ka : kz (n + 1) (lp' (n + 1) a) = keyK n a ++ [hb n a] := by rw [lp_kz, keyK_snoc]
  have kb : kz (n + 1) (lp' (n + 1) b) = keyK n b ++ [hb n b] := by rw [lp_kz, keyK_snoc]
  rcases eq_or_ne (hb n a) (hb n b) with e | e
  · have : si (hb n b) * si (hb n b) = 1 := by unfold si; split_ifs <;> norm_num
    rw [e, this, one_mul]
    exact avg_type g hj (lp_mem _ _) (lp_mem _ _) (by rw [ka, kb, h, e])
  · have : si (hb n a) * si (hb n b) = -1 := by
      revert e; unfold si; cases hb n a <;> cases hb n b <;> simp
    rw [this, neg_one_mul, av, av, ← avg_cpl hg]
    refine avg_type g hj (lp_mem _ _) (cpl_mem_Xs (lp_mem _ _)) ?_
    rw [kz_succ] at kb
    obtain ⟨h1, h2⟩ := List.append_inj' kb rfl
    rw [ka, kz_cpl, h1, List.singleton_inj.1 h2, h]
    congr 2
    revert e; cases hb n a <;> cases hb n b <;> simp

lemma sign_bd (u u' o o' : Bool) (b b' y : ℝ) :
    (si u * b - si (o ^^ o') * (si u' * b')) ^ 2 ≤
      2 * (b - y) ^ 2 + 2 * (b' - si (u' ^^ o') * si (u ^^ o) * y) ^ 2 := by
  have h : ∀ s : ℝ, s ^ 2 = 1 → (b - s * b') ^ 2 ≤ 2 * (b - y) ^ 2 + 2 * (b' - s * y) ^ 2 := by
    intro s hs
    nlinarith [sq_nonneg (b + s * b' - 2 * y), hs, mul_self_nonneg (b' - s * y),
      congrArg (· * b' ^ 2) hs, congrArg (· * y ^ 2) hs, congrArg (· * (b' * y)) hs]
  have h1 := h (si (u' ^^ o') * si (u ^^ o)) (by rw [mul_pow, si_sq, si_sq, one_mul])
  refine le_trans (le_of_eq ?_) h1
  cases u <;> cases u' <;> cases o <;> cases o' <;> simp only [si] <;> norm_num <;> ring

lemma edge_bd (hg : ∀ x, ob g j (cpl x) = -ob g j x) {n k q : ℕ} (hj : j ≤ n + 1)
    {i i' : {x // x ∈ row (q + k)}} (he : (i, i') ∈ (lnw n k q).E) :
    (si (hb (n + k) (parent k i)) * av g j (n + 1 + k) (parent k i) -
      si (ofs n k i ^^ ofs n k i') *
      (si (hb (n + k) (parent k i')) * av g j (n + 1 + k) (parent k i'))) ^ 2 ≤
      2 * (av g j (n + 1 + k) (parent k i) - av g j (n + 1) i) ^ 2 +
      2 * (av g j (n + 1 + k) (parent k i') - av g j (n + 1) i') ^ 2 := by
  have h0 : keyK n i' = keyK n i := (mem_redges.1 (Finset.mem_filter.1 he).2).2.2.2.1
  rw [av_copy (g := g) (j := j) hg hj h0, hb_split n k i, hb_split n k i']
  exact sign_bd _ _ _ _ _ _ _

/-- **(B.2)**, multiplied by the total length. -/
theorem b_two (hg : ∀ x, ob g j (cpl x) = -ob g j x) (n k q m : ℕ) (hj : j ≤ n + 1) :
    ∑ A, (lnw n k q).M A * (lnw n k q).eta m A * av g j (n + 1 + k) A ^ 2 ≤
      2 * m * (Uf g j (n + 1) (q + k) - Uf g j (n + 1 + k) q) := by
  classical
  set G := lnw n k q with hG
  set f : {x // x ∈ row q} → ℝ := fun A => si (hb (n + k) A) * av g j (n + 1 + k) A with hf
  set X : {x // x ∈ row (q + k)} → ℝ := fun i =>
    G.w i * (av g j (n + 1 + k) (G.par i) - av g j (n + 1) i) ^ 2 with hX
  have hX0 : ∀ i, 0 ≤ X i := fun i => mul_nonneg (G.w0 i) (sq_nonneg _)
  have h1 := G.b_one m f
  have e1 : ∀ A, G.M A * G.eta m A * f A ^ 2 =
      G.M A * G.eta m A * av g j (n + 1 + k) A ^ 2 := fun A => by
    have : si (hb (n + k) A) ^ 2 = 1 := by unfold si; split_ifs <;> norm_num
    rw [hf]; simp only [mul_pow, this, one_mul]
  simp only [e1] at h1
  have s1 : ∑ e ∈ G.E, X e.1 ≤ ∑ i, X i := by
    rw [← Finset.sum_image (f := X) (g := Prod.fst) fun e he e' he' h => G.fst_inj e he e' he' h]
    exact Finset.sum_le_univ_sum_of_nonneg hX0
  have s2 : ∑ e ∈ G.E, X e.2 ≤ ∑ i, X i := by
    rw [← Finset.sum_image (f := X) (g := Prod.snd) fun e he e' he' h => G.snd_inj e he e' he' h]
    exact Finset.sum_le_univ_sum_of_nonneg hX0
  have h2 : G.dir f ≤ 2 * ∑ e ∈ G.E, X e.1 + 2 * ∑ e ∈ G.E, X e.2 := by
    rw [Web.dir, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    refine (mul_le_mul_of_nonneg_left (edge_bd hg hj he) (G.w0 _)).trans_eq ?_
    have := G.w_eq e he
    simp only [hX]
    rw [← this]
    change G.w e.1 * (2 * (av g j (n + 1 + k) (G.par e.1) - av g j (n + 1) e.1) ^ 2 +
      2 * (av g j (n + 1 + k) (G.par e.2) - av g j (n + 1) e.2) ^ 2) = _
    ring
  rw [← pyth g j n k q]
  refine h1.trans ?_
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : 1 / 2 * G.dir f ≤ 2 * ∑ i, X i := by linarith
  calc (m : ℝ) * (1 / 2 * G.dir f) ≤ m * (2 * ∑ i, X i) := mul_le_mul_of_nonneg_left h3 hm
    _ = 2 * m * ∑ i, X i := by ring

end Kc
end Kol
