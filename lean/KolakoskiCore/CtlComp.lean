/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.CtlWord
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec

/-!
# The self-reader over `{5, 10, 15}` is computable

`X` is primitive recursive.
-/

namespace Kol
namespace CT
open Finset

lemma pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma four_pow : Primrec fun j : ℕ => 4 ^ (j + 1) :=
  pow_primrec.comp (Primrec.const 4) Primrec.succ

/-- Pattern `j` in a list. -/
def patL (j : ℕ) (l : List Bool) : Prop :=
  ∀ m < 2 * 4 ^ (j + 1) + 1, m < 4 ^ (j + 1) ∨ l.getD m false = true

instance : DecidableRel patL := fun j l => by unfold patL; infer_instance

lemma patL_iff (j : ℕ) (l : List Bool) : patL j l ↔ pat j fun m => l.getD m false := by
  unfold patL pat
  refine ⟨fun h m hm => ?_, fun h m hm => ?_⟩
  · have := Finset.mem_Icc.1 hm
    exact (h m (by omega)).resolve_left (by omega)
  · by_cases g : m < 4 ^ (j + 1)
    · exact .inl g
    · exact .inr (h m (Finset.mem_Icc.2 ⟨by omega, by omega⟩))

lemma patL_primrec : PrimrecRel patL := by
  have h1 : PrimrecRel fun (m : ℕ) (y : ℕ × List Bool) => m < 4 ^ (y.1 + 1) ∨ y.2.getD m false = true := by
    refine PrimrecPred.or ?_ ?_
    · exact Primrec.nat_lt.comp Primrec.fst (four_pow.comp (Primrec.fst.comp Primrec.snd))
    · exact Primrec.eq.comp ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
        (Primrec.const true)
  refine ((h1.forall_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (four_pow.comp Primrec.fst)))) Primrec.id)).of_eq
      fun p => ?_
  simp [patL]

lemma zl_eq (l : List Bool) : zl l = ((List.range l.length).filter fun j => patL j l).length := by
  unfold zl Zn
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext j; simp [patL_iff]

lemma zl_primrec : Primrec zl :=
  ((Primrec.list_length.comp (patL_primrec.listFilter.comp
    (Primrec.list_range.comp Primrec.list_length) Primrec.id))).of_eq fun l => (zl_eq l).symm

lemma col_primrec : Primrec₂ col := by
  have hc : ∀ c, PrimrecPred fun p : ℕ × ℕ => p.1 = c := fun c =>
    Primrec.eq.comp Primrec.fst (Primrec.const c)
  have he : PrimrecPred fun p : ℕ × ℕ => p.2 % 2 = 1 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 1)
  exact Primrec.ite (hc 0) (Primrec.const 5) (Primrec.ite (hc 1) (Primrec.const 10)
    (Primrec.ite (hc 2) (Primrec.ite he (Primrec.const 15) (Primrec.const 5))
      (Primrec.ite (hc 3) (Primrec.ite he (Primrec.const 5) (Primrec.const 15)) (Primrec.const 10))))

lemma kids_primrec : Primrec₂ kids := by
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) ?_
  have k : Primrec fun q : (ℕ × ℕ × List Bool) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have r1 : Primrec fun q : (ℕ × ℕ × List Bool) × ℕ => q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have r2 : Primrec fun q : (ℕ × ℕ × List Bool) × ℕ => q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  refine Primrec.pair (col_primrec.comp (Primrec.nat_mod.comp k (Primrec.const 5))
    (Primrec.nat_add.comp (Primrec.nat_div.comp k (Primrec.const 5)) (zl_primrec.comp r2)))
    (Primrec.list_cons.comp ?_ r2)
  exact (Primrec.eq.comp (Primrec.succ.comp Primrec.snd) r1).decide

lemma W_primrec : Primrec W := by
  have h : Primrec₂ fun (k : ℕ) (w : List (ℕ × List Bool)) =>
      w ++ kids (k + 1) (w.getD (k + 1) (5, [])) :=
    Primrec.list_append.comp Primrec.snd (kids_primrec.comp (Primrec.succ.comp Primrec.fst)
      ((Primrec.list_getD _).comp Primrec.snd (Primrec.succ.comp Primrec.fst)))
  refine (Primrec.nat_rec₁ (W 0) h).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => conv_rhs => rw [W, ← ih]

theorem X_primrec : Primrec X :=
  Primrec.fst.comp ((Primrec.list_getD _).comp W_primrec Primrec.id)

/-- **The word is computable.** -/
theorem X_computable : Computable X := X_primrec.to_comp

end CT
end Kol
