import ColBounds
import ColSupply

namespace Kol.Columns.Balance
open Kol.DB Kol.Dek List

def frame (b : Bool) (x : Word) : Word :=
  [!b] ++ E b x ++ [b ^^ x.length.bodd]

lemma framed {w : Word} (hw : Smooth w) (ne : inner w ≠ []) :
    ∃ b, frame b (inner w) <:+: w := by
  cases w with
  | nil => exact False.elim (ne rfl)
  | cons a t =>
    unfold inner at ne ⊢
    generalize he : rl (a::t) = runs at ne ⊢
    cases runs with
    | nil => exact False.elim (ne rfl)
    | cons x r =>
      cases r using List.reverseRecOn with
      | nil => exact False.elim (ne rfl)
      | append_singleton m y =>
        simp only [tail_cons,dropLast_concat]
        have em : (m.map (· == 2)).map val = m := by
          apply map_val_two
          intro n hn
          have mem : n ∈ rl (a::t) := by rw [he]; simp [hn]
          have := rl_pos _ n mem
          have := hw 0 n mem
          omega
        have hx := rl_pos (a::t) x (by rw [he]; simp)
        have hy := rl_pos (a::t) y (by rw [he]; simp)
        have ex : x = (x-1)+1 := by omega
        have ey : y = (y-1)+1 := by omega
        refine ⟨!a,replicate (x-1) a,replicate (y-1) ((!a) ^^ m.length.bodd),?_⟩
        have recov := unrl_rl a t
        rw [he,unrl,unrl_append,unrl] at recov
        rw [frame,E_unrl,em,length_map]
        conv at recov =>
          lhs
          arg 1
          rw [ex,replicate_succ']
        rw [ey,replicate_succ] at recov
        simpa [append_assoc,unrl] using recov

lemma extendWing {n : ℕ} {u : Word} {c : Bool} (h : wing c n <+: u) :
    wing c (n+1) <+: E c u ++ [c ^^ u.length.bodd] := by
  obtain ⟨t,rfl⟩ := h
  rw [wing,E_append]
  cases t with
  | nil => simp
  | cons a t =>
    cases a <;> simp [E,val,List.append_assoc]

lemma splitFrame (b : Bool) (x y : Word) :
    frame b (x ++ y) =
    ([!b] ++ E b x) ++ (E (b ^^ x.length.bodd) y ++
      [(b ^^ x.length.bodd) ^^ y.length.bodd]) := by
  simp [frame,E_append,Nat.bodd_add]

lemma reverseLeft (b : Bool) (x : Word) (p : (b ^^ x.length.bodd) = true) :
    ([!b] ++ E b x).reverse = E false x.reverse ++ [false ^^ x.reverse.length.bodd] := by
  rw [reverse_append,E_reverse,length_reverse]
  have e : (b ^^ (!x.length.bodd)) = false ∧ (!b) = x.length.bodd := by
    revert p
    cases b <;> cases x.length.bodd <;> decide
  rw [e.1,e.2]; simp

end Kol.Columns.Balance
