import ReturnArms

namespace Kol.ReturnExamples
open Kol.ReturnGaps

def word (a j : ℕ) := (seg (right^[j] (a+1)) (left^[j] (left a))).map val

theorem examples :
    (pre 37).map val =
    [1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1] ∧
    P (P 14) ≤ 38 ∧ 18 ≤ P (P 8) ∧ P 18 ≤ 38 ∧ 15+8 ≤ P 15 ∧
    P^[3] 11 = 37 ∧ P^[3] 5 = 15 ∧ P^[2] 15 = 34 ∧ P^[4] 7 = 34 ∧
    [0,1,2].map (word 12) = [[1,2,1,1,2],[1,1,2,1,2],[1,2,2,1,2]] ∧
    word 13 0 = [2,1,1,2,2] ∧
    [0,1,2].map (word 14) = [[1,1,2,2,1],[1,2,2,1,1],[2,2,1,1,2]] := by
  decide +kernel

def strip (b : Bool) (w : List Bool) := (E b w).tail.dropLast

def grows (w : List Bool) : Bool :=
  decide (2 ≤ w.count true) &&
    [true,false].all fun b =>
      let v := strip b w
      decide (w.length ≤ v.length) &&
        (if w.count true == 2 then
          let twos := (List.range w.length).filter (fun i => w[i]?.getD false)
          (twos.map Nat.bodd).count true == 1 &&
            v.count true == (if w.length == 7 && !b then 4 else w.length / 2)
        else true) &&
        [true,false].all fun d => decide (w.length < (strip d v).length)

theorem middle {n : ℕ} (a : ℕ) (lo : 6 ≤ n) (hi : n ≤ 8) :
    grows (seg a (a+n)) = true := by
  have H : ∀ i : Fin 3, (MR.cand (6+i.val)).all grows = true := by decide +kernel
  have h := H ⟨n-6,by omega⟩
  rw [show 6+(⟨n-6,by omega⟩ : Fin 3).val = n by dsimp; omega] at h
  exact List.all_eq_true.mp h _ (MR.mem_cand n (by omega) a)

#print axioms examples
#print axioms middle
end Kol.ReturnExamples
