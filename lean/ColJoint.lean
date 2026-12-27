import ColTargets
namespace Kol.Columns
open Kol.ReturnPads Kol.ReturnGaps Kol.HitPaths

def joint (z : ℕ) := phs 13 z = phs 13 14 ∧ seg (z-2) (z+3) = [false,false,true,false,false]

lemma padAt {a b d n x : ℕ} (h : Shift (n+1) a b d) (l : 2 ≤ a) (m : a ≤ x) (u : x ≤ b) :
    ∃ e, Shift n (left a) (right b) e ∧ P x + e = P (x+d) := by
  obtain ⟨e,s,_,_,f⟩ := Ages.one l (m.trans u) h
  have k := f x m u
  unfold left at k
  have := le_P x
  have := le_P (x+d)
  exact ⟨e,s,by omega⟩

theorem site15 {y : ℕ} (l : 4 < y) (h : phs 16 y = bits4) : joint (P^[3] y) := by
  let d := y-4
  have dy : 4+d = y := by omega
  have s : Shift 16 4 4 d := ⟨by omega,by rw [seg_self,seg_self],by rw [dy,h,target4]⟩
  obtain ⟨e,t,f⟩ := padAt s (by decide) (x := 4) le_rfl le_rfl
  change Shift 15 5 7 e at t
  obtain ⟨i,p,g⟩ := padAt t (by decide) (x := 6) (by decide) (by decide)
  change Shift 14 6 11 i at p
  obtain ⟨j,q,v⟩ := padAt p (by decide) (x := 9) (by decide) (by decide)
  change Shift 13 8 18 j at q
  rw [dy] at f
  change 6+e = P y at f
  change 9+i = P (6+e) at g
  change 14+j = P (9+i) at v
  change joint (P (P (P y)))
  rw [← f,← g,← v]
  refine ⟨(q.inner (x := 14) (z := 14) (by decide) le_rfl (by decide)).bits.symm,?_⟩
  rw [show 14+j-2 = 12+j by omega,show 14+j+3 = 17+j by omega,
    ← (q.inner (x := 12) (z := 17) (by decide) (by decide) (by decide)).eq]
  decide

def three (b : Bool) : Word :=
  [true,true,true,false,true,true,false,false,true,true,false,true] ++ [b]
def four (b : Bool) : Word :=
  [false,false,true,false,true,false,true,true,false,true,true,false] ++ [b]

theorem fourGaps (s : Seed) (a : Fixed (three false)) (b : Fixed (four true)) :
    Frequent (fun y => phs 13 y = phs 13 3) (2^103) ∧
    Frequent (fun y => phs 13 y = three true) (2^103) ∧
    Frequent (fun y => phs 13 y = phs 13 4) (2^103) ∧
    Frequent (fun y => phs 13 y = four false) (2^103) := by
  have k : phs 13 4 = four true := by rw [← take_phs (show 13 ≤ 16 by decide),target4]; rfl
  rw [target3,k]
  exact ⟨gaps s a,gaps s (neighbour a),gaps s b,gaps s (neighbour b)⟩

theorem changes (s : Seed) (a : Fixed (three false)) (b : Bool) :
    Frequent (fun z => Turn z true ∧ phs 11 z = phs 11 5 ∧
      (phs 12 z = phs 12 5 ↔ b = false)) (2^105) := by
  have g : Fixed (three b) := by cases b; exact a; exact neighbour a
  intro n
  obtain ⟨x,l,r⟩ := ceilCut 1 (n+1)
  change n+1 ≤ P x at l
  change P x < n+1+2 at r
  obtain ⟨y,u,v,e⟩ := gaps s g x
  change phs 13 y = three b at e
  have j := stretch u
  have m := P_mono u
  have hy : 1 ≤ y := by
    by_contra! k
    rw [show y = 0 by omega,P_zero] at m
    omega
  refine ⟨P y,by omega,by omega,?_⟩
  have t := target3
  rw [phs_succ] at e t
  change y.bodd :: phs 12 (P y) = true :: (three b).tail at e
  change true :: phs 12 5 = true :: bits3.tail at t
  obtain ⟨o,p⟩ := List.cons.inj e
  have w := (List.cons.inj t).2
  refine ⟨⟨by rw [SQ.k_pred_P hy,o],by rw [k_P,o]⟩,?_,?_⟩
  · rw [← take_phs (show 11 ≤ 12 by decide),← take_phs (show 11 ≤ 12 by decide) 5,p,w]
    rfl
  · rw [p,w]; cases b <;> decide

#print axioms site15
#print axioms fourGaps
#print axioms changes
end Kol.Columns
