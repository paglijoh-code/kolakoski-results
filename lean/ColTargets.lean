import ColGap
namespace Kol.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def bits3 : Word := [true,true,true,false,true,true,false,false,true,true,false,true,false]
lemma target3 : phs 13 3 = bits3 := by
  rw [phs_succ 12,show P 3 = 5 by decide +kernel]
  rw [phs_succ 11,show P 5 = 7 by decide +kernel]
  rw [phs_succ 10,show P 7 = 10 by decide +kernel]
  rw [phs_succ 9,show P 10 = 15 by decide +kernel]
  rw [phs_succ 8,show P 15 = 23 by decide +kernel]
  rw [phs_succ 7,show P 23 = 34 by decide +kernel]
  rw [phs_succ 6,show P 34 = 50 by decide +kernel]
  rw [phs_succ 5,show P 50 = 75 by decide +kernel]
  rw [phs_succ 4,show P 75 = 113 by decide +kernel]
  rw [phs_succ 3,show P 113 = 170 by decide +kernel]
  rw [phs_succ 2,show P 170 = 255 by decide +kernel]
  rw [phs_succ 1,show P 255 = 382 by decide +kernel]
  decide
#print axioms target3

def bits4 : Word := [false,false,true,false,true,false,true,true,false,true,true,false,true,true,true,false]
lemma target4 : phs 16 4 = bits4 := by
  rw [phs_succ 15,show P 4 = 6 by decide +kernel]
  rw [phs_succ 14,show P 6 = 9 by decide +kernel]
  rw [phs_succ 13,show P 9 = 14 by decide +kernel]
  rw [phs_succ 12,show P 14 = 21 by decide +kernel]
  rw [phs_succ 11,show P 21 = 32 by decide +kernel]
  rw [phs_succ 10,show P 32 = 47 by decide +kernel]
  rw [phs_succ 9,show P 47 = 71 by decide +kernel]
  rw [phs_succ 8,show P 71 = 106 by decide +kernel]
  rw [phs_succ 7,show P 106 = 159 by decide +kernel]
  rw [phs_succ 6,show P 159 = 239 by decide +kernel]
  rw [phs_succ 5,show P 239 = 358 by decide +kernel]
  rw [phs_succ 4,show P 358 = 537 by decide +kernel]
  rw [phs_succ 3,show P 537 = 807 by decide +kernel]
  rw [phs_succ 2,show P 807 = 1209 by decide +kernel]
  rw [phs_succ 1,show P 1209 = 1810 by decide +kernel]
  decide
#print axioms target4
end Kol.Columns
