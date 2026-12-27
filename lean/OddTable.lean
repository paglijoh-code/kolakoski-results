import OddCover

namespace Kol.OddChoice
open Kol.Seeds

def strings : ℕ → List Word
  | 0 => [[]]
  | n+1 => (strings n).map (false :: ·) ++ (strings n).map (true :: ·)

lemma listed (w : Word) (n : ℕ) : w ∈ strings n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [strings]
  | succ n ih =>
    cases w with
    | nil => simp [strings]
    | cons a w => cases a <;> simp [strings,ih]

def allowedSite : Bool → Word → Bool
  | _,[] => true
  | b,c::w => (b || !c) && allowedSite (!b) w

def clean : Word → Bool
  | a::b::c::w => (!(a == b && b == c)) && clean (b::c::w)
  | _ => true

def table (b : Bool) (n : ℕ) := ((strings n).filter (fun w =>
    allowedSite b w && clean w && w != [true,false,true,false,true] &&
      w != [false,true,false,true,false])).map (fun w => (w,(E b w).tail.dropLast))

private abbrev I := false
private abbrev T := true

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem rows :
    table true 3 = [([I,I,T],[I,T]),([T,I,I],[T,I]),([T,I,T],[T,I,T])] ∧
    table false 3 = [([I,T,I],[T,T])] ∧
    table true 4 = [([I,I,T,I],[I,T,T]),([T,I,T,I],[T,I,T,T])] ∧
    table false 4 = [([I,T,I,I],[T,T,I]),([I,T,I,T],[T,T,I,T])] ∧
    table true 5 = [([I,I,T,I,I],[I,T,T,I]),([I,I,T,I,T],[I,T,T,I,T]),
      ([T,I,T,I,I],[T,I,T,T,I])] ∧ table false 5 = [] := by decide +kernel

#print axioms rows
end Kol.OddChoice
