/-!
# Density §5, one-letter expansions

One packed signed integer per edge. The low 26 bits store the next state.
All operations use unbounded Int and Nat. The largest layer has 2^26
entries and is built from the previous layer alone.
-/
namespace Kol.Ends

@[inline] def pack (s : Nat) (z : Int) : Int := s + 67108864 * z
@[inline] def target (e : Int) : Nat := (e % 67108864).toNat
@[inline] def weight (e : Int) : Int := e / 67108864
@[inline] def edge (t : Array Int) (s c : Nat) : Int := t[2*s+c]?.getD 0

/-- Index 4*s+2*c+x. Emit c once or twice through the lower stack s,
then flip the new top bit. -/
@[inline] def step (t : Array Int) (i : Nat) : Int :=
  let c := i / 2 % 2
  let u := edge t (i / 4) c
  if i % 2 = 0 then pack (2 * target u + (1-c)) (weight u)
  else
    let v := edge t (target u) c
    pack (2 * target v + (1-c)) (weight u + weight v)

def table : Nat → Array Int
  | 0 => #[pack 0 (-1), pack 0 1]
  | j+1 =>
    let t := table j
    Array.ofFn (fun i : Fin (2^(j+2)) => step t i.val)

def exactAt (i : Nat) (m : Int) : Bool :=
  let t := table i
  t.all (fun e => decide ((weight e).natAbs ≤ m)) &&
  t.any (fun e => decide ((weight e).natAbs = m))

def check (ms : List Int) : Bool :=
  (List.range ms.length).all fun i => exactAt i (ms[i]?.getD 0)

end Kol.Ends
