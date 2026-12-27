import DensityNative
import Std

namespace Kol.Columns.Balance
open Kol.DS

abbrev Row := UInt64 × Int
abbrev Index := Std.HashMap UInt64 Nat
abbrev Cert := Array Row × Index

def gain (sign b : Bool) : Int := if sign == b then 19 else -21

def relax (sign : Bool) (a : Cert) : Cert := Id.run do
  let mut rows := a.1
  let mut ids := a.2
  for i in [:rows.size] do
    let (st,x) := rows[i]!
    for b in [false,true] do
      let y := x + gain sign b
      let t := push 5 st (if b then 1 else 0)
      if t != 0 then
        match ids[t]? with
        | none =>
          ids := ids.insert t rows.size
          rows := rows.push (t,y)
        | some j =>
          if rows[j]!.2 < y then rows := rows.set! j (t,y)
  return (rows,ids)

/-- The discovery order and convergence rate are irrelevant to validity. -/
def build (sign : Bool) : Cert := Id.run do
  let mut a : Cert := (#[(0,0)],(∅ : Index).insert 0 0)
  for _ in [:200] do a := relax sign a
  return a

def successor (a : Cert) (t : UInt64) (x : Int) :=
  (a.1[a.2[t]?.getD 0]?).any (fun r => decide (r.1 = t ∧ x ≤ r.2))

def checkRow (sign : Bool) (a : Cert) (r : Row) :=
  decide (r.2 ≤ 77) && [false,true].all fun b =>
    let t := push 5 r.1 (if b then 1 else 0)
    t == 0 || successor a t (r.2 + gain sign b)

def check (sign : Bool) (a : Cert) :=
  successor a 0 0 && a.1.all (checkRow sign a)

end Kol.Columns.Balance
