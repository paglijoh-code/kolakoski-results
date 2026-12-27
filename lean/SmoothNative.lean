import DensityNative

/-!
# Density §5. Bounded serial search, in units of 100

A root starts at cost zero. Reject any visited node above 16,007,841
or at depth 1400. Reuse the existing biased arithmetic and smoothness
filter. A nonzero result certifies success. Node counts are diagnostic.
-/
namespace Kol.Serial
open Kol.DS

def visit (T : ByteArray) : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, _ => 0
  | n + 1, s, v, st =>
    if v > 16007841 then 0 else
    let i := s <<< 1
    let p := child (fun t a b => visit T n t a b) v st (get64 T i) 0
    if p == 0 then 0 else
    let q := child (fun t a b => visit T n t a b) v st (get64 T (i ||| 1)) 1
    if q == 0 then 0 else p + q - 1

def batch (T : ByteArray) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, s, acc =>
    let k := visit T 1400 s 0 0
    if k == 0 then 0 else batch T n (s + 1) (acc + k - 1)

/-- Build at runtime, once per batch. No tasks or other parallelism. -/
def run (depth lo count : Nat) : UInt64 :=
  batch (table 1 (dn 10000) (up 10000) depth) count (UInt64.ofNat lo) 1

def chunk26 (k : Nat) : UInt64 := run 26 (k * 2^18) (2^18)

end Kol.Serial
