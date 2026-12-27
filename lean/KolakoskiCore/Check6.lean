import KolakoskiCore.Kseq

/-! Executable checks for the range theorem (public note `results/discrepancy/range-theorem`), on K, before the proofs.
Positions are zero-based: `kk[i]` is k_{i+1}; `hh[n]` = h(n); `sg[n]` = σ(n) = P n. -/

namespace Kol
namespace RGC

def NN : ℕ := 40000
def kk : Array Bool := (pre NN).toArray
def hh : Array ℤ := (kk.toList.foldl (fun (acc : Array ℤ) b => acc.push (acc.back! + if b then 1 else -1)) #[0])
def sg : Array ℕ := (kk.toList.foldl (fun (acc : Array ℕ) b => acc.push (acc.back! + val b)) #[0])

def sgi : ℕ → ℕ → ℕ
  | 0, n => n
  | j + 1, n => sgi j (sg[n]!)

def top (a b : ℕ) : ℤ := ((List.range (b + 1 - a)).map fun t => hh[a + t]!).foldl max (hh[a]!)

-- σ(n) = (3n + h(n))/2.
#guard (List.range 20000).all fun n => 2 * (sg[n]! : ℤ) = 3 * n + hh[n]!

def L (m : ℕ) : ℕ := 3 * m
def delta (m c x j : ℕ) (T : ℕ) : ℤ :=
  top (sgi j c) (sgi j (c + T + L m)) - top (sgi j x) (sgi j (x + L m))
def code (m I c x : ℕ) : List Bool × List ℤ :=
  ((List.range (L m)).map (fun i => kk[x + i]!), (List.range I).map fun j => delta m c x j (2 ^ I))

/-- Lemma 5 on chunks: no two starts share a code. -/
def injOK (m I c : ℕ) : Bool :=
  let cs := (List.range (2 ^ I)).map fun i => code m I c (c + i)
  cs.Nodup

#guard [(1, 4, 0), (1, 6, 64), (2, 6, 128), (2, 7, 300), (3, 8, 0), (4, 8, 512)].all fun (m, I, c) => injOK m I c

/-- Remark 5′: equal words and equal deficits below level J force 2^J ∣ x′ − x. -/
def jstarOK (m I c : ℕ) : Bool :=
  (List.range (2 ^ I)).all fun i => (List.range i).all fun i' =>
    let x := c + i'; let x' := c + i
    let a := code m I c x; let b := code m I c x'
    a.1 != b.1 || (
      let J := ((List.range I).find? fun j => a.2[j]! != b.2[j]!).getD I
      (x' - x) % 2 ^ J == 0)

#guard jstarOK 1 6 0 && jstarOK 2 6 64

/-- F3(ii) in the integer form `3^j(D₀ − B) ≤ 2^j D_j ≤ 3^j(D₀ + B)`, B the range on the points. -/
def f3OK (a b j : ℕ) : Bool :=
  let pts := (List.range j).flatMap fun i => [sgi i a, sgi i b]
  let B : ℤ := (pts.map fun p => (hh[p]! : ℤ)).foldl max 0 - (pts.map fun p => (hh[p]! : ℤ)).foldl min 0
  let Bd : ℤ := ((List.range j).map fun i => |hh[sgi i b]! - hh[sgi i a]!|).foldl max 0
  let D0 : ℤ := b - a; let Dj : ℤ := (sgi j b : ℤ) - sgi j a
  B ≥ 0 && 3 ^ j * (D0 - Bd) ≤ 2 ^ j * Dj && 2 ^ j * Dj ≤ 3 ^ j * (D0 + Bd)

#guard (List.range 40).all fun a => (List.range 30).all fun d => (List.range 9).all fun j => f3OK a (a + d) j

/-- Lemma 7 step 2: for y in Y_j(x), H_R(y) − H_m(y) ≥ δ_j(x). -/
def Hb (b y : ℕ) : ℤ := top (y - b) (y + b)
def transferOK (m I c R : ℕ) : Bool :=
  (List.range (2 ^ I)).all fun i => (List.range I).all fun j =>
    let x := c + i
    (List.range (sgi j (x + 2 * m) - sgi j (x + m))).all fun t =>
      let y := sgi j (x + m) + t
      Hb R y - Hb m y ≥ delta m c x j (2 ^ I)

#guard transferOK 1 4 16 256 && transferOK 2 4 32 256

end RGC
end Kol
