import KolakoskiCore.Parity

/-! Executable checks for the parity identities of `Parity.lean`. -/

namespace Kol

private def bits : List Bool := [false, true]

-- fair.cc `tags()`, transcribed: every even word of length l ≤ 10 with an even number of ones.
-- `lift z a` in fair.cc is `E a z`; bits are letters minus one, so bit 0 = letter 1 = `false`.
#guard (List.range 6).all fun h => (allLists (2 * h)).all fun w =>
  ones w % 2 == 1 || (
    let l := w.length; let a := ones w; let o := ones (evens w) % 2; let d := ones (q01 w) % 2
    bits.all (fun x =>
      let z := cx x w
      let xv := if x then (l / 2) % 2 else 0
      let u := (a / 2 + xv) % 2; let i := (o + xv) % 2
      let w1 := E false z; let w2 := E false w1
      (w1.length / 2) % 2 == u && w2.length % 2 == i &&
      (i == 1 || ((E false w2).length + (E false (E false (E true z))).length) % 2 == u)) &&
    ((l / 2) % 2 == 1 || (a / 2) % 2 == 1 || o == 1 ||
      ((E false (E false (E false w))).length + (E false (E false (E false (comp w)))).length) % 2 == d))

-- The proved forms are stronger: all y, z, z' (words of length ≤ 10).
#guard (List.range 6).all fun h => (allLists (2 * h)).all fun w =>
  ones w % 2 == 1 || bits.all fun x => bits.all fun y => bits.all fun z => bits.all fun z' =>
    2 * ((E z' (E z (E y (cx x w)))).length + (E z' (E z (E (!y) (cx x w)))).length)
      == 9 * (E y (cx x w)).length

#guard (List.range 4).all fun h => (allLists (4 * h)).all fun w =>
  !(ones w % 4 == 0 && ones (evens w) % 2 == 0) || bits.all fun y => bits.all fun z => bits.all fun z' =>
    ((E z' (E z (E y w))).length + (E z' (E z (E y (comp w)))).length) % 2 == ones (q01 w) % 2

-- (22) for p = 1..4 and L ≤ 12.
#guard (List.range 4).all fun p => (List.range 13).all fun L =>
  ((List.range L).map fun j => ((List.range j).map fun i =>
    (((j : ℤ) - i + 1) ^ (p + 1) - 2 * ((j : ℤ) - i) ^ (p + 1) + ((j : ℤ) - i - 1) ^ (p + 1))).sum).sum
    == (L : ℤ) ^ (p + 1) - L

-- (24): the honest sum over phases and offset pairs against the closed form, words of length 2..10.
#guard (List.range 9).all fun n => (allLists (n + 2)).all fun w =>
  let x := w.headD false; let y := w.getLastD false
  2 * K2sum w == (val x * val y : ℤ) * (9 + (-1) ^ (w.length - 1)) *
    (9 + if x = false ∧ y = false then (-1) ^ (valsum w.dropLast) else 0)

end Kol
