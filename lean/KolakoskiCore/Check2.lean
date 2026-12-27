import KolakoskiCore.Kseq

/-! Executable checks for records, roles and keys (run before the proofs; kept as regression checks). -/

namespace Kol

-- `K = 1221121221221121122…` (first 19 letters; `true = 2`).
#guard (pre 19).map val = [1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2]

-- Rows `u_r` by the recursion `P`.
#guard (List.range 12).map u = [2, 3, 5, 7, 10, 15, 23, 34, 50, 75, 113, 170]

-- Σ_y L_n(y) = 2·3ⁿ for n ≤ 6.
#guard (List.range 7).all fun n => ((allLists (n + 1)).map Lty).sum == 2 * 3 ^ n

-- Records: encode then decode is the identity, depth ≤ 5, both letters.
#guard (List.range 6).all fun n => (allRoles n).all fun ρ =>
  [false, true].all fun c => dec n (enc c ρ) == (c, ρ)

-- Records: all encodings are distinct and valid, so their number is 2·3ⁿ = Σ L.
#guard (List.range 6).all fun n =>
  let rs := (allRoles n).flatMap fun ρ => [enc false ρ, enc true ρ]
  rs.Nodup && rs.all fun r => r.1.length == n + 1 && decide (r.2 < Lty r.1)

-- Block triangularity: the number of blocks of `H = h+1` roles whose key prefix is `z`
-- equals `Σ_{c∈W_h(z)} c`, for every single key `z`, `h ≤ 4`.
#guard (List.range 5).all fun h => (allLists (h + 1)).all fun z =>
  (allRoles (h + 1)).countP (fun b => pat h b == z) == valsum (Wty z)

-- Triangularity proper: the prefix does not depend on the starting record (h ≤ 3).
#guard (List.range 4).all fun h => (allRoles (h + 1)).all fun b =>
  [([true, false, true], 2), ([false], 0), ([true, true, false, false], 5)].all fun r =>
    (upMany b r).1.take (h + 1) == pat h b

-- Constituents of keys of cuts are the keys of their children (n ≤ 4, cuts 2..60).
#guard (List.range 5).all fun n => (List.range' 2 59).all fun x =>
  constituents (keyK (n + 1) x) == (List.range' (P x) (P (x + 1) - P x)).map (keyK n)

-- Critical depth and support at r = 8..12 (N_r = 25, 38, 57, 85, 127 from the u values above).
#guard (List.range' 8 5).map ncrit = [3, 3, 4, 4, 4]

end Kol
