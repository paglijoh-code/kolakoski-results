import ReturnsRun.Scan
import ReturnsRun.L42
import ReturnsRun.Iso
import KolakoskiCore.ReturnsScan
import KolakoskiCore.ReturnsL42
import KolakoskiCore.ReturnsIso

/-!
# `returns/prefix-returns`, Theorem 4(a) with the scan run

`ScanHyp` (no cut `2 ≤ m ≤ P⁴⁸(2)` lies in `A 25`) is discharged by the verified scan
`scanOK 556582010`, run with `native_decide` in `ReturnsRun.Scan`. Lemma 4.2 (`L42Hyp`) is
discharged by the verified search and peak check of `ReturnsRun.L42`. Theorem 6 uses the
verified isolation search of `ReturnsRun.Iso`.
-/

namespace Kol.RN
open Kol

/-- **Theorem 4(a)** of the note, with no hypothesis beyond the scan. -/
theorem thm4a_K {n : ℕ} (hn : PR.H 25 < n) {a : ℕ} (ha : a ∈ PR.S n) :
    P^[46] (n + PR.gapD 25) ≤ a + 1 :=
  PR.thm4a (scanHyp_of scan_run) hn ha

/-- **Theorem 4**, (b) and (c), modulo Lemma 4.2's search (`L42Hyp`) only. -/
theorem thm4_K (hL : PR.L42Hyp) :
    (∀ n, 99667 < n → ∀ a ∈ PR.S n, 125179746 * n < a) ∧
    (∀ L p, 12476289844249 ≤ L → 1 ≤ p → p ≤ L → (∀ i, i + p < L → k (i + p) = k i) →
      (L : ℚ) / p < 1000000008 / 1000000000) :=
  PR.thm4 (scanHyp_of scan_run) hL

/-- The constant of (4.1): `D₂₅ = 17,857`. -/
theorem gapD25_K : PR.gapD 25 = 17857 := gapD25_of gap_run

/-- **(4.1)** with the note's constants: `R(n) + 1 ≥ P⁴⁶(n + 17,857)` for `n > 99,667`. -/
theorem eq41_K {n : ℕ} (hn : 99667 < n) {a : ℕ} (ha : a ∈ PR.S n) :
    P^[46] (n + 17857) ≤ a + 1 := by
  rw [← gapD25_K]; exact thm4a_K (by rw [PR.H25]; exact hn) ha

/-- **Lemma 4.2**: `P(t) ≥ (7499/5000)·t − 184` for every `t`. -/
theorem lemma42_K : PR.L42Hyp := l42_of l42_search_run l42_peak_run

/-- **Theorem 4** of the note, with no hypothesis beyond the two runs. -/
theorem thm4_full :
    (∀ n, 99667 < n → ∀ a ∈ PR.S n, 125179746 * n < a) ∧
    (∀ L p, 12476289844249 ≤ L → 1 ≤ p → p ≤ L → (∀ i, i + p < L → k (i + p) = k i) →
      (L : ℚ) / p < 1000000008 / 1000000000) :=
  thm4_K lemma42_K

/-- **Theorem 6**: a depth-seven diamond endpoint does not agree, on its letter and first `d_p`
column bits, with any `p`-periodic type, `1 ≤ p ≤ 23`. -/
theorem thm6_K {z : IS.Ty} (hz : IS.DiamondEnd z) {p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 23)
    (z' : IS.Ty) (hper : IS.PPer p z') (hag : IS.Agr (IS.dp p) z' z) : False :=
  IS.thm6 iso_run hz hp1 hp z' hper hag

/-- **Theorem 6**, itineraries: no downward itinerary from a diamond endpoint begins with
`d_p + 1` flags of period `p`, `1 ≤ p ≤ 23`. -/
theorem thm6_itinerary_K {z : IS.Ty} (hz : IS.DiamondEnd z) {p : ℕ} (hp1 : 1 ≤ p)
    (hp : p ≤ 23) (f : ℕ → IS.Flag) (zs : ℕ → IS.Ty) (h0 : zs 0 = z)
    (hstep : ∀ l < IS.dp p + 1, IS.child (f l) (zs l) = some (zs (l + 1)))
    (hper : ∀ l, l + p < IS.dp p + 1 → f (l + p) = f l) : False :=
  IS.thm6_itinerary iso_run hz hp1 hp f zs h0 hstep hper

/-- The depths: `d₁ = 11` (twelve equal flags) and `d₂ = 13` (fourteen alternating flags). -/
example : IS.dp 1 = 11 ∧ IS.dp 2 = 13 ∧ IS.dp 23 = 45 := by decide

end Kol.RN

#print axioms Kol.RN.thm4a_K
#print axioms Kol.RN.eq41_K
#print axioms Kol.RN.lemma42_K
#print axioms Kol.RN.thm4_full
#print axioms Kol.RN.thm6_K
#print axioms Kol.RN.thm6_itinerary_K
