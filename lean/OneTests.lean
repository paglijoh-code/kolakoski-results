import OneDefect
import BandTests
import AgeEarlier
import AgeGap

/-! The one-defect classification put to use: the three conventions for marked returns agree when
there is at most one short defect (results/returns/meeting-defects), and the earlier-cut test and
the arm separation apply in each of the eleven cases (results/returns/exact-ages). -/
namespace Kol.One
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Pairs Filter
variable {p q x z s t : ℕ}

/-- The eleven rows. -/
lemma row (A : ¬ Supply 3 3) (L : liminf (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop < ⊤)
    (h : AtMostOne) : ∃ r ∈ table5++table, Pairs.Chain r.1.1 r.1.2 r.2.1.1 r.2.1.2 := by
  rcases one_defect A L h with ⟨_,r,m,c⟩ | ⟨_,r,m,c⟩
  · exact ⟨r,List.mem_append_left _ m,c⟩
  · exact ⟨r,List.mem_append_right _ m,c⟩

lemma chain_first (c : Pairs.Chain p q x z) : Mx Supply p q := (c.list p q).mpr ⟨0,rfl,rfl⟩

/-- With at most one short defect the three conventions agree on every interval from cut 4 on. -/
theorem one_tests (A : ¬ Supply 3 3)
    (L : liminf (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop < ⊤) (h : AtMostOne)
    (hs : 4 ≤ s) (st : s ≤ t) : List.TFAE [Supply s t, Band.Other s t, Strong s t] := by
  obtain ⟨r,hr,c⟩ := row A L h
  have m := chain_first c
  have e : ∀ r ∈ table5++table, (r.1.1,r.1.2-r.1.1) ∈ Band.seeds := by decide
  have pq := m.2.1
  have w : r.1.1+(r.1.2-r.1.1) = r.1.2 := by omega
  refine Band.eleven_tests (e r hr) (by rw [w]; exact m.2.2.1) (fun u v hu uv g => ?_) A hs st
  obtain ⟨a,b,h1,h2,g⟩ := cover A sup_supply hu uv g
  obtain ⟨i,rfl,rfl⟩ := (c.list a b).mp g
  exact ⟨i,h1,by unfold Ages.R; rw [w]; exact h2⟩

/-- In each case no deep later match to the seed's left cut has another match near its image. -/
theorem one_excluded (A : ¬ Supply 3 3)
    (L : liminf (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop < ⊤) (h : AtMostOne) :
    ∃ r ∈ table5++table, Pairs.Chain r.1.1 r.1.2 r.2.1.1 r.2.1.2 ∧
      ∃ N, ∀ n ≥ N, ∀ y > r.1.1, phs n y = phs n r.1.1 → ∀ z, ¬ NearImage r.1.1 y z := by
  obtain ⟨r,hr,c⟩ := row A L h
  have e : ∀ r ∈ table5++table, 4 ≤ r.1.1 ∧ r.1.1 ≤ 11 := by decide
  obtain ⟨lo,hi⟩ := e r hr
  refine ⟨r,hr,c,excluded lo hi fun s => ?_⟩
  rcases Nat.eq_or_lt_of_le lo with e | l
  · rw [← e] at s; exact A s
  · obtain ⟨a,b,h1,_,g⟩ := cover A sup_supply (by omega) le_rfl s
    obtain ⟨i,rfl,_⟩ := (c.list a b).mp g
    have := left_iter_ge (show 3 ≤ r.1.1 by omega) i
    omega

/-- In each case the defect is one of the eleven checked pairs, so later copies of its two padded
arms are far apart. -/
theorem one_separated (A : ¬ Supply 3 3)
    (L : liminf (fun n : ℕ => (Pairs.F n : ENNReal)/n) atTop < ⊤) (h : AtMostOne) :
    ∃ i j, Short i j ∧ (i,j) ∈ Bridge.failures ∧
      ∃ N, ∀ n ≥ N, ∀ d e, 0 < d ∨ 0 < e → Arm n i (j-1) d → Arm n (i+1) j e →
        ((right^[n] (j-1)+d : ℕ) : ℝ)+8+(4/3:ℝ)^n ≤ (left^[n] (i+1)+e : ℕ) ∨
        ((right^[n] j+e : ℕ) : ℝ)+8+(4/3:ℝ)^n ≤ (left^[n] i+d : ℕ) := by
  obtain ⟨r,hr,c⟩ := row A L h
  have e : ∀ r ∈ table5++table, (r.2.1.1,r.2.1.2) ∈ Bridge.failures := by decide
  have s := (c.defect _ _).mpr ⟨rfl,rfl⟩
  exact ⟨_,_,s,e r hr,separated (e r hr) s.bad⟩

#print axioms one_tests
#print axioms one_excluded
#print axioms one_separated
end Kol.One
