import SmoothRun.C000
import SmoothRun.C001
import SmoothRun.P002
import SmoothRun.P004
import SmoothRun.P006
import SmoothRun.P008
import SmoothRun.P010
import SmoothRun.P012
import SmoothRun.P014
import SmoothRun.P016
import SmoothRun.P018
import SmoothRun.P020
import SmoothRun.P022
import SmoothRun.P024
import SmoothRun.P026
import SmoothRun.P028
import SmoothRun.P030
import SmoothRun.P032
import SmoothRun.P034
import SmoothRun.P036
import SmoothRun.P038
import KolakoskiCore.DensitySmoothSearch
import EndsFinal

/-! Combine only checked batches. Unfinished batches remain explicit hypotheses. -/
namespace Kol.Serial
open Kol.DB.Finite

def Remaining : Prop := ∀ k : ℕ, 40 ≤ k → k < 256 → chunk26 k ≠ 0

theorem complete_of_remaining (h : Remaining) : Complete := by
  intro k hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact c000
  · exact c001
  · exact c002
  · exact c003
  · exact c004
  · exact c005
  · exact c006
  · exact c007
  · exact c008
  · exact c009
  · exact c010
  · exact c011
  · exact c012
  · exact c013
  · exact c014
  · exact c015
  · exact c016
  · exact c017
  · exact c018
  · exact c019
  · exact c020
  · exact c021
  · exact c022
  · exact c023
  · exact c024
  · exact c025
  · exact c026
  · exact c027
  · exact c028
  · exact c029
  · exact c030
  · exact c031
  · exact c032
  · exact c033
  · exact c034
  · exact c035
  · exact c036
  · exact c037
  · exact c038
  · exact c039
  · exact h _ (by omega) hk

theorem densityC (h : Remaining) {w : List Bool} (hw : DB.Smooth w) :
    |(d w : ℝ)| ≤ (w.length : ℝ) / 10000 + 2769 :=
  smooth_of_search (live_of_chunks (complete_of_remaining h)) hw

theorem block3a (h : Remaining) {u v : ℕ} (huv : u ≤ v) :
    |(d (seg u v) : ℝ)| ≤ 100 / 10 ^ 6 * ((v : ℝ) - u) + 2769 :=
  block_of_search (live_of_chunks (complete_of_remaining h)) huv

#print axioms densityC
#print axioms block3a
end Kol.Serial
