import RunsDefs

/-! column-match-runs: the table of least sizes, by compiled code. Needs the plugin RunsDefs. -/
namespace Kol.Runs

theorem run : (List.range 17).map (fun n => low n []) = table := by native_decide

#print axioms run
end Kol.Runs
