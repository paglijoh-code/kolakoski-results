import XbProg
/-! The runs of the program for (1) of `structure/exact-birth`. -/
namespace Kol.XbP
theorem run_logs : logs 13 = 7874778282 := by native_decide
theorem run_total : 126736 ≤ total 12 143 113 := by native_decide
end Kol.XbP
