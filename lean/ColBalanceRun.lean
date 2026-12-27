import ColBalanceNative
namespace Kol.Columns.Balance

theorem upChecked : check true (build true) = true := by native_decide
theorem downChecked : check false (build false) = true := by native_decide

#print axioms upChecked
#print axioms downChecked
end Kol.Columns.Balance
