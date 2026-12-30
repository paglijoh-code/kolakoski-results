import NbProg

/-! extreme-neighbours, §7: the runs for the height 29, by compiled code. -/
namespace Kol.Np
theorem f29 : testf 6 22 9 4663 231 208735 [false,false,true,false,false,false,false] 533671 = true := by native_decide
theorem p29 : testp 6 22 231 208735 [true,true,false,true,false,true,false] 29041 = true := by native_decide
end Kol.Np
