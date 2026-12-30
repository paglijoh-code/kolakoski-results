import NbProg

/-! extreme-neighbours, §7: the runs for the heights 26 to 28, by compiled code. -/
namespace Kol.Np
theorem f26 : testf 3 22 71 20209 107 65179 [false,false,true,false] 190555 = true := by native_decide
theorem p26 : testp 3 22 107 65179 [true,false,false,true] 1940248 = true := by native_decide
theorem f27 : testf 4 22 47 17299 15 10787 [false,false,true,false,true] 465807 = true := by native_decide
theorem p27 : testp 4 22 15 10787 [true,false,true,true,false] 2328017 = true := by native_decide
theorem f28 : testf 5 22 135 58649 167 140271 [false,false,true,false,false,true] 3797574 = true := by native_decide
theorem p28 : testp 5 22 167 140271 [true,true,false,true,false,true] 3803820 = true := by native_decide
end Kol.Np
