import NbProg

/-! extreme-neighbours, §7: the runs for the height 30, by compiled code. -/
namespace Kol.Np
theorem f30 : testf 7 22 87 51731 77 90920 [false,false,true,false,false,false,false,false] 300795 = true := by native_decide
theorem p30 : testp 7 22 77 90920 [true,false,true,false,true,false,true,false] 69652 = true := by native_decide
end Kol.Np
