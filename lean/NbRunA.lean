import NbProg

/-! extreme-neighbours, §7: the runs for the heights 1 to 25, by compiled code. -/
namespace Kol.Np
theorem f1 : testf 0 0 1 1 0 1 [true] 0 = true := by native_decide
theorem f2 : testf 0 1 0 1 0 1 [false] 0 = true := by native_decide
theorem f3 : testf 0 2 1 3 0 1 [false] 0 = true := by native_decide
theorem f4 : testf 0 3 1 2 1 9 [false] 3 = true := by native_decide
theorem p4 : testp 0 3 1 9 [true] 0 = true := by native_decide
theorem f5 : testf 0 4 1 4 0 1 [false] 3 = true := by native_decide
theorem f6 : testf 0 5 3 11 1 19 [false] 3 = true := by native_decide
theorem p6 : testp 0 5 1 19 [true] 25 = true := by native_decide
theorem f7 : testf 0 6 1 5 1 15 [false] 5 = true := by native_decide
theorem p7 : testp 0 6 1 15 [true] 0 = true := by native_decide
theorem f8 : testf 0 7 3 19 1 23 [false] 47 = true := by native_decide
theorem p8 : testp 0 7 1 23 [true] 111 = true := by native_decide
theorem f9 : testf 0 8 3 31 1 19 [false] 117 = true := by native_decide
theorem p9 : testp 0 8 1 19 [true] 22 = true := by native_decide
theorem f10 : testf 0 9 2 19 1 23 [false] 155 = true := by native_decide
theorem p10 : testp 0 9 1 23 [true] 64 = true := by native_decide
theorem f11 : testf 0 10 1 11 1 35 [false] 277 = true := by native_decide
theorem p11 : testp 0 10 1 35 [true] 565 = true := by native_decide
theorem f12 : testf 0 11 5 83 3 125 [false] 603 = true := by native_decide
theorem p12 : testp 0 11 3 125 [true] 579 = true := by native_decide
theorem f13 : testf 0 12 1 17 1 59 [false] 1061 = true := by native_decide
theorem p13 : testp 0 12 1 59 [true] 1667 = true := by native_decide
theorem f14 : testf 0 13 3 80 7 487 [false] 2053 = true := by native_decide
theorem p14 : testp 0 13 7 487 [true] 1724 = true := by native_decide
theorem f15 : testf 0 14 1 31 5 424 [false] 4901 = true := by native_decide
theorem p15 : testp 0 14 5 424 [true] 16019 = true := by native_decide
theorem f16 : testf 0 15 3 115 1 97 [false] 10117 = true := by native_decide
theorem p16 : testp 0 15 1 97 [true] 23004 = true := by native_decide
theorem f17 : testf 0 16 2 97 8 927 [false] 18309 = true := by native_decide
theorem p17 : testp 0 16 8 927 [true] 22432 = true := by native_decide
theorem f18 : testf 0 17 2 135 9 1349 [false] 33225 = true := by native_decide
theorem p18 : testp 0 17 9 1349 [true] 78820 = true := by native_decide
theorem f19 : testf 0 18 3 206 23 4375 [false] 68357 = true := by native_decide
theorem p19 : testp 0 18 23 4375 [true] 247279 = true := by native_decide
theorem f20 : testf 0 19 9 901 29 6117 [false] 131341 = true := by native_decide
theorem p20 : testp 0 19 29 6117 [true] 253132 = true := by native_decide
theorem f21 : testf 0 20 27 2765 3 685 [false] 264069 = true := by native_decide
theorem p21 : testp 0 20 3 685 [true] 684140 = true := by native_decide
theorem f22 : testf 0 21 7 964 41 12153 [false] 534508 = true := by native_decide
theorem p22 : testp 0 21 41 12153 [true] 623346 = true := by native_decide
theorem f23 : testf 0 22 41 6343 27 9629 [false] 1105295 = true := by native_decide
theorem p23 : testp 0 22 27 9629 [true] 1719434 = true := by native_decide
theorem f24 : testf 1 22 41 8511 35 15548 [false,false] 2136751 = true := by native_decide
theorem p24 : testp 1 22 35 15548 [true,true] 996251 = true := by native_decide
theorem f25 : testf 2 22 51 12673 19 9457 [false,false,true] 66111 = true := by native_decide
theorem p25 : testp 2 22 19 9457 [true,false,true] 3054677 = true := by native_decide
end Kol.Np
