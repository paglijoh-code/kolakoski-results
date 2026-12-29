import PpmNative

namespace Kol.Ppm
theorem a168 : search 26 25000 false 4096 352321536 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a168
end Kol.Ppm
