import PpmNative

namespace Kol.Ppm
theorem a027 : search 26 25000 false 4096 56623104 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a027
end Kol.Ppm
