import PpmNative

namespace Kol.Ppm
theorem a067 : search 26 25000 false 4096 140509184 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a067
end Kol.Ppm
