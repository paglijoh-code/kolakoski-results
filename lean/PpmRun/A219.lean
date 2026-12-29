import PpmNative

namespace Kol.Ppm
theorem a219 : search 26 25000 false 4096 459276288 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a219
end Kol.Ppm
