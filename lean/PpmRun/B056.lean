import PpmNative

namespace Kol.Ppm
theorem b056 : search 26 25000 true 4096 117440512 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b056
end Kol.Ppm
