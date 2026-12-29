import PpmNative

namespace Kol.Ppm
theorem b053 : search 26 25000 true 4096 111149056 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b053
end Kol.Ppm
