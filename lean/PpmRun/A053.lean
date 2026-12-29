import PpmNative

namespace Kol.Ppm
theorem a053 : search 26 25000 false 4096 111149056 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a053
end Kol.Ppm
