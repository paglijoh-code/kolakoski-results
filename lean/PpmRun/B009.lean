import PpmNative

namespace Kol.Ppm
theorem b009 : search 26 25000 true 4096 18874368 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b009
end Kol.Ppm
