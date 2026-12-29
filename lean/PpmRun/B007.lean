import PpmNative

namespace Kol.Ppm
theorem b007 : search 26 25000 true 4096 14680064 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b007
end Kol.Ppm
