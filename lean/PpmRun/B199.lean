import PpmNative

namespace Kol.Ppm
theorem b199 : search 26 25000 true 4096 417333248 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b199
end Kol.Ppm
