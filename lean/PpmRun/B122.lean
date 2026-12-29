import PpmNative

namespace Kol.Ppm
theorem b122 : search 26 25000 true 4096 255852544 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b122
end Kol.Ppm
