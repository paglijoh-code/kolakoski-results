import PpmNative

namespace Kol.Ppm
theorem a163 : search 26 25000 false 4096 341835776 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a163
end Kol.Ppm
