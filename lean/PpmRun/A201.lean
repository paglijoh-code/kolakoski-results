import PpmNative

namespace Kol.Ppm
theorem a201 : search 26 25000 false 4096 421527552 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a201
end Kol.Ppm
