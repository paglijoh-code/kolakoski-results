import PpmNative

namespace Kol.Ppm
theorem b152 : search 26 25000 true 4096 318767104 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b152
end Kol.Ppm
