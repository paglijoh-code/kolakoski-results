import PpmNative

namespace Kol.Ppm
theorem a152 : search 26 25000 false 4096 318767104 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a152
end Kol.Ppm
