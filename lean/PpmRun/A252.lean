import PpmNative

namespace Kol.Ppm
theorem a252 : search 26 25000 false 4096 528482304 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a252
end Kol.Ppm
