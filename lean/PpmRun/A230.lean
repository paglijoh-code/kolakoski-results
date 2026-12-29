import PpmNative

namespace Kol.Ppm
theorem a230 : search 26 25000 false 4096 482344960 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a230
end Kol.Ppm
