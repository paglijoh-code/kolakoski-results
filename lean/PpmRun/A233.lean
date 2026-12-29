import PpmNative

namespace Kol.Ppm
theorem a233 : search 26 25000 false 4096 488636416 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a233
end Kol.Ppm
