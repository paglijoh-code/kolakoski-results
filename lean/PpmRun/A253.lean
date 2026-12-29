import PpmNative

namespace Kol.Ppm
theorem a253 : search 26 25000 false 4096 530579456 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a253
end Kol.Ppm
