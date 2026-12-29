import PpmNative

namespace Kol.Ppm
theorem b164 : search 26 25000 true 4096 343932928 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b164
end Kol.Ppm
