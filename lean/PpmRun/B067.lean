import PpmNative

namespace Kol.Ppm
theorem b067 : search 26 25000 true 4096 140509184 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b067
end Kol.Ppm
