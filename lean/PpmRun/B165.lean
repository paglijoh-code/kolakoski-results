import PpmNative

namespace Kol.Ppm
theorem b165 : search 26 25000 true 4096 346030080 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b165
end Kol.Ppm
