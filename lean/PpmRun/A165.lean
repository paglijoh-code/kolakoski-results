import PpmNative

namespace Kol.Ppm
theorem a165 : search 26 25000 false 4096 346030080 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a165
end Kol.Ppm
