import PpmNative

namespace Kol.Ppm
theorem a109 : search 26 25000 false 4096 228589568 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a109
end Kol.Ppm
