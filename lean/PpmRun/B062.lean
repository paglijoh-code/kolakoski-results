import PpmNative

namespace Kol.Ppm
theorem b062 : search 26 25000 true 4096 130023424 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b062
end Kol.Ppm
