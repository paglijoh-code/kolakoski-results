import ColPack

namespace Kol.Columns.Packed
theorem groupGood : groupCheck = true := by native_decide
theorem bytesGood : byteCheck = true := by native_decide

/-- No crossing at an empty row. A single crossing can complete the mask. -/
theorem endsGood :
    visit #[256,256] #[0,full] [] 0 0 0 = false ∧
    visit #[256,256] #[0,full] [false] 0 0 0 = true ∧
    visit #[256,256] #[full,0] [] 0 0 0 = true := by native_decide

#print axioms groupGood
#print axioms bytesGood
#print axioms endsGood
end Kol.Columns.Packed
