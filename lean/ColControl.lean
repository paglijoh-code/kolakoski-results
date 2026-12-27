import ColPack
namespace Kol.Columns.Packed

/-- Append zero to the public 12-bit negative control. At depth 26 a missing
12-bit input also rules out universal coverage of this 13-bit extension. -/
theorem negative : chunk 173 0 14 12 0 4194304 = false := by native_decide

#print axioms negative
end Kol.Columns.Packed
