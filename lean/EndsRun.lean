import EndsNative

/-! Computation for density-bound §5. Run separately with compiled EndsNative. -/
namespace Kol.Ends

theorem verified : check
    [1,2,2,2,2,3,3,3,4,4,6,8,8,9,10,14,16,19,24,32,36,47,57,73,89,110] = true := by
  native_decide

#print axioms verified
end Kol.Ends
