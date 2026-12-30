import CtProg

/-!
# `returns/contact-set`: the runs

Every theorem of this file is proved by running compiled code (`native_decide`), so it trusts the
Lean compiler.
-/
namespace Kol.CtP

theorem run_tab : res 24 = (1987692, true, true) := by native_decide

theorem run_records : (ln 45 true P45).1 = 41884043 ∧ (ln 44 true P44).1 = 27923048 ∧
    (go 45 true P45).1 = 3^45 ∧ (go 44 true P44).1 = 3^44 := by native_decide

theorem run_digits : (go 45 true U).2 = (wd [2,1,1,2] ++ U).take 45 := by native_decide

theorem run_forty : 147555 * 3^40 < 100000 * (go 40 true (U.take 40)).1 ∧
    100000 * (go 40 true (U.take 40)).1 < 147565 * 3^40 ∧
    (go 40 true ((wd [1,1,2] ++ U).take 40)).1 = 3^40 := by native_decide

end Kol.CtP
#print axioms Kol.CtP.run_tab
