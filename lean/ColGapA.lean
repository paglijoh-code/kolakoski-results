import ColJoin
import ColA0
import ColA1

namespace Kol.Columns.Packed

theorem fixedA : Fixed (three false) :=
  joined _ rfl 2871 (by decide +kernel) (by decide +kernel) hitA0 hitA1

#print axioms fixedA
end Kol.Columns.Packed
