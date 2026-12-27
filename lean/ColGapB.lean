import ColJoin
import ColB0
import ColB1

namespace Kol.Columns.Packed

theorem fixedB : Fixed (four true) :=
  joined _ rfl 5844 (by decide +kernel) (by decide +kernel) hitB0 hitB1

#print axioms fixedB
end Kol.Columns.Packed
