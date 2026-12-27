import ReturnsNative

/-!
# The isolation search of `returns/prefix-returns`, Theorem 6, run by `native_decide`

For every depth-seven tile (both letters, all `128` phase prefixes) and every gap `W[i:k]` with
`W[i] = W[k]`, the program extends the columns fixed by the gap, bit by bit to depth `45`, and at
each depth `d_p` tests every surviving column against its own `p`-tile (the note's
`code/isolate.cpp`, without its pruning of three "immaterial" bits: here every column is tested).
About six minutes on 18 cores.
-/

namespace Kol.RN

theorem iso_run : isoOK = true := by native_decide

end Kol.RN
