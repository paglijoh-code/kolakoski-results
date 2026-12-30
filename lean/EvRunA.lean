import EvAut
import EvTab

/-! # structure/even-spreading, Theorem 9: checks by the kernel (tuples, part 1) -/

namespace Kol.Ev.Nine
set_option maxRecDepth 1000000

theorem tup0 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 0 1024 = true := by
  decide +kernel
theorem tup1 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 1024 1024 = true := by
  decide +kernel
theorem tup2 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 2048 1024 = true := by
  decide +kernel
theorem tup3 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 3072 1024 = true := by
  decide +kernel
theorem tup4 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 4096 1024 = true := by
  decide +kernel
theorem tup5 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 5120 1024 = true := by
  decide +kernel
theorem tup6 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 6144 1024 = true := by
  decide +kernel
theorem tup7 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 7168 1024 = true := by
  decide +kernel
theorem tup8 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 8192 1024 = true := by
  decide +kernel
theorem tup9 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 9216 1024 = true := by
  decide +kernel
theorem tup10 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 10240 1024 = true := by
  decide +kernel
theorem tup11 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 11264 1024 = true := by
  decide +kernel
theorem tup12 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 12288 1024 = true := by
  decide +kernel
theorem tup13 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 13312 1024 = true := by
  decide +kernel
theorem tup14 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 14336 1024 = true := by
  decide +kernel
theorem tup15 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 15360 1024 = true := by
  decide +kernel
theorem tup16 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 16384 1024 = true := by
  decide +kernel
theorem tup17 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 17408 1024 = true := by
  decide +kernel
theorem tup18 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 18432 1024 = true := by
  decide +kernel
theorem tup19 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 19456 1024 = true := by
  decide +kernel

end Kol.Ev.Nine
