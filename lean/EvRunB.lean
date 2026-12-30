import EvAut
import EvTab

/-! # structure/even-spreading, Theorem 9: checks by the kernel (tuples, part 2) -/

namespace Kol.Ev.Nine
set_option maxRecDepth 1000000

theorem tup20 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 20480 1024 = true := by
  decide +kernel
theorem tup21 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 21504 1024 = true := by
  decide +kernel
theorem tup22 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 22528 1024 = true := by
  decide +kernel
theorem tup23 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 23552 1024 = true := by
  decide +kernel
theorem tup24 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 24576 1024 = true := by
  decide +kernel
theorem tup25 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 25600 1024 = true := by
  decide +kernel
theorem tup26 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 26624 1024 = true := by
  decide +kernel
theorem tup27 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 27648 1024 = true := by
  decide +kernel
theorem tup28 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 28672 1024 = true := by
  decide +kernel
theorem tup29 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 29696 1024 = true := by
  decide +kernel
theorem tup30 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 30720 1024 = true := by
  decide +kernel
theorem tup31 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 31744 1024 = true := by
  decide +kernel
theorem tup32 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 32768 1024 = true := by
  decide +kernel
theorem tup33 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 33792 1024 = true := by
  decide +kernel
theorem tup34 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 34816 1024 = true := by
  decide +kernel
theorem tup35 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 35840 1024 = true := by
  decide +kernel
theorem tup36 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 36864 1024 = true := by
  decide +kernel
theorem tup37 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 37888 1024 = true := by
  decide +kernel
theorem tup38 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 38912 1024 = true := by
  decide +kernel

end Kol.Ev.Nine
