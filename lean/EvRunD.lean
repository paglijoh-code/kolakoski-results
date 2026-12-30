import EvAut
import EvTab

/-! # structure/even-spreading, Theorem 9: checks by the kernel (tuples, part 4) -/

namespace Kol.Ev.Nine
set_option maxRecDepth 1000000

theorem tup59 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 60416 1024 = true := by
  decide +kernel
theorem tup60 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 61440 1024 = true := by
  decide +kernel
theorem tup61 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 62464 1024 = true := by
  decide +kernel
theorem tup62 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 63488 1024 = true := by
  decide +kernel
theorem tup63 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 64512 1024 = true := by
  decide +kernel
theorem tup64 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 65536 1024 = true := by
  decide +kernel
theorem tup65 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 66560 1024 = true := by
  decide +kernel
theorem tup66 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 67584 1024 = true := by
  decide +kernel
theorem tup67 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 68608 1024 = true := by
  decide +kernel
theorem tup68 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 69632 1024 = true := by
  decide +kernel
theorem tup69 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 70656 1024 = true := by
  decide +kernel
theorem tup70 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 71680 1024 = true := by
  decide +kernel
theorem tup71 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 72704 1024 = true := by
  decide +kernel
theorem tup72 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 73728 1024 = true := by
  decide +kernel
theorem tup73 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 74752 1024 = true := by
  decide +kernel
theorem tup74 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 75776 1024 = true := by
  decide +kernel
theorem tup75 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 76800 1024 = true := by
  decide +kernel
theorem tup76 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 77824 1024 = true := by
  decide +kernel
theorem tup77 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 78848 734 = true := by
  decide +kernel

end Kol.Ev.Nine
