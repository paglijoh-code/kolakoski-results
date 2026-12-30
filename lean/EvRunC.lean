import EvAut
import EvTab

/-! # structure/even-spreading, Theorem 9: checks by the kernel (tuples, part 3) -/

namespace Kol.Ev.Nine
set_option maxRecDepth 1000000

theorem tup39 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 39936 1024 = true := by
  decide +kernel
theorem tup40 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 40960 1024 = true := by
  decide +kernel
theorem tup41 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 41984 1024 = true := by
  decide +kernel
theorem tup42 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 43008 1024 = true := by
  decide +kernel
theorem tup43 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 44032 1024 = true := by
  decide +kernel
theorem tup44 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 45056 1024 = true := by
  decide +kernel
theorem tup45 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 46080 1024 = true := by
  decide +kernel
theorem tup46 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 47104 1024 = true := by
  decide +kernel
theorem tup47 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 48128 1024 = true := by
  decide +kernel
theorem tup48 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 49152 1024 = true := by
  decide +kernel
theorem tup49 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 50176 1024 = true := by
  decide +kernel
theorem tup50 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 51200 1024 = true := by
  decide +kernel
theorem tup51 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 52224 1024 = true := by
  decide +kernel
theorem tup52 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 53248 1024 = true := by
  decide +kernel
theorem tup53 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 54272 1024 = true := by
  decide +kernel
theorem tup54 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 55296 1024 = true := by
  decide +kernel
theorem tup55 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 56320 1024 = true := by
  decide +kernel
theorem tup56 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 57344 1024 = true := by
  decide +kernel
theorem tup57 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 58368 1024 = true := by
  decide +kernel
theorem tup58 : allB (okT T (fun i => lk (Y (Nat.div i 1024)) 72 (Nat.mod i 1024)) cnt) 59392 1024 = true := by
  decide +kernel

end Kol.Ev.Nine
