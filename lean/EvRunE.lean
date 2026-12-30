import EvAut
import EvTab

/-! # structure/even-spreading, Theorem 9: checks by the kernel (numbers) -/

namespace Kol.Ev.Nine
set_option maxRecDepth 1000000

theorem dead : allB (fun s => Nat.beq (path T G 10 s) 50) 0 979 = true := by decide +kernel
theorem rng : allB (fun s => andB (Nat.blt (nx T false s) 979) (Nat.blt (nx T true s) 979)) 0 979 = true := by
  decide +kernel
theorem ini : allB (fun s => Nat.beq (lk V0 128 s) (cond (out T s) 1 0)) 0 979 = true := by decide +kernel
theorem st10 : Nat.beq (itr T 979 10 V0) V10 = true := by decide +kernel
theorem st20 : Nat.beq (itr T 979 10 V10) V20 = true := by decide +kernel
theorem st30 : Nat.beq (itr T 979 10 V20) V30 = true := by decide +kernel
theorem st40 : Nat.beq (itr T 979 10 V30) V40 = true := by decide +kernel
theorem st50 : Nat.beq (itr T 979 10 V40) V50 = true := by decide +kernel
theorem st60 : Nat.beq (itr T 979 10 V50) V60 = true := by decide +kernel
theorem st70 : Nat.beq (itr T 979 10 V60) V70 = true := by decide +kernel
theorem st80 : Nat.beq (itr T 979 10 V70) V80 = true := by decide +kernel
theorem st90 : Nat.beq (itr T 979 10 V80) V90 = true := by decide +kernel
theorem st100 : Nat.beq (itr T 979 10 V90) V100 = true := by decide +kernel
theorem st101 : Nat.beq (itr T 979 1 V100) V101 = true := by decide +kernel
theorem quo : allB (ineq V100 V101) 0 979 = true := by decide +kernel

end Kol.Ev.Nine
