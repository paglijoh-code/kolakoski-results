import RuleProg

/-! rule-modulo-eight, Corollary 3: the check of all 8192 tiles with 12 rows, in the kernel. -/
namespace Kol.Ru

theorem one_111 : oka 0 47 (sub (tree 12).1 [false,false,false]) = true := by decide +kernel
theorem one_112 : oka 0 47 (sub (tree 12).1 [false,false,true]) = true := by decide +kernel
theorem one_121 : oka 0 47 (sub (tree 12).1 [false,true,false]) = true := by decide +kernel
theorem one_122 : oka 0 47 (sub (tree 12).1 [false,true,true]) = true := by decide +kernel
theorem one_211 : oka 0 47 (sub (tree 12).1 [true,false,false]) = true := by decide +kernel
theorem one_212 : oka 0 47 (sub (tree 12).1 [true,false,true]) = true := by decide +kernel
theorem one_221 : oka 0 47 (sub (tree 12).1 [true,true,false]) = true := by decide +kernel
theorem one_222 : oka 0 47 (sub (tree 12).1 [true,true,true]) = true := by decide +kernel
theorem two_1111 : oka 95 0 (sub (tree 12).2 [false,false,false,false]) = true := by decide +kernel
theorem two_1112 : oka 95 0 (sub (tree 12).2 [false,false,false,true]) = true := by decide +kernel
theorem two_1121 : oka 95 0 (sub (tree 12).2 [false,false,true,false]) = true := by decide +kernel
theorem two_1122 : oka 95 0 (sub (tree 12).2 [false,false,true,true]) = true := by decide +kernel
theorem two_1211 : oka 95 0 (sub (tree 12).2 [false,true,false,false]) = true := by decide +kernel
theorem two_1212 : oka 95 0 (sub (tree 12).2 [false,true,false,true]) = true := by decide +kernel
theorem two_1221 : oka 95 0 (sub (tree 12).2 [false,true,true,false]) = true := by decide +kernel
theorem two_1222 : oka 95 0 (sub (tree 12).2 [false,true,true,true]) = true := by decide +kernel
theorem two_2111 : oka 95 0 (sub (tree 12).2 [true,false,false,false]) = true := by decide +kernel
theorem two_2112 : oka 95 0 (sub (tree 12).2 [true,false,false,true]) = true := by decide +kernel
theorem two_2121 : oka 95 0 (sub (tree 12).2 [true,false,true,false]) = true := by decide +kernel
theorem two_2122 : oka 95 0 (sub (tree 12).2 [true,false,true,true]) = true := by decide +kernel
theorem two_2211 : oka 95 0 (sub (tree 12).2 [true,true,false,false]) = true := by decide +kernel
theorem two_2212 : oka 95 0 (sub (tree 12).2 [true,true,false,true]) = true := by decide +kernel
theorem two_2221 : oka 95 0 (sub (tree 12).2 [true,true,true,false]) = true := by decide +kernel
theorem two_2222 : oka 95 0 (sub (tree 12).2 [true,true,true,true]) = true := by decide +kernel

end Kol.Ru
