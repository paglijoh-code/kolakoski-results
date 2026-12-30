import RetTest

/-! # Finite data on the first letters of the Kolakoski sequence

Everything here is evaluated by the kernel. The module imports no mathematics library. -/

namespace Kol.Ret

/-- The prefixes `12, 122, 12211, …` of the Kolakoski sequence. -/
def kk : Nat → List Bool
  | 0 => [false, true]
  | n + 1 => ex false (kk n)

/-- Cuts `x` with the number of letters in the image of the first `x` letters. -/
def imgs : List (Nat × Nat) := [(1, 1), (2, 3), (3, 5), (4, 6), (5, 7), (6, 9), (9, 14), (14, 21), (243, 365), (244, 366), (309, 464), (365, 548), (366, 550), (464, 697), (548, 823), (550, 827), (697, 1046), (823, 1233), (827, 1239), (1004, 1503), (1005, 1505), (1046, 1566), (1503, 2251), (1505, 2253), (1566, 2345), (2251, 3374), (2253, 3377), (2345, 3516)]

/-- Cuts `p` with the length of the first balanced block after them. -/
def waits : List (Nat × Nat) := [(1, 4), (3, 6), (7, 10), (1004, 42), (3374, 82), (243, 66), (1237, 54)]

theorem len_kk : Nat.ble 3456 (kk 19).length = true := by decide +kernel

theorem imgs_ok : imgs.all (fun z => Nat.beq (ex false ((kk 19).take z.1)).length z.2 &&
    Nat.ble z.1 3456) = true := by decide +kernel

theorem waits_ok : waits.all (fun z => Nat.beq (ret (((kk 19).take (z.1 + z.2)).drop z.1)) z.2 &&
    Nat.ble (z.1 + z.2) 3456) = true := by decide +kernel

end Kol.Ret
