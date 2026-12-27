import ColMapRun
import ColJoin
namespace Kol.Columns.Packed

lemma part_ok {c k x j : ℕ} (hc : c < 3) (hk : k < 4) (hx : x < 256) (hj : j < 32) :
    (part c k x).testBit j = (change c j / 8 == k && x.testBit (change c j % 8)) := by
  have f := mapGood
  simp only [remapCheck,List.all_eq_true,List.mem_range,beq_iff_eq] at f
  exact f _ hc _ hk _ hx _ hj

lemma remap_ok {c j : ℕ} (hc : c < 3) (hj : j < 32) (m : ℕ) :
    (remap c m).testBit j = m.testBit (change c j) := by
  simp only [remap,Nat.testBit_or,part_ok hc (show 0 < 4 by decide) (octet_lt _ _) hj,
    part_ok hc (show 1 < 4 by decide) (octet_lt _ _) hj,
    part_ok hc (show 2 < 4 by decide) (octet_lt _ _) hj,
    part_ok hc (show 3 < 4 by decide) (octet_lt _ _) hj]
  have h : change c j / 8 < 4 := by unfold change; split <;> omega
  generalize e : change c j / 8 = k at *
  interval_cases k <;> simp [octet_bit m _ _ e]

lemma flipMask {j : ℕ} (hj : j < 32) (m : ℕ) :
    (remap 2 m).testBit j = m.testBit (31-j) := remap_ok (by decide) hj m

lemma digits_ok (w : Word) : digits w.length (code w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,digits,half,ih]
    cases b <;> simp [code]

#print axioms remap_ok
end Kol.Columns.Packed
