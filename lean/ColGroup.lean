import ColPermRun
import ColRowProof

namespace Kol.Columns.Packed

lemma tests :
    (∀ x < 32, act 0 x = x ∧ act 1 x = get (tab 5) (2*x) ∧ act 2 x = get (tab 5) (2*x+1)) ∧
    ∀ g < 256, (∀ x < 32, act g x < 32) ∧
      ∀ h < 256, mul g h < 256 ∧ ∀ x < 32, act (mul g h) x = act h (act g x) := by
  simpa only [groupCheck,and_assoc,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] using groupGood

lemma act_lt {g j : ℕ} (hg : g < 256) (hj : j < 32) : act g j < 32 :=
  (tests.2 _ hg).1 _ hj

lemma mul_lt {g h : ℕ} (hg : g < 256) (hh : h < 256) : mul g h < 256 :=
  ((tests.2 _ hg).2 _ hh).1

lemma apply_mul {g h j : ℕ} (hg : g < 256) (hh : h < 256) (hj : j < 32) :
    act (mul g h) j = act h (act g j) := ((tests.2 _ hg).2 _ hh).2 _ hj

lemma piece_ok {g k x j : ℕ} (hg : g < 256) (hk : k < 4) (hx : x < 256) (hj : j < 32) :
    (piece g k x).testBit j = (act g j / 8 == k && x.testBit (act g j % 8)) := by
  have c := bytesGood
  simp only [byteCheck,List.all_eq_true,List.mem_range,beq_iff_eq] at c
  exact c _ hg _ hk _ hx _ hj

lemma octet_lt (m k : ℕ) : octet m k < 256 := Nat.mod_lt _ (by decide)

lemma octet_bit (m j k : ℕ) (h : j/8 = k) :
    (octet m k).testBit (j%8) = m.testBit j := by
  unfold octet
  rw [show (256 : ℕ) = 2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [show j%8 < 8 by omega,show 8*k+j%8 = j by omega]

lemma pull_ok {g j : ℕ} (hg : g < 256) (hj : j < 32) (m : ℕ) :
    (pull g m).testBit j = m.testBit (act g j) := by
  simp only [pull,Nat.testBit_or,piece_ok hg (show 0 < 4 by decide) (octet_lt _ _) hj,
    piece_ok hg (show 1 < 4 by decide) (octet_lt _ _) hj,
    piece_ok hg (show 2 < 4 by decide) (octet_lt _ _) hj,
    piece_ok hg (show 3 < 4 by decide) (octet_lt _ _) hj]
  have l := act_lt hg hj
  have h : act g j / 8 < 4 := by omega
  generalize e : act g j / 8 = k at *
  interval_cases k <;> simp [octet_bit m _ _ e]

#print axioms pull_ok
end Kol.Columns.Packed
