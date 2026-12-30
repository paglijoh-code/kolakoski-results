import Mathlib

/-! equal-types-phases, Section 3: the subgroups of ℤ/2^q. -/
namespace Kol.Eb
variable {q m : ℕ}

instance nz (q : ℕ) : NeZero (2^q) := ⟨by positivity⟩

/-- The reduction ℤ/2^q → ℤ/2^m. -/
def red (h : m ≤ q) : ZMod (2^q) →+* ZMod (2^m) := ZMod.castHom (pow_dvd_pow 2 h) _

/-- The multiples of 2^m in ℤ/2^q. -/
def Ke (h : m ≤ q) : AddSubgroup (ZMod (2^q)) := (red h).toAddMonoidHom.ker

lemma mem_Ke {h : m ≤ q} {a : ZMod (2^q)} : a ∈ Ke h ↔ red h a = 0 := AddMonoidHom.mem_ker

lemma red_eq (h : m ≤ q) (a : ZMod (2^q)) : red h a = (a.val : ZMod (2^m)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact map_natCast _ _

lemma red_surj (h : m ≤ q) : Function.Surjective (red h) := ZMod.castHom_surjective _

/-- The subgroups form a chain. -/
lemma chain (h : m < q) (T : AddSubgroup (ZMod (2^q))) : Ke h.le ≤ T ∨ T ≤ Ke (m := m+1) h := by
  by_cases t : T ≤ Ke (m := m+1) h
  · exact Or.inr t
  left
  obtain ⟨a,aT,ha⟩ := IsConcreteLE.not_le_iff_exists.1 t
  rw [mem_Ke,red_eq,ZMod.natCast_eq_zero_iff] at ha
  obtain ⟨i,iq,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right a.val (2^q))
  have im : i ≤ m := by
    by_contra c
    exact ha ((pow_dvd_pow 2 (by omega : m+1 ≤ i)).trans (e ▸ Nat.gcd_dvd_left _ _))
  have b : ((2^i:ℕ) : ZMod (2^q)) ∈ T := by
    have g := congrArg (Int.cast : ℤ → ZMod (2^q)) (Nat.gcd_eq_gcd_ab a.val (2^q))
    rw [e] at g
    push_cast at g
    rw [show ((2:ZMod (2^q))^q) = 0 by exact_mod_cast ZMod.natCast_self (2^q),zero_mul,add_zero,
      ZMod.natCast_zmod_val,mul_comm] at g
    have := T.zsmul_mem aT (Nat.gcdA a.val (2^q))
    rw [zsmul_eq_mul,← g] at this
    exact_mod_cast this
  intro k hk
  rw [mem_Ke,red_eq,ZMod.natCast_eq_zero_iff] at hk
  obtain ⟨c,hc⟩ := (pow_dvd_pow 2 im).trans hk
  have := T.nsmul_mem b c
  rw [nsmul_eq_mul,← Nat.cast_mul,mul_comm c,← hc,ZMod.natCast_zmod_val] at this
  exact this

noncomputable instance fk (h : m ≤ q) : Fintype (Ke h) := Fintype.ofFinite _

lemma card_Ke (h : m ≤ q) : Nat.card (Ke h)*2^m = 2^q := by
  have a := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (Ke h)
  have b := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (red h).toAddMonoidHom (red_surj h)).toEquiv
  rw [show (Ke h) = (red h).toAddMonoidHom.ker from rfl] at a ⊢
  rw [b,Nat.card_zmod,Nat.card_zmod] at a
  exact (mul_comm _ _).trans a.symm

#print axioms chain
#print axioms card_Ke
end Kol.Eb
