import RowCounts

/-! moving-depth, the finite test. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset
variable {x y z n h s t i J B D : ℕ}

lemma u_step (i : ℕ) : Kol.u (i+1) = P (Kol.u i) := Function.iterate_succ_apply' _ _ _

lemma u_double (i : ℕ) : Kol.u (i+1) ≤ 2*Kol.u i := by
  rw [u_step]; induction Kol.u i with
  | zero => decide
  | succ x ih => have := P_next x; omega

/-- Windows of length n around the padded intervals at heights D+5i. -/
theorem tests (h1 : 1 ≤ h) (n1 : 1 ≤ n) (big : 6*n ≤ Kol.u (h-1+D))
    (lo : Kol.u (h-1)+6 ≤ x) (xz : x ≤ z) (hi : z+6 ≤ Kol.u (h+3))
    (small : ∀ i < B, 2*(right^[D+5*i] z-left^[D+5*i] x) < n) (no : ¬ Hit D x z) :
    B*(n/2+1) ≤ F n := by
  classical
  let X (i : ℕ) := left^[D+5*i] x
  let Z (i : ℕ) := right^[D+5*i] z
  have x3 : 3 ≤ x := by omega
  have XZ (i : ℕ) : X i ≤ Z i := pads_le xz _
  have lo' (i : ℕ) : Kol.u (h-1+(D+5*i))+6 ≤ X i := by
    have := pad_margin lo (D+5*i); rwa [row_iter] at this
  have hi' (i : ℕ) : Z i+6 ≤ Kol.u (h+3+(D+5*i)) := by
    have := pad_end hi (D+5*i); rwa [row_iter] at this
  have base (i : ℕ) : 6*n ≤ Kol.u (h-1+(D+5*i)) := big.trans (row_mono (by omega))
  have sep {i j : ℕ} (l : i < j) : Z i+n ≤ X j := by
    have a := hi' i
    have b := lo' j
    have c := row_mono (show h+3+(D+5*i)+1 ≤ h-1+(D+5*j) by omega)
    have d := P_extra (Kol.u (h+3+(D+5*i)))
    rw [← u_step] at d
    have := (base i).trans (row_mono (show h-1+(D+5*i) ≤ h+3+(D+5*i) by omega))
    omega
  let I := range B ×ˢ range (n/2+1)
  have room (i : ℕ) : n ≤ X i := by have := lo' i; have := base i; omega
  have inj : Set.InjOn (fun p : ℕ × ℕ => X p.1-p.2) (I : Set (ℕ × ℕ)) := by
    rintro ⟨i,v⟩ hp ⟨j,w⟩ hr e
    obtain ⟨-,hv⟩ := mem_product.mp (mem_coe.mp hp)
    obtain ⟨-,hw⟩ := mem_product.mp (mem_coe.mp hr)
    have hv := mem_range.mp hv
    have hw := mem_range.mp hw
    have := room i
    have := room j
    have := XZ i
    have := XZ j
    simp only at e hv hw
    rcases lt_trichotomy i j with l | rfl | l
    · have := sep l; omega
    · exact Prod.ext rfl (by simp only; omega)
    · have := sep l; omega
  have c := count_F n (I.image fun p => X p.1-p.2) fun c hc q => by
    obtain ⟨⟨i,v⟩,hp,rfl⟩ := mem_image.mp hc
    obtain ⟨hi,hv⟩ := mem_product.mp hp
    have hv := mem_range.mp hv
    have sm := small i (mem_range.mp hi)
    have := room i
    have := XZ i
    simp only at hv q
    change 2*(Z i-X i) < n at sm
    have := (full_test x3 xz (D+5*i) 0).mp (q.sub (x := X i) (z := Z i) (by omega) (XZ i) (by omega))
    exact no (this.weaken (by omega))
  rwa [card_image_of_injOn inj,card_product,card_range,card_range] at c

/-- The test at a word starting in row h ≥ s. -/
theorem finite_test (s1 : 1 ≤ s) (sh : s ≤ h) (sJ : s ≤ J) (n1 : 1 ≤ n) (big : 12*n ≤ Kol.u J)
    (lo : Kol.u (h-1)+6 ≤ x) (xz : x ≤ z) (hi : z+6 ≤ Kol.u (h+3)) (many : 2*F n < B*n)
    (small : ∀ i < B, 2*(right^[J-s+5*i] z-left^[J-s+5*i] x) < n) : Hit (J-s) x z := by
  by_contra no
  have b : 6*n ≤ Kol.u (h-1+(J-s)) := by
    have := u_double (J-1)
    rw [Nat.sub_add_cancel (by omega)] at this
    have := row_mono (show J-1 ≤ h-1+(J-s) by omega)
    omega
  have := tests (by omega) n1 b lo xz hi small no
  have : B*n ≤ 2*(B*(n/2+1)) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left B (by omega)
  omega

#print axioms finite_test
end Kol.Pairs
