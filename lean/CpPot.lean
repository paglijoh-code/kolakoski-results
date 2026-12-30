import CcThree
import CaEight
import ColBounds
import KolakoskiCore.DZRate

/-! two-copies, Section A9, "A potential": inequality (A9.2) for smooth words. -/
namespace Kol.Cp
open Kol.Ca (alt_E)
open Kol.DB (Smooth smooth_E)

/-- No three equal letters, after d+1 letters p. -/
def Ok : Bool → Bool → List Bool → Prop
  | _, _, [] => True
  | p, d, z::t => if z = p then d = false ∧ Ok p true t else Ok z false t

lemma ok_smooth : ∀ {w : List Bool}, Smooth w → ∃ p, Ok p false w := by
  have key : ∀ (w : List Bool) (p : Bool), Smooth (p::w) → Ok p false w ∧ (Smooth (p::p::w) → Ok p true w) := by
    intro w
    induction w with
    | nil => intro p _; exact ⟨trivial,fun _ => trivial⟩
    | cons z t ih =>
      intro p h
      have a : Smooth (z::t) := DB.smooth_infix ⟨[p],[],by simp⟩ h
      by_cases e : z = p
      · subst e
        refine ⟨by rw [Ok]; simp only [ite_true]; exact ⟨trivial,(ih z a).2 h⟩,fun g => ?_⟩
        have : Smooth [z,z,z] := DB.smooth_infix ⟨[],t,rfl⟩ g
        have := this 0 3 (by cases z <;> decide)
        omega
      · have o : ∀ d, Ok p d (z::t) := fun d => by rw [Ok,ite_eq_right e]; exact (ih z a).1
        exact ⟨o _,fun _ => o _⟩
  intro w h
  cases w with
  | nil => exact ⟨true,trivial⟩
  | cons z t =>
    refine ⟨!z,?_⟩
    rw [Ok,ite_eq_right (by cases z <;> decide)]
    exact (key t z h).1

/-- Bounds for 4·alt(X) − 3|Y| + 4|Z| − alt(Z), found by iteration over the 32 states. -/
def Tb : Bool → Bool → Bool → Bool → Bool → ℤ
  | false, false, true, false, false => 6
  | false, false, true, false, true => 6
  | false, false, true, true, false => 10
  | false, false, true, true, true => 10
  | false, false, false, false, false => 4
  | false, false, false, false, true => 4
  | false, false, false, true, false => 4
  | false, false, false, true, true => 4
  | false, true, true, false, false => 10
  | false, true, true, false, true => 10
  | false, true, true, true, false => 10
  | false, true, true, true, true => 10
  | false, true, false, false, false => 0
  | false, true, false, false, true => 0
  | false, true, false, true, false => 4
  | false, true, false, true, true => 4
  | true, false, true, false, false => 10
  | true, false, true, false, true => 6
  | true, false, true, true, false => 10
  | true, false, true, true, true => 10
  | true, false, false, false, false => 0
  | true, false, false, false, true => 0
  | true, false, false, true, false => 0
  | true, false, false, true, true => 0
  | true, true, true, false, false => 6
  | true, true, true, false, true => 6
  | true, true, true, true, false => 6
  | true, true, true, true, true => 6
  | true, true, false, false, false => 4
  | true, true, false, false, true => 0
  | true, true, false, true, false => 4
  | true, true, false, true, true => 4

lemma pot_step (Z : List Bool) : ∀ a b s p d, Ok p d Z →
    4*(if s then 1 else -1)*Ca.alt (E b (E a Z))-3*valsum Z+4*Z.length-(if a then 1 else -1)*Ca.alt Z ≤ Tb a b s p d := by
  induction Z with
  | nil => intro a b s p d _; cases a <;> cases b <;> cases s <;> cases p <;> cases d <;> decide
  | cons z t ih =>
    intro a b s p d h
    have h1 := ih (!a) (b ^^ !z) (s ^^ (!a && !z))
    cases z <;> cases a <;> cases b <;> cases s <;> cases p <;> cases d <;>
      simp [Ok] at h <;> have h1 := h1 _ _ h <;>
      simp [E,Ca.alt,val,valsum,Tb] at h1 ⊢ <;> omega

lemma tb_le (a b s p d : Bool) : Tb a b s p d ≤ 10 := by
  cases a <;> cases b <;> cases s <;> cases p <;> cases d <;> decide

/-- **(A9.2)**, with 5 in place of 9. -/
theorem potential {Z : List Bool} (h : Smooth Z) (a b : Bool) :
    4*|Ca.alt (E b (E a Z))| ≤ 3*(E a Z).length-4*Z.length+|Ca.alt Z|+10 := by
  obtain ⟨p,o⟩ := ok_smooth h
  have l : (E a Z).length = valsum Z := Kol.Columns.Balance.expLength a Z
  have u := (pot_step Z a b true p false o).trans (tb_le _ _ _ _ _)
  have v := (pot_step Z a b false p false o).trans (tb_le _ _ _ _ _)
  rw [l]
  have m := neg_abs_le (Ca.alt Z)
  have n := le_abs_self (Ca.alt Z)
  rcases abs_cases (Ca.alt (E b (E a Z))) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> cases a <;> simp at u v <;> linarith

lemma len_E (b : Bool) (w : List Bool) : (E b w).length = valsum w := Kol.Columns.Balance.expLength b w

lemma val_low {w : List Bool} (h : Smooth w) (l : 40 ≤ w.length) :
    (13/10:ℝ)*w.length ≤ valsum w ∧ (valsum w:ℝ) ≤ 17/10*w.length := by
  have a := Kol.DZ.Ray.count_ge h
  have b := Kol.Columns.Balance.thirds w h
  have c := valsum_eq w
  have a' : (w.length:ℝ) ≤ 3*w.count true+2 := by exact_mod_cast a
  have b' : 3*(valsum w:ℝ) ≤ 5*w.length+2 := by exact_mod_cast b
  have c' : (valsum w:ℝ) = w.length+w.count true := by exact_mod_cast c
  have l' : (40:ℝ) ≤ w.length := by exact_mod_cast l
  constructor <;> linarith

/-- The gap words: two choices of the first letter give complementary words. -/
lemma alt_not (w : List Bool) : ∀ b, Ca.alt (E b w)+Ca.alt (E (!b) w) = if (valsum w).bodd then 3 else 0 := by
  have key : ∀ u : List Bool, Ca.alt u+Ca.alt (u.map (!·)) = if u.length.bodd then 3 else 0 := by
    intro u
    induction u with
    | nil => rfl
    | cons z t ih =>
      simp only [List.map_cons,Ca.alt,List.length_cons,Nat.bodd_succ]
      cases z <;> cases h : t.length.bodd <;> simp [h,val] at ih ⊢ <;> omega
  intro b
  rw [Kol.DZ.Ray.E_not',key,len_E]

lemma val_two {w : List Bool} (h : (valsum w).bodd = false) (b : Bool) :
    2*(valsum (E b (E false w))+valsum (E b (E true w))) = 9*valsum w := by
  have a := alt_E (E false w) b
  have c := alt_E (E true w) b
  have d := alt_not w false
  have e := Kol.Cc.valsum_E_add w false
  rw [h] at d
  simp only [Bool.not_false,Bool.false_eq_true,ite_false] at d e
  zify at e ⊢
  cases b <;> simp at a c <;> linarith
end Kol.Cp
