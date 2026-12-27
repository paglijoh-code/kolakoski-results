import LcSchr
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

/-!
# local-comparison, Lemma 8: the hanging pair

Two words of 16 letters that fix the string 1^l 2 b c and act below it with the two types that
`flip_at` needs. (This is Step 2 of Theorem 6.3 of group-structure.)
-/

namespace Kol.Lc.Schr
open List

section group
variable {G : Type*} [Group G] {A B : G}

lemma grp1 (h1 : B*A = (B*A⁻¹)*(B*A⁻¹)*(A⁻¹*B)) (h3 : A*B = (B*A⁻¹)*(A⁻¹*B)*(A⁻¹*B)) :
    B*A⁻¹*A⁻¹*B⁻¹*B⁻¹*A⁻¹*B*A =
      (B*A⁻¹)*(B⁻¹*A)*(A*B⁻¹)*(A*B⁻¹)*(B⁻¹*A)*(B⁻¹*A)*(B*A⁻¹)*(A⁻¹*B) := by
  have e1 : A⁻¹*B⁻¹ = (B⁻¹*A)*(A*B⁻¹)*(A*B⁻¹) := by rw [← mul_inv_rev,h1]; simp only [mul_inv_rev,inv_inv,mul_assoc]
  have e2 : B⁻¹*A⁻¹ = (B⁻¹*A)*(B⁻¹*A)*(A*B⁻¹) := by rw [← mul_inv_rev,h3]; simp only [mul_inv_rev,inv_inv,mul_assoc]
  calc _ = (B*A⁻¹)*(A⁻¹*B⁻¹)*(B⁻¹*A⁻¹)*(B*A) := by group
    _ = _ := by rw [e1,e2,h1]; group

lemma grp2 (h1 : B*A = (B*A⁻¹)*(B*A⁻¹)*(A⁻¹*B)) (h3 : A*B = (B*A⁻¹)*(A⁻¹*B)*(A⁻¹*B)) :
    A*B⁻¹*B⁻¹*A⁻¹*A⁻¹*B⁻¹*A*B =
      (A*B⁻¹)*(B⁻¹*A)*(B⁻¹*A)*(A*B⁻¹)*(B⁻¹*A)*(A*B⁻¹)*(A⁻¹*B)*(A⁻¹*B) := by
  have e1 : A⁻¹*B⁻¹ = (B⁻¹*A)*(A*B⁻¹)*(A*B⁻¹) := by rw [← mul_inv_rev,h1]; simp only [mul_inv_rev,inv_inv,mul_assoc]
  have e2 : B⁻¹*A⁻¹ = (B⁻¹*A)*(B⁻¹*A)*(A*B⁻¹) := by rw [← mul_inv_rev,h3]; simp only [mul_inv_rev,inv_inv,mul_assoc]
  calc _ = (A*B⁻¹)*(B⁻¹*A⁻¹)*(A⁻¹*B⁻¹)*(A*B) := by group
    _ = _ := by rw [e1,e2,h3]; group

lemma grp3 (h1 : B*A = (B*A⁻¹)*(B*A⁻¹)*(A⁻¹*B)) (h2 : A*A = (B*A⁻¹)*(A⁻¹*B)) :
    B*A⁻¹*B⁻¹*B⁻¹*A⁻¹*A⁻¹*B*A =
      (B*A⁻¹)*(B⁻¹*A)*(B⁻¹*A)*(A*B⁻¹)*(A*B⁻¹)*(B⁻¹*A)*(B*A⁻¹)*(A⁻¹*B) := by
  have e1 : A⁻¹*B⁻¹ = (B⁻¹*A)*(A*B⁻¹)*(A*B⁻¹) := by rw [← mul_inv_rev,h1]; simp only [mul_inv_rev,inv_inv,mul_assoc]
  have e3 : A⁻¹*A⁻¹ = (B⁻¹*A)*(A*B⁻¹) := by rw [← mul_inv_rev,h2]; simp only [mul_inv_rev,inv_inv,mul_assoc]
  calc _ = (B*A⁻¹)*(B⁻¹*A)*(A⁻¹*B⁻¹)*(A⁻¹*A⁻¹)*(B*A) := by group
    _ = _ := by rw [e1,e3,h1]; group

lemma grp4 (h2 : A*A = (B*A⁻¹)*(A⁻¹*B)) (h3 : A*B = (B*A⁻¹)*(A⁻¹*B)*(A⁻¹*B)) :
    A*B⁻¹*A⁻¹*A⁻¹*B⁻¹*B⁻¹*A*B =
      (A*B⁻¹)*(B⁻¹*A)*(A*B⁻¹)*(B⁻¹*A)*(B⁻¹*A)*(A*B⁻¹)*(A⁻¹*B)*(A⁻¹*B) := by
  have e2 : B⁻¹*A⁻¹ = (B⁻¹*A)*(B⁻¹*A)*(A*B⁻¹) := by rw [← mul_inv_rev,h3]; simp only [mul_inv_rev,inv_inv,mul_assoc]
  have e3 : A⁻¹*A⁻¹ = (B⁻¹*A)*(A*B⁻¹) := by rw [← mul_inv_rev,h2]; simp only [mul_inv_rev,inv_inv,mul_assoc]
  calc _ = (A*B⁻¹)*(B⁻¹*A)*(A⁻¹*B)*(A⁻¹*A⁻¹)*(B⁻¹*A⁻¹)*(A*B⁻¹)*(A*B) := by group
    _ = _ := by rw [e2,e3,h3]; group

end group

/-- The map g c as a permutation of the rays. -/
def gp (c : Bool) : Equiv.Perm Ray := ⟨g c,fun y => C (g c (C y)),inv_g c,g_inv c⟩

def pl (l : Le) : Equiv.Perm Ray := if l.2 then (gp l.1)⁻¹ else gp l.1

lemma pl_eq (l : Le) (y : Ray) : pl l y = le1 l y := by
  obtain ⟨c,i⟩ := l
  cases i <;> rfl

lemma ap_eq (w : Wo) (y : Ray) : ap w y = (w.map pl).prod y := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [map_cons,prod_cons,Equiv.Perm.mul_apply,pl_eq,← ih]; rfl

lemma gp_l (c : Bool) (u : Ray) : (gp c)⁻¹ (gp c u) = u := inv_g c u
lemma gp_r (c : Bool) (u : Ray) : gp c ((gp c)⁻¹ u) = u := g_inv c u

lemma inv_co (c i : Bool) (u : Ray) :
    (gp c)⁻¹ (co i u) = co (!i) (if c then (gp (!i))⁻¹ ((gp (!i))⁻¹ u) else (gp (!i))⁻¹ u) := by
  change C (g c (C (co i u))) = _
  rw [C_co,g_co]
  cases c
  · change C (co _ _) = co (!i) (C (g (!i) (C u))); rw [C_co]; simp
  · change C (co _ _) = co (!i) (C (g (!i) (C (C (g (!i) (C u)))))); rw [C_co]; simp

lemma ext_co {f h : Equiv.Perm Ray} (e : ∀ i u, f (co i u) = h (co i u)) : f = h := by
  ext1 y
  rw [← co_tl y]; exact e _ _

lemma gp_co (c i : Bool) (u : Ray) :
    gp c (co i u) = co (!i) (if c then gp i (gp i u) else gp i u) := g_co c i u

lemma rel1 : gp true*gp false = (gp true*(gp false)⁻¹)*(gp true*(gp false)⁻¹)*((gp false)⁻¹*gp true) := by
  refine ext_co fun i u => ?_
  cases i <;> simp only [Equiv.Perm.mul_apply,gp_co,inv_co,Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false,gp_l,gp_r]
lemma rel2 : gp false*gp false = (gp true*(gp false)⁻¹)*((gp false)⁻¹*gp true) := by
  refine ext_co fun i u => ?_
  cases i <;> simp only [Equiv.Perm.mul_apply,gp_co,inv_co,Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false,gp_l,gp_r]
lemma rel3 : gp false*gp true = (gp true*(gp false)⁻¹)*((gp false)⁻¹*gp true)*((gp false)⁻¹*gp true) := by
  refine ext_co fun i u => ?_
  cases i <;> simp only [Equiv.Perm.mul_apply,gp_co,inv_co,Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false,gp_l,gp_r]

def wA : Le := (false,false)
def wa : Le := (false,true)
def wB : Le := (true,false)
def wb : Le := (true,true)

/-- m₁ (false) and m₂ (true). -/
def mm : Bool → Wo
  | false => [wB,wa, wb,wA, wb,wA, wA,wb, wA,wb, wb,wA, wB,wa, wa,wB]
  | true => [wB,wa, wb,wA, wA,wb, wA,wb, wb,wA, wb,wA, wB,wa, wa,wB]
/-- n₁ (false) and n₂ (true). -/
def nn : Bool → Wo
  | false => [wA,wb, wb,wA, wb,wA, wA,wb, wb,wA, wA,wb, wa,wB, wa,wB]
  | true => [wA,wb, wb,wA, wA,wb, wb,wA, wb,wA, wA,wb, wa,wB, wa,wB]

lemma sec_mm0 (i : Bool) (u : Ray) : ap (sec (mm i) false) u = ap (mm (!i)) u := by
  cases i
  · rw [show sec (mm false) false = [wB,wB,wb,wa,wa,wA,wa,wa,wA,wB,wb,wb,wB,wb,wb,wa,wa,wA,wB,wB,wb,wa,wA,wA] from by decide,ap_eq,ap_eq]
    refine congrArg (fun f : Equiv.Perm Ray => f u) ?_
    refine Eq.trans ?_ ((grp1 rel1 rel3).trans ?_)
    · simp [pl,wA,wa,wB,wb,mul_assoc]
    · simp [mm,pl,wA,wa,wB,wb,mul_assoc]
  · rw [show sec (mm true) false = [wB,wB,wb,wa,wa,wA,wB,wb,wb,wB,wb,wb,wa,wa,wA,wa,wa,wA,wB,wB,wb,wa,wA,wA] from by decide,ap_eq,ap_eq]
    refine congrArg (fun f : Equiv.Perm Ray => f u) ?_
    refine Eq.trans ?_ ((grp3 rel1 rel2).trans ?_)
    · simp [pl,wA,wa,wB,wb,mul_assoc]
    · simp [mm,pl,wA,wa,wB,wb,mul_assoc]

lemma sec_mm1 (i : Bool) (u : Ray) : ap (sec (mm i) true) u = ap (nn i) u := by
  cases i
  · rw [show sec (mm false) true = [wA,wA,wa,wb,wb,wB,wb,wb,wB,wA,wa,wa,wA,wa,wa,wb,wb,wB,wA,wA,wa,wb,wB,wB] from by decide,ap_eq,ap_eq]
    refine congrArg (fun f : Equiv.Perm Ray => f u) ?_
    refine Eq.trans ?_ ((grp2 rel1 rel3).trans ?_)
    · simp [pl,wA,wa,wB,wb,mul_assoc]
    · simp [nn,pl,wA,wa,wB,wb,mul_assoc]
  · rw [show sec (mm true) true = [wA,wA,wa,wb,wb,wB,wA,wa,wa,wA,wa,wa,wb,wb,wB,wb,wb,wB,wA,wA,wa,wb,wB,wB] from by decide,ap_eq,ap_eq]
    refine congrArg (fun f : Equiv.Perm Ray => f u) ?_
    refine Eq.trans ?_ ((grp4 rel2 rel3).trans ?_)
    · simp [pl,wA,wa,wB,wb,mul_assoc]
    · simp [nn,pl,wA,wa,wB,wb,mul_assoc]

/-- The ray 1^l 2 b c u. -/
def hg : ℕ → Bool → Bool → Ray → Ray
  | 0,b,c,u => co true (co b (co c u))
  | l+1,b,c,u => co false (hg l b c u)

def s2 (i b c : Bool) : Wo := sec (sec (nn i) b) c

lemma types : ∀ i b c, ep (mm i) = false ∧ ep (nn i) = false ∧ ep (sec (nn i) b) = false ∧
    ep (s2 i b c) = true ∧ de (s2 (!i) b c) = !de (s2 i b c) := by decide

lemma hang (b c : Bool) (u : Ray) (l : ℕ) : ∀ i,
    ap (mm i) (hg l b c u) = hg l b c (ap (s2 (i ^^ l.bodd) b c) u) := by
  induction l with
  | zero =>
    intro i
    obtain ⟨h1,h2,h3,-,-⟩ := types i b c
    change ap (mm i) (co true _) = co true (co b (co c _))
    rw [ap_co,h1,sec_mm1,ap_co,h2,ap_co,h3]
    simp [s2]
  | succ l ih =>
    intro i
    change ap (mm i) (co false _) = co false _
    rw [ap_co,(types i b c).1,sec_mm0,ih (!i),Nat.bodd_succ]
    cases i <;> cases l.bodd <;> rfl

end Kol.Lc.Schr
