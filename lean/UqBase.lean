import DkAddr
import FxBase

/-!
# structure/unique-or-repeated, §1: rows with columns

A row is a two-sided sequence x of letters (`false` is 1, `true` is 2). A point of `Z` is a row with
the column of its site 0. The columns of all other sites follow by crossing.

* `cr x k`: the crossing map from site 0 to site k. `mv k z`: the same row, seen from site k.
* `up z`: the row above, seen from the letter above site 0.
* `up_mv`: going up and moving along the row commute.
* `ty z`: the infinite type of site 0, its letter with its column.
-/

namespace Kol.Uq
open List hiding cons
open TT TZ
open DZ.Ray (R Agr cons)
open Kol.Ca (eg)
open Kol.Fx (gw gw_app gw_one gw_cons' eg_cons)

/-- The crossing map from site 0 to site k. -/
def cr (x : ℤ → Bool) : ℤ → Equiv.Perm R
  | Int.ofNat n => gw (wd x 0 n)
  | Int.negSucc n => (gw (wd x (Int.negSucc n) (n+1)))⁻¹

lemma cr_zero (x : ℤ → Bool) : cr x 0 = 1 := rfl
lemma cr_nat (x : ℤ → Bool) (n : ℕ) : cr x n = gw (wd x 0 n) := rfl

/-- Crossing one more letter. -/
lemma cr_succ (x : ℤ → Bool) : ∀ k : ℤ, cr x (k+1) = eg (x k)*cr x k
  | Int.ofNat n => by
    show gw (wd x 0 (n+1)) = _
    rw [wd_succ,gw_app,gw_one,zero_add]; rfl
  | Int.negSucc 0 => by
    show gw (wd x 0 0) = eg (x (-1))*(gw (wd x (-1) 1))⁻¹
    rw [wd_one,gw_one,mul_inv_cancel]; rfl
  | Int.negSucc (n+1) => by
    show (gw (wd x (Int.negSucc n) (n+1)))⁻¹ =
      eg (x (Int.negSucc (n+1)))*(gw (wd x (Int.negSucc (n+1)) (n+1+1)))⁻¹
    have e : wd x (Int.negSucc (n+1)) (n+1+1) =
        x (Int.negSucc (n+1))::wd x (Int.negSucc n) (n+1) := by
      refine (congrArg (wd x _) (Nat.add_comm (n+1) 1)).trans ?_
      rw [wd_add,wd_one]; rfl
    rw [e,gw_cons',mul_inv_rev,mul_inv_cancel_left]

lemma cr_one (x : ℤ → Bool) : cr x 1 = eg (x 0) := by
  have := cr_succ x 0; rwa [cr_zero,mul_one,zero_add] at this

/-- Crossing in two steps. -/
lemma cr_add (x : ℤ → Bool) (a k : ℤ) : cr x (a+k) = cr (zsh a x) k*cr x a := by
  have step (k : ℤ) : cr x (a+k) = cr (zsh a x) k*cr x a ↔
      cr x (a+(k+1)) = cr (zsh a x) (k+1)*cr x a := by
    rw [← add_assoc,cr_succ,cr_succ,mul_assoc,show zsh a x k = x (a+k) from by rw [zsh,add_comm]]
    exact (mul_right_inj _).symm
  induction k using Int.induction_on with
  | zero => rw [add_zero,cr_zero,one_mul]
  | succ i ih => exact (step _).1 ih
  | pred i ih => exact (step _).2 (by rwa [sub_add_cancel])

/-- A row with the column of its site 0. -/
abbrev Z := (ℤ → Bool) × R

/-- The same row seen from site k. -/
def mv (k : ℤ) (z : Z) : Z := (zsh k z.1,cr z.1 k z.2)

lemma mv_zero (z : Z) : mv 0 z = z :=
  Prod.ext (funext fun i => congrArg z.1 (add_zero i)) rfl
lemma mv_mv (a b : ℤ) (z : Z) : mv b (mv a z) = mv (a+b) z := by
  refine Prod.ext ?_ ?_
  · show zsh b (zsh a z.1) = _
    rw [zsh_zsh,add_comm]; rfl
  · show cr (zsh a z.1) b (cr z.1 a z.2) = _
    rw [← Equiv.Perm.mul_apply,← cr_add]; rfl

/-- The infinite type of site 0. -/
def ty (z : Z) : Bool × R := (z.1 0,z.2)

/-- The row above, seen from the letter above site 0. Its column begins with the letter of the run of
site 0, and goes on with the column at the start of this run. -/
def up (z : Z) : Z := (DD z.1,cons (z.1 0) (cr z.1 (st z.1) z.2))

variable {x : ℤ → Bool}

/-- Crossing in the row above, from run start to run start. -/
lemma cr_Dz (hx : NoTri x) (h0 : IsRS x 0) (t : R) (k : ℤ) :
    cr (Dz x) k (cons (x 0) t) = cons (x (rs x k)) (cr x (rs x k) t) := by
  have run (k : ℤ) : cr x (rs x (k+1)) = (eg (x (rs x k)))^(val (Dz x k))*cr x (rs x k) := by
    rw [rs_succ_eq hx h0]
    cases h : Dz x k with
    | false =>
      show cr x (rs x k+1) = _
      rw [cr_succ]; exact congrArg (·*_) (pow_one _).symm
    | true =>
      have e : x (rs x k) = x (rs x k+1) := of_decide_eq_true h
      show cr x (rs x k+2) = _
      rw [show rs x k+2 = rs x k+1+1 by ring,cr_succ,cr_succ,← e,← mul_assoc]
      exact congrArg (·*_) (sq _).symm
  have step (k : ℤ) : cr (Dz x) k (cons (x 0) t) = cons (x (rs x k)) (cr x (rs x k) t) ↔
      cr (Dz x) (k+1) (cons (x 0) t) = cons (x (rs x (k+1))) (cr x (rs x (k+1)) t) := by
    have e : cons (x (rs x (k+1))) (cr x (rs x (k+1)) t) =
        eg (Dz x k) (cons (x (rs x k)) (cr x (rs x k) t)) := by
      rw [eg_cons,letter_rs_succ hx h0,run]; rfl
    rw [cr_succ,e,Equiv.Perm.mul_apply]
    exact (EmbeddingLike.apply_eq_iff_eq _).symm
  induction k using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (step _).1 ih
  | pred i ih => exact (step _).2 (by rwa [sub_add_cancel])

lemma hd_zero (x : ℤ → Bool) : hd x 0 = x 0 := by
  show x (0+st x) = x 0
  rw [zero_add]
  rcases st_cases x with ⟨a,b⟩ | ⟨a,_⟩
  · rw [a,b]
  · rw [a]

/-- Going up and moving along the row commute. -/
theorem up_mv {x : ℤ → Bool} (hx : NoTri x) (s : R) {z k : ℤ} (h : InRun x z k) :
    up (mv z (x,s)) = mv k (up (x,s)) := by
  refine Prod.ext (h.DD_eq hx) ?_
  show cons (zsh z x 0) (cr (zsh z x) (st (zsh z x)) (cr x z s)) =
    cr (DD x) k (cons (x 0) (cr x (st x) s))
  rw [← Equiv.Perm.mul_apply,← cr_add,h.st_eq hx,add_sub_cancel,cr_add,Equiv.Perm.mul_apply]
  have := cr_Dz (noTri_hd hx) (isRS_hd hx) (cr x (st x) s) k
  rw [hd_zero] at this
  refine Eq.trans ?_ this.symm
  have e : zsh z x 0 = hd x (rs (hd x) k) := by
    rw [letter_rsZ (noTri_hd hx) (isRS_hd hx),hd_zero,← h.letter hx]
    exact congrArg x (zero_add z)
  rw [e]; rfl

/-- The letter above and the digit. -/
lemma up_letter (z : Z) (hx : NoTri z.1) : (up z).1 0 = Dk.lt (dig z.1) := DD_zero hx

/-- Equal types and equal digits: the types above are equal. -/
lemma ty_up {z w : Z} (hz : NoTri z.1) (hw : NoTri w.1) (h : ty z = ty w) (d : dig z.1 = dig w.1) :
    ty (up z) = ty (up w) := by
  obtain ⟨a,b⟩ := Prod.ext_iff.1 h
  have e : ∀ v : Z, cr v.1 (st v.1) v.2 = if dig v.1 = 2 then (eg (v.1 0))⁻¹ v.2 else v.2 := fun v => by
    have m : cr v.1 (-1) = (eg (v.1 (-1)))⁻¹ := by
      show (gw (wd v.1 (-1) 1))⁻¹ = _
      rw [wd_one,gw_one]
    rcases st_cases v.1 with ⟨p,q⟩ | ⟨p,_⟩
    · rw [ite_eq_left (dig_eq_two_iff.2 p),p,m,q]
    · rw [ite_eq_right fun g => by rw [dig_eq_two_iff.1 g] at p; exact absurd p (by decide),p]; rfl
  refine Prod.ext ?_ ?_
  · show (up z).1 0 = (up w).1 0
    rw [up_letter z hz,up_letter w hw,d]
  · show cons (z.1 0) (cr z.1 (st z.1) z.2) = cons (w.1 0) (cr w.1 (st w.1) w.2)
    have a' : z.1 0 = w.1 0 := a
    have b' : z.2 = w.2 := b
    rw [e,e,d,a',b']

end Kol.Uq
