import LcShort
import KolakoskiCore.Reversal
import KolakoskiCore.Records
import KolakoskiCore.DZBalance

/-!
# local-comparison, §9.1: Lemma 7 and the bound (9.2)

* `cr v y`: the first letters at the cut after v, if y are the first letters at the cut before v.
* `psi n y`: the bias of the n-fold expansion of a 2 with first letters y.
* `rr m w` and `ee m`: r(w) and e_m of the note. The maximum over the strings of length m is written
  as a supremum over rays; r(w) depends only on the first m letters.
-/

namespace Kol.Lc.Cut
open List Kol.FS Kol.Lc.Schr

/-- The first letters after the word v. -/
def cr : List Bool → Ray → Ray
  | [],y => y
  | c::v,y => cr v (g c y)

lemma cr_append (u v : List Bool) (y : Ray) : cr (u++v) y = cr v (cr u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons c u ih => exact ih _

lemma cr_co (v : List Bool) (i : Bool) (u : Ray) :
    cr v (co i u) = co (i ^^ v.length.bodd) (cr (E i v) u) := by
  induction v generalizing i u with
  | nil => simp [cr,E]
  | cons c v ih =>
    change cr v (g c (co i u)) = _
    rw [g_co,ih,length_cons,Nat.bodd_succ]
    congr 1
    · cases i <;> cases v.length.bodd <;> rfl
    · cases c <;> rfl

lemma Ex_co (n : ℕ) (v : List Bool) (i : Bool) (u : Ray) : Ex (n+1) v (co i u) = Ex n (E i v) u := rfl

lemma Ex_nil (n : ℕ) (y : Ray) : Ex n [] y = [] := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => exact ih _

lemma Ex_append (n : ℕ) : ∀ (u v : List Bool) (y : Ray), Ex n (u++v) y = Ex n u y++Ex n v (cr u y) := by
  induction n with
  | zero => intro u v y; rfl
  | succ n ih =>
    intro u v y
    rw [← co_tl y,cr_co,Ex_co,Ex_co,Ex_co,E_append]; exact ih _ _ _

/-- Read backwards. -/
lemma Ex_rev (n : ℕ) : ∀ (v : List Bool) (y : Ray),
    Ex n v.reverse (C (cr v y)) = (Ex n v y).reverse := by
  induction n with
  | zero => intro v y; rfl
  | succ n ih =>
    intro v y
    rw [← co_tl y,cr_co,C_co,Ex_co,Ex_co,← ih,RO.reverse_E]
    congr 2
    cases y 0 <;> cases v.length.bodd <;> rfl

lemma Ex_snoc (n : ℕ) : ∀ (v : List Bool) (y : Ray), Ex (n+1) v y = E (y n) (Ex n v y) := by
  induction n with
  | zero => intro v y; rfl
  | succ n ih => intro v y; exact ih (E (y 0) v) fun i => y (i+1)

lemma Ex_congr (n : ℕ) : ∀ (v : List Bool) {y z : Ray}, Ag n y z → Ex n v y = Ex n v z := by
  induction n with
  | zero => intro v y z _; rfl
  | succ n ih =>
    intro v y z h
    change Ex n (E (y 0) v) _ = Ex n (E (z 0) v) _
    rw [h 0 (Nat.succ_pos _)]; exact ih _ fun i hi => h (i+1) (Nat.succ_lt_succ hi)

/-- The expansion of one 2. -/
abbrev ex (n : ℕ) (y : Ray) : List Bool := Ex n [true] y

lemma ex_t (n : ℕ) (u : Ray) : ex (n+1) (co true u) = ex n u++ex n (g true u) := by
  change Ex n [true,true] u = _; exact Ex_append n [true] [true] u

lemma ex_rev (n : ℕ) (y : Ray) : ex n (C (g true y)) = (ex n y).reverse := Ex_rev n [true] y

lemma ex_pos (n : ℕ) (y : Ray) : 0 < ((ex n y).length : ℝ) := by
  have : 0 < (ex n y).length := by
    induction n generalizing y with
    | zero => exact Nat.one_pos
    | succ n ih =>
      rw [show ex (n+1) y = E (y n) (ex n y) from Ex_snoc n _ _,length_E]
      exact (ih y).trans_le (length_le_valsum _)
  exact_mod_cast this

/-- The bias of the n-fold expansion of a 2. -/
noncomputable def psi (n : ℕ) (y : Ray) : ℝ := (d (ex n y) : ℝ)/(ex n y).length

lemma d_ex (n : ℕ) (y : Ray) : (d (ex n y) : ℝ) = psi n y*(ex n y).length :=
  (div_mul_cancel₀ _ (ex_pos n y).ne').symm

lemma abs_psi (n : ℕ) (y : Ray) : |psi n y| ≤ 1 := by
  rw [psi,abs_div,abs_of_pos (ex_pos n y),div_le_one (ex_pos n y)]
  exact DZ.Ray.abs_dR _

lemma psi_congr {n : ℕ} {y z : Ray} (h : Ag n y z) : psi n y = psi n z := by
  unfold psi ex; rw [Ex_congr n _ h]

lemma psi_rev (n : ℕ) (y : Ray) : psi n (C (g true y)) = psi n y := by
  unfold psi
  rw [ex_rev,length_reverse]
  congr 2
  simp [d]

/-- η_n. -/
noncomputable def eta (n : ℕ) : ℝ := ⨆ y : Ray, |psi n y-psi n (C y)|

lemma eta_le (n : ℕ) (y : Ray) : |psi n y-psi n (C y)| ≤ eta n :=
  le_ciSup (f := fun y : Ray => |psi n y-psi n (C y)|) ⟨2,by
    rintro _ ⟨y,rfl⟩
    have a := abs_psi n y
    have b := abs_psi n (C y)
    have := abs_sub (psi n y) (psi n (C y))
    change |_| ≤ _
    linarith⟩ y

lemma eta_nonneg (n : ℕ) : 0 ≤ eta n := (abs_nonneg _).trans (eta_le n (fun _ => true))

/-- A_n. -/
noncomputable def AA (n : ℕ) : ℝ := 5*eta n+5*eta (n+1)+2*eta (n+2)

lemma psi_g2 (n : ℕ) (y : Ray) : |psi n (g true y)-psi n y| ≤ eta n := by
  rw [← psi_rev n y]; exact eta_le n _

lemma psi_t (n : ℕ) (u : Ray) : |psi (n+1) (co true u)-psi n u| ≤ eta n := by
  have p := ex_pos n u
  have q := ex_pos n (g true u)
  have e : psi (n+1) (co true u)-psi n u =
      (ex n (g true u)).length/((ex n u).length+(ex n (g true u)).length)*
        (psi n (g true u)-psi n u) := by
    have a := d_ex n u
    have b := d_ex n (g true u)
    rw [psi,ex_t,d_append,length_append]
    push_cast
    rw [a,b]; field_simp; ring
  rw [e,abs_mul,abs_of_pos (by positivity)]
  have : ((ex n (g true u)).length : ℝ)/((ex n u).length+(ex n (g true u)).length) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  calc _ ≤ 1*eta n := mul_le_mul this (psi_g2 n u) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **Lemma 7(a).** A new first letter. (It also holds for n = 1.) -/
theorem lemma_seven_a (n : ℕ) (j : Bool) (u : Ray) :
    |psi (n+1) (co j u)-psi n u| ≤ eta (n+1)+2*eta n := by
  have p := eta_nonneg n
  have p' := eta_nonneg (n+1)
  cases j
  · have a := eta_le (n+1) (co false u)
    rw [C_co] at a
    have b := psi_t n (C u)
    have c := eta_le n u
    rw [abs_le] at *
    change _ ≤ psi (n+1) (co false u)-psi (n+1) (co true (C u)) ∧
      psi (n+1) (co false u)-psi (n+1) (co true (C u)) ≤ _ at a
    constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]
  · have := psi_t n u; linarith

lemma psi_g11 (n : ℕ) (v : Ray) : |psi n (g false (g false v))-psi n v| ≤ 3*eta n+2*eta (n+1) := by
  have a := psi_t n (g false (g false v))
  rw [← g2f] at a
  have b := psi_g2 (n+1) (co false v)
  have c := lemma_seven_a n false v
  rw [abs_le] at *
  constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]

lemma eta_AA (n : ℕ) : eta (n+1)+2*eta n ≤ AA n ∧ 0 ≤ AA n := by
  have a := eta_nonneg n
  have b := eta_nonneg (n+1)
  have c := eta_nonneg (n+2)
  unfold AA; constructor <;> linarith

/-- **Lemma 7(b).** A crossing. -/
theorem lemma_seven_b (n : ℕ) (c : Bool) (v : Ray) : |psi n (g c v)-psi n v| ≤ AA n := by
  have p := eta_nonneg n
  have p1 := eta_nonneg (n+1)
  have p2 := eta_nonneg (n+2)
  cases c
  · have a := psi_g2 n (g false v)
    have b := lemma_seven_a n false (g true (g false v))
    have e : g false (g false (co false v)) = co false (g true (g false v)) := by rw [g1f,g1t]
    rw [← e] at b
    have c := psi_g11 (n+1) (co false v)
    have f := lemma_seven_a n false v
    unfold AA
    rw [abs_le] at *
    constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2,f.1,f.2]
  · have := psi_g2 n v; unfold AA; linarith
theorem lemma_seven_b' (n : ℕ) (c : Bool) (v : Ray) :
    |psi n (C (g c (C v)))-psi n v| ≤ AA n := by
  have := lemma_seven_b n c (C (g c (C v)))
  rwa [g_inv,abs_sub_comm] at this

/-- r(w), for the first m letters of w. -/
noncomputable def rr (m : ℕ) (w : Ray) : ℝ := (alt (ex m w) : ℝ)/valsum (ex m w)
/-- e_m. -/
noncomputable def ee (m : ℕ) : ℝ := ⨆ w : Ray, |rr m w+rr m (C w)|

lemma psi_succ (m : ℕ) (w : Ray) : psi (m+1) w = eps (w m)*rr m w := by
  unfold psi rr
  rw [show ex (m+1) w = E (w m) (ex m w) from Ex_snoc m _ _,d_E,length_E]
  push_cast; ring

/-- (9.1). -/
theorem eta_ee (m : ℕ) : eta (m+1) = ee m := by
  unfold eta ee
  congr 1; funext w
  rw [psi_succ,psi_succ,show C w m = !w m from rfl,eps_not]
  cases w m <;> simp only [eps,ite_true,Bool.false_eq_true,ite_false] <;> push_cast
  · rw [← abs_neg]; congr 1; ring
  · congr 1; ring

lemma abs_rr (m : ℕ) (w : Ray) : |rr m w| = |psi (m+1) w| := by
  rw [psi_succ,abs_mul]; cases w m <;> simp [eps]

lemma ee_nonneg (m : ℕ) : 0 ≤ ee m := by rw [← eta_ee]; exact eta_nonneg _

/-- Along a path. -/
lemma psi_path {n k : ℕ} {y z : Ray} (h : Pu k y z) : |psi n z-psi n y| ≤ k*AA n := by
  induction h with
  | nil => simp
  | @s k y z _ ih =>
    have := lemma_seven_b n false z
    have t := abs_sub_le (psi n (g false z)) (psi n z) (psi n y)
    push_cast; linarith
  | @si k y z _ ih =>
    have := lemma_seven_b n false z
    rw [abs_sub_comm] at this
    have t := abs_sub_le (psi n z) (psi n (g false z)) (psi n y)
    push_cast; linarith
  | @t k y z _ ih =>
    have := lemma_seven_b n true z
    have t := abs_sub_le (psi n (g true z)) (psi n z) (psi n y)
    push_cast; linarith
  | @ti k y z _ ih =>
    have := lemma_seven_b n true z
    rw [abs_sub_comm] at this
    have t := abs_sub_le (psi n z) (psi n (g true z)) (psi n y)
    push_cast; linarith

/-- (9.2), for any bound D on the diameter of the graph on the strings of length m+1. -/
theorem nine_two {m : ℕ} {D : ℝ}
    (hD : ∀ y z : Ray, ∃ k : ℕ, (k : ℝ) ≤ D ∧ ∃ z', Ag (m+1) z' z ∧ Pu k y z') (w : Ray) :
    |rr m w| ≤ 1/2*D*(5*ee m+5*ee (m+1)+2*ee (m+2)) := by
  obtain ⟨k,hk,z,hz,p⟩ := hD w fun i => if i = m then !w i else w i
  have h1 : psi (m+1) z = -psi (m+1) w := by
    rw [psi_congr hz,psi_succ,psi_succ]
    have : ex m (fun i => if i = m then !w i else w i) = ex m w :=
      Ex_congr m _ fun i hi => ite_eq_right hi.ne
    unfold rr
    rw [this,ite_eq_left rfl,eps_not]; push_cast; ring
  have h2 := psi_path (n := m+1) p
  rw [h1] at h2
  have h3 : |-psi (m+1) w-psi (m+1) w| = 2*|psi (m+1) w| := by
    rw [show -psi (m+1) w-psi (m+1) w = -(2*psi (m+1) w) by ring,abs_neg,abs_mul]; norm_num
  rw [h3,← abs_rr] at h2
  have h4 : AA (m+1) = 5*ee m+5*ee (m+1)+2*ee (m+2) := by unfold AA; simp only [eta_ee]
  have h5 := mul_le_mul_of_nonneg_right hk (eta_AA (m+1)).2
  rw [h4] at h2 h5
  linarith

/-- (9.2) with Lemma 8. -/
theorem nine_two' : ∃ B : ℝ, 0 < B ∧ ∀ m w,
    |rr m w| ≤ B*(m+1 : ℕ)*2^(√((m+1 : ℕ) : ℝ))*(5*ee m+5*ee (m+1)+2*ee (m+2)) := by
  obtain ⟨B,hB,h⟩ := lemma_eight
  refine ⟨B/2,by positivity,fun m w => ?_⟩
  refine (nine_two (h (m+1) (by omega)) w).trans_eq ?_
  ring

end Kol.Lc.Cut
#print axioms Kol.Lc.Cut.nine_two'
