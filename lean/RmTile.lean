import LcTen

/-! structure/rate-and-morphicity, Section 2: a letter 1 that waits next to a growing sibling
((2.2), (2.5), (2.6), (2.7)), and the length of a 2-tile (Lemma 1(b)).

* `be w`: the bias of the word w; `psi n y` is the bias of the 2-tile `ex n y`.
* `ct i z`, `cf i z`: the column z after i letters 2, or after i letters 1.
* `Rw a u i`: the word R_i(u) for |u| = a; `Dw a u i`: D_i(u); `qw a u i`: q_i = w/(w+M_i(u)). -/
namespace Kol.Rm
open List Kol.Lc Kol.Lc.Schr Kol.Lc.Cut
open Kol.FS (Ex)
variable {a h i j l n : ℕ} {u v x y z : Ray} {A B : List Bool}

/-- The bias of a word. -/
noncomputable def be (w : List Bool) : ℝ := (d w:ℝ)/w.length

lemma psi_be (n : ℕ) (y : Ray) : psi n y = be (ex n y) := rfl

lemma be_mul (A : List Bool) : be A*A.length = d A := by
  rcases A with _ | ⟨c,A⟩
  · simp [d]
  · exact div_mul_cancel₀ _ (by simp only [length_cons]; positivity)

lemma be_abs (A : List Bool) : |be A| ≤ 1 := by
  unfold be
  rw [abs_div,Nat.abs_cast]
  exact div_le_one_of_le₀ (DZ.Ray.abs_dR A) (Nat.cast_nonneg _)

lemma be_reverse (A : List Bool) : be A.reverse = be A := by simp [be,d]

/-- The whole against the first part. -/
lemma be_first (hA : A ≠ []) : be (A++B)-be A = (B.length:ℝ)/(A.length+B.length)*(be B-be A) := by
  have a0 : (0:ℝ) < A.length := by exact_mod_cast length_pos_iff.2 hA
  have a1 := be_mul A
  have b1 := be_mul B
  have e : be (A++B) = (d A+d B:ℝ)/(A.length+B.length) := by
    unfold be; rw [d_append,length_append]; push_cast; rfl
  rw [e,← a1,← b1]
  field_simp
  ring

/-- The whole against the second part. -/
lemma be_second (hB : B ≠ []) : be (A++B)-be B = (A.length:ℝ)/(A.length+B.length)*(be A-be B) := by
  have a0 : (0:ℝ) < B.length := by exact_mod_cast length_pos_iff.2 hB
  have a1 := be_mul A
  have b1 := be_mul B
  have e : be (A++B) = (d A+d B:ℝ)/(A.length+B.length) := by
    unfold be; rw [d_append,length_append]; push_cast; rfl
  rw [e,← a1,← b1]
  field_simp
  ring

lemma be_app (hA : A ≠ []) (c : ℝ) : |be (A++B)-c| ≤ |be A-c|+|be B-be A| := by
  have t := abs_sub_le (be (A++B)) (be A) c
  have f : (B.length:ℝ)/(A.length+B.length) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) A.length]) (by positivity)
  have n : (0:ℝ) ≤ (B.length:ℝ)/(A.length+B.length) := by positivity
  rw [be_first hA,abs_mul,abs_of_nonneg n] at t
  have := mul_le_of_le_one_left (abs_nonneg (be B-be A)) f
  linarith

/-- The column z after i letters 2. -/
def ct (i : ℕ) (z : Ray) : Ray := (co true)^[i] z
/-- The column z after i letters 1. -/
def cf (i : ℕ) (z : Ray) : Ray := (co false)^[i] z

lemma ct_succ (i : ℕ) (z : Ray) : ct (i+1) z = co true (ct i z) := Function.iterate_succ_apply' _ _ _
lemma cf_succ (i : ℕ) (z : Ray) : cf (i+1) z = co false (cf i z) := Function.iterate_succ_apply' _ _ _

lemma C_ct (i : ℕ) (z : Ray) : C (ct i z) = cf i (C z) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ct_succ,cf_succ,C_co,ih]; rfl

/-- The letter 1 is crossed: a run of 1s in the column becomes a run of 2s. -/
lemma g_cf (i : ℕ) (z : Ray) : Lc.g false (cf i z) = ct i (Lc.g false z) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cf_succ,ct_succ,g1f,ih]

/-- A single 1 waits while the letters of the column are 1. -/
lemma wait_ex (i n : ℕ) (z : Ray) : Ex (n+i) [false] (cf i z) = Ex n [false] z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cf_succ]; exact ih

/-- The two children 11 of a 2. -/
lemma ex_f (n : ℕ) (x : Ray) : ex (n+1) (co false x) = Ex n [false] x++Ex n [false] (Lc.g false x) := by
  change Ex n [false,false] x = _; exact Ex_append n [false] [false] x

/-! ### The waiting letter -/

/-- R_i(u). -/
def Rw (a : ℕ) (u : Ray) (i : ℕ) : List Bool := ex (a+1+i) (ct i (co false (Lc.g true u)))

lemma Rw_succ (a : ℕ) (u : Ray) (i : ℕ) : Rw a u (i+1) =
    Rw a u i++ex (a+1+i) (Lc.g true (ct i (co false (Lc.g true u)))) := by
  unfold Rw; rw [ct_succ]; exact ex_t _ _

noncomputable def Dw (a : ℕ) (u : Ray) (i : ℕ) : ℝ := |be (Rw a u i)-psi a u|

noncomputable def Lw (a : ℕ) (u : Ray) : ℝ := (ex a u).length
noncomputable def Mw (a : ℕ) (u : Ray) (i : ℕ) : ℝ := (Rw a u i).length

/-- q_i = w/(w+M_i). -/
noncomputable def qw (a : ℕ) (u : Ray) (i : ℕ) : ℝ := Lw a u/(Lw a u+Mw a u i)

lemma Lw_pos (a : ℕ) (u : Ray) : 0 < Lw a u := ex_pos a u
lemma Mw_pos (a : ℕ) (u : Ray) (i : ℕ) : 0 < Mw a u i := ex_pos _ _

lemma Mw_mono (a : ℕ) (u : Ray) : Monotone (Mw a u) := by
  refine monotone_nat_of_le_succ fun i => ?_
  unfold Mw; rw [Rw_succ,length_append]; push_cast; linarith [Nat.cast_nonneg (α := ℝ)
    (ex (a+1+i) (Lc.g true (ct i (co false (Lc.g true u))))).length]

/-- The column at the other end. -/
def op (u : Ray) : Ray := C (Lc.g true u)

lemma op_op (u : Ray) : op (op u) = u := inv_g true u
lemma psi_op (a : ℕ) (u : Ray) : psi a (op u) = psi a u := psi_rev a u
lemma Lw_op (a : ℕ) (u : Ray) : Lw a (op u) = Lw a u := by
  unfold Lw op; rw [ex_rev,length_reverse]
lemma C_op (u : Ray) : C (Lc.g true u) = op u := rfl
lemma g_op (u : Ray) : Lc.g true (op u) = C u := g_C_g true u

lemma Dw_nonneg (a : ℕ) (u : Ray) (i : ℕ) : 0 ≤ Dw a u i := abs_nonneg _
lemma Dw_two (a : ℕ) (u : Ray) (i : ℕ) : Dw a u i ≤ 2 := by
  have := abs_sub (be (Rw a u i)) (psi a u)
  have := be_abs (Rw a u i)
  have := abs_psi a u
  unfold Dw; linarith

/-- (2.2). -/
theorem two_two (n : ℕ) (v : Ray) : |psi (n+1) (co false (Lc.g true v))-psi n v| ≤ Lc.Cut.eta (n+1)+Lc.Cut.eta n := by
  have a := eta_le (n+1) (co false (Lc.g true v))
  rw [C_co,C_op,Bool.not_false] at a
  have b := psi_t n (op v)
  rw [psi_op] at b
  have := abs_sub_le (psi (n+1) (co false (Lc.g true v))) (psi (n+1) (co true (op v))) (psi n v)
  linarith

/-- (2.5). -/
theorem two_five (a : ℕ) (u : Ray) (i : ℕ) : Dw a u (i+2) ≤ Lc.Cut.eta (a+1+(i+2))+
    Mw a (op u) i/(Lw a u+Mw a (op u) i)*Dw a (op u) i := by
  have e := eta_le (a+1+(i+2)) (ct (i+2) (co false (Lc.g true u)))
  rw [C_ct,C_co,C_op,Bool.not_false] at e
  have s : ex (a+1+(i+2)) (cf (i+2) (co true (op u))) = ex a (op u)++Rw a (op u) i := by
    rw [cf_succ,show a+1+(i+2) = a+(i+2)+1 by omega,ex_f,g_cf,ct_succ]
    congr 1
    · rw [show a+(i+2) = a+1+(i+1) by omega,wait_ex]; rfl
    · rw [g1t,show a+(i+2) = a+1+i+1 by omega]; rfl
  have t := be_first (A := ex a (op u)) (B := Rw a (op u) i)
    (length_pos_iff.1 (by exact_mod_cast ex_pos a (op u)))
  rw [← s,← psi_be,← psi_be,psi_op] at t
  have w : |psi (a+1+(i+2)) (cf (i+2) (co true (op u)))-psi a u| =
      Mw a (op u) i/(Lw a u+Mw a (op u) i)*Dw a (op u) i := by
    rw [t,abs_mul,abs_of_nonneg (by positivity)]
    unfold Dw; rw [psi_op,← Lw_op a u]; rfl
  have := abs_sub_le (psi (a+1+(i+2)) (ct (i+2) (co false (Lc.g true u))))
    (psi (a+1+(i+2)) (cf (i+2) (co true (op u)))) (psi a u)
  rw [w] at this
  exact this.trans (add_le_add e le_rfl)

lemma frac_le (a : ℕ) (u v : Ray) (i : ℕ) : Mw a v i/(Lw a u+Mw a v i) ≤ 1 := by
  have := Lw_pos a u
  have := Mw_pos a v i
  rw [div_le_one (by linarith)]; linarith

lemma qw_pos (a : ℕ) (u : Ray) (i : ℕ) : 0 < qw a u i := by
  have := Lw_pos a u
  have := Mw_pos a u i
  unfold qw; positivity

lemma qw_one (a : ℕ) (u : Ray) (i : ℕ) : 1-qw a u i = Mw a u i/(Lw a u+Mw a u i) := by
  have := Lw_pos a u
  have := Mw_pos a u i
  unfold qw; field_simp; ring

lemma qw_le (a : ℕ) (u : Ray) (i : ℕ) : qw a u i ≤ 1 := by
  have := Lw_pos a u
  have := Mw_pos a u i
  have := qw_one a u i
  have : 0 ≤ Mw a u i/(Lw a u+Mw a u i) := by positivity
  linarith

lemma qw_anti (a : ℕ) (u : Ray) : Antitone (qw a u) := fun i j h => by
  have := Lw_pos a u
  have := Mw_pos a u i
  have := Mw_mono a u h
  unfold qw; gcongr

/-- (2.6), with q_{i} for the index i+4 on the left. -/
theorem two_six' (a : ℕ) (u : Ray) (i : ℕ) : Dw a u (i+4) ≤ Lc.Cut.eta (a+1+(i+4))+Lc.Cut.eta (a+(i+4)-1)+
    (1-qw a u i)*Dw a u i := by
  have s := two_five a u (i+2)
  have t := two_five a (op u) i
  rw [op_op,Lw_op,← qw_one] at t
  have f := mul_le_mul (frac_le a u (op u) (i+2)) t (Dw_nonneg _ _ _) zero_le_one
  rw [show a+(i+4)-1 = a+1+(i+2) by omega]
  rw [show i+2+2 = i+4 from rfl] at s
  linarith

/-- (2.6). -/
theorem two_six (a : ℕ) (u : Ray) (i : ℕ) (h : 4 ≤ i) : Dw a u i ≤ Lc.Cut.eta (a+1+i)+Lc.Cut.eta (a+i-1)+
    (1-qw a u i)*Dw a u (i-4) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+4 := ⟨i-4,by omega⟩
  refine (two_six' a u j).trans ?_
  have := mul_le_mul_of_nonneg_right (sub_le_sub_left (qw_anti a u (show j ≤ j+4 by omega)) 1) (Dw_nonneg a u j)
  rw [Nat.add_sub_cancel]; linarith

/-- (2.7). The note asks for a ≥ 1; this is not needed here. -/
theorem two_seven (a : ℕ) (u : Ray) (i : ℕ) : Dw a u i ≤ Lc.Cut.eta a+Lc.Cut.eta (a+1)+
    ∑ s ∈ Finset.range i, Lc.Cut.eta (a+1+s) := by
  induction i with
  | zero =>
    have := two_two a u
    rw [Finset.sum_range_zero,add_zero,add_comm]; exact this
  | succ i ih =>
    have p : Rw a u i ≠ [] := length_pos_iff.1 (by exact_mod_cast ex_pos (a+1+i) (ct i (co false (Lc.g true u))))
    have e := be_app (B := ex (a+1+i) (Lc.g true (ct i (co false (Lc.g true u))))) p (psi a u)
    rw [← Rw_succ] at e
    have g := psi_g2 (a+1+i) (ct i (co false (Lc.g true u)))
    rw [Finset.sum_range_succ]
    exact e.trans ((add_le_add ih g).trans_eq (by ring))

/-! ### Lemma 1(b) -/

lemma grow {w : List Bool} (hw : DB.Smooth w) (b : Bool) : (4*(w.length:ℝ)-2)/3 ≤ (E b w).length := by
  have t := third w (CX.smooth_nt w hw)
  have e := DZ.length_E' b w
  have : (4*w.length:ℝ) ≤ 3*(E b w).length+2 := by exact_mod_cast (by omega : 4*w.length ≤ 3*(E b w).length+2)
  linarith

/-- Lemma 1(b). -/
theorem one_b (y : Ray) (h : 3 ≤ n) : 2+(4/3:ℝ)^(n-3) ≤ (ex n y).length := by
  induction n, h using Nat.le_induction with
  | base =>
    have : 3 ≤ (ex 3 y).length := by
      unfold ex
      simp only [Ex,E]
      cases y 0 <;> cases y 1 <;> cases y 2 <;> decide
    have : (3:ℝ) ≤ (ex 3 y).length := by exact_mod_cast this
    norm_num; linarith
  | succ n hn ih =>
    have g := grow (smooth_Ex (smooth_one true) n y) (y n)
    unfold ex at *
    rw [Ex_snoc,show n+1-3 = n-3+1 by omega,pow_succ]
    linarith

lemma ex_ge (y : Ray) (h : 3 ≤ n) : (4/3:ℝ)^(n-3) ≤ (ex n y).length := by linarith [one_b y h]

lemma ex_le (n : ℕ) (y : Ray) : (ex n y).length ≤ 2^n := len_le n true y

end Kol.Rm
