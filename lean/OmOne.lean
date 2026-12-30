import OmTile
import RmPart

/-! structure/one-mean, Lemma 3 and Theorem 1.

The sum over the splits is done by induction on the height of the tile, and not by the charging of
Section 3.3: the waiting child of a split 11 is itself a tile, and its energy counts only heights below
its own. This gives the constant 14 in place of 19.

* `Wt k n = 14·Σ_{⌈k/4⌉ ≤ h < n} η_h²` and `Zt k n = Σ_{k ≤ j < n} 13·0.892^j`. -/
namespace Kol.Om
open Finset Kol.Lc Kol.Lc.Schr Kol.Lc.Cut Kol.Rm
open Kol.FS (Ex)
variable {k n i j a m l h : ℕ} {u v x y z : Ray} {c : Bool}

local notation "η" => Lc.Cut.eta

/-! ### Lemma 3 -/

/-- **(2.3)**. -/
theorem two_three (a : ℕ) (u : Ray) (i : ℕ) (h : Mw a u i ≤ Lw a u) :
    Dw a u (i+4) ≤ η (a+1+(i+4))+η (a+1+(i+2))+1/2*Dw a u i := by
  have s := two_five a u (i+2)
  have t := two_five a (op u) i
  rw [op_op,Lw_op] at t
  have w0 := Lw_pos a u
  have m0 := Mw_pos a u i
  have f : Mw a u i/(Lw a u+Mw a u i) ≤ 1/2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have t' : Dw a (op u) (i+2) ≤ η (a+1+(i+2))+1/2*Dw a u i :=
    t.trans (add_le_add_right (mul_le_mul_of_nonneg_right f (Dw_nonneg _ _ _)) _)
  have g := mul_le_mul (frac_le a u (op u) (i+2)) t' (Dw_nonneg _ _ _) zero_le_one
  rw [show i+2+2 = i+4 from rfl] at s
  linarith

/-! ### One episode -/

/-- n_i, the mass of the second child of T_{i+1}. -/
noncomputable def nw (a : ℕ) (u : Ray) (i : ℕ) : ℝ := (ex (a+1+i) (Lc.g true (ct i (co false (Lc.g true u))))).length

lemma nw_pos (a : ℕ) (u : Ray) (i : ℕ) : 0 < nw a u i := ex_pos _ _

lemma Mw_succ (a : ℕ) (u : Ray) (i : ℕ) : Mw a u (i+1) = Mw a u i+nw a u i := by
  unfold Mw nw; rw [Rw_succ,List.length_append]; push_cast; rfl

/-- **(3.2)**, one step. -/
lemma Dw_step (a : ℕ) (u : Ray) (i : ℕ) : Dw a u (i+1) ≤ Dw a u i+nw a u i/Mw a u (i+1)*η (a+1+i) := by
  have p : Rw a u i ≠ [] := List.length_pos_iff.1 (Nat.cast_pos.1 (Mw_pos a u i))
  have e := be_first (B := ex (a+1+i) (Lc.g true (ct i (co false (Lc.g true u))))) p
  rw [← Rw_succ] at e
  have g := psi_g2 (a+1+i) (ct i (co false (Lc.g true u)))
  have t := abs_sub_le (be (Rw a u (i+1))) (be (Rw a u i)) (psi a u)
  have q : 0 ≤ nw a u i/(Mw a u i+nw a u i) := div_nonneg (nw_pos a u i).le
    (add_pos (Mw_pos a u i) (nw_pos a u i)).le
  rw [e,abs_mul] at t
  change _ ≤ |nw a u i/(Mw a u i+nw a u i)| * _+_ at t
  rw [abs_of_nonneg q] at t
  have := mul_le_mul_of_nonneg_left g q
  rw [Mw_succ]
  change Dw a u (i+1) ≤ |be (Rw a u i)-psi a u|+_
  change Dw a u (i+1) ≤ _ at t
  change _*|be _-be (Rw a u i)| ≤ _ at this
  linarith

lemma Dw_step' (a : ℕ) (u : Ray) (i : ℕ) : Dw a u (i+1) ≤ Dw a u i+η (a+1+i) := by
  have := Dw_step a u i
  have q : nw a u i/Mw a u (i+1) ≤ 1 := by
    rw [div_le_one (Mw_pos _ _ _),Mw_succ]; linarith [Mw_pos a u i]
  linarith [mul_le_of_le_one_left (eta_nonneg (a+1+i)) q]

lemma Dw_zero (a : ℕ) (u : Ray) : Dw a u 0 ≤ η a+η (a+1) := by
  have := two_two a u; rw [add_comm (η a)]; exact this

/-- Σ_{a ≤ h < b} η_h². -/
noncomputable def se (a b : ℕ) : ℝ := ∑ h ∈ Ico a b, η h^2

lemma se_nonneg (a b : ℕ) : 0 ≤ se a b := sum_nonneg fun _ _ => sq_nonneg _
lemma se_succ (h : a ≤ n) : se a (n+1) = se a n+η n^2 := sum_Ico_succ_top h _

/-- **(3.3)**. -/
theorem three_three (a : ℕ) (u : Ray) (i : ℕ) (h : i = 0 ∨ Mw a u i ≤ Lw a u) :
    Dw a u i^2 ≤ 7*se a (a+2+i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have d0 := Dw_nonneg a u i
    have s2 : se a (a+2) = η a^2+η (a+1)^2 := by
      rw [se_succ (by omega),se_succ le_rfl]; simp [se]
    have z := Dw_zero a u
    have e0 := eta_nonneg a
    have e1 := eta_nonneg (a+1)
    match i with
    | 0 => rw [Nat.add_zero,s2]; nlinarith [sq_nonneg (η a-η (a+1))]
    | 1 =>
      have t : Dw a u 1 ≤ _ := Dw_step' a u 0
      rw [show a+2+1 = (a+2)+1 from rfl,se_succ (by omega),s2]
      rw [Nat.add_zero] at t
      nlinarith [sq_nonneg (2*η a-η (a+1)),sq_nonneg (η (a+2))]
    | 2 =>
      have t : Dw a u 1 ≤ _ := Dw_step' a u 0
      have t' : Dw a u 2 ≤ _ := Dw_step' a u 1
      have e2 := eta_nonneg (a+2)
      rw [show a+2+2 = (a+2)+1+1 from rfl,se_succ (by omega),se_succ (by omega),s2]
      rw [Nat.add_zero] at t
      rw [show a+1+1 = a+2 from rfl] at t'
      have b : Dw a u 2 ≤ η a+2*η (a+1)+η (a+2) := by linarith
      nlinarith [sq_nonneg (2*η a-η (a+1)),sq_nonneg (2*η (a+2)-η (a+1)),sq_nonneg (η a-η (a+2)),
        sq_nonneg (η (a+2+1))]
    | 3 =>
      have t : Dw a u 1 ≤ _ := Dw_step' a u 0
      have t' : Dw a u 2 ≤ _ := Dw_step' a u 1
      have t'' : Dw a u 3 ≤ _ := Dw_step' a u 2
      have e2 := eta_nonneg (a+2)
      have e3 := eta_nonneg (a+3)
      rw [show a+2+3 = (a+2)+1+1+1 from rfl,se_succ (by omega),se_succ (by omega),se_succ (by omega),s2]
      rw [Nat.add_zero] at t
      rw [show a+1+1 = a+2 from rfl] at t'
      rw [show a+1+2 = a+3 from rfl] at t''
      have b : Dw a u 3 ≤ η a+2*η (a+1)+η (a+2)+η (a+3) := by linarith
      rw [show a+2+1 = a+3 from rfl]
      nlinarith [sq_nonneg (2*η a-η (a+1)),sq_nonneg (2*η (a+2)-η (a+1)),sq_nonneg (2*η (a+3)-η (a+1)),
        sq_nonneg (η a-η (a+2)),sq_nonneg (η a-η (a+3)),sq_nonneg (η (a+2)-η (a+3)),sq_nonneg (η (a+3+1))]
    | i+4 =>
      have hm : Mw a u i ≤ Lw a u := by
        rcases h with h | h
        · omega
        · exact (Mw_mono a u (by omega)).trans h
      have t := ih i (by omega) (.inr hm)
      have s := two_three a u i hm
      have e2 := eta_nonneg (a+1+(i+4))
      have e3 := eta_nonneg (a+1+(i+2))
      have d1 := Dw_nonneg a u i
      rw [show a+2+(i+4) = a+2+i+1+1+1+1 from rfl,se_succ (by omega),se_succ (by omega),se_succ (by omega),
        se_succ (by omega),show a+2+i+1+1+1 = a+1+(i+4) by omega,show a+2+i+1 = a+1+(i+2) by omega]
      have q : Dw a u (i+4)^2 ≤ (η (a+1+(i+4))+η (a+1+(i+2))+1/2*Dw a u i)^2 := pow_le_pow_left₀ d0 s 2
      nlinarith [sq_nonneg (η (a+1+(i+4))-η (a+1+(i+2))),sq_nonneg (η (a+2+i)),sq_nonneg (η (a+1+(i+2)+1)),
        sq_nonneg (η (a+1+(i+4))+η (a+1+(i+2))-1/2*Dw a u i)]

lemma last_small (a : ℕ) (u : Ray) (m : ℕ) : ∃ q ≤ m, (q = 0 ∨ Mw a u q ≤ Lw a u) ∧
    ∀ i, q < i → i ≤ m → Lw a u < Mw a u i := by
  induction m with
  | zero => exact ⟨0,le_rfl,.inl rfl,fun i h h' => by omega⟩
  | succ m ih =>
    by_cases h : Mw a u (m+1) ≤ Lw a u
    · exact ⟨m+1,le_rfl,.inr h,fun i h h' => by omega⟩
    · obtain ⟨q,hq,h1,h2⟩ := ih
      refine ⟨q,by omega,h1,fun i hi hi' => ?_⟩
      rcases hi'.lt_or_eq with e | rfl
      · exact h2 i hi (by omega)
      · exact not_le.1 h

lemma Dw_sum (a : ℕ) (u : Ray) {q m : ℕ} (h : q ≤ m) :
    Dw a u m ≤ Dw a u q+∑ i ∈ Ico q m, nw a u i/Mw a u (i+1)*η (a+1+i) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih => rw [sum_Ico_succ_top h]; linarith [Dw_step a u m]

/-- The first factor in the Cauchy–Schwarz inequality. -/
lemma weights (a : ℕ) (u : Ray) {q m : ℕ} (h : q ≤ m) (hq : ∀ i, q < i → i ≤ m → Lw a u < Mw a u i) :
    ∑ i ∈ Ico q m, nw a u i/Mw a u (i+1)^2 ≤ 2/Lw a u := by
  have w0 := Lw_pos a u
  have key : ∀ m, q ≤ m → (∀ i, q < i → i ≤ m → Lw a u < Mw a u i) →
      ∑ i ∈ Ico q m, nw a u i/Mw a u (i+1)^2 ≤ if m = q then 0 else 2/Lw a u-1/Mw a u m := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => intro _; simp
    | succ m h ih =>
      intro hq
      have t := ih fun i hi hi' => hq i hi (by omega)
      have m1 := Mw_pos a u m
      have m2 := Mw_pos a u (m+1)
      have s := Mw_succ a u m
      have n0 := nw_pos a u m
      have b := hq (m+1) (by omega) le_rfl
      rw [sum_Ico_succ_top h,ite_eq_right (by omega)]
      split_ifs at t with e
      · have b1 : 1/Mw a u (m+1) ≤ 1/Lw a u := one_div_le_one_div_of_le w0 b.le
        have b2 : nw a u m/Mw a u (m+1)^2 ≤ 1/Mw a u (m+1) := by
          rw [div_le_div_iff₀ (by positivity) m2]; nlinarith
        have : 2/Lw a u = 2*(1/Lw a u) := by ring
        linarith
      · have b2 : nw a u m/Mw a u (m+1)^2 ≤ 1/Mw a u m-1/Mw a u (m+1) := by
          rw [div_sub_div _ _ m1.ne' m2.ne',div_le_div_iff₀ (by positivity) (by positivity)]
          have : nw a u m = Mw a u (m+1)-Mw a u m := by linarith
          rw [this]
          have : 0 ≤ Mw a u (m+1)*(Mw a u (m+1)-Mw a u m)^2 := by positivity
          nlinarith
        linarith
  refine (key m h hq).trans ?_
  have := Mw_pos a u m
  split_ifs
  · positivity
  · linarith [show 0 ≤ 1/Mw a u m by positivity]

/-- **(3.4)**, with all i < m on the right. -/
theorem three_four (a : ℕ) (u : Ray) (m : ℕ) :
    Lw a u*Dw a u m^2 ≤ 14*Lw a u*se a (a+2+m)+4*∑ i ∈ range m, nw a u i*η (a+1+i)^2 := by
  obtain ⟨q,hq,h1,h2⟩ := last_small a u m
  have w0 := Lw_pos a u
  have s := Dw_sum a u hq
  set R := ∑ i ∈ Ico q m, nw a u i/Mw a u (i+1)*η (a+1+i) with hR
  have r0 : 0 ≤ R := sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (nw_pos _ _ _).le (Mw_pos _ _ _).le) (eta_nonneg _)
  set B := ∑ i ∈ Ico q m, nw a u i*η (a+1+i)^2 with hB
  have b0 : 0 ≤ B := sum_nonneg fun i _ => mul_nonneg (nw_pos _ _ _).le (sq_nonneg _)
  have cs : R^2 ≤ (∑ i ∈ Ico q m, nw a u i/Mw a u (i+1)^2)*B :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => div_nonneg (nw_pos _ _ _).le (sq_nonneg _))
      (fun i _ => mul_nonneg (nw_pos _ _ _).le (sq_nonneg _)) fun i _ => by
        have := Mw_pos a u (i+1); exact le_of_eq (by field_simp)
  have r : Lw a u*R^2 ≤ 2*B := by
    have := mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_right (weights a u hq h2) b0)) w0.le
    rwa [show Lw a u*(2/Lw a u*B) = 2*B by field_simp] at this
  have bb : B ≤ ∑ i ∈ range m, nw a u i*η (a+1+i)^2 :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 hi).2) fun i _ _ =>
      mul_nonneg (nw_pos _ _ _).le (sq_nonneg _)
  have t := three_three a u q h1
  have mo : se a (a+2+q) ≤ se a (a+2+m) :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) fun i _ _ => sq_nonneg _
  have p : Dw a u m^2 ≤ 2*Dw a u q^2+2*R^2 := by
    have := pow_le_pow_left₀ (Dw_nonneg a u m) s 2
    nlinarith [sq_nonneg (Dw a u q-R)]
  have := mul_le_mul_of_nonneg_left p w0.le
  have := mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_left mo (by norm_num))) w0.le
  linarith

/-! ### The induction on the height -/

noncomputable def Wt (k n : ℕ) : ℝ := 14*se ((k+3)/4) n
noncomputable def Zt (k n : ℕ) : ℝ := ∑ j ∈ Ico k n, 13*(0.892:ℝ)^j

lemma Wt_nonneg (k n : ℕ) : 0 ≤ Wt k n := mul_nonneg (by norm_num) (se_nonneg _ _)
lemma Zt_nonneg (k n : ℕ) : 0 ≤ Zt k n := sum_nonneg fun _ _ => by positivity
lemma se_mono (h : m ≤ n) (a : ℕ) : se a m ≤ se a n :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right h) fun _ _ _ => sq_nonneg _
lemma Wt_mono (h : m ≤ n) (k : ℕ) : Wt k m ≤ Wt k n := mul_le_mul_of_nonneg_left (se_mono h _) (by norm_num)
lemma Zt_mono (h : m ≤ n) (k : ℕ) : Zt k m ≤ Zt k n :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right h) fun i _ _ => by positivity
lemma Wt_succ (h : (k+3)/4 ≤ n) : Wt k (n+1) = Wt k n+14*η n^2 := by unfold Wt; rw [se_succ h]; ring
lemma Wt_add (h1 : (k+3)/4 ≤ a) (h2 : a ≤ n) : Wt k a+14*se a n = Wt k n := by
  unfold Wt se; rw [← mul_add,sum_Ico_consecutive _ h1 h2]

/-- The energy bound at the height n. -/
def Bd (k n : ℕ) : Prop := ∀ y, vt k n true y ≤ (ex n y).length*(Wt k n+Zt k n)

lemma en_le (n : ℕ) (b : Bool) (z : Ray) (D : ℝ)
    (h : |be (Ex n [b] z)-be (Ex n [b] (Lc.g b z))| ≤ D) :
    en n b z ≤ 1/4*(((Ex n [b] z).length:ℝ)+(Ex n [b] (Lc.g b z)).length)*D^2 ∧
    en n b z ≤ (Ex n [b] z).length*D^2 := by
  have p : (0:ℝ) < (Ex n [b] z).length := by exact_mod_cast Ex_pos _ _ _
  have q : (0:ℝ) < (Ex n [b] (Lc.g b z)).length := by exact_mod_cast Ex_pos _ _ _
  have s : (be (Ex n [b] z)-be (Ex n [b] (Lc.g b z)))^2 ≤ D^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold en
  constructor
  · refine mul_le_mul ?_ s (sq_nonneg _) (by positivity)
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (((Ex n [b] z).length:ℝ)-(Ex n [b] (Lc.g b z)).length)]
  · refine mul_le_mul ?_ s (sq_nonneg _) p.le
    rw [div_le_iff₀ (by linarith)]; nlinarith

/-- A split 22. -/
lemma step_two (k n : ℕ) (z : Ray) : vt k (n+1) true (co true z) ≤
    vt k n true z+vt k n true (Lc.g true z)+1/4*(ex (n+1) (co true z)).length*η n^2 := by
  have e : |be (Ex n [true] z)-be (Ex n [true] (Lc.g true z))| ≤ η n := by
    rw [abs_sub_comm]; exact psi_g2 n z
  have := (en_le n true z _ e).1
  have := vt_split_le k n true z
  rw [ex_t,List.length_append]; push_cast; linarith

/-- The sibling of a waiting letter. -/
lemma sibling (h1 : (k+3)/4 ≤ a) (u : Ray) (m : ℕ) (ih : ∀ n < a+2+m, Bd k n) :
    vt k (a+1+m) true (ct m (co false (Lc.g true u)))+4*∑ i ∈ range m, nw a u i*η (a+1+i)^2 ≤
      Mw a u m*(Wt k (a+1+m)+Zt k (a+1+m)) := by
  induction m with
  | zero =>
    rw [range_zero,sum_empty,mul_zero,add_zero]; exact ih (a+1) (by omega) _
  | succ m im =>
    have s := im fun n hn => ih n (by omega)
    have t := step_two k (a+1+m) (ct m (co false (Lc.g true u)))
    have r := ih (a+1+m) (by omega) (Lc.g true (ct m (co false (Lc.g true u))))
    rw [← ct_succ] at t
    have w := Wt_succ (k := k) (n := a+1+m) (by omega)
    have z := Zt_mono (Nat.le_succ (a+1+m)) k
    have e := Mw_succ a u m
    have m0 := Mw_pos a u m
    have n0 := nw_pos a u m
    have h0 := sq_nonneg (η (a+1+m))
    change _ ≤ _+_+1/4*Mw a u (m+1)*_ at t
    change _ ≤ nw a u m*_ at r
    rw [sum_range_succ,show a+1+(m+1) = a+1+m+1 from rfl,w]
    have : 0 ≤ Mw a u (m+1) := (Mw_pos _ _ _).le
    have := mul_le_mul_of_nonneg_left z this
    have : nw a u m*η (a+1+m)^2 ≤ Mw a u (m+1)*η (a+1+m)^2 := mul_le_mul_of_nonneg_right (by linarith) h0
    have : 0 ≤ Mw a u (m+1)*η (a+1+m)^2 := by positivity
    rw [e] at *
    nlinarith

lemma vt_cf (k n l : ℕ) (b : Bool) (z : Ray) : vt k (n+1+l) false (cf l (co b z)) = vt k n b z := by
  induction l with
  | zero => exact vt_wait k n b z
  | succ l ih => rw [cf_succ]; exact (vt_wait _ _ _ _).trans ih

/-- An episode. -/
lemma episode (h1 : (k+3)/4 ≤ a) (u : Ray) (m : ℕ) (ih : ∀ n < a+2+m, Bd k n) :
    vt k (a+2+m+1) true (co false (cf (m+1) (co true u))) ≤
      (ex (a+2+m+1) (co false (cf (m+1) (co true u)))).length*(Wt k (a+2+m+1)+Zt k (a+2+m+1)) := by
  have gg : Lc.g false (cf (m+1) (co true u)) = co true (ct m (co false (Lc.g true u))) := by
    rw [g_cf,g1t,ct_succ]
  have w1 : Ex (a+2+m) [false] (cf (m+1) (co true u)) = ex a u := by
    rw [show a+2+m = a+1+(m+1) by omega,wait_ex]; rfl
  have w2 : Ex (a+2+m) [false] (Lc.g false (cf (m+1) (co true u))) = Rw a u m := by
    rw [gg,show a+2+m = a+1+m+1 by omega]; rfl
  have t := vt_split_le k (a+2+m) false (cf (m+1) (co true u))
  have v1 : vt k (a+2+m) false (cf (m+1) (co true u)) = vt k a true u := by
    rw [show a+2+m = a+1+(m+1) by omega,vt_cf]
  have v2 : vt k (a+2+m) false (Lc.g false (cf (m+1) (co true u))) =
      vt k (a+1+m) true (ct m (co false (Lc.g true u))) := by
    rw [gg,show a+2+m = a+1+m+1 by omega,vt_wait]
  have e := (en_le (a+2+m) false (cf (m+1) (co true u)) (Dw a u m)
    (by rw [w1,w2,abs_sub_comm]; exact le_rfl)).2
  rw [v1,v2] at t
  rw [w1] at e
  change _ ≤ Lw a u*_ at e
  have f := three_four a u m
  have s := sibling h1 u m ih
  have r := ih a (by omega) u
  change _ ≤ Lw a u*_ at r
  rw [ex_f,w1,w2,List.length_append]; push_cast
  change _ ≤ (Lw a u+Mw a u m)*_
  have w0 := Lw_pos a u
  have m0 := Mw_pos a u m
  have ad := Wt_add h1 (show a ≤ a+2+m by omega)
  have x1 := Wt_mono (show a+2+m ≤ a+2+m+1 by omega) k
  have x2 := Wt_mono (show a+1+m ≤ a+2+m+1 by omega) k
  have x3 := Zt_mono (show a ≤ a+2+m+1 by omega) k
  have x4 := Zt_mono (show a+1+m ≤ a+2+m+1 by omega) k
  have := mul_le_mul_of_nonneg_left (add_le_add x1 x3) w0.le
  have := mul_le_mul_of_nonneg_left (add_le_add x2 x4) m0.le
  have : Lw a u*(Wt k (a+2+m)) = Lw a u*Wt k a+14*Lw a u*se a (a+2+m) := by rw [← ad]; ring
  linarith

/-- **Section 3.2**: a small waiting child. -/
lemma small (h4 : 4 ≤ j) {w S : ℝ} (w0 : w ≤ 2^a) (ha : 4*a ≤ j) (hS : (4/3:ℝ)^(j-4) ≤ S) : 4*w ≤ 13*(0.892:ℝ)^j*S := by
  have : (2:ℝ)^a ≤ (1.18933:ℝ)^j := by
    calc (2:ℝ)^a ≤ ((1.18933:ℝ)^4)^a := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (1.18933:ℝ)^(4*a) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ha
  have e : (0.892:ℝ)^j*(4/3)^(j-4) = (0.892*(4/3):ℝ)^j*(3/4)^4 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h4
    rw [Nat.add_sub_cancel_left,mul_pow,pow_add (4/3:ℝ)]; ring
  have t : (1.18933:ℝ)^j ≤ (0.892*(4/3):ℝ)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have := mul_le_mul_of_nonneg_left hS (show (0:ℝ) ≤ 13*0.892^j by positivity)
  rw [mul_assoc,e] at this
  have : (0:ℝ) < (0.892*(4/3):ℝ)^j := by positivity
  linarith

lemma small_step (h8 : 8 ≤ k) (hj : k ≤ j) (x : Ray) (x0 : x 0 = false) (ih : ∀ n < j+1, Bd k n)
    (hw : vt k j false x ≤ (Ex j [false] x).length*(Wt k j+Zt k j))
    (w0 : ((Ex j [false] x).length:ℝ) ≤ 2^a) (ha : 4*a ≤ j) :
    vt k (j+1) true (co false x) ≤ (ex (j+1) (co false x)).length*(Wt k (j+1)+Zt k (j+1)) := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, Lc.g false x = co true v := by
    rcases split x with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · exact ⟨_,g1f u⟩
    · exact absurd x0 (by simp [co])
  have t := vt_split_le k (i+1) false x
  have e := (en_le (i+1) false x 2 (by
    have := abs_sub (be (Ex (i+1) [false] x)) (be (Ex (i+1) [false] (Lc.g false x)))
    linarith [be_abs (Ex (i+1) [false] x),be_abs (Ex (i+1) [false] (Lc.g false x))])).2
  have r := ih i (by omega) v
  have l := ex_ge v (show 3 ≤ i by omega)
  have w2 : Ex (i+1) [false] (Lc.g false x) = ex i v := by rw [hv]; rfl
  rw [hv,vt_wait] at t
  rw [ex_f,w2,List.length_append]; push_cast
  have s := small (j := i+1) (by omega) w0 ha (S := (ex i v).length)
    (by rw [show i+1-4 = i-3 by omega]; exact l)
  have z : Zt k (i+1+1) = Zt k (i+1)+13*(0.892:ℝ)^(i+1) := sum_Ico_succ_top hj _
  have x1 := Wt_mono (show i+1 ≤ i+1+1 by omega) k
  have x2 := Wt_mono (show i ≤ i+1+1 by omega) k
  have x3 := Zt_mono (show i ≤ i+1 by omega) k
  have p := ex_pos i v
  have q : (0:ℝ) ≤ (Ex (i+1) [false] x).length := Nat.cast_nonneg _
  have c : (0:ℝ) ≤ 13*0.892^(i+1) := by positivity
  rw [z]
  have := mul_le_mul_of_nonneg_left x1 q
  have := mul_le_mul_of_nonneg_left (add_le_add x2 x3) p.le
  have := mul_nonneg q c
  linarith

/-- The energy bound for every height. -/
theorem bound (h8 : 8 ≤ k) (n : ℕ) : Bd k n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y
    by_cases hn : n ≤ k
    · have : vt k n true y = 0 := by
        rcases hn.lt_or_eq with h | rfl
        · exact vt_lt h _ _
        · exact vt_self _ _ _
      rw [this]
      exact mul_nonneg (ex_pos n y).le (add_nonneg (Wt_nonneg _ _) (Zt_nonneg _ _))
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
    rcases split y with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · -- the children 11
      wlog x0 : x 0 = false generalizing x
      · obtain ⟨z,hz⟩ : ∃ z, op (co false x) = co false z := ⟨_,by unfold op; rw [g2f,C_co]; rfl⟩
        have z0 : z 0 = false := by
          have := congrFun hz 1
          unfold op at this
          rw [g2f,C_co] at this
          rcases split x with ⟨u,rfl⟩ | ⟨u,rfl⟩
          · exact absurd rfl x0
          · rw [g1t,g1f,C_co] at this; exact this.symm
        have := this z z0
        rw [← hz,vt_op] at this
        have l : (ex (j+1) (op (co false x))).length = (ex (j+1) (co false x)).length := by
          unfold op; rw [ex_rev,List.length_reverse]
        rwa [l] at this
      rcases run_split x j with ⟨l,hl,u,rfl⟩ | ⟨z,hz⟩
      · obtain ⟨m,rfl⟩ : ∃ m, l = m+1 := by
          cases l with
          | zero => exact absurd x0 (by simp [cf,co])
          | succ m => exact ⟨m,rfl⟩
        obtain ⟨a,rfl⟩ : ∃ a, j = a+2+m := ⟨j-2-m,by omega⟩
        by_cases ha : (k+3)/4 ≤ a
        · exact episode ha u m fun n hn => ih n (by omega)
        · have w1 : Ex (a+2+m) [false] (cf (m+1) (co true u)) = ex a u := by
            rw [show a+2+m = a+1+(m+1) by omega,wait_ex]; rfl
          refine small_step (a := a) h8 (by omega) _ x0 ih ?_ (by rw [w1]; exact_mod_cast ex_le a u) (by omega)
          rw [w1]
          have v1 : vt k (a+2+m) false (cf (m+1) (co true u)) = vt k a true u := by
            rw [show a+2+m = a+1+(m+1) by omega,vt_cf]
          rw [v1]
          exact (ih a (by omega) u).trans (mul_le_mul_of_nonneg_left
            (add_le_add (Wt_mono (by omega) k) (Zt_mono (by omega) k)) (ex_pos a u).le)
      · have w1 : Ex j [false] x = [false] := by
          rw [Ex_congr j _ hz]; have := wait_ex j 0 z; rw [Nat.zero_add] at this; exact this
        refine small_step (a := 0) h8 (by omega) _ x0 ih ?_ (by rw [w1]; simp) (by omega)
        have v : vt k j false x = 0 := by
          obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
          rw [vt_add]; exact vs_one (by rw [ms_length,w1]; rfl)
        rw [v]
        exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Wt_nonneg _ _) (Zt_nonneg _ _))
    · -- the children 22
      have t := step_two k j x
      have r1 := ih j (by omega) x
      have r2 := ih j (by omega) (Lc.g true x)
      have w := Wt_succ (k := k) (n := j) (by omega)
      have z := Zt_mono (Nat.le_succ j) k
      have h0 := sq_nonneg (η j)
      have p := ex_pos j x
      have q := ex_pos j (Lc.g true x)
      rw [ex_t,List.length_append] at t ⊢; push_cast at t ⊢
      rw [w]
      have := mul_le_mul_of_nonneg_left z (add_pos p q).le
      have := mul_nonneg (add_pos p q).le h0
      linarith

lemma Zt_le (k n : ℕ) : Zt k n ≤ 121*(0.892:ℝ)^k := by
  rcases le_total k n with h | h
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    have key : ∀ i, Zt k (k+i) = 13*(0.892:ℝ)^k*((1-0.892^i)/(1-0.892)) := by
      intro i
      induction i with
      | zero => simp [Zt]
      | succ i ih =>
        have : Zt k (k+(i+1)) = Zt k (k+i)+13*(0.892:ℝ)^(k+i) := sum_Ico_succ_top (Nat.le_add_right k i) _
        rw [this,ih,pow_succ,pow_add]; ring
    rw [key]
    have a : (0:ℝ) < 0.892^k := by positivity
    have b : (0:ℝ) < 0.892^i := by positivity
    have : (1-0.892^i)/(1-0.892) ≤ (9.26:ℝ) := by rw [div_le_iff₀ (by norm_num)]; linarith
    nlinarith
  · have : Zt k n = 0 := by unfold Zt; rw [Ico_eq_empty (by omega),sum_empty]
    rw [this]; positivity

/-- The mean of |M_H−M_k|² over the sites of the 2-tile with column y. -/
noncomputable def mq (k H : ℕ) (y : Ray) : ℝ :=
  ((ms k (H-k) [true] y).map fun x => (x-psi H y)^2).sum/(ex H y).length

/-- **Theorem 1**, with the constant 14 and with the heights below H only. -/
theorem one_fin {H : ℕ} (h8 : 8 ≤ k) (hH : k ≤ H) (y : Ray) :
    mq k H y ≤ 121*(0.892:ℝ)^k+14*∑ h ∈ Ico ((k+3)/4) H, η h^2 := by
  have p := ex_pos H y
  rw [mq,vt_sites hH,div_le_iff₀ p]
  have := bound h8 H y
  have z := Zt_le k H
  have := mul_le_mul_of_nonneg_left z p.le
  change _ ≤ (_+Wt k H)*_
  linarith

/-- (S). -/
def SS : Prop := Summable fun m => ee m^2

/-- Δ_k. -/
noncomputable def De (k : ℕ) : ℝ := 121*(0.892:ℝ)^k+19*∑' m, ee (m+((k+3)/4-1))^2

lemma eta_shift {H : ℕ} (h8 : 8 ≤ k) : ∑ h ∈ Ico ((k+3)/4) H, η h^2 = ∑ m ∈ Ico ((k+3)/4-1) (H-1), ee m^2 := by
  rcases Nat.eq_zero_or_pos H with rfl | h
  · simp
  obtain ⟨H,rfl⟩ : ∃ i, H = i+1 := ⟨H-1,by omega⟩
  obtain ⟨b,e⟩ : ∃ b, (k+3)/4 = b+1 := ⟨(k+3)/4-1,by omega⟩
  rw [e,Nat.add_sub_cancel,Nat.add_sub_cancel,← sum_Ico_add' (fun h => η h^2) b H 1]
  exact sum_congr rfl fun m _ => by rw [eta_ee]

/-- **Theorem 1**, with the note's constant and a finite sum. It needs no hypothesis. -/
theorem theorem_one {H : ℕ} (h8 : 8 ≤ k) (hH : k ≤ H) (y : Ray) :
    mq k H y ≤ 121*(0.892:ℝ)^k+19*∑ m ∈ Ico ((k+3)/4-1) (H-1), ee m^2 := by
  have := one_fin h8 hH y
  rw [eta_shift h8] at this
  have : 0 ≤ ∑ m ∈ Ico ((k+3)/4-1) (H-1), ee m^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **Theorem 1** as printed: Δ_k has the whole tail. Without (S) the tail is infinite. -/
theorem theorem_one' (hS : SS) {H : ℕ} (h8 : 8 ≤ k) (hH : k ≤ H) (y : Ray) : mq k H y ≤ De k := by
  refine (theorem_one h8 hH y).trans ?_
  have := Summable.sum_le_tsum (range (H-1-((k+3)/4-1))) (fun m _ => sq_nonneg (ee (m+((k+3)/4-1))))
    ((summable_nat_add_iff ((k+3)/4-1)).2 hS)
  rw [sum_Ico_eq_sum_range]
  simp only [add_comm ((k+3)/4-1)]
  unfold De; linarith

lemma De_nonneg (k : ℕ) : 0 ≤ De k :=
  add_nonneg (by positivity) (mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _))

open Filter Topology in
/-- Under (S), Δ_k → 0. Without (S) this holds in Lean by the convention for divergent sums. -/
theorem De_lim : Tendsto De atTop (𝓝 0) := by
  have a : Tendsto (fun k : ℕ => 121*(0.892:ℝ)^k) atTop (𝓝 (121*0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  have c : Tendsto (fun k : ℕ => (k+3)/4-1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨4*b+4,fun k hk => by omega⟩
  have b := ((tendsto_sum_nat_add fun m => ee m^2).comp c).const_mul 19
  have := a.add b
  rw [mul_zero,mul_zero,add_zero] at this
  exact this

/-- **Proposition 1**, first case. -/
theorem prop_one_a {α A : ℝ} (hα : 1/2 < α) (h : ∀ᶠ m : ℕ in Filter.atTop, ee m ≤ A*(m:ℝ)^(-α)) : SS := by
  have s : Summable fun m : ℕ => A^2*(m:ℝ)^(-(2*α)) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat s ?_
  filter_upwards [h] with m hm
  have := pow_le_pow_left₀ (ee_nonneg m) hm 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine this.trans_eq ?_
  rw [mul_pow,← Real.rpow_natCast ((m:ℝ)^(-α)) 2,← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 2; push_cast; ring

/-- R_m: the largest quotient L_n(x)/L_n(Cx) for n ≤ m. -/
noncomputable def RR (m : ℕ) : ℝ := ⨆ q : Fin (m+1) × Ray, ((ex q.1 q.2).length:ℝ)/(ex q.1 (C q.2)).length

/-- The condition (H) of version 1. -/
def CondH : Prop := Summable fun i : ℕ =>
  min ((∑ m ∈ Ico (2^i) (2^(i+1)), ee m)^2) (∑ m ∈ Ico (2^i) (2^(i+1)), (1+Real.log (RR m))*ee m^2)

lemma RR_one (m : ℕ) : 1 ≤ RR m := by
  have b : BddAbove (Set.range fun q : Fin (m+1) × Ray =>
      ((ex q.1 q.2).length:ℝ)/(ex q.1 (C q.2)).length) := by
    refine ⟨2^m,?_⟩
    rintro _ ⟨q,rfl⟩
    have p := ex_pos q.1 (C q.2)
    have p1 : (1:ℝ) ≤ (ex q.1 (C q.2)).length := by exact_mod_cast p
    have a : ((ex q.1 q.2).length:ℝ) ≤ 2^(q.1:ℕ) := by exact_mod_cast ex_le q.1 q.2
    have c : (2:ℝ)^(q.1:ℕ) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
    change _/_ ≤ _
    rw [div_le_iff₀ p]
    nlinarith [show (0:ℝ) < 2^m by positivity]
  refine le_trans ?_ (le_ciSup b (0,fun _ => true))
  change (1:ℝ) ≤ ((1:ℕ):ℝ)/((1:ℕ):ℝ)
  norm_num

/-- **Proposition 1**, second case. -/
theorem prop_one_b (h : CondH) : SS := by
  have key : ∀ n : ℕ, ∑ m ∈ range (2^n), ee m^2 ≤ ee 0^2+∑ i ∈ range n,
      min ((∑ m ∈ Ico (2^i) (2^(i+1)), ee m)^2)
        (∑ m ∈ Ico (2^i) (2^(i+1)), (1+Real.log (RR m))*ee m^2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right two_pos (Nat.le_succ n))]
      have : ∑ m ∈ Ico (2^n) (2^(n+1)), ee m^2 ≤ min ((∑ m ∈ Ico (2^n) (2^(n+1)), ee m)^2)
          (∑ m ∈ Ico (2^n) (2^(n+1)), (1+Real.log (RR m))*ee m^2) := by
        refine le_min (sum_sq_le_sq_sum_of_nonneg fun m _ => ee_nonneg m) (sum_le_sum fun m _ => ?_)
        have := Real.log_nonneg (RR_one m)
        nlinarith [sq_nonneg (ee m)]
      linarith
  refine summable_of_sum_range_le (c := ee 0^2+∑' i : ℕ, min ((∑ m ∈ Ico (2^i) (2^(i+1)), ee m)^2)
    (∑ m ∈ Ico (2^i) (2^(i+1)), (1+Real.log (RR m))*ee m^2)) (fun _ => sq_nonneg _) fun n => ?_
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 Nat.lt_two_pow_self.le)
    fun _ _ _ => sq_nonneg _).trans ((key n).trans (add_le_add_right (h.sum_le_tsum _ fun i _ => ?_) _))
  refine le_min (sq_nonneg _) (sum_nonneg fun m _ => ?_)
  have := Real.log_nonneg (RR_one m)
  positivity

end Kol.Om
