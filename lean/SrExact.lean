import SrWord
import KolakoskiCore.Kseq

/-! short-returns, Propositions 10 and 11: the exact rule over two levels, and the power of 2
against the length. The letters are 1 (`false`) and 2 (`true`). -/
namespace Kol.Sr
open Finset Kol.Od

/-- `d(w)`, the alternating sum of the letters. -/
def da : List Bool → ℤ
  | [] => 0
  | x :: w => val x-da w
/-- `g(w)`: the letters 1, each with the sign (-1)^(number of letters 2 before it). -/
def ga : List Bool → ℤ
  | [] => 0
  | true :: w => -ga w
  | false :: w => 1+ga w
/-- The sign of a letter: +1 for 2 and -1 for 1. -/
def sg (c : Bool) : ℤ := if c then 1 else -1

lemma sg_flip (c : Bool) : sg (!c) = -sg c := by cases c <;> rfl
lemma val_sg (c : Bool) : 2*(val c : ℤ) = 3+sg c := by cases c <;> rfl

lemma da_get (w : List Bool) : da w = ∑ i : Fin w.length, (-1)^(i:ℕ)*(val w[i] : ℤ) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [da,ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp [pow_succ,sub_eq_add_neg]

lemma ga_get (w : List Bool) : ga w =
    ∑ i : Fin w.length, if w[i] = false then (-1)^((w.take i).count true) else 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> rw [ga,ih] <;> simp only [List.length_cons] <;> rw [Fin.sum_univ_succ] <;>
      simp [pow_succ,← sum_neg_distrib,apply_ite Neg.neg]

/-- The first formula of Proposition 10. -/
lemma two_S (c : Bool) (w : List Bool) : 2*(S val (X val c w) : ℤ) = 3*S val w+sg c*da w := by
  induction w generalizing c with
  | nil => simp [da]
  | cons x w ih =>
    simp only [X_cons,S_append,S_rep,S_cons,da]; push_cast
    linear_combination ih (!c)+(val x : ℤ)*val_sg c+da w*sg_flip c

lemma two_da (c : Bool) (w : List Bool) :
    2*da (X val c w) = sg c*ga w+3*(S val w % 2 : ℕ) := by
  induction w generalizing c with
  | nil => simp [da,ga]
  | cons x w ih =>
    have h := ih (!c)
    rw [sg_flip] at h
    have v1 := val_sg c
    have m := Nat.mod_two_eq_zero_or_one (S val w)
    cases x
    · have e : S val (false :: w) % 2 = 1-S val w % 2 := by
        rw [S_cons,show val false = 1 from rfl]; omega
      rw [X_cons,ga,e]
      have : da (List.replicate (val false) c ++ X val (!c) w) = val c-da (X val (!c) w) := rfl
      rw [this]; rcases m with m | m <;> rw [m] at h ⊢ <;> push_cast at h ⊢ <;> linear_combination v1-h
    · have e : S val (true :: w) % 2 = S val w % 2 := by
        rw [S_cons,show val true = 2 from rfl]; omega
      rw [X_cons,ga,e]
      have : da (List.replicate (val true) c ++ X val (!c) w) =
        val c-(val c-da (X val (!c) w)) := rfl
      rw [this]; linear_combination h

/-- The exponent of 2 in the integer z is exactly n. -/
def Ex (n : ℕ) (z : ℤ) : Prop := (2:ℤ)^n ∣ z ∧ ¬(2:ℤ)^(n+1) ∣ z

lemma Ex_two {n : ℕ} {z : ℤ} : Ex (n+1) (2*z) ↔ Ex n z := by
  unfold Ex
  rw [pow_succ' _ (n+1),pow_succ' _ n,mul_dvd_mul_iff_left two_ne_zero,← pow_succ' _ n,
    mul_dvd_mul_iff_left two_ne_zero]

/-- When the second case of `two_exp` occurs. -/
lemma split_exp {a b k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hk : multiplicity 2 (a+b)+1 = k) :
    ((multiplicity 2 a+1 = k ∧ k ≤ multiplicity 2 b) ∨
      (multiplicity 2 b+1 = k ∧ k ≤ multiplicity 2 a)) ↔ Ex (k-1) ((a:ℤ)-b) := by
  have dv : ∀ {x : ℕ}, x ≠ 0 → ∀ n, (2:ℤ)^n ∣ x ↔ n ≤ multiplicity 2 x := fun hx n => by
    rw [← multiplicity_dvd_iff_le hx]; exact_mod_cast Int.natCast_dvd_natCast
  have hs : a+b ≠ 0 := by omega
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  rw [Nat.add_sub_cancel]
  constructor
  · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    · have b1 := (dv hb (n+1)).2 h2
      refine ⟨dvd_sub ((dv ha n).2 (by omega)) ((pow_dvd_pow 2 n.le_succ).trans b1),fun q => ?_⟩
      have := (dv ha (n+1)).1 ((dvd_sub_left b1).1 q); omega
    · have a1 := (dv ha (n+1)).2 h2
      refine ⟨dvd_sub ((pow_dvd_pow 2 n.le_succ).trans a1) ((dv hb n).2 (by omega)),fun q => ?_⟩
      have := (dv hb (n+1)).1 ((dvd_sub_right a1).1 q); omega
  · rintro ⟨h1,h2⟩
    refine (two_exp ha hb hk).resolve_left fun ⟨e,l⟩ => ?_
    have s1 := (dv hs n).2 (by omega)
    have s2 : ¬(2:ℤ)^(n+1) ∣ (a+b : ℕ) := fun q => by have := (dv hs _).1 q; omega
    obtain ⟨x,hx⟩ := h1
    obtain ⟨y,hy⟩ := s1
    push_cast at hy s2
    have ox : ¬2 ∣ x := fun ⟨t,ht⟩ => h2 ⟨t,by rw [hx,ht,pow_succ]; ring⟩
    have oy : ¬2 ∣ y := fun ⟨t,ht⟩ => s2 ⟨t,by rw [hy,ht,pow_succ]; ring⟩
    obtain ⟨t,ht⟩ : 2 ∣ x+y := by omega
    have : (2:ℤ)^n ∣ a := ⟨t,by
      have : 2*(a:ℤ) = 2*(2^n*t) := by linear_combination hx+hy+2^n*ht
      exact mul_left_cancel₀ two_ne_zero this⟩
    have := (dv ha n).1 this
    omega

lemma val_pos' : ∀ c, 0 < val c := by decide
lemma val_odd : Odd (val false+val true) := by decide

/-- **Proposition 10**, the first formula, with m = p+1 and w = `W_{m-1}`. -/
theorem prop_ten_one (V s : List Bool) {p : ℕ} (h : p+1 < s.length) :
    2*(Ln val V s (p+2) : ℤ) = 3*Ln val V s (p+1)+sg s[p]*da (Wd val V s p) := by
  rw [Ln_succ V s h,Wd_succ V s (by omega),Ln_succ V s (by omega)]; exact two_S _ _

lemma four_S (c c' : Bool) (w : List Bool) (e : 2 ∣ S val w) :
    4*(S val (X val c' (X val c w)) : ℤ) = 9*S val w+sg c*(3*da w+sg c'*ga w) := by
  have a := two_S c' (X val c w)
  have b := two_S c w
  have g := two_da c w
  rw [Nat.dvd_iff_mod_eq_zero.1 e] at g
  push_cast at g
  linear_combination 2*a+3*b+sg c'*g

/-- **Proposition 10**, the second formula: `L_m` is even. -/
theorem prop_ten_two (V s : List Bool) {p : ℕ} (h : p+2 < s.length)
    (e : 2 ∣ Ln val V s (p+1)) : 4*(Ln val V s (p+3) : ℤ) =
      9*Ln val V s (p+1)+sg s[p]*(3*da (Wd val V s p)+sg s[p+1]*ga (Wd val V s p)) := by
  rw [Ln_succ V s (by omega)] at e
  rw [Ln_succ V s h,Wd_succ V s (by omega : p+1 < _),Wd_succ V s (by omega : p < _),
    Ln_succ V s (by omega)]
  exact four_S _ _ _ e

/-- **Proposition 10(a)**: for given `s_{m+1}`, the second case of Lemma 8 occurs if and only if
3d(w)+σ g(w) has the exponent k = v_m. Here x, y are the two values of `v_{m+2}`. -/
theorem prop_ten_a {V s s' : List Bool} (hV : V ≠ []) {p : ℕ} (h1 : p+2 < s.length)
    (h2 : s' = s.set p (!s[p])) (e : 2 ∣ Ln val V s (p+1)) :
    let k := multiplicity 2 (Ln val V s (p+1))
    let x := multiplicity 2 (Ln val V s (p+3))
    let y := multiplicity 2 (Ln val V s' (p+3))
    ((x+1 = k ∧ k ≤ y) ∨ (y+1 = k ∧ k ≤ x)) ↔
      Ex k (3*da (Wd val V s p)+sg s[p+1]*ga (Wd val V s p)) := by
  intro k x y
  have l := lemma_eight (v := val) (V := V) h1 h2 e
  have z := half_exp val_odd (Ln_ne val_pos' hV _ _) e l.2
  have k1 : k = k-1+1 := by have : _+1 = k := z; omega
  rw [split_exp (Ln_ne val_pos' hV _ _) (Ln_ne val_pos' hV _ _) z]
  have l' : s'.length = s.length := by rw [h2,List.length_set]
  have a := prop_ten_two V s h1 e
  have b := prop_ten_two V s' (by omega) (l.1 ▸ e)
  have w := (flip_lengths (v := val) (V := V) (by omega) h2).2
  have x1 : s'[p]'(by omega) = !s[p] := by simp [h2]
  have x2 : s'[p+1]'(by omega) = s[p+1] := by simp [h2]
  rw [w,x1,x2,sg_flip,← l.1] at b
  set E := 3*da (Wd val V s p)+sg s[p+1]*ga (Wd val V s p) with hE
  have f : 2*((Ln val V s (p+3) : ℤ)-Ln val V s' (p+3)) = sg s[p]*E := by
    have : 2*(2*((Ln val V s (p+3) : ℤ)-Ln val V s' (p+3))) = 2*(sg s[p]*E) := by
      linear_combination a-b
    exact mul_left_cancel₀ two_ne_zero this
  change Ex (k-1) _ ↔ Ex k E
  rw [k1,Nat.add_sub_cancel,← Ex_two (n := k-1),f]
  unfold Ex sg
  split_ifs <;> simp

/-- **Proposition 10(b)**: `v_{m+1} > v_m` for one of the two values of `s_m` if and only if d(w)
has the exponent k = v_m; then the exponent is k for the other value. -/
theorem prop_ten_b {V s s' : List Bool} (hV : V ≠ []) {p : ℕ} (h1 : p+1 < s.length)
    (h2 : s' = s.set p (!s[p])) :
    let k := multiplicity 2 (Ln val V s (p+1))
    let x := multiplicity 2 (Ln val V s (p+2))
    let y := multiplicity 2 (Ln val V s' (p+2))
    ((k < x ∨ k < y) ↔ Ex k (da (Wd val V s p))) ∧
    (Ex k (da (Wd val V s p)) → (x = k ∧ k+1 ≤ y) ∨ (y = k ∧ k+1 ≤ x)) := by
  intro k x y
  have l' : s'.length = s.length := by rw [h2,List.length_set]
  have a := prop_ten_one V s h1
  have b := prop_ten_one V s' (p := p) (by omega)
  have w := flip_lengths (v := val) (V := V) h1 h2
  have x1 : s'[p]'(by omega) = !s[p] := by simp [h2]
  rw [w.1,w.2,x1,sg_flip] at b
  have L0 := Ln_ne val_pos' hV s (p+1)
  have sum : Ln val V s (p+2)+Ln val V s' (p+2) = 3*Ln val V s (p+1) := by zify; linarith
  have z : multiplicity 2 (Ln val V s (p+2)+Ln val V s' (p+2))+1 = k+1 := by
    rw [sum,Nat.multiplicity_mul three_ne_zero L0,multiplicity_eq_zero_of_not_dvd (by decide),
      zero_add]
  have t := two_exp (Ln_ne val_pos' hV s (p+2)) (Ln_ne val_pos' hV s' (p+2)) z
  have u := split_exp (Ln_ne val_pos' hV s (p+2)) (Ln_ne val_pos' hV s' (p+2)) z
  have f : ((Ln val V s (p+2) : ℤ)-Ln val V s' (p+2)) = sg s[p]*da (Wd val V s p) := by
    linarith
  rw [f,Nat.add_sub_cancel] at u
  have u' : Ex k (sg s[p]*da (Wd val V s p)) ↔ Ex k (da (Wd val V s p)) := by
    unfold Ex sg; split_ifs <;> simp
  rw [u'] at u
  change (x = y ∧ x+2 ≤ k+1) ∨ (x+1 = k+1 ∧ k+1 ≤ y) ∨ (y+1 = k+1 ∧ k+1 ≤ x) at t
  change ((x+1 = k+1 ∧ k+1 ≤ y) ∨ (y+1 = k+1 ∧ k+1 ≤ x)) ↔ _ at u
  rw [← u]
  constructor
  · constructor <;> intro h <;> omega
  · intro h; omega

/-! ### Proposition 11 -/

/-- Level j is sharp. -/
def Sharp (β C : ℝ) (V s : List Bool) (j : ℕ) : Prop :=
  β*Ln val V s j+C < 2^multiplicity 2 (Ln val V s j)

lemma len_mono (V s : List Bool) {j : ℕ} (h : j < s.length) : Ln val V s j ≤ Ln val V s (j+1) := by
  rw [Ln_succ V s h]; unfold Ln
  generalize Wd val V s j = w
  induction w with
  | nil => rfl
  | cons x w ih => rw [S_cons,List.length_cons]; have := val_pos' x; omega

/-- Two consecutive sharp levels, if the imbalance of `W_j` is at most `β L_j+C`. -/
lemma sharp_step {β C : ℝ} (hβ : 0 ≤ β) {V s : List Bool} (hV : V ≠ []) {j : ℕ} (h : j < s.length)
    (hD : |2*(Ln val V s (j+1) : ℝ)-3*Ln val V s j| ≤ β*Ln val V s j+C)
    (h1 : Sharp β C V s j) (h2 : Sharp β C V s (j+1)) :
    2*Ln val V s (j+1) = 3*Ln val V s j := by
  unfold Sharp at h1 h2
  have m : (Ln val V s j : ℝ) ≤ Ln val V s (j+1) := by exact_mod_cast len_mono V s h
  have m' := mul_le_mul_of_nonneg_left m hβ
  set x := multiplicity 2 (Ln val V s j) with hx
  set y := multiplicity 2 (Ln val V s (j+1)) with hy
  have d1 : 2^min x y ∣ Ln val V s j := (pow_dvd_pow 2 (min_le_left x y)).trans
    ((multiplicity_dvd_iff_le (Ln_ne val_pos' hV s j)).2 le_rfl)
  have d2 : 2^min x y ∣ Ln val V s (j+1) := (pow_dvd_pow 2 (min_le_right x y)).trans
    ((multiplicity_dvd_iff_le (Ln_ne val_pos' hV s (j+1))).2 le_rfl)
  have d3 : (2:ℤ)^min x y ∣ 2*Ln val V s (j+1)-3*Ln val V s j := by
    refine dvd_sub (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left ?_ _)
    · exact_mod_cast d2
    · exact_mod_cast d1
  have b : β*Ln val V s j+C < 2^min x y := by
    rcases min_choice x y with e | e <;> rw [e] <;> linarith
  have z : 2*(Ln val V s (j+1) : ℤ)-3*Ln val V s j = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd d3 ?_
    have := hD.trans_lt b
    exact_mod_cast this
  omega

/-- **Proposition 11** with the bound for the imbalances as a hypothesis on the rows used. -/
theorem prop_eleven {β C : ℝ} (hβ : 1.5/10^4 ≤ β) (hC : 0 ≤ C) {V s : List Bool} (hV : V ≠ [])
    (hD : ∀ j < s.length, |2*(Ln val V s (j+1) : ℝ)-3*Ln val V s j| ≤ β*Ln val V s j+C) :
    (∀ j < s.length, Sharp β C V s j → Sharp β C V s (j+1) →
      2*Ln val V s (j+1) = 3*Ln val V s j) ∧
    ∀ j, j+9 ≤ s.length → ¬∀ i ≤ 9, Sharp β C V s (j+i) := by
  have b0 : 0 ≤ β := le_trans (by norm_num) hβ
  have one := fun j (h : j < s.length) => sharp_step b0 hV h (hD j h)
  refine ⟨one,fun j hj h => ?_⟩
  have grow : ∀ t ≤ 9, 2^t*Ln val V s (j+t) = 3^t*Ln val V s j := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have := one (j+t) (by omega) (h t (by omega)) (h (t+1) ht)
      rw [pow_succ,mul_assoc,← add_assoc,this,pow_succ,mul_right_comm,← ih (by omega)]; ring
  have g := grow 9 le_rfl
  have L0 := Ln_ne val_pos' hV s j
  have L9 := Ln_ne val_pos' hV s (j+9)
  have h9 := h 9 le_rfl
  unfold Sharp at h9
  have dv : 2^9*2^multiplicity 2 (Ln val V s (j+9)) ∣ Ln val V s j := by
    have : 2^9*2^multiplicity 2 (Ln val V s (j+9)) ∣ 3^9*Ln val V s j := by
      rw [← g]; exact mul_dvd_mul_left _ ((multiplicity_dvd_iff_le L9).2 le_rfl)
    rw [← pow_add] at this ⊢
    exact (Nat.Coprime.pow _ 9 (by decide)).dvd_of_dvd_mul_left this
  have le := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_dvd (Nat.pos_of_ne_zero L0) dv)
  have g' : (2:ℝ)^9*Ln val V s (j+9) = 3^9*Ln val V s j := by exact_mod_cast g
  push_cast at le
  have p : (0:ℝ) < Ln val V s j := by exact_mod_cast Nat.pos_of_ne_zero L0
  have q := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) (Ln val V s (j+9)))
  norm_num at le g' q
  linarith

/-! ### Two odd letters (Section 9) -/

lemma S_odd {v : Bool → ℕ} (h : ∀ c, Odd (v c)) (w : List Bool) : S v w % 2 = w.length % 2 := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [S_cons,List.length_cons]; have := Nat.odd_iff.1 (h x); omega

/-- Over two odd letters, for instance {1,3}, a word of even length moves no state. -/
theorem odd_letters {v : Bool → ℕ} (h : ∀ c, Odd (v c)) {V : List Bool} (hV : 2 ∣ V.length)
    (n : ℕ) : fixn v n V = 1 := by
  have key : ∀ s m, 2 ∣ Ln v V s m := fun s m => by
    unfold Ln Wd
    generalize s.take m = t
    induction t generalizing V with
    | nil => exact hV
    | cons c t ih => exact ih (by rw [length_X]; have := S_odd h V; omega)
  classical
  rw [fixn_eq]; unfold pr; simp [key]

end Kol.Sr
