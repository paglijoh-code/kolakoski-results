import OmMom

/-! structure/one-mean, Proposition 7.

* `Pr k H y t`: the share of the sites of the 2-tile of height H with the column y at which
  |M_k−M_H| ≥ t.
* `Pr2 k H y t`: the same, where the tile of height k is also required to be a 2-tile. -/
namespace Kol.Om
open List Kol.Lc Kol.Lc.Schr Kol.Lc.Cut Kol.Rm
open Kol.FS (Ex)
variable {k n i j a m H : ℕ} {x y z : Ray} {c : Bool} {ε B δ t s : ℝ}

local notation "η" => Lc.Cut.eta

noncomputable def Pr (k H : ℕ) (y : Ray) (t : ℝ) : ℝ :=
  ((mt k (H-k) [true] y).countP fun p => decide (t ≤ |be p.1-psi H y|) : ℕ)/(ex H y).length
noncomputable def Pr2 (k H : ℕ) (y : Ray) (t : ℝ) : ℝ :=
  ((mt k (H-k) [true] y).countP fun p => decide (t ≤ |be p.1-psi H y|) && p.2 : ℕ)/(ex H y).length
/-- r. -/
noncomputable def rr (ε : ℝ) (k : ℕ) : ℝ := 40*(4:ℝ)^(ε*k)/Tr.N k
/-- G(t). -/
noncomputable def Gt (B : ℝ) (k : ℕ) (t : ℝ) : ℝ := 2*Real.exp (-(k*min (t^2/(6624*B^2)) (t/(8*B))))

/-! ### The three sums -/

lemma sq_sum (hk : 2 ≤ k) (h : k ≤ n) : ∑ j ∈ Finset.Ico k n, 1/(j:ℝ)^2 ≤ 1/((k:ℝ)-1)-1/((n:ℝ)-1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Finset.sum_Ico_succ_top h]
    have n2 : (2:ℝ) ≤ n := by exact_mod_cast hk.trans h
    have : 1/(n:ℝ)^2 ≤ 1/((n:ℝ)-1)-1/(n:ℝ) := by
      rw [div_sub_div _ _ (by linarith) (by linarith),div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    push_cast
    rw [add_sub_cancel_right]; linarith

lemma Eb_le (hk : 8 ≤ k) (B : ℝ) (n : ℕ) : Eb B k n ≤ 414*B^2/k := by
  have k8 : (8:ℝ) ≤ k := by exact_mod_cast hk
  have e : Eb B k n = 18*Real.exp 3*B^2*∑ j ∈ Finset.Ico k n, 1/(j:ℝ)^2 := by
    rw [Eb,Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [div_pow]; ring
  have s : ∑ j ∈ Finset.Ico k n, 1/(j:ℝ)^2 ≤ 8/(7*(k:ℝ)) := by
    rcases le_total k n with h | h
    · have := sq_sum (by omega : 2 ≤ k) h
      have n1 : (k:ℝ) ≤ n := by exact_mod_cast h
      have : 0 ≤ 1/((n:ℝ)-1) := by apply one_div_nonneg.2; linarith
      have : 1/((k:ℝ)-1) ≤ 8/(7*k) := by rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
      linarith
    · rw [Finset.Ico_eq_empty (by omega),Finset.sum_empty]; positivity
  have x : Real.exp 3 ≤ 20.0856 := by
    have : Real.exp 3 = Real.exp 1^3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
  rw [e]
  have := mul_le_mul_of_nonneg_left s (show 0 ≤ 18*Real.exp 3*B^2 by positivity)
  refine this.trans ?_
  rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right x (show 0 ≤ B^2*(k:ℝ) by positivity)
  have : 0 ≤ B^2*(k:ℝ) := by positivity
  nlinarith

lemma it_nought (s : ℕ) : P^[s] 0 = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply]; exact ih

/-- N_{k+s}−2 ≥ (4/3)^s(N_k−2). -/
lemma N_geo (k s : ℕ) : (4/3:ℝ)^s*(Tr.N k-2) ≤ Tr.N (k+s)-2 := by
  have h := iter_growth s (Nat.zero_le (Tr.N k))
  rw [it_nought,show P^[s] (Tr.N k) = Tr.N (k+s) by unfold Tr.N; rw [← Function.iterate_add_apply,add_comm]] at h
  have h' : (4:ℝ)^s*((Tr.N k:ℝ)-(0:ℕ)-2) ≤ 3^s*((Tr.N (k+s):ℝ)-(0:ℕ)-2) := by exact_mod_cast h
  rw [Nat.cast_zero,sub_zero,sub_zero] at h'
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith

lemma N_mono : Monotone Tr.N := monotone_nat_of_le_succ N_le
lemma N_fifty (hk : 8 ≤ k) : (50:ℝ) ≤ Tr.N k := by
  have e : Tr.N 8 = 50 := by decide +kernel
  have := N_mono hk
  rw [e] at this; exact_mod_cast this

lemma four_eps (e1 : ε ≤ 1/8) : (4:ℝ)^ε ≤ 1.1893 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) e1).trans ?_
  have : ((4:ℝ)^(1/8:ℝ))^8 ≤ 1.1893^8 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) this

lemma four_pow (e1 : ε ≤ 1/8) (s : ℕ) : (4:ℝ)^(ε*s) ≤ 1.1893^s := by
  rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity) (four_eps e1) s

lemma geo_tail (a n : ℕ) : ∑ j ∈ Finset.Ico a n, (0.892:ℝ)^j ≤ 0.892^a/0.108 := by
  have := Zt_le a n
  have key : ∀ n, a ≤ n → ∑ j ∈ Finset.Ico a n, (0.892:ℝ)^j = (0.892^a-0.892^n)/0.108 := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih => rw [Finset.sum_Ico_succ_top h,ih,pow_succ]; ring
  rcases le_total a n with h | h
  · rw [key n h]; gcongr; linarith [show (0:ℝ) < 0.892^n by positivity]
  · rw [Finset.Ico_eq_empty (by omega),Finset.sum_empty]; positivity

/-- **(8.2)**. -/
lemma La_le (hk : 8 ≤ k) (e1 : ε ≤ 1/8) (n : ℕ) : La ε k n ≤ rr ε k := by
  have N0 := N_fifty hk
  have q0 : (0:ℝ) < (4:ℝ)^(ε*k) := by positivity
  have term : ∀ j ∈ Finset.Ico k n, lam ε j ≤ 25/6*(4:ℝ)^(ε*k)/Tr.N k/0.892^k*0.892^j := by
    intro j hj
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.1 hj).1
    have g := N_geo k s
    have p0 : (0:ℝ) < (4/3)^s := by positivity
    have g' : (4/3:ℝ)^s*(48/50*Tr.N k) ≤ Tr.N (k+s) := by
      have := mul_le_mul_of_nonneg_left (show 48/50*(Tr.N k:ℝ) ≤ Tr.N k-2 by linarith) p0.le
      linarith
    have f := four_pow e1 s
    have f2 : (1.1893:ℝ)^s ≤ 0.892^s*(4/3)^s := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) s
    have e : (4:ℝ)^(ε*(k+s:ℕ)) = (4:ℝ)^(ε*k)*(4:ℝ)^(ε*s) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    unfold lam
    rw [e,div_le_iff₀ (N_pos' _),pow_add]
    have r1 := mul_le_mul_of_nonneg_left (f.trans f2) q0.le
    have r2 : 25/6*(4:ℝ)^(ε*k)/Tr.N k/0.892^k*(0.892^k*0.892^s)*Tr.N (k+s) =
      25/6*(4:ℝ)^(ε*k)/Tr.N k*0.892^s*Tr.N (k+s) := by
        have : (0.892:ℝ)^k ≠ 0 := by positivity
        field_simp
    rw [r2]
    have r3 := mul_le_mul_of_nonneg_left g' (show 0 ≤ 25/6*(4:ℝ)^(ε*k)/Tr.N k*0.892^s by positivity)
    have r4 : 25/6*(4:ℝ)^(ε*k)/Tr.N k*0.892^s*((4/3)^s*(48/50*Tr.N k)) = 4*((4:ℝ)^(ε*k)*(0.892^s*(4/3)^s)) := by
      have : (Tr.N k:ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [r4] at r3
    linarith
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (geo_tail k n) (show 0 ≤ 25/6*(4:ℝ)^(ε*k)/Tr.N k/0.892^k by positivity)
  refine this.trans ?_
  have e : 25/6*(4:ℝ)^(ε*k)/Tr.N k/0.892^k*(0.892^k/0.108) = (25/6/0.108)*((4:ℝ)^(ε*k)/Tr.N k) := by
    have : (0.892:ℝ)^k ≠ 0 := by positivity
    field_simp
  rw [e,rr,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma N_low (j : ℕ) (hj : 1 ≤ j) : (4/3:ℝ)^(j-1) ≤ Tr.N j := by
  have g := N_geo 1 (j-1)
  have e : Tr.N 1 = 3 := by decide +kernel
  rw [e,show 1+(j-1) = j by omega] at g
  push_cast at g; linarith

lemma Lb_le (hk : 8 ≤ k) (e0 : 0 < ε) (e1 : ε ≤ 1/8) (n : ℕ) : Lb ε k n ≤ 50*(0.892:ℝ)^((k:ℝ)/ε) := by
  set J := ⌈(k:ℝ)/ε⌉₊ with hJ
  have term : ∀ j ∈ Finset.Ico k n, (if ε*j ≤ (k:ℝ) then 0 else lam ε j) ≤ if J ≤ j then 16/3*(0.892:ℝ)^j else 0 := by
    intro j hj
    have hj := (Finset.mem_Ico.1 hj).1
    by_cases h : ε*j ≤ (k:ℝ)
    · rw [ite_eq_left h]; split_ifs
      · positivity
      · exact le_rfl
    · rw [not_le] at h
      have : J ≤ j := Nat.ceil_le.2 (by rw [div_le_iff₀ e0]; linarith)
      rw [ite_eq_right (not_le.2 h),ite_eq_left this,lam,div_le_iff₀ (N_pos' _)]
      have a := N_low j (by omega)
      have b := four_pow e1 j
      have f2 : (1.1893:ℝ)^j ≤ 0.892^j*(4/3)^j := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have c : (4/3:ℝ)^j = (4/3)^(j-1)*(4/3) := by rw [← pow_succ]; congr 1; omega
      have := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 0.892^j by positivity)
      rw [c] at f2; nlinarith
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.sum_filter]
  have sub : (Finset.Ico k n).filter (fun j => J ≤ j) ⊆ Finset.Ico J n := fun j hj => by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_Ico.2 ⟨h2,(Finset.mem_Ico.1 h1).2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans ?_
  rw [← Finset.mul_sum]
  have g := geo_tail J n
  have : (0.892:ℝ)^J ≤ (0.892:ℝ)^((k:ℝ)/ε) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (Nat.le_ceil _)
  have p : (0:ℝ) < (0.892:ℝ)^((k:ℝ)/ε) := by positivity
  have : (0.892:ℝ)^J/0.108 ≤ (0.892:ℝ)^((k:ℝ)/ε)/0.108 := by gcongr
  have e : (0.892:ℝ)^((k:ℝ)/ε)/0.108 = 1/0.108*(0.892:ℝ)^((k:ℝ)/ε) := by ring
  rw [e] at this
  have : (16/3)*(1/0.108)*(0.892:ℝ)^((k:ℝ)/ε) ≤ 50*(0.892:ℝ)^((k:ℝ)/ε) :=
    mul_le_mul_of_nonneg_right (by norm_num) p.le
  linarith

/-! ### Counting -/

lemma countP_or {α : Type*} {p q r : α → Bool} (l : List α) (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true) :
    l.countP p ≤ l.countP q+l.countP r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih fun y hy => h y (mem_cons_of_mem _ hy)
    have := h x mem_cons_self
    simp only [countP_cons]
    split_ifs <;> simp_all <;> omega

lemma markov_list {z' : ℝ} {L : List Et} (z0 : 0 ≤ z') : ((L.countP fun x => decide (s ≤ |x.2.1|) : ℕ):ℝ)*Real.exp (z'*s) ≤
    (L.map fun x => Real.exp (z'*x.2.1)).sum+(L.map fun x => Real.exp (-z'*x.2.1)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [countP_cons,map_cons,map_cons,sum_cons,sum_cons]
    have a := Real.exp_pos (z'*x.2.1)
    have b := Real.exp_pos (-z'*x.2.1)
    split_ifs with h
    · have h : s ≤ |x.2.1| := of_decide_eq_true h
      have : Real.exp (z'*s) ≤ Real.exp (z'*x.2.1)+Real.exp (-z'*x.2.1) := by
        have := mul_le_mul_of_nonneg_left h z0
        rcases abs_choice x.2.1 with e | e
        · rw [e] at this; linarith [Real.exp_le_exp.2 this]
        · rw [e] at this
          have := Real.exp_le_exp.2 this
          rw [show z'*-x.2.1 = -z'*x.2.1 by ring] at this; linarith
      push_cast; linarith
    · push_cast; linarith

/-- **(8.4)** with s = t/2. -/
lemma eight_four {L : List Et} {M : List (List Bool × Bool)} {A : List Bool} {E la lb : ℝ} (hk : 0 < k) (B0 : 0 < B) (t0 : 0 < t)
    (h : Qq (k/(2*B)) L M A E la lb) (hE : E ≤ 414*B^2/k) :
    ((L.countP fun x => decide (t/2 ≤ |x.2.1|) : ℕ):ℝ) ≤ A.length*Gt B k t := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have A0 : (0:ℝ) ≤ A.length := Nat.cast_nonneg _
  have key : ∀ z : ℝ, 0 ≤ z → z ≤ k/(2*B) →
      ((L.countP fun x => decide (t/2 ≤ |x.2.1|) : ℕ):ℝ) ≤ A.length*(2*Real.exp (z^2*(414*B^2/k)-z*(t/2))) := by
    intro z z0 hz
    have a := h.2.2.1 z (by rwa [abs_of_nonneg z0])
    have b := h.2.2.1 (-z) (by rwa [abs_neg,abs_of_nonneg z0])
    have m := markov_list (s := t/2) (L := L) z0
    rw [neg_sq] at b
    have c : Real.exp (z^2*E) ≤ Real.exp (z^2*(414*B^2/k)) := by gcongr
    have c' := mul_le_mul_of_nonneg_left c A0
    rw [Real.exp_sub,mul_div_assoc',mul_div_assoc',le_div_iff₀ (Real.exp_pos _)]
    linarith
  unfold Gt
  rcases le_total (t^2/(6624*B^2)) (t/(8*B)) with c | c
  · rw [min_eq_left c]
    have t1 : t ≤ 828*B := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at c
      have : 0 < t*B := by positivity
      by_contra h; rw [not_le] at h
      have := mul_lt_mul_of_pos_left h this
      nlinarith
    have := key (t/2*k/(828*B^2)) (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right t1 (show 0 ≤ k*B by positivity)
      nlinarith)
    refine this.trans_eq ?_
    congr 3; field_simp; ring
  · rw [min_eq_right c]
    have t1 : 828*B ≤ t := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at c
      have : 0 < t*B := by positivity
      by_contra h; rw [not_le] at h
      have := mul_lt_mul_of_pos_left h this
      nlinarith
    refine (key (k/(2*B)) (by positivity) le_rfl).trans ?_
    gcongr
    have e1 : (k/(2*B))^2*(414*B^2/k)-k/(2*B)*(t/2) = k/(4*B)*(414*B-t) := by field_simp; ring
    have e2 : -(k*(t/(8*B))) = k/(4*B)*(-(t/2)) := by field_simp; ring
    rw [e1,e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### Proposition 7 -/

lemma seven_aux (e0 : 0 < ε) (e1 : ε ≤ 1/8) (hk : 8 ≤ k) (B0 : 0 < B) (hB : ∀ h : ℕ, ε*k ≤ h → h*η h ≤ ε*B)
    (hH : k ≤ H) (y : Ray) (t0 : 0 < t) (ht : 4*rr ε k ≤ t) :
    Pr k H y t ≤ rr ε k+Gt B k t ∧ Pr2 k H y t ≤ 50*(0.892:ℝ)^((k:ℝ)/ε)+Gt B k t := by
  obtain ⟨L,h⟩ := moments e0 (by linarith) B0 (by omega) hB hH true y
  have p := ex_pos H y
  have four := eight_four (by omega) B0 t0 h (Eb_le hk B H)
  have la := La_le hk e1 H
  have lb := Lb_le hk e0 e1 H
  obtain ⟨a,-,-,d,e,f⟩ := h
  have near : ∀ x ∈ L, t ≤ |be x.1.1-psi H y| → x.2.2 = true ∨ t/2 ≤ |x.2.1| := by
    intro x hx ht'
    cases hb : x.2.2 with
    | true => exact .inl rfl
    | false =>
      right
      have g := f x hx hb
      change |be x.1.1-psi H y-x.2.1| ≤ _ at g
      have := abs_sub_abs_le_abs_sub (be x.1.1-psi H y) x.2.1
      linarith
  constructor
  · rw [Pr,div_le_iff₀ p,← a,countP_map]
    have := countP_or (p := (fun p : List Bool × Bool => decide (t ≤ |be p.1-psi H y|)) ∘ Prod.fst)
      (q := fun x : Et => x.2.2) (r := fun x : Et => decide (t/2 ≤ |x.2.1|)) L fun x hx g => by
        simpa using near x hx (of_decide_eq_true g)
    have := (Nat.cast_le (α := ℝ)).2 this
    rw [Nat.cast_add] at this
    have := mul_le_mul_of_nonneg_left la p.le
    change _ ≤ ((ex H y).length:ℝ)*_ at d
    change _ ≤ ((ex H y).length:ℝ)*_ at four
    linarith
  · rw [Pr2,div_le_iff₀ p,← a,countP_map]
    have := countP_or (p := (fun p : List Bool × Bool => decide (t ≤ |be p.1-psi H y|) && p.2) ∘ Prod.fst)
      (q := fun x : Et => x.2.2 && x.1.2) (r := fun x : Et => decide (t/2 ≤ |x.2.1|)) L fun x hx g => by
        obtain ⟨g1,g2⟩ := Bool.and_eq_true_iff.1 g
        have := near x hx (of_decide_eq_true g1)
        simpa [show x.1.2 = true from g2] using this
    have := (Nat.cast_le (α := ℝ)).2 this
    rw [Nat.cast_add] at this
    have := mul_le_mul_of_nonneg_left lb p.le
    change _ ≤ ((ex H y).length:ℝ)*_ at e
    change _ ≤ ((ex H y).length:ℝ)*_ at four
    linarith

lemma rr_pos (ε : ℝ) (k : ℕ) : 0 < rr ε k := by have := N_pos' k; unfold rr; positivity

/-- **Proposition 7(i)**. The upper limit t ≤ 2 of the note is not needed. -/
theorem seven_i (e0 : 0 < ε) (e1 : ε ≤ 1/8) (hk : 8 ≤ k) (B0 : 0 < B) (hB : ∀ h : ℕ, ε*k ≤ h → h*η h ≤ ε*B)
    (hH : k ≤ H) (y : Ray) (ht : 4*rr ε k ≤ t) : Pr k H y t ≤ rr ε k+Gt B k t :=
  (seven_aux e0 e1 hk B0 hB hH y (by linarith [rr_pos ε k]) ht).1

/-- **Proposition 7(ii)**. -/
theorem seven_ii (e0 : 0 < ε) (e1 : ε ≤ 1/8) (hk : 8 ≤ k) (B0 : 0 < B) (hB : ∀ h : ℕ, ε*k ≤ h → h*η h ≤ ε*B)
    (hH : k ≤ H) (y : Ray) (ht : 4*rr ε k ≤ t) : Pr2 k H y t ≤ 50*(0.892:ℝ)^((k:ℝ)/ε)+Gt B k t :=
  (seven_aux e0 e1 hk B0 hB hH y (by linarith [rr_pos ε k]) ht).2

end Kol.Om
