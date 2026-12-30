import RgLevel

/-!
# structure/decoding-group-random-elements, §8.2: the fourth moment of one step

Four different signs have a mean different from 0 only if the four quartets lie below one node of
height 2. This bounds the fourth moment of Z_{j+1} − Z_j given g_j by 3Z_j² + 4Z_j.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

lemma dm_low : ∀ (h : ℕ) (T : St h → Bool), dm h (sw' T) ≠ 0 →
    1 ≤ nm T ∧ (1 ≤ h → 2 ≤ nm T) ∧ (3 ≤ h → 4 ≤ nm T) := by
  intro h
  induction h with
  | zero =>
    intro T q
    have := (sign_mean 0 T).2 q
    exact ⟨by omega,fun a => by omega,fun a => by omega⟩
  | succ h ih =>
    intro T q
    have b0 := ih (half false T)
    have b1 := ih (half true T)
    rw [nm_half]
    rcases Nat.mod_two_eq_zero_or_one h with e | e
    · have y := dm_odd e (sw' T)
      change _ = dm h (sw' (half false T))*dm h (sw' (half true T)) at y
      rw [y] at q
      obtain ⟨x1,x2,x3⟩ := b0 (left_ne_zero_of_mul q)
      obtain ⟨y1,y2,y3⟩ := b1 (right_ne_zero_of_mul q)
      exact ⟨by omega,fun a => by omega,fun a => by
        have := x2 (by omega); have := y2 (by omega); omega⟩
    · have y := dm_even e (sw' T)
      change _ = dm h (sw' (half false T))*am h (sw' (half true T))+
        am h (sw' (half false T))*dm h (sw' (half true T)) at y
      rw [y] at q
      by_cases z : dm h (sw' (half false T))*am h (sw' (half true T)) = 0
      · rw [z,zero_add] at q
        obtain ⟨y1,y2,y3⟩ := b1 (right_ne_zero_of_mul q)
        exact ⟨by omega,fun a => by have := y2 (by omega); omega,fun a => by
          have := y3 (by omega); omega⟩
      · obtain ⟨y1,y2,y3⟩ := b0 (left_ne_zero_of_mul z)
        exact ⟨by omega,fun a => by have := y2 (by omega); omega,fun a => by
          have := y3 (by omega); omega⟩

lemma nm_none {h : ℕ} {T : St h → Bool} (e : nm T = 0) (u : St h) : T u ≠ true := fun q => by
  rw [nm,card_eq_zero] at e
  have : u ∈ univ.filter fun u => T u = true := mem_filter.2 ⟨mem_univ _,q⟩
  rw [e] at this
  exact absurd this (notMem_empty u)

/-- The two strings agree except in the last two digits. -/
def Blk {h : ℕ} (u v : St h) : Prop := ∀ i : Fin h, i.val+2 < h → u i = v i
instance {h : ℕ} (u v : St h) : Decidable (Blk u v) := inferInstanceAs (Decidable (∀ _, _))

/-- **Four signs with mean ≠ 0 lie below one node of height 2.** -/
lemma four_block : ∀ (h : ℕ) (T : St h → Bool), nm T = 4 → am h (sw' T) ≠ 0 →
    ∀ u v, T u = true → T v = true → Blk u v := by
  intro h
  induction h with
  | zero => exact fun T _ _ u v _ _ i => i.elim0
  | succ h ih =>
    intro T n q u v hu hv
    have s0 := (sign_mean h (half false T)).1
    have s1 := (sign_mean h (half true T)).1
    have t : ∀ (u : St (h+1)), T u = true → half (u 0) T (Fin.tail u) = true := fun u hu => by
      show T (co (u 0) (Fin.tail u)) = true
      rw [show co (u 0) (Fin.tail u) = u from Fin.cons_self_tail u]; exact hu
    rw [nm_half] at n
    have main : am h (sw' (half false T))*am h (sw' (half true T)) ≠ 0 → Blk u v := fun z => by
      have a0 := left_ne_zero_of_mul z
      have a1 := right_ne_zero_of_mul z
      have c0 := s0 a0
      have c1 := s1 a1
      have fin : ∀ i : Bool, nm (half i T) = 4 → nm (half (!i) T) = 0 → am h (sw' (half i T)) ≠ 0 →
          Blk u v := fun i n4 n0 a => by
        have d : ∀ u : St (h+1), T u = true → u 0 = i := fun u hu => by
          by_contra ne
          have e : u 0 = !i := by revert ne; cases u 0 <;> cases i <;> decide
          have := t u hu
          rw [e] at this
          exact nm_none n0 _ this
        have tu := t u hu
        have tv := t v hv
        rw [d u hu] at tu
        rw [d v hv] at tv
        have b := ih _ n4 a _ _ tu tv
        intro k
        refine Fin.cases (fun _ => (d u hu).trans (d v hv).symm) (fun k l => ?_) k
        exact b k (by rw [Fin.val_succ] at l; omega)
      rcases c0 with c0 | c0
      · exact fin true (by omega) c0 a1
      · exact fin false (by omega) (by show nm (half true T) = 0; omega) a0
    rcases Nat.mod_two_eq_zero_or_one h with e | e
    · have x := am_odd e (sw' T)
      change _ = am h (sw' (half false T))*am h (sw' (half true T)) at x
      exact main (x ▸ q)
    · have x := am_even e (sw' T)
      change _ = am h (sw' (half false T))*am h (sw' (half true T))+
        dm h (sw' (half false T))*dm h (sw' (half true T)) at x
      by_cases z : am h (sw' (half false T))*am h (sw' (half true T)) = 0
      · rw [x,z,zero_add] at q
        have b0 := (dm_low h _ (left_ne_zero_of_mul q)).2.2
        have b1 := (dm_low h _ (right_ne_zero_of_mul q)).2.2
        by_cases k : 3 ≤ h
        · have := b0 k; have := b1 k; omega
        · exact fun i l => by omega
      · exact main z

lemma blk_card {h : ℕ} (u : St h) : #(univ.filter fun v => Blk u v) ≤ 4 := by
  classical
  let f : St h → Bool × Bool := fun v => (if l : 2 ≤ h then v ⟨h-2,by omega⟩ else false,
    if l : 1 ≤ h then v ⟨h-1,by omega⟩ else false)
  have : #(univ.filter fun v => Blk u v) ≤ #(univ : Finset (Bool × Bool)) := by
    refine card_le_card_of_injOn f (fun _ _ => mem_coe.2 (mem_univ _)) fun v hv w hw e => ?_
    have bv := (mem_filter.1 (mem_coe.1 hv)).2
    have bw := (mem_filter.1 (mem_coe.1 hw)).2
    funext i
    by_cases l : i.val+2 < h
    · exact (bv i l).symm.trans (bw i l)
    have il := i.isLt
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [f] at e1 e2
    by_cases m : i.val+1 = h
    · rw [dite_eq_left (by omega : 1 ≤ h),dite_eq_left (by omega : 1 ≤ h)] at e2
      have : i = ⟨h-1,by omega⟩ := Fin.ext (by show i.val = h-1; omega)
      rw [this]; exact e2
    · rw [dite_eq_left (by omega : 2 ≤ h),dite_eq_left (by omega : 2 ≤ h)] at e1
      have : i = ⟨h-2,by omega⟩ := Fin.ext (by show i.val = h-2; omega)
      rw [this]; exact e1
  exact this

lemma si_abs (b : Bool) : |si b| = 1 := by cases b <;> norm_num [si]

/-- Three more members of the block of u, all different. -/
def Trp {h : ℕ} (u v x y : St h) : Prop :=
  (Blk u v ∧ v ≠ u) ∧ (Blk u x ∧ x ≠ u ∧ x ≠ v) ∧ (Blk u y ∧ y ≠ u ∧ y ≠ v ∧ y ≠ x)
open Classical in
lemma trp_sum {h : ℕ} (u : St h) :
    ∑ v, ∑ x, ∑ y, (if Trp u v x y then (1:ℝ) else 0) ≤ 6 := by
  have c := blk_card u
  let B := univ.filter fun v => Blk u v
  have hB : ∀ v, v ∈ B ↔ Blk u v := fun v => by simp [B]
  have uB : u ∈ B := (hB u).2 fun _ _ => rfl
  have ind : ∀ (A : Finset (St h)) (c : ℝ), ∑ v, (if v ∈ A then c else 0) = #A*c := fun A c => by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    congr 3; ext v; simp
  have s3 : ∀ v x, ∑ y, (if Trp u v x y then (1:ℝ) else 0) ≤
      if v ∈ B.erase u then (if x ∈ (B.erase u).erase v then 1 else 0) else 0 := fun v x => by
    by_cases hv : v ∈ B.erase u
    · by_cases hx : x ∈ (B.erase u).erase v
      · rw [ite_eq_left hv,ite_eq_left hx]
        have k : #(((B.erase u).erase v).erase x) ≤ 1 := by
          rw [card_erase_of_mem hx,card_erase_of_mem hv,card_erase_of_mem uB]
          change #B ≤ 4 at c
          omega
        have : ∑ y, (if Trp u v x y then (1:ℝ) else 0) ≤
            ∑ y, if y ∈ ((B.erase u).erase v).erase x then (1:ℝ) else 0 := sum_le_sum fun y _ => by
          by_cases t : Trp u v x y
          · rw [ite_eq_left t,ite_eq_left (mem_erase.2 ⟨t.2.2.2.2.2,mem_erase.2 ⟨t.2.2.2.2.1,
              mem_erase.2 ⟨t.2.2.2.1,(hB y).2 t.2.2.1⟩⟩⟩)]
          · rw [ite_eq_right t]; split_ifs <;> norm_num
        refine this.trans ?_
        rw [ind,mul_one]; exact_mod_cast k
      · rw [ite_eq_left hv,ite_eq_right hx]
        refine le_of_eq (sum_eq_zero fun y _ => ite_eq_right fun t => hx ?_)
        exact mem_erase.2 ⟨t.2.1.2.2,mem_erase.2 ⟨t.2.1.2.1,(hB x).2 t.2.1.1⟩⟩
    · rw [ite_eq_right hv]
      exact le_of_eq (sum_eq_zero fun y _ => ite_eq_right fun t => hv
        (mem_erase.2 ⟨t.1.2,(hB v).2 t.1.1⟩))
  have s2 : ∀ v, ∑ x, ∑ y, (if Trp u v x y then (1:ℝ) else 0) ≤ if v ∈ B.erase u then 2 else 0 :=
    fun v => by
    refine (sum_le_sum fun x _ => s3 v x).trans ?_
    by_cases hv : v ∈ B.erase u
    · simp only [ite_eq_left hv]
      rw [ind,mul_one]
      have k : #((B.erase u).erase v) ≤ 2 := by
        rw [card_erase_of_mem hv,card_erase_of_mem uB]
        change #B ≤ 4 at c
        omega
      exact_mod_cast k
    · simp only [ite_eq_right hv]; rw [sum_const_zero]
  refine (sum_le_sum fun v _ => s2 v).trans ?_
  rw [ind]
  have k : #(B.erase u) ≤ 3 := by
    rw [card_erase_of_mem uB]
    change #B ≤ 4 at c
    omega
  have : (#(B.erase u) : ℝ) ≤ 3 := by exact_mod_cast k
  linarith

lemma Em_abs {h : ℕ} {F : (St h → Bool) → ℝ} (H : ∀ w, |F w| ≤ 1) : Em h F ≤ 1 := by
  have p := (Sm_one h).1
  rw [Em,div_le_one p,Sm,Sm]
  refine sum_le_sum fun w _ => ?_
  split_ifs
  · exact (abs_le.1 (H w)).2
  · exact le_rfl

open Classical in
/-- The mean of a product of four signs with their coefficients. -/
lemma mean_four {h : ℕ} (c : St h → Bool) (u v x y : St h) :
    Em h (fun w => si (c u)*si (w u)*(si (c v)*si (w v))*(si (c x)*si (w x))*(si (c y)*si (w y))) ≤
      (if u = v then 1 else 0)*(if x = y then 1 else 0)+(if u = x then 1 else 0)*(if v = y then 1 else 0)+
      (if u = y then 1 else 0)*(if v = x then 1 else 0)-2*((if u = v then 1 else 0)*
        (if u = x then 1 else 0)*(if u = y then 1 else 0))+if Trp u v x y then (1:ℝ) else 0 := by
  have pr : ∀ a b : St h, Em h (fun w => si (c a)*si (w a)*(si (c b)*si (w b))) =
      if a = b then 1 else 0 := fun a b => by
    rw [show (fun w : St h → Bool => si (c a)*si (w a)*(si (c b)*si (w b))) =
      fun w => si (c a)*si (c b)*(si (w a)*si (w b)) from funext fun w => by ring,Em_mul,mean_two]
    split_ifs with e
    · rw [e,si_sq,mul_one]
    · rw [mul_zero]
  have q1 : ∀ (w : St h → Bool) (a : St h), si (c a)*si (w a)*(si (c a)*si (w a)) = 1 := fun w a => by
    linear_combination si (w a)*si (w a)*si_sq (c a)+si_sq (w a)
  have nT : u = v ∨ u = x ∨ u = y ∨ v = x ∨ v = y ∨ x = y → ¬Trp u v x y := by
    rintro (e|e|e|e|e|e) t
    · exact t.1.2 e.symm
    · exact t.2.1.2.1 e.symm
    · exact t.2.2.2.1 e.symm
    · exact t.2.1.2.2 e.symm
    · exact t.2.2.2.2.1 e.symm
    · exact t.2.2.2.2.2 e.symm
  by_cases a : u = v
  · subst a
    rw [ite_eq_right (nT (Or.inl rfl)),show (fun w : St h → Bool => si (c u)*si (w u)*(si (c u)*si (w u))*
      (si (c x)*si (w x))*(si (c y)*si (w y))) = fun w => si (c x)*si (w x)*(si (c y)*si (w y)) from
      funext fun w => by rw [q1,one_mul],pr]
    by_cases b : u = x
    · subst b
      by_cases d : u = y
      · subst d; norm_num
      · simp [d]
    · by_cases d : u = y
      · subst d; simp [b]
      · simp [b,d]
  by_cases b : u = x
  · subst b
    rw [ite_eq_right (nT (Or.inr (Or.inl rfl))),show (fun w : St h → Bool => si (c u)*si (w u)*
      (si (c v)*si (w v))*(si (c u)*si (w u))*(si (c y)*si (w y))) =
      fun w => si (c v)*si (w v)*(si (c y)*si (w y)) from
      funext fun w => by linear_combination si (c v)*si (w v)*(si (c y)*si (w y))*q1 w u,pr]
    have : ¬(u = y ∧ v = u) := fun e => a e.2.symm
    simp [a,Ne.symm a]
  by_cases d : u = y
  · subst d
    rw [ite_eq_right (nT (Or.inr (Or.inr (Or.inl rfl)))),show (fun w : St h → Bool => si (c u)*si (w u)*
      (si (c v)*si (w v))*(si (c x)*si (w x))*(si (c u)*si (w u))) =
      fun w => si (c v)*si (w v)*(si (c x)*si (w x)) from
      funext fun w => by linear_combination si (c v)*si (w v)*(si (c x)*si (w x))*q1 w u,pr]
    simp [a,b]
  by_cases f : v = x
  · subst f
    rw [ite_eq_right (nT (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),show (fun w : St h → Bool =>
      si (c u)*si (w u)*(si (c v)*si (w v))*(si (c v)*si (w v))*(si (c y)*si (w y))) =
      fun w => si (c u)*si (w u)*(si (c y)*si (w y)) from
      funext fun w => by linear_combination si (c u)*si (w u)*(si (c y)*si (w y))*q1 w v,pr]
    simp [a,d]
  by_cases g : v = y
  · subst g
    rw [ite_eq_right (nT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),show (fun w : St h → Bool =>
      si (c u)*si (w u)*(si (c v)*si (w v))*(si (c x)*si (w x))*(si (c v)*si (w v))) =
      fun w => si (c u)*si (w u)*(si (c x)*si (w x)) from
      funext fun w => by linear_combination si (c u)*si (w u)*(si (c x)*si (w x))*q1 w v,pr]
    simp [a,b]
  by_cases l : x = y
  · subst l
    rw [ite_eq_right (nT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))),show (fun w : St h → Bool =>
      si (c u)*si (w u)*(si (c v)*si (w v))*(si (c x)*si (w x))*(si (c x)*si (w x))) =
      fun w => si (c u)*si (w u)*(si (c v)*si (w v)) from
      funext fun w => by linear_combination si (c u)*si (w u)*(si (c v)*si (w v))*q1 w x,pr]
    simp [a,b]
  simp only [ite_eq_right a,ite_eq_right b,ite_eq_right d,zero_mul,mul_zero,add_zero,sub_zero,zero_add]
  split_ifs with t
  · refine Em_abs fun w => ?_
    simp only [abs_mul,si_abs,mul_one,le_refl]
  · refine le_of_eq ?_
    let A : Finset (St h) := {u,v,x,y}
    have k : #A = 4 := by
      rw [card_insert_of_notMem (by simp [a,b,d]),card_insert_of_notMem (by simp [f,g]),card_pair l]
    have n : nm (fun u => decide (u ∈ A)) = 4 := by
      rw [← k,nm]; congr 1; ext u; simp
    have m : am h (sw' fun u => decide (u ∈ A)) = Em h fun w => si (w u)*si (w v)*si (w x)*si (w y) := by
      rw [am]; congr 1; funext w
      rw [wp]
      unfold sw'
      simp only [decide_eq_true_eq]
      rw [prod_ite,prod_const_one,mul_one,show univ.filter (fun u => u ∈ A) = A by ext u; simp,
        prod_insert (by simp [a,b,d]),prod_insert (by simp [f,g]),prod_pair l]
      ring
    rw [show (fun w : St h → Bool => si (c u)*si (w u)*(si (c v)*si (w v))*(si (c x)*si (w x))*
      (si (c y)*si (w y))) = fun w => si (c u)*si (c v)*si (c x)*si (c y)*
      (si (w u)*si (w v)*si (w x)*si (w y)) from funext fun w => by ring,Em_mul,← m]
    by_contra q
    have B := four_block h _ n (right_ne_zero_of_mul q)
    have mA : ∀ z, z ∈ A → decide (z ∈ A) = true := fun z hz => decide_eq_true hz
    have hu : u ∈ A := by simp [A]
    exact t ⟨⟨B u v (mA _ hu) (mA _ (by simp [A])),Ne.symm a⟩,
      ⟨B u x (mA _ hu) (mA _ (by simp [A])),Ne.symm b,Ne.symm f⟩,
      ⟨B u y (mA _ hu) (mA _ (by simp [A])),Ne.symm d,Ne.symm g,Ne.symm l⟩⟩

/-- **The fourth moment of one step.** -/
theorem X_four {h : ℕ} (S c : St h → Bool) :
    Em h (fun w => Xs S c w^4) ≤ 3*(nm S:ℝ)^2+4*nm S := by
  classical
  let A := univ.filter fun u => S u = true
  have e : (fun w => Xs S c w^4) = fun w => ∑ u ∈ A, ∑ v ∈ A, ∑ x ∈ A, ∑ y ∈ A,
      si (c u)*si (w u)*(si (c v)*si (w v))*(si (c x)*si (w x))*(si (c y)*si (w y)) := funext fun w => by
    rw [show Xs S c w^4 = Xs S c w*Xs S c w*Xs S c w*Xs S c w by ring,Xs,sum_mul_sum,sum_mul,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun y _ => by ring
  have E4 : Em h (fun w => Xs S c w^4) = ∑ u ∈ A, ∑ v ∈ A, ∑ x ∈ A, ∑ y ∈ A, Em h fun w =>
      si (c u)*si (w u)*(si (c v)*si (w v))*(si (c x)*si (w x))*(si (c y)*si (w y)) := by
    rw [e,Em_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Em_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [Em_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Em_sum]
  rw [E4]
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mean_four c u v x y).trans ?_
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum]
  have nA : (#A:ℝ) = nm S := rfl
  have T : ∑ u ∈ A, ∑ v ∈ A, ∑ x ∈ A, ∑ y ∈ A, (if Trp u v x y then (1:ℝ) else 0) ≤ 6*nm S := by
    have : ∀ u ∈ A, ∑ v ∈ A, ∑ x ∈ A, ∑ y ∈ A, (if Trp u v x y then (1:ℝ) else 0) ≤ 6 := fun u _ => by
      refine le_trans ?_ (trp_sum u)
      have p : ∀ v x y, 0 ≤ if Trp u v x y then (1:ℝ) else 0 := fun v x y => by split_ifs <;> norm_num
      refine (sum_le_sum fun v _ => (sum_le_sum fun x _ => sum_le_univ_sum_of_nonneg fun y => p v x y).trans
        (sum_le_univ_sum_of_nonneg fun x => sum_nonneg fun y _ => p v x y)).trans
        (sum_le_univ_sum_of_nonneg fun v => sum_nonneg fun x _ => sum_nonneg fun y _ => p v x y)
    refine (sum_le_sum this).trans ?_
    rw [sum_const,nsmul_eq_mul,nA,mul_comm]
  have one : ∀ u ∈ A, ∑ v ∈ A, (if u = v then (1:ℝ) else 0) = 1 := fun u hu => by
    rw [sum_ite_eq,ite_eq_left hu]
  have P1 : ∑ u ∈ A, ∑ v ∈ A, ∑ x ∈ A, (if u = v then (1:ℝ) else 0)*∑ y ∈ A, (if x = y then (1:ℝ) else 0) =
      (nm S:ℝ)^2 := by
    rw [sum_congr rfl fun u hu => show _ = (nm S:ℝ) from by
      rw [sum_congr rfl fun v _ => show _ = (if u = v then (1:ℝ) else 0)*nm S from by
        rw [sum_congr rfl fun x hx => show _ = (if u = v then (1:ℝ) else 0) from by rw [one x hx,mul_one],
          sum_const,nsmul_eq_mul,nA,mul_comm],← sum_mul,one u hu,one_mul],sum_const,nsmul_eq_mul,nA,sq]
  have P2 : ∑ u ∈ A, ∑ v ∈ A, ∑ x ∈ A, (if u = x then (1:ℝ) else 0)*∑ y ∈ A, (if v = y then (1:ℝ) else 0) =
      (nm S:ℝ)^2 := by
    rw [sum_congr rfl fun u hu => show _ = (nm S:ℝ) from by
      rw [sum_congr rfl fun v hv => show _ = (1:ℝ) from by
        rw [one v hv,sum_congr rfl fun x _ => mul_one _,one u hu],sum_const,nsmul_eq_mul,nA,mul_one],
      sum_const,nsmul_eq_mul,nA,sq]
  have P3 : ∑ u ∈ A, ∑ v ∈ A, ∑ x ∈ A, ∑ y ∈ A, (if u = y then (1:ℝ) else 0)*(if v = x then (1:ℝ) else 0) =
      (nm S:ℝ)^2 := by
    rw [sum_congr rfl fun u hu => show _ = (nm S:ℝ) from by
      rw [sum_congr rfl fun v hv => show _ = (1:ℝ) from by
        rw [sum_congr rfl fun x _ => show _ = (if v = x then (1:ℝ) else 0) from by
          rw [← sum_mul,one u hu,one_mul],one v hv],sum_const,nsmul_eq_mul,nA,mul_one],
      sum_const,nsmul_eq_mul,nA,sq]
  have P4 : ∑ u ∈ A, ∑ v ∈ A, ∑ x ∈ A, (if u = v then (1:ℝ) else 0)*(if u = x then (1:ℝ) else 0)*
      ∑ y ∈ A, (if u = y then (1:ℝ) else 0) = nm S := by
    rw [sum_congr rfl fun u hu => show _ = (1:ℝ) from by
      rw [sum_congr rfl fun v _ => show _ = (if u = v then (1:ℝ) else 0) from by
        rw [one u hu,sum_congr rfl fun x _ => mul_one _,← mul_sum,one u hu,mul_one],one u hu],
      sum_const,nsmul_eq_mul,nA,mul_one]
  simp only [← mul_sum] at P1 P2 P3 P4 ⊢
  linarith

/-- **(11)**: the fourth moment of Z_{j+1} − Z_j given g_j is at most 3Z_j² + 4Z_j. -/
theorem step_four (h : ℕ) (g : GS.G) :
    Cm h g (fun p => (((fx (h+3) p : ℝ)-fx (h+2) (lev (h+2) g))/4)^4) ≤
      3*((fx (h+2) (lev (h+2) g) : ℝ)/4)^2+4*((fx (h+2) (lev (h+2) g) : ℝ)/4) := by
  rw [Cm_eq h g fun x => x^4,fx_quart]
  refine (X_four _ _).trans (le_of_eq ?_)
  push_cast; ring

#print axioms four_block
#print axioms step_four
end Kol.Rg
