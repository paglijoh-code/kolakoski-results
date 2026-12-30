import RgCrit

/-!
# structure/decoding-group-random-elements, §7: means over the patterns

The patterns at level h+2 as functions on the quartets, and exact recursions for the means of products over
the quartets, with and without the sign of the functional B.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

/-- The first h digits. -/
def ini {h : ℕ} (z : St (h+2)) : St h := fun i => z (i.castAdd 2)
/-- A function of the quartets as a function of the strings. -/
def lq {h : ℕ} (w : St h → Bool) : St (h+2) → Bool := fun z => w (ini z)

lemma ini_co {h : ℕ} (a : Bool) (z : St (h+2)) : ini (h := h+1) (co a z) = co a (ini z) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · rfl
lemma lq_half {h : ℕ} (w : St (h+1) → Bool) (i : Bool) :
    half i (n := h+2) (lq w) = lq (half i w) := funext fun z => congrArg w (ini_co i z)
lemma ini_rep {h : ℕ} (u : St h) : ∃ z, ini z = u :=
  ⟨Fin.append (α := Bool) u fun _ : Fin 2 => false,by funext i; simp [ini]⟩
lemma lq_inj {h : ℕ} {v w : St h → Bool} (e : lq v = lq w) : v = w := funext fun u => by
  obtain ⟨z,rfl⟩ := ini_rep u
  exact congrFun e z

/-- The functional B on quartet patterns; at even height the common value on the two halves. -/
def bt : ∀ h : ℕ, (St h → Bool) → Bool
  | 0, w => w fun _ => false
  | h+1, w => if h%2 = 0 then bt h (half false w) ^^ bt h (half true w) else bt h (half false w)
/-- The quartet patterns that belong to V_{h+2}. -/
def okq : ∀ h : ℕ, (St h → Bool) → Prop
  | 0, _ => True
  | h+1, w => okq h (half false w) ∧ okq h (half true w) ∧
      (h%2 = 1 → bt h (half false w) = bt h (half true w))

lemma bt_odd (m : ℕ) (w : St (2*m+1) → Bool) : bt (2*m+1) w = Bq (2*m+3) (lq w) := by
  induction m with
  | zero =>
    have z : ∀ x : St 0 → Bool, bt 0 x = Bq 1 (half false (n := 1) (lq x)) := fun x =>
      congrArg x (funext fun i => i.elim0)
    show (bt 0 (half false w) ^^ bt 0 (half true w)) =
      (Bq 1 (half false (half false (n := 2) (lq w))) ^^ Bq 1 (half false (half true (n := 2) (lq w))))
    rw [z,z]
    exact congrArg₂ (fun x y => Bq 1 (half false x) ^^ Bq 1 (half false y)) (lq_half w false).symm
      (lq_half w true).symm
  | succ m ih =>
    show (if (2*m+2)%2 = 0 then bt (2*m+2) (half false w) ^^ bt (2*m+2) (half true w) else _) =
      (Bq (2*m+3) (half false (half false (lq w))) ^^ Bq (2*m+3) (half false (half true (lq w))))
    rw [ite_eq_left (by omega)]
    have : ∀ x : St (2*m+2) → Bool, bt (2*m+2) x = bt (2*m+1) (half false x) := fun x => by
      show (if (2*m+1)%2 = 0 then _ else _) = _
      rw [ite_eq_right (by omega)]
    rw [this,this,ih,ih]
    have q : ∀ i, half false (half i (n := 2*m+4) (lq w)) = lq (half false (half i w)) := fun i =>
      (congrArg (half false) (lq_half w i)).trans (lq_half (half i w) false)
    exact congrArg₂ (fun x y => Bq (2*m+3) x ^^ Bq (2*m+3) y) (q false).symm (q true).symm

lemma cut_zero (w : St 0 → Bool) : ∃ σ, w = cut' 0 σ :=
  ⟨fun x => match x with | .inl a => a && w (fun _ => false) | .inr _ => false,funext fun u => by
    rw [show u = fun _ => false from funext fun i => i.elim0]
    show _ = ((false && w fun _ => false) ^^ (true && w fun _ => false))
    generalize (w fun _ => false) = a
    revert a; decide⟩

/-- V_{h+2} in terms of quartets. -/
theorem Vk_ok : ∀ (h : ℕ) (v : St (h+2) → Bool), v ∈ Vk (h+2) ↔ ∃ w, okq h w ∧ v = lq w := by
  intro h
  induction h with
  | zero =>
    intro v
    rw [(theorem_A 0).1]
    constructor
    · rintro ⟨σ,e⟩
      exact ⟨cut' 0 σ,trivial,e⟩
    · rintro ⟨w,_,e⟩
      obtain ⟨σ,rfl⟩ := cut_zero w
      exact ⟨σ,e⟩
  | succ h ih =>
    intro v
    have glue2 : ∀ x y : St h → Bool, ∃ w : St (h+1) → Bool, half false w = x ∧ half true w = y :=
      fun x y => ⟨fun z => cond (z 0) (y (Fin.tail z)) (x (Fin.tail z)),rfl,rfl⟩
    rcases Nat.even_or_odd' h with ⟨m,rfl | rfl⟩
    · refine (lemma_two_odd m v).trans ?_
      rw [ih,ih]
      constructor
      · rintro ⟨⟨x,hx,ex⟩,y,hy,ey⟩
        obtain ⟨w,rfl,rfl⟩ := glue2 x y
        refine ⟨w,⟨hx,hy,fun h => by omega⟩,half_ext fun i => ?_⟩
        rw [lq_half]; cases i
        · exact ex
        · exact ey
      · rintro ⟨w,hw,rfl⟩
        exact ⟨⟨_,hw.1,lq_half w false⟩,_,hw.2.1,lq_half w true⟩
    · refine (lemma_two_even (m+1) v).trans ?_
      have a := ih (half false v)
      have b := ih (half true v)
      constructor
      · rintro ⟨h1,h2,e⟩
        obtain ⟨x,hx,ex⟩ := a.1 h1
        obtain ⟨y,hy,ey⟩ := b.1 h2
        obtain ⟨w,rfl,rfl⟩ := glue2 x y
        rw [ex,ey] at e
        refine ⟨w,⟨hx,hy,fun _ => ?_⟩,half_ext fun i => ?_⟩
        · rw [bt_odd,bt_odd]; exact e
        · rw [lq_half]; cases i
          · exact ex
          · exact ey
      · rintro ⟨w,hw,rfl⟩
        refine ⟨a.2 ⟨_,hw.1,lq_half w false⟩,b.2 ⟨_,hw.2.1,lq_half w true⟩,?_⟩
        have := hw.2.2 (by omega)
        rw [bt_odd,bt_odd] at this
        rw [lq_half,lq_half]; exact this

/-! ### Sums over the patterns -/

/-- The sign of a bit. -/
def si (b : Bool) : ℝ := if b then -1 else 1
lemma si_xor (a b : Bool) : si (a ^^ b) = si a*si b := by cases a <;> cases b <;> norm_num [si]
lemma si_sq (a : Bool) : si a*si a = 1 := by cases a <;> norm_num [si]

open Classical in
/-- The sum over the patterns of V_{h+2}. -/
noncomputable def Sm (h : ℕ) (F : (St h → Bool) → ℝ) : ℝ := ∑ w, if okq h w then F w else 0
/-- The product of weights over the quartets. -/
noncomputable def wp {h : ℕ} (f : St h → Bool → ℝ) (w : St h → Bool) : ℝ := ∏ u, f u (w u)
/-- The weights on a half-tree. -/
def hw {h : ℕ} (i : Bool) (f : St (h+1) → Bool → ℝ) : St h → Bool → ℝ := fun u => f (co i u)

lemma wp_half {h : ℕ} (f : St (h+1) → Bool → ℝ) (w : St (h+1) → Bool) :
    wp f w = wp (hw false f) (half false w)*wp (hw true f) (half true w) := by
  rw [wp,prod_co,Fintype.prod_bool,mul_comm]; rfl

lemma sum_half {h : ℕ} (F : (St (h+1) → Bool) → ℝ) : ∑ w, F w =
    ∑ x : St h → Bool, ∑ y : St h → Bool, F fun z => cond (z 0) (y (Fin.tail z)) (x (Fin.tail z)) := by
  let e : (St (h+1) → Bool) ≃ (St h → Bool)×(St h → Bool) :=
    ⟨fun w => (half false w,half true w),fun t z => cond (z 0) (t.2 (Fin.tail z)) (t.1 (Fin.tail z)),
      fun w => half_ext fun i => by cases i <;> rfl,fun _ => rfl⟩
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]; rfl

/-- Odd height: the halves are independent. -/
lemma Sm_odd {h : ℕ} (e : h%2 = 0) (F G : (St h → Bool) → ℝ) :
    Sm (h+1) (fun w => F (half false w)*G (half true w)) = Sm h F*Sm h G := by
  classical
  rw [Sm,sum_half,Sm,Sm,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have : okq (h+1) (fun z => cond (z 0) (y (Fin.tail z)) (x (Fin.tail z))) ↔ okq h x ∧ okq h y :=
    ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,fun q => by omega⟩⟩
  show (if _ then F x*G y else 0) = _
  by_cases a : okq h x
  · by_cases b : okq h y
    · rw [ite_eq_left (this.2 ⟨a,b⟩),ite_eq_left a,ite_eq_left b]
    · rw [ite_eq_right fun t => b (this.1 t).2,ite_eq_right b,mul_zero]
  · rw [ite_eq_right fun t => a (this.1 t).1,ite_eq_right a,zero_mul]

/-- Even height: the two halves have the same value of B. -/
lemma Sm_even {h : ℕ} (e : h%2 = 1) (F G : (St h → Bool) → ℝ) :
    2*Sm (h+1) (fun w => F (half false w)*G (half true w)) = Sm h F*Sm h G+
      Sm h (fun w => F w*si (bt h w))*Sm h fun w => G w*si (bt h w) := by
  classical
  rw [Sm,sum_half,Sm,Sm,Sm,Sm,sum_mul_sum,sum_mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have : okq (h+1) (fun z => cond (z 0) (y (Fin.tail z)) (x (Fin.tail z))) ↔
      okq h x ∧ okq h y ∧ bt h x = bt h y :=
    ⟨fun t => ⟨t.1,t.2.1,t.2.2 e⟩,fun t => ⟨t.1,t.2.1,fun _ => t.2.2⟩⟩
  show 2*(if _ then F x*G y else 0) = _
  by_cases a : okq h x
  · by_cases b : okq h y
    · by_cases c : bt h x = bt h y
      · rw [ite_eq_left (this.2 ⟨a,b,c⟩),ite_eq_left a,ite_eq_left b,ite_eq_left a,ite_eq_left b,c]
        linear_combination -F x*G y*si_sq (bt h y)
      · rw [ite_eq_right fun t => c (this.1 t).2.2,ite_eq_left a,ite_eq_left b,ite_eq_left a,
          ite_eq_left b]
        have : si (bt h x)*si (bt h y) = -1 := by
          revert c
          generalize bt h x = p
          generalize bt h y = q
          cases p <;> cases q <;> simp [si]
        linear_combination -F x*G y*this
    · rw [ite_eq_right fun t => b (this.1 t).2.1,ite_eq_right b,ite_eq_right b]; ring
  · rw [ite_eq_right fun t => a (this.1 t).1,ite_eq_right a,ite_eq_right a]; ring

lemma Sm_congr {h : ℕ} {F G : (St h → Bool) → ℝ} (e : ∀ w, F w = G w) : Sm h F = Sm h G := by
  rw [show F = G from funext e]

lemma Sm_zero (F : (St 0 → Bool) → ℝ) : Sm 0 F = F (fun _ => true)+F fun _ => false := by
  let e : (St 0 → Bool) ≃ Bool := ⟨fun w => w fun _ => false,fun b _ => b,fun w => funext fun u => by
    show w _ = w u
    congr 1; funext i; exact i.elim0,fun _ => rfl⟩
  classical
  rw [Sm,← e.symm.sum_comp,Fintype.sum_bool]
  exact congrArg₂ (·+·) (ite_eq_left trivial) (ite_eq_left trivial)

/-- The number of patterns, and B is balanced. -/
lemma Sm_one (h : ℕ) : 0 < Sm h (fun _ => 1) ∧ Sm h (fun w => si (bt h w)) = 0 := by
  induction h with
  | zero => rw [Sm_zero,Sm_zero]; norm_num [bt,si]
  | succ h ih =>
    rcases Nat.mod_two_eq_zero_or_one h with e | e
    · have a := Sm_odd e (fun _ => 1) fun _ => 1
      have b := Sm_odd e (fun w => si (bt h w)) fun w => si (bt h w)
      rw [ih.2,mul_zero] at b
      constructor
      · rw [Sm_congr (G := fun _ => 1*1) fun _ => (one_mul (1:ℝ)).symm,a]; exact mul_pos ih.1 ih.1
      · rw [← b]
        refine Sm_congr fun w => ?_
        rw [bt,ite_eq_left e,si_xor]
    · have a := Sm_even e (fun _ => 1) fun _ => 1
      have b := Sm_even e (fun w => si (bt h w)) fun _ => 1
      simp only [one_mul,mul_one,ih.2,mul_zero,zero_mul,add_zero] at a b
      constructor
      · have := mul_pos ih.1 ih.1
        linarith
      · rw [← show Sm (h+1) (fun w => si (bt h (half false w))) = 0 by linarith]
        refine Sm_congr fun w => ?_
        rw [bt,ite_eq_right (by omega)]

/-- The mean over the patterns of V_{h+2}. -/
noncomputable def Em (h : ℕ) (F : (St h → Bool) → ℝ) : ℝ := Sm h F/Sm h fun _ => 1
/-- The mean of a product over the quartets. -/
noncomputable def am (h : ℕ) (f : St h → Bool → ℝ) : ℝ := Em h (wp f)
/-- The same with the sign of B. -/
noncomputable def dm (h : ℕ) (f : St h → Bool → ℝ) : ℝ := Em h fun w => wp f w*si (bt h w)

lemma Em_const (h : ℕ) (c : ℝ) : Em h (fun _ => c) = c := by
  have : Sm h (fun _ => c) = c*Sm h fun _ => 1 := by
    rw [Sm,Sm,mul_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> ring
  rw [Em,this,mul_div_cancel_right₀ _ (Sm_one h).1.ne']
lemma Em_mul (h : ℕ) (c : ℝ) (F : (St h → Bool) → ℝ) : Em h (fun w => c*F w) = c*Em h F := by
  have : Sm h (fun w => c*F w) = c*Sm h F := by
    rw [Sm,Sm,mul_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> ring
  rw [Em,this,mul_div_assoc]; rfl
lemma Em_sum {ι : Type} (s : Finset ι) (h : ℕ) (F : ι → (St h → Bool) → ℝ) :
    Em h (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, Em h (F i) := by
  have : Sm h (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, Sm h (F i) := by
    unfold Sm
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    split_ifs
    · rfl
    · exact sum_const_zero.symm
  rw [Em,this,sum_div]; rfl
lemma Em_pos {h : ℕ} {F : (St h → Bool) → ℝ} (p : ∀ w, 0 < F w) : 0 < Em h F := by
  classical
  refine div_pos ?_ (Sm_one h).1
  have n := (Sm_one h).1
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w, (if okq h w then (1:ℝ) else 0) ≠ 0 from n.ne')
  refine sum_pos' (fun x _ => ?_) ⟨w,mem_univ _,?_⟩
  · split_ifs
    · exact (p x).le
    · exact le_rfl
  · rw [ite_eq_left (by by_contra q; exact hw (ite_eq_right q))]; exact p w

lemma am_zero (f : St 0 → Bool → ℝ) :
    am 0 f = (f (fun _ => false) true+f (fun _ => false) false)/2 := by
  have : ∀ w, wp f w = f (fun _ => false) (w fun _ => false) := fun w => by
    rw [wp,Fintype.prod_eq_single fun _ => false]
    intro u hu; exact absurd (funext fun i => i.elim0) hu
  rw [am,Em,Sm_zero,Sm_zero,this,this]; norm_num
lemma dm_zero (f : St 0 → Bool → ℝ) :
    dm 0 f = (f (fun _ => false) false-f (fun _ => false) true)/2 := by
  have : ∀ w, wp f w = f (fun _ => false) (w fun _ => false) := fun w => by
    rw [wp,Fintype.prod_eq_single fun _ => false]
    intro u hu; exact absurd (funext fun i => i.elim0) hu
  rw [dm,Em,Sm_zero,Sm_zero,this,this]; norm_num [bt,si]; ring

lemma am_odd {h : ℕ} (e : h%2 = 0) (f : St (h+1) → Bool → ℝ) :
    am (h+1) f = am h (hw false f)*am h (hw true f) := by
  have a := Sm_odd e (fun _ => 1) fun _ => 1
  simp only [one_mul] at a
  rw [am,Em,Sm_congr (wp_half f),Sm_odd e,a,mul_div_mul_comm]; rfl
lemma dm_odd {h : ℕ} (e : h%2 = 0) (f : St (h+1) → Bool → ℝ) :
    dm (h+1) f = dm h (hw false f)*dm h (hw true f) := by
  have a := Sm_odd e (fun _ => 1) fun _ => 1
  simp only [one_mul] at a
  have b := Sm_odd e (fun w => wp (hw false f) w*si (bt h w)) fun w => wp (hw true f) w*si (bt h w)
  rw [dm,Em,Sm_congr (G := fun w => (wp (hw false f) (half false w)*si (bt h (half false w)))*
    (wp (hw true f) (half true w)*si (bt h (half true w)))) (fun w => by
      rw [wp_half,bt,ite_eq_left e,si_xor]; ring),b,a,mul_div_mul_comm]; rfl

lemma N_even {h : ℕ} (e : h%2 = 1) :
    2*Sm (h+1) (fun _ => 1) = Sm h (fun _ => 1)*Sm h fun _ => 1 := by
  have a := Sm_even e (fun _ => 1) fun _ => 1
  simp only [one_mul,(Sm_one h).2,mul_zero,add_zero] at a
  exact a
lemma am_even {h : ℕ} (e : h%2 = 1) (f : St (h+1) → Bool → ℝ) :
    am (h+1) f = am h (hw false f)*am h (hw true f)+dm h (hw false f)*dm h (hw true f) := by
  have a := N_even e
  have b := Sm_even e (wp (hw false f)) (wp (hw true f))
  have n := (Sm_one h).1
  have n' := (Sm_one (h+1)).1
  rw [← Sm_congr (wp_half f)] at b
  unfold am dm Em
  rw [show Sm (h+1) (fun _ => 1) = Sm h (fun _ => 1)*Sm h (fun _ => 1)/2 by linarith,
    show Sm (h+1) (wp f) = _/2 from (eq_div_iff two_ne_zero).2 ((mul_comm _ _).trans b)]
  field_simp
lemma dm_even {h : ℕ} (e : h%2 = 1) (f : St (h+1) → Bool → ℝ) :
    dm (h+1) f = dm h (hw false f)*am h (hw true f)+am h (hw false f)*dm h (hw true f) := by
  have a := N_even e
  have b := Sm_even e (fun w => wp (hw false f) w*si (bt h w)) (wp (hw true f))
  have n := (Sm_one h).1
  rw [Sm_congr (F := fun w => wp (hw false f) w*si (bt h w)*si (bt h w)) (G := wp (hw false f))
    (fun w => by rw [mul_assoc,si_sq,mul_one]),← Sm_congr (F := fun w => wp f w*si (bt (h+1) w)) (fun w => by
      rw [wp_half,bt,ite_eq_right (by omega)]; ring)] at b
  unfold am dm Em
  rw [show Sm (h+1) (fun _ => 1) = Sm h (fun _ => 1)*Sm h (fun _ => 1)/2 by linarith,
    show Sm (h+1) (fun w => wp f w*si (bt (h+1) w)) = _/2 from
      (eq_div_iff two_ne_zero).2 ((mul_comm _ _).trans b)]
  field_simp

#print axioms Vk_ok
#print axioms dm_even
end Kol.Rg
