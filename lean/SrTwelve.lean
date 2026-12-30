import SrFormal

/-! short-returns, Proposition 12: a formal tower whose lengths keep a given power of 2. -/
namespace Kol.Sr
open Finset

/-- `2^J`: the largest power of 2 that is at most βℓ/4. -/
noncomputable def qJ (β : ℝ) (x : ℕ) : ℕ := 2^Nat.log 2 ⌊β*x/4⌋₊
/-- The multiple of `2^J` nearest to 9ℓ/4, the smaller one if there are two. -/
noncomputable def zz (β : ℝ) (x : ℕ) : ℕ := qJ β x*((9*x+2*qJ β x-1)/(4*qJ β x))
/-- `E = |2z-9ℓ/2|`. -/
noncomputable def ee (β : ℝ) (x : ℕ) : ℕ := ((4*zz β x : ℤ)-9*x).natAbs/2
/-- The next length of even level. -/
noncomputable def nx (β : ℝ) (c : Bool) (x : ℕ) : ℕ :=
  if (9*x ≤ 4*zz β x ↔ c = true) then zz β x else 9*x/2-zz β x

/-- The state: a length of even level, and whether this is the present level (`true`) or the one
before (`false`). -/
noncomputable def sp (β : ℝ) (c : Bool) : ℕ × Bool → ℕ × Bool
  | (x,false) => (nx β c x,true)
  | (x,true) => (x,false)
/-- The length at a state. -/
def lv : ℕ × Bool → ℕ
  | (x,false) => 3*x/2
  | (x,true) => x

variable {β : ℝ} {x : ℕ}

lemma q_pos : 0 < qJ β x := by unfold qJ; positivity

lemma q_le (h : 4 ≤ β*x) : (qJ β x : ℝ) ≤ β*x/4 ∧ β*x/4 < 2*qJ β x := by
  have f1 : 1 ≤ ⌊β*x/4⌋₊ := Nat.le_floor (by push_cast; linarith)
  constructor
  · exact (Nat.cast_le.2 (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le (by linarith))
  · have := Nat.lt_pow_succ_log_self one_lt_two ⌊β*x/4⌋₊
    have h2 : ⌊β*x/4⌋₊+1 ≤ 2*qJ β x := by unfold qJ; rw [pow_succ] at this; omega
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h2)

lemma z_near : 4*zz β x ≤ 9*x+2*qJ β x ∧ 9*x ≤ 4*zz β x+2*qJ β x := by
  have q := q_pos (β := β) (x := x)
  have a := Nat.div_add_mod (9*x+2*qJ β x-1) (4*qJ β x)
  have b := Nat.mod_lt (9*x+2*qJ β x-1) (by omega : 0 < 4*qJ β x)
  have e : 4*zz β x = 4*qJ β x*((9*x+2*qJ β x-1)/(4*qJ β x)) := by unfold zz; ring
  omega

lemma q_quarter (h0 : β ≤ 1) (h : 4 ≤ β*x) : 4*qJ β x ≤ x := by
  have := (q_le h).1
  have x0 : (0:ℝ) ≤ x := Nat.cast_nonneg x
  have : (4*qJ β x : ℝ) ≤ x := by nlinarith
  exact_mod_cast this

lemma nx_ge (h0 : β ≤ 1) (h : 4 ≤ β*x) (e : 2 ∣ x) (c : Bool) : 2*x ≤ nx β c x := by
  have := q_quarter h0 h
  have := z_near (β := β) (x := x)
  unfold nx
  split_ifs <;> omega

lemma nx_two (h0 : β ≤ 1) (h : 4 ≤ β*x) (e : 2 ∣ x) (c : Bool) :
    4*(nx β c x : ℤ) = 9*x+sg c*|(4*zz β x : ℤ)-9*x| := by
  have := q_quarter h0 h
  have := z_near (β := β) (x := x)
  unfold nx sg
  rw [abs_eq_max_neg]
  cases c <;> simp only [Bool.false_eq_true,iff_false,iff_true,ite_false,ite_true] <;>
    split_ifs <;> omega

lemma ee_le (h : 4 ≤ β*x) : (ee β x : ℝ) ≤ β*x/4 := by
  have a : ee β x ≤ qJ β x := by
    have := z_near (β := β) (x := x)
    unfold ee; omega
  exact (Nat.cast_le.2 a).trans (q_le h).1

lemma two_ee (e : 2 ∣ x) : 2*(ee β x : ℤ) = |(4*zz β x : ℤ)-9*x| := by
  unfold ee; rw [abs_eq_max_neg]; omega

/-- The lengths of the tower. -/
noncomputable def LT (β : ℝ) (K : ℕ) : ℕ → List Bool → ℕ
  | 0, _ => 2^K
  | _+1, h => lv (run (sp β) (2^K,false) h)
/-- Its imbalances: 0 at the even levels. -/
noncomputable def ET (β : ℝ) (K m : ℕ) (h : List Bool) : ℕ :=
  if m % 2 = 1 then ee β (run (sp β) (2^K,false) h).1 else 0

lemma sp_snd (c : Bool) (p : ℕ × Bool) : (sp β c p).2 = !p.2 := by
  rcases p with ⟨x,_ | _⟩ <;> rfl

lemma run_snoc (p : ℕ × Bool) (u : List Bool) (c : Bool) :
    run (sp β) p (u++[c]) = sp β c (run (sp β) p u) := by rw [run_append]; rfl

lemma run_snd (y : ℕ) (u : List Bool) :
    (run (sp β) (y,false) u).2 = decide (u.length % 2 = 1) := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u c ih =>
    rw [run_snoc,sp_snd,ih,List.length_append,List.length_singleton]
    rcases Nat.mod_two_eq_zero_or_one u.length with h | h <;> simp [h,Nat.add_mod]

lemma reach_ge (h0 : β ≤ 1) (hb : 0 < β) {K : ℕ} (hK : 4 ≤ β*2^K) (k1 : 1 ≤ K) (u : List Bool)
    (h : Reach (LT β K) u) : 2^K ≤ (run (sp β) (2^K,false) u).1 ∧
      ((run (sp β) (2^K,false) u).2 = false → 2 ∣ (run (sp β) (2^K,false) u).1) := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨le_rfl,fun _ => dvd_pow_self 2 (by omega)⟩
  | append_singleton u c ih =>
    have r := h.of_snoc
    have i := ih r.1
    have e : 2 ∣ lv (run (sp β) (2^K,false) u) := r.2
    rw [run_snoc]
    rcases hp : run (sp β) (2^K,false) u with ⟨y,_ | _⟩
    · rw [hp] at i
      have i' : (2:ℝ)^K ≤ y := by exact_mod_cast i.1
      have y4 : 4 ≤ β*y := hK.trans (mul_le_mul_of_nonneg_left i' hb.le)
      have := nx_ge h0 y4 (i.2 rfl) c
      have i1 : 2^K ≤ y := i.1
      exact ⟨show 2^K ≤ nx β c y by omega,fun q => absurd q (by simp [sp])⟩
    · rw [hp] at i e; exact ⟨i.1,fun _ => e⟩

lemma run_drop (p : ℕ) (u : List Bool) (h : u.length % 2 = 0) :
    (run (sp β) (p,false) u.dropLast).1 = (run (sp β) (p,false) u).1 := by
  rcases List.eq_nil_or_concat' u with rfl | ⟨u,c,rfl⟩
  · rfl
  · rw [List.dropLast_concat,run_snoc]
    have q := run_snd (β := β) p u
    rw [List.length_append,List.length_singleton] at h
    rw [show u.length % 2 = 1 by omega] at q
    rcases hp : run (sp β) (p,false) u with ⟨y,_ | _⟩
    · rw [hp] at q; simp at q
    · rfl

/-- The tower satisfies (F1), (F2), (F3). -/
lemma tower_formal (h0 : β ≤ 1) (hb : 0 < β) {K : ℕ} (hK : 4 ≤ β*2^K) (k1 : 1 ≤ K) :
    Formal β (LT β K) (ET β K) := by
  have big : ∀ y : ℕ, 2^K ≤ y → 4 ≤ β*y := fun y hy =>
    hK.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) hb.le)
  have k2 : 0 < 2^K := by positivity
  refine ⟨k2,fun u h => ?_,fun u c h e => ?_,fun u h e => ?_⟩
  · have g := reach_ge h0 hb hK k1 u h
    change 0 < lv _
    rcases hp : run (sp β) (2^K,false) u with ⟨y,_ | _⟩ <;> rw [hp] at g
    · have := g.2 rfl
      have : 2^K ≤ y := g.1
      change 0 < 3*y/2; omega
    · exact k2.trans_le g.1
  · have g := reach_ge h0 hb hK k1 u h
    have q := run_snd (β := β) (2^K) u
    have dr := run_drop (β := β) (2^K) u
    change 2*((lv (run (sp β) (2^K,false) (u++[c])) : ℕ) : ℤ) =
      3*((lv (run (sp β) (2^K,false) u) : ℕ) : ℤ)+sg c*
        ((if (u.length+1) % 2 = 1 then ee β (run (sp β) (2^K,false) u.dropLast).1 else 0 : ℕ) : ℤ)
    change 2 ∣ lv (run (sp β) (2^K,false) u) at e
    rw [run_snoc]
    rcases hp : run (sp β) (2^K,false) u with ⟨y,_ | _⟩ <;> rw [hp] at g e q dr
    · have l : u.length % 2 = 0 := by
        have : ¬u.length % 2 = 1 := by simpa using q.symm
        omega
      have y2 : 2 ∣ y := g.2 rfl
      rw [ite_eq_left (by omega : (u.length+1) % 2 = 1),dr l]
      change 2*((nx β c y : ℕ) : ℤ) = 3*((3*y/2 : ℕ) : ℤ)+sg c*(ee β y : ℤ)
      have a := nx_two h0 (big y g.1) y2 c
      rw [← two_ee y2] at a
      have b : 2*((3*y/2 : ℕ) : ℤ) = 3*y := by omega
      have : 2*(2*((nx β c y : ℕ) : ℤ)) = 2*(3*((3*y/2 : ℕ) : ℤ)+sg c*(ee β y : ℤ)) := by
        linear_combination a-3*b
      exact mul_left_cancel₀ two_ne_zero this
    · have l : u.length % 2 = 1 := by simpa using q.symm
      rw [ite_eq_right (by omega : ¬(u.length+1) % 2 = 1)]
      change 2*((3*y/2 : ℕ) : ℤ) = 3*(y:ℤ)+sg c*((0:ℕ):ℤ)
      change 2 ∣ y at e
      rw [Nat.cast_zero,mul_zero]; omega
  · have g := reach_ge h0 hb hK k1 u h
    have q := run_snd (β := β) (2^K) u
    have dr := run_drop (β := β) (2^K) u
    change ((if (u.length+1) % 2 = 1 then ee β (run (sp β) (2^K,false) u.dropLast).1 else 0 : ℕ)
      : ℝ) ≤ β*(lv (run (sp β) (2^K,false) u) : ℝ)
    split_ifs with l
    · rw [dr (by omega)]
      rcases hp : run (sp β) (2^K,false) u with ⟨y,_ | _⟩ <;> rw [hp] at g q
      · have y4 := big y g.1
        have b : y ≤ 3*y/2 := by omega
        have b' : (y:ℝ) ≤ (3*y/2 : ℕ) := by exact_mod_cast b
        have := mul_le_mul_of_nonneg_left b' hb.le
        change (ee β y : ℝ) ≤ β*((3*y/2 : ℕ) : ℝ)
        linarith [ee_le y4]
      · have : u.length % 2 = 1 := by simpa using q.symm
        omega
    · rw [Nat.cast_zero]; positivity

/-! ### The exponents -/

/-- All lengths up to N levels on are divisible by `2^A`. -/
def Gd (β : ℝ) (A N : ℕ) (p : ℕ × Bool) (s : List Bool) : Prop :=
  ∀ i ≤ N, 2^A ∣ lv (run (sp β) p (s.take i))

variable {A : ℕ}

lemma Gd_zero {p : ℕ × Bool} (h : 2^A ∣ lv p) : pr 0 (Gd β A 0 p) = 1 := by
  classical
  rw [pr_zero,ite_eq_left]
  intro i _; simpa using h

lemma Gd_succ {p : ℕ × Bool} (h : 2^A ∣ lv p) (N : ℕ) : pr (N+1) (Gd β A (N+1) p) =
    (pr N (Gd β A N (sp β false p))+pr N (Gd β A N (sp β true p)))/2 := by
  rw [pr_succ]
  congr 2 <;> refine pr_congr N fun s _ => ⟨fun g i hi => g (i+1) (by omega),fun g i hi => ?_⟩ <;>
    (cases i with
      | zero => simpa using h
      | succ i => exact g i (by omega))

/-- Head and tail. -/
lemma head_tail (x : ℕ) : ∃ c, nx β c x = zz β x ∧ nx β (!c) x = 9*x/2-zz β x := by
  by_cases h : 9*x ≤ 4*zz β x
  · exact ⟨true,by simp [nx,h],by simp [nx,h]⟩
  · exact ⟨false,by simp [nx,h],by simp [nx,h]⟩

lemma head_dvd (x : ℕ) : 2^Nat.log 2 ⌊β*x/4⌋₊ ∣ zz β x := Dvd.intro _ rfl

lemma tail_dvd {u : ℕ} (h : 2^(u+1) ∣ x) :
    2^min (Nat.log 2 ⌊β*x/4⌋₊) u ∣ 9*x/2-zz β x := by
  refine Nat.dvd_sub ((pow_dvd_pow 2 (min_le_right _ _)).trans ?_)
    ((pow_dvd_pow 2 (min_le_left _ _)).trans (head_dvd x))
  obtain ⟨t,rfl⟩ := h
  exact ⟨9*t,by rw [pow_succ,show 9*(2^u*2*t) = 2*(2^u*(9*t)) by ring,Nat.mul_div_cancel_left _
    two_pos]⟩

lemma pow_min (a b : ℕ) : (2:ℝ)^A/2^min a b ≤ 2^A/2^a+2^A/2^b := by
  have p : (0:ℝ) ≤ 2^A/2^a := by positivity
  have q : (0:ℝ) ≤ 2^A/2^b := by positivity
  rcases min_choice a b with h | h <;> rw [h] <;> linarith

/-- The two terms of the bound after one step. -/
lemma terms (h0 : β ≤ 1) (hb : 0 < β) (h : (2:ℝ)^(A+4) ≤ β*x) (e : 2 ∣ x) (c : Bool) :
    (2:ℝ)^(A+4) ≤ β*nx β c x ∧ (2:ℝ)^(A+4)/(β*nx β c x) ≤ 2^(A+4)/(β*x)/2 ∧
      (2:ℝ)^A/2^Nat.log 2 ⌊β*x/4⌋₊ ≤ 2^(A+4)/(β*x)/2 := by
  have p1 : (1:ℝ) ≤ 2^A := one_le_pow₀ (by norm_num)
  have h4 : 4 ≤ β*x := by rw [pow_add] at h; linarith
  have g := (Nat.cast_le (α := ℝ)).2 (nx_ge h0 h4 e c)
  push_cast at g
  have g' := mul_le_mul_of_nonneg_left g hb.le
  have q := (q_le h4).2
  have qe : (qJ β x : ℝ) = 2^Nat.log 2 ⌊β*x/4⌋₊ := by unfold qJ; push_cast; rfl
  refine ⟨by nlinarith,?_,?_⟩
  · rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  · rw [← qe,div_div,div_le_div_iff₀ (by exact_mod_cast q_pos) (by linarith),pow_add]
    nlinarith

/-- The chance to keep `2^A`, from a length with the exponent at least u. -/
lemma keep (h0 : β ≤ 1) (hb : 0 < β) (N : ℕ) : ∀ x u : ℕ, 2^u ∣ x → (2:ℝ)^(A+4) ≤ β*x →
    1-(2^A/2^u+2^(A+4)/(β*x)) ≤ pr N (Gd β A N (x,false)) ∧
    1-(2^A/2^u+2^(A+4)/(β*x)) ≤ pr N (Gd β A N (x,true)) := by
  induction N with
  | zero =>
    intro x u hu hx
    have b0 : (0:ℝ) ≤ 2^(A+4)/(β*x) := div_nonneg (by positivity) (le_trans (by positivity) hx)
    have b1 : (0:ℝ) ≤ 2^A/2^u := by positivity
    by_cases ua : u ≤ A
    · have : (1:ℝ) ≤ 2^A/2^u := (one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) ua)
      exact ⟨by linarith [pr_nonneg 0 (Gd β A 0 (x,false))],
        by linarith [pr_nonneg 0 (Gd β A 0 (x,true))]⟩
    · obtain ⟨t,rfl⟩ := (pow_dvd_pow 2 (by omega : A+1 ≤ u)).trans hu
      rw [Gd_zero,Gd_zero]
      · constructor <;> linarith
      · exact ⟨2*t,by change 2^(A+1)*t = _; ring⟩
      · exact ⟨3*t,by
          change 3*(2^(A+1)*t)/2 = _
          rw [show 3*(2^(A+1)*t) = 2*(2^A*(3*t)) by ring,Nat.mul_div_cancel_left _ two_pos]⟩
  | succ N ih =>
    intro x u hu hx
    have b0 : (0:ℝ) ≤ 2^(A+4)/(β*x) := div_nonneg (by positivity) (le_trans (by positivity) hx)
    by_cases ua : u ≤ A
    · have : (1:ℝ) ≤ 2^A/2^u := (one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) ua)
      exact ⟨by linarith [pr_nonneg (N+1) (Gd β A (N+1) (x,false))],
        by linarith [pr_nonneg (N+1) (Gd β A (N+1) (x,true))]⟩
    have hA := (pow_dvd_pow 2 (by omega : A+1 ≤ u)).trans hu
    have e : 2 ∣ x := (dvd_pow_self 2 A.succ_ne_zero).trans hA
    constructor
    · rw [Gd_succ]
      swap
      · obtain ⟨t,rfl⟩ := hA
        exact ⟨3*t,by
          change 3*(2^(A+1)*t)/2 = _
          rw [show 3*(2^(A+1)*t) = 2*(2^A*(3*t)) by ring,Nat.mul_div_cancel_left _ two_pos]⟩
      obtain ⟨w,rfl⟩ : ∃ w, u = w+1 := ⟨u-1,by omega⟩
      obtain ⟨c,c1,c2⟩ := head_tail (β := β) x
      have T := terms (A := A) h0 hb hx e
      have h1 := (ih (nx β c x) _ (c1 ▸ head_dvd x) (T c).1).2
      have h2 := (ih (nx β (!c) x) _ (c2 ▸ tail_dvd hu) (T (!c)).1).2
      have m := pow_min (A := A) (Nat.log 2 ⌊β*x/4⌋₊) w
      have t1 := (T c).2
      have t2 := (T (!c)).2.1
      have u2 : (2:ℝ)^A/2^w = 2*(2^A/2^(w+1)) := by rw [pow_succ]; field_simp
      have sum : pr N (Gd β A N (sp β false (x,false)))+pr N (Gd β A N (sp β true (x,false))) =
          pr N (Gd β A N (nx β c x,true))+pr N (Gd β A N (nx β (!c) x,true)) := by
        cases c
        · rfl
        · exact add_comm _ _
      rw [sum]; linarith
    · rw [Gd_succ]
      swap
      · exact (pow_dvd_pow 2 A.le_succ).trans hA
      have := (ih x u hu hx).1
      change _ ≤ (pr N (Gd β A N (x,false))+pr N (Gd β A N (x,false)))/2
      linarith

/-- The start `L₀ = 2^K`: here the exponent term is not needed. -/
lemma keep_start (h0 : β ≤ 1) (hb : 0 < β) {K : ℕ} (hx : (2:ℝ)^(A+4) ≤ β*2^K) (N : ℕ) :
    1-2^(A+4)/(β*2^K) ≤ pr N (Gd β A N (2^K,false)) := by
  have hK : A+4 ≤ K := by
    have : (2:ℝ)^(A+4) ≤ 2^K := hx.trans (mul_le_of_le_one_left (by positivity) h0)
    exact (pow_le_pow_iff_right₀ (by norm_num)).1 this
  have hx' : (2:ℝ)^(A+4) ≤ β*(2^K : ℕ) := by push_cast; exact hx
  have hA : 2^(A+1) ∣ 2^K := pow_dvd_pow 2 (by omega)
  have lvd : 2^A ∣ lv (2^K,false) := by
    obtain ⟨t,ht⟩ := hA
    exact ⟨3*t,by
      change 3*2^K/2 = _
      rw [ht,show 3*(2^(A+1)*t) = 2*(2^A*(3*t)) by ring,Nat.mul_div_cancel_left _ two_pos]⟩
  cases N with
  | zero => rw [Gd_zero lvd]; exact sub_le_self _ (by positivity)
  | succ N =>
    have e : 2 ∣ 2^K := dvd_pow_self 2 (by omega)
    have p1 : (1:ℝ) ≤ 2^A := one_le_pow₀ (by norm_num)
    have h4 : 4 ≤ β*(2^K : ℕ) := by rw [pow_add] at hx'; linarith
    have jk : Nat.log 2 ⌊β*(2^K : ℕ)/4⌋₊ ≤ K-1 := by
      have a := q_quarter h0 h4
      unfold qJ at a
      have : 2^Nat.log 2 ⌊β*(2^K : ℕ)/4⌋₊ ≤ 2^K := by omega
      have b := (Nat.pow_le_pow_iff_right one_lt_two).1 this
      refine Nat.le_sub_one_of_lt (lt_of_le_of_ne b fun q => ?_)
      rw [q] at a
      have : 0 < 2^K := by positivity
      omega
    have T := terms (A := A) h0 hb hx' e
    have D : ∀ c, 2^Nat.log 2 ⌊β*(2^K : ℕ)/4⌋₊ ∣ nx β c (2^K) := fun c => by
      unfold nx
      split_ifs
      · exact head_dvd _
      · have := tail_dvd (β := β) (x := 2^K) (u := K-1) (by rw [Nat.sub_add_cancel (by omega)])
        rwa [min_eq_left jk] at this
    have one : ∀ c, 1-2^(A+4)/(β*(2^K : ℕ)) ≤ pr N (Gd β A N (nx β c (2^K),true)) := fun c => by
      have := (keep h0 hb N _ _ (D c) (T c).1).2
      linarith [(T c).2.1,(T c).2.2]
    rw [Gd_succ lvd]
    have a := one false
    have b := one true
    push_cast at a b
    change _ ≤ (pr N (Gd β A N (nx β false (2^K),true))+pr N (Gd β A N (nx β true (2^K),true)))/2
    linarith

/-- The tower without imbalances. -/
def L0 (K : ℕ) : ℕ → List Bool → ℕ
  | 0, _ => 2^K
  | m+1, h => 3*L0 K m h/2

lemma L0_pos (K m : ℕ) (h : List Bool) : 0 < L0 K m h := by
  induction m with
  | zero => exact pow_pos two_pos K
  | succ m ih => rw [L0]; omega

lemma L0_const (K m : ℕ) (h h' : List Bool) : L0 K m h = L0 K m h' := by
  induction m with
  | zero => rfl
  | succ m ih => rw [L0,L0,ih]

/-- **Proposition 12.** The probability is stated for the levels up to n+1, for every n; the bound
does not depend on n. -/
theorem prop_twelve {β : ℝ} (hb : 0 < β) (h0 : β ≤ 1) (A : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ L E, Formal β L E ∧ L 0 [] = 2^K ∧ ∀ n,
      1-(2:ℝ)^((A:ℤ)+4-K)/β ≤ pr n fun s => ∀ m ≤ n+1, 2^A ∣ Lv L s m := by
  have ex : (2:ℝ)^((A:ℤ)+4-K)/β = 2^(A+4)/(β*2^K) := by
    rw [zpow_sub₀ two_ne_zero,zpow_natCast,show (A:ℤ)+4 = (A+4 : ℕ) by push_cast; rfl,
      zpow_natCast,div_div,mul_comm β]
  rw [ex]
  by_cases h : (2:ℝ)^(A+4) ≤ β*2^K
  · have p1 : (1:ℝ) ≤ 2^A := one_le_pow₀ (by norm_num)
    refine ⟨LT β K,ET β K,tower_formal h0 hb (by rw [pow_add] at h; linarith) hK,rfl,fun n => ?_⟩
    refine (keep_start h0 hb h n).trans (pr_mono n fun s _ g m hm => ?_)
    have ak : A+4 ≤ K := by
      have : (2:ℝ)^(A+4) ≤ 2^K := h.trans (mul_le_of_le_one_left (by positivity) h0)
      exact (pow_le_pow_iff_right₀ (by norm_num)).1 this
    cases m with
    | zero => exact pow_dvd_pow 2 (by omega)
    | succ m => exact g m (by omega)
  · refine ⟨L0 K,fun _ _ => 0,⟨L0_pos K 0 [],fun u _ => L0_pos K _ u,fun u c _ e => ?_,
      fun u _ _ => ?_⟩,rfl,fun n => ?_⟩
    · rw [L0,L0_const K _ (u++[c]) u]; push_cast; omega
    · rw [Nat.cast_zero]; positivity
    · refine le_trans ?_ (pr_nonneg _ _)
      have : 1 ≤ (2:ℝ)^(A+4)/(β*2^K) := (one_le_div (by positivity)).2 (not_le.1 h).le
      linarith

end Kol.Sr
