import RgCoset

/-!
# structure/decoding-group-random-elements, §4: fixed leaves, lifts and Lemma 3

F_n(g) is the number of fixed strings of n digits and C_{n,k}(g) the number of ordered pairs of fixed
strings that split at depth k. The parameter ε in [0,∞] of the note is written q = e^{−ε} in [0,1], so
that ε = ∞ is q = 0.
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open DZ.Ray (R tl Agr cons)

variable {n : ℕ}

/-! ### Counts -/

open Classical in
/-- **F_n**: the number of fixed strings. -/
noncomputable def fx (n : ℕ) (g : Pn n) : ℕ := ∑ z : St n, if g z = z then 1 else 0
/-- Two strings split at depth k. -/
def Sp (k : ℕ) (z w : St n) : Prop := ∃ i : Fin n, i.val = k ∧ z i ≠ w i ∧ ∀ j, j < i → z j = w j
open Classical in
/-- **C_{n,k}**: the number of ordered pairs of fixed strings that split at depth k. -/
noncomputable def cx (n k : ℕ) (g : Pn n) : ℕ :=
  ∑ z : St n, ∑ w : St n, if g z = z ∧ g w = w ∧ Sp k z w then 1 else 0

lemma sum_cons {M : Type*} [AddCommMonoid M] (f : St (n+1) → M) :
    ∑ z, f z = ∑ w, f (Fin.cons false w)+∑ w, f (Fin.cons true w) := by
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => Bool).sum_comp f,Fintype.sum_prod_type,
    Fintype.sum_bool,add_comm]
  rfl

lemma Sp_cons (k : ℕ) (c d : Bool) (z w : St n) :
    Sp (k+1) (Fin.cons c z : St (n+1)) (Fin.cons d w) ↔ c = d ∧ Sp k z w := by
  constructor
  · rintro ⟨i,hi,h,hj⟩
    obtain ⟨i,rfl⟩ := Fin.eq_succ_of_ne_zero (show i ≠ 0 from fun q => by
      rw [q] at hi; exact absurd hi (by simp))
    refine ⟨hj 0 (Fin.succ_pos i),i,by simpa using hi,by simpa using h,fun j q => ?_⟩
    have := hj j.succ (Fin.succ_lt_succ_iff.2 q)
    simpa using this
  · rintro ⟨rfl,i,hi,h,hj⟩
    refine ⟨i.succ,by simp [hi],by simpa using h,fun j => ?_⟩
    refine Fin.cases (fun _ => rfl) (fun j q => ?_) j
    simpa using hj j (Fin.succ_lt_succ_iff.1 q)
lemma Sp_zero (c d : Bool) (z w : St n) : Sp 0 (Fin.cons c z : St (n+1)) (Fin.cons d w) ↔ c ≠ d := by
  constructor
  · rintro ⟨i,hi,h,-⟩
    obtain rfl : i = 0 := Fin.ext hi
    exact h
  · intro h
    exact ⟨0,rfl,h,fun j q => absurd q (Fin.not_lt_zero j)⟩

lemma Jn_eq (p : Pn n×Pn n) (c : Bool) (w : St n) :
    Jn n p (Fin.cons c w) = Fin.cons c w ↔ (if c then p.2 else p.1) w = w := by
  rw [Jn_cons]
  exact ⟨fun h => (Fin.cons_injective2 h).2,fun h => congrArg _ h⟩

/-- The fixed strings of an element with sections u, v. -/
lemma fx_J (p : Pn n×Pn n) : fx (n+1) (Jn n p) = fx n p.1+fx n p.2 := by
  classical
  unfold fx
  rw [sum_cons]
  simp only [Jn_eq]; rfl
lemma cx_J (k : ℕ) (p : Pn n×Pn n) : cx (n+1) (k+1) (Jn n p) = cx n k p.1+cx n k p.2 := by
  classical
  unfold cx
  rw [sum_cons]
  simp only [sum_cons (n := n),Jn_eq,Sp_cons]
  simp
lemma cx_Z (p : Pn n×Pn n) : cx (n+1) 0 (Jn n p) = 2*(fx n p.1*fx n p.2) := by
  classical
  unfold cx fx
  rw [sum_cons]
  simp only [sum_cons (n := n),Jn_eq,Sp_zero]
  have a : ∀ f h : St n → Prop, ∑ z, ∑ w, (if f z ∧ h w then 1 else 0) =
      (∑ z, if f z then 1 else 0)*∑ w, if h w then 1 else 0 := fun f h => by
    rw [sum_mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    by_cases q : f z <;> by_cases r : h w <;> simp [q,r]
  have b := a (fun z => p.1 z = z) fun z => p.2 z = z
  have c := a (fun z => p.2 z = z) fun z => p.1 z = z
  simp only [ne_eq,not_true_eq_false,and_false,ite_false,sum_const_zero,zero_add,add_zero,
    Bool.false_eq_true,ite_true,not_false_eq_true,and_true,Bool.true_eq_false]
  rw [two_mul]
  refine congrArg₂ (·+·) ?_ ((?_ : _ = _).trans (mul_comm _ _))
  · convert b
  · convert c

lemma fx_off {g : Pn (n+1)} (hg : g ∈ Ga (n+1)) (h : g ∉ Lk (n+1)) : fx (n+1) g = 0 := by
  classical
  unfold fx
  exact sum_eq_zero fun z _ => ite_eq_right fun e => h (Lg_of_fix hg (z := z) (congrFun e 0))
lemma cx_off {g : Pn n} (k : ℕ) (h : fx n g = 0) : cx n k g = 0 := by
  classical
  unfold fx at h
  unfold cx
  refine sum_eq_zero fun z _ => sum_eq_zero fun w _ => ite_eq_right fun e => ?_
  have := (sum_eq_zero_iff.1 h) z (mem_univ _)
  rw [ite_eq_left e.1] at this
  exact one_ne_zero this

/-- **F² = F + Σ_k C_{n,k}.** -/
theorem fx_sq : ∀ (n : ℕ) (g : Pn n), g ∈ Ga n → fx n g^2 = fx n g+∑ k ∈ range n, cx n k g
  | 0,g,_ => by
    classical
    have : fx 0 g = 1 := by
      unfold fx
      rw [sum_congr rfl fun z _ => ite_eq_left (Subsingleton.elim (g z) z)]; simp
    rw [this]; simp
  | n+1,g,hg => by
    by_cases h : g ∈ Lk (n+1)
    · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
      have a := fx_sq n p.1 (Gp.lam_fst hp)
      have b := fx_sq n p.2 (Gp.lam_fst (Gp.lam_swap hp))
      rw [sum_range_succ',cx_Z,fx_J,sum_congr rfl fun k _ => cx_J k p,sum_add_distrib]
      calc _ = fx n p.1^2+fx n p.2^2+2*(fx n p.1*fx n p.2) := by ring
        _ = _ := by rw [a,b]; ring
    · rw [fx_off hg h,sum_congr rfl fun k _ => cx_off k (fx_off hg h)]; simp

/-! ### Symmetric functions -/

lemma sg_J (n : ℕ) (c : Bool) (u : St n) : sg (n+1) (Fin.cons c u) = Fin.cons (!c) u := by
  have e : sg (n+1) = act (n+1) (eA false*(eA true)⁻¹*eA false) := by
    rw [map_mul,map_mul,map_inv]; rfl
  rw [e,← rs_ex u,← rs_cons,act_rs]
  exact (congrArg (rs (n+1)) (s_app c (ex u))).trans (rs_cons _ _ _)

/-- R(sgs) = R(g). -/
def Sy (n : ℕ) (R : Pn n → ℝ) : Prop := ∀ g, R (sg n*g*sg n) = R g

lemma sg_fix (g : Pn n) (z : St n) : (sg n*g*sg n) z = z ↔ g (sg n z) = sg n z := by
  have k : ∀ w, sg n (sg n w) = w := fun w => congrFun (congrArg DFunLike.coe (sg_sq n)) w
  show sg n (g (sg n z)) = z ↔ _
  constructor
  · intro h; rw [← k (g (sg n z)),h]
  · intro h; rw [h,k]
lemma fx_sg (g : Pn n) : fx n (sg n*g*sg n) = fx n g := by
  classical
  unfold fx
  simp only [sg_fix]
  exact Equiv.sum_comp (sg n) fun z => if g z = z then 1 else 0
lemma Sp_sg (k : ℕ) (z w : St n) : Sp k (sg n z) (sg n w) ↔ Sp k z w := by
  cases n with
  | zero => exact ⟨fun ⟨i,_⟩ => i.elim0,fun ⟨i,_⟩ => i.elim0⟩
  | succ n =>
    rw [← Fin.cons_self_tail z,← Fin.cons_self_tail w,sg_J,sg_J]
    cases k with
    | zero => rw [Sp_zero,Sp_zero]; cases z 0 <;> cases w 0 <;> simp
    | succ k => rw [Sp_cons,Sp_cons]; cases z 0 <;> cases w 0 <;> simp
lemma cx_sg (k : ℕ) (g : Pn n) : cx n k (sg n*g*sg n) = cx n k g := by
  classical
  unfold cx
  rw [← Equiv.sum_comp (sg n) fun z => ∑ w, if g z = z ∧ g w = w ∧ Sp k z w then 1 else 0]
  refine sum_congr rfl fun z _ => ?_
  rw [← Equiv.sum_comp (sg n) fun w => if g (sg n z) = sg n z ∧ g w = w ∧ Sp k (sg n z) w
    then 1 else 0]
  refine sum_congr rfl fun w _ => ?_
  have e : ((sg n*g*sg n) z = z ∧ (sg n*g*sg n) w = w ∧ Sp k z w) ↔
      (g (sg n z) = sg n z ∧ g (sg n w) = sg n w ∧ Sp k (sg n z) (sg n w)) := by
    rw [sg_fix,sg_fix,Sp_sg]
  by_cases q : g (sg n z) = sg n z ∧ g (sg n w) = sg n w ∧ Sp k (sg n z) (sg n w)
  · rw [ite_eq_left q,ite_eq_left (e.2 q)]
  · rw [ite_eq_right q,ite_eq_right fun r => q (e.1 r)]

lemma Ex_conj (f : Pn n → ℝ) : Ex n (fun g => f (sg n*g*sg n)) = Ex n f := by
  have k := sg_sq n
  unfold Ex
  congr 1
  have m : ∀ g ∈ Gf n, sg n*g*sg n ∈ Gf n := fun g hg =>
    mem_Gf.2 (mul_mem (mul_mem (sg_mem n) (mem_Gf.1 hg)) (sg_mem n))
  have i : ∀ g ∈ Gf n, sg n*(sg n*g*sg n)*sg n = g := fun g _ => by
    calc _ = (sg n*sg n)*g*(sg n*sg n) := by group
      _ = _ := by rw [k]; group
  exact sum_nbij' (fun g => sg n*g*sg n) (fun g => sg n*g*sg n) m m i i fun g _ => rfl

/-! ### Lemma 3 -/

/-- The functions of the note: symmetric, and zero off L (as F is). -/
structure Ok (n : ℕ) (R : Pn n → ℝ) : Prop where
  sy : Sy n R
  off : ∀ g ∉ Lk n, R g = 0

/-- The means of the joins of symmetric functions. -/
lemma Ex_joS {R S : Pn n → ℝ} (hR : ∀ g ∉ Lk n, R g = 0) (hS : Sy n S) :
    Ex (n+1) (jo R S) = Ex n (fun g => hat n R g*hat n S g)/2 := by
  have h2 : ∀ (g : Pn n), ∀ m ∈ Nk n, hat n S (g*m) = hat n S g := fun g m hm => hat_coset S g hm
  rw [Ex_jo R S hR,Ex_hat R (hat n S) h2]
  congr 1
  refine Ex_congr fun g hg => ?_
  by_cases q : g ∈ Lk n
  · rw [hat_sym S hS q]
  · rw [hR g q,zero_mul,zero_mul]
lemma Ex_jo' (R S : Pn (n+1) → ℝ) : Ex (n+2) (jo S R) = Ex (n+2) (jo R S) := by
  rw [← Ex_conj (jo R S)]
  exact Ex_congr fun g _ => jo_sg R S g

/-- The weight q^F, for q = e^{−ε}. -/
noncomputable def qf (n : ℕ) (q : ℝ) (g : Pn n) : ℝ := q^fx n g
/-- 1 − q^F. -/
noncomputable def wf (n : ℕ) (q : ℝ) (g : Pn n) : ℝ := 1-qf n q g
/-- **h_n = E[1 − q^F]**; for q = 0 this is Pr(F_n > 0). -/
noncomputable def hh (n : ℕ) (q : ℝ) : ℝ := Ex n (wf n q)
/-- **Φ_n**: the conditional mean of 1 − q^F. -/
noncomputable def Ph (n : ℕ) (q : ℝ) (g : Pn n) : ℝ := hat n (wf n q) g

/-- **The lift** R⁺. -/
noncomputable def lift (n : ℕ) (q : ℝ) (R : Pn n → ℝ) (w : Pn (n+1)) : ℝ :=
  jo R (qf n q) w+jo (qf n q) R w

lemma qf_sg (q : ℝ) : Sy n (qf n q) := fun g => by unfold qf; rw [fx_sg]
lemma wf_sg (q : ℝ) : Sy n (wf n q) := fun g => by unfold wf; rw [qf_sg q g]
lemma qf_01 {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (g : Pn n) : 0 ≤ qf n q g ∧ qf n q g ≤ 1 :=
  ⟨pow_nonneg h0 _,pow_le_one₀ h0 h1⟩
lemma wf_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (g : Pn n) : 0 ≤ wf n q g :=
  sub_nonneg.2 (qf_01 h0 h1 g).2
lemma wf_off (q : ℝ) {g : Pn (n+1)} (hg : g ∈ Ga (n+1)) (h : g ∉ Lk (n+1)) : wf (n+1) q g = 0 := by
  unfold wf qf; rw [fx_off hg h,pow_zero,sub_self]

/-- Only the values on Γ count. -/
lemma jo_congr {R R' S S' : Pn n → ℝ} (h : ∀ g ∈ Ga n, R g = R' g) (h' : ∀ g ∈ Ga n, S g = S' g)
    (w : Pn (n+1)) : jo R S w = jo R' S' w := by
  unfold jo
  refine sum_congr rfl fun p hp => ?_
  have b : p.2 ∈ Ga n := Gp.lam_fst (Gp.lam_swap (mem_Lf.1 hp))
  rw [h _ (Gp.lam_fst (mem_Lf.1 hp)),h' _ b]

open Classical in
/-- A function cut off outside L. -/
noncomputable def cut (R : Pn n → ℝ) (g : Pn n) : ℝ := if g ∈ Lk n then R g else 0

/-- R vanishes on Γ off L. -/
def Van (n : ℕ) (R : Pn n → ℝ) : Prop := ∀ g ∈ Ga n, g ∉ Lk n → R g = 0
lemma cut_eq {R : Pn n → ℝ} (h : Van n R) : ∀ g ∈ Ga n, R g = cut R g := fun g hg => by
  unfold cut
  by_cases q : g ∈ Lk n
  · rw [ite_eq_left q]
  · rw [ite_eq_right q,h g hg q]
lemma cut_off (R : Pn n → ℝ) : ∀ g ∉ Lk n, cut R g = 0 := fun _ hg => ite_eq_right hg

lemma Ex_joV {R S : Pn n → ℝ} (hR : Van n R) (hS : Sy n S) :
    Ex (n+1) (jo R S) = Ex n (fun g => hat n R g*hat n S g)/2 := by
  rw [Ex_congr fun g _ => jo_congr (cut_eq hR) (fun _ _ => rfl) g,Ex_joS (cut_off R) hS]
  congr 1
  exact Ex_congr fun g hg => by rw [hat_congr hg (cut_eq hR)]
lemma hat_leftV {R : Pn (n+1) → ℝ} (hR : Van (n+1) R) {w : Pn (n+2)} (hw : w ∈ Ga (n+2)) :
    hat (n+2) (jo R fun _ => 1) w = 2*Ex (n+1) R*Ei (n+1) w := by
  rw [hat_congr hw fun g _ => jo_congr (cut_eq hR) (fun _ _ => rfl) g,hat_left _ (cut_off R),
    ← Ex_congr (cut_eq hR)]

/-- 𝓔 as a join. -/
lemma Ei_jo (w : Pn (n+1)) : Ei n w = jo (cut fun _ => 1) (fun _ => 1) w := by
  by_cases hw : w ∈ Lk (n+1)
  · obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_Lg.1 hw
    rw [jo_J _ _ h,mul_one]
    by_cases hu : u ∈ Lk n
    · rw [Ei_J h hu]; exact (ite_eq_left hu).symm
    · rw [Ei_J' hu]; exact (ite_eq_right hu).symm
  · rw [Ei_off hw,jo_off _ _ hw]
lemma Ei_jo' (w : Pn (n+2)) : Ei (n+1) w = jo (fun _ => 1) (cut fun _ => 1) w := by
  by_cases hw : w ∈ Lk (n+2)
  · obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_Lg.1 hw
    rw [jo_J _ _ h,one_mul]
    by_cases hu : u ∈ Lk (n+1)
    · rw [Ei_J h hu]; exact (ite_eq_left (La_Lk h hu)).symm
    · rw [Ei_J' hu]; exact (ite_eq_right fun q => hu (La_Lk (Gp.lam_swap h) q)).symm
  · rw [Ei_off hw,jo_off _ _ hw]
lemma Ei_sg (w : Pn (n+2)) : Ei (n+1) (sg (n+2)*w*sg (n+2)) = Ei (n+1) w := by
  rw [Ei_jo,← jo_sg,← Ei_jo']

/-- The conditional mean and the conjugation by s. -/
lemma hat_conj (f : Pn n → ℝ) (w : Pn n) :
    hat n (fun g => f (sg n*g*sg n)) w = hat n f (sg n*w*sg n) := by
  have k := sg_sq n
  unfold hat
  congr 1
  have m : ∀ g ∈ Nf n, sg n*g*sg n ∈ Nf n := fun g hg => by
    have := Nk_conj (sg_mem n) (mem_Nf.1 hg)
    rw [sg_inv] at this; exact mem_Nf.2 this
  generalize sg n = s at k m
  have i : ∀ g ∈ Nf n, s*(s*g*s)*s = g := fun g _ => by
    calc _ = (s*s)*g*(s*s) := by group
      _ = _ := by rw [k]; group
  refine sum_nbij' (fun g => s*g*s) (fun g => s*g*s) m m i i fun g _ => congrArg f ?_
  calc s*(w*g)*s = s*w*1*g*s := by group
    _ = _ := by rw [← k]; group

lemma hat_rightV {R : Pn (n+1) → ℝ} (hR : Van (n+1) R) {w : Pn (n+2)} (hw : w ∈ Ga (n+2)) :
    hat (n+2) (jo (fun _ => 1) R) w = 2*Ex (n+1) R*Ei (n+1) w := by
  have hs : sg (n+2)*w*sg (n+2) ∈ Ga (n+2) := mul_mem (mul_mem (sg_mem _) hw) (sg_mem _)
  rw [← Ei_sg,← hat_leftV hR hs,← hat_conj]
  exact hat_congr hw fun g _ => jo_sg R (fun _ => 1) g

lemma hat_wf (q : ℝ) (g : Pn n) : hat n (qf n q) g = 1-Ph n q g := by
  have := hat_sub (fun _ => 1) (qf n q) g
  rw [hat_const] at this
  have e : Ph n q g = 1-hat n (qf n q) g := this
  rw [e,sub_sub_cancel]

/-- **Lemma 3(a)**: E R⁺ = E R − E[R̂Φ]. -/
theorem lift_mean (q : ℝ) {R : Pn (n+1) → ℝ} (hR : Van (n+1) R) :
    Ex (n+2) (lift (n+1) q R) = Ex (n+1) R-Ex (n+1) fun g => hat (n+1) R g*Ph (n+1) q g := by
  unfold lift
  rw [Ex_add,Ex_jo' R (qf (n+1) q),Ex_joV hR (qf_sg q),add_halves]
  rw [Ex_congr (f' := fun g => hat (n+1) R g-hat (n+1) R g*Ph (n+1) q g) fun g _ => by
    rw [hat_wf]; ring]
  rw [Ex_sub,Ex_hat_one]

lemma jo_nonneg {R S : Pn n → ℝ} (h : ∀ g ∈ Ga n, 0 ≤ R g) (h' : ∀ g ∈ Ga n, 0 ≤ S g)
    (w : Pn (n+1)) : 0 ≤ jo R S w := sum_nonneg fun p hp => by
  split_ifs
  · exact mul_nonneg (h _ (Gp.lam_fst (mem_Lf.1 hp)))
      (h' _ (Gp.lam_fst (Gp.lam_swap (mem_Lf.1 hp))))
  · exact le_rfl
lemma jo_mono {R R' S S' : Pn n → ℝ} (h : ∀ g ∈ Ga n, 0 ≤ R g) (h' : ∀ g ∈ Ga n, 0 ≤ S g)
    (l : ∀ g ∈ Ga n, R g ≤ R' g) (l' : ∀ g ∈ Ga n, S g ≤ S' g) (w : Pn (n+1)) :
    jo R S w ≤ jo R' S' w := sum_le_sum fun p hp => by
  have a := Gp.lam_fst (mem_Lf.1 hp)
  have b := Gp.lam_fst (Gp.lam_swap (mem_Lf.1 hp))
  split_ifs
  · exact mul_le_mul (l _ a) (l' _ b) (h' _ b) ((h _ a).trans (l _ a))
  · exact le_rfl

/-- **Lemma 3(b)**: the conditional mean of R⁺ is at most 4·E R on 𝓔 and 0 elsewhere. -/
theorem lift_hat {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {R : Pn (n+1) → ℝ} (hR : Van (n+1) R)
    (hp : ∀ g ∈ Ga (n+1), 0 ≤ R g) {w : Pn (n+2)} (hw : w ∈ Ga (n+2)) :
    hat (n+2) (lift (n+1) q R) w ≤ 4*Ex (n+1) R*Ei (n+1) w := by
  have a := hat_leftV hR hw
  have b := hat_rightV hR hw
  have c : hat (n+2) (lift (n+1) q R) w ≤ hat (n+2) (jo R fun _ => 1) w+
      hat (n+2) (jo (fun _ => 1) R) w := by
    rw [← hat_add]
    refine hat_mono hw fun g _ => ?_
    exact add_le_add
      (jo_mono hp (fun g _ => (qf_01 h0 h1 g).1) (fun _ _ => le_rfl) (fun g _ => (qf_01 h0 h1 g).2) g)
      (jo_mono (fun g _ => (qf_01 h0 h1 g).1) hp (fun g _ => (qf_01 h0 h1 g).2) (fun _ _ => le_rfl) g)
  rw [a,b] at c
  linarith
/-- Lemma 3(b), the case ε = 0. -/
theorem lift_hat_one {R : Pn (n+1) → ℝ} (hR : Van (n+1) R) {w : Pn (n+2)} (hw : w ∈ Ga (n+2)) :
    hat (n+2) (lift (n+1) 1 R) w = 4*Ex (n+1) R*Ei (n+1) w := by
  have e : ∀ g : Pn (n+1), qf (n+1) 1 g = 1 := fun g => one_pow _
  unfold lift
  rw [hat_add,hat_congr hw fun g _ => jo_congr (fun _ _ => rfl) (fun g _ => e g) g,
    hat_congr (f := jo (qf (n+1) 1) R) hw fun g _ => jo_congr (fun g _ => e g) (fun _ _ => rfl) g,
    hat_leftV hR hw,hat_rightV hR hw]
  ring

lemma wf_V (q : ℝ) : Van (n+1) (wf (n+1) q) := fun _ hg h => wf_off q hg h

/-- 1 − q^F at an element with given sections. -/
lemma wf_jo (q : ℝ) {w : Pn (n+1)} (hw : w ∈ Ga (n+1)) : wf (n+1) q w =
    jo (wf n q) (fun _ => 1) w+jo (fun _ => 1) (wf n q) w-jo (wf n q) (wf n q) w := by
  by_cases h : w ∈ Lk (n+1)
  · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
    rw [jo_J _ _ hp,jo_J _ _ hp,jo_J _ _ hp]
    unfold wf qf
    rw [fx_J,pow_add]; ring
  · rw [wf_off q hw h,jo_off _ _ h,jo_off _ _ h,jo_off _ _ h]; ring

/-- **Lemma 3(c)**: h_{j+1} = h_j − ½E[Φ_j²]. -/
theorem hh_step (n : ℕ) (q : ℝ) :
    hh (n+2) q = hh (n+1) q-Ex (n+1) (fun g => Ph (n+1) q g^2)/2 := by
  unfold hh
  rw [Ex_congr fun g hg => wf_jo q hg,Ex_sub,Ex_add,Ex_jo' (wf (n+1) q) fun _ => 1,
    Ex_joV (wf_V q) (fun _ => rfl),Ex_joV (wf_V q) (wf_sg q),add_halves]
  congr 1
  · rw [Ex_congr (f' := hat (n+1) (wf (n+1) q)) fun g _ => by rw [hat_const,mul_one],Ex_hat_one]
  · congr 1
    exact Ex_congr fun g _ => (sq _).symm
/-- **Lemma 3(c)**: Φ_{j+1} ≤ 4h_j·1_𝓔. -/
theorem Ph_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {w : Pn (n+2)} (hw : w ∈ Ga (n+2)) :
    Ph (n+2) q w ≤ 4*hh (n+1) q*Ei (n+1) w := by
  have a := hat_leftV (wf_V (n := n) q) hw
  have b := hat_rightV (wf_V (n := n) q) hw
  have c : Ph (n+2) q w ≤ hat (n+2) (jo (wf (n+1) q) fun _ => 1) w+
      hat (n+2) (jo (fun _ => 1) (wf (n+1) q)) w := by
    rw [← hat_add]
    refine hat_mono hw fun g hg => ?_
    rw [wf_jo q hg]
    exact sub_le_self _ (jo_nonneg (fun g _ => wf_nonneg h0 h1 g) (fun g _ => wf_nonneg h0 h1 g) g)
  rw [a,b] at c
  unfold hh
  linarith

/-- F q^F and C_k q^F. -/
noncomputable def Mf (n : ℕ) (q : ℝ) (g : Pn n) : ℝ := fx n g*q^fx n g
noncomputable def Cf (n k : ℕ) (q : ℝ) (g : Pn n) : ℝ := cx n k g*q^fx n g
lemma Mf_V (q : ℝ) : Van (n+1) (Mf (n+1) q) := fun _ hg h => by
  unfold Mf; rw [fx_off hg h]; simp
lemma Cf_V (k : ℕ) (q : ℝ) : Van (n+1) (Cf (n+1) k q) := fun _ hg h => by
  unfold Cf; rw [cx_off k (fx_off hg h)]; simp
lemma Mf_sg (q : ℝ) : Sy n (Mf n q) := fun g => by unfold Mf; rw [fx_sg]
lemma Cf_sg (k : ℕ) (q : ℝ) : Sy n (Cf n k q) := fun g => by unfold Cf; rw [cx_sg,fx_sg]

lemma lift_J (q : ℝ) (R : Pn n → ℝ) {p : Pn n×Pn n} (h : p ∈ La n) :
    lift n q R (Jn n p) = R p.1*qf n q p.2+qf n q p.1*R p.2 := by
  unfold lift; rw [jo_J _ _ h,jo_J _ _ h]
lemma lift_off (q : ℝ) (R : Pn n → ℝ) {w : Pn (n+1)} (h : w ∉ Lk (n+1)) : lift n q R w = 0 := by
  unfold lift; rw [jo_off _ _ h,jo_off _ _ h,add_zero]

/-- **Lemma 3(d)**: Fq^F is the lift of Fq^F. -/
theorem Mf_lift (q : ℝ) {w : Pn (n+1)} (hw : w ∈ Ga (n+1)) :
    Mf (n+1) q w = lift n q (Mf n q) w := by
  by_cases h : w ∈ Lk (n+1)
  · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
    rw [lift_J _ _ hp]
    unfold Mf qf
    rw [fx_J,pow_add]; push_cast; ring
  · rw [Mf_V q w hw h,lift_off _ _ h]
/-- **Lemma 3(d)**: C_{k+1}q^F is the lift of C_kq^F. -/
theorem Cf_lift (k : ℕ) (q : ℝ) {w : Pn (n+1)} (hw : w ∈ Ga (n+1)) :
    Cf (n+1) (k+1) q w = lift n q (Cf n k q) w := by
  by_cases h : w ∈ Lk (n+1)
  · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
    rw [lift_J _ _ hp]
    unfold Cf qf
    rw [fx_J,cx_J,pow_add]; push_cast; ring
  · rw [Cf_V _ q w hw h,lift_off _ _ h]
/-- **Lemma 3(d)**: E[C_{j+1,0}q^F] = E[M̂_j²]. -/
theorem Cf_zero (n : ℕ) (q : ℝ) :
    Ex (n+2) (Cf (n+2) 0 q) = Ex (n+1) fun g => hat (n+1) (Mf (n+1) q) g^2 := by
  have e : ∀ w ∈ Ga (n+2), Cf (n+2) 0 q w = 2*jo (Mf (n+1) q) (Mf (n+1) q) w := fun w hw => by
    by_cases h : w ∈ Lk (n+2)
    · obtain ⟨p,hp,rfl⟩ := mem_Lg.1 h
      rw [jo_J _ _ hp]
      unfold Cf Mf
      rw [fx_J,cx_Z,pow_add]; push_cast; ring
    · rw [Cf_V _ q w hw h,jo_off _ _ h,mul_zero]
  rw [Ex_congr e,Ex_mul,Ex_joV (Mf_V q) (Mf_sg q)]
  rw [Ex_congr (f' := fun g => hat (n+1) (Mf (n+1) q) g*hat (n+1) (Mf (n+1) q) g) fun g _ => sq _]
  ring

#print axioms lift_mean
#print axioms lift_hat
#print axioms hh_step
#print axioms Cf_zero
end Kol.Rg
