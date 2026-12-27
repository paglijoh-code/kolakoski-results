import LcBase

/-! local-comparison, §6: the rules (6.1) and Propositions 6.1 and 6.2. -/
namespace Kol.Lc
variable {f : Ray → ℝ} {n : ℕ} {u w y : Ray}

/-- The inverse of g_c, by (2.3). -/
def gi (c : Bool) (y : Ray) : Ray := C (g c (C y))
@[simp] lemma g_gi (c : Bool) (y : Ray) : g c (gi c y) = y := g_inv c y
@[simp] lemma gi_g (c : Bool) (y : Ray) : gi c (g c y) = y := inv_g c y
lemma gi_eq {c : Bool} (h : g c y = w) : gi c w = y := by rw [← h,gi_g]
@[simp] lemma gi1f (u : Ray) : gi false (co false u) = co true (gi true u) := gi_eq (by simp)
@[simp] lemma gi1t (u : Ray) : gi false (co true u) = co false (gi false u) := gi_eq (by simp)
@[simp] lemma gi2f (u : Ray) : gi true (co false u) = co true (gi true (gi true u)) := gi_eq (by simp)
@[simp] lemma gi2t (u : Ray) : gi true (co true u) = co false (gi false (gi false u)) :=
  gi_eq (by simp)

lemma a_eq (y : Ray) : a y = gi false (g true y) := rfl

/-- ι = Cg₁. -/
def iot (y : Ray) : Ray := C (g false y)
/-- a⁻¹ = g₂⁻¹g₁. -/
def ai (y : Ray) : Ray := gi true (g false y)
lemma a_ai (y : Ray) : a (ai y) = y := by simp [a_eq,ai]
lemma ai_a (y : Ray) : ai (a y) = y := by simp [a_eq,ai]
@[simp] lemma aif (u : Ray) : ai (co false u) = co false (gi false u) := by simp [ai]
@[simp] lemma ait (u : Ray) : ai (co true u) = co true (gi true u) := by simp [ai]

/-- **(6.1).** -/
theorem rules (u y : Ray) : a (co false u) = co false (g false u) ∧
    a (co true u) = co true (g true u) ∧ iot (iot y) = y ∧ iot (co false u) = co false (iot u) ∧
    iot (co true u) = co true (C (g true u)) ∧ iot (a (iot y)) = ai y := by
  refine ⟨af u,at' u,inv_g false y,by simp [iot],by simp [iot],?_⟩
  -- ι a ι = C g₁ g₁⁻¹ g₂ C g₁ = C g₂ C g₁
  unfold iot; rw [a_eq,g_gi]; rfl

/-- b = g₂g₁⁻¹ and its inverse. -/
def bb (y : Ray) : Ray := g true (gi false y)
def bi (y : Ray) : Ray := g false (gi true y)
lemma bb_bi (y : Ray) : bb (bi y) = y := by simp [bb,bi]
@[simp] lemma bbf (u : Ray) : bb (co false u) = co false (g true u) := by simp [bb]
@[simp] lemma bbt (u : Ray) : bb (co true u) = co true (g false u) := by simp [bb]
@[simp] lemma bi_f (u : Ray) : bi (co false u) = co false (gi true u) := by simp [bi]
@[simp] lemma bi_t (u : Ray) : bi (co true u) = co true (gi false u) := by simp [bi]

/-- ρ = ab⁻¹a, r = ρ², t = (ba⁻¹b)². -/
def rh (y : Ray) : Ray := a (bi (a y))
def rr (y : Ray) : Ray := rh (rh y)
def tt (y : Ray) : Ray := bb (ai (bb (bb (ai (bb y)))))
/-- σ = g₁g₂⁻¹g₁. -/
def sg (y : Ray) : Ray := g false (gi true (g false y))

lemma sg_sg (y : Ray) : sg (sg y) = y := by
  rcases split y with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;> simp [sg]
lemma rhf (u : Ray) : rh (co false u) = co false (sg u) := by simp [rh,sg]
/-- r fixes the rays that begin with 1, t those that begin with 2. -/
lemma rr_one (u : Ray) : rr (co false u) = co false u := by rw [rr,rhf,rhf,sg_sg]
lemma tt_two (u : Ray) : tt (co true u) = co true u := by
  have h (v : Ray) : bb (ai (bb (co true v))) = co true (sg v) := by simp [sg]
  rw [tt,h,h,sg_sg]
lemma tt_one (u : Ray) : ∃ v, tt (co false u) = co false v := ⟨_,by simp [tt]; rfl⟩
lemma rr_two (u : Ray) : ∃ v, rr (co true u) = co true v := ⟨_,by simp [rr,rh]; rfl⟩

/-- **Proposition 6.1.** An identity for all functions on rays. -/
theorem proposition_six_one (f : Ray → ℝ) (w : Ray) :
    f w-f (rr w)-f (tt w)+f (rr (tt w)) = 0 := by
  rcases split w with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · obtain ⟨v,hv⟩ := tt_one u
    rw [rr_one,hv,rr_one]; ring
  · rw [tt_two]; ring

/-- P_f(w) = f(w) − f(dw) + f(b⁻¹aw). -/
noncomputable def Pf (f : Ray → ℝ) (w : Ray) : ℝ := f w-f (dd w)+f (bi (a w))

lemma dd_eq (y : Ray) : dd y = gi true (g false (g false y)) := rfl

lemma Pf_T (f : Ray → ℝ) (u : Ray) : Pf (T f) (co false u) = 0 := by
  have e : dd (co false u) = co true (ai u) := by rw [dd_eq]; simp [ai]
  have e' : bi (a (co false u)) = co false (ai u) := by simp [ai]
  have t0 (v : Ray) : T f (co false v) = f v := rfl
  have t1 (v : Ray) : T f (co true v) = f v+f (a v) := rfl
  rw [Pf,e,e',t0,t1,t0,a_ai]; ring

/-- (6.4) for f = Tf′ with any f′. -/
theorem six_four (f : Ray → ℝ) (w : Ray) :
    Pf (T f) w+Pf (T f) (rh w) = Pf (T f) (tt w)+Pf (T f) (rh (tt w)) := by
  rcases split w with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · obtain ⟨v,hv⟩ := tt_one u
    rw [hv,rhf,rhf,Pf_T,Pf_T,Pf_T,Pf_T]
  · rw [tt_two]

/-- **Proposition 6.2**, (6.4) for the lengths S_n, n ≥ 1. -/
theorem proposition_six_two (n : ℕ) (w : Ray) :
    Pf (fun y => Sx (n+1) y) w+Pf (fun y => Sx (n+1) y) (rh w) =
      Pf (fun y => Sx (n+1) y) (tt w)+Pf (fun y => Sx (n+1) y) (rh (tt w)) := by
  have e : (fun y => (Sx (n+1) y : ℝ)) = S (fun _ => 1) n := by funext y; exact Sx_eq n y
  rw [e]
  cases n with
  | zero => simp [Pf,S]
  | succ n => exact six_four _ w

/-- The mass function of the example: 2 on the rays that begin with 1111, and 1 elsewhere. -/
noncomputable def exf (y : Ray) : ℝ :=
  if y 0 = false ∧ y 1 = false ∧ y 2 = false ∧ y 3 = false then 2 else 1

lemma exf_co (i j k l : Bool) (u : Ray) : exf (co i (co j (co k (co l u)))) =
    if i = false ∧ j = false ∧ k = false ∧ l = false then 2 else 1 := rfl

lemma exf_mass : Mass exf where
  pos y := by unfold exf; split_ifs <;> norm_num
  refl y := by
    rcases split y with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · rcases split u with ⟨u,rfl⟩ | ⟨u,rfl⟩
      · rcases split u with ⟨u,rfl⟩ | ⟨u,rfl⟩
        · rcases split u with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;> simp [exf,co]
        · simp [exf,co]
      · simp [exf,co]
    · simp [exf,co]

/-- **Proposition 6.2**, the example: (6.4) fails for some mass function. -/
theorem six_four_fails : ∃ f, Mass f ∧ ∃ w,
    Pf f w+Pf f (rh w) = 3 ∧ Pf f (tt w)+Pf f (rh (tt w)) = 2 :=
  ⟨exf,exf_mass,co false (co false (co false (co false fun _ => false))),by
    constructor <;> simp [Pf,dd_eq,rh,tt,exf,co] <;> norm_num⟩

end Kol.Lc
#print axioms Kol.Lc.rules
#print axioms Kol.Lc.proposition_six_one
#print axioms Kol.Lc.proposition_six_two
#print axioms Kol.Lc.six_four_fails
