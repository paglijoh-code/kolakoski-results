import CaTwo
import RmWin
import Mathlib.Analysis.Complex.ExponentialBounds

/-! structure/cut-averages: the value 0.036 in Theorem 2, and Theorem 3 with the value 12/25. -/
namespace Kol.Ca
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl gi cp nm LL SS Sg Sg_congr Sg_mono Sg_add Sg_mul Sg_const Sg_snoc)
open Real (log)

/-! ### Two letters -/

lemma J1_two : J1 2 = (13*log 2-5*log 5)/9 := by
  obtain ⟨a1,a2,a3,a4,-⟩ := two_letters
  have e1 : jt (4/9) (1/9) = (4/9*log (8/5)+1/9*log (2/5))/2 := by rw [jt,ll,ll]; norm_num
  have e2 : jt (2/9) (2/9) = 0 := by rw [jt,ll]; norm_num
  have l1 : log (8/5) = 3*log 2-log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  have l2 : log (2/5) = log 2-log 5 := Real.log_div (by norm_num) (by norm_num)
  rw [J1,js_eq sg_pos fun w => sg_pos _]
  simp only [Sg,J,List.map_cons,List.map_nil,Bool.not_true,Bool.not_false,a1,a2,a3,a4,e2]
  rw [jt_comm (1/9),e1,l1,l2]; ring
lemma J2_two : J2 2 = Dl := by
  obtain ⟨-,-,-,-,a1,a2,a3,a4⟩ := two_letters
  have e1 : jt (1/6) (2/6) = (1/6*log (2/3)+2/6*log (4/3))/2 := by rw [jt,ll,ll]; norm_num
  have l1 : log (4/3) = 2*log 2-log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  have l2 : log (2/3) = log 2-log 3 := Real.log_div (by norm_num) (by norm_num)
  rw [J2,js_eq nu_pos fun w => nu_pos _]
  simp only [Sg,J,List.map_cons,List.map_nil,Bool.not_true,Bool.not_false,a1,a2,a3,a4]
  rw [jt_comm (2/6),e1,l1,l2,Dl_eq]; ring
/-- (3.4): B₂ = (5/2)Δ-J_{1,2} < 0.03451. -/
theorem B_two : Bm 2 = 5/2*Dl-(13*log 2-5*log 5)/9 ∧ Bm 2 < 0.03451 := by
  have e : Bm 2 = 5/2*Dl-(13*log 2-5*log 5)/9 := by rw [Bm,J1_two,J2_two]; ring
  refine ⟨e,?_⟩
  rw [e,Dl_eq]
  have := Real.log_two_lt_d9; have := Real.log_three_gt_d9; have := Real.log_five_lt_d9
  norm_num at *; linarith
/-- The largest shares on two letters: u₂ = 2/3 and a₂ = 4/5. -/
lemma shares_two (w : List Bool) (h : w.length = 2) :
    nu w/(nu w+nu (J w)) ≤ 2/3 ∧ sg w/(sg w+sg (J w)) ≤ 4/5 := by
  obtain ⟨b1,b2,b3,b4,a1,a2,a3,a4⟩ := two_letters
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.1 h
  cases a <;> cases b <;>
    simp only [J,List.map_cons,List.map_nil,Bool.not_true,Bool.not_false,a1,a2,a3,a4,b1,b2,b3,b4] <;>
    norm_num
/-- **Theorem 2 at m = 2, by hand**: ν_s < 0.036. -/
theorem nus_lt : nus < 0.036 := by
  have h := theorem_two 1 (u := 2/3) (a := 4/5) (by norm_num) (by norm_num)
    (fun w hw => (shares_two w hw).1) (fun w hw => (shares_two w hw).2)
  refine lt_of_le_of_lt h ?_
  have l1 : log (1/(2/3)) = log 3-log 2 := by
    rw [one_div_div,Real.log_div (by norm_num) (by norm_num)]
  have l2 : log (1/(4/5)) = log 5-2*log 2 := by
    rw [one_div_div,Real.log_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,
      Real.log_pow]; norm_num
  have := Real.log_two_lt_d9; have := Real.log_three_gt_d9; have := Real.log_five_gt_d9
  have b := B_two.2
  change Bm 2/_ < _
  rw [l1,l2,div_lt_iff₀ (by norm_num at *; linarith)]
  norm_num at *; linarith

/-! ### The two pairs of laws of Theorem 3 -/

/-- ν[1w] = (σ[w]+σ[g₁w])/6. -/
noncomputable def Pw (w : List Bool) : ℝ := nu (false::w)
/-- ν[C(1w)] = (ν[Cw]+ν[g₂Cw])/3. -/
noncomputable def Qw (w : List Bool) : ℝ := nu (J (false::w))
/-- σ[g₁w]. -/
noncomputable def Yw (w : List Bool) : ℝ := sg (g false w)
lemma Pw_pos (w) : 0 < Pw w := nu_pos _
lemma Qw_pos (w) : 0 < Qw w := nu_pos _
lemma Yw_pos (w) : 0 < Yw w := sg_pos _
lemma Pw_eq (w) : Pw w = (sg w+Yw w)/6 := by rw [Pw,nu_false,Yw]
lemma Qw_eq (w) : Qw w = (nu (J w)+nu (g true (J w)))/3 := by
  rw [Qw,J_cons,Bool.not_false,nu_true]
lemma Pw_add (w) : Pw (w++[true])+Pw (w++[false]) = Pw w := nu_snoc (false::w)
lemma Qw_add (w) : Qw (w++[true])+Qw (w++[false]) = Qw w := nu_J_snoc (false::w)
lemma Yw_add (w) : Yw (w++[true])+Yw (w++[false]) = Yw w := by
  have := Pw_add w; have := sg_snoc w
  simp only [Pw_eq] at *; linarith
lemma Pw_sum (m : ℕ) : Sg m Pw = 1/3 := by
  rw [Sg_mass Pw_add,Pw,nu_false,g_nil,sg_nil]; norm_num
lemma Qw_sum (m : ℕ) : Sg m Qw = 2/3 := by
  rw [Sg_mass Qw_add,Qw_eq,show J [] = [] from rfl,g_nil,nu_nil]; norm_num
/-- The divergence of ν and ν∘C on one more letter, as a sum over the strings 1w. -/
lemma J2_succ (n : ℕ) : J2 (n+1) = 2*Sg n fun w => jt (Pw w) (Qw w) := by
  rw [J2,js_eq nu_pos fun w => nu_pos _]
  have e : Sg n (fun w => jt (nu (true::w)) (nu (J (true::w)))) =
      Sg n fun w => jt (Pw w) (Qw w) := by
    rw [← Sg_J n]
    refine Sg_congr fun w _ => ?_
    rw [jt_comm,Pw,Qw,J_cons,J_cons,J_J]; rfl
  change Sg n (fun w => jt (nu (true::w)) (nu (J (true::w))))+Sg n (fun w => jt (Pw w) (Qw w)) = _
  rw [e]; ring
lemma J1_Y (n : ℕ) : J1 n = Sg n fun w => jt (sg w) (Yw w) := by
  rw [J1_eq,js_eq sg_pos fun w => sg_pos _]; rfl

/-- The cost of a string: 2kl(p‖p₀)+3p·kl(q‖q₀), weighted by D[w] = P+Q. -/
noncomputable def cc (P Q X Y : ℝ) (w : List Bool) : ℝ :=
  2*ct P Q (Pw w) (Qw w)+1/2*ct X Y (sg w) (Yw w)
section
variable {P Q X Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hX : 0 < X) (hY : 0 < Y)
include hP hQ hX hY
lemma cc_add (w) : cc P Q X Y w ≤ cc P Q X Y (w++[true])+cc P Q X Y (w++[false]) := by
  have h1 := ct_add hP hQ (Pw_pos (w++[true])) (Qw_pos (w++[true])) (Pw_pos (w++[false]))
    (Qw_pos (w++[false]))
  have h2 := ct_add hX hY (sg_pos (w++[true])) (Yw_pos (w++[true])) (sg_pos (w++[false]))
    (Yw_pos (w++[false]))
  rw [Pw_add,Qw_add] at h1
  rw [sg_snoc,Yw_add] at h2
  simp only [cc]; linarith
lemma cc_nonneg (w) : 0 ≤ cc P Q X Y w := by
  have := ct_nonneg hP hQ (Pw_pos w) (Qw_pos w)
  have := ct_nonneg hX hY (sg_pos w) (Yw_pos w)
  rw [cc]; linarith
end

/-- Three masses x, y, z against shares a, c, b with a+b+c = 1: if x ≥ z and a ≤ b, the relative
entropy is at least x·log((a+b)²/(4ab)). -/
lemma three_cost {x y z a b c : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h : a+b+c = 1) (xz : z ≤ x) (ab : a ≤ b) :
    x*log ((a+b)^2/(4*a*b)) ≤ ll x ((x+y+z)*a)+ll y ((x+y+z)*c)+ll z ((x+y+z)*b) := by
  have D : 0 < x+y+z := by positivity
  have s : 0 < x+z := by positivity
  have t : 0 < a+b := by positivity
  have h1 := log_sum s hy (x := (x+y+z)*(a+b)) (y := (x+y+z)*c) (by positivity) (by positivity)
  rw [show (x+y+z)*(a+b)+(x+y+z)*c = x+z+y by rw [← mul_add,h]; ring] at h1
  rw [show ll (x+z+y) (x+z+y) = 0 by rw [ll,div_self (by positivity)]; simp] at h1
  have h2 := jt_nonneg hx hz
  have h3 : 0 ≤ (x-z)*log (2*b/(a+b)) := mul_nonneg (by linarith)
    (Real.log_nonneg (by rw [le_div_iff₀ t]; linarith))
  have l2 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  rw [ll,Real.log_div s.ne' (by positivity),Real.log_mul D.ne' t.ne'] at h1
  rw [jt,ll,ll,Real.log_div hx.ne' (by positivity),Real.log_div hz.ne' (by positivity),
    Real.log_div s.ne' two_ne_zero] at h2
  rw [Real.log_div (by positivity) t.ne',Real.log_mul two_ne_zero hb.ne'] at h3
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) hb.ne',Real.log_mul (by norm_num) ha.ne',l2]
  rw [ll,show ll z ((x+y+z)*b) = z*log (z/((x+y+z)*b)) from rfl,Real.log_div hx.ne' (by positivity),Real.log_div hz.ne' (by positivity),
    Real.log_mul D.ne' ha.ne',Real.log_mul D.ne' hb.ne']
  push_cast
  linarith

/-- (1+r)²/(4r) does not increase for r ≤ 1. -/
lemma ratio_mono {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ r*b) (h1 : r ≤ 1) :
    (1+r)^2/(4*r) ≤ (a+b)^2/(4*a*b) := by
  have hr : 0 < r := by
    by_contra q
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 q) hb.le
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have k : 0 ≤ (r*b-a)*(b-r*a) := mul_nonneg (by linarith) (by
    have : r*a ≤ 1*a := mul_le_mul_of_nonneg_right h1 ha.le
    have : r*b ≤ 1*b := mul_le_mul_of_nonneg_right h1 hb.le
    linarith)
  nlinarith

/-- The inequality in (O) fails for the string w. -/
def Bad (w : List Bool) : Prop := 2*(nu (J w)+nu (g true (J w))) < sg w
/-- **The cost of a bad string** is at least (σ[w]/3)·log((1+r)²/(4r)), if the quotient
p₀q₀/(1-p₀) is at most r ≤ 1. -/
lemma cc_bad {P Q X Y r : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hX : 0 < X) (hY : 0 < Y)
    (h : P*(X/(X+Y)) ≤ r*Q) (h1 : r ≤ 1) {w : List Bool} (hw : Bad w) :
    sg w/3*log ((1+r)^2/(4*r)) ≤ cc P Q X Y w := by
  have hr : 0 < r := by
    by_contra q
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 q) hQ.le
    have : 0 < P*(X/(X+Y)) := by positivity
    linarith
  have sp := sg_pos w
  have yp := Yw_pos w
  have qp := Qw_pos w
  have pe := Pw_eq w
  have qe := Qw_eq w
  have hw : 6*Qw w < sg w := by rw [Bad] at hw; linarith
  set a := P/(P+Q)*(X/(X+Y)) with ha
  set b := Q/(P+Q) with hb
  set c := P/(P+Q)*(Y/(X+Y)) with hc
  have a0 : 0 < a := by positivity
  have b0 : 0 < b := by positivity
  have c0 : 0 < c := by positivity
  have abc : a+b+c = 1 := by rw [ha,hb,hc]; field_simp; ring
  have arb : a ≤ r*b := by
    have e1 : a = P*(X/(X+Y))/(P+Q) := by rw [ha]; ring
    have e2 : r*b = r*Q/(P+Q) := by rw [hb]; ring
    rw [e1,e2]; gcongr
  have ab : a ≤ b := arb.trans (by have := mul_le_mul_of_nonneg_right h1 b0.le; linarith)
  have t := three_cost (x := sg w/6) (y := Yw w/6) (z := Qw w) (by positivity) (by positivity) qp
    a0 b0 c0 abc (by linarith) ab
  have m := Real.log_le_log (by positivity) (ratio_mono a0 b0 arb h1)
  have m := mul_le_mul_of_nonneg_left m (show 0 ≤ sg w/6 by positivity)
  have D : sg w/6+Yw w/6+Qw w = Pw w+Qw w := by rw [pe]; ring
  rw [D] at t
  have pp := Pw_pos w
  have hD : 0 < Pw w+Qw w := by positivity
  have c2 := ct_nonneg hX hY sp yp
  -- the chain rule
  have ch : ct P Q (Pw w) (Qw w)+1/6*ct X Y (sg w) (Yw w) =
      ll (sg w/6) ((Pw w+Qw w)*a)+ll (Yw w/6) ((Pw w+Qw w)*c)+ll (Qw w) ((Pw w+Qw w)*b) := by
    have k {u U : ℝ} (hu : 0 < u) (hU : 0 < U) :
        ll (u/6) ((Pw w+Qw w)*(P/(P+Q)*U)) = u/6*(log (Pw w)-log ((Pw w+Qw w)*(P/(P+Q))))+
          1/6*ll u ((sg w+Yw w)*U) := by
      have e : sg w+Yw w = 6*Pw w := by rw [pe]; ring
      rw [e,ll,ll,Real.log_div (by positivity) (by positivity),
        Real.log_div hu.ne' (by positivity),Real.log_div hu.ne' (by positivity),← mul_assoc,
        Real.log_mul (by positivity) hU.ne',Real.log_mul (by positivity) hU.ne',
        Real.log_mul (by norm_num) pp.ne']; ring
    rw [ha,hc,k sp (by positivity),k yp (by positivity),ct,ct,
      show ll (Pw w) ((Pw w+Qw w)*(P/(P+Q))) =
        Pw w*log (Pw w/((Pw w+Qw w)*(P/(P+Q)))) from rfl,Real.log_div pp.ne' (by positivity)]
    generalize log (Pw w)-log ((Pw w+Qw w)*(P/(P+Q))) = l
    have : Pw w*l = sg w/6*l+Yw w/6*l := by rw [pe]; ring
    rw [this]; ring
  rw [cc]
  rw [← ch] at t
  linarith

/-- The sum of the costs over N letters more, for shares taken from one string each. -/
lemma cc_sum {P Q X Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hX : 0 < X) (hY : 0 < Y) (N : ℕ)
    (w : List Bool) : Sg N (fun v => cc P Q X Y (w++v)) =
      4*Sg N (fun v => jt (Pw (w++v)) (Qw (w++v)))+Sg N (fun v => jt (sg (w++v)) (Yw (w++v)))+
      2*((log ((P+Q)/P)-log 2)*Pw w+(log ((P+Q)/Q)-log 2)*Qw w)+
      1/2*((log ((X+Y)/X)-log 2)*sg w+(log ((X+Y)/Y)-log 2)*Yw w) := by
  have e : (fun v => cc P Q X Y (w++v)) = fun v =>
      (4*jt (Pw (w++v)) (Qw (w++v))+jt (sg (w++v)) (Yw (w++v)))+
      ((2*(log ((P+Q)/P)-log 2)*Pw (w++v)+2*(log ((P+Q)/Q)-log 2)*Qw (w++v))+
      (1/2*(log ((X+Y)/X)-log 2)*sg (w++v)+1/2*(log ((X+Y)/Y)-log 2)*Yw (w++v))) := by
    funext v
    rw [cc,ct_jt hP hQ (Pw_pos _) (Qw_pos _),ct_jt hX hY (sg_pos _) (Yw_pos _)]; ring
  rw [e,Sg_add,Sg_add,Sg_add,Sg_add,Sg_add,Sg_mul,Sg_mul,Sg_mul,Sg_mul,Sg_mul,Sg_below Pw_add,
    Sg_below Qw_add,Sg_below sg_snoc,Sg_below Yw_add]; ring
/-! ### Theorem 3 -/

/-- A set of rays has the sum of its masses in the cylinders of one length. -/
lemma part_sum (μ : Measure R) [IsFiniteMeasure μ] {A : Set R} (hA : MeasurableSet A) (m : ℕ) :
    Sg m (fun w => μ.real (cy w ∩ A)) = μ.real A := by
  rw [Sg_mass (p := fun w => μ.real (cy w ∩ A)) (fun w => ?_),cy_nil,univ_inter]
  have h1 : cy (w++[true]) ∩ A ⊆ cy (w++[true]) := inter_subset_left
  have h2 : cy (w++[false]) ∩ A ⊆ cy (w++[false]) := inter_subset_left
  have h := measureReal_union (μ := μ) ((cy_disj w).mono h1 h2) ((cy_meas _).inter hA)
  rw [← union_inter_distrib_right,← cy_split] at h
  exact h.symm

/-- The rays along which the inequality in (O) fails for some n. -/
def FO : Set R := {x | ∃ n, LL n (cp x)+LL n (DZ.Ray.g true (cp x)) < SS n x}
lemma Bad_iff (n : ℕ) (x : R) : Bad (ρ n x) ↔
    LL (n+1) (cp x)+LL (n+1) (DZ.Ray.g true (cp x)) < SS (n+1) x := by
  rw [Bad,SS_eq,LL_eq,LL_eq,pre_g,DZ.Ray.pre_cp,nu,nu,sg,g_length,J_length,DZ.Ray.length_pre]
  have h : (0:ℝ) < 3^n := by positivity
  change 2*((L (J (ρ n x)):ℝ)/(2*3^n)+(L (g true (J (ρ n x))):ℝ)/(2*3^n)) <
    (S (ρ n x):ℝ)/3^n ↔ _
  rw [show 2*((L (J (ρ n x)):ℝ)/(2*3^n)+(L (g true (J (ρ n x))):ℝ)/(2*3^n)) =
    ((L (J (ρ n x))+L (g true (J (ρ n x))) : ℕ):ℝ)/3^n by push_cast; field_simp,
    div_lt_div_iff_of_pos_right h,Nat.cast_lt]
lemma FO_eq : FO = Hit Bad [] := by
  ext x
  have h0 : ¬ LL 0 (cp x)+LL 0 (DZ.Ray.g true (cp x)) < SS 0 x := by
    simp [DZ.Ray.LL_zero,SS,DZ.Ray.pre,W]
  simp only [FO,Hit,mem_ofPred_eq,cy_nil,mem_univ,true_and,Bad_iff,List.length_nil,Nat.zero_le]
  constructor
  · rintro ⟨n,hn⟩
    cases n with
    | zero => exact absurd hn h0
    | succ n => exact ⟨n,hn⟩
  · rintro ⟨n,hn⟩; exact ⟨n+1,hn⟩
/-- If no string of length less than m is bad, the bad rays are met from length m on. -/
lemma Hit_from {m : ℕ} (h : ∀ w : List Bool, w.length < m → ¬Bad w) {w : List Bool}
    (hw : w.length = m) : cy w ∩ FO ⊆ Hit Bad w := by
  rintro x ⟨h1,h2⟩
  rw [FO_eq] at h2
  obtain ⟨-,n,-,hn⟩ := h2
  refine ⟨h1,n,?_,hn⟩
  by_contra q
  exact h _ (by rw [DZ.Ray.length_pre]; omega) hn
lemma FO_meas : MeasurableSet FO := by rw [FO_eq]; exact Hit_meas _
lemma FO_le {m : ℕ} (h : ∀ w : List Bool, w.length < m → ¬Bad w) :
    sm.real FO ≤ Sg m fun w => sm.real (Hit Bad w) := by
  rw [← part_sum sm FO_meas m]
  exact Sg_mono fun w hw => measureReal_mono (Hit_from h hw)

/-- **Theorem 3, the bound**, for any upper bound r < 1 of the quotients in the definition of ρ_m;
the hypothesis on shorter strings is the inequality in (O) for n ≤ m. -/
theorem theorem_three (m : ℕ) {r : ℝ} (hr : r < 1)
    (h : ∀ w : List Bool, w.length < m → ¬Bad w)
    (hw : ∀ w : List Bool, w.length = m → (S w:ℝ)/(L (J w)+L (g true (J w))) ≤ r) :
    sm.real FO ≤ 3*(Bm m-2*(J2 (m+1)-J2 m))/log ((1+r)^2/(4*r)) := by
  have quo (w : List Bool) (h : w.length = m) : sg w ≤ 6*r*Qw w := by
    have := hw w h
    have p : (0:ℝ) < L (J w)+L (g true (J w)) := by
      have := (S_pos (J w)).2; positivity
    rw [div_le_iff₀ p] at this
    rw [Qw_eq,sg,nu,nu,g_length,J_length]
    have q : (0:ℝ) < 3^w.length := by positivity
    rw [div_le_iff₀ q]
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have r0 : 0 < r := by
    have a := quo (replicate m true) (by simp)
    have b := Qw_pos (replicate m true)
    have c := sg_pos (replicate m true)
    by_contra q
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 q) b.le
    linarith
  set l := log ((1+r)^2/(4*r)) with hl
  have l0 : 0 < l := Real.log_pos (by
    rw [lt_div_iff₀ (by positivity)]
    have := sq_pos_of_pos (sub_pos.2 hr); nlinarith)
  rw [le_div_iff₀ l0]
  have one (N : ℕ) : Sg m (fun w => l/3*sm.real (hit Bad w N)) ≤ Bm m-2*(J2 (m+1)-J2 m) := by
    have a : ∀ w : List Bool, w.length = m → l/3*sm.real (hit Bad w N) ≤
        Sg N fun v => cc (Pw w) (Qw w) (sg w) (Yw w) (w++v) := fun w hw => by
      have := stop (bad := Bad) sm sm (c := cc (Pw w) (Qw w) (sg w) (Yw w)) (a := l/3) (b := 0)
        (cc_add (Pw_pos w) (Qw_pos w) (sg_pos w) (Yw_pos w)) (fun u hu => by
          have k := cc_bad (Pw_pos w) (Qw_pos w) (sg_pos w) (Yw_pos w) (r := r) (by
            have e : Pw w*(sg w/(sg w+Yw w)) = sg w/6 := by
              have := sg_pos w; have := Yw_pos w
              rw [Pw_eq]; field_simp
            rw [e]; have := quo w hw; linarith) hr.le hu
          rw [sm_cy]; linarith)
        (fun u _ => cc_nonneg (Pw_pos w) (Qw_pos w) (sg_pos w) (Yw_pos w) u) N w
      linarith
    refine (Sg_mono a).trans ?_
    have e (w : List Bool) : (Sg N fun v => cc (Pw w) (Qw w) (sg w) (Yw w) (w++v)) =
        (4*(Sg N fun v => jt (Pw (w++v)) (Qw (w++v)))+(Sg N fun v => jt (sg (w++v)) (Yw (w++v))))+
        ((-4)*jt (Pw w) (Qw w)+(-1)*jt (sg w) (Yw w)) := by
      have z1 := ct_self (Pw_pos w) (Qw_pos w)
      have z2 := ct_self (sg_pos w) (Yw_pos w)
      rw [ct_jt (Pw_pos w) (Qw_pos w) (Pw_pos w) (Qw_pos w)] at z1
      rw [ct_jt (sg_pos w) (Yw_pos w) (sg_pos w) (Yw_pos w)] at z2
      rw [cc_sum (Pw_pos w) (Qw_pos w) (sg_pos w) (Yw_pos w)]; linarith
    simp only [e]
    rw [Sg_add,Sg_add,Sg_add,Sg_mul,Sg_mul,Sg_mul,
      ← Sg_split m N fun w => jt (Pw w) (Qw w),← Sg_split m N fun w => jt (sg w) (Yw w),
      ← J1_Y,← J1_Y]
    have i1 := J2_succ (m+N)
    have i2 := J2_succ m
    have i3 := J_inf m
    have i4 := le_ciSup J1_bdd (m+N)
    have i5 := le_ciSup J2_bdd (m+N+1)
    change J1 _ ≤ J1i at i4
    change J2 _ ≤ J2i at i5
    linarith
  have two : Sg m (fun w => l/3*sm.real (Hit Bad w)) ≤ Bm m-2*(J2 (m+1)-J2 m) :=
    le_of_tendsto' (Sg_tendsto fun w => (hit_lim sm w).const_mul _) one
  rw [Sg_mul] at two
  have := mul_le_mul_of_nonneg_left (FO_le h) l0.le
  linarith

/-! ### Theorem 3 by hand -/

/-- Pinsker's inequality for the shares 1/3, 2/3, in the form of a tangent. -/
lemma ct_third {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    4*s*((p+q)/3-p)-2*s^2*(p+q) ≤ ct 1 2 p q := by
  have h := Rm.hoeffding (p := 1/3) (q := 2/3) (by norm_num) (by norm_num) (by norm_num) 1 (-4*s)
  set A := Real.exp (-4*s*(2/3*1)) with hA
  set B' := Real.exp (-4*s*(-(1/3*1))) with hB
  set Z := Real.exp ((-4*s)^2*1^2/8) with hZ
  have A0 : 0 < A := Real.exp_pos _
  have B0 : 0 < B' := Real.exp_pos _
  have Z0 : 0 < Z := Real.exp_pos _
  have D : 0 < p+q := by positivity
  have h1 := ll_ge hp (b := (p+q)*(1/(1+2))*(A/Z)) (by positivity)
  have h2 := ll_ge hq (b := (p+q)*(2/(1+2))*(B'/Z)) (by positivity)
  have e : (p+q)*(1/(1+2))*(A/Z)+(p+q)*(2/(1+2))*(B'/Z) = (p+q)*((1/3*A+2/3*B')/Z) := by ring
  have k : (p+q)*((1/3*A+2/3*B')/Z) ≤ (p+q)*1 :=
    mul_le_mul_of_nonneg_left ((div_le_one Z0).2 h) D.le
  have a1 : log (A/Z) = -4*s*(2/3*1)-(-4*s)^2*1^2/8 := by
    rw [Real.log_div A0.ne' Z0.ne',hA,hZ,Real.log_exp,Real.log_exp]
  have a2 : log (B'/Z) = -4*s*(-(1/3*1))-(-4*s)^2*1^2/8 := by
    rw [Real.log_div B0.ne' Z0.ne',hB,hZ,Real.log_exp,Real.log_exp]
  rw [ct,ll_scale hp (b := (p+q)*(1/(1+2))) (c := A/Z) (by positivity) (by positivity),
    ll_scale hq (b := (p+q)*(2/(1+2))) (c := B'/Z) (by positivity) (by positivity),a1,a2]
  linarith

/-- The table for the second pair of laws on two letters: g₁ij = i′j′. -/
lemma Yw_two (i j : Bool) : Yw [i,j] = sg [!i,!j] := by
  rw [Yw,g_cons,g_cons]; cases i <;> rfl
lemma short_ok {w : List Bool} (h : w.length < 2) : ¬Bad w := by
  rw [Bad,not_lt]
  have g1 (c i : Bool) : g c [i] = [!i] := by rw [g_cons]; cases c <;> rfl
  match w,h with
  | [],_ => rw [show J [] = [] from rfl,g_nil,nu_nil,sg_nil]; norm_num
  | [i],_ =>
    have a := nu_snoc []
    have b := sg_snoc []
    have c := sg_pos [true]
    have d := sg_pos [false]
    rw [nu_nil] at a; rw [sg_nil] at b
    simp only [List.nil_append] at a b
    rw [show J [i] = [!i] from rfl,g1]
    cases i <;> simp only [Bool.not_true,Bool.not_false] <;> linarith

/-- **Theorem 3 at m = 2, by hand**: the σ-probability that the inequality in (O) fails for some n
is less than 12/25. -/
theorem FO_lt : sm.real FO < 12/25 := by
  set δ := sm.real FO with hδ
  have δ0 : 0 ≤ δ := measureReal_nonneg
  set l := log (49/40) with hl
  have l1 : 1/5 ≤ l := by
    rw [hl,Real.le_log_iff_exp_le (by norm_num)]
    have e : Real.exp (1/5)^5 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.exp_one_lt_d9
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [e]; norm_num at *; linarith
  set s := δ/18 with hs
  have s0 : 0 ≤ s := by positivity
  set K : List Bool → List Bool → ℝ := fun w u => cc 1 2 (sg w) (Yw w) u+
    ((-8*s)*((Pw u+Qw u)/3-Pw u)+4*s^2*(Pw u+Qw u)) with hK
  have one (N : ℕ) : Sg 2 (fun w => (l/3+8*s/18)*sm.real (hit Bad w N)) ≤ Bm 2+4*s^2 := by
    have a : ∀ w : List Bool, w.length = 2 → (l/3+8*s/18)*sm.real (hit Bad w N) ≤
        Sg N fun v => K w (w++v) := fun w hw => by
      have share : 1*(sg w/(sg w+Yw w)) ≤ 2/5*2 := by
        obtain ⟨a1,a2,a3,a4,-⟩ := two_letters
        obtain ⟨i,j,rfl⟩ := List.length_eq_two.1 hw
        rw [Yw_two]
        cases i <;> cases j <;> simp only [Bool.not_true,Bool.not_false,a1,a2,a3,a4] <;> norm_num
      have := stop (bad := Bad) sm sm (c := K w) (a := l/3+8*s/18) (b := 0)
        (fun u => by
          have h1 := cc_add one_pos two_pos (sg_pos w) (Yw_pos w) u
          have h2 := Pw_add u
          have h3 := Qw_add u
          simp only [hK]; rw [← h2,← h3]; linarith) (fun u hu => by
          have k := cc_bad one_pos two_pos (sg_pos w) (Yw_pos w) share (by norm_num) hu
          rw [show ((1:ℝ)+2/5)^2/(4*(2/5)) = 49/40 by norm_num] at k
          have q := Qw_eq u
          have p := Pw_eq u
          have y := Yw_pos u
          have z := Qw_pos u
          rw [Bad] at hu
          have m1 : 8*s*(sg u/18) ≤ 8*s*(Pw u-(Pw u+Qw u)/3) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have m2 : 0 ≤ 4*s^2*(Pw u+Qw u) := by have := Pw_pos u; positivity
          rw [sm_cy]; simp only [hK]; linarith)
        (fun u _ => by
          have h1 := ct_third (Pw_pos u) (Qw_pos u) s
          have h2 := ct_nonneg (sg_pos w) (Yw_pos w) (sg_pos u) (Yw_pos u)
          simp only [hK,cc]; linarith) N w
      linarith
    refine (Sg_mono a).trans ?_
    have e (w : List Bool) : (Sg N fun v => K w (w++v)) =
        (4*(Sg N fun v => jt (Pw (w++v)) (Qw (w++v)))+(Sg N fun v => jt (sg (w++v)) (Yw (w++v))))+
        (((2*(log ((1+2)/1)-log 2)+16*s/3+4*s^2)*Pw w+
          (2*(log ((1+2)/2)-log 2)-8*s/3+4*s^2)*Qw w)+(-1)*jt (sg w) (Yw w)) := by
      have z2 := ct_self (sg_pos w) (Yw_pos w)
      rw [ct_jt (sg_pos w) (Yw_pos w) (sg_pos w) (Yw_pos w)] at z2
      have e1 : (fun v => K w (w++v)) = fun v => cc 1 2 (sg w) (Yw w) (w++v)+
          ((16*s/3+4*s^2)*Pw (w++v)+(-8*s/3+4*s^2)*Qw (w++v)) := by
        funext v; simp only [hK]; ring
      rw [e1,Sg_add,Sg_add,Sg_mul,Sg_mul,Sg_below Pw_add,Sg_below Qw_add,
        cc_sum one_pos two_pos (sg_pos w) (Yw_pos w)]; linarith
    simp only [e]
    rw [Sg_add,Sg_add,Sg_add,Sg_add,Sg_mul,Sg_mul,Sg_mul,Sg_mul,Pw_sum,Qw_sum,
      ← Sg_split 2 N fun w => jt (Pw w) (Qw w),← Sg_split 2 N fun w => jt (sg w) (Yw w),
      ← J1_Y,← J1_Y]
    have i1 := J2_succ (2+N)
    have i2 := J2_two
    rw [Dl_eq] at i2
    have i3 := J_inf 2
    have i4 := le_ciSup J1_bdd (2+N)
    have i5 := le_ciSup J2_bdd (2+N+1)
    change J1 _ ≤ J1i at i4
    change J2 _ ≤ J2i at i5
    have l3 : log ((1+2)/1) = log 3 := by norm_num
    have l4 : log ((1+2)/2) = log 3-log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [l3,l4]; linarith
  have two : Sg 2 (fun w => (l/3+8*s/18)*sm.real (Hit Bad w)) ≤ Bm 2+4*s^2 :=
    le_of_tendsto' (Sg_tendsto fun w => (hit_lim sm w).const_mul _) one
  rw [Sg_mul] at two
  have c0 : 0 ≤ l/3+8*s/18 := by positivity
  have three := (mul_le_mul_of_nonneg_left (FO_le fun w hw => short_ok hw) c0).trans two
  rw [← hδ,hs] at three
  have b := B_two.2
  by_contra q
  have q := not_lt.1 q
  have h1 : 1/5*(12/25) ≤ l*δ := mul_le_mul l1 q (by norm_num) (by linarith)
  have h2 : (12/25)*(12/25) ≤ δ*δ := mul_le_mul q q (by norm_num) δ0
  norm_num at b
  nlinarith
/-- The event of Theorem 3 with the longer block 221: the third length is positive, so the event
only shrinks. -/
theorem FO_long (f : ℕ → R → ℕ) :
    sm.real {x | ∃ n, LL n (cp x)+LL n (DZ.Ray.g true (cp x))+f n x < SS n x} ≤ sm.real FO :=
  measureReal_mono fun _ ⟨n,hn⟩ => ⟨n,by omega⟩
/-- **(O) holds if and only if the probability in Theorem 3 is 0** (§8). -/
theorem O_iff : (∀ n (x : R), SS n x ≤ LL n (cp x)+LL n (DZ.Ray.g true (cp x))) ↔
    sm.real FO = 0 := by
  constructor
  · intro h
    rw [show FO = ∅ from eq_empty_of_forall_notMem fun x ⟨n,hn⟩ => absurd (h n x) (by omega),
      measureReal_empty]
  · intro h n x
    by_contra q
    have hx : x ∈ FO := ⟨n,by omega⟩
    rw [FO_eq] at hx h
    obtain ⟨-,m,-,hm⟩ := hx
    have : cy (ρ m x) ⊆ Hit Bad [] := fun y hy => by
      have e : ρ (ρ m x).length y = ρ m x := hy
      rw [DZ.Ray.length_pre] at e
      exact ⟨by simp,m,Nat.zero_le _,by rwa [e]⟩
    have k := measureReal_mono (μ := sm) this
    rw [h,sm_cy] at k
    exact absurd k (not_le.2 (sg_pos _))
end Kol.Ca
