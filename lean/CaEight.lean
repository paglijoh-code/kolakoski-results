import CaSix

/-! structure/cut-averages, §8: if Σ e_m² < ∞, then (UO) holds. -/
namespace Kol.Ca
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R nm Sg Sg_congr Sg_mono Sg_add Sg_mul Sg_const Sg_snoc)
open Real (log exp)

/-- ℓ₀-ℓ₁+ℓ₂-…, the alternating sum of the letters. -/
def alt : List Bool → ℤ
  | [] => 0
  | i::r => val i-alt r
/-- r(w), for the row after |w| steps of the expansion of a 2 with first letters w. -/
noncomputable def rr (w : List Bool) : ℝ := (alt (Wf [true] w):ℝ)/valsum (Wf [true] w)
/-- e_m, the largest |r(w)+r(Cw)| over the strings of length m. -/
noncomputable def em (m : ℕ) : ℝ := ⨆ w : List.Vector Bool m, |rr w.1+rr (J w.1)|
lemma em_le (w : List Bool) : |rr w+rr (J w)| ≤ em w.length :=
  le_ciSup (f := fun w : List.Vector Bool w.length => |rr w.1+rr (J w.1)|)
    (Set.finite_range _).bddAbove ⟨w,rfl⟩
/-- e_m is attained. -/
lemma em_max (m : ℕ) : ∃ w : List Bool, w.length = m ∧ |rr w+rr (J w)| = em m := by
  have : Nonempty (List.Vector Bool m) := ⟨⟨replicate m true,by simp⟩⟩
  obtain ⟨w,h⟩ := exists_eq_ciSup_of_finite (f := fun w : List.Vector Bool m => |rr w.1+rr (J w.1)|)
  exact ⟨w.1,w.2,h⟩
lemma alt_E (r : List Bool) : ∀ b, 2*(valsum (E b r):ℤ) = 3*valsum r+(if b then 1 else -1)*alt r := by
  induction r with
  | nil => intro b; cases b <;> rfl
  | cons i r ih =>
    intro b
    have e : E b (i::r) = replicate (val i) b++E (!b) r := rfl
    have f : valsum (i::r) = val i+valsum r := by simp [valsum]
    have g : valsum (replicate (val i) b) = val i*val b := by simp [valsum]
    have h := ih (!b)
    rw [e,valsum_app,f,g,alt]
    push_cast
    cases b <;> cases i <;> simp [val] at h ⊢ <;> linarith
/-- The chance that the next first letter is a 1 is 1/2-r(w)/6. -/
lemma next_one (w : List Bool) : nu (w++[false])/nu w = 1/2-rr w/6 := by
  have p : (0:ℝ) < L w := Nat.cast_pos.2 (S_pos w).2
  have h := alt_E (Wf [true] w) false
  have e : E false (Wf [true] w) = Wf [true] (w++[false]) := (Wf_snoc _ _ _).symm
  rw [e] at h
  have h : 2*(L (w++[false]):ℝ) = 3*L w+(-1)*alt (Wf [true] w) := by
    simp only [Bool.false_eq_true,ite_false] at h
    exact_mod_cast h
  rw [rr,nu,nu,length_append,length_singleton,pow_succ]
  change (L (w++[false]):ℝ)/(2*(3^w.length*3))/((L w:ℝ)/(2*3^w.length)) =
    1/2-(alt (Wf [true] w):ℝ)/L w/6
  have q : (0:ℝ) < 3^w.length := by positivity
  field_simp; linarith
/-- ν^w[1]-(ν∘C)^w[1] = -(r(w)+r(Cw))/6. -/
lemma next_diff (w : List Bool) :
    nu (w++[false])/nu w-nu (J (w++[false]))/nu (J w) = -(rr w+rr (J w))/6 := by
  have h := next_one (J w)
  have k : nu (J w++[true])/nu (J w)+nu (J w++[false])/nu (J w) = 1 := by
    rw [← add_div,nu_snoc,div_self (nu_pos _).ne']
  rw [next_one,J_app,Bool.not_false]; linarith
/-- The relative entropy of a letter is at most the χ² distance. -/
lemma kl_chi {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 1/3 ≤ b) (hb' : b ≤ 2/3) :
    a*log (a/b)+(1-a)*log ((1-a)/(1-b)) ≤ 9/2*(a-b)^2 := by
  have b0 : 0 < b := by linarith
  have b1 : 0 < 1-b := by linarith
  have a1 : 0 < 1-a := by linarith
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha b0)) ha.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos a1 b1)) a1.le
  have e : a*(a/b-1)+(1-a)*((1-a)/(1-b)-1) = (a-b)^2/(b*(1-b)) := by field_simp; ring
  have k : (a-b)^2/(b*(1-b)) ≤ 9/2*(a-b)^2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ 9/2*(b*(1-b))-1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (a-b)) this]
  linarith
/-- X(w) = log(ν[w]/ν[Cw]). -/
noncomputable def Xx (w : List Bool) : ℝ := log (nu w/nu (J w))
lemma Xx_step (w : List Bool) :
    nu (w++[true])*(Xx (w++[true])-Xx w)+nu (w++[false])*(Xx (w++[false])-Xx w) ≤
      nu w*(em w.length^2/8) := by
  set a := nu (w++[false])/nu w with ha
  set b := nu (J (w++[false]))/nu (J w) with hb
  have p := nu_pos w
  have q := nu_pos (J w)
  have p0 := nu_pos (w++[false])
  have p1 := nu_pos (w++[true])
  have q0 := nu_pos (J (w++[false]))
  have q1 := nu_pos (J (w++[true]))
  have sp := nu_snoc w
  have sq : nu (J (w++[true]))+nu (J (w++[false])) = nu (J w) := by
    have := nu_snoc (J w)
    rw [J_app,J_app,Bool.not_false,Bool.not_true]; linarith
  have a' : 1-a = nu (w++[true])/nu w := by rw [ha]; field_simp; linarith
  have b' : 1-b = nu (J (w++[true]))/nu (J w) := by rw [hb]; field_simp; linarith
  have e0 : Xx (w++[false])-Xx w = log (a/b) := by
    rw [Xx,Xx,← Real.log_div (by positivity) (by positivity)]
    congr 1; rw [ha,hb]; field_simp
  have e1 : Xx (w++[true])-Xx w = log ((1-a)/(1-b)) := by
    rw [Xx,Xx,← Real.log_div (by positivity) (by positivity),a',b']
    congr 1; field_simp
  have f0 : nu (w++[false]) = nu w*a := by rw [ha]; field_simp
  have f1 : nu (w++[true]) = nu w*(1-a) := by rw [a']; field_simp
  have t := nu_third (J w) true
  rw [show J w++[true] = J (w++[false]) by rw [J_app]; rfl] at t
  have k := kl_chi (a := a) (b := b) (by positivity)
    (by have : 0 < 1-a := by rw [a']; positivity
        linarith)
    (by rw [hb,le_div_iff₀ q]; linarith) (by rw [hb,div_le_iff₀ q]; linarith)
  have d : (a-b)^2 ≤ em w.length^2/36 := by
    rw [ha,hb,next_diff]
    have := pow_le_pow_left₀ (abs_nonneg _) (em_le w) 2
    rw [sq_abs] at this
    linarith
  rw [e0,e1,f0,f1]
  have := mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left d (by norm_num))) p.le
  linarith
/-- The relative entropy of ν^w to (ν∘C)^w on n letters. -/
lemma Xx_sum (n : ℕ) : ∀ w, Sg n (fun v => nu (w++v)*(Xx (w++v)-Xx w)) ≤
    nu w*∑ i ∈ Finset.range n, em (w.length+i)^2/8 := by
  induction n with
  | zero => intro w; simp [Sg]
  | succ n ih =>
    intro w
    have a (j) : Sg n (fun v => nu (w++j::v)*(Xx (w++j::v)-Xx w)) ≤
        nu (w++[j])*(∑ i ∈ Finset.range n, em (w.length+(i+1))^2/8+(Xx (w++[j])-Xx w)) := by
      have h := ih (w++[j])
      have e : (fun v => nu (w++j::v)*(Xx (w++j::v)-Xx w)) = fun v =>
          nu ((w++[j])++v)*(Xx ((w++[j])++v)-Xx (w++[j]))+
            (Xx (w++[j])-Xx w)*nu ((w++[j])++v) := by
        funext v; rw [append_assoc,singleton_append]; ring
      rw [e,Sg_add,Sg_mul,Sg_below nu_snoc]
      have : ∑ i ∈ Finset.range n, em ((w++[j]).length+i)^2/8 =
          ∑ i ∈ Finset.range n, em (w.length+(i+1))^2/8 :=
        Finset.sum_congr rfl fun i _ => by
          rw [length_append,length_singleton,add_assoc,add_comm 1 i]
      rw [this] at h; linarith
    have b := Xx_step w
    have s := nu_snoc w
    rw [Finset.sum_range_succ',add_zero,Sg]
    refine (add_le_add (a true) (a false)).trans ?_
    rw [← s] at b ⊢; linarith
/-- A bound K for the relative entropy gives the overlap ½e^{-K}. -/
lemma ov_exp {K : ℝ} {n : ℕ} {p q : List Bool → ℝ} (hp : ∀ w, 0 < p w) (hq : ∀ w, 0 < q w)
    (p1 : Sg n p = 1) (q1 : Sg n q = 1) (h : Sg n (fun w => p w*log (p w/q w)) ≤ K) :
    1/2*exp (-K) ≤ Sg n fun w => min (p w) (q w) := by
  set s := exp (-(K/2)) with hs
  have s0 : 0 < s := Real.exp_pos _
  have s2 : exp (-K) = s^2 := by rw [hs,← Real.exp_nat_mul]; congr 1; push_cast; ring
  have pt (w) : s^2*((1+K/2)*p w+(-1/2)*(p w*log (p w/q w)))+(-(s^2/4))*(p w+q w) ≤
      min (p w) (q w) := by
    have a := hp w
    have b := hq w
    set X := log (p w/q w) with hX
    have e1 : p w*exp (-(X/2)) = √(p w*q w) := by
      have : exp (-(X/2)) = √(q w/p w) := by
        rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (div_pos b a),← inv_div (p w) (q w),Real.log_inv,← hX]
        congr 1; ring
      rw [this]
      nth_rw 1 [← Real.sqrt_sq a.le]
      rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp
    have e2 : s*(1-X/2+K/2) ≤ exp (-(X/2)) := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(X/2)+K/2)) s0.le
      rw [hs,← Real.exp_add,← hs] at this
      rw [show -(K/2)+(-(X/2)+K/2) = -(X/2) by ring] at this
      linarith
    have e3 : s^2*(p w*(1-X/2+K/2)) ≤ s*√(p w*q w) := by
      rw [← e1]
      have := mul_le_mul_of_nonneg_left e2 (mul_pos s0 a).le
      linarith
    have mm : min (p w) (q w)*max (p w) (q w) = p w*q w := min_mul_max _ _
    have ms : min (p w) (q w)+max (p w) (q w) = p w+q w := min_add_max _ _
    have m0 : 0 < min (p w) (q w) := lt_min a b
    have M0 : 0 < max (p w) (q w) := lt_max_of_lt_left a
    have e4 : s*√(p w*q w) ≤ min (p w) (q w)+s^2/4*max (p w) (q w) := by
      rw [← mm,Real.sqrt_mul m0.le]
      have := sq_nonneg (√(min (p w) (q w))-s/2*√(max (p w) (q w)))
      have k1 := Real.sq_sqrt m0.le
      have k2 := Real.sq_sqrt M0.le
      rw [sub_sq,mul_pow,k1,k2] at this
      linarith
    have e5 : s^2/4*max (p w) (q w) ≤ s^2/4*(p w+q w) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have := Sg_mono (n := n) fun w _ => pt w
  rw [Sg_add,Sg_mul,Sg_mul,Sg_add,Sg_add,Sg_mul,Sg_mul,p1,q1] at this
  refine le_trans ?_ this
  rw [s2]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg s)
  linarith
/-- **§8**: if Σ e_m² < ∞, then (UO) holds. -/
theorem em_UO (h : Summable fun m => em m^2) : UO := by
  refine UO_of (c := 1/2*exp (-∑' m, em m^2/8)) (by positivity) fun w n => ?_
  have p := nu_pos w
  have q := nu_pos (J w)
  refine ov_exp (fun v => div_pos (nu_pos _) p) (fun v => div_pos (nu_pos _) q) ?_ ?_ ?_
  · have : (fun v => nu (w++v)/nu w) = fun v => (nu w)⁻¹*nu (w++v) := by funext v; ring
    rw [this,Sg_mul,Sg_below nu_snoc,inv_mul_cancel₀ p.ne']
  · have : (fun v => nu (J (w++v))/nu (J w)) = fun v => (nu (J w))⁻¹*nu (J w++J v) := by
      funext v; rw [J_two]; ring
    rw [this,Sg_mul,Sg_J n fun v => nu (J w++v),Sg_below nu_snoc,inv_mul_cancel₀ q.ne']
  · have e : (fun v => nu (w++v)/nu w*log (nu (w++v)/nu w/(nu (J (w++v))/nu (J w)))) =
        fun v => (nu w)⁻¹*(nu (w++v)*(Xx (w++v)-Xx w)) := by
      funext v
      have a := nu_pos (w++v)
      have b := nu_pos (J (w++v))
      rw [Xx,Xx,← Real.log_div (by positivity) (by positivity),div_div_div_comm]; ring
    rw [e,Sg_mul]
    have a := mul_le_mul_of_nonneg_left (Xx_sum n w) (inv_pos.2 p).le
    rw [inv_mul_cancel_left₀ p.ne'] at a
    refine a.trans ?_
    have h8 : Summable fun m => em m^2/8 := h.div_const 8
    have e2 : ∑ i ∈ Finset.range n, em (w.length+i)^2/8 =
        ∑ i ∈ Finset.Ico w.length (w.length+n), em i^2/8 := by
      rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    rw [e2]
    exact h8.sum_le_tsum _ fun i _ => by positivity
end Kol.Ca
