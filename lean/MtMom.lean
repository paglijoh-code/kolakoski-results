import MtMart

/-!
# structure/matched-counts, §3: the moments of Lemma 5

For ψ(x) = x^N or x^(-N) the mean of ψ(Qm … v m), with any nonnegative weight that depends on the
levels below |v|, is at most a constant times the same mean for m = 0. The constant does not depend
on v or m.
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_end Sw_one Sw_snoc)

/-- A probability on bit strings whose ratios child/parent are at most β. -/
structure Rt (β : ℝ) (la : List Bool → ℝ) : Prop where
  pos : ∀ v, 0 < la v
  one : la [] = 1
  add : ∀ v, la (v++[false])+la (v++[true]) = la v
  le : ∀ v i, la (v++[i]) ≤ β*la v

/-- The bound (2β-1)² for the relative increments. -/
def cc (β : ℝ) : ℝ := (2*β-1)^2
/-- The bound r = β/(2(1-β)) for the weights. -/
noncomputable def rr (β : ℝ) : ℝ := β/(2*(1-β))

variable {β : ℝ} {la et : List Bool → ℝ}

lemma cc_nonneg : 0 ≤ cc β := sq_nonneg _
lemma cc_lt (h : 1/2 ≤ β) (h' : β < 2/3) : cc β < 1/9 := by unfold cc; nlinarith
lemma rr_pos (h : 1/2 ≤ β) (h' : β < 2/3) : 0 < rr β := by
  unfold rr; exact div_pos (by linarith) (by linarith)
lemma rr_lt (h' : β < 2/3) : rr β < 1 := by
  unfold rr; rw [div_lt_one (by linarith)]; linarith

lemma Rt.toAdd (h : Rt β la) (n : ℕ) : Add n la := fun v _ => h.add v

lemma Rt.dl_le (h : Rt β la) (v : List Bool) : |dl la v| ≤ (2*β-1)*la v := by
  have a := h.add v
  have b := h.le v false
  have c := h.le v true
  rw [dl,abs_le]; constructor <;> linarith

lemma Rt.dd_le (hl : Rt β la) (he : Rt β et) (v w : List Bool) :
    |dl la v*dl et w| ≤ cc β*(la v*et w) := by
  rw [abs_mul]
  calc _ ≤ ((2*β-1)*la v)*((2*β-1)*et w) := mul_le_mul (hl.dl_le v) (he.dl_le w) (abs_nonneg _)
        ((abs_nonneg _).trans (hl.dl_le v))
    _ = _ := by unfold cc; ring

lemma Qm_pos (hl : Rt β la) (he : Rt β et) (g : List Bool → Bool) (v : List Bool) (m : ℕ) :
    0 < Qm la et g v m := by
  rw [Qm,Sw_ofFn]
  exact mul_pos (by positivity) (Finset.sum_pos (fun _ _ => mul_pos (hl.pos _) (he.pos _))
    Finset.univ_nonempty)

/-- The relative increment. -/
noncomputable def Um (la et : List Bool → ℝ) (g : List Bool → Bool) (v : List Bool) (m : ℕ) : ℝ :=
  ∑ i : Fin m → Bool, cf la et g v m (List.ofFn i)/Qm la et g v m*ei (g (v++List.ofFn i))

lemma Qm_step (hl : Rt β la) (he : Rt β et) (g : List Bool → Bool) (v : List Bool) (m : ℕ) :
    Qm la et g v (m+1) = Qm la et g v m*(1+Um la et g v m) := by
  have q := (Qm_pos hl he g v m).ne'
  rw [Qm_succ (hl.toAdd (v.length+m+1)) (he.toAdd _) g v m (by omega),Um,mul_add,mul_one,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by field_simp

/-- The weights 2^m λ[vx]η[g(vx)]/Q sum to 1. -/
lemma wt_sum (hl : Rt β la) (he : Rt β et) (g : List Bool → Bool) (v : List Bool) (m : ℕ) :
    ∑ i : Fin m → Bool, 2^m*(la (v++List.ofFn i)*et (ap g (v++List.ofFn i)))/Qm la et g v m = 1 := by
  rw [← Finset.sum_div,← Finset.mul_sum,← Sw_ofFn m fun x => la (v++x)*et (ap g (v++x))]
  exact div_self (Qm_pos hl he g v m).ne'

lemma cf_le (hl : Rt β la) (he : Rt β et) (g : List Bool → Bool) (v : List Bool) (m : ℕ)
    (x : List Bool) : |cf la et g v m x/Qm la et g v m| ≤
      cc β*(2^m*(la (v++x)*et (ap g (v++x)))/Qm la et g v m) := by
  have q := Qm_pos hl he g v m
  rw [abs_div,abs_of_pos q,← mul_div_assoc,cf,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^m)]
  refine div_le_div_of_nonneg_right ?_ q.le
  have := mul_le_mul_of_nonneg_left (hl.dd_le he (v++x) (ap g (v++x)))
    (by positivity : (0:ℝ) ≤ 2^m)
  linarith

lemma Um_le (hl : Rt β la) (he : Rt β et) (g : List Bool → Bool) (v : List Bool) (m : ℕ) :
    |Um la et g v m| ≤ cc β := by
  calc _ ≤ ∑ i : Fin m → Bool,
        cc β*(2^m*(la (v++List.ofFn i)*et (ap g (v++List.ofFn i)))/Qm la et g v m) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul,abs_ei,mul_one]; exact cf_le hl he g v m _
    _ = _ := by rw [← Finset.mul_sum,wt_sum hl he,mul_one]

/-- The lower bound for the denominators. -/
lemma Qm_low (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) (g : List Bool → Bool)
    (v : List Bool) : ∀ m, (4*β*(1-β))^m*(la v*et (ap g v)) ≤ Qm la et g v m
  | 0 => by rw [Qm_zero,pow_zero,one_mul]
  | m+1 => by
    have a := Qm_low h' h hl he g v m
    have b := (abs_le.1 (Um_le hl he g v m)).1
    have q := Qm_pos hl he g v m
    have e : 4*β*(1-β) = 1-cc β := by unfold cc; ring
    have c := cc_lt h h'
    rw [e] at a ⊢
    rw [Qm_step hl he,pow_succ]
    calc _ = (1-cc β)^m*(la v*et (ap g v))*(1-cc β) := by ring
      _ ≤ Qm la et g v m*(1-cc β) := mul_le_mul_of_nonneg_right a (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) q.le

lemma Rt.up (h0 : 0 ≤ β) (hl : Rt β la) (v : List Bool) :
    ∀ x : List Bool, la (v++x) ≤ β^x.length*la v := by
  intro x
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x i ih =>
    rw [← List.append_assoc,List.length_append,List.length_singleton,pow_succ]
    calc _ ≤ β*la (v++x) := hl.le _ i
      _ ≤ β*(β^x.length*la v) := mul_le_mul_of_nonneg_left ih h0
      _ = _ := by ring

lemma ap_app_take (g : List Bool → Bool) (v x : List Bool) :
    ∃ y : List Bool, y.length = x.length ∧ ap g (v++x) = ap g v++y := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨[],rfl,by simp⟩
  | append_singleton x i ih =>
    obtain ⟨y,h1,h2⟩ := ih
    exact ⟨y++[i ^^ g (v++x)],by simp [h1],by rw [← List.append_assoc,ap_snoc,h2,List.append_assoc]⟩

/-- The largest weight is at most r^m. -/
lemma wt_le (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) (g : List Bool → Bool)
    (v : List Bool) (m : ℕ) (x : List Bool) (hx : x.length = m) :
    2^m*(la (v++x)*et (ap g (v++x)))/Qm la et g v m ≤ rr β^m := by
  have h0 : 0 ≤ β := by linarith
  have q := Qm_pos hl he g v m
  obtain ⟨y,hy,e⟩ := ap_app_take g v x
  have a := hl.up h0 v x
  have b := he.up h0 (ap g v) y
  rw [hy] at b
  rw [hx] at a b
  rw [div_le_iff₀ q,e]
  have p : 0 < la v*et (ap g v) := mul_pos (hl.pos _) (he.pos _)
  have r0 := rr_pos h h'
  calc _ ≤ 2^m*((β^m*la v)*(β^m*et (ap g v))) := mul_le_mul_of_nonneg_left
        (mul_le_mul a b (he.pos _).le (mul_nonneg (by positivity) (hl.pos _).le)) (by positivity)
    _ = rr β^m*((4*β*(1-β))^m*(la v*et (ap g v))) := by
        have : rr β*(4*β*(1-β)) = 2*β*β := by
          unfold rr; have : 1-β ≠ 0 := by linarith
          field_simp; ring
        rw [← mul_assoc (rr β^m),← mul_pow,this,mul_pow,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Qm_low h' h hl he g v m) (by positivity)

/-- The sum of the squares of the relative coefficients. -/
lemma sq_sum (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et) (g : List Bool → Bool)
    (v : List Bool) (m : ℕ) :
    ∑ i : Fin m → Bool, (cf la et g v m (List.ofFn i)/Qm la et g v m)^2 ≤ cc β^2*rr β^m := by
  have q := Qm_pos hl he g v m
  calc _ ≤ ∑ i : Fin m → Bool, cc β^2*rr β^m*
        (2^m*(la (v++List.ofFn i)*et (ap g (v++List.ofFn i)))/Qm la et g v m) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have a := cf_le hl he g v m (List.ofFn i)
        have b := wt_le h' h hl he g v m (List.ofFn i) (by simp)
        have w0 : 0 ≤ 2^m*(la (v++List.ofFn i)*et (ap g (v++List.ofFn i)))/Qm la et g v m :=
          div_nonneg (mul_nonneg (by positivity) (mul_nonneg (hl.pos _).le (he.pos _).le)) q.le
        generalize 2^m*(la (v++List.ofFn i)*et (ap g (v++List.ofFn i)))/Qm la et g v m = w at *
        rw [← sq_abs]
        calc _ ≤ (cc β*w)^2 := pow_le_pow_left₀ (abs_nonneg _) a 2
          _ = cc β^2*(w*w) := by ring
          _ ≤ cc β^2*(rr β^m*w) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right b w0) (sq_nonneg _)
          _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum,wt_sum hl he,mul_one]

/-! ### Powers -/

/-- ψ is nonnegative on positive numbers and ψ(x(1+u)) ≤ ψ(x)(1+au+Cu²) for |u| ≤ 1/9. -/
def Pw (ψ : ℝ → ℝ) (a C : ℝ) : Prop := (∀ x, 0 < x → 0 ≤ ψ x) ∧ 0 ≤ C ∧
  ∀ x u, 0 < x → |u| ≤ 1/9 → ψ (x*(1+u)) ≤ ψ x*(1+a*u+C*u^2)

lemma Pw.one : Pw (fun _ => 1) 0 0 := ⟨fun _ _ => zero_le_one,le_rfl,fun x u _ _ => by simp⟩
lemma Pw.id : Pw (fun x => x) 1 0 := ⟨fun _ h => h.le,le_rfl,fun x u _ _ => by simp⟩
lemma Pw.inv : Pw (fun x => x⁻¹) (-1) 2 := ⟨fun _ h => (inv_pos.2 h).le,by norm_num,
  fun x u hx hu => by
    have := abs_le.1 hu
    have p : 0 < 1+u := by linarith
    show (x*(1+u))⁻¹ ≤ x⁻¹*(1+-1*u+2*u^2)
    rw [mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hx).le
    rw [inv_le_iff_one_le_mul₀ p]
    nlinarith [mul_nonneg (sq_nonneg u) (by linarith : 0 ≤ 1+2*u)]⟩

lemma Pw.mul {φ ψ : ℝ → ℝ} {a c A C : ℝ} (h : Pw φ a A) (k : Pw ψ c C) :
    ∃ D, Pw (fun x => φ x*ψ x) (a+c) D := by
  refine ⟨|a| * |c|+A+C+|a| * C+|c| * A+A*C,fun x hx => mul_nonneg (h.1 x hx) (k.1 x hx),?_,
    fun x u hx hu => ?_⟩
  · have := h.2.1; have := k.2.1; positivity
  · have p : 0 < x*(1+u) := mul_pos hx (by linarith [(abs_le.1 hu).1])
    have h1 := h.2.2 x u hx hu
    have k1 := k.2.2 x u hx hu
    have hA := h.2.1
    have hC := k.2.1
    have f0 := h.1 x hx
    have g0 := k.1 x hx
    have u1 : |u| ≤ 1 := hu.trans (by norm_num)
    have u2 : u^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) u1
    have e1 : a*c ≤ |a| * |c| := by rw [← abs_mul]; exact le_abs_self _
    have e2 : a*C*u ≤ |a| * C := by
      calc _ ≤ |a*C*u| := le_abs_self _
        _ = |a| * C*|u| := by rw [abs_mul,abs_mul,abs_of_nonneg hC]
        _ ≤ |a| * C*1 := mul_le_mul_of_nonneg_left u1 (by positivity)
        _ = _ := mul_one _
    have e3 : c*A*u ≤ |c| * A := by
      calc _ ≤ |c*A*u| := le_abs_self _
        _ = |c| * A*|u| := by rw [abs_mul,abs_mul,abs_of_nonneg hA]
        _ ≤ |c| * A*1 := mul_le_mul_of_nonneg_left u1 (by positivity)
        _ = _ := mul_one _
    have e4 : A*C*u^2 ≤ A*C := by nlinarith [mul_nonneg hA hC]
    calc _ ≤ (φ x*(1+a*u+A*u^2))*(ψ x*(1+c*u+C*u^2)) :=
          mul_le_mul h1 k1 (k.1 _ p) ((h.1 _ p).trans h1)
      _ = φ x*ψ x*(1+(a+c)*u+(a*c+A+C+a*C*u+c*A*u+A*C*u^2)*u^2) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg f0 g0)
          have := mul_le_mul_of_nonneg_right (show a*c+A+C+a*C*u+c*A*u+A*C*u^2 ≤
            |a| * |c|+A+C+|a| * C+|c| * A+A*C by linarith) (sq_nonneg u)
          linarith

lemma Pw.pow {ψ : ℝ → ℝ} {a A : ℝ} (h : Pw ψ a A) : ∀ N : ℕ, ∃ c C, Pw (fun x => ψ x^N) c C
  | 0 => ⟨0,0,by simpa using Pw.one⟩
  | N+1 => by
    obtain ⟨c,C,q⟩ := h.pow N
    obtain ⟨D,q⟩ := q.mul h
    exact ⟨_,D,by simpa only [pow_succ] using q⟩

/-! ### Moments -/
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : Ω → List Bool → Bool} {b : ℕ}

omit [MeasurableSpace Ω] in
lemma Dp_co (v : List Bool) (m : ℕ) (i : Fin m → Bool) : Dp s (v.length+m) fun ω =>
    cf la et (s ω) v m (List.ofFn i)/Qm la et (s ω) v m :=
  (Dp_cf la et v (by simp)).comp₂ (Dp_Qm la et v m) (· / ·)
omit [MeasurableSpace Ω] in
lemma Dp_Um (v : List Bool) (m : ℕ) : Dp s (v.length+m+1) fun ω => Um la et (s ω) v m :=
  Dp.sum _ fun i _ => ((Dp_co v m i).mono (Nat.le_succ _)).comp₂
    (by have := Dp_ei (s := s) (v++List.ofFn i)
        rwa [List.length_append,List.length_ofFn] at this) (· * ·)

/-- **(8)**, with a weight. -/
lemma eight (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (v : List Bool) (m : ℕ) {F : Ω → ℝ} (hF : Dp s (v.length+m) F) (F0 : ∀ ω, 0 ≤ F ω) :
    ∫ ω, F ω*Um la et (s ω) v m ∂μ = 0 ∧
    ∫ ω, F ω*Um la et (s ω) v m^2 ∂μ ≤ 2^b*(cc β^2*rr β^m)*∫ ω, F ω ∂μ := by
  have L : ∀ i : Fin m → Bool, (v++List.ofFn i).length = v.length+m := fun i => by simp
  refine ⟨lin_zero S L (Dp_co v m) hF,(quad S (ofFn_inj v m) L (Dp_co v m) hF F0).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine integral_mono ((hF.comp₂ (Dp.sum _ fun i _ => (Dp_co v m i).comp (·^2)) (· * ·)).int S)
    ((hF.int S).const_mul _) fun ω => ?_
  beta_reduce
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (sq_sum h' h hl he (s ω) v m) (F0 ω)

/-- One step of the moment bound. -/
lemma mom_step (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    {ψ : ℝ → ℝ} {a C : ℝ} (hψ : Pw ψ a C) (v : List Bool) (m : ℕ) {F : Ω → ℝ}
    (hF : Dp s v.length F) (F0 : ∀ ω, 0 ≤ F ω) :
    ∫ ω, F ω*ψ (Qm la et (s ω) v (m+1)) ∂μ ≤
      (1+C*2^b*rr β^m)*∫ ω, F ω*ψ (Qm la et (s ω) v m) ∂μ := by
  have dq := Dp_Qm (s := s) la et v m
  have dF := hF.mono (Nat.le_add_right v.length m)
  have dG : Dp s (v.length+m) fun ω => F ω*ψ (Qm la et (s ω) v m) := dF.comp₂ dq fun x y => x*ψ y
  have G0 : ∀ ω, 0 ≤ F ω*ψ (Qm la et (s ω) v m) := fun ω =>
    mul_nonneg (F0 ω) (hψ.1 _ (Qm_pos hl he _ v m))
  have dU := Dp_Um (s := s) (la := la) (et := et) v m
  have dG' := dG.mono (Nat.le_succ _)
  obtain ⟨z1,z2⟩ := eight S h' h hl he v m dG G0
  have c1 := cc_lt h h'
  have c0 : 0 ≤ cc β := cc_nonneg
  have i1 := dG.int S
  have i2 : Integrable (fun ω => a*(F ω*ψ (Qm la et (s ω) v m)*Um la et (s ω) v m)) μ :=
    (dG'.comp₂ dU fun x y => a*(x*y)).int S
  have i3 : Integrable (fun ω => C*(F ω*ψ (Qm la et (s ω) v m)*Um la et (s ω) v m^2)) μ :=
    (dG'.comp₂ dU fun x y => C*(x*y^2)).int S
  have i12 : Integrable (fun ω => F ω*ψ (Qm la et (s ω) v m)+
    a*(F ω*ψ (Qm la et (s ω) v m)*Um la et (s ω) v m)) μ := i1.add i2
  have i0 : Integrable (fun ω => F ω*ψ (Qm la et (s ω) v (m+1))) μ :=
    ((hF.mono (Nat.le_add_right _ _)).comp₂ (Dp_Qm la et v (m+1)) fun x y => x*ψ y).int S
  have I0 : 0 ≤ ∫ ω, F ω*ψ (Qm la et (s ω) v m) ∂μ := integral_nonneg G0
  calc _ ≤ ∫ ω, (F ω*ψ (Qm la et (s ω) v m)+a*(F ω*ψ (Qm la et (s ω) v m)*Um la et (s ω) v m)+
        C*(F ω*ψ (Qm la et (s ω) v m)*Um la et (s ω) v m^2)) ∂μ := by
        refine integral_mono i0 (i12.add i3) fun ω => ?_
        have := hψ.2.2 _ _ (Qm_pos hl he (s ω) v m) ((Um_le hl he (s ω) v m).trans c1.le)
        beta_reduce
        rw [Qm_step hl he]
        have := mul_le_mul_of_nonneg_left this (F0 ω)
        linarith
    _ = ∫ ω, F ω*ψ (Qm la et (s ω) v m) ∂μ+
        C*∫ ω, F ω*ψ (Qm la et (s ω) v m)*Um la et (s ω) v m^2 ∂μ := by
        rw [integral_add i12 i3,integral_add i1 i2,integral_const_mul,integral_const_mul,z1,
          mul_zero,add_zero]
    _ ≤ _ := by
        have r0 : 0 ≤ rr β^m := pow_nonneg (rr_pos h h').le m
        have : cc β^2 ≤ 1 := pow_le_one₀ c0 (by linarith)
        have t := mul_le_mul_of_nonneg_left z2 hψ.2.1
        have u : C*(2^b*(cc β^2*rr β^m)*∫ ω, F ω*ψ (Qm la et (s ω) v m) ∂μ) ≤
            C*(2^b*(1*rr β^m)*∫ ω, F ω*ψ (Qm la et (s ω) v m) ∂μ) := by
          have := hψ.2.1
          gcongr
        linarith

/-- **The moment bound**, uniformly in v and m. -/
theorem moment (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    {ψ : ℝ → ℝ} {a C : ℝ} (hψ : Pw ψ a C) (v : List Bool) {F : Ω → ℝ}
    (hF : Dp s v.length F) (F0 : ∀ ω, 0 ≤ F ω) (m : ℕ) :
    ∫ ω, F ω*ψ (Qm la et (s ω) v m) ∂μ ≤
      Real.exp (C*2^b/(1-rr β))*∫ ω, F ω*ψ (la v*et (ap (s ω) v)) ∂μ := by
  have r0 := (rr_pos h h').le
  have r1 := rr_lt h'
  have hC := hψ.2.1
  have key : ∀ m, ∫ ω, F ω*ψ (Qm la et (s ω) v m) ∂μ ≤
      Real.exp (C*2^b*∑ j ∈ Finset.range m, rr β^j)*∫ ω, F ω*ψ (la v*et (ap (s ω) v)) ∂μ := by
    intro m
    induction m with
    | zero => simp [Qm_zero]
    | succ m ih =>
      refine (mom_step S h' h hl he hψ v m hF F0).trans ?_
      rw [Finset.sum_range_succ,mul_add,Real.exp_add]
      have e : 1+C*2^b*rr β^m ≤ Real.exp (C*2^b*rr β^m) := by
        rw [add_comm]; exact Real.add_one_le_exp _
      have p : 0 ≤ C*2^b*rr β^m := by positivity
      calc _ ≤ Real.exp (C*2^b*rr β^m)*_ := mul_le_mul e ih (integral_nonneg fun ω =>
            mul_nonneg (F0 ω) (hψ.1 _ (Qm_pos hl he _ v m))) (Real.exp_pos _).le
        _ = _ := by ring
  refine (key m).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (integral_nonneg fun ω =>
    mul_nonneg (F0 ω) (hψ.1 _ (mul_pos (hl.pos _) (he.pos _)))))
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_geometric_of_lt_one r0 r1]
  exact (summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun j _ => pow_nonneg r0 j

/-- The second moment of an increment. -/
theorem incr (S : Sgn b μ s) (h' : β < 2/3) (h : 1/2 ≤ β) (hl : Rt β la) (he : Rt β et)
    (v : List Bool) (m : ℕ) :
    ∫ ω, (Qm la et (s ω) v (m+1)-Qm la et (s ω) v m)^2 ∂μ ≤
      2^b*rr β^m*∫ ω, Qm la et (s ω) v m^2 ∂μ := by
  have dq := (Dp_Qm (s := s) la et v m).comp (·^2)
  have z := (eight S h' h hl he v m dq fun ω => sq_nonneg _).2
  have e : ∀ ω, (Qm la et (s ω) v (m+1)-Qm la et (s ω) v m)^2 =
      Qm la et (s ω) v m^2*Um la et (s ω) v m^2 := fun ω => by rw [Qm_step hl he]; ring
  simp_rw [e]
  refine z.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun ω => sq_nonneg _))
  have r0 : 0 ≤ rr β^m := pow_nonneg (rr_pos h h').le m
  have : cc β^2 ≤ 1 := pow_le_one₀ cc_nonneg (by linarith [cc_lt h h'])
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

#print axioms moment
#print axioms incr
end Kol.Mt
