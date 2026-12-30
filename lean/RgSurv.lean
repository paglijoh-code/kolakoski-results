import RgConv

/-!
# structure/decoding-group-random-elements, Theorem H: the split seen by a survivor
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open MeasureTheory
open ProbabilityTheory
open Filter

/-- **(II), counts**: for n ≥ 2 an element with a fixed string has at least four. -/
theorem fx_four : ∀ (n : ℕ) (w : Pn (n+2)), w ∈ Ga (n+2) → 0 < fx (n+2) w → 4 ≤ fx (n+2) w
  | 0,w,hw,h => by
    rcases Ei_01 (n := 1) w with e | e
    · rw [fx_Ei hw e] at h; exact absurd h (lt_irrefl _)
    · exact (fx_two hw e).ge
  | n+1,w,hw,h => by
    have q : w ∈ Lk (n+3) := by_contra fun q => by
      have h : 0 < fx (n+3) w := h
      rw [fx_off hw q] at h; exact lt_irrefl _ h
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_Lg.1 q
    have hu : u ∈ Ga (n+2) := Gp.lam_fst hp
    have hv : v ∈ Ga (n+2) := Gp.lam_fst (Gp.lam_swap hp)
    have e : fx (n+3) (Jn (n+2) (u,v)) = fx (n+2) u+fx (n+2) v := fx_J (u,v)
    change 0 < fx (n+3) _ at h
    change 4 ≤ fx (n+3) _
    rw [e] at h ⊢
    rcases Nat.eq_zero_or_pos (fx (n+2) u) with z | z
    · have := fx_four n v hv (by omega); omega
    · have := fx_four n u hu z; omega

/-- **The survivor pair law**: g uniform among the elements with F_n(g) > 0, then a uniform ordered pair
of different fixed strings; the mean of φ(F_n, D). -/
noncomputable def rE (n : ℕ) (φ : ℕ → ℕ → ℝ) : ℝ :=
  Ex n (fun g => if 0 < fx n g then
    (∑ k ∈ range n, (cx n k g:ℝ)*φ (fx n g) k)/((fx n g:ℝ)*(fx n g-1)) else 0)/sv n

/-- The density of the survivor pair law relative to the pair-tilted law. -/
noncomputable def cW (n F : ℕ) : ℝ := Ex n (fun g => (fx n g:ℝ)*(fx n g-1))/(sv n*((F:ℝ)*(F-1)))

lemma Ex_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → Pn n → ℝ) :
    ∑ k ∈ s, Ex n (f k) = Ex n fun g => ∑ k ∈ s, f k g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact (Ex_const _).symm
  | insert a s ha ih =>
    rw [sum_insert ha,ih,← Ex_add]
    exact Ex_congr fun g _ => (sum_insert ha).symm

/-- *Change of law*: dR_n/dQ_n = (4n − 5)/(Pr(F_n > 0)F_n(F_n − 1)). -/
theorem change {n : ℕ} (hn : 2 ≤ n) (φ : ℕ → ℕ → ℝ) : rE n φ = tE n fun F k => cW n F*φ F k := by
  have p := pairs_pos hn
  have s := sv_pos' hn
  unfold rE tE
  rw [Ex_sum]
  obtain ⟨P,hP⟩ : ∃ P, P = Ex n fun g => (fx n g:ℝ)*(fx n g-1) := ⟨_,rfl⟩
  rw [← hP] at p ⊢
  rw [div_eq_div_iff s.ne' p.ne',mul_comm _ P,mul_comm _ (sv n),← Ex_mul,← Ex_mul]
  refine Ex_congr fun g _ => ?_
  unfold cW
  rw [← hP]
  split_ifs with h
  · rw [sum_div,mul_sum,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← div_div]
    field_simp
  · rw [Nat.eq_zero_of_not_pos h]; simp

/-- Functions of the size alone: the survivor pair law has the survivor law as size marginal. -/
theorem size_marg {n : ℕ} (hn : 2 ≤ n) (χ : ℕ → ℝ) : rE n (fun F _ => χ F) = sE n χ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold rE sE
  refine congrArg (· / _) (Ex_congr fun g hg => ?_)
  split_ifs with h
  · have f := fx_four m g hg h
    have f' : (4:ℝ) ≤ fx (m+2) g := by exact_mod_cast f
    have e : (fx (m+2) g:ℝ)^2 = fx (m+2) g+∑ k ∈ range (m+2), (cx (m+2) k g:ℝ) := by
      exact_mod_cast fx_sq (m+2) g hg
    have e : ∑ k ∈ range (m+2), (cx (m+2) k g:ℝ) = (fx (m+2) g:ℝ)*(fx (m+2) g-1) := by linarith
    have ne : (fx (m+2) g:ℝ)*(fx (m+2) g-1) ≠ 0 := by
      have : (0:ℝ) < fx (m+2) g-1 := by linarith
      positivity
    rw [← sum_mul,e,mul_div_cancel_left₀ _ ne]
  · rfl

/-- The survivor pair mean of f(F_n/n, D/n). -/
noncomputable def rA (n : ℕ) (f : ℝ × ℝ → ℝ) : ℝ := rE n fun F k => f ((F:ℝ)/n,(k:ℝ)/n)
lemma rA_mono {n : ℕ} (hn : 2 ≤ n) {f g : ℝ × ℝ → ℝ} (h : ∀ p ∈ Dm, f p ≤ g p) : rA n f ≤ rA n g := by
  have np : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold rA rE
  refine div_le_div_of_nonneg_right (Ex_mono fun g hg => ?_) (sv_pos m).le
  split_ifs with q
  · have f' : (4:ℝ) ≤ fx (m+2) g := by exact_mod_cast fx_four m g hg q
    refine div_le_div_of_nonneg_right (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h _
      ⟨by positivity,by positivity,(div_le_one np).2 (by exact_mod_cast (mem_range.1 hk).le)⟩)
      (Nat.cast_nonneg _)) (mul_nonneg (by linarith) (by linarith))
  · exact le_rfl

/-- 8/max(x, ε)². -/
noncomputable def wE (ε x : ℝ) : ℝ := 8/(max x ε)^2
lemma wE_cont {ε : ℝ} (he : 0 < ε) : Continuous (wE ε) := by
  unfold wE
  have c : Continuous fun x : ℝ => (max x ε)^2 := by fun_prop
  exact continuous_const.div c fun x => (pow_pos (lt_max_of_lt_right he) 2).ne'
lemma wE_nonneg (ε x : ℝ) : 0 ≤ wE ε x := by unfold wE; positivity
lemma wE_le {ε : ℝ} (he : 0 < ε) (x : ℝ) : wE ε x ≤ 8/ε^2 := by
  unfold wE
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ he.le (le_max_right _ _) 2)

/-- The density is uniformly close to 8/x² on x ≥ ε. -/
lemma cW_near {ε δ : ℝ} (he : 0 < ε) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ F : ℕ, ε < (F:ℝ)/n →
    |cW n F-wE ε ((F:ℝ)/n)| ≤ δ := by
  obtain ⟨c,C,hC,hF⟩ := theorem_F
  have ln : Tendsto (fun n : ℕ => Real.log n/n) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have iv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_nhds_zero_nat
  have s1 : Tendsto (fun n : ℕ => 1/sv n/n) atTop (nhds 2) := by
    have a : Tendsto (fun n : ℕ => 2+2*(Real.log n/n)+c*(n:ℝ)⁻¹) atTop (nhds (2+2*0+c*0)) :=
      (tendsto_const_nhds.add (ln.const_mul 2)).add (iv.const_mul c)
    have b : Tendsto (fun n : ℕ => 1/sv n/n-(2+2*(Real.log n/n)+c*(n:ℝ)⁻¹)) atTop (nhds 0) := by
      have z : Tendsto (fun n : ℕ => C*(Real.log n/n)*(n:ℝ)⁻¹) atTop (nhds (C*0*0)) := (ln.const_mul C).mul iv
      rw [mul_zero] at z
      refine squeeze_zero_norm' (eventually_atTop.2 ⟨2,fun n hn => ?_⟩) z
      have np : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
      have e : 1/sv n/n-(2+2*(Real.log n/n)+c*(n:ℝ)⁻¹) = (1/sv n-(2*n+2*Real.log n+c))*(n:ℝ)⁻¹ := by
        generalize 1/sv n = s; field_simp
      rw [e,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.2 np)]
      exact mul_le_mul_of_nonneg_right (hF n hn) (inv_pos.2 np).le
    have := b.add a
    simpa using this
  -- the density is (1/sv n/n)(4 − 5/n)/(x(x − 1/n))
  have up : Tendsto (fun n : ℕ => 1/sv n/n*(4-5*(n:ℝ)⁻¹)) atTop (nhds (2*(4-5*0))) :=
    s1.mul (tendsto_const_nhds.sub (iv.const_mul 5))
  have up2 : Tendsto (fun n : ℕ => (|1/sv n/n*(4-5*(n:ℝ)⁻¹)-8| * 2+16*(n:ℝ)⁻¹/ε)/ε^2) atTop
      (nhds ((|2*(4-5*0)-8| * 2+16*0/ε)/ε^2)) :=
    ((((up.sub_const 8).abs).mul_const 2).add ((iv.const_mul 16).div_const ε)).div_const _
  norm_num at up2
  filter_upwards [up2.eventually_lt_const hδ,eventually_ge_atTop 2,iv.eventually_lt_const (half_pos he)]
    with n h1 hn h2 F hx
  have np : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ h1.le
  have m : Ex n (fun g => (fx n g:ℝ)*(fx n g-1)) = 4*(n:ℝ)-5 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [mean_pairs]; push_cast; ring
  have sp := sv_pos' hn
  obtain ⟨x,xe⟩ : ∃ x, x = (F:ℝ)/n := ⟨_,rfl⟩
  have Fe : (F:ℝ) = x*n := by rw [xe]; field_simp
  unfold cW wE
  rw [m,← xe,Fe]
  rw [← xe] at hx
  rw [max_eq_left hx.le]
  obtain ⟨i,hi⟩ : ∃ i, i = (n:ℝ)⁻¹ := ⟨_,rfl⟩
  have ip : 0 < i := by rw [hi]; positivity
  have ni : (n:ℝ) = 1/i := by rw [hi]; field_simp
  rw [← hi] at h2 ⊢
  obtain ⟨A,hA⟩ : ∃ A, A = (sv n)⁻¹/n*(4-5*i) := ⟨_,rfl⟩
  rw [← hA]
  have x0 : 0 < x := by linarith
  have y0 : x/2 ≤ x-i := by linarith
  have y1 : 0 < x-i := by linarith
  have e : (4*(n:ℝ)-5)/(sv n*(x*n*(x*n-1))) = A/(x*(x-i)) := by
    have t1 : 4*(n:ℝ)-5 = n*(4-5*i) := by rw [hi]; field_simp
    have t2 : x*(n:ℝ)-1 = n*(x-i) := by rw [hi]; field_simp
    rw [t1,t2,hA]
    have := np.ne'
    field_simp
  rw [e]
  have id : A/(x*(x-i))-8/x^2 = ((A-8)+8*i/x)/(x*(x-i)) := by field_simp; ring
  rw [id,abs_div,abs_of_pos (show 0 < x*(x-i) by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  have k1 : |A-8+8*i/x| ≤ |A-8|+8*i/ε := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) he hx.le
  have k2 : ε^2 ≤ 2*(x*(x-i)) := by nlinarith
  calc |A-8+8*i/x| * ε^2 ≤ (|A-8|+8*i/ε)*(2*(x*(x-i))) :=
        mul_le_mul k1 k2 (by positivity) (by positivity)
    _ = _ := by ring

/-- The survivor pair law against the weighted pair-tilted law, for small sizes cut at ε. -/
theorem near_cut {ε : ℝ} (he : 0 < ε) {B : ℝ} (hB : 0 ≤ B) : ∀ᶠ n : ℕ in atTop, ∀ ψ : ℝ → ℝ,
    (∀ t, |ψ t| ≤ B) →
    |rA n (fun p => ψ p.2)-tA n (fun p => wE ε p.1*ψ p.2)| ≤ B*(6*ε) := by
  obtain ⟨C,hC,hG⟩ := G_small he
  have L0 : 0 ≤ 2/ε := by positivity
  obtain ⟨D,hD,hE⟩ := theorem_E (L := 2/ε) L0 zero_le_one le_rfl
  have iv : Tendsto (fun n : ℕ => C/(n:ℝ)+8/ε^2*Real.exp 2*(D/n)) atTop (nhds (0+8/ε^2*Real.exp 2*0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).add ((tendsto_const_div_atTop_nhds_zero_nat D).const_mul _)
  rw [mul_zero,add_zero] at iv
  filter_upwards [cW_near he (half_pos he),eventually_ge_atTop 2,iv.eventually_lt_const (half_pos he)]
    with n h1 hn h2 ψ hψ
  have av := tA_avg hn
  have np : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have cW0 : ∀ F : ℕ, 0 ≤ cW n F := fun F => by
    unfold cW
    refine div_nonneg (pairs_pos hn).le (mul_nonneg (sv_pos' hn).le ?_)
    rcases Nat.eq_zero_or_pos F with z | z
    · rw [z]; simp
    · have : (1:ℝ) ≤ F := by exact_mod_cast z
      exact mul_nonneg (by linarith) (by linarith)
  -- everything as tilted means of functions of (F, k)
  have fl : ∀ F : ℕ, ⌊(F:ℝ)/n*n+1/2⌋₊ = F := fun F => by
    rw [div_mul_cancel₀ _ np.ne']
    exact (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith,by linarith⟩
  have e1 : rA n (fun p => ψ p.2) = tA n fun p => cW n ⌊p.1*n+1/2⌋₊*ψ p.2 := by
    unfold rA tA
    rw [change hn]
    congr 1; funext F k
    beta_reduce
    rw [fl]
  have e3 : sE n (fun F => if (F:ℝ) ≤ ε*n then 1 else 0) =
      tA n fun p => cW n ⌊p.1*n+1/2⌋₊*(if p.1 ≤ ε then 1 else 0) := by
    rw [← size_marg hn,change hn]
    unfold tA
    congr 1; funext F k
    beta_reduce
    rw [fl]
    congr 1
    exact if_congr (div_le_iff₀ np).symm rfl rfl
  have e4 := (abs_le.1 (hE (fun _ => 1) (fun _ _ => by simp) (fun _ _ _ _ => by simp) n hn (2/ε) L0 le_rfl)).2
  have i4 : ∫ t in (0:ℝ)..1, 1*(1/((1+2*(2/ε))^2*(1+2*(1-t)*(2/ε))^2)) = 1/(1+2*(2/ε))^3 := by
    have a := dens_int (l := 2/ε) (s := 0) L0 zero_le_one
    unfold dens at a
    simp only [one_mul]
    rw [a,sub_zero,mul_one]
    have : 0 < 1+2*(2/ε) := by positivity
    generalize 1+2*(2/ε) = X at *
    field_simp
  rw [i4] at e4
  have e5 : tE n (fun F _ => Real.exp (-(2/ε)*F/n)*1) = tA n fun p => Real.exp (-(2/ε)*p.1) := by
    unfold tA
    congr 1; funext F _
    rw [mul_one]; congr 1; ring
  rw [e5] at e4
  have g := hG n hn
  rw [e3] at g
  -- the pointwise bound
  have pt : |rA n (fun p => ψ p.2)-tA n (fun p => wE ε p.1*ψ p.2)| ≤
      tA n fun p => B*(ε/2+(cW n ⌊p.1*n+1/2⌋₊*(if p.1 ≤ ε then 1 else 0)+
        8/ε^2*Real.exp 2*Real.exp (-(2/ε)*p.1))) := by
    rw [e1,← av.sub]
    have key : ∀ F k : ℕ, |cW n F*ψ ((k:ℝ)/n)-wE ε ((F:ℝ)/n)*ψ ((k:ℝ)/n)| ≤
        B*(ε/2+(cW n F*(if (F:ℝ)/n ≤ ε then 1 else 0)+8/ε^2*Real.exp 2*Real.exp (-(2/ε)*((F:ℝ)/n)))) := fun F k => by
      rw [← sub_mul,abs_mul,mul_comm]
      refine mul_le_mul (hψ _) ?_ (abs_nonneg _) hB
      have ex : 0 ≤ 8/ε^2*Real.exp 2*Real.exp (-(2/ε)*((F:ℝ)/n)) := by positivity
      split_ifs with q
      · have a := cW0 F
        have b := wE_nonneg ε ((F:ℝ)/n)
        have c := wE_le he ((F:ℝ)/n)
        have d : 1 ≤ Real.exp 2*Real.exp (-(2/ε)*((F:ℝ)/n)) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have : 2/ε*((F:ℝ)/n) ≤ 2/ε*ε := mul_le_mul_of_nonneg_left q L0
          rw [div_mul_cancel₀ _ he.ne'] at this
          linarith
        have f : 8/ε^2 ≤ 8/ε^2*Real.exp 2*Real.exp (-(2/ε)*((F:ℝ)/n)) := by
          rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) d
        rw [mul_one,abs_le]; constructor <;> linarith
      · have := h1 F (not_le.1 q)
        rw [mul_zero,zero_add]; linarith
    -- both sides are means of the same kind
    have p := pairs_pos hn
    rw [abs_le]
    have lo := fun F k => (abs_le.1 (key F k)).1
    have hi := fun F k => (abs_le.1 (key F k)).2
    have mono : ∀ φ χ : ℕ → ℕ → ℝ, (∀ F k, φ F k ≤ χ F k) → tE n φ ≤ tE n χ := fun φ χ h => by
      unfold tE
      exact div_le_div_of_nonneg_right (sum_le_sum fun k _ => Ex_mono fun g _ =>
        mul_le_mul_of_nonneg_left (h _ _) (Nat.cast_nonneg _)) p.le
    constructor
    · rw [neg_le_iff_add_nonneg,← av.add]
      refine (av.const 0).symm.le.trans ?_
      refine mono _ _ fun F k => ?_
      beta_reduce
      rw [fl]
      have := lo F k
      linarith
    · refine mono _ _ fun F k => ?_
      beta_reduce
      rw [fl]
      exact hi F k
  refine pt.trans ?_
  rw [av.mul,av.add,av.const,av.add,av.mul]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have E1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have E2 : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]; nlinarith [Real.exp_pos 1]
  have g1 : Real.exp 1*(ε/(2+ε)) ≤ 3/2*ε := by
    have : ε/(2+ε) ≤ ε/2 := div_le_div_of_nonneg_left he.le two_pos (by linarith)
    calc _ ≤ 3*(ε/2) := mul_le_mul E1.le this (by positivity) (by norm_num)
      _ = _ := by ring
  have g2 : 8/ε^2*Real.exp 2*(1/(1+2*(2/ε))^3) ≤ 9/8*ε := by
    have a : (4/ε)^3 ≤ (1+2*(2/ε))^3 := pow_le_pow_left₀ (by positivity) (by
      rw [show 2*(2/ε) = 4/ε by ring]; linarith) 3
    have b : 1/(1+2*(2/ε))^3 ≤ 1/(4/ε)^3 := one_div_le_one_div_of_le (by positivity) a
    calc _ ≤ 8/ε^2*9*(1/(4/ε)^3) := mul_le_mul (mul_le_mul_of_nonneg_left E2 (by positivity)) b
          (by positivity) (by positivity)
      _ = _ := by field_simp; norm_num
  have g3 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 e4)
    (show 0 ≤ 8/ε^2*Real.exp 2 by positivity)
  rw [mul_add] at g3
  linarith

#print axioms near_cut
end Kol.Rg
