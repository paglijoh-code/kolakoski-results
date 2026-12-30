import WeType
import WeLogs
import MsThree

/-! entropy/window-entropy, Lemmas 5 and 6: the heights with the wrong sign have a bounded cost, and the
types have cheap weights. -/
namespace Kol.We
open Finset Filter Topology Kol.Tr
variable {v : ℕ × ℕ} {m : ℝ} {D h n w : ℕ} {p e : ℕ → ℝ}

/-- Σ e(i+1) over the i in [D, h) such that the bias at the height i+1 has not the strict sign of m. -/
noncomputable def wrong (m : ℝ) (e : ℕ → ℝ) (D h : ℕ) (v : ℕ × ℕ) : ℝ :=
  ∑ i ∈ Ico D h, if 0 < m*F (i+1) v then 0 else e (i+1)

/-- **Lemma 5.** -/
theorem lemma_five (O : Wts p e) (m0 : m ≠ 0) (hD : ∀ t, D < t → |M t-m| ≤ |m|/4) (hw : w ≤ n) (h : ℕ)
    {G Q : ℝ} (hG : ∀ N, ∑ a ∈ range N, (1+(a:ℝ))^2*p a*gt2 a ≤ G)
    (hQ : ∀ N, ∑ a ∈ Ico (D+1) N, (1+(a:ℝ))^2*p a*gt2 a ≤ Q) :
    Tr.En n w (fun v => √(wrong m e D h v)) ≤ |m|⁻¹*((1+√G)*√Q) := by
  have mp : 0 < |m| := abs_pos.2 m0
  have sq (a : ℕ) : (1+(a:ℝ))^2*p a*√(gt2 a)^2 = (1+(a:ℝ))^2*p a*gt2 a := by
    rw [Real.sq_sqrt (gt2_nonneg a)]
  have key := core O (γ := fun a => √(gt2 a)) (fun a => Real.sqrt_nonneg _) hw
    (fun j hj a _ => by rw [Real.sq_sqrt (gt2_nonneg a)]; exact le_gt2 (by omega) a)
    (G := G) (fun N => by simp only [sq]; exact hG N)
    (D := D+1) (H := h+1) (Q := Q) (fun N => by simp only [sq]; exact hQ N)
  have big : Tr.En n w (fun v => √(wrong m e D h v)) ≤ Tr.En n w (fun v => 2/|m| * √(∑ t ∈ Ico (D+1) (h+1),
      e t*(F t v-M (w+t))^2)) := by
    refine En_mono fun v _ => ?_
    have c : 0 ≤ 2/|m| := by positivity
    rw [← Real.sqrt_sq c,← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    unfold wrong
    rw [← sum_Ico_add' (fun t => e t*(F t v-M (w+t))^2) D h 1,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have e0 := O.nn (i+1)
    have hi := (mem_Ico.1 hi).1
    split_ifs with q
    · positivity
    · have b := hD (w+(i+1)) (by omega)
      have b2 : m^2*(3/4) ≤ m*M (w+(i+1)) := by
        have := neg_abs_le (m*(M (w+(i+1))-m))
        rw [abs_mul] at this
        have r := mul_le_mul_of_nonneg_left b mp.le
        have s := sq_abs m
        rw [mul_sub] at this
        linarith
      have g : |m|/2 ≤ |F (i+1) v-M (w+(i+1))| := by
        have := le_abs_self (m*(M (w+(i+1))-F (i+1) v))
        rw [abs_mul,abs_sub_comm] at this
        have s := sq_abs m
        refine le_of_mul_le_mul_left ?_ mp
        have := sq_nonneg m
        push Not at q
        linarith
      have g2 := pow_le_pow_left₀ (by positivity) g 2
      rw [sq_abs] at g2
      have : 1 ≤ (2/|m|)^2*(F (i+1) v-M (w+(i+1)))^2 := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left g2 (sq_nonneg (2/|m|)))
        field_simp
      calc e (i+1) ≤ e (i+1)*((2/|m|)^2*(F (i+1) v-M (w+(i+1)))^2) := le_mul_of_one_le_right e0 this
        _ = _ := by ring
  refine big.trans ?_
  have pull (f : ℕ × ℕ → ℝ) (c : ℝ) : Tr.En n w (fun v => c*f v) = c*Tr.En n w f := by
    unfold Tr.En; rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  rw [pull]
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans (le_of_eq ?_)
  ring

/-- A power of two near x. -/
lemma near_two {x : ℝ} (hx : 1 ≤ x) : ∃ l : ℕ, (2:ℝ)^l ≤ x ∧ x < 2*2^l := by
  obtain ⟨l,a,b⟩ := exists_nat_pow_near hx (show (1:ℝ) < 2 by norm_num)
  exact ⟨l,a,by rwa [pow_succ,mul_comm] at b⟩

lemma lt_two (l : ℕ) : (l:ℝ)+1 ≤ 2^l := by exact_mod_cast Nat.lt_two_pow_self

lemma exp_sum (l D h : ℕ) : ∑ i ∈ Ico D h, Real.exp (-(((i:ℝ)+1)/2^l)) ≤ 2^l := by
  have t0 : (0:ℝ) < 2^l := by positivity
  set r := Real.exp (-(1/2^l)) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  have e (i : ℕ) : Real.exp (-(((i:ℝ)+1)/2^l)) = r*r^i := by
    rw [← pow_succ',hr,← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have s := (hasSum_geometric_of_lt_one r0.le r1).mul_left r
  have := sum_le_hasSum (Ico D h) (fun i _ => by positivity) s
  simp only [e]
  refine this.trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by linarith)]
  have g := Real.add_one_le_exp (1/(2:ℝ)^l)
  have rr : r*Real.exp (1/2^l) = 1 := by rw [hr,← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_left g r0.le
  rw [rr] at this
  have := mul_le_mul_of_nonneg_left this t0.le
  have c : (2:ℝ)^l*(1/2^l) = 1 := by field_simp
  have : (2:ℝ)^l*(r*(1/2^l+1)) = r*(2^l*(1/2^l))+2^l*r := by ring
  rw [c] at this
  linarith

/-- **Lemma 6 (a)**, the cost of a type in terms of its wrong signs. -/
theorem weight_a (m : ℝ) (D h : ℕ) : ∃ q : List Bool × (Fin h → Bool) → ℝ, Sub q ∧ ∀ v, Pc v →
    0 < q (ht h v) ∧ -Real.log (q (ht h v)) ≤ Real.log 4+D*Real.log 2+2+4*√(wrong m (fun t => (t:ℝ)) D h v) := by
  obtain ⟨q,s,H⟩ := type_weight m D h (h+1) (fun l i => ((i:ℝ)+1)/2^l) fun l i => by positivity
  refine ⟨q,s,fun v hv => ⟨(H v hv).1,?_⟩⟩
  set z := wrong m (fun t => (t:ℝ)) D h v with hz
  have z0 : 0 ≤ z := sum_nonneg fun i _ => by split_ifs <;> positivity
  have zh : √z ≤ h := by
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _,?_⟩
    have : z ≤ ∑ i ∈ range h, (h:ℝ) := by
      refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (f := fun _ => (h:ℝ)) (fun i hi => mem_range.2 (mem_Ico.1 hi).2) fun _ _ _ => by positivity)
      have := (mem_Ico.1 hi).2
      split_ifs
      · positivity
      · exact Nat.cast_le.2 this
    rw [sum_const,card_range,nsmul_eq_mul] at this
    linarith [sq (h:ℝ)]
  obtain ⟨l,l1,l2⟩ := near_two (le_max_left 1 √z)
  have mx : max 1 √z ≤ 1+√z := max_le (by linarith [Real.sqrt_nonneg z]) (by linarith)
  have t := lt_two l
  have lh : l ≤ h+1 := by exact_mod_cast (by linarith : (l:ℝ) ≤ h+1)
  have c := (H v hv).2 l lh
  rw [sum_add_distrib] at c
  have p : (0:ℝ) < 2^l := by positivity
  have c1 : ∑ i ∈ Ico D h, (if 0 < m*F (i+1) v then 0 else ((i:ℝ)+1)/2^l) = z/2^l := by
    rw [hz,wrong,sum_div]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have c2 : z/2^l ≤ 2*√z := by
    rw [div_le_iff₀ p]
    have := mul_le_mul_of_nonneg_left ((le_max_right 1 √z).trans l2.le) (Real.sqrt_nonneg z)
    rw [Real.mul_self_sqrt z0] at this
    linarith
  have c3 := exp_sum l D h
  have c4 : ((l:ℝ)+1)*Real.log 2 ≤ 2^l :=
    (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])).trans t
  rw [c1] at c
  linarith

lemma log_root {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2*√x := by
  have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at this
  linarith

/-- **Lemma 6 (b)**, the cost of an h-type in terms of the number of its wrong signs. -/
theorem weight_b (m : ℝ) (D h : ℕ) : ∃ q : List Bool × (Fin h → Bool) → ℝ, Sub q ∧ ∀ v, Pc v →
    0 < q (ht h v) ∧ -Real.log (q (ht h v)) ≤ Real.log 4+D*Real.log 2+3+Real.log (1+h)+
      4*√h*√(wrong m (fun _ => 1) D h v) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 := Real.log_two_lt_d9
  obtain ⟨q,s,H⟩ := type_weight m D h (h+1) (fun l _ => l*Real.log 2) fun l i => by positivity
  refine ⟨q,s,fun v hv => ⟨(H v hv).1,?_⟩⟩
  set z := wrong m (fun _ => 1) D h v with hz
  have zc : z = (((Ico D h).filter fun i => ¬ 0 < m*F (i+1) v).card:ℝ) := by
    rw [hz,wrong,card_filter]; push_cast
    exact sum_congr rfl fun i _ => by split_ifs <;> rfl
  have zh : z ≤ h := by
    rw [zc]
    refine Nat.cast_le.2 ((card_filter_le _ _).trans ?_)
    rw [Nat.card_Ico]; omega
  have ex (l : ℕ) : Real.exp (-(l*Real.log 2)) = 1/2^l := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div]
  have cost (l : ℕ) (hl : l ≤ h+1) : -Real.log (q (ht h v)) ≤ Real.log 4+D*Real.log 2+(l+1)*Real.log 2+
      z*(l*Real.log 2)+h/2^l := by
    have c := (H v hv).2 l hl
    rw [sum_add_distrib] at c
    have c1 : ∑ i ∈ Ico D h, (if 0 < m*F (i+1) v then 0 else (l:ℝ)*Real.log 2) = z*(l*Real.log 2) := by
      rw [hz,wrong,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have c2 : ∑ i ∈ Ico D h, Real.exp (-(l*Real.log 2)) ≤ h/2^l := by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul,ex,mul_one_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (by positivity)
    rw [c1] at c
    linarith
  have r0 := mul_nonneg (Real.sqrt_nonneg (h:ℝ)) (Real.sqrt_nonneg z)
  rcases Nat.eq_zero_or_pos h with e0 | hp
  · have := cost 0 (Nat.zero_le _)
    have hh : (h:ℝ) = 0 := by exact_mod_cast e0
    rw [hh] at this ⊢
    simp only [Nat.cast_zero,pow_zero,zero_div,zero_mul,mul_zero,zero_add,one_mul,add_zero,
      Real.log_one,Real.sqrt_zero] at this ⊢
    linarith
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have lh : Real.log h ≤ Real.log (1+h) := Real.log_le_log (by linarith) (by linarith)
  have small (x : ℝ) (l : ℕ) (a : (2:ℝ)^l ≤ x) (b : x ≤ h) : l ≤ h+1 ∧ l*Real.log 2 ≤ Real.log x := by
    refine ⟨by exact_mod_cast (by linarith [lt_two l] : (l:ℝ) ≤ h+1),?_⟩
    have := Real.log_le_log (by positivity) a
    rwa [Real.log_pow] at this
  by_cases z1 : z < 1
  · have zz : z = 0 := by
      rw [zc] at z1 ⊢
      have : ((Ico D h).filter fun i => ¬ 0 < m*F (i+1) v).card < 1 := by exact_mod_cast z1
      exact_mod_cast (by omega : _ = 0)
    obtain ⟨l,a,b⟩ := near_two h1
    obtain ⟨s1,s2⟩ := small h l a le_rfl
    have := cost l s1
    rw [zz,zero_mul] at this
    have : (h:ℝ)/2^l ≤ 2 := by rw [div_le_iff₀ (by positivity)]; exact b.le
    linarith
  · push Not at z1
    have x1 : 1 ≤ h/z := by rw [le_div_iff₀ (by linarith)]; linarith
    have xh : h/z ≤ h := div_le_self (by linarith) z1
    obtain ⟨l,a,b⟩ := near_two x1
    obtain ⟨s1,s2⟩ := small _ l a xh
    have c := cost l s1
    have c1 : (h:ℝ)/2^l ≤ 2*z := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by linarith)] at b
      linarith
    have sz : √z*√z = z := Real.mul_self_sqrt (by linarith)
    have c2 : z ≤ √h*√z := by
      have := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt zh) (Real.sqrt_nonneg z)
      linarith
    have c3 : z*(l*Real.log 2) ≤ 2*(√h*√z) := by
      refine (mul_le_mul_of_nonneg_left (s2.trans (log_root (by linarith))) (by linarith)).trans (le_of_eq ?_)
      rw [Real.sqrt_div (by linarith)]
      have : √z ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      field_simp
      rw [Real.sq_sqrt (by linarith)]
    have c4 : Real.log (h/z) ≤ Real.log h := Real.log_le_log (by linarith) xh
    linarith

lemma late (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) : ∃ D₀, ∀ t ≥ D₀, |M t-m| ≤ |m|/4 := by
  obtain ⟨D,hD⟩ := Metric.tendsto_atTop.1 hm (|m|/4) (by have := abs_pos.2 m0; positivity)
  exact ⟨D,fun t ht => (hD t ht).le⟩

lemma En_mul (c : ℝ) (f : ℕ × ℕ → ℝ) : Tr.En n w (fun v => c*f v) = c*Tr.En n w f := by
  unfold Tr.En; rw [mul_sum]; exact sum_congr rfl fun v _ => by ring

/-- **Lemma 6 (a).** Under (C₂) there are weights on the types with mean cost at most X, for all levels. -/
theorem lemma_six_a (hC : C2) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) : ∃ X, 0 ≤ X ∧ ∀ h,
    ∃ q : List Bool × (Fin h → Bool) → ℝ, Sub q ∧ (∀ v, Pc v → 0 < q (ht h v)) ∧
      ∀ n w, w ≤ n → Tr.En n w (fun v => -Real.log (q (ht h v))) ≤ X := by
  obtain ⟨D,hD⟩ := late hm m0
  have g0 (a : ℕ) : 0 ≤ (1+(a:ℝ))^2*gt2 a := mul_nonneg (sq_nonneg _) (gt2_nonneg a)
  have G (s : Finset ℕ) : ∑ a ∈ s, (1+(a:ℝ))^2*1*gt2 a ≤ ∑' a : ℕ, (1+(a:ℝ))^2*gt2 a := by
    simp only [mul_one]; exact hC.sum_le_tsum _ fun a _ => g0 a
  set g := ∑' a : ℕ, (1+(a:ℝ))^2*gt2 a
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨Real.log 4+D*Real.log 2+2+4*(|m|⁻¹*((1+√g)*√g)),by positivity,fun h => ?_⟩
  obtain ⟨q,s,H⟩ := weight_a m D h
  refine ⟨q,s,fun v hv => (H v hv).1,fun n w hw => ?_⟩
  refine (En_mono fun v hv => (H v (row_pc hv)).2).trans ?_
  rw [En_add,En_const hw,En_mul]
  have := lemma_five wts_two m0 (fun t ht => hD t ht.le) hw h (fun N => G _) fun N => G _
  linarith

/-- **Lemma 6 (b).** Under (C) there are weights on the h-types with mean cost at most η√h + X. -/
theorem lemma_six_b (hC : CC) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ X, 0 ≤ X ∧ ∀ h : ℕ, ∃ q : List Bool × (Fin h → Bool) → ℝ, Sub q ∧ (∀ v, Pc v → 0 < q (ht h v)) ∧
      ∀ n w, w ≤ n → Tr.En n w (fun v => -Real.log (q (ht h v))) ≤ η*√h+X := by
  have mp : 0 < |m| := abs_pos.2 m0
  obtain ⟨D₀,hD⟩ := late hm m0
  have li : Tendsto (fun D => |m|⁻¹*((1+√(tl 0))*√(tl D))) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp tl_lim).const_mul (1+√(tl 0)) |>.const_mul |m|⁻¹
    simpa using this
  obtain ⟨D₁,hD₁⟩ := eventually_atTop.1 (li.eventually_lt_const (show 0 < η/8 by positivity))
  set D := max D₀ D₁
  have ew (a : ℕ) : (1+(a:ℝ))^2*(1/√(1+a))*gt2 a = Tr.wt a*gt2 a := by rw [Tr.wt_eq]
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨Y,hY⟩ : ∃ Y : ℝ, ∀ h : ℕ, Real.log (1+h) ≤ η/2*√h+Y := by
    refine ⟨η/2+8/η+Real.log 4,fun h => ?_⟩
    have hp : (0:ℝ) < 1+h := by positivity
    have a := Real.log_le_sub_one_of_pos (show 0 < η/4*√(1+h) by positivity)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt hp.le,Real.log_div hη.ne' (by norm_num)] at a
    have b : -Real.log η ≤ 1/η-1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1/η by positivity)
      rwa [one_div,Real.log_inv,← one_div] at this
    have c : √(1+h) ≤ 1+√h := by
      refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
      have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) h)
      have := Real.sqrt_nonneg (h:ℝ)
      rw [add_sq,Real.sq_sqrt (Nat.cast_nonneg h)]; linarith
    have := mul_le_mul_of_nonneg_left c hη.le
    have : 8/η = 8*(1/η) := by ring
    have : 0 < 1/η := by positivity
    have l5 := l4
    have : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    linarith
  refine ⟨Real.log 4+D*Real.log 2+3+|Y|,by positivity,fun h => ?_⟩
  obtain ⟨q,s,H⟩ := weight_b m D h
  refine ⟨q,s,fun v hv => (H v hv).1,fun n w hw => ?_⟩
  refine (En_mono fun v hv => (H v (row_pc hv)).2).trans ?_
  rw [En_add,En_const hw,En_mul]
  have key := lemma_five wts_half m0 (D := D) (fun t ht => hD t ((le_max_left _ _).trans ht.le)) hw h
    (G := tl 0) (Q := tl (D+1))
    (fun N => by simp only [ew]; rw [range_eq_Ico]; exact tl_ge hC 0 N)
    fun N => by simp only [ew]; exact tl_ge hC (D+1) N
  have small := hD₁ (D+1) ((le_max_right D₀ D₁).trans (Nat.le_succ _))
  have := mul_le_mul_of_nonneg_left (key.trans small.le) (Real.sqrt_nonneg (h:ℝ))
  have := hY h
  have := le_abs_self Y
  linarith

end Kol.We
