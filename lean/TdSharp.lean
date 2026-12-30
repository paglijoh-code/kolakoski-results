import TdThree
import TdBase

/-!
# `structure/two-decays`, §6: Proposition 3 and what follows from it

`sharp` is Proposition 3, together with the masses on which condition (T) fails. `border`: no number
g > 2(3-m) can replace 2(3-m) in Proposition 2 for trees of masses. `no_shift`: a tree with small F_t for t ≥ 1
does not satisfy the relation that holds for K (`shift`).
-/
namespace Kol.Td
open MeasureTheory Finset Filter Topology

/-- All that is used about the trees, for every η and ℓ. -/
lemma tree_of {m η : ℝ} {l : ℕ} (m0 : 0 < m) (m1 : m ≤ 1/100) (h0 : 0 < η) (h1 : η ≤ 1/5) (l2 : 2 ≤ l) :
    ∃ (U : Measure (ℕ → Bool)) (F : ℕ → (ℕ → Bool) → ℝ), IsTree U F ∧ (∀ t, tb U F t = -m) ∧
      (∀ t v, |F (t+1) v| ≤ 5*m) ∧
      (∀ t : ℕ, tp U t ≤ Real.exp (2*min (m/(3-m)/2) (η/18))*Real.exp (-(min (m/(3-m)/2) (η/18)/l)*t)) ∧
      (∀ t : ℕ, 1 ≤ t → 2*(3-m)/Real.log l*(1/(t+4/(m/(3-m)))) ≤ td U F t ∧
        td U F t ≤ 2*(3-m)*(1+3*η)/Real.log l*(1/(t+4/(m/(3-m))))) ∧
      (∀ t : ℕ, 1 ≤ t → 1/(2*(m/(3-m))*Real.log l)/(t+4/(m/(3-m))) ≤ qm U F t fun f => 2*m ≤ -1*(tb U F t-f)) ∧
      (∀ t : ℕ, 1 ≤ t → 0.8*(1/(2*(m/(3-m))*Real.log l)/(t+4/(m/(3-m)))) ≤
        qm U F t fun f => 2*m/(9*l) ≤ 1*(tb U F t-f)) := by
  have h := Par.good m0 m1 h0 h1 l2
  have l1 : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have l2' : (1:ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have G1 : (1:ℝ) ≤ 9*l := by linarith
  have L0 : 0 < Real.log l := Real.log_pos l2'
  have m3 : 0 < 3-m := by linarith
  obtain ⟨U,hP,hU⟩ := exists_masses (Par.of m η l).p_loc (fun n v => (h.p_mem n v).1) fun n v => (h.p_mem n v).2
  have xe (t : ℕ) : 4*m*(Par.of m η l).x t = 2*(3-m)/Real.log l*(1/(t+4/(m/(3-m)))) := by
    change 4*m*(1/(2*(m/(3-m))*Real.log l)/(t+4/(m/(3-m)))) = _
    generalize (t:ℝ)+4/(m/(3-m)) = z
    field_simp; ring
  refine ⟨U,(Par.of m η l).F,h.tree hP,h.beta hP hU,h.F_abs,fun t => ?_,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · have c0 : 0 < m/(3-m) := div_pos m0 m3
    have c1 : m/(3-m) ≤ 1/100 := by rw [div_le_iff₀ m3]; linarith
    have dc : (Par.of m η l).c = m/(3-m) := rfl
    have dl : (Par.of m η l).l = l := rfl
    generalize m/(3-m) = c at *
    set c₁ := min (c/2) (η/18) with hc
    have p0 : 0 < c₁ := lt_min (by linarith) (by linarith)
    have p1 : c₁ ≤ c/2 := min_le_left _ _
    have p2 : c₁ ≤ η/18 := min_le_right _ _
    have rl : c₁/l*l = c₁ := div_mul_cancel₀ _ l1.ne'
    have d := h.decay (r := c₁/l) G1 (by positivity) (by
      rw [dl,rl,dc]
      have a := Real.add_one_le_exp (-c₁)
      have b := mul_le_mul_of_nonneg_left a (Real.exp_pos c₁).le
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at b
      have e : 1 ≤ (1+2*c)*(-c₁+1) := by
        have := mul_le_mul_of_nonneg_left p1 (show 0 ≤ 1+2*c by linarith)
        have := mul_le_mul_of_nonneg_left c1 c0.le
        linarith
      exact le_of_mul_le_mul_right (b.trans e) (by linarith)) (by
      rw [div_le_div_iff₀ l1 (by linarith)]
      change c₁*(9*l) ≤ η*l
      have := mul_le_mul_of_nonneg_right p2 l1.le
      have := mul_pos h0 l1
      linarith) hP hU t
    rwa [dl,rl] at d
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' ht
    constructor
    · rw [← xe]; exact h.delta_low hP hU s
    · refine (h.delta_up hP hU s).trans_eq ?_
      change 4*m*(Par.of m η l).x (s+1)*(1+3*η) = _
      rw [xe]; ring
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact h.right hP hU s le_rfl
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact h.left hP hU (by linarith) s le_rfl

/-- Proposition 3. The last two lines: the masses of the errors F_t+m ≥ 2m and F_t+m ≤ -ε are at least a constant
over t+d, so (T), read at heights, fails on both sides. -/
theorem sharp {m η : ℝ} (m0 : 0 < m) (m1 : m ≤ 1/100) (h0 : 0 < η) (h1 : η ≤ 1/5) :
    ∃ c₁ > 0, ∀ l : ℕ, 2 ≤ l → ∃ (U : Measure (ℕ → Bool)) (F : ℕ → (ℕ → Bool) → ℝ), IsTree U F ∧
      (∀ t, tb U F t = -m) ∧ (∀ t, 1 ≤ t → ∀ v, |F t v| ≤ 5*m) ∧
      (∃ C : ℝ, ∀ t : ℕ, tp U t ≤ C*Real.exp (-(c₁/l)*t)) ∧
      2*(3-m)/Real.log l ≤ liminf (fun t : ℕ => (t:ℝ)*td U F t) atTop ∧
      liminf (fun t : ℕ => (t:ℝ)*td U F t) atTop ≤ limsup (fun t : ℕ => (t:ℝ)*td U F t) atTop ∧
      limsup (fun t : ℕ => (t:ℝ)*td U F t) atTop ≤ 2*(3-m)*(1+3*η)/Real.log l ∧
      ∃ κ > 0, ∃ d > 0, ∃ ε > 0, ∀ t : ℕ, 1 ≤ t →
        κ/(t+d) ≤ qm U F t (fun f => 2*m ≤ -1*(tb U F t-f)) ∧ κ/(t+d) ≤ qm U F t fun f => ε ≤ 1*(tb U F t-f) := by
  have m3 : 0 < 3-m := by linarith
  have c0 : 0 < m/(3-m) := div_pos m0 m3
  refine ⟨min (m/(3-m)/2) (η/18),lt_min (by linarith) (by linarith),fun l l2 => ?_⟩
  obtain ⟨U,F,hT,hb,hF,hp,hd,hr,hl⟩ := tree_of m0 m1 h0 h1 l2
  have L0 : 0 < Real.log l := Real.log_pos (by exact_mod_cast (show 1 < l by omega))
  have l1 : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have d0 : 0 < 4/(m/(3-m)) := by positivity
  have lim (A : ℝ) : Tendsto (fun t : ℕ => (t:ℝ)*(A*(1/(t+4/(m/(3-m)))))) atTop (𝓝 A) := by
    have a : Tendsto (fun t : ℕ => (t:ℝ)+4/(m/(3-m))) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have b := (a.const_div_atTop (A*(4/(m/(3-m))))).const_sub A
    rw [sub_zero] at b
    refine b.congr fun t => ?_
    have : (t:ℝ)+4/(m/(3-m)) ≠ 0 := by positivity
    generalize 4/(m/(3-m)) = d at *
    field_simp; ring
  have lo : ∀ᶠ t : ℕ in atTop, (t:ℝ)*(2*(3-m)/Real.log l*(1/(t+4/(m/(3-m))))) ≤ t*td U F t :=
    (eventually_ge_atTop 1).mono fun t ht => mul_le_mul_of_nonneg_left (hd t ht).1 (Nat.cast_nonneg t)
  have up : ∀ᶠ t : ℕ in atTop, (t:ℝ)*td U F t ≤ t*(2*(3-m)*(1+3*η)/Real.log l*(1/(t+4/(m/(3-m))))) :=
    (eventually_ge_atTop 1).mono fun t ht => mul_le_mul_of_nonneg_left (hd t ht).2 (Nat.cast_nonneg t)
  have l3 := lim (2*(3-m)/Real.log l)
  have l4 := lim (2*(3-m)*(1+3*η)/Real.log l)
  have bu : IsBoundedUnder (· ≤ ·) atTop fun t : ℕ => (t:ℝ)*td U F t := l4.isBoundedUnder_le.mono_le up
  have bl : IsBoundedUnder (· ≥ ·) atTop fun t : ℕ => (t:ℝ)*td U F t := l3.isBoundedUnder_ge.mono_ge lo
  refine ⟨U,F,hT,hb,fun t ht v => ?_,⟨_,hp⟩,?_,liminf_le_limsup bu bl,?_,
    0.8*(1/(2*(m/(3-m))*Real.log l)),by positivity,4/(m/(3-m)),d0,2*m/(9*l),by positivity,fun t ht => ⟨?_,?_⟩⟩
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' ht; exact hF s v
  · rw [← l3.liminf_eq]; exact liminf_le_liminf lo l3.isBoundedUnder_ge bu.isCoboundedUnder_ge
  · rw [← l4.limsup_eq]; exact limsup_le_limsup up bl.isCoboundedUnder_le l4.isBoundedUnder_le
  · refine le_trans ?_ (hr t ht)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 < 1/(2*(m/(3-m))*Real.log l) := by positivity
    linarith
  · exact (mul_div_assoc _ _ _).trans_le (hl t ht)

/-- No number g > 2(3-m) will do: for every base b > 1 there is a tree with bias -m for which the sums of δ_i over
s ≤ i < As are at most g₁ < g for all s ≥ 1, while p_t at t = As is not bounded below by b^(-s) up to a power
of t. So the statement of Proposition 2 with g in place of 2(3-m) is false for trees. -/
theorem border {m g b : ℝ} (m0 : 0 < m) (m1 : m ≤ 1/100) (hg : 2*(3-m) < g) (hb : 1 < b) :
    ∃ (U : Measure (ℕ → Bool)) (F : ℕ → (ℕ → Bool) → ℝ), IsTree U F ∧ (∀ t, tb U F t = -m) ∧
      (∀ t v, |F (t+1) v| ≤ 5*m) ∧ ∃ A : ℕ, 2 ≤ A ∧ (∃ g₁ < g, ∀ s, 1 ≤ s → ∑ i ∈ Ico s (A*s), td U F i ≤ g₁) ∧
      (∃ C, ∀ s : ℕ, tp U (A*s) ≤ C*(1/b^s)^2) ∧
      ∀ c₀ > 0, ∀ C₀ : ℕ, ¬∀ s t : ℕ, 1 ≤ s → s < t → ∑ i ∈ Ico s t, td U F i ≤ g →
        c₀*(1/((t:ℝ)+1)^C₀)*(1/b^s) ≤ tp U t := by
  have m3 : 0 < 3-m := by linarith
  have c0 : 0 < m/(3-m) := div_pos m0 m3
  have B0 : 0 < Real.log b := Real.log_pos hb
  -- the choice of η
  obtain ⟨η,h0,h1,hη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1/5 ∧ 2*(3-m)*(1+3*η) < g := by
    refine ⟨min (1/5) ((g-2*(3-m))/36),lt_min (by norm_num) (by linarith),min_le_left _ _,?_⟩
    have a := min_le_right (1/5) ((g-2*(3-m))/36)
    have a0 : 0 < min (1/5) ((g-2*(3-m))/36) := lt_min (by norm_num) (by linarith)
    have := mul_le_mul_of_nonneg_right (show 3-m ≤ 3 by linarith) a0.le
    linarith
  set c₁ := min (m/(3-m)/2) (η/18) with hc
  have p0 : 0 < c₁ := lt_min (by linarith) (by linarith)
  set K := 2*Real.log b/c₁+2 with hK
  have K0 : 0 < K := by positivity
  -- the choice of ℓ
  have ll : Tendsto (fun l : ℕ => Real.log l) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun l : ℕ => 2*(3-m)*(1+3*η)*(1+Real.log K/Real.log l)) atTop (𝓝 (2*(3-m)*(1+3*η)*(1+0))) :=
    ((ll.const_div_atTop _).const_add 1).const_mul _
  rw [add_zero,mul_one] at lim
  obtain ⟨l,hl,l2⟩ := ((lim.eventually_lt_const hη).and (eventually_ge_atTop 2)).exists
  have l1 : (1:ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have L0 : 0 < Real.log l := Real.log_pos l1
  obtain ⟨U,F,hT,hβ,hF,hp,hd,-,-⟩ := tree_of m0 m1 h0 h1 l2
  rw [← hc] at hp
  -- the number A
  obtain ⟨A,A1,A2⟩ : ∃ A : ℕ, 2*Real.log b/(c₁/l) ≤ A ∧ (A:ℝ) ≤ K*l ∧ 2 ≤ A := by
    refine ⟨⌈2*Real.log b/(c₁/l)⌉₊+1,(Nat.le_ceil _).trans (by push_cast; linarith),?_,?_⟩
    · have := Nat.ceil_lt_add_one (show 0 ≤ 2*Real.log b/(c₁/l) by positivity)
      have e : K*l = 2*Real.log b/(c₁/l)+2*l := by rw [hK]; field_simp
      push_cast; linarith
    · have := Nat.ceil_pos.2 (show 0 < 2*Real.log b/(c₁/l) by positivity)
      omega
  obtain ⟨A2,A3⟩ := A2
  have A0 : (2:ℝ) ≤ A := by exact_mod_cast A3
  have d1 : 1 < 4/(m/(3-m)) := by rw [lt_div_iff₀ c0,one_mul,div_lt_iff₀ m3]; linarith
  have sums (s : ℕ) (hs : 1 ≤ s) :
      ∑ i ∈ Ico s (A*s), td U F i ≤ 2*(3-m)*(1+3*η)*(1+Real.log K/Real.log l) := by
    have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
    have q : 0 < 2*(3-m)*(1+3*η)/Real.log l := by positivity
    have e1 : ∑ i ∈ Ico s (A*s), td U F i ≤
        2*(3-m)*(1+3*η)/Real.log l*∑ i ∈ Ico s (A*s), 1/((i:ℝ)+4/(m/(3-m))) := by
      rw [mul_sum]; exact sum_le_sum fun i hi => (hd i (hs.trans (mem_Ico.1 hi).1)).2
    have e2 := Par.log_low d1 (show s ≤ A*s from Nat.le_mul_of_pos_left _ (by omega))
    generalize 4/(m/(3-m)) = d at *
    have e3 : Real.log ((((A*s:ℕ):ℝ)+d-1)/(s+d-1)) ≤ Real.log (K*l) := by
      have z1 : 0 < (s:ℝ)+d-1 := by linarith
      have z2 : 0 < ((A*s:ℕ):ℝ)+d-1 := by have : (0:ℝ) ≤ ((A*s:ℕ):ℝ) := Nat.cast_nonneg _
                                          linarith
      refine Real.log_le_log (div_pos z2 z1) (le_trans ?_ A2)
      rw [div_le_iff₀ z1]; push_cast
      have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ A by linarith) (show 0 ≤ d-1 by linarith)
      linarith
    rw [Real.log_mul K0.ne' (by linarith)] at e3
    refine e1.trans ((mul_le_mul_of_nonneg_left (e2.trans e3) q.le).trans_eq ?_)
    field_simp; ring
  have dec (s : ℕ) : tp U (A*s) ≤ Real.exp (2*c₁)*(1/b^s)^2 := by
    refine (hp (A*s)).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have e : (1/b^s)^2 = Real.exp (-(2*Real.log b)*s) := by
      rw [show -(2*Real.log b)*s = ((2*s:ℕ):ℝ)*(-Real.log b) by push_cast; ring,Real.exp_nat_mul,Real.exp_neg,
        Real.exp_log (by linarith),pow_mul',one_div,inv_pow,inv_pow,inv_pow]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have a : 2*Real.log b ≤ A*(c₁/l) := (div_le_iff₀ (by positivity)).1 A1
    have := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) s)
    push_cast; linarith
  refine ⟨U,F,hT,hβ,hF,A,A3,⟨_,hl,sums⟩,⟨_,dec⟩,fun c₀ hc₀ C₀ H => ?_⟩
  -- an exponential against a power
  have E := (tendsto_pow_const_div_const_pow_of_one_lt C₀ hb).const_mul (Real.exp (2*c₁)*((A:ℝ)+1)^C₀)
  rw [mul_zero] at E
  obtain ⟨s,h3,hs⟩ := ((E.eventually_lt_const hc₀).and (eventually_ge_atTop 1)).exists
  have h2 := (H s (A*s) hs (by have := Nat.mul_le_mul_right s A3; omega) ((sums s hs).trans hl.le)).trans (dec s)
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have bs : 0 < b^s := by positivity
  have T0 : (0:ℝ) < (((A*s:ℕ):ℝ)+1)^C₀ := by positivity
  have T1 : (((A*s:ℕ):ℝ)+1)^C₀ ≤ ((A:ℝ)+1)^C₀*(s:ℝ)^C₀ := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ _
    push_cast; linarith
  have h4 : c₀ ≤ Real.exp (2*c₁)*(((A*s:ℕ):ℝ)+1)^C₀/b^s := by
    rw [le_div_iff₀ bs]
    have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (((A*s:ℕ):ℝ)+1)^C₀*(b^s)^2 by positivity)
    have e1 : c₀*(1/(((A*s:ℕ):ℝ)+1)^C₀)*(1/b^s)*((((A*s:ℕ):ℝ)+1)^C₀*(b^s)^2) = c₀*b^s := by field_simp
    have e2 : Real.exp (2*c₁)*(1/b^s)^2*((((A*s:ℕ):ℝ)+1)^C₀*(b^s)^2) = Real.exp (2*c₁)*(((A*s:ℕ):ℝ)+1)^C₀ := by
      field_simp
    rwa [e1,e2] at this
  have h5 : Real.exp (2*c₁)*(((A*s:ℕ):ℝ)+1)^C₀/b^s ≤ Real.exp (2*c₁)*((A:ℝ)+1)^C₀*((s:ℝ)^C₀/b^s) := by
    rw [← mul_div_assoc,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left T1 (Real.exp_pos _).le) bs.le
  linarith

/-- For K: if the letter after the cut x is 1, the (t+1)-tile of x is the t-tile of P x. -/
lemma shift {x : ℕ} (h : Kol.k x = false) (t : ℕ) : L (t+1) x = L t (P x) ∧ F (t+1) x = F t (P x) := by
  have e : P (x+1) = P x+1 := by rw [P_succ,h]; rfl
  have l (t : ℕ) : L (t+1) x = L t (P x) := by
    unfold L; rw [Function.iterate_succ_apply,Function.iterate_succ_apply,e]
  refine ⟨l t,?_⟩
  unfold F
  simp only [Function.iterate_succ_apply,e]

/-- The trees above do not have this property: in them |F_1| ≤ 5m, but F_0 is ±1. -/
lemma no_shift {U : Measure (ℕ → Bool)} {F : ℕ → (ℕ → Bool) → ℝ} {m : ℝ} (hT : IsTree U F) (m1 : m ≤ 1/100)
    (hF : ∀ v, |F 1 v| ≤ 5*m) : ¬∀ t v, v 0 = false → F (t+1) v = F t fun i => v (i+1) := by
  intro h
  have a := hF fun _ => false
  rw [h 0 _ rfl,hT.zero] at a
  norm_num at a
  linarith

/-- The reason in the note: only X has F_t = m for all t ≥ 1, so its shift, the string 2;1,1,…, does not. -/
lemma X_shift {D : Par} {G : ℝ} (h : D.Good G) : (∀ t, D.F (t+1) (fun i => decide (1 ≤ i)) = D.m) ∧
    ¬∀ t, D.F (t+1) (fun _ => true) = D.m := by
  refine ⟨Par.X_val,fun q => ?_⟩
  have := congrFun (h.only q) 0
  simp at this

end Kol.Td
