import MtFam

/-!
# structure/matched-counts, §5: Lemma 6 for exponents t ≥ 1
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open Kol.Dk (Sw Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_one Sw_bool Sw_Bf
  Sw_app MM MM_pos one_le_W word_pow)
open Kol.DZ.Ray (Wf_app)
variable {t : ℝ}

/-! ### Sequences that are o(n) -/

lemma sublin {f : ℕ → ℝ} (h : Tendsto (fun n : ℕ => f n/n) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, f n ≤ C+η*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hη))
  refine ⟨∑ n ∈ Finset.range (N+1),|f n|,Finset.sum_nonneg fun _ _ => abs_nonneg _,fun n => ?_⟩
  have p : 0 ≤ ∑ n ∈ Finset.range (N+1),|f n| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases le_or_gt n N with g | g
  · have := Finset.single_le_sum (f := fun n => |f n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le g))
    have q : 0 ≤ η*n := by positivity
    linarith [le_abs_self (f n)]
  · have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have := hN n g.le
    rw [div_lt_iff₀ hn] at this; linarith

lemma of_sublin {M : ℕ → ℝ} (h0 : ∀ n, 0 ≤ M n) (h : ∀ η > 0, ∃ C, ∀ n : ℕ, M n ≤ C+η*n) :
    Tendsto (fun n : ℕ => M n/n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro e he
  obtain ⟨C,hC⟩ := h (e/2) (by linarith)
  have z : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (z.eventually (gt_mem_nhds (show 0 < e/2 by linarith)))
  refine ⟨N,fun n hn => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (h0 n) hn'.le),div_lt_iff₀ hn']
  have a := hN n hn.le
  rw [div_lt_iff₀ hn'] at a
  linarith [hC n]

/-- The running maximum of an o(n) sequence is o(n). -/
lemma run_max {f : ℕ → ℝ} (h : Tendsto (fun n : ℕ => f n/n) atTop (𝓝 0)) :
    ∃ M : ℕ → ℝ, Monotone M ∧ (∀ n, 0 ≤ M n) ∧ (∀ n, f n ≤ M n) ∧
      Tendsto (fun n : ℕ => M n/n) atTop (𝓝 0) := by
  let M : ℕ → ℝ := fun n => (Finset.range (n+1)).sup' ⟨0,by simp⟩ fun j => max (f j) 0
  have p (n : ℕ) : 0 ≤ M n := le_trans (le_max_right (f 0) 0)
    (Finset.le_sup' (fun j => max (f j) 0) (by simp : 0 ∈ Finset.range (n+1)))
  refine ⟨M,fun a b hab => ?_,p,fun n => ?_,of_sublin p fun η hη => ?_⟩
  · exact Finset.sup'_mono _ (Finset.range_mono (by omega)) _
  · exact le_trans (le_max_left (f n) 0) (Finset.le_sup' (fun j => max (f j) 0) (by simp : n ∈ Finset.range (n+1)))
  · obtain ⟨C,c,hC⟩ := sublin h hη
    refine ⟨C,fun n => Finset.sup'_le _ _ fun j hj => ?_⟩
    have hj : (j:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have q : 0 ≤ η*n := by positivity
    exact max_le ((hC j).trans (by nlinarith)) (by linarith)

/-! ### Laws from weights -/

/-- The law on {0,1}^m with mass proportional to w, on all shorter words. -/
noncomputable def Lw (m : ℕ) (w : List Bool → ℝ) (c : List Bool) : ℝ :=
  Sw (m-c.length) (fun x => w (c++x))/Sw m w

lemma Lw_add (m : ℕ) (w : List Bool → ℝ) : Add m (Lw m w) := fun v hv => by
  rw [Lw,Lw,Lw,← add_div,List.length_append,List.length_append,List.length_singleton,List.length_singleton,
    show m-v.length = m-(v.length+1)+1 by omega,Sw_bool]
  simp only [List.append_assoc,List.singleton_append]
  rw [add_comm]

/-- Below the critical exponent. -/
def Adm (t : ℝ) : Prop := ∃ x δ : ℝ, 0 < δ ∧ Pr (t+δ)-Pr t < δ*x ∧ 1/2*Real.log 2 < Pr t-t*x

section
variable {x δ : ℝ} {m b : ℕ}
open Classical in
/-- The weight L^t, cut to the words with L_j < e^{jx} for all b ≤ j ≤ m. -/
noncomputable def cw (t x : ℝ) (m b : ℕ) (c : List Bool) : ℝ :=
  if ∀ j, b ≤ j → j ≤ m → ((W true (c.take j)).length:ℝ) < Real.exp (j*x) then ((W true c).length:ℝ)^t else 0

lemma cw_nonneg (c : List Bool) : 0 ≤ cw t x m b c := by unfold cw; split_ifs <;> positivity
lemma cw_le (c : List Bool) : cw t x m b c ≤ ((W true c).length:ℝ)^t := by
  unfold cw; split_ifs
  · exact le_rfl
  · positivity

lemma cw_bad (hd : 0 < δ) (c : List Bool) : ((W true c).length:ℝ)^t ≤ cw t x m b c+
    ∑ j ∈ Finset.Ico b (m+1), Real.exp (-(j*x*δ))*
      (((W true (c.take j)).length:ℝ)^δ*((W true c).length:ℝ)^t) := by
  have p : ∀ j ∈ Finset.Ico b (m+1), 0 ≤ Real.exp (-(j*x*δ))*
      (((W true (c.take j)).length:ℝ)^δ*((W true c).length:ℝ)^t) := fun j _ => by positivity
  by_cases h : ∀ j, b ≤ j → j ≤ m → ((W true (c.take j)).length:ℝ) < Real.exp (j*x)
  · rw [cw,ite_eq_left h]; exact le_add_of_nonneg_right (Finset.sum_nonneg p)
  · rw [cw,ite_eq_right h,zero_add]
    push Not at h
    obtain ⟨j,h1,h2,h3⟩ := h
    refine le_trans ?_ (Finset.single_le_sum p (Finset.mem_Ico.2 ⟨h1,by omega⟩))
    have a := Real.rpow_le_rpow (Real.exp_pos _).le h3 hd.le
    rw [← Real.exp_mul] at a
    have : 1 ≤ Real.exp (-(j*x*δ))*((W true (c.take j)).length:ℝ)^δ := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le)
      rw [← Real.exp_add]; simp
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) this

lemma word_W (ht : 1 ≤ t) (k : ℕ) (c : List Bool) :
    Sw k (fun p => ((W true (c++p)).length:ℝ)^t) ≤ ((W true c).length:ℝ)^t*MM k t := by
  simp only [W,Wf_app]; exact word_pow ht k _

lemma bad_sum (ht : 1 ≤ t) (hd : 0 < δ) : MM m t ≤ Sw m (cw t x m b)+
    ∑ j ∈ Finset.Ico b (m+1), Real.exp (-(j*x*δ))*(MM j (t+δ)*MM (m-j) t) := by
  have s (n : ℕ) (S : Finset ℕ) (F : ℕ → List Bool → ℝ) :
      Sw n (fun c => ∑ j ∈ S, F j c) = ∑ j ∈ S, Sw n (F j) := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      have := Sw_mul (A := Bool) 0 (fun _ => 0) n
      simp only [zero_mul] at this
      simp [this]
    | insert a S h ih => simp only [Finset.sum_insert h]; rw [Sw_add,ih]
  refine (Sw_mono m fun c _ => cw_bad (m := m) (b := b) (x := x) hd c).trans ?_
  rw [Sw_add,s]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
  rw [Sw_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hj : j ≤ m := by have := (Finset.mem_Ico.1 hj).2; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have em : MM j (t+δ) = Sw j fun p => ((W true p).length:ℝ)^(t+δ) := rfl
  rw [Sw_app,Nat.add_sub_cancel_left,mul_comm (MM j _),em,← Sw_mul]
  refine Sw_mono j fun c hc => ?_
  have e (p : List Bool) : (c++p).take j = c := List.take_left' hc
  simp only [e]
  rw [Sw_mul]
  refine (mul_le_mul_of_nonneg_left (word_W ht k c) (by positivity)).trans (le_of_eq ?_)
  have : (0:ℝ) < (W true c).length := by exact_mod_cast one_le_W c
  rw [Real.rpow_add this]; ring

end

/-- **Lemma 6 for t ≥ 1 below the critical exponent.** -/
theorem six_high (ht : 1 ≤ t) (hA : Adm t) {ε : ℝ} (hε : 0 < ε) : Fam t ε := by
  obtain ⟨x,δ,hd,h1,h2⟩ := hA
  have t0 : 0 ≤ t := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set F := Pr t with hF
  set κ := F-t*x with hκ
  have k0 : 0 < κ := by linarith
  set th := (δ*x-Pr (t+δ)+F)/2 with hth
  have th0 : 0 < th := by rw [hth]; linarith
  -- σ(m)
  have o1 : Tendsto (fun n : ℕ => (Real.log (MM n t)-n*F)/n) atTop (𝓝 0) := by
    have := (tendsto_Pr t0).sub_const F
    rw [← hF,sub_self] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  obtain ⟨s,sm,s0,sf,sl⟩ := run_max o1
  have Zu {j n : ℕ} (h : j ≤ n) : MM j t ≤ Real.exp (j*F+s n) := by
    rw [← Real.log_le_iff_le_exp (MM_pos t0 j)]; linarith [sf j,sm h]
  have o2 : Tendsto (fun n : ℕ => (Real.log (MM n (t+δ))-n*Pr (t+δ))/n) atTop (𝓝 0) := by
    have := (tendsto_Pr (add_nonneg t0 hd.le)).sub_const (Pr (t+δ))
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  obtain ⟨C,C0,hC⟩ := sublin o2 th0
  have Zd (j : ℕ) : MM j (t+δ) ≤ Real.exp (C+j*(Pr (t+δ)+th)) := by
    rw [← Real.log_le_iff_le_exp (MM_pos (add_nonneg t0 hd.le) j)]; linarith [hC j]
  set r := Real.exp (-th) with hr
  have r1 : r < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have r0 : 0 < r := Real.exp_pos _
  -- the bad mass
  have bad (m b : ℕ) : ∑ j ∈ Finset.Ico b (m+1), Real.exp (-(j*x*δ))*(MM j (t+δ)*MM (m-j) t) ≤
      Real.exp (C+m*F+s m)*(r^b/(1-r)) := by
    refine le_trans (Finset.sum_le_sum (g := fun j => Real.exp (C+m*F+s m)*r^j) fun j hj => ?_) ?_
    · have hj : j ≤ m := by have := (Finset.mem_Ico.1 hj).2; omega
      have a := mul_le_mul (Zd j) (Zu (Nat.sub_le m j)) (MM_pos t0 _).le (Real.exp_pos _).le
      refine (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [hr,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Nat.cast_sub hj]
      congr 1; rw [hth]; ring
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one r0.le r1) (Real.exp_pos _).le
  let c0 : ℕ → ℕ := fun m => ⌈(s m+√m)/th⌉₊
  have big : ∀ᶠ m : ℕ in atTop, Real.exp (C+m*F+s m)*(r^(c0 m)/(1-r)) ≤ 1/2*Real.exp (m*F) := by
    have q : Tendsto (fun m : ℕ => Real.exp (-√(m:ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have q := q.const_mul (Real.exp C/(1-r))
    rw [mul_zero] at q
    filter_upwards [q.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with m hm
    have a : s m+√m ≤ c0 m*th := by rw [← div_le_iff₀ th0]; exact Nat.le_ceil _
    have b : r^(c0 m) ≤ Real.exp (-(s m)-√m) := by
      rw [hr,← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith)
    have p : 0 < 1-r := by linarith
    calc _ ≤ Real.exp (C+m*F+s m)*(Real.exp (-(s m)-√m)/(1-r)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b p.le) (Real.exp_pos _).le
      _ = Real.exp C/(1-r)*Real.exp (-√m)*Real.exp (m*F) := by
          rw [show C+m*F+s m = C+(m*F+s m) by ring,Real.exp_add,Real.exp_add,
            show -(s m)-√m = -(s m)+-√m by ring,Real.exp_add]
          have : Real.exp (s m)*Real.exp (-(s m)) = 1 := by rw [← Real.exp_add]; simp
          linear_combination Real.exp C*Real.exp (m*F)*Real.exp (-√m)/(1-r)*this
      _ ≤ _ := mul_le_mul_of_nonneg_right hm.le (Real.exp_pos _).le
  obtain ⟨N,hN⟩ := eventually_atTop.1 big
  let b : ℕ → ℕ := fun m => if N ≤ m then c0 m else m+1
  have half (m : ℕ) : 1/2*Real.exp (m*F) ≤ Sw m (cw t x m (b m)) := by
    have a := bad_sum (m := m) (b := b m) (x := x) ht hd
    have z := Pr_le ht m
    by_cases g : N ≤ m
    · have e : b m = c0 m := ite_eq_left g
      rw [e] at a ⊢
      linarith [bad m (c0 m),hN m g]
    · have e : b m = m+1 := ite_eq_right g
      rw [e] at a ⊢
      rw [Finset.Ico_self,Finset.sum_empty] at a
      linarith [Real.exp_pos (m*F)]
  -- the constants
  have o3 : Tendsto (fun m : ℕ => (Real.log 2+s m+κ*b m)/m) atTop (𝓝 0) := by
    have z1 : Tendsto (fun n : ℕ => (Real.log 2+κ)/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have z2 : Tendsto (fun n : ℕ => √(n:ℝ)/n) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => (√(n:ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine this.congr fun n => ?_
      rw [Real.sqrt_div_self]
    have up := (z1.add (sl.mul_const (1+κ/th))).add (z2.mul_const (κ/th))
    simp only [zero_mul,add_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
      (Eventually.of_forall fun m => div_nonneg (by have := s0 m; positivity) (Nat.cast_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have e : b m = c0 m := ite_eq_left hm
    rw [e]
    have a : (c0 m:ℝ) ≤ (s m+√m)/th+1 := (Nat.ceil_lt_add_one (by have := s0 m; positivity)).le
    have := mul_le_mul_of_nonneg_left a k0.le
    calc _ ≤ (Real.log 2+s m+κ*((s m+√m)/th+1))/m :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = _ := by ring
  obtain ⟨σ,σm,σ0,σf,σl⟩ := run_max o3
  refine ⟨κ,h2,σ,σm,σ0,σl,fun m => ⟨Lw m (cw t x m (b m)),Lw_add m _,?_,fun c => ?_,fun c hc => ?_,
    fun c hc => ?_⟩⟩
  · have := (by positivity : (0:ℝ) < 1/2*Real.exp (m*F)).trans_le (half m)
    rw [Lw]; exact div_self this.ne'
  · exact div_nonneg (Sw_nonneg (fun _ => cw_nonneg _) _) (Sw_nonneg cw_nonneg _)
  all_goals
    have S := half m
    have S0 := (by positivity : (0:ℝ) < 1/2*Real.exp (m*F)).trans_le S
    have bk : 0 ≤ κ*b m := by positivity
    have gen (hc : c.length ≤ m) : Lw m (cw t x m (b m)) c ≤
        ((W true c).length:ℝ)^t*Real.exp (Real.log 2+s m-c.length*F) := by
      rw [Lw,div_le_iff₀ S0]
      have a := (Sw_mono (m-c.length) fun p _ => cw_le (t := t) (x := x) (m := m) (b := b m) (c++p)).trans
        ((word_W ht _ c).trans (mul_le_mul_of_nonneg_left (Zu (Nat.sub_le m c.length)) (by positivity)))
      refine a.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left S (Real.exp_pos _).le)
      rw [show Real.log 2+s m-c.length*F = Real.log 2+(s m-c.length*F) by ring,Real.exp_add (Real.log 2),
        Real.exp_log (by norm_num),Nat.cast_sub hc,
        show ((m:ℝ)-c.length)*F+s m = (s m-c.length*F)+m*F by ring,Real.exp_add _ (m*F)]
      ring
  · refine (gen hc.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    have := σf m
    have q : (0:ℝ) ≤ m*ε := by positivity
    rw [hc]; linarith
  · rcases lt_or_ge c.length (b m) with g | g
    · have one : Lw m (cw t x m (b m)) c ≤ 1 := by
        rw [Lw,div_le_one S0]; exact Sw_sub cw_nonneg c hc
      refine one.trans (Real.one_le_exp ?_)
      have g : (c.length:ℝ) ≤ b m := by exact_mod_cast g.le
      have := mul_le_mul_of_nonneg_left g k0.le
      linarith [σf m,s0 m]
    · by_cases h : ((W true c).length:ℝ) < Real.exp (c.length*x)
      · refine (gen hc).trans ?_
        have a := Real.rpow_le_rpow (Nat.cast_nonneg _) h.le t0
        rw [← Real.exp_mul] at a
        refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := σf m
        have e : (c.length:ℝ)*κ = c.length*F-c.length*x*t := by rw [hκ]; ring
        linarith
      · have z (p : List Bool) : cw t x m (b m) (c++p) = 0 := by
          rw [cw,ite_eq_right]
          intro q
          have := q c.length g hc
          rw [List.take_left] at this
          exact h this
        have : Lw m (cw t x m (b m)) c = 0 := by
          have k := Sw_mul (A := Bool) 0 (fun _ => 0) (m-c.length)
          simp only [zero_mul] at k
          rw [Lw]; simp only [z]; rw [k,zero_div]
        rw [this]; exact (Real.exp_pos _).le

/-- **Lemma 6**: for t in [0,1], and for t ≥ 1 below the critical exponent. -/
theorem six (h0 : 0 ≤ t) (h : 1 ≤ t → Adm t) {ε : ℝ} (hε : 0 < ε) : Fam t ε := by
  rcases le_total t 1 with g | g
  · exact six_low h0 g hε
  · exact six_high g (h g) hε

#print axioms six
end Kol.Mt
