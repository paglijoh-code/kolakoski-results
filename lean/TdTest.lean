import TdOne
import TdPair

/-!
# `structure/two-decays`, Section 7: Proposition 4

`en t`, `zn t` are the note's e_t and z_t, `gn t` its g_t. `seven_one` is (7.1), `step` the contraction in the
limit. Proposition 4 is `four_a` (all large t), `four_low` (lower density), `four_up` (upper density) and
`four_b`; `hand` and `hand_star` give the constants (14/9)² and 0.295.
-/
namespace Kol.Td
open Kol Filter Topology Finset
open Kol.Runs (Et R mem_Et Qt)
variable {t N : ℕ} {Λ a : ℝ}

/-- e_t. -/
noncomputable def en (t : ℕ) : ℝ := limsup (fun N : ℕ => ((Et t N).card:ℝ)/(N:ℝ)^2) atTop
/-- z_t. -/
noncomputable def zn (t : ℕ) : ℝ := limsup (fun N : ℕ => (Qt t N:ℝ)/(N:ℝ)^2) atTop
/-- g_t. -/
noncomputable def gn (t : ℕ) : ℝ := limsup (fun N : ℕ => GG t N/(N:ℝ)^2) atTop
/-- limsup P(N)/N. -/
noncomputable def sp : ℝ := limsup (fun N : ℕ => (P N:ℝ)/N) atTop

/-! ### Bounds -/

lemma E_one (t N : ℕ) : ((Et t N).card:ℝ)/(N:ℝ)^2 ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (by positivity)
  rw [sq]; exact_mod_cast Runs.card_Et t N

lemma E_nn (t N : ℕ) : 0 ≤ ((Et t N).card:ℝ)/(N:ℝ)^2 := by positivity

lemma Q_nn (t N : ℕ) : 0 ≤ (Qt t N:ℝ)/(N:ℝ)^2 :=
  div_nonneg (Int.cast_nonneg (by rw [Runs.imbalance]; exact sum_nonneg fun u _ => sq_nonneg _)) (by positivity)

lemma Q_cast (t N : ℕ) : (Qt t N:ℝ) = (Et t N).card-2*(R t N).card := by unfold Qt; push_cast; ring

lemma Q_le (t N : ℕ) : (Qt t N:ℝ) ≤ (Et t N).card := by
  have : (0:ℝ) ≤ (R t N).card := Nat.cast_nonneg _
  rw [Q_cast]; linarith

lemma Q_one (t N : ℕ) : (Qt t N:ℝ)/(N:ℝ)^2 ≤ 1 :=
  (div_le_div_of_nonneg_right (Q_le t N) (by positivity)).trans (E_one t N)

lemma GG_nn (t N : ℕ) : 0 ≤ GG t N := le_trans (by positivity) (GG_low t N)

lemma G_nn (t N : ℕ) : 0 ≤ GG t N/(N:ℝ)^2 := div_nonneg (GG_nn t N) (by positivity)

lemma G_two (t N : ℕ) : GG t N/(N:ℝ)^2 ≤ 2 := by
  have h := div_le_div_of_nonneg_right (GG_high t N) (sq_nonneg (N:ℝ))
  rw [mul_div_assoc] at h
  linarith [E_one t N]

lemma P_ratio (N : ℕ) : 0 ≤ (P N:ℝ)/N ∧ (P N:ℝ)/N ≤ 2 := by
  refine ⟨by positivity,div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) ?_⟩
  exact_mod_cast Fr.P_two N

lemma lim_nn {u : ℕ → ℝ} {C : ℝ} (h0 : ∀ n, 0 ≤ u n) (h : ∀ n, u n ≤ C) : 0 ≤ limsup u atTop :=
  le_ls h (Frequently.of_forall h0)

lemma sp_one : 1 ≤ sp := by
  refine le_ls (fun n => (P_ratio n).2) (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (Nat.cast_pos.2 hN),one_mul]
  exact_mod_cast le_P N

/-! ### (7.1) -/

/-- The sum of the squared shares counts the pairs of equal type. -/
lemma ps_pairs (t N : ℕ) : ps t N = (((Et t N).card:ℝ)-(R t N).card)/(N:ℝ)^2 := by
  have h1 : (((Et t N).filter fun z => Kol.k z.1 = Kol.k z.2).card:ℝ) = (Et t N).card-(R t N).card := by
    have := card_filter_add_card_filter_not (s := Et t N) (fun z => Kol.k z.1 = Kol.k z.2)
    have : (((Et t N).filter fun z => Kol.k z.1 = Kol.k z.2).card:ℝ)+(R t N).card = (Et t N).card := by
      exact_mod_cast this
    linarith
  rw [← h1,card_eq_sum_card_fiberwise (f := fun z => ty t z.1) (t := (range N).image (ty t))]
  · unfold ps
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [share,div_pow]
    congr 1
    rw [sq,← Nat.cast_mul,← card_product]
    refine congrArg (fun s : Finset (ℕ × ℕ) => (s.card:ℝ)) ?_
    ext z
    simp only [mem_product,mem_filter,mem_range,mem_Et]
    unfold ty
    constructor
    · rintro ⟨⟨a1,a2⟩,b1,b2⟩
      have := a2.trans b2.symm
      exact ⟨⟨⟨⟨a1,b1⟩,(Prod.mk.inj this).2⟩,(Prod.mk.inj this).1⟩,a2⟩
    · rintro ⟨⟨⟨⟨a1,b1⟩,c1⟩,c2⟩,c3⟩
      exact ⟨⟨a1,c3⟩,b1,by rw [← c3,c1,c2]⟩
  · intro z hz
    have := (mem_Et.1 (mem_filter.1 hz).1).1.1
    exact mem_coe.2 (mem_image_of_mem _ (mem_range.2 this))

/-- (7.1). -/
theorem seven_one (t : ℕ) : en t/2 ≤ pt t ∧ pt t ≤ en t := by
  constructor
  · refine le_of_forall_lt fun c hc => ?_
    have h : 2*c < en t := by linarith
    have hf := frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (E_nn t)) h
    obtain ⟨c',h1,h2⟩ := exists_between hc
    have hf' := frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (E_nn t)) (show 2*c' < en t by linarith)
    refine h1.trans_le (le_ls (ps_one t) (hf'.mono fun N hN => ?_))
    rw [ps_pairs]
    have q := Q_nn t N
    rw [Q_cast,sub_div,mul_div_assoc] at q
    rw [sub_div]; linarith
  · refine limsup_le_limsup (Eventually.of_forall fun N => ?_) (down (c := 0) fun N => ?_) (up (E_one t))
    · rw [ps_pairs]
      exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg (R t N).card : (0:ℝ) ≤ _)]) (by positivity)
    · exact sum_nonneg fun u _ => sq_nonneg _

lemma en_pos (t : ℕ) : 0 < en t := lt_of_lt_of_le (by positivity) ((pt_low t).trans (seven_one t).2)

/-! ### The contraction in the limit -/

lemma gn_low (t : ℕ) : 0.7*en t ≤ gn t := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c',h1,h2⟩ := exists_between hc
  have hf := frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (E_nn t)) (show c'/0.7 < en t by
    rw [div_lt_iff₀ (by norm_num)]; linarith)
  refine h1.trans_le (le_ls (G_two t) (hf.mono fun N hN => ?_))
  have h := div_le_div_of_nonneg_right (GG_low t N) (sq_nonneg (N:ℝ))
  rw [mul_div_assoc] at h
  rw [div_lt_iff₀ (by norm_num)] at hN
  linarith

lemma gn_nn (t : ℕ) : 0 ≤ gn t := lim_nn (G_nn t) (G_two t)
lemma zn_nn (t : ℕ) : 0 ≤ zn t := lim_nn (Q_nn t) (Q_one t)
lemma gn_two (t : ℕ) : gn t ≤ 2 := limsup_le_of_le (down (G_nn t)) (Eventually.of_forall (G_two t))

lemma gn_anti : Antitone gn := antitone_nat_of_succ_le fun t =>
  limsup_le_limsup (Eventually.of_forall fun N => div_le_div_of_nonneg_right (GG_anti t N) (by positivity))
    (down (G_nn (t+1))) (up (G_two t))

/-- 3.44·g_{t+1} ≤ (limsup P(N)/N)²·(g_t+z_t). -/
theorem step (t : ℕ) : 3.44*gn (t+1) ≤ sp^2*(gn t+zn t) := by
  have main : ∀ ε : ℝ, 0 < ε → 3.44*gn (t+1) ≤ (sp+ε)^2*(gn t+zn t+2*ε)+320*ε := by
    intro ε e0
    have h1 := (ls_ev (G_two t) (show gn t < gn t+ε by linarith))
    have h2 := (ls_ev (Q_one t) (show zn t < zn t+ε by linarith))
    have h3 := (ls_ev (fun n => (P_ratio n).2) (show sp < sp+ε by linarith))
    have hP : Tendsto P atTop atTop := RO.P_strictMono.tendsto_atTop
    have hf : gn (t+1) ≤ ((sp+ε)^2*(gn t+zn t+2*ε)+320*ε)/3.44 := by
      refine limsup_le_of_le (down (G_nn (t+1))) ?_
      filter_upwards [hP.eventually h1,hP.eventually h2,h3,eventually_gt_atTop 0,
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/ε)] with N a1 a2 a3 N0 a4
      have hN : (0:ℝ) < N := Nat.cast_pos.2 N0
      have pP : (0:ℝ) < P N := Nat.cast_pos.2 (N0.trans_le (le_P N))
      rw [div_lt_iff₀ (by positivity)] at a1 a2
      rw [div_lt_iff₀ hN] at a3
      rw [div_le_iff₀ e0] at a4
      have c := contract t N
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have s0 : 0 ≤ gn t+zn t+2*ε := by linarith [gn_nn t,zn_nn t]
      have b1 : (P N:ℝ)^2 ≤ ((sp+ε)*N)^2 := pow_le_pow_left₀ pP.le a3.le 2
      have b2 := mul_le_mul_of_nonneg_left b1 s0
      have b3 : (N:ℝ) ≤ ε*N^2 := by nlinarith
      nlinarith
    rw [le_div_iff₀ (by norm_num)] at hf
    linarith
  have lim : Tendsto (fun ε : ℝ => (sp+ε)^2*(gn t+zn t+2*ε)+320*ε) (𝓝[>] 0) (𝓝 (sp^2*(gn t+zn t))) := by
    have : ContinuousAt (fun ε : ℝ => (sp+ε)^2*(gn t+zn t+2*ε)+320*ε) 0 := by fun_prop
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall main)

/-! ### Proposition 4 -/

/-- The rate of the proposition. -/
noncomputable def rt (Λ a : ℝ) : ℝ := Real.log (3.44/(Λ*(1+a/0.7)))
/-- The number of s < t with a_s ≤ a. -/
noncomputable def cn (a : ℝ) (t : ℕ) : ℕ := by
  classical exact ((range t).filter fun s => zn s/en s ≤ a).card

lemma an_nn (t : ℕ) : 0 ≤ zn t/en t := div_nonneg (zn_nn t) (en_pos t).le

lemma lam_pos (h : sp^2 ≤ Λ) : 1 ≤ Λ := le_trans (one_le_pow₀ sp_one) h

lemma rt_pos (h : sp^2 ≤ Λ) (a0 : 0 ≤ a) (ha : a < 0.7*(3.44-Λ)/Λ) : 0 < rt Λ a := by
  have l := lam_pos h
  have p : 0 < Λ := by linarith
  refine Real.log_pos ?_
  rw [lt_div_iff₀ p] at ha
  rw [one_lt_div (by positivity)]
  have : Λ*(1+a/0.7) = Λ+a*Λ/0.7 := by ring
  rw [this]
  have : a*Λ/0.7 < 3.44-Λ := by rw [div_lt_iff₀ (by norm_num)]; linarith
  linarith

lemma rt_exp (h : sp^2 ≤ Λ) (a0 : 0 ≤ a) : Real.exp (-rt Λ a) = Λ*(1+a/0.7)/3.44 := by
  have p : 0 < Λ := by linarith [lam_pos h]
  rw [rt,← Real.log_inv,Real.exp_log (by positivity),inv_div]

/-- One good t gives the factor e^{-r}. -/
lemma good_step (h : sp^2 ≤ Λ) (ht : zn t/en t ≤ a) : gn (t+1) ≤ Real.exp (-rt Λ a)*gn t := by
  have a0 := (an_nn t).trans ht
  have p : 0 < Λ := by linarith [lam_pos h]
  rw [rt_exp h a0]
  rw [div_le_iff₀ (en_pos t)] at ht
  have h1 := step t
  have h2 := gn_low t
  have h3 : zn t ≤ a/0.7*gn t := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a/0.7 by positivity)
    have e : a/0.7*(0.7*en t) = a*en t := by ring
    linarith
  have h4 : sp^2*(gn t+zn t) ≤ Λ*((1+a/0.7)*gn t) :=
    mul_le_mul h (by linarith) (by linarith [gn_nn t,zn_nn t]) p.le
  have e : Λ*(1+a/0.7)/3.44*gn t = Λ*((1+a/0.7)*gn t)/3.44 := by ring
  rw [e,le_div_iff₀ (by norm_num)]; linarith

lemma cn_succ (a : ℝ) (t : ℕ) : (zn t/en t ≤ a → cn a (t+1) = cn a t+1) ∧ (¬zn t/en t ≤ a → cn a (t+1) = cn a t) := by
  classical
  unfold cn
  rw [range_add_one,filter_insert]
  constructor <;> intro h
  · rw [ite_eq_left h,card_insert_of_notMem (by simp)]
  · rw [ite_eq_right h]

lemma gn_count (h : sp^2 ≤ Λ) : ∀ t : ℕ, gn t ≤ 2*Real.exp (-rt Λ a*cn a t)
  | 0 => by simpa [cn] using gn_two 0
  | t+1 => by
    have ih := gn_count h t
    by_cases c : zn t/en t ≤ a
    · rw [(cn_succ a t).1 c]
      refine (good_step h c).trans ?_
      have := mul_le_mul_of_nonneg_left ih (Real.exp_pos (-rt Λ a)).le
      refine this.trans (le_of_eq ?_)
      rw [mul_left_comm,← Real.exp_add]; push_cast; ring_nf
    · rw [(cn_succ a t).2 c]
      exact (gn_anti (Nat.le_succ t)).trans ih

lemma pt_count (h : sp^2 ≤ Λ) (t : ℕ) : pt t ≤ 3*Real.exp (-rt Λ a*cn a t) := by
  have h1 := gn_count (a := a) h t
  have h2 := gn_low t
  have h3 := (seven_one t).2
  have h4 := Real.exp_pos (-rt Λ a*cn a t)
  linarith

/-- Proposition 4(a), for all large t. -/
theorem four_a (h : sp^2 ≤ Λ) (ha : a < 0.7*(3.44-Λ)/Λ) (hg : ∀ᶠ t in atTop, zn t/en t ≤ a) :
    0 < rt Λ a ∧ ∃ C : ℝ, ∀ t : ℕ, pt t ≤ C*Real.exp (-rt Λ a*t) := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.1 hg
  have r0 := rt_pos h ((an_nn T).trans (hT T le_rfl)) ha
  refine ⟨r0,3*Real.exp (rt Λ a*T),fun t => (pt_count (a := a) h t).trans ?_⟩
  rw [mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have c : t ≤ cn a t+T := by
    have : (Ico T t).card ≤ cn a t := card_le_card fun s hs => mem_filter.2
      ⟨mem_range.2 (mem_Ico.1 hs).2,hT s (mem_Ico.1 hs).1⟩
    rw [Nat.card_Ico] at this
    omega
  have c' : (t:ℝ) ≤ cn a t+T := by exact_mod_cast c
  nlinarith

lemma cn_le (a : ℝ) (t : ℕ) : (cn a t:ℝ)/t ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have := card_filter_le (range t) fun s => zn s/en s ≤ a
  rw [card_range] at this
  exact_mod_cast this

/-- A set of positive upper density is not empty. -/
lemma dens_nn {d : ℝ} (d0 : 0 < d) (hd : d ≤ limsup (fun t : ℕ => (cn a t:ℝ)/t) atTop) : 0 ≤ a := by
  classical
  by_contra! hn
  have z : ∀ t, cn a t = 0 := fun t => card_eq_zero.2 (filter_eq_empty_iff.2 fun s _ hs => by
    linarith [an_nn s])
  simp only [z,Nat.cast_zero,zero_div,limsup_const] at hd
  linarith

lemma low_up : liminf (fun t : ℕ => (cn a t:ℝ)/t) atTop ≤ limsup (fun t : ℕ => (cn a t:ℝ)/t) atTop :=
  liminf_le_limsup (up (cn_le a)) ⟨0,eventually_map.2 (Eventually.of_forall fun t => by positivity)⟩

/-- Proposition 4(a), for a set of t of lower density at least d: every rate below dr. -/
theorem four_low {d ρ : ℝ} (h : sp^2 ≤ Λ) (ha : a < 0.7*(3.44-Λ)/Λ) (d0 : 0 < d)
    (hd : d ≤ liminf (fun t : ℕ => (cn a t:ℝ)/t) atTop) (hρ : ρ < d*rt Λ a) :
    0 < rt Λ a ∧ ∃ C : ℝ, ∀ t : ℕ, pt t ≤ C*Real.exp (-ρ*t) := by
  have r0 := rt_pos h (dens_nn d0 (hd.trans low_up)) ha
  have ev : ∀ᶠ t : ℕ in atTop, ρ/rt Λ a < (cn a t:ℝ)/t := by
    refine eventually_lt_of_lt_liminf (lt_of_lt_of_le ?_ hd) ⟨0,eventually_map.2 (Eventually.of_forall fun t => by positivity)⟩
    rwa [div_lt_iff₀ r0]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ev.and (eventually_gt_atTop 0))
  refine ⟨r0,3*Real.exp (|ρ| * T),fun t => ?_⟩
  rw [mul_assoc,← Real.exp_add]
  rcases le_total T t with g | g
  · obtain ⟨h1,h2⟩ := hT t g
    have t0 : (0:ℝ) < t := Nat.cast_pos.2 h2
    rw [div_lt_div_iff₀ r0 t0] at h1
    refine (pt_count (a := a) h t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    have : 0 ≤ |ρ| * T := by positivity
    linarith
  · have h1 : pt t ≤ 1 := limsup_le_of_le (down (c := 0) fun N => sum_nonneg fun u _ => sq_nonneg _)
      (Eventually.of_forall (ps_one t))
    have h2 : 0 ≤ |ρ| * T+-ρ*t := by
      have g' : (t:ℝ) ≤ T := by exact_mod_cast g
      have h3 := mul_le_mul_of_nonneg_left g' (abs_nonneg ρ)
      have h4 := mul_le_mul_of_nonneg_right (le_abs_self ρ) (Nat.cast_nonneg (α := ℝ) t)
      linarith
    linarith [Real.one_le_exp h2]

/-- Proposition 4(a), for a set of t of upper density at least d: every rate below dr for infinitely many t. -/
theorem four_up {d ρ : ℝ} (h : sp^2 ≤ Λ) (ha : a < 0.7*(3.44-Λ)/Λ) (d0 : 0 < d)
    (hd : d ≤ limsup (fun t : ℕ => (cn a t:ℝ)/t) atTop) (hρ : ρ < d*rt Λ a) :
    0 < rt Λ a ∧ ∃ᶠ t : ℕ in atTop, pt t ≤ Real.exp (-ρ*t) := by
  have r0 := rt_pos h (dens_nn d0 hd) ha
  refine ⟨r0,?_⟩
  obtain ⟨σ,s1,s2⟩ := exists_between hρ
  have fr : ∃ᶠ t : ℕ in atTop, σ/rt Λ a < (cn a t:ℝ)/t := by
    refine frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (x := 0) fun t => by positivity)
      (lt_of_lt_of_le ?_ hd)
    rwa [div_lt_iff₀ r0]
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/(σ-ρ))
  refine (fr.and_eventually (big.and (eventually_gt_atTop 0))).mono fun t ht => ?_
  obtain ⟨h1,h2,h3⟩ := ht
  have t0 : (0:ℝ) < t := Nat.cast_pos.2 h3
  rw [div_lt_div_iff₀ r0 t0] at h1
  rw [div_le_iff₀ (by linarith)] at h2
  have e3 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  calc pt t ≤ 3*Real.exp (-rt Λ a*cn a t) := pt_count h t
    _ ≤ Real.exp 2*Real.exp (-rt Λ a*cn a t) := mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
    _ ≤ Real.exp (-ρ*t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith

/-- Proposition 4(b). -/
theorem four_b (h : sp^2 ≤ Λ) (ha : a < 0.7*(3.44-Λ)/Λ) (hg : ∃ᶠ t in atTop, zn t/en t ≤ a) :
    Tendsto pt atTop (𝓝 0) := by
  obtain ⟨t0,h0⟩ := hg.exists
  have r0 := rt_pos h ((an_nn t0).trans h0) ha
  have q1 : Real.exp (-rt Λ a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have l := tendsto_atTop_ciInf gn_anti ⟨0,by rintro _ ⟨t,rfl⟩; exact gn_nn t⟩
  set I := ⨅ t, gn t
  have I0 : 0 ≤ I := ge_of_tendsto' l gn_nn
  have l' : Tendsto (fun t => Real.exp (-rt Λ a)*gn t-gn (t+1)) atTop (𝓝 (Real.exp (-rt Λ a)*I-I)) :=
    (l.const_mul _).sub (l.comp (tendsto_add_atTop_nat 1))
  have I1 := ge_of_tendsto_of_frequently l' (hg.mono fun t ht => sub_nonneg.2 (good_step h ht))
  have I2 : I = 0 := by nlinarith
  rw [I2] at l
  refine squeeze_zero (fun t => ?_) (fun t => ?_) (by simpa using l.const_mul (1/0.7))
  · exact le_trans (by positivity) (pt_low t)
  · have h1 := gn_low t
    have h2 := (seven_one t).2
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num)]; linarith

/-! ### The constant by hand -/

lemma hand : sp^2 ≤ (14/9:ℝ)^2 := by
  refine pow_le_pow_left₀ (zero_le_one.trans sp_one) (ls_le (fun n => (P_ratio n).1) fun ε e0 => ?_) 2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (20/ε),eventually_gt_atTop 0] with N h1 h2
  have hN : (0:ℝ) < N := Nat.cast_pos.2 h2
  rw [div_le_iff₀ e0] at h1
  rw [div_le_iff₀ hN]
  have : 9*(P N:ℝ) ≤ 14*N+180 := by exact_mod_cast Runs.prefix_sum N
  linarith

lemma hand_star : (0.295:ℝ) < 0.7*(3.44-(14/9)^2)/(14/9)^2 := by norm_num

end Kol.Td
