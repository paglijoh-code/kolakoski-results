import TdFacts

/-!
# `structure/two-decays`, Proposition 2: few types carry a share of the cuts

`A s t N x` is the sum of the errors of the tiles of x at the heights s ≤ i < t. `few` counts the types
with a small sum, `ps_low` turns this into a lower bound for the sum of the squared shares, and
`mass` is the estimate of their weight. `two` is Proposition 2.
-/
namespace Kol.Td
open Kol Filter Topology Finset

/-- The sum of the errors at the heights s ≤ i < t. -/
noncomputable def A (s t N x : ℕ) : ℝ := ∑ i ∈ Ico s t, |F i x-bn (P^[i] N)|

variable {s t N : ℕ} {G : Finset ℕ} {B m z : ℝ}

lemma A_nonneg (s t N x : ℕ) : 0 ≤ A s t N x := sum_nonneg fun _ _ => abs_nonneg _

/-! ### Counting -/

/-- Pairs E' ⊆ E ⊆ {0..n-1} with at most J elements in E. -/
lemma pairs_card (n J : ℕ) (z0 : 0 < z) (z1 : z ≤ 1) :
    ((((range n).powerset.filter fun E => E.card ≤ J).sigma fun E => E.powerset).card:ℝ) ≤ z⁻¹^J*(1+2*z)^n := by
  rw [card_sigma]
  push_cast
  have h1 : ∀ E ∈ (range n).powerset.filter (fun E => E.card ≤ J), ((E.powerset.card:ℕ):ℝ) ≤ z⁻¹^J*(2*z)^E.card := by
    intro E hE
    have hE := (mem_filter.1 hE).2
    rw [card_powerset]
    push_cast
    have : 1 ≤ z⁻¹^J*z^E.card := by
      rw [inv_pow,inv_mul_eq_div,one_le_div (by positivity)]
      exact pow_le_pow_of_le_one z0.le z1 hE
    rw [mul_pow]
    nlinarith [show (0:ℝ) < 2^E.card by positivity]
  refine (sum_le_sum h1).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans (le_of_eq ?_)
  rw [← mul_sum]
  congr 1
  have := sum_pow_mul_eq_add_pow (2*z) 1 (range n)
  simp only [one_pow,mul_one,card_range] at this
  rw [this,add_comm]

open Classical in
/-- The heights where the bias of the tile has not the sign of the bias of the beginning. -/
noncomputable def bad (s t N x : ℕ) : Finset ℕ := (Ico s t).filter fun i => F i x*bn (P^[i] N) ≤ 0
/-- Those among them where the last digit is 1. -/
noncomputable def odd (s t N x : ℕ) : Finset ℕ := (bad s t N x).filter fun i => (P^[i-1] x).bodd = true

lemma bad_card (hm : 0 < m) (hb : ∀ i ∈ Ico s t, m ≤ |bn (P^[i] N)|) {x : ℕ} (hA : A s t N x ≤ B) :
    (bad s t N x).card ≤ ⌊B/m⌋₊ := by
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hm]
  refine le_trans ?_ hA
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum (bad s t N x) (fun i => |F i x-bn (P^[i] N)|) m fun i hi => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _)
  obtain ⟨h1,h2⟩ := mem_filter.1 hi
  refine (hb i h1).trans ?_
  refine abs_le_abs_of_sq ?_
  nlinarith [sq_nonneg (F i x)]
where
  abs_le_abs_of_sq {a b : ℝ} (h : a^2 ≤ b^2) : |a| ≤ |b| := sq_le_sq.1 h

/-- The first s digits, the last digit, the bad heights and the digits there determine the type. -/
lemma code (st : s < t) {x y : ℕ} (h1 : ty s x = ty s y) (h2 : (P^[t-1] x).bodd = (P^[t-1] y).bodd)
    (h3 : bad s t N x = bad s t N y) (h4 : odd s t N x = odd s t N y) : ty t x = ty t y := by
  have key : ∀ r, s ≤ r → r ≤ t → ty r x = ty r y := by
    intro r sr
    induction r, sr using Nat.le_induction with
    | base => exact fun _ => h1
    | succ r sr ih =>
      intro rt
      have ih := ih (by omega)
      have hd : (P^[r] x).bodd = (P^[r] y).bodd := by
        rcases Nat.eq_or_lt_of_le rt with e | e
        · rw [show r = t-1 by omega]; exact h2
        by_contra hne
        have hs := sibling ih hne
        by_cases hr : r+1 ∈ bad s t N x
        · have a : r+1 ∈ odd s t N x ↔ r+1 ∈ odd s t N y := by rw [h4]
          have hr' := h3 ▸ hr
          simp only [odd,mem_filter,hr,hr',true_and,Nat.add_sub_cancel] at a
          exact hne (Bool.eq_iff_iff.2 a)
        · have hr' := h3 ▸ hr
          have i1 : r+1 ∈ Ico s t := mem_Ico.2 (by omega)
          simp only [bad,mem_filter,i1,true_and,not_le] at hr hr'
          rw [hs] at hr'
          linarith
      have a := congrArg Prod.fst ih
      have b := congrArg Prod.snd ih
      simp only [ty] at a b ⊢
      rw [phs_last,phs_last,a,b,hd]
  exact key t st.le le_rfl

lemma types_card (s : ℕ) (G : Finset ℕ) : (G.image (ty s)).card ≤ 2^(s+1) := by
  have h : ∀ x ∈ G, (fun u : Bool × List Bool => (u.1 :: u.2)) (ty s x) ∈
      (univ : Finset (List.Vector Bool (s+1))).image Subtype.val := fun x _ =>
    mem_image.2 ⟨⟨Kol.k x :: phs s x,by simp [length_phs]⟩,mem_univ _,rfl⟩
  have h2 : ((G.image (ty s)).image fun u : Bool × List Bool => (u.1 :: u.2)).card = (G.image (ty s)).card :=
    card_image_of_injective _ fun u v e => by
      have := List.cons.inj e
      exact Prod.ext this.1 this.2
  rw [← h2]
  refine (card_le_card (t := (univ : Finset (List.Vector Bool (s+1))).image Subtype.val)
    (image_subset_iff.2 fun u hu => ?_)).trans (card_image_le.trans ?_)
  · obtain ⟨x,hx,rfl⟩ := mem_image.1 hu
    exact h x hx
  · exact ((card_univ (α := List.Vector Bool (s+1))).trans ((card_vector _).trans (by rw [Fintype.card_bool]))).le

/-- *Count*: the types whose errors have a sum at most B. -/
lemma few (st : s < t) (hm : 0 < m) (hb : ∀ i ∈ Ico s t, m ≤ |bn (P^[i] N)|) (hA : ∀ x ∈ G, A s t N x ≤ B)
    (z0 : 0 < z) (z1 : z ≤ 1) :
    ((G.image (ty t)).card:ℝ) ≤ 2^(s+2)*(z⁻¹^⌊B/m⌋₊*(1+2*z)^t) := by
  let c : ℕ → (Bool × List Bool) × Bool × (Σ _ : Finset ℕ, Finset ℕ) :=
    fun x => (ty s x,(P^[t-1] x).bodd,⟨bad s t N x,odd s t N x⟩)
  let T := ((range t).powerset.filter fun E => E.card ≤ ⌊B/m⌋₊).sigma fun E => E.powerset
  have h1 : (G.image (ty t)).card ≤ (G.image c).card := by
    choose! f hf hf' using fun u (hu : u ∈ G.image (ty t)) => mem_image.1 hu
    refine card_le_card_of_injOn (fun u => c (f u)) (fun u hu => mem_image_of_mem c (hf u hu)) ?_
    intro u hu v hv e
    simp only [c,Prod.mk.injEq,Sigma.mk.injEq,heq_eq_eq] at e
    rw [← hf' u hu,← hf' v hv]
    exact code st e.1 e.2.1 e.2.2.1 e.2.2.2
  have h2 : G.image c ⊆ G.image (ty s) ×ˢ ((univ : Finset Bool) ×ˢ T) := by
    refine image_subset_iff.2 fun x hx => mem_product.2 ⟨mem_image_of_mem _ hx,mem_product.2 ⟨mem_univ _,?_⟩⟩
    refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_powerset.2 fun i hi => ?_,bad_card hm hb (hA x hx)⟩,
      mem_powerset.2 (filter_subset _ _)⟩
    exact mem_range.2 (mem_Ico.1 (mem_filter.1 hi).1).2
  have h3 := h1.trans (card_le_card h2)
  rw [card_product,card_product,card_univ,Fintype.card_bool] at h3
  have h4 : ((G.image (ty t)).card:ℝ) ≤ (G.image (ty s)).card*(2*T.card) := by exact_mod_cast h3
  have h5 : ((G.image (ty s)).card:ℝ) ≤ 2^(s+1) := by exact_mod_cast types_card s G
  have h6 := pairs_card t ⌊B/m⌋₊ z0 z1
  calc ((G.image (ty t)).card:ℝ) ≤ (G.image (ty s)).card*(2*T.card) := h4
    _ ≤ 2^(s+1)*(2*(z⁻¹^⌊B/m⌋₊*(1+2*z)^t)) := by gcongr
    _ = _ := by ring

/-- Cauchy–Schwarz for the shares. -/
lemma cs (hG : G ⊆ range N) : ((G.card:ℝ)/N)^2 ≤ (G.image (ty t)).card*ps t N := by
  have h1 : (G.card:ℝ)/N ≤ ∑ u ∈ G.image (ty t), share t N u := by
    simp only [share]
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [card_eq_sum_card_image (ty t) G]
    push_cast
    exact sum_le_sum fun u _ => Nat.cast_le.2 (card_le_card (filter_subset_filter _ hG))
  have h2 := sq_sum_le_card_mul_sum_sq (s := G.image (ty t)) (f := share t N)
  have h3 : ∑ u ∈ G.image (ty t), share t N u^2 ≤ ps t N :=
    sum_le_sum_of_subset_of_nonneg (image_subset_image hG) fun _ _ _ => sq_nonneg _
  have h4 : (0:ℝ) ≤ (G.card:ℝ)/N := by positivity
  exact ((pow_le_pow_left₀ h4 h1 2).trans h2).trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))

/-! ### The weight at two heights -/

lemma ratio (t N x : ℕ) : (3+F t x)/(3+bn (P^[t] N)) ≤ Real.exp (|F t x-bn (P^[t] N)|/2) := by
  have h1 := bn_lo (P^[t] N)
  have h2 : 0 < 3+bn (P^[t] N) := by linarith
  have h3 := le_abs_self (F t x-bn (P^[t] N))
  have h4 := abs_nonneg (F t x-bn (P^[t] N))
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [div_le_iff₀ h2]
  nlinarith

lemma ratio_pos (t N x : ℕ) : 0 < (3+F t x)/(3+bn (P^[t] N)) :=
  div_pos (by linarith [F_lo t x]) (by linarith [bn_lo (P^[t] N)])

lemma w_up (hN : 0 < N) (st : s ≤ t) (x : ℕ) : w t N x ≤ w s N x*Real.exp (A s t N x/2) := by
  induction t, st using Nat.le_induction with
  | base => simp [A]
  | succ t st ih =>
    have e : A s (t+1) N x/2 = A s t N x/2+|F t x-bn (P^[t] N)|/2 := by rw [A,A,sum_Ico_succ_top st,add_div]
    rw [w_succ t hN,e,Real.exp_add,← mul_assoc]
    exact mul_le_mul ih (ratio t N x) (ratio_pos t N x).le (mul_nonneg (w_nonneg _ _ _) (Real.exp_pos _).le)

lemma w_hand (hN : 180 ≤ N) (s x : ℕ) : w s N x ≤ 146*(14/13)^s/N := by
  have h1 := L_le s x
  have h2 := it_big s hN
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  have h3 : (0:ℝ) < (13/9)^s*N/2 := by positivity
  have e : (14/9:ℝ)^s = (14/13)^s*(13/9)^s := by rw [← mul_pow]; norm_num
  calc w s N x ≤ 73*(14/9)^s/((13/9)^s*N/2) := div_le_div₀ (by positivity) h1 h3 h2
    _ = _ := by rw [e]; field_simp; norm_num

/-- *Back to the uniform cut*, and Cauchy–Schwarz: a set of cuts with small sums of errors and with
weight q at height s bounds the sum of the squared shares from below. -/
lemma ps_low (hN : 180 ≤ N) (st : s < t) (hm : 0 < m) (hb : ∀ i ∈ Ico s t, m ≤ |bn (P^[i] N)|) (hG : G ⊆ range N)
    (hA : ∀ x ∈ G, A s t N x ≤ B) (z0 : 0 < z) (z1 : z ≤ 1) {q : ℝ} (q0 : 0 ≤ q) (hq : q ≤ ∑ x ∈ G, w s N x) :
    (q*(13/14)^s/146)^2 ≤ 2^(s+2)*(z⁻¹^⌊B/m⌋₊*(1+2*z)^t)*ps t N := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  have h1 : q ≤ G.card*(146*(14/13)^s/N) := by
    have := sum_le_card_nsmul G (w s N) _ fun x _ => w_hand hN s x
    rw [nsmul_eq_mul] at this; exact hq.trans this
  have e : (13/14:ℝ)^s*(14/13)^s = 1 := by rw [← mul_pow]; norm_num
  have h2 : q*(13/14)^s/146 ≤ (G.card:ℝ)/N := by
    have h3 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ (13/14)^s/146 by positivity)
    have h4 : (G.card:ℝ)*(146*(14/13)^s/N)*((13/14)^s/146) = G.card/N := by
      rw [show (G.card:ℝ)*(146*(14/13)^s/N)*((13/14)^s/146) = G.card/N*((13/14)^s*(14/13)^s) by ring,e,mul_one]
    rw [h4] at h3; rwa [← mul_div_assoc] at h3
  have h5 : 0 ≤ ps t N := sum_nonneg fun _ _ => sq_nonneg _
  exact ((pow_le_pow_left₀ (by positivity) h2 2).trans (cs hG)).trans
    (mul_le_mul_of_nonneg_right (few st hm hb hA z0 z1) h5)

/-! ### The potential -/

/-- Φ_r. -/
noncomputable def Ph (B : ℝ) (s N r : ℕ) : ℝ := ∑ x ∈ range N, w r N x*min (A s r N x/B) 1

/-- *One step.* -/
lemma Ph_succ (hN : 0 < N) (hB : 0 < B) {r : ℕ} (sr : s ≤ r) :
    Ph B s N (r+1) ≤ Ph B s N r+del r N*(1/(2*(3+bn (P^[r] N)))+2/B) := by
  set b := bn (P^[r] N) with eb
  have b1 := bn_lo (P^[r] N)
  have b0 : 0 < 3+b := by linarith
  have key : ∀ x ∈ range N, w (r+1) N x*min (A s (r+1) N x/B) 1 ≤
      w r N x*min (A s r N x/B) 1+w r N x*|F r x-b| * (1/(2*(3+b))+2/B)+(w r N x*F r x-w r N x*b)/(2*(3+b)) := by
    intro x _
    have w0 := w_nonneg r N x
    set f := F r x
    have f1 := F_lo r x
    have f2 := F_hi r x
    set g := min (A s r N x/B) 1
    have g0 : 0 ≤ g := le_min (div_nonneg (A_nonneg _ _ _ _) hB.le) zero_le_one
    have g1 : g ≤ 1 := min_le_right _ _
    have h1 : min (A s (r+1) N x/B) 1 ≤ g+|f-b|/B := by
      rw [A,sum_Ico_succ_top sr,add_div]
      have hp : 0 ≤ |f-b|/B := by positivity
      rcases min_cases (A s r N x/B) 1 with ⟨e,-⟩ | ⟨e,-⟩
      · exact (min_le_left _ _).trans (by simp only [g,e]; rfl)
      · exact (min_le_right _ _).trans (by simp only [g,e]; linarith)
    have r0 : 0 ≤ (3+f)/(3+b) := div_nonneg (by linarith) b0.le
    have r1 : (3+f)/(3+b) = 1+(f-b)/(3+b) := by field_simp; ring
    have r2 : (3+f)/(3+b) ≤ 2 := by rw [div_le_iff₀ b0]; linarith
    have h2 : g*(f-b) ≤ (|f-b|+(f-b))/2 := by
      rcases le_total 0 (f-b) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonpos h]; nlinarith
    rw [w_succ r hN,mul_assoc]
    have h3 : (3+f)/(3+b)*min (A s (r+1) N x/B) 1 ≤ g+|f-b| * (1/(2*(3+b))+2/B)+(f-b)/(2*(3+b)) := by
      calc (3+f)/(3+b)*min (A s (r+1) N x/B) 1 ≤ (3+f)/(3+b)*(g+|f-b|/B) := mul_le_mul_of_nonneg_left h1 r0
        _ = g+g*(f-b)/(3+b)+(3+f)/(3+b)*(|f-b|/B) := by rw [r1]; ring
        _ ≤ g+(|f-b|+(f-b))/2/(3+b)+2*(|f-b|/B) := by gcongr
        _ = _ := by field_simp; ring
    calc w r N x*((3+f)/(3+b)*min (A s (r+1) N x/B) 1) ≤ _ := mul_le_mul_of_nonneg_left h3 w0
      _ = _ := by ring
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_div,sum_sub_distrib,sum_wF r hN,← sum_mul,sum_w r hN,one_mul,
    sub_self,zero_div,add_zero]
  rfl

lemma Ph_le (hN : 0 < N) (hB : 0 < B) (st : s ≤ t) :
    Ph B s N t ≤ ∑ i ∈ Ico s t, del i N*(1/(2*(3+bn (P^[i] N)))+2/B) := by
  induction t, st using Nat.le_induction with
  | base => simp [Ph,A]
  | succ t st ih =>
    rw [sum_Ico_succ_top st]
    exact (Ph_succ hN hB st).trans (add_le_add_left ih _)

open Classical in
/-- The weight of the cuts with a sum of errors below B. -/
lemma mass (hN : 0 < N) (hB : 0 < B) (st : s ≤ t) :
    1-Ph B s N t ≤ ∑ x ∈ (range N).filter (fun x => A s t N x < B), w t N x := by
  have h1 := sum_w t hN
  rw [← sum_filter_add_sum_filter_not (range N) (fun x => A s t N x < B)] at h1
  have h2 : ∑ x ∈ (range N).filter (fun x => ¬A s t N x < B), w t N x ≤ Ph B s N t := by
    refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
      mul_nonneg (w_nonneg t N x) (le_min (div_nonneg (A_nonneg _ _ _ _) hB.le) zero_le_one))
    have := not_lt.1 (mem_filter.1 hx).2
    rw [min_eq_right ((one_le_div hB).2 this),mul_one]
  have _ := st
  linarith

/-! ### Proposition 2 -/

/-- b = 2(14/13)². -/
noncomputable def bb : ℝ := 2*(14/13)^2

lemma ps_one (t N : ℕ) : ps t N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp [ps]
  have hN : (0:ℝ) < N := Nat.cast_pos.2 h
  have h0 : ∀ u, share t N u ≤ 1 := fun u => by
    rw [share,div_le_one hN]
    exact_mod_cast (card_filter_le _ _).trans (card_range N).le
  have h1 : ∀ u, 0 ≤ share t N u := fun u => by rw [share]; positivity
  calc ps t N ≤ ∑ u ∈ (range N).image (ty t), share t N u :=
        sum_le_sum fun u _ => by nlinarith [h0 u,h1 u]
    _ = 1 := by
      simp only [share]
      rw [← sum_div,div_eq_one_iff_eq hN.ne']
      have := card_eq_sum_card_image (ty t) (range N)
      rw [card_range] at this
      exact_mod_cast this.symm

/-- **Proposition 2.** -/
theorem two (hD : Tendsto Dw atTop (𝓝 0)) (h0 : 0 < ms) {κ : ℝ} (k0 : 0 < κ) (k1 : κ < 1) :
    ∃ c₀ > 0, ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ s t : ℕ, 1 ≤ s → s < t → ∑ i ∈ Ico s t, de i ≤ 2*(3-ms)*(1-κ) →
      c₀*(1/((t:ℝ)+1)^C₀)*(1/bb^s) ≤ pt t := by
  have m1 := ms_ninth
  set B := 24/κ with eB
  have hB : 0 < B := by positivity
  set J := ⌊B/(ms/2)⌋₊
  have e2 := Real.exp_pos 2
  have eq := Real.exp_pos (B/2)
  refine ⟨(κ/3/Real.exp (B/2)/146)^2/(4*Real.exp 2),by positivity,J+1,by omega,fun s t s1 st hs => ?_⟩
  have t0 : (0:ℝ) < (t:ℝ)+1 := by positivity
  set ε := min (κ/(3*((t:ℝ)+2))) (ms/2) with eε
  have ε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have ε1 : ε*((t:ℝ)+2) ≤ κ/3 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (κ/(3*((t:ℝ)+2))) (ms/2)) (show (0:ℝ) ≤ (t:ℝ)+2 by positivity)
    refine this.trans (le_of_eq ?_); field_simp
  have ε2 : ε ≤ ms/2 := min_le_right _ _
  refine le_ls (ps_one t) ((choice hD t ε0).mono ?_)
  rintro N ⟨hN,hi⟩
  have hN0 : 0 < N := by omega
  set a := 3-ms
  have a1 : 2 ≤ a := by simp only [a]; linarith
  have tε : 0 ≤ (t:ℝ)*ε := by positivity
  have aε : 0 < a-ε := by nlinarith
  have hP : Ph B s N t ≤ 1-κ/3 := by
    refine (Ph_le hN0 hB st.le).trans ?_
    have h1 : ∀ i ∈ Ico s t, del i N*(1/(2*(3+bn (P^[i] N)))+2/B) ≤ (de i+ε)*(1/(2*(a-ε))+2/B) := fun i hi' => by
      obtain ⟨-,u,v⟩ := hi i (mem_Ico.1 hi').2.le
      have := (abs_le.1 u).1
      have h3 : a-ε ≤ 3+bn (P^[i] N) := by simp only [a]; linarith
      have h4 : 0 < 3+bn (P^[i] N) := by linarith
      have := del_nonneg i N
      have := de_nonneg i
      gcongr
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul]
    have h2 : ∑ i ∈ Ico s t, de i+((t-s:ℕ):ℝ)*ε ≤ 2*a*(1-κ)+t*ε := by
      have : ((t-s:ℕ):ℝ) ≤ t := Nat.cast_le.2 (Nat.sub_le _ _)
      have := mul_le_mul_of_nonneg_right this ε0.le
      linarith
    have h3 : 0 ≤ 1/(2*(a-ε))+2/B := by positivity
    refine (mul_le_mul_of_nonneg_right h2 h3).trans ?_
    have h4 : (2*a*(1-κ)+t*ε)*(1/(2*(a-ε))) ≤ 1-κ+κ/12 := by
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      nlinarith
    have h5 : (2*a*(1-κ)+t*ε)*(2/B) ≤ κ/2+κ/12 := by
      have e : 2/B = κ/12 := by rw [eB]; field_simp; norm_num
      rw [e]
      have : 2*a*(1-κ)+t*ε ≤ 7 := by
        have : a ≤ 3 := by simp only [a]; linarith
        nlinarith
      nlinarith
    rw [mul_add]; linarith
  classical
  set G := (range N).filter fun x => A s t N x < B
  have h1 := mass hN0 hB (s := s) (t := t) st.le
  have h2 : κ/3/Real.exp (B/2) ≤ ∑ x ∈ G, w s N x := by
    rw [div_le_iff₀ eq,sum_mul]
    refine (show κ/3 ≤ _ by linarith).trans (sum_le_sum fun x hx => (w_up hN0 st.le x).trans ?_)
    have := (mem_filter.1 hx).2
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (w_nonneg _ _ _)
  have h3 := ps_low hN st (half_pos h0) (fun i hi' => by have := (hi i (mem_Ico.1 hi').2.le).1; linarith)
    (filter_subset _ _) (fun x hx => (mem_filter.1 hx).2.le) (z := 1/((t:ℝ)+1)) (by positivity)
    (by rw [div_le_one t0]; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]) (by positivity) h2
  have h4 : (1+2*(1/((t:ℝ)+1)))^t ≤ Real.exp 2 := by
    have g1 := Real.add_one_le_exp (2*(1/((t:ℝ)+1)))
    refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+2*(1/((t:ℝ)+1)) ≤ _) t).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [show (t:ℝ)*(2*(1/((t:ℝ)+1))) = 2*t/((t:ℝ)+1) by ring,div_le_iff₀ t0]; linarith
  have h5 : 0 ≤ ps t N := sum_nonneg fun _ _ => sq_nonneg _
  have h6 : (1/((t:ℝ)+1))⁻¹^J ≤ ((t:ℝ)+1)^(J+1) := by
    rw [one_div,inv_inv]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]) (Nat.le_succ J)
  have h7 : (κ/3/Real.exp (B/2)*(13/14)^s/146)^2 ≤ 2^(s+2)*(((t:ℝ)+1)^(J+1)*Real.exp 2)*ps t N :=
    h3.trans (by gcongr)
  have hb : bb^s*((13/14:ℝ)^s)^2 = 2^s := by
    rw [bb,mul_pow,← pow_mul,mul_comm 2 s,pow_mul,mul_assoc,← mul_pow,← mul_pow]; norm_num
  have b0 : 0 < bb^s := by unfold bb; positivity
  rw [mul_one_div,mul_one_div,div_div,div_div,div_le_iff₀ (by positivity)]
  have h8 := mul_le_mul_of_nonneg_left h7 b0.le
  have e1 : bb^s*(κ/3/Real.exp (B/2)*(13/14)^s/146)^2 = (κ/3/Real.exp (B/2)/146)^2*2^s := by
    rw [← hb]; ring
  rw [e1] at h8
  refine le_of_mul_le_mul_right (h8.trans (le_of_eq ?_)) (show (0:ℝ) < 2^s by positivity)
  rw [pow_add 2 s 2]; ring

end Kol.Td
