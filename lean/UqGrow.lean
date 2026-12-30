import UqHeight
import ColBounds

/-!
# structure/unique-or-repeated, Proposition 4: growth

* `Gp w`: the distance from site 0 to the next copy on the right. `Sh`: moving to that copy; it preserves Q
  (`Sh_mp`), so the successive gaps are stationary.
* `prop_four`: in Case R, h_* = γ or Σ β_h (5/3)^h = ∞. `prop_four_often`: if h_* < γ, then
  β_h ≥ (3/5)^h/h² for infinitely many h.
-/

namespace Kol.Uq
open MeasureTheory Set TT Dk FG Filter Topology
open TZ hiding lt
open DZ.Ray (R)
open Kol.Columns.Balance (thirds)
open scoped ENNReal

open Classical in
/-- The distance to the next copy on the right, 0 if there is none. -/
noncomputable def Gp (w : Om) : ℕ := if h : ∃ n : ℕ, 0 < n ∧ w ∈ Cj (n:ℤ) then Nat.find h else 0

lemma Gp_iff {w : Om} {n : ℕ} (hn : 0 < n) : Gp w = n ↔ Nxt w n := by
  classical
  constructor
  · intro e
    unfold Gp at e
    split_ifs at e with h
    · subst e
      refine ⟨by exact_mod_cast (Nat.find_spec h).1,(Nat.find_spec h).2,fun i a b c => ?_⟩
      exact Nat.find_min h (m := i.toNat) (by omega) ⟨by omega,by rwa [Int.toNat_of_nonneg a.le]⟩
    · omega
  · rintro ⟨-,b,c⟩
    have h : ∃ n : ℕ, 0 < n ∧ w ∈ Cj (n:ℤ) := ⟨n,hn,b⟩
    unfold Gp
    rw [dite_eq_left h]
    refine (Nat.find_eq_iff h).2 ⟨⟨hn,b⟩,fun m hm q => c m (by exact_mod_cast q.1) (by exact_mod_cast hm) q.2⟩

/-- The next copy on the left is at -n. -/
def Pv (n : ℕ) : Set Om := {w | 0 < n ∧ w ∈ Cj (-(n:ℤ)) ∧ ∀ i : ℤ, 0 < i → i < n → w ∉ Cj (-i)}
def Nx (n : ℕ) : Set Om := {w | 0 < n ∧ w ∈ Cj (n:ℤ) ∧ ∀ i : ℤ, 0 < i → i < n → w ∉ Cj i}

lemma meas_Pv (n : ℕ) : MeasurableSet (Pv n) := by
  have : Pv n = {w | 0 < n} ∩ (Cj (-(n:ℤ)) ∩ ⋂ i : ℤ, ⋂ _ : 0 < i, ⋂ _ : i < n, (Cj (-i))ᶜ) := by
    ext w; simp only [Pv,mem_inter_iff,mem_iInter,mem_compl_iff,Set.mem_ofPred_eq]
  rw [this]
  exact (MeasurableSet.const _).inter ((meas_Cj _).inter
    (.iInter fun i => .iInter fun _ => .iInter fun _ => (meas_Cj _).compl))

lemma meas_Nx (n : ℕ) : MeasurableSet (Nx n) := by
  have : Nx n = {w | 0 < n} ∩ (Cj (n:ℤ) ∩ ⋂ i : ℤ, ⋂ _ : 0 < i, ⋂ _ : i < n, (Cj i)ᶜ) := by
    ext w; simp only [Nx,mem_inter_iff,mem_iInter,mem_compl_iff,Set.mem_ofPred_eq]
  rw [this]
  exact (MeasurableSet.const _).inter ((meas_Cj _).inter
    (.iInter fun i => .iInter fun _ => .iInter fun _ => (meas_Cj _).compl))

lemma mem_Nx {n : ℕ} {w : Om} : w ∈ Nx n ↔ 0 < n ∧ Gp w = n :=
  ⟨fun h => ⟨h.1,(Gp_iff h.1).2 ⟨by exact_mod_cast h.1,h.2⟩⟩,fun h => ⟨h.1,((Gp_iff h.1).1 h.2).2⟩⟩

lemma measurable_Gp : Measurable Gp := by
  refine measurable_to_countable' fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Gp ⁻¹' {0} = (⋃ n, Nx n)ᶜ := by
      ext w
      simp only [mem_preimage,mem_singleton_iff,mem_compl_iff,mem_iUnion,mem_Nx,not_exists,not_and]
      exact ⟨fun h n hn e => by omega,fun h => by by_contra q; exact h _ (Nat.pos_of_ne_zero q) rfl⟩
    rw [this]; exact (MeasurableSet.iUnion meas_Nx).compl
  · have : Gp ⁻¹' {n} = Nx n := by ext w; rw [mem_Nx]; exact ⟨fun h => ⟨hn,h⟩,fun h => h.2⟩
    rw [this]; exact meas_Nx n

/-- A next copy on the right is a site whose next copy on the left is site 0. -/
lemma Nx_eq (n : ℕ) : Nx n = Cj (n:ℤ) ∩ mj (n:ℤ) ⁻¹' Pv n := by
  ext w
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨b,a,mj_back b,fun i i0 i1 q => ?_⟩
    exact c ((n:ℤ)+(-i)) (by omega) (by omega) (mj_add b q)
  · rintro ⟨b,a,_,c⟩
    refine ⟨a,b,fun i i0 i1 q => ?_⟩
    have := mj_add (i := i) (mj_back b) (by rw [mj_mj]; exact q)
    exact c (n-i) (by omega) (by omega) (by rw [show -((n:ℤ)-i) = -(n:ℤ)+i by ring]; exact this)

/-- Moving to the next copy on the right. -/
noncomputable def Sh (w : Om) : Om := mj (Gp w) w

lemma measurable_Sh : Measurable Sh := by
  intro B hB
  have : Sh ⁻¹' B = ⋃ n : ℕ, Gp ⁻¹' {n} ∩ mj (n:ℤ) ⁻¹' B := by
    ext w; simp [Sh]
  rw [this]
  exact .iUnion fun n => (measurable_Gp (measurableSet_singleton n)).inter (measurable_mj _ hB)

lemma Pv_disj : Pairwise (Function.onFun Disjoint Pv) := by
  intro m n h
  refine Set.disjoint_left.2 fun w a b => ?_
  rcases lt_or_gt_of_ne h with g | g
  · exact b.2.2 m (by exact_mod_cast a.1) (by exact_mod_cast g) a.2.1
  · exact a.2.2 n (by exact_mod_cast b.1) (by exact_mod_cast g) b.2.1

lemma Pv_all (r : CR) : ∀ᵐ w ∂Q, w ∈ ⋃ n, Pv n := by
  classical
  filter_upwards [r] with w h
  obtain ⟨j,a,b⟩ := (h 0).2
  have h' : ∃ n : ℕ, 0 < n ∧ w ∈ Cj (-(n:ℤ)) := by
    refine ⟨(-j).toNat,by omega,?_⟩
    rwa [Int.toNat_of_nonneg (by omega),neg_neg]
  refine mem_iUnion.2 ⟨Nat.find h',(Nat.find_spec h').1,(Nat.find_spec h').2,fun i a b c => ?_⟩
  exact Nat.find_min h' (m := i.toNat) (by omega) ⟨by omega,by rwa [Int.toNat_of_nonneg a.le]⟩

lemma Gp_pos (r : CR) : ∀ᵐ w ∂Q, 0 < Gp w := by
  filter_upwards [r] with w h
  obtain ⟨j,a,b⟩ := (h 0).1
  obtain ⟨i,hi⟩ := lemma_first ⟨j,by simpa using a,b⟩
  have := hi.1
  have e : ((i.toNat:ℕ):ℤ) = i := by omega
  rw [(Gp_iff (n := i.toNat) (by omega)).2 (by rw [e]; exact hi)]; omega

/-- In Case R moving to the next copy preserves Q. -/
theorem Sh_mp (r : CR) : MeasurePreserving Sh Q Q := by
  refine ⟨measurable_Sh,Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply measurable_Sh hB]
  have a : Q (Sh ⁻¹' B) = Q (⋃ n, Nx n ∩ mj (n:ℤ) ⁻¹' B) := by
    refine measure_congr ?_
    filter_upwards [Gp_pos r] with w h
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_Nx]
    exact ⟨fun k => ⟨Gp w,⟨h,rfl⟩,k⟩,fun ⟨n,⟨_,e⟩,k⟩ => by rw [Sh,e]; exact k⟩
  have b : Q B = Q (⋃ n, Pv n ∩ B) := by
    refine measure_congr ?_
    filter_upwards [Pv_all r] with w h
    rw [← iUnion_inter]; exact ⟨fun k => ⟨h,k⟩,fun k => k.2⟩
  rw [a,b,measure_iUnion,measure_iUnion]
  · refine tsum_congr fun n => ?_
    have s : Cj (-(n:ℤ)) ∩ Pv n = Pv n := inter_eq_right.2 fun w h => h.2.1
    rw [Nx_eq,inter_assoc,← preimage_inter,carry _ ((meas_Pv n).inter hB),← inter_assoc,s]
  · exact fun m n h => (Pv_disj h).mono inter_subset_left inter_subset_left
  · exact fun n => (meas_Pv n).inter hB
  · intro m n h
    refine Set.disjoint_left.2 fun w p q => h ?_
    rw [← (mem_Nx.1 p.1).2,(mem_Nx.1 q.1).2]
  · exact fun n => (meas_Nx n).inter (measurable_mj _ hB)

/-- The position of the i-th copy on the right. -/
noncomputable def pos (i : ℕ) (w : Om) : ℕ := ∑ k ∈ Finset.range i, Gp (Sh^[k] w)

lemma pos_iter {w : Om} (h : ∀ k, 0 < Gp (Sh^[k] w)) (i : ℕ) :
    Sh^[i] w = mj (pos i w) w ∧ w ∈ Cj (pos i w : ℤ) := by
  induction i with
  | zero =>
    have z : mj 0 w = w := Prod.ext (zsh_zero _) rfl
    refine ⟨by simp [pos,z],?_⟩
    show ty (mv ((pos 0 w : ℕ):ℤ) (pt w)) = _
    simp [pos,mv_zero]
  | succ i ih =>
    have e : pos (i+1) w = pos i w + Gp (Sh^[i] w) := Finset.sum_range_succ _ _
    have g := ((Gp_iff (h i)).1 rfl).2.1
    rw [ih.1] at g
    have g' := mj_add ih.2 g
    rw [← ih.1] at g'
    rw [e]; push_cast
    refine ⟨?_,g'⟩
    rw [Function.iterate_succ_apply',Sh]
    generalize Gp (Sh^[i] w) = a
    rw [ih.1]
    refine Prod.ext ?_ rfl
    show zsh _ (zsh _ w.1) = zsh _ w.1
    rw [zsh_zsh]; congr 1; ring

lemma pos_mono {w : Om} (h : ∀ k, 0 < Gp (Sh^[k] w)) : StrictMono fun i => pos i w :=
  strictMono_nat_of_lt_succ fun i => by
    have e : pos (i+1) w = pos i w + Gp (Sh^[i] w) := Finset.sum_range_succ _ _
    have := h i
    show pos i w < pos (i+1) w
    omega

/-- If the m-th copy lies in the h-cell, the cell has at least m copies. -/
lemma Mc_ge {w : Om} (o : Ok w) (h : ∀ k, 0 < Gp (Sh^[k] w)) {m H : ℕ} (c : (pos m w : ℤ) < th H w.1) :
    m ≤ Mc H (pt w) := by
  have t := tl_nonpos_th_pos H o.1
  have := Finset.card_le_card_of_injOn (s := Finset.range m) (t := Cp H (pt w) (ty (pt w)))
    (fun i => (pos i w : ℤ)) (fun i hi => by
      have hi := Finset.mem_range.1 hi
      have l : pos i w < pos m w := pos_mono h hi
      refine mem_Cp.2 ⟨⟨by show tl H w.1 ≤ (pos i w:ℤ); have := t.1; omega,?_⟩,(pos_iter h i).2⟩
      show (pos i w:ℤ) < th H w.1
      omega)
    (fun i _ j _ e => (pos_mono h).injective (by
      have e : (pos i w:ℤ) = pos j w := e
      exact_mod_cast e))
  rwa [Finset.card_range] at this

lemma pos_mean (r : CR) (m : ℕ) : ∫⁻ w, (pos m w : ℝ≥0∞) ∂Q = m*∫⁻ w, (Gp w : ℝ≥0∞) ∂Q := by
  have mG : Measurable fun w => (Gp w : ℝ≥0∞) := (measurable_of_countable _).comp measurable_Gp
  have e : (fun w => (pos m w : ℝ≥0∞)) = fun w => ∑ k ∈ Finset.range m, (Gp (Sh^[k] w) : ℝ≥0∞) := by
    funext w; simp [pos]
  rw [e,lintegral_finsetSum (f := fun k w => (Gp (Sh^[k] w) : ℝ≥0∞)) _ fun k _ => mG.comp (measurable_Sh.iterate k)]
  rw [Finset.sum_congr rfl fun k _ => ((Sh_mp r).iterate k).lintegral_comp mG]
  simp

/-! ### Few sites are near the right end of a long cell -/

lemma edge (h n : ℕ) {L : ℝ} (hL : 0 < L) :
    nu.real ({x | ¬(tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x)} ∩ {x | L ≤ ln h x}) ≤ 2*n/L := by
  set A := {x | ¬(tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x)}
  have e (x : ℤ → Bool) (hx : x ∈ Xs) : ln h x = Lty (kz h x) := ln_eq h hx
  rw [← sum_kz h]
  have one : ∑ w ∈ KS h, 2*n/L*nu.real {x | kz h x = w} = 2*n/L := by
    have := sum_kz (μ := nu) h univ
    simp only [univ_inter,probReal_univ] at this
    rw [← Finset.mul_sum,this,mul_one]
  refine (Finset.sum_le_sum fun w hw => ?_).trans one.le
  rw [nu_kz hw,HH]
  by_cases c : L ≤ (Lty w:ℝ)
  · refine (measureReal_mono (inter_subset_inter_left _ inter_subset_left)).trans ((cover_key h n hw).trans ?_)
    have : (1:ℝ) ≤ Lty w/L := (one_le_div hL).2 c
    calc 2*(n:ℝ)*(1/(2*3^h)) = 2*n*(1/(2*3^h))*1 := (mul_one _).symm
      _ ≤ 2*n*(1/(2*3^h))*(Lty w/L) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · have z : nu.real (A ∩ {x | L ≤ ln h x} ∩ {x | kz h x = w}) = 0 := by
      rw [measureReal_eq_zero_iff (measure_ne_top _ _)]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [ae_Xs nu_mem] with x hx q
      have q1 : L ≤ ln h x := q.1.2
      have q2 : kz h x = w := q.2
      rw [e x hx,q2] at q1; exact c q1
    rw [z]; positivity

lemma Q_row {A : Set (ℤ → Bool)} (hA : MeasurableSet A) : Q.real (Prod.fst ⁻¹' A) ≤ 2*nu.real A := by
  rw [Q_apply (measurable_fst hA)]
  refine mul_le_mul_of_nonneg_left ((measureReal_mono inter_subset_left).trans ?_) (by norm_num)
  rw [show Prod.fst ⁻¹' A = A ×ˢ (univ : Set De) by ext; simp,measureReal_prod_prod,probReal_univ,mul_one]

lemma summ {δ : ℝ} (hδ : 0 < δ) (C : ℝ) : Summable fun h : ℕ => C*Real.exp (-(δ*h)) := by
  refine Summable.mul_left C ?_
  have := summable_geometric_of_lt_one (Real.exp_pos (-δ)).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  refine this.congr fun h => ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- Finite mean gap: the number of copies grows as fast as the cells. -/
theorem gap_finite (r : CR) (f : ∫⁻ w, (Gp w : ℝ≥0∞) ∂Q ≠ ⊤) {hs : ℝ} (h0 : 0 ≤ hs)
    (lim : ∀ᵐ w ∂Q, Tendsto (fun h : ℕ => Real.log (Mc h (pt w))/h) atTop (𝓝 hs)) : gam ≤ hs := by
  by_contra q
  push Not at q
  obtain ⟨δ,hδ,e⟩ : ∃ δ : ℝ, 0 < δ ∧ gam = hs+5*δ := ⟨(gam-hs)/5,by linarith,by ring⟩
  set E := (∫⁻ w, (Gp w : ℝ≥0∞) ∂Q).toReal
  set c : ℕ → ℝ := fun h => Real.exp ((gam-2*δ)*h)
  set L : ℕ → ℝ := fun h => Real.exp ((gam-δ)*h)
  set M : ℕ → ℝ := fun h => Real.exp ((gam-3*δ)*h)
  have big {a : ℝ} (ha : 0 ≤ a) (h : ℕ) : 1 ≤ Real.exp (a*h) := Real.one_le_exp (by positivity)
  have ceil {a : ℝ} (ha : 1 ≤ a) : (⌈a⌉₊:ℝ) ≤ 2*a := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans ha); linarith
  let C : ℕ → Set Om := fun h => Prod.fst ⁻¹'
    ({x | ¬(tl h x ≤ -((⌈c h⌉₊:ℕ):ℤ) ∧ ((⌈c h⌉₊:ℕ):ℤ) < th h x)} ∩ {x | L h ≤ ln h x})
  let D : ℕ → Set Om := fun h => {w | ENNReal.ofReal (c h) ≤ (pos ⌈M h⌉₊ w : ℝ≥0∞)}
  have mC (h : ℕ) : MeasurableSet ({x | ¬(tl h x ≤ -((⌈c h⌉₊:ℕ):ℤ) ∧ ((⌈c h⌉₊:ℕ):ℤ) < th h x)} ∩ {x | L h ≤ ln h x}) :=
    ((measurableSet_le (continuous_tl h).measurable measurable_const).inter
      (measurableSet_lt measurable_const (measurable_th h))).compl.inter
      (measurableSet_le measurable_const (measurable_ln h))
  have bC (h : ℕ) : Q (C h) ≤ ENNReal.ofReal (8*Real.exp (-(δ*h))) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((Q_row (mC h)).trans ?_)
    have a := edge h ⌈c h⌉₊ (L := L h) (Real.exp_pos _)
    have b : 2*(⌈c h⌉₊:ℝ)/L h ≤ 4*Real.exp (-(δ*h)) := by
      rw [div_le_iff₀ (Real.exp_pos _),mul_assoc,← Real.exp_add]
      have := ceil (big (a := gam-2*δ) (by linarith) h)
      rw [show -(δ*h)+(gam-δ)*h = (gam-2*δ)*h by ring]; linarith
    linarith
  have bD (h : ℕ) : Q (D h) ≤ ENNReal.ofReal (2*E*Real.exp (-(δ*h))) := by
    have mp : Measurable fun w => (pos ⌈M h⌉₊ w : ℝ≥0∞) := by
      refine (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp ?_
      exact Finset.measurable_fun_sum _ fun k _ => measurable_Gp.comp (measurable_Sh.iterate k)
    refine (meas_ge_le_lintegral_div mp.aemeasurable (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top).trans ?_
    rw [pos_mean r,← ENNReal.ofReal_toReal f,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (Real.exp_pos _),mul_assoc,← Real.exp_add,show -(δ*h)+(gam-2*δ)*h = (gam-3*δ)*h by ring]
    have a := ceil (big (a := gam-3*δ) (by linarith) h)
    have b : 0 ≤ E := ENNReal.toReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_right a b]
  have eC := ae_eventually_notMem (μ := Q) (s := C) (ne_top_of_le_ne_top (summ hδ 8).tsum_ofReal_ne_top
    (tsum_le_tsum bC))
  have eD := ae_eventually_notMem (μ := Q) (s := D) (ne_top_of_le_ne_top (summ hδ (2*E)).tsum_ofReal_ne_top
    (tsum_le_tsum bD))
  have gp : ∀ᵐ w ∂Q, ∀ k, 0 < Gp (Sh^[k] w) :=
    ae_all_iff.2 fun k => ((Sh_mp r).iterate k).quasiMeasurePreserving.ae (Gp_pos r)
  obtain ⟨w,w1,w2,w3,w4,w5,w6⟩ := (eC.and (eD.and (gp.and (lim.and ((ae_row growth).and ok_ae))))).exists
  obtain ⟨h,k1,k2,k3,k4,k5⟩ := (w1.and (w2.and ((w4.eventually_lt_const (show hs < hs+δ by linarith)).and
    ((w5.eventually_const_lt (show gam-δ < gam by linarith)).and (eventually_gt_atTop 0))))).exists
  have hp : (0:ℝ) < h := by exact_mod_cast k5
  have l0 : 0 < ln h w.1 := by
    have := tl_nonpos_th_pos h w6.1
    have : (0:ℤ) < th h w.1-tl h w.1 := by omega
    rw [ln]; exact_mod_cast this
  have l1 : L h ≤ ln h w.1 := by
    rw [lt_div_iff₀ hp] at k4
    exact ((Real.lt_log_iff_exp_lt l0).1 k4).le
  have t : ((⌈c h⌉₊:ℕ):ℤ) < th h w.1 := by
    by_contra g; exact k1 ⟨fun u => g u.2,l1⟩
  have p : (pos ⌈M h⌉₊ w:ℝ) < c h := by
    have k2 : ¬ENNReal.ofReal (c h) ≤ (pos ⌈M h⌉₊ w : ℝ≥0∞) := k2
    rw [← ENNReal.ofReal_natCast,ENNReal.ofReal_le_ofReal_iff (by positivity)] at k2
    exact not_le.1 k2
  have p' : pos ⌈M h⌉₊ w ≤ ⌈c h⌉₊ := by exact_mod_cast p.le.trans (Nat.le_ceil _)
  have g := Mc_ge w6 w3 (m := ⌈M h⌉₊) (H := h) (by omega)
  have g' : M h ≤ Mc h (pt w) := (Nat.le_ceil _).trans (by exact_mod_cast g)
  rw [div_lt_iff₀ hp] at k3
  have := Real.log_le_log (Real.exp_pos _) g'
  rw [Real.log_exp] at this
  nlinarith

/-! ### Infinite mean gap -/

/-- A word in a tile of height h has fewer than 2(5/3)^h letters. -/
lemma Br_len {h : ℕ} {w : List Bool} (b : Br h w) : (w.length:ℝ)+1 ≤ 2*(5/3)^h := by
  obtain ⟨c,ts,l,i⟩ := b
  have key (ts : List Bool) : ((W c ts).length:ℝ)+1 ≤ 2*(5/3)^ts.length := by
    induction ts using List.reverseRecOn with
    | nil => simp [W,Wf]; norm_num
    | append_singleton ts b ih =>
      have t := thirds (W c ts) (DZ.smooth_W c ts)
      have t : 3*(valsum (W c ts):ℝ) ≤ 5*(W c ts).length+2 := by exact_mod_cast t
      rw [W,Aer.W_snoc',Fx.len_E,List.length_append,List.length_singleton,pow_succ]
      change (valsum (W c ts):ℝ)+1 ≤ _
      linarith
  have := key ts
  rw [l] at this
  have : (w.length:ℝ) ≤ (W c ts).length := by exact_mod_cast i.length_le
  linarith

/-- The mean gap is at most 2Σβ_h(5/3)^h. -/
theorem gap_mean (r : CR) (s : Summable fun h => beta h*(5/3)^h) : ∫⁻ w, (Gp w : ℝ≥0∞) ∂Q ≠ ⊤ := by
  classical
  let A : ℕ → Set Om := fun h => {w | w ∈ Bt h ∧ ∀ s < h, w ∉ Bt s}
  have full : ∀ᵐ w ∂Q, w ∈ ⋃ h, A h := by
    filter_upwards [Bt_all,r] with w a b
    obtain ⟨j,p,q⟩ := (b 0).1
    have := mem_iUnion.1 (a.2 (mem_Rt.2 ⟨j,by simpa using p,q⟩))
    exact mem_iUnion.2 ⟨Nat.find this,Nat.find_spec this,fun s hs => Nat.find_min this hs⟩
  have e : ∫⁻ w, (Gp w : ℝ≥0∞) ∂Q = ∫⁻ w in ⋃ h, A h, (Gp w : ℝ≥0∞) ∂Q := by
    rw [Measure.restrict_eq_self_of_ae_mem full]
  have b (h : ℕ) : ∫⁻ w in A h, (Gp w : ℝ≥0∞) ∂Q ≤ ENNReal.ofReal (2*(beta h*(5/3)^h)) := by
    have c : ∀ w ∈ A h, (Gp w : ℝ≥0∞) ≤ ENNReal.ofReal (2*(5/3)^h) := by
      rintro w ⟨⟨j,n,d⟩,_⟩
      have n0 := n.1
      have g : Gp w = j.toNat := (Gp_iff (by omega)).2 (by rw [Int.toNat_of_nonneg n0.le]; exact n)
      have l := Br_len d
      rw [length_wd] at l
      push_cast at l
      rw [g,← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have mA : MeasurableSet (A h) := meas_step meas_Bt h
    refine (setLIntegral_mono measurable_const c).trans ?_
    rw [setLIntegral_const,← ofReal_measureReal,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    show 2*(5/3)^h*beta h = _
    ring
  rw [e]
  exact ne_top_of_le_ne_top (s.mul_left 2).tsum_ofReal_ne_top ((lintegral_iUnion_le _ _).trans (tsum_le_tsum b))

/-- **Proposition 4.** In Case R, h_* = γ or Σ β_h (5/3)^h diverges. -/
theorem prop_four (r : CR) {hs : ℝ}
    (lim : ∀ᵐ w ∂Q, Tendsto (fun h : ℕ => Real.log (Mc h (pt w))/h) atTop (𝓝 hs)) :
    hs = gam ∨ ¬Summable fun h => beta h*(5/3)^h := by
  obtain ⟨hs',a,b,c,-⟩ := prop_one
  obtain ⟨w,u,v⟩ := (lim.and c).exists
  have e := tendsto_nhds_unique u v
  subst e
  by_cases s : Summable fun h => beta h*(5/3)^h
  · exact Or.inl (le_antisymm b (gap_finite r (gap_mean r s) a lim))
  · exact Or.inr s

/-- **Proposition 4, second part.** If h_* < γ in Case R, then β_h ≥ (3/5)^h/h² for infinitely many h. -/
theorem prop_four_often (r : CR) {hs : ℝ} (l : hs < gam)
    (lim : ∀ᵐ w ∂Q, Tendsto (fun h : ℕ => Real.log (Mc h (pt w))/h) atTop (𝓝 hs)) :
    ∃ᶠ h : ℕ in atTop, (3/5:ℝ)^h/(h:ℝ)^2 ≤ beta h := by
  intro q
  refine (prop_four r lim).elim (fun e => l.ne e) fun n => n ?_
  have s : Summable fun h : ℕ => 1/(h:ℝ)^2 := Real.summable_one_div_nat_pow.2 (by norm_num)
  refine s.of_norm_bounded_eventually_nat ?_
  filter_upwards [q] with h g
  have b0 : 0 ≤ beta h := measureReal_nonneg
  rw [Real.norm_of_nonneg (by positivity)]
  have p : (3/5:ℝ)^h*(5/3)^h = 1 := by rw [← mul_pow]; norm_num
  calc beta h*(5/3)^h ≤ (3/5:ℝ)^h/(h:ℝ)^2*(5/3)^h := mul_le_mul_of_nonneg_right (not_le.1 g).le (by positivity)
    _ = ((3/5:ℝ)^h*(5/3)^h)/(h:ℝ)^2 := by ring
    _ = _ := by rw [p]

end Kol.Uq
