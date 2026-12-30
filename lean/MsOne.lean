import MsPath
import TrCor

/-! structure/mean-square-gaps: the conditions (C) and (D′), Theorem 1 and Theorem 2. -/
namespace Kol.Tr
open Filter Topology Kol.Hist MeasureTheory
variable {a b c h i j n w x y H : ℕ} {u v W : ℕ × ℕ}

/-- γ̃_a²: every sampling level below the split; the index (j, i) stands for n = j+1+i. -/
noncomputable def gt2 (a : ℕ) : ℝ := ⨆ p : ℕ × ℕ, En (p.1+1+p.2) p.1 fun u => gp u a^2
/-- γ̄_a²: the levels j+1 ≤ n ≤ j+a+1 only. -/
noncomputable def gb2 (a : ℕ) : ℝ := ⨆ p : ℕ × Fin (a+1), En (p.1+1+p.2) p.1 fun u => gp u a^2

lemma En_const (h : j ≤ n) (c : ℝ) : En n j (fun _ => c) = c := by
  unfold En; rw [← Finset.sum_mul,wq_sum h,one_mul]
lemma gp2_le (h : j ≤ n) (a : ℕ) : En n j (fun u => gp u a^2) ≤ 4 := by
  rw [← En_const h 4]
  refine En_mono fun v hv => ?_
  have := gp_le (row_pc hv) a
  have := gp_nonneg v a
  nlinarith

lemma gt2_bdd (a : ℕ) : BddAbove (Set.range fun p : ℕ × ℕ => En (p.1+1+p.2) p.1 fun u => gp u a^2) :=
  ⟨4,by rintro _ ⟨p,rfl⟩; exact gp2_le (by omega) a⟩
lemma gb2_bdd (a : ℕ) :
    BddAbove (Set.range fun p : ℕ × Fin (a+1) => En (p.1+1+p.2) p.1 fun u => gp u a^2) :=
  ⟨4,by rintro _ ⟨p,rfl⟩; exact gp2_le (by omega) a⟩

lemma le_gt2 (h : j < n) (a : ℕ) : En n j (fun u => gp u a^2) ≤ gt2 a := by
  have := le_ciSup (gt2_bdd a) (j,n-(j+1))
  dsimp only at this
  rwa [show j+1+(n-(j+1)) = n by omega] at this
lemma le_gb2 (h : j < n) (h' : n ≤ j+a+1) : En n j (fun u => gp u a^2) ≤ gb2 a := by
  have := le_ciSup (gb2_bdd a) (j,⟨n-(j+1),by omega⟩)
  dsimp only at this
  rwa [show j+1+(n-(j+1)) = n by omega] at this
lemma En_sq_nonneg (a : ℕ) : 0 ≤ En n j fun u => gp u a^2 := En_nonneg fun _ _ => sq_nonneg _
lemma gb2_nonneg (a : ℕ) : 0 ≤ gb2 a :=
  (En_sq_nonneg a).trans (le_gb2 (j := 0) (n := 1) (by omega) (by omega))
lemma gt2_nonneg (a : ℕ) : 0 ≤ gt2 a := (En_sq_nonneg a).trans (le_gt2 (j := 0) (n := 1) (by omega) a)
/-- γ̄_a ≤ γ̃_a. -/
lemma gb2_le (a : ℕ) : gb2 a ≤ gt2 a := ciSup_le fun p => le_gt2 (by omega) a

/-- The weight (1+a)^{3/2}. -/
noncomputable def wt (a : ℕ) : ℝ := (1+(a:ℝ))^(3/2:ℝ)
lemma wt_pos (a : ℕ) : 0 < wt a := by unfold wt; positivity
lemma wt_eq (a : ℕ) : wt a = (1+(a:ℝ))^2*(1/√(1+a)) := by
  have p : (0:ℝ) < 1+a := by positivity
  rw [wt,Real.sqrt_eq_rpow,one_div,← Real.rpow_neg p.le,← Real.rpow_natCast,← Real.rpow_add p]
  norm_num

/-- (C). -/
def CC : Prop := Summable fun a => wt a*gt2 a
/-- (D′). -/
def DD : Prop := Summable fun a => wt a*gb2 a

/-- (C) implies (D′). -/
theorem CC.dd (h : CC) : DD := h.of_nonneg_of_le (fun a => mul_nonneg (wt_pos a).le (gb2_nonneg a))
  fun a => mul_le_mul_of_nonneg_left (gb2_le a) (wt_pos a).le

/-- θ(D), a function of the sequence g_a of squares only. -/
noncomputable def tht (g : ℕ → ℝ) (D : ℕ) : ℝ :=
  (1+√(∑' a, wt a*g a))/2*√(∑' a, wt (a+D)*g (a+D))

lemma tht_nonneg (g : ℕ → ℝ) (D : ℕ) : 0 ≤ tht g D := by unfold tht; positivity

lemma tht_lim (g : ℕ → ℝ) : Tendsto (tht g) atTop (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto _).comp (tendsto_sum_nat_add fun a => wt a*g a)
  have := this.const_mul ((1+√(∑' a, wt a*g a))/2)
  rwa [Real.sqrt_zero,mul_zero] at this

lemma Pr_wq (h : j ≤ n) (X : Set (ℕ × ℕ)) [DecidablePred (· ∈ X)] :
    Pr j (n-j) X = ∑ v ∈ row j with v ∈ X, wq n j v := by
  unfold Pr q wq
  rw [Nat.add_sub_cancel' h]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- Theorem 1 for any sequence of squares that bounds the averages on the path. -/
theorem one_gen {g : ℕ → ℝ} (g0 : ∀ a, 0 ≤ g a) (hs : Summable fun a => wt a*g a) (hw : w ≤ n)
    (hg : ∀ j < w, ∀ a, w ≤ j+1+a → En n j (fun u => gp u a^2) ≤ g a) (D : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Pr w (n-w) {v | ∃ h ≥ D, κ < |F h v-M (h+w)|} ≤ κ⁻¹*tht g D := by
  classical
  let B : ℕ → ℕ × ℕ → Prop := fun h v => κ < |F h v-M (w+h)|
  obtain ⟨H,hH⟩ : ∃ H, ∀ v ∈ row w, (∃ h ≥ D, B h v) → ∃ h ≥ D, h < H ∧ B h v := by
    have : ∀ v, ∃ T, (∃ h ≥ D, B h v) → ∃ h ≥ D, h < T ∧ B h v := fun v => by
      by_cases c : ∃ h ≥ D, B h v
      · obtain ⟨h,h1,h2⟩ := c
        exact ⟨h+1,fun _ => ⟨h,h1,by omega,h2⟩⟩
      · exact ⟨0,fun c' => (c c').elim⟩
    choose f hf using this
    refine ⟨(row w).sup f,fun v hv c => ?_⟩
    obtain ⟨h,h1,h2,h3⟩ := hf v c
    exact ⟨h,h1,h2.trans_le (Finset.le_sup hv),h3⟩
  have e (a : ℕ) : (1+(a:ℝ))^2*(1/√(1+a))*√(g a)^2 = wt a*g a := by
    rw [Real.sq_sqrt (g0 a),wt_eq]
  have nn (a : ℕ) : 0 ≤ wt a*g a := mul_nonneg (wt_pos a).le (g0 a)
  have key := core wts_half (γ := fun a => √(g a)) (fun a => Real.sqrt_nonneg _) hw
    (fun j hj a ha => by rw [Real.sq_sqrt (g0 a)]; exact hg j hj a ha)
    (G := ∑' a, wt a*g a) (fun N => by
      rw [Finset.sum_congr rfl fun a _ => e a]; exact hs.sum_le_tsum _ fun a _ => nn a)
    (D := D) (H := H) (Q := ∑' a, wt (a+D)*g (a+D)) (fun N => by
      rw [Finset.sum_congr rfl fun a _ => e a,Finset.sum_Ico_eq_sum_range]
      have := ((summable_nat_add_iff D).2 hs).sum_le_tsum (Finset.range (N-D)) fun a _ => nn (a+D)
      simpa only [Nat.add_comm D] using this)
  change _ ≤ tht g D at key
  rw [inv_mul_eq_div,le_div_iff₀ hκ]
  refine le_trans ?_ key
  rw [Pr_wq hw,Finset.sum_mul]
  unfold En
  refine (Finset.sum_le_sum fun v hv => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun v hv _ => mul_nonneg (wq_nonneg n v hv) (Real.sqrt_nonneg _))
  obtain ⟨hv,h',a1,a2⟩ := Finset.mem_filter.1 hv
  obtain ⟨h,h1,h2,h3⟩ := hH v hv ⟨h',a1,by simp only [B]; rwa [Nat.add_comm w]⟩
  refine mul_le_mul_of_nonneg_left (h3.le.trans ?_) (wq_nonneg n v hv)
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have := Finset.single_le_sum (f := fun h => (1:ℝ)*(F h v-M (w+h))^2) (fun h _ => by positivity)
    (Finset.mem_Ico.2 ⟨h1,h2⟩)
  rwa [one_mul] at this

/-- **Theorem 1 (i)**, with κ⁻¹ in place of κ⁻² and for all κ > 0. -/
theorem thm_one (hC : CC) (hw : w ≤ n) (D : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Pr w (n-w) {v | ∃ h ≥ D, κ < |F h v-M (h+w)|} ≤ κ⁻¹*tht gt2 D :=
  one_gen gt2_nonneg hC hw (fun j hj a _ => le_gt2 (by omega) a) D hκ

/-- **Theorem 1 (ii)**. -/
theorem thm_one' (hD : DD) (w D : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Pr w 0 {v | ∃ h ≥ D, κ < |F h v-M (h+w)|} ≤ κ⁻¹*tht gb2 D := by
  have := one_gen gb2_nonneg hD (le_refl w) (fun j hj a ha => le_gb2 hj (by omega)) D hκ
  rwa [Nat.sub_self] at this

/-- Theorem 1 as printed. -/
theorem one_printed : (CC → ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) ∧ ∀ n w D : ℕ, w ≤ n → 1 ≤ D →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 → Pr w (n-w) {v | ∃ h ≥ D, κ < |F h v-M (h+w)|} ≤ (κ^2)⁻¹*θ D) ∧
    (DD → ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) ∧ ∀ w D : ℕ, 1 ≤ D →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 → Pr w 0 {v | ∃ h ≥ D, κ < |F h v-M (h+w)|} ≤ (κ^2)⁻¹*θ D) := by
  have k (κ : ℝ) (h0 : 0 < κ) (h1 : κ ≤ 1) (g : ℕ → ℝ) (D : ℕ) : κ⁻¹*tht g D ≤ (κ^2)⁻¹*tht g D :=
    mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by nlinarith)) (tht_nonneg g D)
  exact ⟨fun h => ⟨_,tht_lim gt2,fun n w D hw _ κ h0 h1 => (thm_one h hw D h0).trans (k κ h0 h1 _ D)⟩,
    fun h => ⟨_,tht_lim gb2,fun w D _ κ h0 h1 => (thm_one' h w D h0).trans (k κ h0 h1 _ D)⟩⟩

/-! ### Theorem 2 -/

/-- A part differs from the whole by at most the gap. -/
lemma kid_step (hv : Pc v) (hu : u ∈ kids v) (a : ℕ) : |F a u-F (a+1) v| ≤ gp v a := by
  have la := L_kids hv a
  have da := D_kids hv a
  by_cases s : Sp v
  · obtain ⟨l,r⟩ := sp_pc hv s
    rw [kids_sp hv s] at la da
    have xa := L_pos l a
    have ya := L_pos r a
    have fa : F (a+1) v = (L a (lc v)*F a (lc v)+L a (rc v)*F a (rc v))/(L a (lc v)+L a (rc v)) := by
      rw [F,← da,← la,← FL l,← FL r]; ring_nf
    rw [gp,ite_eq_left s,fa]
    generalize L a (lc v) = p at *
    generalize L a (rc v) = q at *
    have pq : p+q ≠ 0 := by linarith
    have t1 : q/(p+q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have t2 : p/(p+q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hu' : u = lc v ∨ u = rc v := by
      rcases mem_kids.1 hu with ⟨-,e⟩ | ⟨c,-⟩
      · exact e
      · exact (c s).elim
    rcases hu' with rfl | rfl
    · rw [show F a (lc v)-(p*F a (lc v)+q*F a (rc v))/(p+q) = q/(p+q)*(F a (lc v)-F a (rc v)) by
        field_simp; ring,abs_mul,abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
      exact mul_le_of_le_one_left (abs_nonneg _) t1
    · rw [show F a (rc v)-(p*F a (lc v)+q*F a (rc v))/(p+q) = -(p/(p+q)*(F a (lc v)-F a (rc v))) by
        field_simp; ring,abs_neg,abs_mul,abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
      exact mul_le_of_le_one_left (abs_nonneg _) t2
  · rw [kids_ns s] at la da
    have hu' : u = (P v.1,P v.2) := by
      rcases mem_kids.1 hu with ⟨c,-⟩ | ⟨-,e⟩
      · exact (s c).elim
      · exact e
    rw [hu',F,F,la,da,sub_self,abs_zero]
    exact gp_nonneg v a

/-- Section 1.2: a fixed split. -/
lemma gp_fixed (hv : v ∈ row j) (a : ℕ) : gp v a ≤ √(A (j+1))*√(gb2 a) := by
  have p := A_pos (j+1)
  have one := le_gb2 (j := j) (n := j+1) (a := a) (by omega) (by omega)
  have two := Finset.single_le_sum (f := fun u => wq (j+1) j u*gp u a^2)
    (fun u hu => mul_nonneg (wq_nonneg _ u hu) (sq_nonneg _)) hv
  have three : 1/A (j+1) ≤ wq (j+1) j v :=
    div_le_div_of_nonneg_right (L_pos (row_pc hv) _) (by linarith)
  rw [← Real.sqrt_mul (by linarith)]
  refine Real.le_sqrt_of_sq_le ?_
  have := (mul_le_mul_of_nonneg_right three (sq_nonneg (gp v a))).trans (two.trans one)
  rwa [one_div,inv_mul_le_iff₀ (by linarith)] at this

lemma root_gap (a : ℕ) : |M (a+1)-M a| ≤ √(gb2 a) := by
  rw [abs_sub_comm]
  refine (kid_step root_pc root_kid a).trans (Real.le_sqrt_of_sq_le ?_)
  have := le_gb2 (j := 0) (n := a+1) (a := a) (by omega) (by omega)
  refine le_trans (le_of_eq ?_) this
  have p := A_pos (a+1)
  have : row 0 = {root} := rfl
  rw [En,this,Finset.sum_singleton,wq,Nat.sub_zero]
  change _ = A (a+1)/A (a+1)*_
  rw [div_self (by linarith),one_mul]

lemma gb_summable (hD : DD) : Summable gb2 := by
  refine hD.of_nonneg_of_le gb2_nonneg fun a => ?_
  have : 1 ≤ wt a := Real.one_le_rpow (by linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]) (by norm_num)
  have := gb2_nonneg a
  nlinarith

/-- Σγ̄_a < ∞. -/
lemma sqrt_summable (hD : DD) : Summable fun a => √(gb2 a) := by
  have z : Summable fun a : ℕ => (wt a)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (show (1:ℝ) < 3/2 by norm_num))
    refine this.congr fun a => ?_
    unfold wt; push_cast; rw [add_comm (a:ℝ)]
  refine (hD.add z).of_nonneg_of_le (fun a => Real.sqrt_nonneg _) fun a => ?_
  have p := wt_pos a
  have s := Real.sq_sqrt (gb2_nonneg a)
  have : √(gb2 a) ≤ wt a*√(gb2 a)^2+(wt a)⁻¹ := by
    have q : wt a*(wt a)⁻¹ = 1 := mul_inv_cancel₀ p.ne'
    have r : 0 < (wt a)⁻¹ := inv_pos.2 p
    have : 0 ≤ wt a*(√(gb2 a)-(wt a)⁻¹)^2 := by positivity
    have e : wt a*(√(gb2 a)-(wt a)⁻¹)^2 = wt a*√(gb2 a)^2-2*√(gb2 a)*(wt a*(wt a)⁻¹)+
      (wt a*(wt a)⁻¹)*(wt a)⁻¹ := by ring
    rw [e,q] at this
    have := Real.sqrt_nonneg (gb2 a)
    linarith
  rwa [s] at this

/-- Step 3: under the law of the final height there is no drift. -/
theorem Dl_dd (hD : DD) : Tendsto Dl atTop (𝓝 0) := by
  have T := (Real.continuous_sqrt.tendsto _).comp (tendsto_sum_nat_add gb2)
  rw [Real.sqrt_zero] at T
  refine squeeze_zero Dl_nonneg (fun h => ?_) T
  refine ciSup_le fun j => ?_
  have hs := (summable_nat_add_iff h).2 (gb_summable hD)
  have wn := wq_nonneg (j := j) (j+h)
  have e : ev h j = ∑ v ∈ row j, wq (j+h) j v*√((F h v-M (j+h))^2) := by
    rw [ev,Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.sqrt_sq_eq_abs,wq,Nat.add_sub_cancel_left]; ring
  rw [e]
  refine (mean_sqrt wn (wq_sum (by omega)) fun _ _ => sq_nonneg _).trans (Real.sqrt_le_sqrt ?_)
  have zero : ∀ v a, dr v a a = 0 ∨ ¬ Pc v := fun v a => by
    by_cases hv : Pc v
    · left
      have := (one_step hv a a).1
      rw [sub_self,abs_zero,zero_mul] at this
      exact abs_nonpos_iff.1 this
    · exact Or.inr hv
  have V := pth_var (w := j) (n := j+h) (z := fun i u c => F (j+h-i-1) c-F (j+h-i) u)
    (g := fun i u => gp u (j+h-i-1)^2/4) (by omega) (fun i hi u hu => by
      have := (one_step (row_pc hu) (j+h-i-1) (j+h-i-1)).2.1
      rw [(zero u _).resolve_right fun c => c (row_pc hu),show j+h-i-1+1 = j+h-i by omega] at this
      simpa only [sub_zero] using this) fun i hi u hu => by
      have := (one_step (row_pc hu) (j+h-i-1) (j+h-i-1)).2.2
      rw [(zero u _).resolve_right fun c => c (row_pc hu),show j+h-i-1+1 = j+h-i by omega] at this
      simpa only [sub_zero] using this
  have id : ∀ W ∈ row j, pth (fun i u c => F (j+h-i-1) c-F (j+h-i) u) j W = F h W-M (j+h) := by
    intro W hW
    have := pth_tel (fun i v => F (j+h-i) v) hW
    rw [Nat.add_sub_cancel_left,Nat.sub_zero] at this
    rw [M,← this]
    congr 1
  have V' : ∑ v ∈ row j, wq (j+h) j v*(F h v-M (j+h))^2 ≤ _ :=
    (Finset.sum_congr rfl fun v hv => by dsimp only; rw [id v hv]).le.trans V
  refine V'.trans ?_
  have : ∀ i ∈ Finset.range j, En (j+h) i (fun u => gp u (j+h-i-1)^2/4) ≤ gb2 (j-1-i+h) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have a := le_gb2 (j := i) (n := j+h) (a := j-1-i+h) (by omega) (by omega)
    rw [show j+h-i-1 = j-1-i+h by omega]
    refine le_trans (En_mono fun v _ => ?_) a
    linarith [sq_nonneg (gp v (j-1-i+h))]
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_range_reflect fun i => gb2 (i+h)]
  exact hs.sum_le_tsum _ fun _ _ => gb2_nonneg _

/-- A crossing value is met for a long time, if the steps tend to 0. -/
lemma cross_long {f : ℕ → ℝ} (hf : Tendsto (fun a => f (a+1)-f a) atTop (𝓝 0)) {z : ℝ}
    (h1 : ∃ᶠ n in atTop, f n < z) (h2 : ∃ᶠ n in atTop, z < f n) (T : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, ∀ t ≤ T, |f (j+t)-z| ≤ δ := by
  have q : 0 < δ/(T+1) := by positivity
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.1 hf (δ/(T+1)) q
  obtain ⟨p,p1,p2⟩ := frequently_atTop.1 h1 J
  obtain ⟨r,r1,r2⟩ := frequently_atTop.1 h2 p
  classical
  have ex : ∃ r, p ≤ r ∧ z < f r := ⟨r,r1,r2⟩
  have g := Nat.find_spec ex
  have l := fun i (hi : i < Nat.find ex) => Nat.find_min ex hi
  generalize Nat.find ex = s at g l
  have s1 : p < s := lt_of_le_of_ne g.1 fun e => by rw [← e] at g; linarith [g.2]
  have s2 : f (s-1) ≤ z := not_lt.1 fun c => l (s-1) (by omega) ⟨by omega,c⟩
  have b := hJ (s-1) (by omega)
  rw [Real.dist_eq,sub_zero,show s-1+1 = s by omega] at b
  refine ⟨s,fun t ht => ?_⟩
  have key : ∀ t, |f (s+t)-z| ≤ (t+1)*(δ/(T+1)) := fun t => by
    induction t with
    | zero =>
      rw [Nat.add_zero,abs_of_pos (by linarith [g.2])]
      have := (abs_lt.1 b).2
      push_cast; linarith
    | succ t ih =>
      have c := hJ (s+t) (by omega)
      rw [Real.dist_eq,sub_zero] at c
      have := abs_add_le (f (s+t+1)-f (s+t)) (f (s+t)-z)
      rw [sub_add_sub_cancel] at this
      rw [← Nat.add_assoc]; push_cast; linarith
  refine (key t).trans ?_
  rw [mul_div_assoc',div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ ht) hδ.le

/-- Signs fix the type, up to a finite height. -/
theorem sign_fix_to {H T : ℕ} {σ : ℝ} (hv : Pc v) (hw : Pc W) (e : seg v.1 v.2 = seg W.1 W.2)
    (c : ∀ i < H-1, Col v.1 i = Col W.1 i) (s1 : ∀ h, H ≤ h → h ≤ T → 0 < σ*F h v)
    (s2 : ∀ h, H ≤ h → h ≤ T → 0 < σ*F h W) : F T v = F T W := by
  have co : ∀ h < T, Col v.1 h = Col W.1 h := by
    intro h
    induction h using Nat.strong_induction_on with
    | _ h ih =>
      intro hT
      by_cases l : h < H-1
      · exact c h l
      by_contra ne
      have o := opposite hv hw e (fun i hi => ih i hi (by omega)) ne
      have a := s1 (h+1) (by omega) (by omega)
      have b := s2 (h+1) (by omega) (by omega)
      have p := L_pos hv (h+1)
      have q := L_pos hw (h+1)
      rw [F,mul_div_assoc',lt_div_iff₀ (by linarith),zero_mul] at a b
      rw [o] at a
      linarith
  have l : v.2-v.1 = W.2-W.1 := by simpa only [length_seg] using congrArg List.length e
  have v2 : v.2 = v.1+(v.2-v.1) := by have := hv.lt; omega
  have w2 : W.2 = W.1+(v.2-v.1) := by have := hw.lt; omega
  have e' : seg v.1 (v.1+(v.2-v.1)) = seg W.1 (W.1+(v.2-v.1)) := by rw [← v2,← w2]; exact e
  obtain ⟨m,m1,m2,g⟩ := images e' T co
  rw [← v2] at m1; rw [← w2] at m2
  unfold F D L
  rw [m1,m2,dd_seg (by omega),dd_seg (by omega),g]
  push_cast; ring_nf

/-- One vertex in every row follows the root, at one rate. -/
lemma follower (hD : DD) : ∃ d : ℕ → ℕ, ∀ j, ∃ v ∈ row j, ∀ l, ∀ h ≥ d l, |F h v-M (h+j)| ≤ (1/2)^l := by
  classical
  have ex : ∀ l : ℕ, ∃ D, tht gb2 D ≤ (1/2)^l*((1/2)^(l+2)) := fun l =>
    ((tht_lim gb2).eventually_le_const (by positivity)).exists
  choose d hd using ex
  refine ⟨d,fun j => ?_⟩
  by_contra no
  push Not at no
  -- every vertex fails at some l
  have fail : ∀ v, ∃ l, v ∈ row j → ∃ h ≥ d l, (1/2:ℝ)^l < |F h v-M (h+j)| := fun v => by
    by_cases hv : v ∈ row j
    · obtain ⟨l,h⟩ := no v hv
      exact ⟨l,fun _ => h⟩
    · exact ⟨0,fun c => (hv c).elim⟩
  choose f hf using fail
  let m := (row j).sup f+1
  let X : ℕ → Set (ℕ × ℕ) := fun l => {v | ∃ h ≥ d l, (1/2:ℝ)^l < |F h v-M (h+j)|}
  have un : ∀ m, Pr j 0 {v | ∃ l < m, v ∈ X l} ≤ ∑ l ∈ Finset.range m, (1/2:ℝ)^(l+2) := fun m => by
    induction m with
    | zero => simp [Pr]
    | succ m ih =>
      have a := Pr_mono (j := j) (X := {v | ∃ l < m+1, v ∈ X l}) (Y := {v | ∃ l < m, v ∈ X l} ∪ X m)
        (fun v _ hv => by
          obtain ⟨l,hl,hv⟩ := hv
          rcases Nat.lt_succ_iff_lt_or_eq.1 hl with g | rfl
          · exact Or.inl ⟨l,g,hv⟩
          · exact Or.inr hv) 0
      have b := Pr_union j 0 {v | ∃ l < m, v ∈ X l} (X m)
      have c := thm_one' hD j (d m) (κ := (1/2)^m) (by positivity)
      have e : ((1/2:ℝ)^m)⁻¹*tht gb2 (d m) ≤ (1/2)^(m+2) := by
        rw [inv_mul_le_iff₀ (by positivity)]; exact hd m
      rw [Finset.sum_range_succ]
      linarith [show Pr j 0 (X m) ≤ _ from c]
  have a := un m
  have b := Pr_mono (j := j) (X := Set.univ) (Y := {v | ∃ l < m, v ∈ X l}) (fun v hv _ =>
    ⟨f v,Nat.lt_succ_of_le (Finset.le_sup hv),hf v hv⟩) 0
  rw [Pr_univ] at b
  have c : ∑ l ∈ Finset.range m, (1/2:ℝ)^(l+2) ≤ 1/2 := by
    have := summable_geometric_two.sum_le_tsum (Finset.range m) fun i _ => by positivity
    rw [tsum_geometric_two] at this
    have e : ∑ l ∈ Finset.range m, (1/2:ℝ)^(l+2) = (∑ l ∈ Finset.range m, (1/2:ℝ)^l)/4 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]; linarith
  linarith

/-- Step 2: M_h converges. -/
theorem M_conv (hD : DD) : ∃ m, |m| ≤ 1 ∧ Tendsto M atTop (𝓝 m) := by
  have st : Tendsto (fun a => M (a+1)-M a) atTop (𝓝 0) :=
    squeeze_zero_norm root_gap (sqrt_summable hD).tendsto_atTop_zero
  suffices ∃ m, Tendsto M atTop (𝓝 m) by
    obtain ⟨m,hm⟩ := this
    exact ⟨m,le_of_tendsto' hm.abs M_abs,hm⟩
  refine tendsto_of_no_upcrossings dense_univ (fun a _ b _ ab c => ?_)
    (isBoundedUnder_of ⟨1,fun n => (abs_le.1 (M_abs n)).2⟩)
    (isBoundedUnder_of ⟨-1,fun n => (abs_le.1 (M_abs n)).1⟩)
  obtain ⟨c1,c2⟩ := c
  -- an interval of one sign
  obtain ⟨p,r,σ,pr,ap,rb,hσ⟩ : ∃ p r σ : ℝ, p < r ∧ a ≤ p ∧ r ≤ b ∧ ∃ κ > 0, ∀ z, p ≤ z → z ≤ r →
      ∀ x, |x-z| ≤ κ → 0 < σ*x := by
    rcases le_or_gt b 0 with h | h
    · exact ⟨a,(a+b)/2,-1,by linarith,le_rfl,by linarith,(b-a)/4,by linarith,fun z _ h2 x hx => by
        have := (abs_le.1 hx).2; linarith⟩
    · refine ⟨max a (b/2),b,1,max_lt ab (by linarith),le_max_left _ _,le_rfl,b/4,by linarith,
        fun z h1 _ x hx => ?_⟩
      have := (abs_le.1 hx).1
      have := (le_max_right a (b/2)).trans h1
      linarith
  obtain ⟨κ,k0,hσ⟩ := hσ
  obtain ⟨d,hd⟩ := follower hD
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (show 0 < κ/2 by linarith) (show (1/2:ℝ) < 1 by norm_num)
  set H := d l with hH
  let β := List Bool × (Fin (H-1) → Bool)
  let Z : Finset β := words ×ˢ Finset.univ
  set R := Z.card with hR
  have R0 : (0:ℝ) < R+1 := by positivity
  set δ := (r-p)/(R+1) with hδ
  have d0 : 0 < δ := div_pos (by linarith) R0
  obtain ⟨l',hl'⟩ := exists_pow_lt_of_lt_one (show 0 < δ/4 by linarith) (show (1/2:ℝ) < 1 by norm_num)
  set T := max H (d l') with hT
  let z : ℕ → ℝ := fun i => p+i*δ
  have zz : ∀ i, 1 ≤ i → i ≤ R+1 → p < z i ∧ z i ≤ r := fun i h1 h2 => by
    have a1 : (1:ℝ) ≤ i := by exact_mod_cast h1
    have a2 : (i:ℝ) ≤ R+1 := by exact_mod_cast h2
    have e : (R+1)*δ = r-p := by rw [hδ]; field_simp
    constructor
    · change p < p+i*δ; nlinarith
    · change p+i*δ ≤ r; nlinarith
  have pick : ∀ i, ∃ v, i ∈ Finset.Icc 1 R.succ → i ≠ R+1 ∨ True → Pc v ∧
      (∀ h, H ≤ h → h ≤ T → 0 < σ*F h v) ∧ |F T v-z i| < δ/2 := fun i => by
    by_cases hi : i ∈ Finset.Icc 1 R.succ
    · obtain ⟨i1,i2⟩ := Finset.mem_Icc.1 hi
      obtain ⟨x1,x2⟩ := zz i i1 i2
      have f1 : ∃ᶠ n in atTop, M n < z i := c1.mono fun n hn => by linarith
      by_cases top : z i < b
      · have f2 : ∃ᶠ n in atTop, z i < M n := c2.mono fun n hn => by linarith
        obtain ⟨j,hj⟩ := cross_long st f1 f2 T (show 0 < min (κ/2) (δ/4) by positivity)
        obtain ⟨v,hv,g⟩ := hd j
        refine ⟨v,fun _ _ => ⟨row_pc hv,fun h h1 h2 => ?_,?_⟩⟩
        · refine hσ (z i) x1.le x2 _ ?_
          have a1 := g l h h1
          have a2 := (hj h h2).trans (min_le_left _ _)
          rw [Nat.add_comm j] at a2
          have := abs_add_le (F h v-M (h+j)) (M (h+j)-z i)
          rw [sub_add_sub_cancel] at this; linarith
        · have a1 := g l' T (le_max_right _ _)
          have a2 := (hj T le_rfl).trans (min_le_right _ _)
          rw [Nat.add_comm j] at a2
          have := abs_add_le (F T v-M (T+j)) (M (T+j)-z i)
          rw [sub_add_sub_cancel] at this; linarith
      · -- z i = b is met as well, from below by a smaller crossing value
        have zb : z i = b := le_antisymm (x2.trans rb) (not_lt.1 top)
        have f2 : ∃ᶠ n in atTop, z i-min (κ/4) (δ/8) < M n := c2.mono fun n hn => by
          have : 0 < min (κ/4) (δ/8) := by positivity
          linarith
        have f1' : ∃ᶠ n in atTop, M n < z i-min (min (κ/4) (δ/8)) (b-a) := c1.mono fun n hn => by
          have := min_le_right (min (κ/4) (δ/8)) (b-a)
          linarith
        have f2' : ∃ᶠ n in atTop, z i-min (min (κ/4) (δ/8)) (b-a) < M n := c2.mono fun n hn => by
          have : 0 < min (min (κ/4) (δ/8)) (b-a) := lt_min (by positivity) (by linarith)
          linarith
        obtain ⟨j,hj⟩ := cross_long st f1' f2' T (show 0 < min (κ/4) (δ/8) by positivity)
        obtain ⟨v,hv,g⟩ := hd j
        have near : ∀ t ≤ T, |M (t+j)-z i| ≤ 2*min (κ/4) (δ/8) := fun t ht => by
          have a1 := hj t ht
          rw [Nat.add_comm j] at a1
          have b1 := min_le_left (min (κ/4) (δ/8)) (b-a)
          have b2 : 0 < min (min (κ/4) (δ/8)) (b-a) := lt_min (by positivity) (by linarith)
          rw [abs_le] at a1 ⊢
          constructor <;> linarith [a1.1,a1.2]
        refine ⟨v,fun _ _ => ⟨row_pc hv,fun h h1 h2 => ?_,?_⟩⟩
        · refine hσ (z i) x1.le x2 _ ?_
          have a1 := g l h h1
          have a2 := near h h2
          have := min_le_left (κ/4) (δ/8)
          have := abs_add_le (F h v-M (h+j)) (M (h+j)-z i)
          rw [sub_add_sub_cancel] at this; linarith
        · have a1 := g l' T (le_max_right _ _)
          have a2 := near T le_rfl
          have := min_le_right (κ/4) (δ/8)
          have := abs_add_le (F T v-M (T+j)) (M (T+j)-z i)
          rw [sub_add_sub_cancel] at this; linarith
    · exact ⟨root,fun c => (hi c).elim⟩
  choose V hV using pick
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.Icc 1 R.succ) (t := Z)
    (f := fun i => ((seg (V i).1 (V i).2,fun t => Col (V i).1 t) : β))
    (by rw [Nat.card_Icc]; omega)
    fun i hi => Finset.mem_product.2 ⟨word_mem (hV i hi (Or.inr trivial)).1,Finset.mem_univ _⟩
  obtain ⟨i1,i2,i3⟩ := hV i hi (Or.inr trivial)
  obtain ⟨j1,j2,j3⟩ := hV j hj (Or.inr trivial)
  have q := sign_fix_to i1 j1 (congrArg Prod.fst e)
    (fun t ht => congrFun (congrArg Prod.snd e) ⟨t,ht⟩) i2 j2
  rw [q] at i3
  have t : |z i-z j| < δ := by
    have := abs_sub (F T (V j)-z j) (F T (V j)-z i)
    rw [show F T (V j)-z j-(F T (V j)-z i) = z i-z j by ring] at this
    linarith
  rw [show z i-z j = ((i:ℝ)-j)*δ by simp only [z]; ring,abs_mul,abs_of_pos d0] at t
  have t' : |(i:ℝ)-j| < 1 := by
    by_contra c
    have := mul_le_mul_of_nonneg_right (not_lt.1 c) d0.le
    linarith
  have : |((i:ℤ)-j)| < 1 := by exact_mod_cast t'
  rw [abs_lt] at this
  omega

/-- Vertices that follow the root have a type in `Good`. -/
lemma good_of (H : ℕ) {m : ℝ} (m0 : m ≠ 0) (h1 : ∀ t ≥ H, |M t-m| ≤ |m|/4) {δ : ℝ} (i : ℕ)
    (g : Pr j i {v | ∃ h ≥ H, |m|/4 < |F h v-M (h+j)|} ≤ δ) : 1-δ ≤ Pr j i {v | ty v ∈ Good H m} := by
  have dp : 0 < |m| := abs_pos.2 m0
  have b := Pr_compl j i {v | ∃ h ≥ H, |m|/4 < |F h v-M (h+j)|}
  have c := Pr_mono (j := j) (X := {v | ∃ h ≥ H, |m|/4 < |F h v-M (h+j)|}ᶜ)
    (Y := {v | ty v ∈ Good H m}) (fun v hv nb => by
      refine ⟨v,row_pc hv,rfl,fun h hh => ?_⟩
      have x1 : |F h v-M (h+j)| ≤ |m|/4 := by
        by_contra c; exact nb ⟨h,hh,not_le.1 c⟩
      have x2 := h1 (h+j) (by omega)
      have x3 : |F h v-m| < |m| := by
        have := abs_add_le (F h v-M (h+j)) (M (h+j)-m)
        rw [sub_add_sub_cancel] at this; linarith
      rcases lt_or_gt_of_ne m0 with s | s
      · rw [abs_of_neg s] at x3
        exact mul_pos_of_neg_of_neg s (by linarith [(abs_lt.1 x3).2])
      · rw [abs_of_pos s] at x3
        exact mul_pos s (by linarith [(abs_lt.1 x3).1])) i
  linarith

lemma pick_height {m : ℝ} (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) (g : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H, (∀ t ≥ H, |M t-m| ≤ |m|/4) ∧ (|m|/4)⁻¹*tht g H ≤ δ := by
  have dp : 0 < |m| := abs_pos.2 m0
  obtain ⟨H1,h1⟩ := Metric.tendsto_atTop.1 hm (|m|/4) (by linarith)
  have := (tht_lim g).const_mul (|m|/4)⁻¹
  rw [mul_zero] at this
  obtain ⟨H2,h2⟩ := eventually_atTop.1 (this.eventually_le_const hδ)
  exact ⟨max H1 H2,fun t ht => (h1 t ((le_max_left _ _).trans ht)).le,h2 _ (le_max_right _ _)⟩

/-- Step 4: finitely many types carry most letters of every row. -/
theorem types_dd (hD : DD) {m : ℝ} (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) : FO := fun ε hε => by
  obtain ⟨H,h1,h2⟩ := pick_height hm m0 gb2 hε
  have dp : 0 < |m|/4 := by have := abs_pos.2 m0; linarith
  exact ⟨_,good_finite H m,fun j => good_of H m0 h1 0 ((thm_one' hD j H dp).trans h2)⟩

/-- Every limit law of the column of a uniform cut 1 ≤ x ≤ X is carried by a countable set. -/
def Atomic : Prop := ∀ (X : ℕ → ℕ) (μ : Measure (ℕ → Bool)), IsProbabilityMeasure μ →
  Tendsto X atTop atTop → (∀ f : (ℕ → Bool) → ℝ, Continuous f →
    Tendsto (fun i => (∑ x ∈ Finset.Icc 1 (X i), f (Col x))/X i) atTop (𝓝 (∫ z, f z ∂μ))) →
  ∃ S : Set (ℕ → Bool), S.Countable ∧ μ Sᶜ = 0

open Classical in
/-- **Theorem 2.** -/
theorem thm_two (hD : DD) : ∃ m, Tendsto M atTop (𝓝 m) ∧
    Tendsto (fun x : ℕ => ((seg 0 x).count true:ℝ)/x) atTop (𝓝 ((1+m)/2)) ∧
    (m ≠ 0 → (∀ ε : ℝ, 0 < ε → ∃ S : Set (ℕ → Bool), S.Finite ∧
      ∀ᶠ X : ℕ in atTop, (((Finset.Icc 1 X).filter fun x => Col x ∉ S).card:ℝ) ≤ ε*X) ∧ Atomic) := by
  obtain ⟨m,-,hm⟩ := M_conv hD
  refine ⟨m,hm,(mean_iff m).1 (mean_of (Dl_dd hD) hm),fun m0 => ?_⟩
  have co := fun ε (hε : 0 < ε) => columns_zero (types_dd hD hm m0) hε
  refine ⟨co,fun X μ pm hX hf => ?_⟩
  choose! S hS g using co
  have sh : ∀ i : ℕ, 1-1/((i:ℝ)+1) ≤ μ.real (S (1/((i:ℝ)+1))) := fun i => by
    have p : (0:ℝ) < 1/((i:ℝ)+1) := by positivity
    refine limit_share hX hf (hS _ p) ((g _ p).mono fun X hX => ?_)
    have a : ((hit (S (1/((i:ℝ)+1))) X:ℕ):ℝ)+hit (S (1/((i:ℝ)+1)))ᶜ X = X := by exact_mod_cast hit_compl _ X
    have e : (hit (S (1/((i:ℝ)+1)))ᶜ X:ℝ) ≤ 1/((i:ℝ)+1)*X := by unfold hit; convert hX using 3; ext x; simp
    linarith
  refine ⟨⋃ i : ℕ, S (1/((i:ℝ)+1)),Set.countable_iUnion fun i => (hS _ (by positivity)).countable,?_⟩
  have z : ∀ i : ℕ, μ.real (⋃ i : ℕ, S (1/((i:ℝ)+1)))ᶜ ≤ 1/((i:ℝ)+1) := fun i => by
    have a := measureReal_add_measureReal_compl (μ := μ) (hS (1/((i:ℝ)+1)) (by positivity)).measurableSet
    rw [probReal_univ] at a
    have b : μ.real (⋃ i : ℕ, S (1/((i:ℝ)+1)))ᶜ ≤ μ.real (S (1/((i:ℝ)+1)))ᶜ :=
      measureReal_mono (Set.compl_subset_compl.2 (Set.subset_iUnion (fun i : ℕ => S (1/((i:ℝ)+1))) i))
    linarith [sh i]
  have := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat z
  have := le_antisymm this measureReal_nonneg
  exact (measureReal_eq_zero_iff).1 this

end Kol.Tr
