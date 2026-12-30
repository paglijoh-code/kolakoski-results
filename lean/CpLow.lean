import CpSum
import DkReturn
import DkOften

/-! two-copies, Section 4: Lemma L in the mean, and Corollary 3. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl)
open Kol.DB (Smooth)

lemma smooth_wd {x : ℤ → Bool} (h : x ∈ Xs) (a : ℤ) (n : ℕ) : Smooth (wd x a n) :=
  DZ.mem_Lg_Xs.1 ⟨x,h,a,by rw [length_wd]⟩

local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

lemma measurable_gapw (n : ℕ) : Measurable (gapw n) := by
  refine measurable_to_countable' fun w => ?_
  have : gapw n ⁻¹' {w} = {x | nx n x = w.length} ∩ {x | wd x 0 w.length = w} := by
    ext x
    constructor
    · intro h
      have h : wd x 0 (nx n x) = w := h
      have l : nx n x = w.length := by rw [← h,length_wd]
      exact ⟨l,by rw [← l] at *; exact h⟩
    · rintro ⟨h,e⟩
      change wd x 0 (nx n x) = w
      rw [show nx n x = w.length from h]; exact e
  rw [this]
  exact ((measurable_tm (cl_pw n) 1) (measurableSet_singleton _)).inter
    (isClopen_wd 0 _ (· = w)).isOpen.measurableSet

lemma meas_gap (n : ℕ) (p : List Bool → Prop) : MeasurableSet {x | p (gapw n x)} :=
  measurable_gapw n (show MeasurableSet {w | p w} from trivial)

/-- The word between the copies has odd length, or its letter sum is not divisible by 2^(K+1). -/
def Good (K : ℕ) (V : List Bool) : Prop := V.length.bodd = true ∨ ¬ 2^(K+1) ∣ valsum V

/-- The lengths m_{f,g} of Lemma L. -/
noncomputable def mfg (n f g : ℕ) : ℕ := ⌊(n:ℝ)/256*(5/4)^f*2.218^g⌋₊

lemma om_nonneg (n : ℕ) : 0 ≤ om n := by
  have := int_ra (cl_pw n)
  have q : 0 ≤ ∫ x, ra (pw n) x ∂nu := integral_nonneg fun x => ra_nonneg _ _
  change 0 ≤ oo pI (pw n)
  linarith

/-- **Lemma L.** -/
theorem lemma_l (K n : ℕ) (hn : 40 ≤ n) : nu.real {x | Good K (gapw n x)}/100 ≤
    ∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f), (6/5)^f*(4.5/2.218)^g*om (mfg n f g) := by
  have := MX.prob nu_mem
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let w (f g : ℕ) : ℝ := (4/5)^f*(2/2.218)^g
  let T (f g : ℕ) (x : ℤ → Bool) : ℝ := Wj (mfg n f g) (f+2*g+1) (wd x 0 n) (gapw n x)
  have iT f g : Integrable (fun x => w f g*T f g x) nu := (wj_int _ _ n).const_mul _
  have iS : Integrable (fun x => ∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f), w f g*T f g x) nu :=
    integrable_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => iT f g
  have i0 := wj_int (mfg n 0 0) 0 n
  have pt : ∀ᵐ x ∂nu, {x | Good K (gapw n x)}.indicator (fun _ => (5/54-1/256:ℝ)*n) x ≤
      Wj (mfg n 0 0) 0 (wd x 0 n) (gapw n x)+
        ∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f), w f g*T f g x := by
    filter_upwards [ae_Xs nu_mem] with x h
    by_cases G : x ∈ {x | Good K (gapw n x)}
    · rw [Set.indicator_of_mem G]
      have := row_l (m := mfg n) (κ := n/256) (smooth_wd h 0 n) (by rwa [length_wd]) G
        fun f g => Nat.floor_le (by positivity)
      rw [length_wd] at this
      refine le_trans (le_of_eq (by ring)) this
    · rw [Set.indicator_of_notMem G]
      exact add_nonneg (wj_nonneg _ _ _ _) (Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ =>
        mul_nonneg (by positivity) (wj_nonneg _ _ _ _))
  have m := meas_gap n (Good K)
  have I := integral_mono_ae ((integrable_const _).indicator m) (i0.add iS) pt
  have e : ∫ x, (Wj (mfg n 0 0) 0 (wd x 0 n) (gapw n x)+
      ∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f), w f g*T f g x) ∂nu = _ := integral_add i0 iS
  have I := I.trans_eq e
  rw [integral_indicator_const _ m,smul_eq_mul,integral_finsetSum _ fun f _ =>
    integrable_finsetSum _ fun g _ => iT f g] at I
  have b0 := lemma_j (mfg n 0 0) 0 n
  have b1 : ∑ f ∈ Finset.range (K+1), ∫ x, ∑ g ∈ Finset.range (K+1-f), w f g*T f g x ∂nu ≤
      3*n*∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f),
        (6/5)^f*(4.5/2.218)^g*om (mfg n f g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [integral_finsetSum _ fun g _ => iT f g,Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (lemma_j (mfg n f g) (f+2*g+1) n) (by positivity)).trans (le_of_eq ?_)
    have x : (6/5:ℝ)^f = (4/5)^f*(3/2)^f := by rw [← mul_pow]; norm_num
    have y : (4.5/2.218:ℝ)^g = (2/2.218)^g*((3/2)^2)^g := by rw [← mul_pow]; norm_num
    rw [x,y,pow_succ,pow_add,pow_mul]; ring
  have b2 : om (mfg n 0 0) ≤ ∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f),
      (6/5)^f*(4.5/2.218)^g*om (mfg n f g) := by
    have p f g : 0 ≤ (6/5:ℝ)^f*(4.5/2.218)^g*om (mfg n f g) := mul_nonneg (by positivity) (om_nonneg _)
    refine le_trans ?_ (Finset.single_le_sum (f := fun f => ∑ g ∈ Finset.range (K+1-f),
      (6/5:ℝ)^f*(4.5/2.218)^g*om (mfg n f g)) (fun f _ => Finset.sum_nonneg fun g _ => p f g)
      (Finset.mem_range.2 (Nat.succ_pos K)))
    refine le_trans (le_of_eq (by simp)) (Finset.single_le_sum (f := fun g =>
      (6/5:ℝ)^0*(4.5/2.218)^g*om (mfg n 0 g)) (fun g _ => p 0 g) (Finset.mem_range.2 (Nat.succ_pos K)))
  set Q := ∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f), (6/5:ℝ)^f*(4.5/2.218)^g*om (mfg n f g)
  have r0 : 0 ≤ nu.real {x | Good K (gapw n x)} := measureReal_nonneg
  have key : nu.real {x | Good K (gapw n x)}*((5/54-1/256)*n) ≤ 5*Q*n := by
    rw [pow_zero,mul_one] at b0
    have := mul_le_mul_of_nonneg_left b2 (show (0:ℝ) ≤ 2*n by positivity)
    linarith
  have key : nu.real {x | Good K (gapw n x)}*(5/54-1/256) ≤ 5*Q :=
    le_of_mul_le_mul_right (by linarith) n0
  linarith

lemma mfg_ge (n f g : ℕ) : n/256 ≤ mfg n f g := by
  refine Nat.le_floor ?_
  have a : (1:ℝ) ≤ (5/4)^f := one_le_pow₀ (by norm_num)
  have b : (1:ℝ) ≤ 2.218^g := one_le_pow₀ (by norm_num)
  have c : ((n/256:ℕ):ℝ) ≤ n/256 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n) (n := 256)
  have d : (0:ℝ) ≤ n/256 := by positivity
  calc _ ≤ (n:ℝ)/256 := c
    _ ≤ (n:ℝ)/256*((5/4)^f*2.218^g) := le_mul_of_one_le_right d (one_le_mul_of_one_le_of_one_le a b)
    _ = _ := by ring

lemma tend_div : Tendsto (fun n : ℕ => n/256) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)

/-- **Corollary 3.** -/
theorem corollary_three (k : ℕ) {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ n in atTop, c ≤ nu.real {x | ¬ 2^(k+1) ∣ valsum (gapw n x)}) : 0 < bal := by
  have := MX.prob nu_mem
  set C : ℝ := ∑ f ∈ Finset.range (k+1), ∑ g ∈ Finset.range (k+1-f), (6/5)^f*(4.5/2.218)^g
  have C0 : 0 < C := by
    refine Finset.sum_pos (fun f hf => Finset.sum_pos (fun g _ => by positivity) ?_) ⟨0,by simp⟩
    have := Finset.mem_range.1 hf
    exact ⟨0,Finset.mem_range.2 (by omega)⟩
  refine bal_pos_of (c := c/100/C) (by positivity) ?_
  refine tend_div.frequently ((h.and_eventually (eventually_ge_atTop 40)).mono fun n ⟨a,b⟩ => Or.inl ?_)
  have l := lemma_l k n b
  have m : nu.real {x | ¬ 2^(k+1) ∣ valsum (gapw n x)} ≤ nu.real {x | Good k (gapw n x)} :=
    measureReal_mono fun x (h : ¬ _) => Or.inr h
  rw [div_le_iff₀ C0,mul_comm]
  refine (div_le_div_of_nonneg_right (a.trans m) (by norm_num)).trans (l.trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (om_anti (mfg_ge n f g)) (by positivity)

/-- **Corollary 3, second half**: the length of the gap word in place of its letter sum. -/
theorem corollary_three' (k : ℕ) {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ n in atTop, c ≤ nu.real {x | ¬ 2^(k+1) ∣ (gapw n x).length}) : 0 < bal := by
  have := MX.prob nu_mem
  refine corollary_three k (half_pos hc) (h.mono fun n h => ?_)
  have wc (x : ℤ → Bool) (a : ℤ) (l : ℕ) : wd (cpl x) a l = (wd x a l).map (!·) := by
    simp only [wd,List.map_ofFn]; rfl
  have sc (e : ℤ) (x : ℤ → Bool) : zsh e (cpl x) = cpl (zsh e x) := rfl
  have nc (x : ℤ → Bool) : nx n (cpl x) = nx n x := by
    rw [nx,nx,tm,tm]
    congr 1; funext j
    simp only [sc,pw,wc]
    exact propext ((List.map_injective_iff.2 (fun a b => by cases a <;> cases b <;> simp)).eq_iff)
  have vs (w : List Bool) : valsum (w.map (!·))+valsum w = 3*w.length := by
    induction w with
    | nil => rfl
    | cons z t ih => 
      have a : valsum (z::t) = val z+valsum t := by simp [valsum]
      have b : valsum ((z::t).map (!·)) = val (!z)+valsum (t.map (!·)) := by simp [valsum]
      rw [a,b,List.length_cons]
      cases z <;> simp only [val,Bool.not_true,Bool.not_false] <;> simp <;> omega
  let A := {x | ¬ 2^(k+1) ∣ valsum (gapw n x)}
  have mA : MeasurableSet A := meas_gap n fun w => ¬ 2^(k+1) ∣ valsum w
  have sub : {x | ¬ 2^(k+1) ∣ (gapw n x).length} ⊆ A ∪ cpl ⁻¹' A := by
    intro x hx
    by_contra q
    rw [Set.mem_union,not_or] at q
    have q1 : 2^(k+1) ∣ valsum (gapw n x) := not_not.1 q.1
    have q2 : 2^(k+1) ∣ valsum (gapw n (cpl x)) := not_not.1 q.2
    rw [gapw,nc,wc] at q2
    have := vs (gapw n x) ▸ Nat.dvd_add q2 q1
    exact hx ((Nat.Coprime.pow_left (k+1) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left this)
  have e : nu.real (cpl ⁻¹' A) = nu.real A := by
    conv_rhs => rw [← nu_cpl]
    rw [map_measureReal_apply measurable_cpl mA]
  have := (h.trans (measureReal_mono sub)).trans (measureReal_union_le _ _)
  rw [e] at this
  change c/2 ≤ nu.real A
  linarith

/-- The next copy of the word on [0, n) is not later than the next copy of the window [−n, n]. -/
lemma nx_le_tn (n : ℕ) : ∀ᵐ x ∂nu, nx n x ≤ Dk.tn n x := by
  classical
  filter_upwards [Dk.win_returns,ae_rc (cl_pw n) nu_mem] with x w r
  obtain ⟨a,b⟩ := Dk.ret_spec (w n)
  have e : pw n (zsh (Dk.tn n x) x) = pw n x := by
    simp only [pw,wd]
    congr 1; funext i
    have := i.2
    exact (b (0+(i:ℤ)) (by omega) (by omega)).symm
  have c := Nat.nth_count (p := fun j : ℕ => pw n (zsh j x) = pw n x) e
  have z : pw n (zsh ((0:ℕ):ℤ) x) = pw n x := by congr 1; funext i; simp [zsh]
  have m : 1 ≤ Nat.count (fun j : ℕ => pw n (zsh j x) = pw n x) (Dk.tn n x) := by
    refine le_trans ?_ (Nat.count_monotone _ a)
    rw [Nat.count_succ,Nat.count_zero,ite_eq_left z]
  exact ((tm_mono r).monotone m).trans_eq c
end Kol.Cp
