import RmPart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! structure/rate-and-morphicity, Lemma 5: the one-sided maximal inequality Σ(f*)² ≤ 4Σf². -/
namespace Kol.Rm
open Finset Filter Topology
variable {f : ℕ → ℝ} {c t : ℝ}

/-- The set where f* is above t is a union of intervals on which the mean of f is above t. -/
lemma weak (hb : ∀ i, f i ≤ c) (z : f 0 = 0) (ht : 0 < t) (n : ℕ) :
    0 ≤ ∑ h ∈ range n, if t < st f h then f h-t else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | m
  · simp
  by_cases c1 : t < st f m
  · obtain ⟨s0,hs0⟩ := exists_lt_of_lt_ciSup c1
    rw [lt_div_iff₀ (by positivity)] at hs0
    classical
    have ex : ∃ s : ℕ, t*s < ∑ i ∈ range s, f (m-i) := ⟨s0+1,by push_cast; exact hs0⟩
    set s := Nat.find ex with hs
    have p : t*s < ∑ i ∈ range s, f (m-i) := Nat.find_spec ex
    have mi : ∀ r < s, ∑ i ∈ range r, f (m-i) ≤ t*r := fun r hr => not_lt.1 (Nat.find_min ex hr)
    have s1 : s ≠ 0 := fun e => by rw [e] at p; simp at p
    have s2 : s ≤ m+1 := by
      by_contra! g
      obtain ⟨r,hr⟩ : ∃ r, s = r+1 := ⟨s-1,by omega⟩
      have a := mi r (by omega)
      rw [hr,sum_range_succ,show m-r = 0 by omega,z] at p
      push_cast at p; linarith
    have all : ∀ h ∈ Ico (m+1-s) (m+1), t < st f h := fun h hh => by
      obtain ⟨h1,h2⟩ := mem_Ico.1 hh
      have a := mi (m-h) (by omega)
      have e : s = (m-h)+(s-(m-h)) := by omega
      have e' : (s:ℝ) = (m-h:ℕ)+((s-(m-h):ℕ):ℝ) := by exact_mod_cast e
      have b : ∑ i ∈ range (s-(m-h)), f (m-(m-h+i)) = ∑ i ∈ range (s-(m-h)), f (h-i) :=
        sum_congr rfl fun i _ => by rw [show m-(m-h+i) = h-i by omega]
      rw [e',e,sum_range_add,b,← e] at p
      have q := sum_le_st hb h (s-(m-h))
      have pos : (0:ℝ) < ((s-(m-h):ℕ):ℝ) := by exact_mod_cast (by omega : 0 < s-(m-h))
      by_contra! g
      have := mul_le_mul_of_nonneg_left g pos.le
      linarith
    have e1 : ∑ h ∈ Ico (m+1-s) (m+1), f h = ∑ i ∈ range s, f (m-i) := by
      rw [sum_Ico_eq_sum_range,show m+1-(m+1-s) = s by omega,← sum_range_reflect]
      exact sum_congr rfl fun i hi => by
        rw [show m+1-s+(s-1-i) = m-i by have := mem_range.1 hi; omega]
    rw [range_eq_Ico,← sum_Ico_consecutive _ (Nat.zero_le _) (show m+1-s ≤ m+1 by omega),← range_eq_Ico,
      sum_congr rfl fun h hh => ite_eq_left (all h hh),sum_sub_distrib,e1,sum_const,Nat.card_Ico,
      show m+1-(m+1-s) = s by omega,nsmul_eq_mul]
    have := ih (m+1-s) (by omega)
    linarith
  · rw [sum_range_succ,ite_eq_right c1,add_zero]; exact ih m (by omega)

lemma weak' (hb : ∀ i, f i ≤ c) (z : f 0 = 0) (ht : 0 < t) (n : ℕ) :
    0 ≤ ∑ h ∈ range n, if t ≤ st f h then f h-t else 0 := by
  have ev : ∀ᶠ r in 𝓝[<] t, ∀ h ∈ range n, (r < st f h ↔ t ≤ st f h) := by
    refine (eventually_all_finset _).2 fun h _ => ?_
    by_cases g : t ≤ st f h
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨fun _ => g,fun _ => lt_of_lt_of_le hr g⟩
    · filter_upwards [(lt_mem_nhds (not_le.1 g)).filter_mono nhdsWithin_le_nhds] with r hr
      exact ⟨fun h => absurd h hr.not_gt,fun h => absurd h g⟩
  have ev2 : ∀ᶠ r in 𝓝[<] t, 0 < r := (lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds
  have T : Tendsto (fun r => ∑ h ∈ range n, if t ≤ st f h then f h-r else 0) (𝓝[<] t)
      (𝓝 (∑ h ∈ range n, if t ≤ st f h then f h-t else 0)) := by
    refine tendsto_finsetSum _ fun h _ => ?_
    split_ifs
    · exact (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds
  refine ge_of_tendsto T ?_
  filter_upwards [ev,ev2] with r hr h2
  refine (weak hb z h2 n).trans_eq (sum_congr rfl fun h hh => ?_)
  by_cases g : t ≤ st f h
  · rw [ite_eq_left g,ite_eq_left ((hr h hh).2 g)]
  · rw [ite_eq_right g,ite_eq_right fun e => g ((hr h hh).1 e)]

/-- Integrated over t. -/
lemma integrated (h0 : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ c) (z : f 0 = 0) (n : ℕ) :
    ∑ h ∈ range n, st f h^2 ≤ 2*∑ h ∈ range n, f h*st f h := by
  have c0 : 0 ≤ c := (h0 0).trans (hb 0)
  have one (h : ℕ) : ∫ x in (0:ℝ)..c, Set.indicator {x | x ≤ st f h} (fun x => f h-x) x =
      f h*st f h-st f h^2/2 := by
    rw [intervalIntegral.integral_indicator ⟨st_nonneg h0 h,st_le hb h⟩,
      intervalIntegral.integral_sub (f := fun _ => f h) (g := fun x => x) intervalIntegrable_const
        (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id,smul_eq_mul]
    ring
  have int (h : ℕ) : IntervalIntegrable (Set.indicator {x | x ≤ st f h} (fun x => f h-x))
      MeasureTheory.volume 0 c := by
    have := ((continuous_const.sub continuous_id : Continuous fun x : ℝ => f h-x).intervalIntegrable
      (μ := MeasureTheory.volume) 0 c)
    exact ⟨this.1.indicator measurableSet_Iic,this.2.indicator measurableSet_Iic⟩
  have nn : 0 ≤ ∫ x in (0:ℝ)..c, ∑ h ∈ range n, Set.indicator {x | x ≤ st f h} (fun x => f h-x) x := by
    refine intervalIntegral.integral_nonneg c0 fun x hx => ?_
    simp only [Set.indicator_apply,Set.mem_ofPred_eq]
    rcases hx.1.eq_or_lt with e | p
    · refine sum_nonneg fun h _ => ?_
      split_ifs
      · rw [← e,sub_zero]; exact h0 h
      · exact le_rfl
    · exact weak' hb z p n
  rw [intervalIntegral.integral_finsetSum fun h _ => int h] at nn
  simp only [one,sum_sub_distrib,← sum_div] at nn
  linarith

/-- **Lemma 5**, for the values below n. -/
theorem five_fin (h0 : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ c) (z : f 0 = 0) (n : ℕ) :
    ∑ h ∈ range n, st f h^2 ≤ 4*∑ h ∈ range n, f h^2 := by
  have a := integrated h0 hb z n
  have b := sum_mul_sq_le_sq_mul_sq (range n) f (st f)
  set X := ∑ h ∈ range n, st f h^2
  set Y := ∑ h ∈ range n, f h^2
  set Z := ∑ h ∈ range n, f h*st f h
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have Y0 : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  by_contra! g
  have p : 0 < X := by linarith
  have := mul_self_le_mul_self X0 a
  nlinarith

end Kol.Rm
