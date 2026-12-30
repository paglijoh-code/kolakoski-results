import KcFreq
import FLCor

/-!
# measures/history-density, Appendix E: the mean letter of long smooth words

`letters`: for every e > 0.0234 the mean letter of all long smooth words is within e of 3/2.
-/

namespace Kol.Hd
open MeasureTheory Set Filter Topology Kol.TT Kol.TZ
variable {x : ℤ → Bool}

lemma sum_wd (x : ℤ → Bool) (n : ℕ) : (valsum (TT.wd x 0 n):ℝ) =
    n+((Finset.range n).filter fun i : ℕ => TT.wd x i [true].length = [true]).card := by
  induction n with
  | zero => simp [TT.wd,valsum]
  | succ n ih =>
    have w : TT.wd x n [true].length = [x n] := by simp [TT.wd]
    rw [TT.wd_succ,valsum_append,Finset.card_filter,Finset.sum_range_succ,← Finset.card_filter,w,zero_add]
    push_cast
    rw [ih]
    cases x n <;> simp [valsum] <;> ring

/-- **The letter bound for words**: long smooth words have a mean letter near 3/2. -/
theorem letters {e : ℝ} (he : 234/10000 < e) : ∃ m : ℕ, ∀ u : List Bool, DB.Smooth u → m ≤ u.length →
    |(valsum u:ℝ)-3/2*u.length| ≤ e*u.length := by
  by_contra c
  push Not at c
  choose u hu hl hb using fun j : ℕ => c (j+1)
  have p (j : ℕ) : ∃ x ∈ Xs, TT.wd x 0 (u j).length = u j := by
    obtain ⟨x,hx,a,q⟩ := DZ.mem_Lg_Xs.2 (hu j)
    exact ⟨zsh a x,zsh_mem_Xs hx a,by rw [wd_zsh,zero_add]; exact q⟩
  choose x hx hw using p
  obtain ⟨μ,hμ,φ,hφ,t⟩ := Kc.empirical x hx (fun j => (u j).length) (fun j => by have := hl j; omega)
    (tendsto_atTop_mono (fun j => by have := hl j; change j ≤ _; omega) tendsto_id)
  have f : μ.real (Kc.cy [true]) = freq μ := by
    unfold freq
    congr 1
    ext y
    show TT.wd y 0 1 = [true] ↔ y 0 = true
    simp [TT.wd]
  have b := FL.band_all hμ
  have t := ((t [true]).sub_const (1/2)).abs
  rw [f] at t
  have q : |freq μ-1/2| < e := (abs_le.2 ⟨by linarith [b.1],by linarith [b.2]⟩ : _ ≤ (234/10000:ℝ)).trans_lt he
  obtain ⟨j,s⟩ := (t.eventually_lt_const q).exists
  have n := sum_wd (x (φ j)) (u (φ j)).length
  rw [hw] at n
  have L0 : (0:ℝ) < (u (φ j)).length := by have := hl (φ j); exact_mod_cast (by omega : 0 < (u (φ j)).length)
  refine absurd (hb (φ j)) (not_lt.2 ?_)
  rw [n]
  have r := mul_le_mul_of_nonneg_right s.le L0.le
  rw [← abs_of_pos L0,← abs_mul,abs_of_pos L0,sub_mul,div_mul_cancel₀ _ L0.ne'] at r
  convert r using 2
  ring

end Kol.Hd
