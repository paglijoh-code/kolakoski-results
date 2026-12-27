import FLMain
import EndsFinal

/-! free-levels, Theorem A(c): the bound 0.40001, from the depth-26 density search.

`LiveCheck` is the finite search behind Theorem C of density-bound. It is a hypothesis here. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology ProbabilityTheory
variable {η : Law}

theorem search_freq (s : DB.Finite.LiveCheck) (g : Gd η) : |freq η-1/2| ≤ 1/20000 := by
  have := MX.prob g.1
  obtain ⟨x,x1,x2⟩ := (typ_ae g).exists
  have a : Tendsto (fun n : ℕ => |((TT.wd x 0 n).count true : ℝ)/n-1/2|) atTop (𝓝 |freq η-1/2|) :=
    (x2.sub_const _).abs
  have b : Tendsto (fun n : ℕ => (1:ℝ)/20000+1385/n) atTop (𝓝 (1/20000+0)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_add _
  rw [add_zero] at b
  refine le_of_tendsto_of_tendsto a b ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have w : DB.Smooth (TT.wd x 0 n) := DZ.mem_Lg_Xs.1 (OM.wd_mem_Lg x1 0 n)
  have ne : TT.wd x 0 n ≠ [] := fun e => by
    have := length_wd x 0 n; rw [e] at this; simp at this; omega
  have k := DB.Finite.share_of_search s w ne
  rwa [length_wd] at k

/-- **Theorem A(c)**, under the search hypothesis. -/
theorem theorem_c (s : DB.Finite.LiveCheck) (hn : ¬ Ergodic (zsh 1) nu) : bal ≤ 4000027/10000000 := by
  refine (six hn (e := 149995/100000) (by norm_num) (kp_good.mono fun ω g => ?_)).trans
    (by norm_num)
  have := (abs_le.1 (search_freq s g)).1
  unfold mb; linarith

#print axioms theorem_c
end Kol.FL
