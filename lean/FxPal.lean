import FxTrans

/-!
# structure/fixed-columns, §6: Theorem D (a test on palindromes)
-/

namespace Kol.Fx
open List hiding cons
open Set MeasureTheory Filter Topology
open DZ.Ray (R tl cp Agr Cy fm cons)
open scoped Kol.Ca
open Kol.Ca (eg cy)

/-- **(R 2 rev(R))²**. -/
def pp (V : List Bool) : List Bool := (V++true::V.reverse)++(V++true::V.reverse)

lemma dd_sq {g h : Equiv.Perm R} (hg : g ∈ Au) (hh : h ∈ Au) : dd (g*g) (h*h) ≤ 2*dd g h := by
  have := dd_mul (d := h) hg hg hh
  linarith

/-- If g fixes what a and b both fix, then g is as close to 1 as a and b together. -/
lemma dd_both {a b g : Equiv.Perm R} (h : ∀ u, a u = u → b u = u → g u = u) :
    dd g 1 ≤ dd a 1+dd b 1 := by
  refine (measureReal_mono (h := ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro u hu
  by_contra q
  rw [mem_union,not_or] at q
  exact hu (h u (not_not.1 q.1) (not_not.1 q.2))

/-- *Padding*: if (E) fails, there are words close to the identity of every large even length. -/
lemma padding (h : ¬ EE) {δ : ℝ} (e : 0 < δ) :
    ∃ i₀, ∀ i ≥ i₀, ∃ P : List Bool, P.length = 2*i ∧ dd (gw P) 1 < δ := by
  obtain ⟨X,-,hX⟩ := lemma_six_letter h true (show 0 < δ/4 by linarith)
  set Y := false::(X++[false]) with hY
  have y : dd (gw Y) sK < δ/4 := by
    have a : gw Y = eg false*(gw X*eg false) := by
      rw [hY,gw_cons',gw_app,gw_one,mul_assoc]
    rw [a,sK,mul_assoc,dd_left,dd_right (eg_Au _) (gw_Au X) (inv_mem (eg_Au _))]
    exact hX
  have sA : sK ∈ Au := mul_mem (mul_mem (eg_Au _) (inv_mem (eg_Au _))) (eg_Au _)
  have z : dd (gw (true::X)) 1 < δ/4 := by
    rw [gw_cons',← inv_mul_cancel (eg true),dd_right (eg_Au _) (gw_Au X) (inv_mem (eg_Au _))]
    exact hX
  have y2 : dd (gw (Y++Y)) 1 < δ/2 := by
    have := dd_sq (gw_Au Y) sA
    rw [s_sq] at this
    rw [gw_app]; linarith
  have z2 : dd (gw ((true::X)++(true::X))) 1 < δ/2 := by
    have := dd_sq (gw_Au (true::X)) (one_mem _)
    rw [mul_one] at this
    rw [gw_app]; linarith
  set n := X.length+1 with hn
  refine ⟨n*n,fun i hi => ⟨rp (i%n) (Y++Y)++rp (i/n-i%n) ((true::X)++(true::X)),?_,?_⟩⟩
  · have a : i%n < n := Nat.mod_lt _ (Nat.succ_pos _)
    have b : n ≤ i/n := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 hi
    obtain ⟨d,hd⟩ : ∃ d, i/n = i%n+d := ⟨i/n-i%n,by omega⟩
    have c := Nat.mod_add_div i n
    rw [length_append,length_rp,length_rp,hd,Nat.add_sub_cancel_left]
    rw [hd] at c
    have l1 : (Y++Y).length = 2*(n+1) := by rw [hY]; simp; omega
    have l2 : ((true::X)++(true::X)).length = 2*n := by simp; omega
    rw [l1,l2]
    calc _ = 2*(i%n+n*(i%n+d)) := by ring
      _ = _ := by rw [c]
  · refine (dd_both (a := gw (Y++Y)) (b := gw ((true::X)++(true::X))) fun u p q => ?_).trans_lt
      (by linarith)
    exact Fs_app (F := {u}) (Fs_rp (fun v hv => by rw [mem_singleton_iff.1 hv]; exact p) _)
      (Fs_rp (fun v hv => by rw [mem_singleton_iff.1 hv]; exact q) _) u rfl

lemma xA : xK ∈ Au := mul_mem (inv_mem (eg_Au _)) (eg_Au _)

/-- If the map of R is close to x⁻¹, then (R 2 rev(R))² is close to the identity. -/
lemma pal_close (V : List Bool) : 1-ff (pp V) ≤ 4*dd (gw V) xK⁻¹ := by
  have xi := inv_mem xA
  have a : dd (gw V.reverse) yK⁻¹ = dd (gw V) xK⁻¹ := by
    have : JJ*xK⁻¹⁻¹*JJ = yK⁻¹ := by rw [inv_inv]; exact JxJ.1
    rw [gw_rev,← this,dd_right JJ_Au (mul_mem JJ_Au (inv_mem (gw_Au V)))
      (mul_mem JJ_Au (inv_mem xi)),dd_left,dd_inv (gw_Au V) xi]
  have e : yK⁻¹*(eg true*xK⁻¹) = sK := by
    rw [JxJ.2,B_eq]
    have := s_sq
    calc _ = sK*xK⁻¹*(sK*sK)*xK^2*xK⁻¹ := by group
      _ = _ := by rw [this]; group
  have b : dd (gw (V++true::V.reverse)) sK ≤ 2*dd (gw V) xK⁻¹ := by
    have g : gw (V++true::V.reverse) = gw V.reverse*(eg true*gw V) := by
      rw [gw_app,gw_cons',mul_assoc]
    have yi : yK⁻¹ ∈ Au := inv_mem (mul_mem (eg_Au _) (inv_mem (eg_Au _)))
    rw [g,← e]
    refine (dd_mul (mul_mem (eg_Au _) (gw_Au V)) (gw_Au _) yi).trans ?_
    rw [a,dd_left]; linarith
  have c := dd_sq (gw_Au (V++true::V.reverse))
    (show sK ∈ Au from mul_mem (mul_mem (eg_Au _) (inv_mem (eg_Au _))) (eg_Au _))
  rw [s_sq,← gw_app] at c
  rw [← dd_word]
  change dd (gw (pp V)) 1 ≤ _ at c
  linarith

/-- The largest f((R 2 rev(R))²) over the words R of length 2j. -/
noncomputable def pj (j : ℕ) : ℝ := sSup ((fun V => ff (pp V)) '' {V | V.length = 2*j})

lemma pj_max (j : ℕ) : (∃ V : List Bool, V.length = 2*j ∧ ff (pp V) = pj j) ∧
    ∀ V : List Bool, V.length = 2*j → ff (pp V) ≤ pj j := by
  have f := (List.finite_length_eq Bool (2*j)).image fun V => ff (pp V)
  refine ⟨?_,fun V hV => le_csSup f.bddAbove (mem_image_of_mem _ hV)⟩
  obtain ⟨V,hV,e⟩ := Set.Nonempty.csSup_mem
    (⟨_,mem_image_of_mem _ (show (replicate (2*j) true).length = 2*j from length_replicate)⟩ :
      ((fun V => ff (pp V)) '' {V : List Bool | V.length = 2*j}).Nonempty) f
  exact ⟨V,hV,e⟩

/-- **Theorem D (a test on palindromes)**, the case where (E) fails. -/
theorem theorem_D_fails (h : ¬ EE) : Tendsto pj atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => Eventually.of_forall fun j => ?_⟩
  · set δ := min ((1-a)/8) 1 with hδ
    have d0 : 0 < δ := lt_min (by linarith) one_pos
    have d1 : δ ≤ 1 := min_le_right _ _
    have d2 : δ ≤ (1-a)/8 := min_le_left _ _
    have xG : xK⁻¹ ∈ GG := inv_mem (mul_mem (inv_mem (eg_GG _)) (eg_GG _))
    obtain ⟨W,-,hW⟩ := lemma_six' h xG d0
    obtain ⟨i₀,hi⟩ := padding h d0
    -- W has even length, since x keeps the first digit
    have ev : Even W.length := by
      by_contra q
      have : {u : R | gw W u ≠ xK⁻¹ u} = univ := eq_univ_of_forall fun u z => by
        have a := congrFun z 0
        rw [gw_digit,Le,Wr_zero] at a
        have b : xK⁻¹ u 0 = u 0 := by
          have := x_app ((xK⁻¹ u) 0) (tl (xK⁻¹ u))
          rw [DZ.Ray.cons_tl,show xK (xK⁻¹ u) = u from xK.apply_symm_apply u] at this
          exact (congrFun this 0).symm
        rw [b] at a
        refine q (bodd_even.1 ?_)
        generalize W.length.bodd = c at a
        generalize u 0 = d at a
        revert a; cases c <;> cases d <;> decide
      rw [dd,this,probReal_univ] at hW
      linarith
    obtain ⟨w,hw⟩ := ev
    filter_upwards [eventually_ge_atTop (w+i₀)] with j hj
    obtain ⟨P,lP,dP⟩ := hi (j-w) (by omega)
    have l : (W++P).length = 2*j := by rw [length_append,lP,hw]; omega
    have k := (pj_max j).2 _ l
    have c := pal_close (W++P)
    have : dd (gw (W++P)) xK⁻¹ < 2*δ := by
      rw [gw_app,← one_mul xK⁻¹]
      refine (dd_mul (gw_Au W) (gw_Au P) (one_mem _)).trans_lt ?_
      linarith
    linarith
  · obtain ⟨⟨V,-,e⟩,-⟩ := pj_max j
    rw [← e]; exact (ff_le_one _).trans_lt ha

/-- **Theorem D (a test on palindromes).** -/
theorem theorem_D : (EE → ∀ V : List Bool, ff (pp V) = 0) ∧ (¬ EE → Tendsto pj atTop (𝓝 1)) :=
  ⟨fun h V => h _ (by simp [pp]),theorem_D_fails⟩

/-- (E) holds if and only if these maxima stay away from 1 for infinitely many j. -/
theorem D_test : EE ↔ ∃ η : ℝ, 0 < η ∧ ∃ᶠ j in atTop, pj j ≤ 1-η := by
  constructor
  · intro h
    refine ⟨1/2,by norm_num,Frequently.of_forall fun j => ?_⟩
    obtain ⟨⟨V,-,e⟩,-⟩ := pj_max j
    rw [← e,theorem_D.1 h]; norm_num
  · rintro ⟨η,p,q⟩
    by_contra h
    refine q (((theorem_D_fails h).eventually (lt_mem_nhds (show 1-η < 1 by linarith))).mono ?_)
    exact fun j => not_le.2
end Kol.Fx
#print axioms Kol.Fx.theorem_D
#print axioms Kol.Fx.D_test
