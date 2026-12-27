import BhLong
import FinUni
import FinCrit

/-! balanced-hull, §1.2, Corollary 3 and the two remarks of §3. -/
namespace Kol.Bh
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub Lg wd_mem_Lg cpl)
open Kol.FS (Ms DC DMin UFreq law_MX)

variable {H A A' Z : Sh BX} {c : ℕ → Sh BX} {y z : ℤ → Bool} {d : ℝ} {n : ℕ}

/-- X_K as a subsystem of X. -/
def XK : Sh BX := ⟨FC.Yh,BY.ne,BY.closed,BY.inv,OM.Yh_sub_Xs⟩

/-- §1.2, first case. -/
theorem bal_K (h : UFreq (1/2)) (no : FC.Yh ≠ Xs) : Bal XK :=
  ⟨Subtype.ext BY.der,no,fun μ hμ => by
    have : mb μ = 1+1/2 := FS.mean_law h hμ
    rw [this]; norm_num⟩

/-- (1.1) and (1.2) pass to D-invariant subsystems. -/
lemma Bal.down (h : Bal H) (s : A.1 ⊆ H.1) (e : T A = A) : Bal A :=
  ⟨e,fun q => h.ne (Subset.antisymm H.2.sub (q ▸ s)),fun μ hμ => h.mean μ (law_mono s hμ)⟩

lemma val_count (y : ℤ → Bool) (n : ℕ) :
    ∑ i ∈ Finset.range n, (val (y i) : ℤ) = n+(wd y 0 n).count true := by
  induction n with
  | zero => simp [wd]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,wd_succ,List.count_append,zero_add]
    cases y n <;> simp [val] <;> ring

/-- The two forms of (1.2). -/
theorem mean_iff (H : Sh BX) : (∀ μ ∈ DZ.Law H.1, mb μ = 3/2) ↔
    ∀ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ H.1, |((wd y 0 n).count true : ℝ)/n-1/2| ≤ r := by
  constructor
  · intro h r r0
    obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
    have k0 : (0 : ℝ) < k := (by positivity : (0 : ℝ) < 1/r).trans hk
    have one (s : ℤ) : ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ H.1,
        0 ≤ (n : ℤ)+s*(2*(wd y 0 n).count true-n) := by
      have cv : Continuous fun y : ℤ → Bool => 1+s*(2*(val (y 0) : ℤ)-3) :=
        (continuous_of_discreteTopology (f := fun b : Bool => 1+s*(2*(val b : ℤ)-3))).comp
          (continuous_apply 0)
      obtain ⟨N,hN⟩ := late_sums (Y := H) cv fun μ hμ => by
        have := hμ.1
        have b : 1+μ.real {x | x 0 = true} = 3/2 := h μ hμ
        have e (y : ℤ → Bool) : ((1+s*(2*(val (y 0) : ℤ)-3) : ℤ) : ℝ) =
            (1-(s : ℝ))+2*s*({x : ℤ → Bool | x 0 = true}.indicator (1 : (ℤ → Bool) → ℝ) y) := by
          cases t : y 0 <;> simp [indicator,t,val] <;> ring
        simp only [e]
        have i : ∫ x, ((1-(s : ℝ))+2*s*({x : ℤ → Bool | x 0 = true}.indicator
            (1 : (ℤ → Bool) → ℝ) x)) ∂μ = ∫ _x, (1-(s : ℝ)) ∂μ+
              ∫ x, 2*s*({x : ℤ → Bool | x 0 = true}.indicator (1 : (ℤ → Bool) → ℝ) x) ∂μ :=
          integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator
            measurableSet_TwA).const_mul _)
        have i2 : ∫ x, {x : ℤ → Bool | x 0 = true}.indicator (1 : (ℤ → Bool) → ℝ) x ∂μ =
            μ.real TwA := integral_indicator_one measurableSet_TwA
        have k : μ.real TwA = 1/2 := by change 1+μ.real TwA = 3/2 at b; linarith
        rw [i,integral_const_mul,i2,k,integral_const,probReal_univ,one_smul]
        linarith
      refine ⟨N,fun n hn y hy => ?_⟩
      have := hN n hn y hy
      simp only [zsh_one_iterate,zsh_apply,zero_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum,val_count] at this
      linarith
    obtain ⟨N1,h1⟩ := one k
    obtain ⟨N2,h2⟩ := one (-k)
    refine ⟨max (max N1 N2) 1,fun n hn y hy => ?_⟩
    have n0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
    have a := h1 n (by omega) y hy
    have b := h2 n (by omega) y hy
    have a : (0 : ℝ) ≤ n+k*(2*(wd y 0 n).count true-n) := by exact_mod_cast a
    have b : (0 : ℝ) ≤ n+-k*(2*(wd y 0 n).count true-n) := by exact_mod_cast b
    have kr : 1 < k*r := by rwa [div_lt_iff₀ r0] at hk
    have e : ((wd y 0 n).count true : ℝ)/n-1/2 = (2*(wd y 0 n).count true-n)/(2*n) := by
      field_simp
    rw [e,abs_div,abs_of_pos (show (0 : ℝ) < 2*n by positivity),div_le_iff₀ (by positivity)]
    have t : (k : ℝ)*|2*((wd y 0 n).count true : ℝ)-n| ≤ n := by
      have s : (k : ℝ)*|2*((wd y 0 n).count true : ℝ)-n| = |k*(2*((wd y 0 n).count true : ℝ)-n)| := by
        rw [abs_mul,abs_of_pos k0]
      rw [s]
      exact abs_le.2 ⟨by linarith,by linarith⟩
    refine le_of_mul_le_mul_left (t.trans ?_) k0
    nlinarith
  · intro h μ hμ
    have M := law_MX H.2.sub hμ
    have := hμ.1
    suffices s : ∀ r > 0, |μ.real TwA-1/2| ≤ r by
      have : μ.real TwA-1/2 = 0 := abs_nonpos_iff.1 (le_of_forall_pos_le_add fun r r0 => by
        rw [zero_add]; exact s r r0)
      change 1+μ.real TwA = 3/2
      linarith
    intro r r0
    obtain ⟨N,hN⟩ := h r r0
    let n := max N 1
    have n0 : (0 : ℝ) < n := by exact_mod_cast le_max_right N 1
    obtain ⟨i,e⟩ := FS.mean_count M n
    have ae : ∀ᵐ y ∂μ, y ∈ H.1 := by rw [ae_iff]; exact hμ.2.2
    have bd : ∀ᵐ y ∂μ, (1/2-r)*n ≤ ((wd y 0 n).count true : ℝ) ∧
        ((wd y 0 n).count true : ℝ) ≤ (1/2+r)*n := by
      filter_upwards [ae] with y hy
      have := abs_le.1 (hN n (le_max_left _ _) y hy)
      exact ⟨by rw [← le_div_iff₀ n0]; linarith,by rw [← div_le_iff₀ n0]; linarith⟩
    have lo := integral_mono_ae (integrable_const _) i (bd.mono fun _ q => q.1)
    have hi := integral_mono_ae i (integrable_const _) (bd.mono fun _ q => q.2)
    rw [e,integral_const,probReal_univ,one_smul] at lo hi
    rw [mul_comm] at lo
    rw [mul_comm (n : ℝ)] at hi
    have lo := le_of_mul_le_mul_left lo n0
    have hi := le_of_mul_le_mul_right hi n0
    exact abs_le.2 ⟨by linarith,by linarith⟩

/-- The radius depends on the two members of the step only. -/
lemma rad_bdd (fin : Finite (Ms H.1)) : ∃ R, ∀ c, Chain H c → ∀ j, rad c j ≤ R := by
  let sh (Z : Ms H.1) : Sh BX := ⟨Z.1,Z.2.2.ne,Z.2.2.closed,Z.2.2.inv,Z.2.1.trans H.2.sub⟩
  let g (p : Ms H.1 × Ms H.1) : ℕ := sInf {r | Det (sh p.1) (sh p.2) r}
  obtain ⟨R,hR⟩ := (finite_range g).bddAbove
  exact ⟨R,fun c C j => hR ⟨(⟨(c j).1,C.sub _,C.min _⟩,⟨(c (j+1)).1,C.sub _,C.min _⟩),rfl⟩⟩

/-- A set with (1.1) and (1.2) has infinitely many minimal subsystems. -/
theorem infinite (h : Bal H) : Infinite (Ms H.1) := by
  by_contra q
  obtain ⟨R,hR⟩ := rad_bdd (not_infinite_iff_finite.1 q)
  obtain ⟨M,sub,hM⟩ := OM.exists_minSub H.2.ne H.2.closed H.2.inv
  obtain ⟨c,C,-⟩ := chain (A := ⟨M,hM.ne,hM.closed,hM.inv,sub.trans H.2.sub⟩) h.der hM sub
  obtain ⟨j,-,k⟩ := two_a h C R 0
  exact (k.trans_le (hR c C j)).not_ge (le_lam C j R)

/-- **§1.2**: sets with (1.1) and (1.2) exist iff D-minimal ones with infinitely many minimal
subsystems do. -/
theorem dminimal : (∃ H, Bal H) ↔ ∃ H, Bal H ∧ DMin H.1 ∧ Infinite (Ms H.1) := by
  refine ⟨fun ⟨H,h⟩ => ?_,fun ⟨H,h,_⟩ => ⟨H,h⟩⟩
  have hd : DD '' H.1 = H.1 := congrArg (fun t : Sh BX => t.1) h.der
  obtain ⟨M,sub,hM⟩ := FS.exists_dmin (W := H.1)
    ⟨H.2.ne,H.2.closed,H.2.inv,H.2.sub,fun x hx => hd.subset (mem_image_of_mem _ hx)⟩
  let A : Sh BX := ⟨M,hM.1.ne,hM.1.closed,hM.1.inv,hM.1.sub⟩
  have s : DD '' M ⊆ M := image_subset_iff.2 hM.1.der
  have e : T A = A := Subtype.ext (hM.2 _ s ⟨(T A).2.ne,(T A).2.closed,(T A).2.inv,(T A).2.sub,
    fun x hx => mem_image_of_mem _ (s hx)⟩)
  have b := h.down (A := A) sub e
  exact ⟨A,b,hM,infinite b⟩

/-- **Corollary 3.** -/
theorem corollary_three (h : UFreq (1/2))
    (q : (∃ A : Ms FC.Yh, ∃ a b : ℕ, ¬ ∃ V : Set (ℤ → Bool), IsClopen V ∧
        ∀ μ ∈ DZ.Law A.1, μ.real V = 1/(2^a*3^b)) ∨
      ∃ c, Chain XK c ∧ ∃ d M : ℝ, 0 < d ∧ d < 3/2 ∧ ∀ j, (rad c j : ℝ) ≤ M*d^j) :
    Tgt.Dekking := by
  by_cases no : FC.Yh = Xs
  · intro w hw
    obtain ⟨x,hx,a,e⟩ := mem_Lg_Xs.2 hw
    rw [← e]; exact mem_Yh_iff.1 (no.symm.subset hx) a _
  · exfalso
    have b := bal_K h no
    obtain ⟨A,m,n,t⟩ | ⟨c,C,d,M,d0,d1,g⟩ := q
    · let A' : Sh BX := ⟨A.1,A.2.2.ne,A.2.2.closed,A.2.2.inv,A.2.1.trans OM.Yh_sub_Xs⟩
      obtain ⟨p,cp,hp⟩ := one_b (A := A') b A.2.2 A.2.1 m n
      exact t ⟨p ⁻¹' {⟨0,by positivity⟩},(isClopen_discrete _).preimage cp,fun μ hμ => hp μ hμ _⟩
    · obtain ⟨j,-,k⟩ := two_b b C d0 d1 M 0
      exact k.not_ge (g j)

/-- **Remark (i)**: under a shift invariant law on chains, log(1 + R₀) is not integrable. -/
theorem random_chain (h : Bal H) {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {θ : Ω → Ω} (hθ : MeasurePreserving θ ν ν) (c : Ω → ℕ → Sh BX)
    (hc : ∀ᵐ x ∂ν, Chain H (c x)) (sh : ∀ x j, c (θ x) j = c x (j+1)) :
    ¬ Integrable (fun x => Real.log (1+rad (c x) 0)) ν := by
  intro int
  let : MeasureSpace Ω := ⟨ν⟩
  have : IsProbabilityMeasure (volume : Measure Ω) := ‹IsProbabilityMeasure ν›
  let L := Real.log (5/4)
  have L0 : 0 < L := Real.log_pos (by norm_num)
  let X (x : Ω) : ℝ := Real.log (1+rad (c x) 0)/L
  have X0 : 0 ≤ X := fun x => div_nonneg (Real.log_nonneg (by
    have : (0 : ℝ) ≤ rad (c x) 0 := Nat.cast_nonneg _
    linarith)) L0.le
  have iX : Integrable X := int.div_const L
  have s := ProbabilityTheory.tsum_prob_mem_Ioi_lt_top iX X0
  have it (j : ℕ) : ∀ x i, c (θ^[j] x) i = c x (i+j) := by
    induction j with
    | zero => intro x i; rfl
    | succ j ih => intro x i; rw [Function.iterate_succ_apply,ih,sh]; rfl
  have r (j : ℕ) (x : Ω) : rad (c (θ^[j] x)) 0 = rad (c x) j := by
    simp only [rad,it,zero_add]; rw [Nat.add_comm 1 j]
  have e (j : ℕ) : ν {x | X (θ^[j] x) ∈ Ioi (j : ℝ)} = ν {x | X x ∈ Ioi (j : ℝ)} :=
    (hθ.iterate j).measure_preimage (iX.aemeasurable.nullMeasurableSet_preimage (measurableSet_Ioi (a := (j : ℝ))))
  have s' : ∑' j : ℕ, ν {x | X (θ^[j] x) ∈ Ioi (j : ℝ)} ≠ ⊤ := by
    simp only [e]; exact s.ne
  obtain ⟨x,hx,C⟩ := ((ae_eventually_notMem s').and hc).exists
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hx
  obtain ⟨j,hj,g⟩ := two_b h C (d := 5/4) (by norm_num) (by norm_num) 1 J
  have k : ¬ (j : ℝ) < X (θ^[j] x) := hJ j hj
  change ¬ (j : ℝ) < Real.log (1+rad (c (θ^[j] x)) 0)/L at k
  rw [r,not_lt,div_le_iff₀ L0,← Real.log_pow] at k
  have p : (0 : ℝ) < 1+rad (c x) j := by positivity
  have := (Real.log_le_log_iff p (by positivity)).1 k
  linarith

/-- A radius above n gives a word of length 2n and its complement in the next member. -/
lemma twins (C : Chain H c) {j : ℕ} (h : n < rad c j) :
    ∃ x : ℤ → Bool, wd x (-n) (2*n) ∈ Lg (c (j+1)).1 ∧ cw (wd x (-n) (2*n)) ∈ Lg (c (j+1)).1 := by
  have q : ¬ Det (c j) (c (j+1)) n := fun q =>
    h.not_ge (Nat.sInf_le (s := {r | Det (c j) (c (j+1)) r}) q)
  unfold Det at q
  push Not at q
  obtain ⟨y,hy,z,hz,b,e,ne⟩ := q
  have key : ∃ e, lf e y ∈ (c (j+1)).1 ∧ lf (!e) z ∈ (c (j+1)).1 := by
    obtain ⟨e1,h1⟩ := lift_or (c (j+1)) (z := y) (by rwa [C.step])
    obtain ⟨e2,h2⟩ := lift_or (c (j+1)) (z := z) (by rwa [C.step])
    by_cases k : e2 = !e1
    · exact ⟨e1,h1,k ▸ h2⟩
    have k : e2 = e1 := by revert k; cases e1 <;> cases e2 <;> simp
    subst k
    by_cases t : e = e2
    · subst t
      rcases ne with ⟨-,g⟩ | ⟨g,-⟩
      · exact absurd h2 g
      · exact absurd h1 g
    have t : e = !e2 := by revert t; cases e <;> cases e2 <;> simp
    subst t
    rcases ne with ⟨g,-⟩ | ⟨-,g⟩
    · exact ⟨!e2,g,by rwa [Bool.not_not]⟩
    · exact ⟨e2,h1,g⟩
  obtain ⟨e,h1,h2⟩ := key
  refine ⟨lf e y,wd_mem_Lg h1 _ _,?_⟩
  have hY := mem_X hy
  have hZ := mem_X hz
  have a := (lf_agree (a := -n) (b := n+1) hY hZ (by omega) (by omega)
    (fun k k1 k2 => Bl_iff.1 b k k1 (by omega)) e).2
  obtain ⟨N,I,-⟩ := lf_ok hY e
  have m := strictMono_rs N I
  have o := mono_ge m 0 n
  have o' := mono_ge m (-n) n
  rw [rs_zero,zero_add] at o
  rw [neg_add_cancel,rs_zero] at o'
  have : cw (wd (lf e y) (-n) (2*n)) = wd (lf (!e) z) (-n) (2*n) := by
    rw [← wd_cpl',← lf_not hZ]
    rw [wd,wd]
    refine congrArg List.ofFn (funext fun ⟨i,hi⟩ => ?_)
    have := a (-n+i) (by omega) (by have := m (show (n : ℤ) < n+1 by omega); omega)
    simp only [cpl,this]
  rw [this]
  exact wd_mem_Lg h2 _ _

/-- **Remark (ii)**: if no minimal subsystem of H is invariant under C, all steps are locked
and the minimal subsystems of H are not closed under limits of languages. -/
theorem not_compact (h : Bal H) (no : ∀ A : Sh BX, MinSub A.1 → A.1 ⊆ H.1 → ¬ DZ.Sym A.1) :
    (∀ c, Chain H c → ∀ j, ¬ DZ.Sym (c (j+1)).1) ∧
      ¬ IsClosed {A : Sh BX | MinSub A.1 ∧ A.1 ⊆ H.1} := by
  refine ⟨fun c C j => no _ (C.min _) (C.sub _),fun cl => ?_⟩
  obtain ⟨M,sub,hM⟩ := OM.exists_minSub H.2.ne H.2.closed H.2.inv
  obtain ⟨c,C,-⟩ := chain (A := ⟨M,hM.ne,hM.closed,hM.inv,sub.trans H.2.sub⟩) h.der hM sub
  have big (n : ℕ) : ∃ j, n < rad c j := by
    obtain ⟨j,-,k⟩ := two_a h C n 0
    exact ⟨j,(le_lam C j n).trans_lt k⟩
  choose j hj using big
  choose x x1 x2 using fun n => twins C (hj n)
  let a (n : ℕ) : Sh BX := c (j n+1)
  let U : Ultrafilter (Sh BX) := (hyperfilter ℕ).map a
  obtain ⟨Z,⟨Zm,Zs⟩,lim⟩ := cl.isCompact.ultrafilter_le_nhds U
    (le_principal_iff.2 (Eventually.of_forall (f := (hyperfilter ℕ : Filter ℕ))
      fun n => ⟨C.min (j n+1),C.sub (j n+1)⟩))
  have lim : Tendsto a (hyperfilter ℕ) (𝓝 Z) := lim
  refine no Z Zm Zs (sym_iff.2 fun w hw => ?_)
  obtain ⟨g,hg⟩ := FS.syndetic Zm hw
  have ev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ v ∈ {v : List Bool | v.length = 2*g},
      v ∈ Lg (a n).1 → v ∈ Lg Z.1 := by
    refine (eventually_all_finite (List.finite_length_eq Bool _)).2 fun v _ => ?_
    by_cases q : v ∈ Lg Z.1
    · exact Eventually.of_forall fun _ _ => q
    · filter_upwards [lim ((isClopen_occ v).compl.isOpen.mem_nhds q)] with n hn k
      exact absurd k hn
  have eg : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), g ≤ n :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop g)
  obtain ⟨n,gn,hn⟩ := (eg.and ev).exists
  have i : wd (x n) (-g) (2*g) <:+: wd (x n) (-n) (2*n) := FG.wd_infix _ (by omega) (by omega)
  have l : (wd (x n) (-g) (2*g)).length = 2*g := length_wd _ _ _
  have p1 := hn _ l (Lg_infix i (x1 n))
  have p2 := hn _ (by rw [mem_ofPred_eq,length_cw,l]) (Lg_infix (cw_infix i) (x2 n))
  exact Lg_infix (cw_infix (hg _ p1 (by omega))) p2

end Kol.Bh
#print axioms Kol.Bh.corollary_three
#print axioms Kol.Bh.dminimal
#print axioms Kol.Bh.random_chain
#print axioms Kol.Bh.not_compact
#print axioms Kol.Bh.mean_iff
