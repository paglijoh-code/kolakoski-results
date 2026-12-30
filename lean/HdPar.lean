import HdLock

/-!
# measures/history-density, Theorem 4 (b): the digits of a column as signs of the rows below

`Yl i z`: the row i steps below the row of z, along the column of z.
* `Yl_move`: a crossing of j letters above is a crossing of L_i letters in the row i steps below.
* `digit_rule`: so the digit number i of the column changes if and only if the sign function changes in that row.
* `mem_Sw_iff`: a place j ≥ 0 carries the history of site 0 if and only if it has the same letter and, with the
  column of site 0, the same signs in all rows below.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open Kol.Fx (St ex rs rs_ex rs_agr gw Le Wr gw_digit len_E)
open scoped ENNReal symmDiff
variable {x y : ℤ → Bool}

/-- The row i steps below. -/
noncomputable def Yl : ℕ → Z → ℤ → Bool
  | 0, z => z.1
  | i+1, z => lf (z.2 i) (Yl i z)

lemma Yl_mem {z : Z} (hx : z.1 ∈ Xs) : ∀ i, Yl i z ∈ Xs
  | 0 => hx
  | i+1 => (lf_mem (Yl_mem hx i) _).1

lemma Yl_agr (x : ℤ → Bool) {s t : R} : ∀ i, Agr i s t → Yl i (x,s) = Yl i (x,t)
  | 0, _ => rfl
  | i+1, h => by
    show lf (s i) (Yl i (x,s)) = lf (t i) (Yl i (x,t))
    rw [h i (by omega),Yl_agr x i (h.mono (by omega))]

lemma measurable_Yl : ∀ i, Measurable (Yl i)
  | 0 => measurable_fst
  | i+1 => by
    have a : Measurable fun p : (ℤ → Bool) × Bool => lf p.2 p.1 :=
      measurable_from_prod_countable_left fun c => measurable_lf c
    exact a.comp ((measurable_Yl i).prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- The word below L letters, and the row after it. -/
lemma lf_move (L : ℕ) : ∀ (c : Bool) {y : ℤ → Bool}, y ∈ Xs →
    wd (lf c y) 0 (E c (wd y 0 L)).length = E c (wd y 0 L) ∧
    zsh ((E c (wd y 0 L)).length:ℤ) (lf c y) = lf (c ^^ L.bodd) (zsh L y) := by
  intro c y hy
  have hQ := lf_mem hy c
  have N := noTri_of_mem_Xs hQ.1
  have e := wd_rs N hQ.2.1 L
  rw [hQ.2.2,Dz_lf hy] at e
  have l := congrArg List.length e
  rw [length_wd] at l
  rw [l] at e
  refine ⟨e,?_⟩
  clear e l N hQ
  induction L generalizing c y with
  | zero =>
    have : wd y 0 0 = [] := by simp [wd]
    rw [this]
    simp only [E,List.length_nil,Nat.bodd_zero,Bool.xor_false]
    have z (u : ℤ → Bool) : zsh ((0:ℕ):ℤ) u = u := funext fun i => congrArg u (add_zero i)
    rw [z,z]
  | succ L ih =>
    have w : wd y 0 (L+1) = y 0 :: wd (zsh 1 y) 0 L := by
      rw [add_comm,wd_add,wd_one,wd_zsh]; rfl
    have hy1 := zsh_mem_Xs hy 1
    have h := ih (!c) hy1
    rw [w,E,List.length_append,List.length_replicate,Nat.cast_add,add_comm,← zsh_zsh,lf_step hy,h]
    rw [zsh_zsh]
    congr 1
    rw [Nat.bodd_succ]; cases c <;> cases L.bodd <;> rfl

lemma Yl_move {z : Z} (hx : z.1 ∈ Xs) (j : ℕ) : ∀ i,
    wd (Yl i z) 0 (Le (wd z.1 0 j) z.2 i) = Wr (wd z.1 0 j) z.2 i ∧
    zsh (Le (wd z.1 0 j) z.2 i:ℤ) (Yl i z) = Yl i (mv j z)
  | 0 => by
    have : Le (wd z.1 0 j) z.2 0 = j := by rw [Fx.Le_zero,length_wd]
    rw [this]; exact ⟨rfl,rfl⟩
  | i+1 => by
    obtain ⟨a,b⟩ := Yl_move hx j i
    have h := lf_move (Le (wd z.1 0 j) z.2 i) (z.2 i) (Yl_mem hx i)
    rw [a,← Fx.Wr_succ,b] at h
    refine ⟨h.1,h.2.trans ?_⟩
    show _ = lf (cr z.1 j z.2 i) _
    rw [cr_nat,gw_digit]

/-- A property of almost every row holds in all rows below almost every row. -/
lemma ae_lifts {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂nu, p x) :
    ∀ᵐ x ∂nu, ∀ (i : ℕ) (s : R), p (Yl i (x,s)) := by
  refine ae_all_iff.2 fun i => ?_
  induction i generalizing p with
  | zero => exact h.mono fun x a _ => a
  | succ i ih =>
    obtain ⟨T,hT,mT,nT⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    have d : ∀ᵐ x ∂nu, x ∉ FL.dn T := measure_eq_zero_iff_ae_notMem.1 (FL.dn_null mT nT)
    filter_upwards [ih d] with x a s
    by_contra no
    refine a s ?_
    have : lf (s i) (Yl i (x,s)) ∈ T := hT no
    cases q : s i <;> rw [q] at this
    · exact .inl this
    · exact .inr this

/-- The rows along which f changes at every step. -/
def Gf (f : (ℤ → Bool) → Bool) : Set (ℤ → Bool) :=
  {x | x ∈ Xs ∧ ∀ (i : ℕ) (s : R) (n : ℕ), f (zsh n (Yl i (x,s))) = (n.bodd ^^ f (Yl i (x,s)))}

lemma ae_Gf {f : (ℤ → Bool) → Bool} (hf : ∀ᵐ y ∂nu, f (zsh 1 y) = !f y) : ∀ᵐ x ∂nu, x ∈ Gf f := by
  have a := Cp.rule_all (p := Cp.pI) nu_mem (g := f) (hf.mono fun y h => by rw [h]; simp [Cp.pI])
  filter_upwards [ae_Xs nu_mem,ae_lifts a] with x h b
  exact ⟨h,fun i s n => by rw [b i s n,Cp.lb_index]⟩

/-- **The digits as signs.** -/
lemma digit_rule {f : (ℤ → Bool) → Bool} (hx : x ∈ Gf f) (s : R) (j i : ℕ) :
    cr x j s i = (s i ^^ (f (Yl i (x,s)) ^^ f (Yl i (mv j (x,s))))) := by
  rw [← (Yl_move (z := (x,s)) hx.1 j i).2,hx.2 i s,cr_nat,gw_digit]
  cases s i <;> cases (Le (wd x 0 j) s i).bodd <;> cases f (Yl i (x,s)) <;> rfl

/-- **The places with the history of site 0, in terms of the signs.** -/
lemma mem_Sw_iff {f : (ℤ → Bool) → Bool} (hx : x ∈ Gf f) (s : R) (N : ℕ∞) (j : ℕ) :
    (j:ℤ) ∈ Sw N (x,s) ↔ x j = x 0 ∧ ∀ i : ℕ, (i:ℕ∞) < N → f (Yl i (zsh j x,s)) = f (Yl i (x,s)) := by
  refine and_congr Iff.rfl ⟨fun h i hi => ?_,fun h => ?_⟩
  · have e : Yl i (mv j (x,s)) = Yl i (zsh j x,s) :=
      Yl_agr _ i fun k hk => h k ((Nat.cast_lt.2 hk).trans hi)
    have := digit_rule hx s j i
    rw [h i hi,e] at this
    revert this
    show s i = _ → _
    cases s i <;> cases f (Yl i (x,s)) <;> cases f (Yl i (zsh j x,s)) <;> decide
  · intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have e : Yl m (mv j (x,s)) = Yl m (zsh j x,s) :=
        Yl_agr _ m fun k hk => ih k hk ((Nat.cast_lt.2 hk).trans hm)
      have := digit_rule hx s j m
      rw [e,h m hm] at this
      show cr x j s m = s m
      rw [this]; simp

/-- **The prediction at the k-th return**, for all columns and all k at once. -/
theorem predict {f : (ℤ → Bool) → Bool} (mf : Measurable f) (hf : ∀ᵐ y ∂nu, f (zsh 1 y) = !f y)
    (m : ℕ) {ε : ℝ} (h0 : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ k : ℕ,
      nu.real {x | ∃ s : R, ¬ Agr m (cr x (Cp.tm (Cp.pw n) k x) s) s} ≤ ε := by
  classical
  let I := St m × Fin m
  let A : I → Set (ℤ → Bool) := fun u => {y | f (Yl u.2 (y,ex u.1)) = true}
  have mA (u : I) : MeasurableSet (A u) :=
    (mf.comp ((measurable_Yl u.2).comp (measurable_id.prodMk measurable_const))) (measurableSet_singleton true)
  set c : ℝ := 2*Fintype.card I+1 with hc
  have c0 : 0 < c := by positivity
  choose G r mG hG loc using fun u : I => exists_window (μ := nu) (mA u) (div_pos h0 c0)
  let q0 : ℕ := Finset.univ.sup r
  have hr (u : I) : r u ≤ q0 := Finset.le_sup (Finset.mem_univ u)
  let W : Set (ℤ → Bool) := ⋃ u : I, zsh (q0:ℤ) ⁻¹' (A u ∆ G u)
  have mW : MeasurableSet W := .iUnion fun u => measurable_zsh _ ((mA u).symmDiff (mG u))
  have vW : nu.real W ≤ Fintype.card I*(ε/c) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ε/c) fun u _ => ?_).trans_eq (by rw [nsmul_eq_mul]; rfl)
    rw [(mp_zsh nu_mem q0).measureReal_preimage ((mA u).symmDiff (mG u)).nullMeasurableSet]
    exact hG u
  refine ⟨2*q0,fun n hn k => ?_⟩
  have mp := Cp.rk_mp (Cp.cl_pw n) nu_mem fun _ => k
  let T : (ℤ → Bool) → ℤ → Bool := Cp.Rk (Cp.pw n) fun _ => k
  have sub : ({x | ∃ s : R, ¬ Agr m (cr x (Cp.tm (Cp.pw n) k x) s) s} : Set (ℤ → Bool)) ≤ᵐ[nu]
      (W ∪ T ⁻¹' W : Set (ℤ → Bool)) := by
    filter_upwards [ae_Gf hf,mp.quasiMeasurePreserving.ae (ae_Gf hf),Cp.ae_rc (Cp.cl_pw n) nu_mem] with x g g' rc hx
    by_contra no
    have n1 : x ∉ W := fun q => no (.inl q)
    have n2 : T x ∉ W := fun q => no (.inr q)
    obtain ⟨s,hs⟩ := hx
    refine hs ?_
    set t := Cp.tm (Cp.pw n) k x
    have ex' : T x = zsh t x := rfl
    have eq := Cp.long_pw hn x (T x) (mem_univ _) (Cp.tm_mem rc k)
    have w : cr (T x) q0 = cr x q0 := by
      rw [cr_nat,cr_nat]
      congr 1
      unfold wd
      refine congrArg _ (funext fun i => ?_)
      have := eq i (by omega)
      simpa using this
    have fl (u : I) : f (Yl u.2 (zsh q0 x,ex u.1)) = f (Yl u.2 (zsh q0 (T x),ex u.1)) := by
      have i1 : zsh q0 x ∈ A u ↔ zsh q0 x ∈ G u := by
        by_contra q
        exact n1 (mem_iUnion.2 ⟨u,Set.mem_symmDiff.2 (by tauto)⟩)
      have i2 : zsh q0 (T x) ∈ A u ↔ zsh q0 (T x) ∈ G u := by
        by_contra q
        exact n2 (mem_iUnion.2 ⟨u,Set.mem_symmDiff.2 (by tauto)⟩)
      have i3 : zsh q0 x ∈ G u ↔ zsh q0 (T x) ∈ G u := loc u _ _ fun z hz => by
        rw [abs_lt] at hz
        have := hr u
        have := eq (z+q0).toNat (by omega)
        rw [Int.toNat_of_nonneg (by omega)] at this
        rw [zsh_apply,zsh_apply,this]
      exact Bool.eq_iff_iff.2 (i1.trans (i3.trans i2.symm))
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have e : Yl i (mv t (x,s)) = Yl i (T x,s) := Yl_agr _ i fun k hk => ih k hk (hk.trans hi)
      have a := digit_rule g s q0 i
      have b := digit_rule g' s q0 i
      change cr (T x) q0 s i = (s i ^^ (f (Yl i (T x,s)) ^^ f (Yl i (mv q0 (T x,s))))) at b
      have q (y : ℤ → Bool) (h : cr y q0 = cr x q0) :
          Yl i (mv q0 (y,s)) = Yl i (zsh q0 y,ex (rs m (cr x q0 s))) := by
        show Yl i (zsh q0 y,cr y q0 s) = _
        rw [h]
        exact Yl_agr _ i ((rs_agr.1 (rs_ex (rs m (cr x q0 s)))).symm.mono hi.le)
      rw [q x rfl] at a
      rw [q _ w,w] at b
      have l := fl (rs m (cr x q0 s),⟨i,hi⟩)
      dsimp only at l
      rw [← l,a] at b
      have d := digit_rule g s t i
      rw [e] at d
      rw [d]
      revert b
      cases s i <;> cases f (Yl i (x,s)) <;> cases f (Yl i (T x,s)) <;>
        cases f (Yl i (zsh q0 x,ex (rs m (cr x q0 s)))) <;> decide
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans ?_
  change nu.real _ ≤ _
  refine (measureReal_union_le _ _).trans ?_
  rw [mp.measureReal_preimage mW.nullMeasurableSet]
  have : (Fintype.card I:ℝ)*(ε/c)+Fintype.card I*(ε/c) = ε*((2*Fintype.card I)/c) := by ring
  have l : (2*Fintype.card I:ℝ)/c ≤ 1 := (div_le_one c0).2 (by rw [hc]; linarith)
  nlinarith
end Kol.Hd
