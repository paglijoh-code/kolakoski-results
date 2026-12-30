import FcOrd
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! results/structure/finite-covers, Section 7: Sturmian shifts satisfy (i), do not satisfy (ii), and
have an irrational rotation as a factor. -/
namespace Kol.Fc.Stm
open Set MeasureTheory

/-- The Sturmian sequence of slope a and intercept t: the letter n is ⌊t+(n+1)a⌋-⌊t+na⌋. -/
noncomputable def st (a t : ℝ) : Row := fun n => decide (⌊t+(n+1)*a⌋-⌊t+n*a⌋ = 1)

/-- The Sturmian shift of slope a. -/
noncomputable def Stu (a : ℝ) : Set Row := closure (range (st a))

def b2 (b : Bool) : ℤ := if b then 1 else 0

/-- The signed number of ones between 0 and n. -/
def sg (y : Row) (n : ℤ) : ℤ := ∑ i ∈ Finset.Ico 0 n, b2 (y i)-∑ i ∈ Finset.Ico n 0, b2 (y i)

lemma sg_succ (y : Row) (n : ℤ) : sg y (n+1) = sg y n+b2 (y n) := by
  unfold sg
  rcases lt_or_ge n 0 with h | h
  · rw [Finset.Ico_eq_empty (by omega : ¬ 0 < n+1),Finset.Ico_eq_empty (by omega : ¬ 0 < n),
      ← Finset.insert_Ico_add_one_left_eq_Ico h,Finset.sum_insert (by simp)]
    ring
  · rw [Finset.Ico_eq_empty (by omega : ¬ n+1 < 0),Finset.Ico_eq_empty (by omega : ¬ n < 0),
      ← Finset.insert_Ico_right_eq_Ico_add_one h,Finset.sum_insert (by simp)]
    ring

lemma sg_cont (n : ℤ) : Continuous fun y : Row => sg y n := by
  unfold sg
  have (i : ℤ) : Continuous fun y : Row => b2 (y i) :=
    (continuous_of_discreteTopology (f := b2)).comp (continuous_apply i)
  exact (continuous_finsetSum _ fun i _ => this i).sub (continuous_finsetSum _ fun i _ => this i)

section
variable {a : ℝ} (a0 : 0 < a) (a1 : a < 1)

include a0 a1 in
lemma b2_st (t : ℝ) (n : ℤ) : b2 (st a t n) = ⌊t+(n+1)*a⌋-⌊t+n*a⌋ := by
  have h1 : ⌊t+n*a⌋ ≤ ⌊t+(n+1)*a⌋ := Int.floor_mono (by nlinarith)
  have h2 : ⌊t+(n+1)*a⌋ < ⌊t+n*a⌋+2 := by
    rw [Int.floor_lt]
    have := Int.lt_floor_add_one (t+n*a)
    push_cast
    nlinarith
  by_cases h : ⌊t+(n+1)*a⌋-⌊t+n*a⌋ = 1
  · simp [b2,st,h]
  · simp only [b2,st,h,decide_false]
    simp only [Bool.false_eq_true,ite_false]
    omega

include a0 a1 in
lemma sg_st (t : ℝ) (n : ℤ) : sg (st a t) n = ⌊t+n*a⌋-⌊t⌋ := by
  induction n using Int.induction_on with
  | zero => simp [sg]
  | succ n ih =>
    rw [sg_succ,ih,b2_st a0 a1]
    push_cast; ring
  | pred n ih =>
    have := sg_succ (st a t) (-(n:ℤ)-1)
    rw [sub_add_cancel,ih,b2_st a0 a1] at this
    push_cast at this ⊢
    rw [show -(n:ℝ)-1+1 = -n by ring] at this
    linarith

lemma st_sh (t : ℝ) (k : ℤ) : sh k (st a t) = st a (t+k*a) := by
  funext n
  simp only [sh,st]
  push_cast
  rw [show t+((n:ℝ)+k+1)*a = t+k*a+(n+1)*a by ring,show t+((n:ℝ)+k)*a = t+k*a+n*a by ring]

lemma st_int (t : ℝ) (m : ℤ) : st a (t+m) = st a t := by
  funext n
  simp only [st]
  rw [show t+m+((n:ℝ)+1)*a = t+(n+1)*a+m by ring,show t+m+(n:ℝ)*a = t+n*a+m by ring,
    Int.floor_add_intCast,Int.floor_add_intCast]
  congr 2; ring

lemma Stu_sh {y : Row} (h : y ∈ Stu a) (k : ℤ) : sh k y ∈ Stu a := by
  refine map_mem_closure (f := sh k) (continuous_pi fun i => continuous_apply (i+k)) h ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨_,(st_sh t k).symm⟩

lemma Sc (k : ℤ) : Continuous fun x : Stu a => sh k x.1 :=
  continuous_pi fun i => (continuous_apply (i+k)).comp continuous_subtype_val

/-- The shift on the Sturmian shift space. -/
noncomputable def SS (a : ℝ) : Stu a ≃ₜ Stu a where
  toFun x := ⟨sh 1 x.1,Stu_sh x.2 1⟩
  invFun x := ⟨sh (-1) x.1,Stu_sh x.2 (-1)⟩
  left_inv x := Subtype.ext (by dsimp only; rw [sh_sh]; exact sh_zero _)
  right_inv x := Subtype.ext (by dsimp only; rw [sh_sh]; exact sh_zero _)
  continuous_toFun := (Sc 1).subtype_mk _
  continuous_invFun := (Sc (-1)).subtype_mk _

instance : CompactSpace (Stu a) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- The points of the shift space given by intercepts. -/
noncomputable def sp (a t : ℝ) : Stu a := ⟨st a t,subset_closure ⟨t,rfl⟩⟩

lemma sp_dense : DenseRange (sp a) := by
  intro y
  rw [closure_subtype]
  have e : Subtype.val '' range (sp a) = range (st a) := by rw [← range_comp]; rfl
  rw [e]
  exact y.2

lemma SS_sp (t : ℝ) : SS a (sp a t) = sp a (t+a) := Subtype.ext (by
  change sh 1 (st a t) = st a (t+a)
  rw [st_sh]; simp)

lemma SS_iter (n : ℕ) (t : ℝ) : (SS a)^[n] (sp a t) = sp a (t+n*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,SS_sp]
    congr 1; push_cast; ring

/-- A window does not change if the intercept grows a little. -/
lemma st_right (t : ℝ) (N : ℕ) : ∃ e > 0, ∀ s, t ≤ s → s < t+e →
    ∀ i : ℤ, -N ≤ i → i < N → st a t i = st a s i := by
  have fl (u : ℝ) : ∃ e > 0, ∀ s, 0 ≤ s → s < e → ⌊u+s⌋ = ⌊u⌋ := by
    refine ⟨⌊u⌋+1-u,by linarith [Int.lt_floor_add_one u],fun s s0 s1 => ?_⟩
    rw [Int.floor_eq_iff]
    constructor <;> linarith [Int.floor_le u]
  choose e e0 he using fl
  let F := Finset.Ico (-(N:ℤ)) (N+1)
  have ne : F.Nonempty := ⟨0,by simp [F]⟩
  obtain ⟨j,-,hj⟩ := F.exists_min_image (fun i => e (t+i*a)) ne
  refine ⟨e (t+j*a),e0 _,fun s s0 s1 i i0 i1 => ?_⟩
  have g (i : ℤ) (hi : i ∈ F) : ⌊s+i*a⌋ = ⌊t+i*a⌋ := by
    have := he (t+i*a) (s-t) (by linarith) (by linarith [hj i hi])
    rwa [show t+i*a+(s-t) = s+i*a by ring] at this
  have g1 := g i (by simp [F]; omega)
  have g2 := g (i+1) (by simp [F]; omega)
  push_cast at g2
  simp only [st]
  rw [g1,g2]

variable (irr : Irrational a)
include irr

/-- Every interval contains a number t+zka+m. -/
lemma hit {k : ℕ} (k1 : 1 ≤ k) (t : ℝ) {u v : ℝ} (h : u < v) :
    ∃ z m : ℤ, u < t+z*(k*a)+m ∧ t+z*(k*a)+m < v := by
  have d := (dense_addSubgroupClosure_pair_iff (a := (k:ℝ)*a) (b := 1)).2 (by
    rw [div_one]; exact irr.natCast_mul (by omega))
  obtain ⟨x,hx,x1,x2⟩ := d.exists_between (show u-t < v-t by linarith)
  obtain ⟨z,m,e⟩ := AddSubgroup.mem_closure_pair.1 hx
  simp only [zsmul_eq_mul,mul_one] at e
  exact ⟨z,m,by linarith,by linarith⟩

/-- **Sturmian shifts satisfy (i).** -/
theorem stu_i : NoClopen (SS a) := by
  intro k k1 A hA inv
  by_contra g
  push Not at g
  obtain ⟨g1,g2⟩ := g
  obtain ⟨t,ht⟩ := sp_dense.exists_mem_open hA.isOpen g1
  obtain ⟨s,hs⟩ := sp_dense.exists_mem_open hA.compl.isOpen (nonempty_compl.2 g2)
  obtain ⟨N,hN⟩ := (rowBas (Stu a)).nb (sp a t) A (hA.isOpen.mem_nhds ht)
  obtain ⟨e,e0,he⟩ := st_right (a := a) t N
  obtain ⟨z,m,h1,h2⟩ := hit irr k1 s (show t < t+e by linarith)
  have b := hN (sp a (s+z*(k*a)+m)) fun i i0 i1 => he _ h1.le h2 i i0 i1
  have c : sp a (s+z*(k*a)+m) = sp a (s+z*(k*a)) := Subtype.ext (st_int _ _)
  rw [c] at b
  have st (u : ℝ) : sp a (u+k*a) ∈ A ↔ sp a u ∈ A := by
    rw [← SS_iter]
    change sp a u ∈ (SS a)^[k]⁻¹' A ↔ _
    rw [inv]
  have all (z : ℤ) : sp a (s+z*(k*a)) ∈ A ↔ sp a s ∈ A := by
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih => rw [← ih,← st (s+((n:ℤ):ℝ)*(k*a))]; congr! 2; push_cast; ring
    | pred n ih => rw [← ih,← st]; congr! 2; push_cast; ring
  exact hs ((all z).1 b)

include a0 a1

/-- **Sturmian shifts do not satisfy (ii)**: every invariant probability gives the letter 1 the
mass a. -/
theorem stu_ii : (∀ ν : Measure (Stu a), IsProbabilityMeasure ν → MeasurePreserving (SS a) ν ν →
    ν.real {y | y.1 0 = true} = a) ∧ ¬ RatLaw (SS a) := by
  have main (ν : Measure (Stu a)) (_ : IsProbabilityMeasure ν) (inv : MeasurePreserving (SS a) ν ν) :
      ν.real {y | y.1 0 = true} = a := by
    let f (i : ℤ) (y : Stu a) : ℝ := b2 (y.1 i)
    have fc (i : ℤ) : Continuous (f i) := (continuous_of_discreteTopology
      (f := fun b => (b2 b : ℝ))).comp ((continuous_apply i).comp continuous_subtype_val)
    set c := ν.real {y : Stu a | y.1 0 = true}
    have f0 : ∫ y, f 0 y ∂ν = c := by
      have : f 0 = ({y : Stu a | y.1 0 = true}).indicator fun _ => (1:ℝ) := by
        funext y
        by_cases h : y.1 0 = true
        · rw [indicator_of_mem (by exact h)]; simp [f,b2,h]
        · rw [indicator_of_notMem (by exact h)]; simp [f,b2,h]
      rw [this,integral_indicator_const]
      · simp [c]
      · exact ((isClopen_discrete {true}).preimage
          ((continuous_apply (0:ℤ)).comp continuous_subtype_val)).isOpen.measurableSet
    have fi (n : ℕ) : ∫ y, f n y ∂ν = c := by
      induction n with
      | zero => exact f0
      | succ n ih =>
        rw [← ih,← inv.integral_comp (SS a).measurableEmbedding (f n)]
        rfl
    have sum (n : ℕ) : ∫ y : Stu a, (sg y.1 n : ℝ) ∂ν = n*c := by
      induction n with
      | zero => simp [sg]
      | succ n ih =>
        have e : (fun y : Stu a => (sg y.1 (n+1:ℕ) : ℝ)) = fun y => (sg y.1 n : ℝ)+f n y := by
          funext y
          rw [Nat.cast_succ,sg_succ]; push_cast; rfl
        have i1 : Integrable (fun y : Stu a => (sg y.1 n : ℝ)) ν := int_cont
          (Int.isClosedEmbedding_coe_real.continuous.comp ((sg_cont n).comp continuous_subtype_val))
        rw [e,integral_add i1 (int_cont (fc n)),ih,fi]
        push_cast; ring
    have bd (n : ℕ) (y : Stu a) : n*a-1 ≤ (sg y.1 n : ℝ) ∧ (sg y.1 n : ℝ) ≤ n*a+1 := by
      have cn : Continuous fun y : Row => (sg y n : ℝ) :=
        Int.isClosedEmbedding_coe_real.continuous.comp (sg_cont n)
      have cl : IsClosed {y : Row | n*a-1 ≤ (sg y n : ℝ) ∧ (sg y n : ℝ) ≤ n*a+1} :=
        (isClosed_le continuous_const cn).inter (isClosed_le cn continuous_const)
      refine closure_minimal ?_ cl y.2
      rintro _ ⟨t,rfl⟩
      change _ ≤ (sg (st a t) n : ℝ) ∧ (sg (st a t) n : ℝ) ≤ _
      rw [sg_st a0 a1]
      push_cast
      have := Int.floor_le t
      have := Int.lt_floor_add_one t
      have := Int.floor_le (t+n*a)
      have := Int.lt_floor_add_one (t+n*a)
      constructor <;> linarith
    have ib (n : ℕ) : n*a-1 ≤ n*c ∧ n*c ≤ n*a+1 := by
      have i1 : Integrable (fun y : Stu a => (sg y.1 n : ℝ)) ν := int_cont
        (Int.isClosedEmbedding_coe_real.continuous.comp ((sg_cont n).comp continuous_subtype_val))
      have l := integral_mono (integrable_const (μ := ν) ((n:ℝ)*a-1)) i1 fun y => (bd n y).1
      have u := integral_mono i1 (integrable_const (μ := ν) ((n:ℝ)*a+1)) fun y => (bd n y).2
      rw [sum] at l u
      simpa using And.intro l u
    by_contra ne
    have p : 0 < |c-a| := abs_pos.2 (sub_ne_zero.2 ne)
    obtain ⟨n,hn⟩ := exists_nat_gt (1/|c-a|)
    rw [div_lt_iff₀ p] at hn
    obtain ⟨l,u⟩ := ib n
    have : |(n:ℝ)*(c-a)| ≤ 1 := abs_le.2 ⟨by linarith,by linarith⟩
    rw [abs_mul,Nat.abs_cast] at this
    linarith
  refine ⟨main,?_⟩
  rintro ⟨ν,h1,h2,h3⟩
  obtain ⟨r,hr⟩ := h3 {y | y.1 0 = true} ((isClopen_discrete {true}).preimage
    ((continuous_apply (0:ℤ)).comp continuous_subtype_val))
  rw [main ν h1 h2] at hr
  exact irr ⟨r,hr.symm⟩

/-- **The rotation by a is a factor of the Sturmian shift of slope a.** -/
theorem stu_rot : ∃ π : Stu a → AddCircle (1:ℝ), Continuous π ∧ Function.Surjective π ∧
    (∀ t : ℝ, π (sp a t) = (t : AddCircle (1:ℝ))) ∧
    ∀ y, π (SS a y) = π y+((a:ℝ) : AddCircle (1:ℝ)) := by
  let G : Set (Row × ℝ) := {w | w.2 ∈ Icc (0:ℝ) 1 ∧
    ∀ n : ℤ, (sg w.1 n : ℝ) ≤ w.2+n*a ∧ w.2+n*a ≤ sg w.1 n+1}
  have Gc : IsClosed G := by
    have c (n : ℤ) : Continuous fun w : Row × ℝ => (sg w.1 n : ℝ) :=
      Int.isClosedEmbedding_coe_real.continuous.comp ((sg_cont n).comp continuous_fst)
    have e : G = {w | w.2 ∈ Icc (0:ℝ) 1} ∩ ⋂ n : ℤ, ({w | (sg w.1 n : ℝ) ≤ w.2+n*a} ∩
        {w | w.2+n*a ≤ (sg w.1 n : ℝ)+1}) := by
      ext w
      simp only [G,mem_inter_iff,mem_iInter]
      rfl
    rw [e]
    exact (isClosed_Icc.preimage continuous_snd).inter (isClosed_iInter fun n =>
      (isClosed_le (c n) (continuous_snd.add continuous_const)).inter
        (isClosed_le (continuous_snd.add continuous_const) ((c n).add continuous_const)))
  have Gk : IsCompact G := ((isCompact_univ (X := Row)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
    Gc fun w hw => ⟨trivial,hw.1⟩
  have Gs (t : ℝ) : (st a t,Int.fract t) ∈ G := by
    refine ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,fun n => ?_⟩
    change (sg (st a t) n : ℝ) ≤ Int.fract t+n*a ∧ Int.fract t+n*a ≤ sg (st a t) n+1
    rw [sg_st a0 a1,Int.fract]
    push_cast
    have := Int.floor_le (t+n*a)
    have := Int.lt_floor_add_one (t+n*a)
    constructor <;> linarith
  have ex (y : Stu a) : ∃ t, (y.1,t) ∈ G := by
    have : Stu a ⊆ Prod.fst '' G := closure_minimal (by
      rintro _ ⟨t,rfl⟩
      exact ⟨_,Gs t,rfl⟩) (Gk.image continuous_fst).isClosed
    obtain ⟨⟨x,t⟩,h,e⟩ := this y.2
    exact ⟨t,by rw [← e]; exact h⟩
  have uq {y : Row} {s t : ℝ} (hs : (y,s) ∈ G) (ht : (y,t) ∈ G) (l : s < t) :
      (s : AddCircle (1:ℝ)) = t := by
    have s0 : 0 ≤ s := hs.1.1
    have t1 : t ≤ 1 := ht.1.2
    by_contra ne
    have lt : t < s+1 := by
      rcases lt_or_ge t (s+1) with h | h
      · exact h
      · refine absurd ?_ ne
        have : t = s+1 := by linarith
        rw [this,AddCircle.coe_add_period]
    obtain ⟨z,m,h1,h2⟩ := hit irr le_rfl 0 (show -t < -s by linarith)
    have g1 : (sg y z : ℝ) ≤ s+z*a := (hs.2 z).1
    have g2 : t+z*a ≤ sg y z+1 := (ht.2 z).2
    rw [Nat.cast_one,one_mul,zero_add] at h1 h2
    have i1 : (0:ℝ) < ((-m-sg y z+0 : ℤ) : ℝ)+1 := by push_cast; linarith
    have i2 : ((-m-sg y z : ℤ) : ℝ) < 1 := by push_cast; linarith
    have i3 : (0:ℝ) < ((-m-sg y z : ℤ) : ℝ) := by push_cast; linarith
    have j2 : -m-sg y z < 1 := by exact_mod_cast i2
    have j3 : 0 < -m-sg y z := by exact_mod_cast i3
    omega
  have uq' {y : Row} {s t : ℝ} (hs : (y,s) ∈ G) (ht : (y,t) ∈ G) :
      (s : AddCircle (1:ℝ)) = t := by
    rcases lt_trichotomy s t with h | rfl | h
    · exact uq hs ht h
    · rfl
    · exact (uq ht hs h).symm
  choose θ hθ using ex
  let π (y : Stu a) : AddCircle (1:ℝ) := θ y
  have πc : Continuous π := by
    refine continuous_of_isClosed_graph ?_
    have K : IsCompact ((fun w : Row × ℝ => (w.1,(w.2 : AddCircle (1:ℝ)))) '' G) :=
      Gk.image (continuous_fst.prodMk ((AddCircle.continuous_mk' 1).comp continuous_snd))
    convert K.isClosed.preimage (show Continuous fun w : Stu a × AddCircle (1:ℝ) =>
      (w.1.1,w.2) by fun_prop) using 1
    ext ⟨y,x⟩
    constructor
    · intro h
      have h : π y = x := h
      exact ⟨_,hθ y,by rw [← h]⟩
    · rintro ⟨⟨y',t⟩,h,e⟩
      obtain ⟨rfl,e2⟩ := Prod.ext_iff.1 e
      have e2 : (t : AddCircle (1:ℝ)) = x := e2
      rw [← e2]
      exact uq' (hθ y) h
  have πs (t : ℝ) : π (sp a t) = (t : AddCircle (1:ℝ)) := by
    have := uq' (hθ (sp a t)) (Gs t)
    change ((θ (sp a t) : ℝ) : AddCircle (1:ℝ)) = _
    rw [this,Int.fract,AddCircle.coe_sub]
    have : ((⌊t⌋ : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨⌊t⌋,by simp⟩
    rw [this,sub_zero]
  refine ⟨π,πc,fun x => ?_,πs,fun y => ?_⟩
  · obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨_,πs t⟩
  · refine congrFun (sp_dense.equalizer (πc.comp (SS a).continuous)
      (πc.add continuous_const) ?_) y
    funext t
    change π (SS a (sp a t)) = π (sp a t)+_
    rw [SS_sp,πs,πs,AddCircle.coe_add]
end

end Kol.Fc.Stm
#print axioms Kol.Fc.Stm.stu_i
#print axioms Kol.Fc.Stm.stu_ii
#print axioms Kol.Fc.Stm.stu_rot
