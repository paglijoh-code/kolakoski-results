import CycVar
import MixSub
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Analysis.Real.Cardinality

/-! different-means, Theorem 3: two-sided sequences whose words stand in a one-sided sequence.
Minimality, unique ergodicity, derivatives, and the number of closed sets and measures. -/
namespace Kol.Cy
open Finset MeasureTheory
open Kol.MA (Su Su_succ Su_ex IsD ZD Rows Let System MinSys Sh YY YY_system YY_let mem_of_windows
  compact_of measure_ex sh_cont)
variable {x y : ℕ → ℕ} {z u : ℤ → ℕ} {c : ℤ → ℤ} {b n N : ℕ} {p : ℤ} {w : List ℕ} {f : ℝ}

/-- Every word of x comes back within bounded distance. -/
def Recur (x : ℕ → ℕ) : Prop := ∀ a n, ∃ K, ∀ c, ∃ d, c ≤ d ∧ d+n ≤ c+K ∧
  ∀ t < n, x (d+t) = x (a+t)

open Classical in
/-- The word w has the uniform frequency f in x. -/
def WFreq (x : ℕ → ℕ) (w : List ℕ) (f : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a,
  |(((range n).filter fun t => Var.At w x (a+t)).card : ℝ)-f*n| ≤ ε*n

theorem yy_min (two : ∀ n, Let b (x n)) (R : Recur x) : MinSys (YY x) := by
  refine ⟨YY_system two,fun S hS sub => sub.antisymm fun y hy => ?_⟩
  obtain ⟨z,hz⟩ := hS.ne
  refine mem_of_windows hS.closed fun N => ?_
  obtain ⟨a,ha⟩ := hy (-N) (2*N+1)
  obtain ⟨K,hK⟩ := R a (2*N+1)
  obtain ⟨c,hc⟩ := sub hz 0 K
  obtain ⟨d,d1,d2,hd⟩ := hK c
  refine ⟨_,hS.shift z hz ((d:ℤ)-c+N),fun m hm => ?_⟩
  rw [abs_le] at hm
  obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m+N by omega)
  have e1 := hd t (by omega)
  have e2 := ha t (by omega)
  have e3 := hc (d-c+t) (by omega)
  rw [show -(N:ℤ)+(t:ℕ) = m by omega] at e2
  rw [show (0:ℤ)+((d-c+t : ℕ):ℤ) = (d:ℤ)-c+N+m by omega,show c+(d-c+t) = d+t by omega] at e3
  show z _ = _
  rw [e3,e1,e2]

/-- The place p of z begins the word w. -/
def Oc (p : ℤ) (w : List ℕ) : Set (ℤ → ℕ) := {z | ∀ i < w.length, w[i]? = some (z (p+(i:ℕ)))}

lemma oc_meas (p : ℤ) (w : List ℕ) : MeasurableSet (Oc p w) := by
  have : Oc p w = ⋂ i, ⋂ _ : i < w.length, (fun z : ℤ → ℕ => z (p+(i:ℕ))) ⁻¹' {a | w[i]? = some a} := by
    ext z; simp [Oc]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurable_pi_apply (p+(i:ℕ)) (MeasurableSet.of_discrete)

/-- An invariant probability measure on YY x gives a word its frequency in x. -/
lemma oc_real {μ : Measure (ℤ → ℕ)} [IsProbabilityMeasure μ] (h : MeasurePreserving (Sh 1) μ μ)
    (h0 : μ (YY x)ᶜ = 0) (F : WFreq x w f) (p : ℤ) : μ.real (Oc p w) = f := by
  classical
  have s1 : ∀ p, μ.real (Oc (p+1) w) = μ.real (Oc p w) := fun p => by
    have := h.measure_preimage (oc_meas p w).nullMeasurableSet
    rw [Measure.real,Measure.real,← this]
    congr 2
    ext z
    show (∀ i < w.length, _) ↔ ∀ i < w.length, w[i]? = some (z (1+(p+(i:ℕ))))
    refine forall₂_congr fun i _ => ?_
    rw [show 1+(p+(i:ℕ)) = p+1+(i:ℕ) by ring]
  have st : ∀ t : ℕ, μ.real (Oc (p+t) w) = μ.real (Oc p w) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [← ih,← s1 (p+t)]; congr 2; push_cast; ring
  have key : ∀ ε > 0, |μ.real (Oc p w)-f| ≤ ε := by
    intro ε he
    obtain ⟨N,hN⟩ := F ε he
    let g : (ℤ → ℕ) → ℝ := fun z => ∑ t ∈ range (N+1), (Oc (p+(t:ℕ)) w).indicator 1 z
    have ii : ∀ t ∈ range (N+1), Integrable ((Oc (p+(t:ℕ)) w).indicator (1 : (ℤ → ℕ) → ℝ)) μ :=
      fun t _ => (integrable_const (1:ℝ)).indicator (oc_meas _ _)
    have e : ∫ z, (g z-f*(N+1:ℕ)) ∂μ = (N+1:ℕ)*(μ.real (Oc p w)-f) := by
      rw [integral_sub (integrable_finsetSum _ ii) (integrable_const _),integral_finsetSum _ ii,
        integral_const,probReal_univ,one_smul]
      have : ∀ t ∈ range (N+1), ∫ z, (Oc (p+(t:ℕ)) w).indicator (1 : (ℤ → ℕ) → ℝ) z ∂μ =
          μ.real (Oc p w) := fun t _ => by rw [integral_indicator_one (oc_meas _ _),st]
      rw [sum_congr rfl this,sum_const,card_range,nsmul_eq_mul]
      ring
    have ae : ∀ᵐ z ∂μ, ‖g z-f*(N+1:ℕ)‖ ≤ ε*(N+1:ℕ) := by
      have : ∀ᵐ z ∂μ, z ∈ YY x := h0
      filter_upwards [this] with z hz
      obtain ⟨a,ha⟩ := hz p (N+1+w.length)
      have := hN (N+1) (Nat.le_succ N) a
      have e : g z = (((range (N+1)).filter fun t => Var.At w x (a+t)).card : ℝ) := by
        rw [card_filter,Nat.cast_sum]
        refine sum_congr rfl fun t ht => ?_
        have : z ∈ Oc (p+(t:ℕ)) w ↔ Var.At w x (a+t) := by
          refine forall₂_congr fun i hi => ?_
          rw [mem_range] at ht
          have := ha (t+i) (by omega)
          rw [Nat.cast_add,← add_assoc] at this
          rw [this,Nat.add_assoc]
        rw [Set.indicator_apply]
        by_cases q : Var.At w x (a+t) <;> simp [this,q]
      rw [Real.norm_eq_abs,e]; exact this
    have := norm_integral_le_of_norm_le_const ae
    rw [e,probReal_univ,mul_one,Real.norm_eq_abs,abs_mul,Nat.abs_cast,mul_comm ε] at this
    exact le_of_mul_le_mul_left this (by positivity)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε he => by
    rw [zero_add]; exact key ε he))

/-- The window of the length 2N+1 around 0. -/
def win (N : ℕ) (z : ℤ → ℕ) (i : Fin (2*N+1)) : ℕ := z ((i.val:ℤ)-N)

lemma win_meas (N : ℕ) : Measurable (win N) :=
  Measurable.of_eval fun i => measurable_pi_apply ((i.val:ℤ)-N)

lemma win_up {M : ℕ} (h : N ≤ M) (T : Set (Fin (2*N+1) → ℕ)) :
    ∃ T' : Set (Fin (2*M+1) → ℕ), win N ⁻¹' T = win M ⁻¹' T' := by
  refine ⟨{v | (fun i : Fin (2*N+1) => v ⟨i.val+(M-N),by omega⟩) ∈ T},?_⟩
  ext z
  have : (fun i : Fin (2*N+1) => win M z ⟨i.val+(M-N),by omega⟩) = win N z := by
    funext i
    unfold win
    congr 1
    show ((i.val+(M-N) : ℕ):ℤ)-M = _
    omega
  show _ ↔ (fun i : Fin (2*N+1) => win M z ⟨i.val+(M-N),by omega⟩) ∈ T
  rw [this]; rfl

/-- A probability measure is given by its values on the windows. -/
lemma meas_ext {μ ν : Measure (ℤ → ℕ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ N v, μ.real (win N ⁻¹' {v}) = ν.real (win N ⁻¹' {v})) : μ = ν := by
  have e : ∀ N, μ.map (win N) = ν.map (win N) := fun N => by
    refine Measure.ext_of_singleton fun v => ?_
    rw [Measure.map_apply (win_meas N) (measurableSet_singleton v),
      Measure.map_apply (win_meas N) (measurableSet_singleton v)]
    exact (measureReal_eq_measureReal_iff).mp (h N v)
  refine ext_of_generate_finite {s | ∃ N, ∃ T : Set (Fin (2*N+1) → ℕ), s = win N ⁻¹' T} ?_ ?_ ?_
    (by rw [measure_univ,measure_univ])
  · refine le_antisymm (iSup_le fun m => ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro s ⟨t,-,rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨m.natAbs,{v | v ⟨(m+m.natAbs).toNat,by omega⟩ ∈ t},?_⟩
      ext z
      show z m ∈ t ↔ z (((m+m.natAbs).toNat:ℤ)-m.natAbs) ∈ t
      rw [show ((m+m.natAbs).toNat:ℤ)-m.natAbs = m by omega]
    · rintro s ⟨N,T,rfl⟩
      exact win_meas N (MeasurableSet.of_discrete)
  · rintro s ⟨N,T,rfl⟩ t ⟨M,U,rfl⟩ -
    obtain ⟨T',hT⟩ := win_up (Nat.le_add_right N M) T
    obtain ⟨U',hU⟩ := win_up (Nat.le_add_left M N) U
    exact ⟨N+M,T' ∩ U',by rw [hT,hU]; rfl⟩
  · rintro s ⟨N,T,rfl⟩
    have := congrArg (fun m => m T) (e N)
    rwa [Measure.map_apply (win_meas N) (MeasurableSet.of_discrete),
      Measure.map_apply (win_meas N) (MeasurableSet.of_discrete)] at this

lemma win_oc (N : ℕ) (v : Fin (2*N+1) → ℕ) : win N ⁻¹' {v} = Oc (-N) (List.ofFn v) := by
  ext z
  constructor
  · rintro h i hi
    rw [List.length_ofFn] at hi
    have : win N z ⟨i,hi⟩ = v ⟨i,hi⟩ := congrFun h _
    rw [List.getElem?_ofFn,dite_eq_left hi,← this]
    unfold win
    rw [show ((i:ℕ):ℤ)-N = -N+(i:ℕ) by ring]
  · intro h
    refine funext fun i => ?_
    have := h i.val (by rw [List.length_ofFn]; exact i.isLt)
    rw [List.getElem?_ofFn,dite_eq_left i.isLt] at this
    have := Option.some.inj this
    unfold win
    rw [show ((i.val:ℕ):ℤ)-N = -N+(i.val:ℕ) by ring,← this]

/-- The system YY x has exactly one invariant probability measure, and it is ergodic. -/
theorem yy_unique (two : ∀ n, Let b (x n)) (F : ∀ w, ∃ f, WFreq x w f) :
    ∃ μ : Measure (ℤ → ℕ), Ergodic (Sh 1) μ ∧ IsProbabilityMeasure μ ∧ μ (YY x)ᶜ = 0 ∧
      ∀ ν : Measure (ℤ → ℕ), MeasurePreserving (Sh 1) ν ν → IsProbabilityMeasure ν →
        ν (YY x)ᶜ = 0 → ν = μ := by
  have S := YY_system two
  obtain ⟨μ,h,P,h0⟩ := measure_ex S (compact_of S.closed fun _ h => YY_let two h)
  have un : ∀ ν : Measure (ℤ → ℕ), MeasurePreserving (Sh 1) ν ν → IsProbabilityMeasure ν →
      ν (YY x)ᶜ = 0 → ν = μ := fun ν g Q g0 => meas_ext fun N v => by
    obtain ⟨f,hf⟩ := F (List.ofFn v)
    rw [win_oc,oc_real g g0 hf,oc_real h h0 hf]
  refine ⟨μ,⟨h,⟨fun A' mA' inv' => ?_⟩⟩,P,h0,un⟩
  obtain ⟨A,-,mA,eA⟩ := mA'.exists_measurable_superset_ae_eq
  have inv : Sh 1 ⁻¹' A =ᵐ[μ] A :=
    (h.quasiMeasurePreserving.preimage_ae_eq eA).trans (inv'.trans eA.symm)
  rw [Filter.eventuallyEmptyOrUniv_iff']
  refine Or.imp eA.symm.trans eA.symm.trans ?_
  by_cases z : μ A = 0
  · exact Or.inl (measure_eq_zero_iff_ae_notMem.mp z |>.mono fun a ha => by
      simpa using ha)
  refine Or.inr ?_
  have m1 : MeasurePreserving (Sh 1) (μ.restrict A) (μ.restrict A) := by
    have := h.restrict_preimage mA
    rwa [Measure.restrict_congr_set inv] at this
  have Q : IsProbabilityMeasure (ProbabilityTheory.cond μ A) :=
    ProbabilityTheory.cond_isProbabilityMeasure z
  have := un (ProbabilityTheory.cond μ A) (m1.smul_measure _) Q (by
    rw [ProbabilityTheory.cond_apply mA,measure_mono_null Set.inter_subset_right h0,mul_zero])
  have a : μ Aᶜ = 0 := by
    rw [← this,ProbabilityTheory.cond_apply mA,Set.inter_compl_self,measure_empty,mul_zero]
  exact (ae_eq_univ.mpr a)

/-- The derivative of an element of YY x is in YY of the derivative. -/
lemma yy_der (d : IsD x y) (e : ZD z u c) (h : z ∈ YY x) : u ∈ YY y := by
  intro p n
  have mono := e.mono.monotone
  obtain ⟨a,ha⟩ := h (c p-1) ((c (p+n)-c p).toNat+2)
  have ne : x a ≠ x (a+1) := by
    have h0 := ha 0 (by omega)
    have h1 := ha 1 (by omega)
    have s := e.suc (p-1)
    have r := e.run (p-1) (u (p-1)-1) (by have := e.pos (p-1); omega)
    have q := e.ne (p-1)
    have := e.pos (p-1)
    rw [sub_add_cancel] at s q
    rw [show c (p-1)+((u (p-1)-1 : ℕ):ℤ) = c p-1+(0:ℕ) by omega,h0] at r
    rw [show c p-1+(1:ℕ) = c p by omega] at h1
    rw [← h1]
    intro w
    exact q (by rw [← w]; exact r)
  obtain ⟨m,j,hj,em⟩ := Su_ex (fun n => (d n).1) (a+1)
  have j0 : j = 0 := by
    by_contra q
    have e1 := (d m).2.1 j hj
    have e2 := (d m).2.1 (j-1) (by omega)
    rw [← em] at e1
    rw [show Su y m+(j-1) = a by omega] at e2
    exact ne (e2.trans e1.symm)
  have key : ∀ i ≤ n, ((Su y (m+i) : ℕ):ℤ) = a+1+(c (p+i)-c p) ∧ ∀ t < i, u (p+(t:ℕ)) = y (m+t) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨?_,fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      rw [Nat.add_zero,Nat.cast_zero,add_zero]; omega
    | succ i ih =>
      intro hi
      obtain ⟨A,B⟩ := ih (by omega)
      have s := e.suc (p+i)
      have b1 := mono (show p ≤ p+i by omega)
      have b2 := mono (show p+i+1 ≤ p+n by omega)
      have rd : ∀ t ≤ u (p+i), x (Su y (m+i)+t) = z (c (p+i)+(t:ℕ)) := fun t ht => by
        have := ha (1+(c (p+i)-c p).toNat+t) (by omega)
        rw [show c p-1+((1+(c (p+i)-c p).toNat+t : ℕ):ℤ) = c (p+i)+(t:ℕ) by omega] at this
        rw [this]; congr 1; omega
      have r0 := rd 0 (Nat.zero_le _)
      rw [Nat.add_zero,Nat.cast_zero,add_zero] at r0
      have E : u (p+i) = y (m+i) := by
        rcases Nat.lt_trichotomy (u (p+i)) (y (m+i)) with q | q | q
        · have a1 := (d (m+i)).2.1 _ q
          rw [rd _ le_rfl,← s,r0] at a1
          exact absurd a1 (e.ne _)
        · exact q
        · have a1 := (d (m+i)).2.2
          rw [Su_succ,rd _ q.le,r0] at a1
          exact absurd (e.run _ _ q) a1
      refine ⟨?_,fun t ht => ?_⟩
      · rw [← Nat.add_assoc,Su_succ,Nat.cast_succ,← add_assoc,s]
        push_cast
        rw [A,E]; ring
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with q | rfl
        · exact B t q
        · exact E
  exact ⟨m,fun j hj => (key n le_rfl).2 j hj⟩

lemma yy_rows {r : ℕ → ℤ → ℕ} {c : ℕ → ℤ → ℤ} {q : ℕ → ℕ → ℕ} (H : Rows b r c)
    (d : ∀ n, IsD (q n) (q (n+1))) (h : r 0 ∈ YY (q 0)) : ∀ n, r n ∈ YY (q n)
  | 0 => h
  | n+1 => yy_der (d n) (H.der n) (yy_rows H d h n)

/-! Cardinalities. -/
open Cardinal

lemma closed_card (C : Set (Set (ℤ → ℕ))) (h : ∀ Y ∈ C, IsClosed Y) : #C ≤ 𝔠 := by
  let g : C → Set (Σ N : ℕ, Fin (2*N+1) → ℕ) := fun Y => {q | ∃ z ∈ Y.1, win q.1 z = q.2}
  have sub : ∀ Y Y' : C, g Y = g Y' → Y.1 ⊆ Y'.1 := fun Y Y' e z hz => by
    refine mem_of_windows (h _ Y'.2) fun N => ?_
    have : (⟨N,win N z⟩ : Σ N : ℕ, Fin (2*N+1) → ℕ) ∈ g Y := ⟨z,hz,rfl⟩
    rw [e] at this
    obtain ⟨y,hy,q⟩ := this
    refine ⟨y,hy,fun m hm => ?_⟩
    rw [abs_le] at hm
    have := congrFun q ⟨(m+N).toNat,by show _ < 2*N+1; omega⟩
    change y (((m+N).toNat : ℕ)-(N:ℤ)) = z (((m+N).toNat : ℕ)-(N:ℤ)) at this
    rwa [show (((m+N).toNat : ℕ):ℤ)-(N:ℤ) = m by omega] at this
  have inj : Function.Injective g := fun Y Y' e =>
    Subtype.ext ((sub Y Y' e).antisymm (sub Y' Y e.symm))
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_set,← two_power_aleph0]
  exact power_le_power_left two_ne_zero mk_le_aleph0

lemma meas_card (C : Set (Measure (ℤ → ℕ))) (h : ∀ μ ∈ C, IsProbabilityMeasure μ) : #C ≤ 𝔠 := by
  let g : C → (Σ N : ℕ, Fin (2*N+1) → ℕ) → ℝ := fun μ q => μ.1.real (win q.1 ⁻¹' {q.2})
  have inj : Function.Injective g := fun μ ν e => by
    have := h _ μ.2
    have := h _ ν.2
    exact Subtype.ext (meas_ext fun N v => congrFun e ⟨N,v⟩)
  refine (mk_le_of_injective inj).trans ?_
  have a : #(Σ N : ℕ, Fin (2*N+1) → ℕ) ≤ ℵ₀ := mk_le_aleph0
  rw [← power_def,mk_real]
  exact (power_le_power_left continuum_ne_zero a).trans continuum_power_aleph0.le

lemma seq_card {α : Type} {C : Set α} (g : (ℕ → Bool) → α) (h : ∀ e, g e ∈ C)
    (inj : Function.Injective g) : 𝔠 ≤ #C := by
  have : #(ℕ → Bool) = 𝔠 := by simp
  rw [← this]
  exact mk_le_of_injective (f := fun e => (⟨g e,h e⟩ : C)) fun _ _ e =>
    inj (congrArg Subtype.val e)

#print axioms yy_min
#print axioms yy_unique
#print axioms yy_rows
#print axioms closed_card
#print axioms meas_card
#print axioms seq_card
end Kol.Cy
