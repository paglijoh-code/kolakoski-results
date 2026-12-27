import MixSpace
import MixBound
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.Topology.Instances.Nat

/-! mixed-alphabets: X as a compact space, minimality in terms of words, Theorem 2(c),
§3 (v) and Theorem 4(b). -/
namespace Kol.MA
open Filter MeasureTheory
variable {b k n m D : ℕ} {p q i j : ℤ} {z y : ℤ → ℕ}

/-- A set of sequences is closed if it holds every sequence that its elements agree with on
every window around 0. -/
lemma closed_of {S : Set (ℤ → ℕ)}
    (h : ∀ z, (∀ N : ℕ, ∃ y ∈ S, ∀ m : ℤ, |m| ≤ N → y m = z m) → z ∈ S) : IsClosed S := by
  refine isClosed_of_closure_subset fun z hz => h z fun N => ?_
  have o : IsOpen (Set.pi (Set.Icc (-(N:ℤ)) N) fun m => ({z m} : Set ℕ)) :=
    isOpen_set_pi (Set.finite_Icc _ _) fun m _ => isOpen_discrete _
  obtain ⟨y,a,b⟩ := mem_closure_iff.mp hz _ o fun m _ => rfl
  exact ⟨y,b,fun m hm => a m (abs_le.mp hm)⟩

/-- An element of a closed set agrees on every window with … -/
lemma mem_of_windows {S : Set (ℤ → ℕ)} (hS : IsClosed S)
    (h : ∀ N : ℕ, ∃ y ∈ S, ∀ m : ℤ, |m| ≤ N → y m = z m) : z ∈ S := by
  rw [← hS.closure_eq,mem_closure_iff]
  intro o ho hz
  obtain ⟨I,u,hu,sub⟩ := isOpen_pi_iff.mp ho z hz
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ m ∈ I, |m| ≤ N :=
    ⟨I.sup Int.natAbs,fun m hm => by
      have := Finset.le_sup (f := Int.natAbs) hm
      rw [abs_le]; omega⟩
  obtain ⟨y,hy,e⟩ := h N
  exact ⟨y,sub fun m hm => by rw [e m (hN m hm)]; exact (hu m hm).2,hy⟩

theorem XX_closed (b1 : 1 < b) : IsClosed (XX b) := closed_of fun z h => X_lim b1 fun N => by
  obtain ⟨y,hy,e⟩ := h N
  exact ⟨y,hy,0,fun m hm => by rw [zero_add]; exact e m hm⟩

lemma compact_of {S : Set (ℤ → ℕ)} (hS : IsClosed S) (h : ∀ z ∈ S, ∀ n, Let b (z n)) :
    IsCompact S :=
  (isCompact_univ_pi fun _ : ℤ => (let_finite b).isCompact).of_isClosed_subset hS
    fun z hz n _ => h z hz n

theorem XX_compact (b1 : 1 < b) : IsCompact (XX b) :=
  compact_of (XX_closed b1) fun _ h => XX_let h

/-- A subsystem: a nonempty closed set that every shift maps into itself. -/
structure System (S : Set (ℤ → ℕ)) : Prop where
  ne : S.Nonempty
  closed : IsClosed S
  shift : ∀ z ∈ S, ∀ p, Sh p z ∈ S

theorem XX_system (b1 : 1 < b) : System (XX b) :=
  ⟨⟨_,zeta_mem b1⟩,XX_closed b1,fun _ h p => XX_shift b1 h p⟩

/-- X is minimal if and only if every word of an element of X stands in every element. -/
theorem min_iff (b1 : 1 < b) : Min b ↔ ∀ S, System S → S ⊆ XX b → S = XX b := by
  constructor
  · intro h S hS sub
    refine sub.antisymm fun y hy => mem_of_windows hS.closed fun N => ?_
    obtain ⟨z,hz⟩ := hS.ne
    obtain ⟨q,hq⟩ := h y hy z (sub hz) (-N) (2*N+1)
    refine ⟨_,hS.shift z hz (q+N),fun m hm => ?_⟩
    rw [abs_le] at hm
    have := hq (m+N).toNat (by omega)
    rw [show q+((m+N).toNat : ℤ) = q+N+m by omega,show -(N:ℤ)+((m+N).toNat : ℤ) = m by omega]
      at this
    exact this
  · intro h y hy z hz p n
    let S : Set (ℤ → ℕ) := {x | x ∈ XX b ∧ ∀ p n, Has z x p n}
    have : S = XX b := h S ⟨⟨z,hz,fun p n => ⟨p,fun _ _ => rfl⟩⟩,closed_of fun x hx => ?_,
      fun x hx p => ⟨XX_shift b1 hx.1 p,fun q n => ?_⟩⟩ fun x hx => hx.1
    · rw [← this] at hy; exact hy.2 p n
    · refine ⟨mem_of_windows (XX_closed b1) fun N => ?_,fun p n => ?_⟩
      · obtain ⟨y,hy,e⟩ := hx N; exact ⟨y,hy.1,e⟩
      · obtain ⟨y,hy,e⟩ := hx (p.natAbs+n)
        obtain ⟨q,hq⟩ := hy.2 p n
        exact ⟨q,fun j hj => by rw [hq j hj]; exact e _ (by rw [abs_le]; omega)⟩
    · obtain ⟨s,hs⟩ := hx.2 (p+q) n
      exact ⟨s,fun j hj => by rw [hs j hj,add_assoc]; rfl⟩

/-- A subsystem without a smaller subsystem. -/
def MinSys (Y : Set (ℤ → ℕ)) : Prop := System Y ∧ ∀ S, System S → S ⊆ Y → S = Y

lemma minsys_ex {S : Set (ℤ → ℕ)} (h : System S) (hc : IsCompact S) : ∃ Y ⊆ S, MinSys Y := by
  have chain : ∀ C ⊆ {Y | System Y ∧ Y ⊆ S}, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ lb ∈ {Y | System Y ∧ Y ⊆ S}, ∀ s ∈ C, lb ⊆ s := by
    intro C hC ch ne
    obtain ⟨T,hT⟩ := ne
    have : Nonempty C := ⟨⟨T,hT⟩⟩
    refine ⟨⋂₀ C,⟨⟨?_,isClosed_sInter fun U hU => (hC hU).1.closed,fun z hz p U hU =>
      (hC hU).1.shift z (hz U hU) p⟩,(Set.sInter_subset_of_mem hT).trans (hC hT).2⟩,
      fun U hU => Set.sInter_subset_of_mem hU⟩
    exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (fun U hU V hV => (ch.total hU hV).elim (fun w => ⟨U,hU,subset_rfl,w⟩)
        fun w => ⟨V,hV,w,subset_rfl⟩) (fun U hU => (hC hU).1.ne)
      (fun U hU => hc.of_isClosed_subset (hC hU).1.closed (hC hU).2) fun U hU => (hC hU).1.closed
  obtain ⟨Y,sub,m⟩ := zorn_superset_nonempty _ chain S ⟨h,subset_rfl⟩
  exact ⟨Y,sub,m.prop.1,fun T hT le => le.antisymm (m.le_of_le ⟨hT,le.trans sub⟩ le)⟩

/-- Claim (2) in the proof of Theorem 3. -/
theorem claim_two (b1 : 1 < b) (h : ¬ Min b) :
    ∃ Y ⊆ XX b, MinSys Y ∧ (fun z n => bar b (z n)) '' Y ≠ Y := by
  by_contra! H
  refine h fun y hy z hz p n => ?_
  induction n using Nat.strong_induction_on generalizing y z p with
  | _ n ih =>
  rcases Nat.lt_or_ge n 2 with n2 | n2
  · exact has_letter b1 hz hy p n2
  let S : Set (ℤ → ℕ) := {x | x ∈ XX b ∧ ∀ p n, Has z x p n}
  have hS : System S := by
    refine ⟨⟨z,hz,fun p n => ⟨p,fun _ _ => rfl⟩⟩,closed_of fun x hx => ⟨?_,fun p n => ?_⟩,
      fun x hx p => ⟨XX_shift b1 hx.1 p,fun q n => ?_⟩⟩
    · refine mem_of_windows (XX_closed b1) fun N => ?_
      obtain ⟨y,hy,e⟩ := hx N; exact ⟨y,hy.1,e⟩
    · obtain ⟨y,hy,e⟩ := hx (p.natAbs+n)
      obtain ⟨q,hq⟩ := hy.2 p n
      exact ⟨q,fun j hj => by rw [hq j hj]; exact e _ (by rw [abs_le]; omega)⟩
    · obtain ⟨s,hs⟩ := hx.2 (p+q) n
      exact ⟨s,fun j hj => by rw [hs j hj,add_assoc]; rfl⟩
  obtain ⟨Y,sub,hY⟩ := minsys_ex hS ((XX_compact b1).of_isClosed_subset hS.closed fun _ h => h.1)
  obtain ⟨v,hv⟩ := hY.1.ne
  have e := H Y (fun x hx => (sub hx).1) hY
  have hv' : (fun n => bar b (v n)) ∈ Y := by rw [← e]; exact ⟨v,hv,rfl⟩
  rcases has_or (sub hv).1 hy p n2 ih with u | u
  · exact u.trans fun q => (sub hv).2 q n
  · exact u.trans fun q => (sub hv').2 q n

/-! The system of a one-sided sequence. -/

/-- The two-sided sequences all of whose words stand in x. -/
def YY (x : ℕ → ℕ) : Set (ℤ → ℕ) :=
  {z | ∀ (p : ℤ) (n : ℕ), ∃ a, ∀ j < n, z (p+(j:ℕ)) = x (a+j)}

lemma YY_system {x : ℕ → ℕ} (two : ∀ n, Let b (x n)) : System (YY x) := by
  refine ⟨?_,closed_of fun z h p n => ?_,fun z h p q n => ?_⟩
  · choose z _ hz using fun m : ℤ => pick (hyperfilter ℕ) (let_finite b)
      (f := fun n : ℕ => x (n+m).toNat) fun n => two _
    refine ⟨z,fun p n => ?_⟩
    have big : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), p.natAbs ≤ N :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
    have all : ∀ᶠ N : ℕ in (hyperfilter ℕ : Filter ℕ),
        ∀ j ∈ Finset.range n, x ((N:ℤ)+(p+(j:ℕ))).toNat = z (p+(j:ℕ)) :=
      (Filter.eventually_all_finset _).mpr fun j _ => hz _
    obtain ⟨N,g,e⟩ := (big.and all).exists
    refine ⟨((N:ℤ)+p).toNat,fun j hj => ?_⟩
    rw [← e j (Finset.mem_range.mpr hj)]
    congr 1; omega
  · obtain ⟨y,hy,e⟩ := h (p.natAbs+n)
    obtain ⟨a,ha⟩ := hy p n
    exact ⟨a,fun j hj => by rw [← ha j hj]; exact (e _ (by rw [abs_le]; omega)).symm⟩
  · obtain ⟨a,ha⟩ := h (p+q) n
    exact ⟨a,fun j hj => by rw [← ha j hj,add_assoc]; rfl⟩

lemma YY_let {x : ℕ → ℕ} (two : ∀ n, Let b (x n)) (h : z ∈ YY x) (n : ℤ) : Let b (z n) := by
  obtain ⟨a,ha⟩ := h n 1
  have := ha 0 Nat.zero_lt_one
  rw [Nat.cast_zero,add_zero] at this
  rw [this]; exact two _

lemma YY_sub (b1 : 1 < b) {x : ℕ → ℕ} (h : Smooth b x) : YY x ⊆ XX b := by
  obtain ⟨r,rfl,two,der⟩ := h
  obtain ⟨R,c,H,e,-⟩ := embed b1 two der
  refine fun z hz => X_lim b1 fun N => ?_
  obtain ⟨a,ha⟩ := hz (-N) (2*N+1)
  refine ⟨R 0,⟨R,c,H,rfl⟩,a+N,fun m hm => ?_⟩
  rw [abs_le] at hm
  have := ha (m+N).toNat (by omega)
  rw [show -(N:ℤ)+((m+N).toNat : ℤ) = m by omega,← e] at this
  rw [this]; congr 1; omega

/-- The letter b has the frequency f in z, uniformly in the place. -/
def ZFreq (b : ℕ) (z : ℤ → ℕ) (f : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ l ≥ N, ∀ a : ℤ,
  |(((Finset.range l).filter fun j : ℕ => z (a+(j:ℕ)) = b).card : ℝ)-f*l| ≤ ε*l

lemma YY_freq {x : ℕ → ℕ} {f : ℝ} (F : UFreq b x f) (h : z ∈ YY x) : ZFreq b z f :=
    fun ε he => by
  obtain ⟨N,hN⟩ := F ε he
  refine ⟨N,fun l hl a => ?_⟩
  obtain ⟨e,h⟩ := h a l
  have := hN l hl e
  rwa [Finset.filter_congr (q := fun j => x (e+j) = b) fun j hj => by
    rw [h j (Finset.mem_range.mp hj)]]

lemma ZFreq.unique {f g : ℝ} (F : ZFreq b z f) (G : ZFreq b z g) : f = g :=
  UFreq.unique (x := fun n => z n) (fun ε he => by
    obtain ⟨N,h⟩ := F ε he
    exact ⟨N,fun l hl a => by have := h l hl a; push_cast; exact this⟩) fun ε he => by
    obtain ⟨N,h⟩ := G ε he
    exact ⟨N,fun l hl a => by have := h l hl a; push_cast; exact this⟩

lemma sh_cont (p : ℤ) : Continuous (Sh p) := continuous_pi fun m => continuous_apply (p+m)

/-- Every compact subsystem has an invariant probability measure. -/
lemma measure_ex {S : Set (ℤ → ℕ)} (h : System S) (hc : IsCompact S) :
    ∃ μ : Measure (ℤ → ℕ), MeasurePreserving (Sh 1) μ μ ∧ IsProbabilityMeasure μ ∧ μ Sᶜ = 0 := by
  obtain ⟨μ,a,-,b,s⟩ :=
    exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant hc h.ne
      (sh_cont 1).continuousOn (fun z hz => h.shift z hz 1) (sh_cont 1).measurable
  refine ⟨μ,a,b,measure_mono_null (Set.compl_subset_compl.mpr s) ?_⟩
  exact Measure.measure_compl_support

/-- Theorem 2(c). -/
theorem theorem_two_c (hk : 1 ≤ k) : ∃ S T : Set (ℤ → ℕ), System S ∧ System T ∧
    S ⊆ XX (8*k) ∧ T ⊆ XX (8*k) ∧ Disjoint S T ∧
    (∀ z ∈ S, ZFreq (8*k) z (fb hk)) ∧ (∀ z ∈ T, ZFreq (8*k) z (1-fb hk)) ∧ ¬ Min (8*k) ∧
    ∃ μ ν : Measure (ℤ → ℕ), μ ≠ ν ∧ MeasurePreserving (Sh 1) μ μ ∧ MeasurePreserving (Sh 1) ν ν ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ (XX (8*k))ᶜ = 0 ∧ ν (XX (8*k))ᶜ = 0 := by
  have b1 : 1 < 8*k := by omega
  obtain ⟨sm,G,big,-,-⟩ := theorem_two hk
  have two (n : ℕ) : Let (8*k) (xs k n) := lt_two k _
  have two' (n : ℕ) : Let (8*k) (bar (8*k) (xs k n)) := let_bar _
  have S := YY_system two
  have T := YY_system two'
  have s := YY_sub b1 (x_smooth hk)
  have t := YY_sub b1 sm
  have F := x_freq hk
  have dis : Disjoint (YY (xs k)) (YY fun n => bar (8*k) (xs k n)) :=
    Set.disjoint_left.mpr fun z a b => by
      have := (YY_freq F a).unique (YY_freq G b)
      linarith
  obtain ⟨μ,μ1,μ2,μ3⟩ := measure_ex S (compact_of S.closed fun _ h => YY_let two h)
  obtain ⟨ν,ν1,ν2,ν3⟩ := measure_ex T (compact_of T.closed fun _ h => YY_let two' h)
  refine ⟨_,_,S,T,s,t,dis,fun z h => YY_freq F h,fun z h => YY_freq G h,fun h => ?_,μ,ν,?_,
    μ1,ν1,μ2,ν2,measure_mono_null (Set.compl_subset_compl.mpr s) μ3,
    measure_mono_null (Set.compl_subset_compl.mpr t) ν3⟩
  · have e := (min_iff b1).mp h
    have a := e _ S s
    have b := e _ T t
    obtain ⟨z,hz⟩ := S.ne
    exact Set.disjoint_left.mp dis hz (by rw [b,← a]; exact hz)
  · rintro rfl
    have : μ Set.univ ≤ μ (YY (xs k))ᶜ+μ (YY fun n => bar (8*k) (xs k n))ᶜ := by
      refine (measure_mono fun z _ => ?_).trans (measure_union_le _ _)
      by_cases w : z ∈ YY (xs k)
      · exact Or.inr (Set.disjoint_left.mp dis w)
      · exact Or.inl w
    rw [μ3,ν3,add_zero,measure_univ] at this
    exact absurd this (by norm_num)

#print axioms XX_compact
#print axioms min_iff
#print axioms claim_two
#print axioms theorem_two_c
end Kol.MA
