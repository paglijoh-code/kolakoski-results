import RuleOri
import Foundations.Dynamics.Ergodic.Kac

/-! two-copies: the later copies of the word at site 0.

A map `c` gives every sequence its word: the first n letters, or the word of a prefix-free set. The
k-th later copy is the k-th place j ≥ 0 at which the sequence has the same word as at 0. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open scoped Classical in
/-- t_k: the place of the k-th later copy, for the words given by `c`. -/
noncomputable def tm (c : (ℤ → Bool) → List Bool) (k : ℕ) (x : ℤ → Bool) : ℕ :=
  Nat.nth (fun j : ℕ => c (zsh j x) = c x) k

/-- The word of the first n letters. -/
def pw (n : ℕ) (x : ℤ → Bool) : List Bool := wd x 0 n

/-- The word map is measurable. -/
def Cl (c : (ℤ → Bool) → List Bool) : Prop := ∀ w, MeasurableSet {x | c x = w}

/-- The word comes back infinitely often. -/
def Rc (c : (ℤ → Bool) → List Bool) (x : ℤ → Bool) : Prop :=
  {j : ℕ | c (zsh j x) = c x}.Infinite

variable {c : (ℤ → Bool) → List Bool} {x : ℤ → Bool} {η : Law}

lemma cl_pw (n : ℕ) : Cl (pw n) := fun w => (isClopen_wd 0 n (· = w)).isOpen.measurableSet

lemma tm_zero (c : (ℤ → Bool) → List Bool) (x : ℤ → Bool) : tm c 0 x = 0 :=
  Nat.nth_zero_of_zero (by simp)
lemma tm_mem (h : Rc c x) (k : ℕ) : c (zsh (tm c k x) x) = c x :=
  Nat.nth_mem_of_infinite (p := fun j : ℕ => c (zsh j x) = c x) h k
lemma tm_mono (h : Rc c x) : StrictMono fun k => tm c k x :=
  Nat.nth_strictMono (p := fun j : ℕ => c (zsh j x) = c x) h

lemma rc_shift (h : Rc c x) {a : ℕ} (e : c (zsh a x) = c x) : Rc c (zsh a x) := by
  have : (fun j => j+a) '' {j : ℕ | c (zsh j (zsh a x)) = c (zsh a x)} =
      {j : ℕ | c (zsh j x) = c x} \ Set.Iio a := by
    ext m
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨?_,by simp⟩
      change c (zsh ((j+a:ℕ):ℤ) x) = c x
      rw [Nat.cast_add,← zsh_zsh]
      exact (show c _ = c _ from hj).trans e
    · rintro ⟨h1,h2⟩
      have h2 : a ≤ m := not_lt.1 h2
      refine ⟨m-a,?_,Nat.sub_add_cancel h2⟩
      change c (zsh ((m-a:ℕ):ℤ) (zsh a x)) = c (zsh a x)
      rw [zsh_zsh,← Nat.cast_add,Nat.sub_add_cancel h2,e]
      exact h1
  have i := h.sdiff (Set.finite_Iio a)
  rw [← this] at i
  exact i.of_image _

/-- The (k+l)-th copy is the l-th copy seen from the k-th. -/
theorem tm_add (h : Rc c x) (k l : ℕ) : tm c (k+l) x = tm c k x + tm c l (zsh (tm c k x) x) := by
  classical
  have e := tm_mem h k
  have h' := rc_shift h e
  set a := tm c k x with ha
  have m := tm_mem h' l
  set b := tm c l (zsh a x) with hb
  let p : ℕ → Prop := fun j => c (zsh j x) = c x
  have q : p (a+b) := by
    change c (zsh ((a+b:ℕ):ℤ) x) = c x
    rw [Nat.cast_add,add_comm,← zsh_zsh,m,e]
  have n : Nat.count p (a+b) = k+l := by
    rw [Nat.count_add]
    congr 1
    · exact Nat.count_nth_of_infinite (p := p) h k
    · have : (fun j => p (a+j)) = fun j : ℕ => c (zsh j (zsh a x)) = c (zsh a x) := by
        funext j
        change (c (zsh ((a+j:ℕ):ℤ) x) = c x) = _
        rw [Nat.cast_add,add_comm,← zsh_zsh,e]
      simp only [this]
      exact Nat.count_nth_of_infinite h' l
  have := Nat.nth_count q
  rw [n] at this
  exact this

/-- Almost every sequence has infinitely many later copies of its word. -/
theorem ae_rc (hc : Cl c) (h : η ∈ MX) : ∀ᵐ x ∂η, Rc c x := by
  have := MX.prob h
  have r : ∀ᵐ x ∂η, ∀ w, c x = w → ∃ᶠ n : ℕ in atTop, c (zsh n x) = w := by
    refine ae_all_iff.2 fun w => ?_
    filter_upwards [h.2.1.conservative.ae_mem_imp_frequently_image_mem
      (hc w).nullMeasurableSet] with x a e
    simpa only [zsh_one_iterate,Set.mem_ofPred_eq] using a e
  filter_upwards [r] with x a
  exact Nat.frequently_atTop_iff_infinite.1 (a _ rfl)

lemma meas_same (hc : Cl c) (j : ℕ) : MeasurableSet {x | c (zsh j x) = c x} := by
  have : {x | c (zsh j x) = c x} = ⋃ w, (zsh (j:ℤ) ⁻¹' {x | c x = w}) ∩ {x | c x = w} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage]
    exact ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨w,a,b⟩; rw [a,b]⟩
  rw [this]
  exact .iUnion fun w => (measurable_zsh _ (hc w)).inter (hc w)

/-- Number of copies before the place m. -/
noncomputable def ct (c : (ℤ → Bool) → List Bool) (m : ℕ) (x : ℤ → Bool) : ℕ := by
  classical exact Nat.count (fun j : ℕ => c (zsh j x) = c x) m

lemma measurable_ct (hc : Cl c) (m : ℕ) : Measurable (ct c m) := by
  classical
  have : ct c m = fun x => ∑ j ∈ Finset.range m, if c (zsh j x) = c x then 1 else 0 := by
    funext x
    rw [ct,Nat.count_eq_card_filter_range,Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun j _ => Measurable.ite (meas_same hc j) measurable_const measurable_const

theorem measurable_tm (hc : Cl c) (k : ℕ) : Measurable (tm c k) := by
  classical
  refine measurable_to_countable' fun m => ?_
  let A (j : ℕ) : Set (ℤ → Bool) := {x | c (zsh j x) = c x} ∩ {x | ct c j x = k}
  have mA j : MeasurableSet (A j) :=
    (meas_same hc j).inter (measurable_ct hc j (measurableSet_singleton k))
  have f x j (h : x ∈ A j) : tm c k x = j := by
    have := Nat.nth_count (p := fun j : ℕ => c (zsh j x) = c x) h.1
    have e : Nat.count (fun j : ℕ => c (zsh j x) = c x) j = k := by
      have := h.2; change ct c j x = k at this; rw [ct] at this; convert this
    rw [e] at this
    rw [tm]; convert this
  have g x (h : ∀ j, x ∉ A j) : tm c k x = 0 := by
    rw [tm,Nat.nth_eq_zero]
    by_contra no
    push Not at no
    have q (hf : (Set.ofPred fun j : ℕ => c (zsh j x) = c x).Finite) := no.2 hf
    refine h _ ⟨Nat.nth_mem (p := fun j : ℕ => c (zsh j x) = c x) k q,?_⟩
    change ct c _ x = k
    rw [ct]
    exact Nat.count_nth q
  have e : tm c k ⁻¹' {m} = A m ∪ if m = 0 then (⋃ j, A j)ᶜ else ∅ := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union]
    constructor
    · intro h
      by_cases a : ∃ j, x ∈ A j
      · obtain ⟨j,hj⟩ := a
        rw [f x j hj] at h
        exact .inl (h ▸ hj)
      · push Not at a
        rw [g x a] at h
        right
        rw [ite_eq_left h.symm]
        simpa using a
    · rintro (h | h)
      · exact f x m h
      · by_cases z : m = 0
        · rw [ite_eq_left z] at h
          rw [z]
          exact g x fun j hj => h (Set.mem_iUnion.2 ⟨j,hj⟩)
        · rw [ite_eq_right z] at h
          exact absurd h (Set.notMem_empty _)
  rw [e]
  refine (mA m).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion mA).compl
  · exact .empty

/-- R^k: the shift to the k-th later copy; k may depend on the word. -/
noncomputable def Rk (c : (ℤ → Bool) → List Bool) (k : List Bool → ℕ) (x : ℤ → Bool) : ℤ → Bool :=
  zsh (tm c (k (c x)) x) x

lemma measurable_go {f : (ℤ → Bool) → ℕ} (hf : Measurable f) :
    Measurable fun x => zsh (f x) x := by
  intro B hB
  have : (fun x => zsh (f x) x) ⁻¹' B = ⋃ m : ℕ, f ⁻¹' {m} ∩ zsh (m:ℤ) ⁻¹' B := by
    ext x
    simp
  rw [this]
  exact .iUnion fun m => (hf (measurableSet_singleton m)).inter (measurable_zsh _ hB)

lemma measurable_var (hc : Cl c) (k : List Bool → ℕ) : Measurable fun x => tm c (k (c x)) x := by
  intro B hB
  have : (fun x => tm c (k (c x)) x) ⁻¹' B = ⋃ w, {x | c x = w} ∩ tm c (k w) ⁻¹' B := by
    ext x
    simp
  rw [this]
  exact .iUnion fun w => (hc w).inter (measurable_tm hc _ hB)

/-- On the sequences with the word w, the shift to the next copy is the first return map. -/
lemma first_return {w : List Bool} (e : c x = w) (h : Rc c x) :
    inducedMap (zsh 1) {x | c x = w} x = zsh (tm c 1 x) x := by
  have m := tm_mem h 1
  have p : 0 < tm c 1 x := by
    have := tm_mono h zero_lt_one
    change tm c 0 x < tm c 1 x at this
    rwa [tm_zero] at this
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have r : returnTime (zsh 1) {x | c x = w} x = ((n+1:ℕ):ℕ∞) := by
    refine returnTime_eq_succ_iff.2 ⟨fun j hj a => ?_,?_⟩
    · rw [← Function.iterate_succ_apply,zsh_one_iterate] at a
      have a : c (zsh ((j+1:ℕ):ℤ) x) = c x := (show c _ = w from a).trans e.symm
      classical
      have q := Nat.nth_count (p := fun j : ℕ => c (zsh j x) = c x) a
      set i := Nat.count (fun j : ℕ => c (zsh j x) = c x) (j+1)
      have q' : tm c i x = j+1 := by rw [tm]; convert q
      have l : i < 1 := (tm_mono h).lt_iff_lt.1 (by
        change tm c i x < tm c 1 x
        rw [q',hn]; omega)
      rw [Nat.lt_one_iff.1 l,tm_zero] at q'
      omega
    · rw [zsh_one_iterate,← Nat.succ_eq_add_one,← hn]
      exact m.trans e
  rw [inducedMap,r,ENat.toNat_natCast,zsh_one_iterate,← Nat.succ_eq_add_one,← hn]

/-- On the sequences with one word, the shift to the k-th copy preserves the law. -/
theorem word_mp (hc : Cl c) (h : η ∈ MX) (w : List Bool) (k : ℕ) :
    MeasurePreserving (fun x => zsh (tm c k x) x) (η.restrict {x | c x = w})
      (η.restrict {x | c x = w}) := by
  have := MX.prob h
  have rc := ae_restrict_of_ae (s := {x | c x = w}) (ae_rc hc h)
  have me := ae_restrict_mem (μ := η) (hc w)
  have one : MeasurePreserving (fun x => zsh (tm c 1 x) x) (η.restrict {x | c x = w})
      (η.restrict {x | c x = w}) := by
    have a := measurePreserving_inducedMap h.2.1 (hc w)
    refine ⟨measurable_go (measurable_tm hc 1),?_⟩
    refine (Measure.map_congr ?_).trans a.map_eq
    filter_upwards [rc,me] with x r m
    exact (first_return m r).symm
  induction k with
  | zero =>
    simp only [tm_zero,Nat.cast_zero,zsh_zero]
    exact MeasurePreserving.id _
  | succ k ih =>
    have a := one.comp ih
    refine ⟨measurable_go (measurable_tm hc _),?_⟩
    refine (Measure.map_congr ?_).trans a.map_eq
    filter_upwards [rc] with x r
    rw [tm_add r,Nat.cast_add,add_comm,← zsh_zsh]
    rfl

lemma sum_words (hc : Cl c) {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    η E = ∑' w, η (E ∩ {x | c x = w}) := by
  have : E = ⋃ w, E ∩ {x | c x = w} := by ext x; simp
  conv_lhs => rw [this]
  refine measure_iUnion (fun v w n => ?_) fun w => hE.inter (hc w)
  rw [Function.onFun,Set.disjoint_left]
  exact fun x a b => n (a.2.symm.trans b.2)

/-- **The shift to a later copy preserves every invariant law**; the number of the copy may
depend on the word. -/
theorem rk_mp (hc : Cl c) (h : η ∈ MX) (k : List Bool → ℕ) : MeasurePreserving (Rk c k) η η := by
  have m : Measurable (Rk c k) := measurable_go (measurable_var hc k)
  refine ⟨m,Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply m hE,sum_words hc (m hE),sum_words hc hE]
  refine tsum_congr fun w => ?_
  have a := (word_mp hc h w (k w)).measure_preimage hE.nullMeasurableSet
  rw [Measure.restrict_apply (measurable_go (measurable_tm hc _) hE),
    Measure.restrict_apply hE] at a
  rw [← a]
  congr 1
  ext x
  constructor
  · rintro ⟨a,b⟩
    have b : c x = w := b
    refine ⟨?_,b⟩
    have a : zsh (tm c (k (c x)) x) x ∈ E := a
    rwa [b] at a
  · rintro ⟨a,b⟩
    have b : c x = w := b
    refine ⟨?_,b⟩
    change zsh (tm c (k (c x)) x) x ∈ E
    rwa [b]
end Kol.Cp
