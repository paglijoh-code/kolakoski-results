import TileCopies
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Real

/-! whole-tile-matching, second part: the consequence when first occurrences have mass zero. -/
namespace Kol.Tile
open Finset Filter Topology MeasureTheory

lemma base_one (x : ℕ) : base 1 x = par x := rfl

/-- A cut with a new key has a parent with a new key. -/
lemma New.par {x : ℕ} (h : New x) : New (par x) := by
  intro y hy e
  have s := slot_cases x
  have l := (RO.P_lt_iff (a := y) (b := Tile.par x)).mpr hy
  obtain ⟨c1,c2⟩ := fk_child e
  obtain q|⟨q,g⟩ := s.2
  · have z : x = P (Tile.par x) := by omega
    exact h (P y) (by omega) (by rw [c1,← z])
  · have z : x = P (Tile.par x)+1 := by omega
    have : k y = true := (Prod.mk.inj e).1.trans g
    exact h (P y+1) (by omega) (by rw [c2 this,← z])

lemma row_total {n d : ℕ} (h : d ≤ n) : ∑ x ∈ range (a d), width (n-d) x = a n := by
  have e := sum_tile (n-d) 0 (a d)
  have z : P^[n-d] 0 = 0 := Function.iterate_fixed P_zero _
  rw [z,Nat.zero_add,Nat.zero_add,← range_eq_Ico] at e
  exact e.trans (a_split h)

lemma a_pos (n : ℕ) : 0 < a n := by
  have := (iter_strict n) (show 0 < 2 by omega)
  unfold a; omega

open Classical in
/-- The bases of row d that lie in some family. -/
noncomputable def covered {ι : Type} (I : Finset ι) (φ : ι → (ℕ → Bool) → ℕ) (d : ℕ) : Finset ℕ :=
  (range (a d)).filter fun x => ∃ c ∈ I, ∃ ε, φ c ε = x

lemma covered_missed {ι : Type} (I : Finset ι) (φ : ι → (ℕ → Bool) → ℕ) {n d : ℕ} (h : d ≤ n) :
    ∑ x ∈ covered I φ d, width (n-d) x+∑ x ∈ missed I φ d, width (n-d) x = a n := by
  classical
  rw [← row_total h]
  unfold covered missed
  exact sum_filter_add_sum_filter_not _ _ _

/-- The conclusion: fixed depths, a constant c and fixed families that keep all their choices. For
late rows they cover the share 1-η, and every tile in them has length at least c·a_n. -/
def LateFamilies (n : ℕ → ℕ) (m : ℕ) (η : ℝ) : Prop :=
  ∃ (δ : ℕ → ℕ) (c : ℝ) (ι : Type) (I : Finset ι) (φ : ι → (ℕ → Bool) → ℕ),
    StrictMono δ ∧ δ 0 = 0 ∧ 0 < c ∧ I.Nonempty ∧ (∀ i ∈ I, Family δ m (φ i)) ∧
    (∀ i ∈ I, ∀ i' ∈ I, ∀ ε ε', φ i ε = φ i' ε' → i = i' ∧ ∀ j < m, ε j = ε' j) ∧
    ∀ᶠ j in atTop, δ m ≤ n j ∧
      (∀ i ∈ I, ∀ ε, c*a (n j) ≤ width (n j-δ m) (φ i ε)) ∧
      (1-η)*a (n j) ≤ ∑ x ∈ covered I φ (δ m), (width (n j-δ m) x : ℝ)

open Classical in
/-- The consequence, with the limiting shares L d x of the tiles. -/
theorem late_families {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {L : ℕ → ℕ → ℝ}
    (hL : ∀ d, ∀ x < a d, Tendsto (fun j => (width (n j-d) x : ℝ)/a (n j)) atTop (𝓝 (L d x)))
    (hB : Tendsto (fun d => ∑ x ∈ (range (a d)).filter New, L d x) atTop (𝓝 0))
    {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) : LateFamilies n m η := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have step : ∀ s, ∃ t, s < t ∧ (a s : ℝ)*∑ x ∈ (range (a t)).filter New, L t x < η/(3*m) := by
    intro s
    have T := hB.const_mul (a s : ℝ)
    rw [mul_zero] at T
    obtain ⟨t,h1,h2⟩ := ((eventually_gt_atTop s).and
      (T.eventually_lt_const (show (0 : ℝ) < η/(3*m) by positivity))).exists
    exact ⟨t,h1,h2⟩
  choose f f1 f2 using step
  let δ : ℕ → ℕ := fun i => f^[i] 0
  have ds : ∀ i, δ (i+1) = f (δ i) := fun i => Function.iterate_succ_apply' f i 0
  have mono : StrictMono δ := strictMono_nat_of_lt_succ fun i => by rw [ds]; exact f1 _
  obtain ⟨ι,I,φ,F,inj,cov⟩ := copies mono rfl m
  set D := δ m with hD
  have ap : ∀ j, (0 : ℝ) < a (n j) := fun j => by exact_mod_cast a_pos _
  have L0 : ∀ x < a D, 0 ≤ L D x := fun x hx =>
    ge_of_tendsto' (hL D x hx) fun j => by positivity
  have same : ∀ i ∈ I, ∀ ε, L D (φ i ε) = L D (φ i fun _ => false) := by
    intro i hi ε
    refine tendsto_nhds_unique (hL D _ ((F i hi).lt ε)) ?_
    have := hL D _ ((F i hi).lt fun _ => false)
    refine this.congr fun j => ?_
    rw [(family_words (F i hi) (n j-D) (fun _ => false) ε).1]
  let I' := I.filter fun i => 0 < L D (φ i fun _ => false)
  let Z := (range (a D)).filter fun x => L D x = 0
  have I'I : ∀ i ∈ I', i ∈ I := fun i hi => (mem_filter.mp hi).1
  have miss : missed I' φ D ⊆ missed I φ D ∪ Z := by
    intro x hx
    obtain ⟨x1,x2⟩ := mem_filter.mp hx
    rw [mem_union]
    by_cases q : ∃ c ∈ I, ∃ ε, φ c ε = x
    · right
      obtain ⟨c,hc,ε,rfl⟩ := q
      refine mem_filter.mpr ⟨x1,?_⟩
      by_contra ne
      have pos := lt_of_le_of_ne (L0 _ (mem_range.mp x1)) (Ne.symm ne)
      rw [same c hc] at pos
      exact x2 ⟨c,mem_filter.mpr ⟨hc,pos⟩,ε,rfl⟩
    · exact .inl (mem_filter.mpr ⟨x1,q⟩)
  -- the lost share is small in the limit
  have lim : Tendsto (fun j => ∑ i ∈ range m, (a (δ i) : ℝ)*
        ∑ x ∈ (range (a (δ (i+1)))).filter New, (width (n j-δ (i+1)) x : ℝ)/a (n j)
        +∑ x ∈ Z, (width (n j-D) x : ℝ)/a (n j)) atTop
      (𝓝 (∑ i ∈ range m, (a (δ i) : ℝ)*∑ x ∈ (range (a (δ (i+1)))).filter New, L (δ (i+1)) x
        +∑ x ∈ Z, L D x)) :=
    (tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun x hx =>
      hL _ x (mem_range.mp (mem_filter.mp hx).1)).const_mul _).add
      (tendsto_finsetSum _ fun x hx => hL _ x (mem_range.mp (mem_filter.mp hx).1))
  have small : ∑ i ∈ range m, (a (δ i) : ℝ)*∑ x ∈ (range (a (δ (i+1)))).filter New, L (δ (i+1)) x
      +∑ x ∈ Z, L D x < η := by
    have z : ∑ x ∈ Z, L D x = 0 := sum_eq_zero fun x hx => (mem_filter.mp hx).2
    have b : ∑ i ∈ range m, (a (δ i) : ℝ)*∑ x ∈ (range (a (δ (i+1)))).filter New, L (δ (i+1)) x ≤
        ∑ _i ∈ range m, η/(3*m) := sum_le_sum fun i _ => by
      rw [ds i]; exact (f2 (δ i)).le
    rw [sum_const,card_range,nsmul_eq_mul] at b
    have e : (m : ℝ)*(η/(3*m)) = η/3 := by field_simp
    rw [z]; linarith
  have good : ∀ᶠ j in atTop, D ≤ n j ∧
      (1-η)*a (n j) ≤ ∑ x ∈ covered I' φ D, (width (n j-D) x : ℝ) := by
    filter_upwards [hn.eventually_ge_atTop D,lim.eventually_lt_const small] with j j1 j2
    refine ⟨j1,?_⟩
    have c1 := cov (n j) j1
    have c2 : ∑ x ∈ missed I' φ D, width (n j-D) x ≤
        ∑ x ∈ missed I φ D, width (n j-D) x+∑ x ∈ Z, width (n j-D) x :=
      (sum_le_sum_of_subset miss).trans (sum_union_inter (s₁ := missed I φ D) (s₂ := Z)
        (f := fun x => width (n j-D) x) ▸ Nat.le_add_right _ _)
    have c3 := covered_missed I' φ j1
    have c4 : ∑ x ∈ missed I' φ D, width (n j-D) x ≤
        ∑ i ∈ range m, a (δ i)*newMass (n j) (δ (i+1))+∑ x ∈ Z, width (n j-D) x := by omega
    have c5 : (∑ i ∈ range m, a (δ i)*newMass (n j) (δ (i+1))+∑ x ∈ Z, width (n j-D) x : ℕ) <
        η*a (n j) := by
      have e : ((∑ i ∈ range m, a (δ i)*newMass (n j) (δ (i+1))+∑ x ∈ Z, width (n j-D) x : ℕ) : ℝ) =
          (∑ i ∈ range m, (a (δ i) : ℝ)*
            ∑ x ∈ (range (a (δ (i+1)))).filter New, (width (n j-δ (i+1)) x : ℝ)/a (n j)
            +∑ x ∈ Z, (width (n j-D) x : ℝ)/a (n j))*a (n j) := by
        unfold newMass
        push_cast
        rw [add_mul,sum_mul,sum_mul]
        congr 1
        · refine sum_congr rfl fun i _ => ?_
          rw [mul_assoc,sum_mul]
          congr 1
          exact sum_congr rfl fun x _ => (div_mul_cancel₀ _ (ap j).ne').symm
        · exact sum_congr rfl fun x _ => (div_mul_cancel₀ _ (ap j).ne').symm
      rw [e]
      exact mul_lt_mul_of_pos_right j2 (ap j)
    have c6 : ((∑ x ∈ missed I' φ D, width (n j-D) x : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr c4
    have c7 : ((∑ x ∈ covered I' φ D, width (n j-D) x : ℕ) : ℝ)+
        (∑ x ∈ missed I' φ D, width (n j-D) x : ℕ) = a (n j) := by exact_mod_cast c3
    rw [Nat.cast_sum] at c7
    linarith
  have ne : I'.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro q
    obtain ⟨j,_,j2⟩ := good.exists
    have : covered I' φ D = ∅ := by
      unfold covered
      rw [filter_eq_empty_iff]
      rintro x _ ⟨c,hc,_⟩
      rw [q] at hc
      exact notMem_empty c hc
    rw [this,sum_empty] at j2
    have := mul_pos (sub_pos.mpr h1) (ap j)
    linarith
  obtain ⟨i₀,i1,i2⟩ := exists_min_image I' (fun i => L D (φ i fun _ => false)) ne
  have p0 := (mem_filter.mp i1).2
  set c := L D (φ i₀ fun _ => false)/2 with hc
  have wide : ∀ᶠ j in atTop, ∀ i ∈ I', c < (width (n j-D) (φ i fun _ => false) : ℝ)/a (n j) := by
    rw [eventually_all_finset]
    intro i hi
    have := i2 i hi
    exact (hL D _ ((F i (I'I i hi)).lt _)).eventually_const_lt (by linarith)
  refine ⟨δ,c,ι,I',φ,mono,rfl,by positivity,ne,fun i hi => F i (I'I i hi),
    fun i hi i' hi' => inj i (I'I i hi) i' (I'I i' hi'),?_⟩
  filter_upwards [good,wide] with j j1 j2
  refine ⟨j1.1,fun i hi ε => ?_,j1.2⟩
  rw [(family_words (F i (I'I i hi)) (n j-D) ε fun _ => false).1]
  exact ((lt_div_iff₀ (ap j)).mp (j2 i hi)).le

/-- ν is the limiting law of the ancestral path of a uniform site of row n j: ω d is the ancestor
in row d. -/
structure PathLaw (n : ℕ → ℕ) (ν : Measure (ℕ → ℕ)) : Prop where
  path : ∀ᵐ ω ∂ν, ∀ d, ω d < a d ∧ par (ω (d+1)) = ω d
  lim : ∀ d, ∀ x < a d, Tendsto (fun j => (width (n j-d) x : ℝ)/a (n j)) atTop
    (𝓝 (ν.real {ω | ω d = x}))

open Classical in
/-- The share of new keys in row d tends to ν(B). -/
theorem new_share {n : ℕ → ℕ} {ν : Measure (ℕ → ℕ)} [IsProbabilityMeasure ν] (h : PathLaw n ν) :
    Tendsto (fun d => ∑ x ∈ (range (a d)).filter New, ν.real {ω | ω d = x}) atTop
      (𝓝 (ν.real {ω | ∀ d, New (ω d)})) := by
  have me : ∀ d (A : Set ℕ), MeasurableSet {ω : ℕ → ℕ | ω d ∈ A} := fun d A =>
    measurable_pi_apply d (MeasurableSet.of_discrete (s := A))
  let B : ℕ → Set (ℕ → ℕ) := fun d => {ω | ∀ i ≤ d, New (ω i)}
  have mB : ∀ d, MeasurableSet (B d) := by
    intro d
    have : B d = ⋂ i, ⋂ (_ : i ≤ d), {ω | ω i ∈ {x | New x}} := by
      ext ω; simp only [B,Set.mem_iInter]; rfl
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => me i _
  have anti : Antitone B := fun i j hij ω hω l hl => hω l (hl.trans hij)
  have T := tendsto_measure_iInter_atTop (μ := ν) (fun d => (mB d).nullMeasurableSet) anti
    ⟨0,measure_ne_top _ _⟩
  have all : ⋂ d, B d = {ω | ∀ d, New (ω d)} := by
    ext ω
    simp only [B,Set.mem_iInter]
    exact ⟨fun h d => h d d le_rfl,fun h _ i _ => h i⟩
  rw [all] at T
  have T' := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp T
  refine T'.congr fun d => ?_
  change ν.real (B d) = _
  have e1 : ν.real (B d) = ν.real (⋃ x ∈ (range (a d)).filter New, {ω : ℕ → ℕ | ω d = x}) := by
    refine measureReal_congr ?_
    filter_upwards [h.path] with ω hω
    change (∀ i ≤ d, New (ω i)) ↔ ω ∈ ⋃ x ∈ (range (a d)).filter New, {ω : ℕ → ℕ | ω d = x}
    simp only [Set.mem_iUnion,mem_filter,mem_range]
    constructor
    · intro q
      exact ⟨ω d,⟨(hω d).1,q d le_rfl⟩,rfl⟩
    · rintro ⟨x,⟨_,hx⟩,q⟩ i hi
      have q : ω d = x := q
      rw [← q] at hx
      have down : ∀ e, New (ω (i+e)) → New (ω i) := by
        intro e
        induction e with
        | zero => exact id
        | succ e ih =>
          intro g
          have g := New.par g
          rw [show par (ω (i+(e+1))) = ω (i+e) from (hω (i+e)).2] at g
          exact ih g
      exact down (d-i) (by rwa [Nat.add_sub_cancel' hi])
  rw [e1]
  refine measureReal_biUnion_finset ?_ fun x _ => me d {x}
  intro x _ y _ ne
  exact Set.disjoint_left.mpr fun ω h1 h2 => ne (Eq.trans (Eq.symm h1) h2)

/-- The consequence as stated in the note. -/
theorem consequence {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : Measure (ℕ → ℕ)}
    [IsProbabilityMeasure ν] (h : PathLaw n ν) (hB : ν {ω | ∀ d, New (ω d)} = 0)
    {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) : LateFamilies n m η := by
  classical
  refine late_families hn h.lim ?_ hm h0 h1
  have := new_share h
  rwa [measureReal_def,hB,ENNReal.toReal_zero] at this

end Kol.Tile

#print axioms Kol.Tile.late_families
#print axioms Kol.Tile.new_share
#print axioms Kol.Tile.consequence
