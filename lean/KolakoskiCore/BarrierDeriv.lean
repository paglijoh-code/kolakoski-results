import KolakoskiCore.BarrierThm
import KolakoskiCore.OMHull

/-!
# barrier-theorem, Lemma 1: prefix limits are closed under the derivative

Published note `results/structure/barrier-theorem/NOTE.md` (kolakoski-results), §1.

`W` is a word as in `Z`: the alternating run expansion of `Y = ΔW`, with `Y` and `W` different on
a set of density zero. `V x` is the set of prefix limits of `W`, that is, the weak limit points of
the empirical measures along the shift orbit of a two-sided padding `x` of `W`.

* `V_eq`: `V` does not depend on the padding;
* `V_subset_MX` (**d**): `V(W) ⊆ inv(X)`; in particular the runs have length at most `2`;
* `palm_mem_V` (**a**): `Dμ ∈ V(W)`, where `Dμ = Aμ / μ(B)` is `TT.Palm μ`;
* `A_le` (**b**): `Aμ ≤ μ` as measures, where `Aμ` is the run-start measure `μ|_B` pushed forward
  by the two-sided run-length map `Dz`;
* `exists_preimage` (**c**): every `μ ∈ V(W)` is `Dν` for some `ν ∈ V(W)`.

Also `U_iff_uniform` (§0: `U` is uniform balance of long factors of `X`), and `barrier_delta`, the
Theorem with `Z` stated through the literal run-length word `ΔW` (`IsDelta`).
-/

namespace Kol.BD

open Kol List MeasureTheory Filter Topology Set SymbolicDynamics Kol.TT Kol.BL
open scoped Classical

/-! ### Empirical measures -/

/-- The empirical measure of `x, Sx, …, S^N x`. -/
noncomputable def em (x : ℤ → Bool) (N : ℕ) : ProbabilityMeasure (ℤ → Bool) :=
  (empiricalMeasure TwoSided.shift x N).toProbabilityMeasure

/-- The prefix limits. -/
def V (x : ℤ → Bool) : Set (Measure (ℤ → Bool)) :=
  {μ | ∃ ν : ProbabilityMeasure (ℤ → Bool), (ν : Measure (ℤ → Bool)) = μ ∧
    MapClusterPt ν atTop (em x)}

lemma em_real (x : ℤ → Bool) (N : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (em x N : Measure (ℤ → Bool)).real S =
      (((Finset.range (N + 1)).filter fun i : ℕ => zsh i x ∈ S).card : ℝ) / (N + 1 : ℕ) := by
  have h1 : (em x N : Measure (ℤ → Bool)).real S =
      ∫ y, S.indicator (1 : (ℤ → Bool) → ℝ) y ∂(empiricalMeasure TwoSided.shift x N) := by
    rw [integral_indicator_one hS]; simp [em]
  have h2 : ∀ i : ℕ, TwoSided.shift^[i] x = zsh i x := fun i => by
    rw [← zsh_one_iterate]; rfl
  rw [h1, integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ), birkhoffAverage, birkhoffSum,
    smul_eq_mul, div_eq_inv_mul, ← Finset.sum_boole]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2]; simp [Set.indicator]

lemma tendsto_real {ι : Type*} {L : Filter ι} {μs : ι → ProbabilityMeasure (ℤ → Bool)}
    {ν : ProbabilityMeasure (ℤ → Bool)} (h : Tendsto μs L (𝓝 ν)) {S : Set (ℤ → Bool)}
    (hS : IsClopen S) :
    Tendsto (fun i => (μs i : Measure (ℤ → Bool)).real S) L
      (𝓝 ((ν : Measure (ℤ → Bool)).real S)) :=
  (NNReal.continuous_coe.tendsto _).comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h hS)

lemma V_iff {x : ℤ → Bool} {ν : ProbabilityMeasure (ℤ → Bool)} :
    (ν : Measure (ℤ → Bool)) ∈ V x ↔
      ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ Tendsto (em x) U (𝓝 ν) := by
  rw [← mapClusterPt_iff_ultrafilter]
  constructor
  · rintro ⟨ν', h, h'⟩
    rwa [← ProbabilityMeasure.toMeasure_injective h]
  · exact fun h => ⟨ν, rfl, h⟩

lemma V_inv {x : ℤ → Bool} {μ : Measure (ℤ → Bool)} (h : μ ∈ V x) :
    MeasurePreserving TwoSided.shift μ μ := by
  obtain ⟨ν, rfl, h⟩ := h
  exact TwoSided.measurePreserving_shift_of_mapClusterPt x h

/-- Two invariant probability measures that agree on the cylinders at `0` are equal. -/
lemma ext_zero {μ ν : Measure (ℤ → Bool)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving TwoSided.shift μ μ) (hν : MeasurePreserving TwoSided.shift ν ν)
    (h : ∀ (n : ℕ) (v : Fin n → Bool),
      μ.real (TwoSided.segCylinder 0 v) = ν.real (TwoSided.segCylinder 0 v)) : μ = ν := by
  refine TwoSided.ext_of_segCylinder fun a n v => ?_
  rw [TwoSided.measure_segCylinder_of_measurePreserving hμ,
    TwoSided.measure_segCylinder_of_measurePreserving hν]
  exact (measureReal_eq_measureReal_iff).mp (h n v)

/-- If the empirical masses of the cylinders at `0` along `U` tend to those of an invariant
probability measure `μ`, then `μ` is the weak limit along `U`. -/
lemma tendsto_of_zero {x : ℤ → Bool} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {μ : Measure (ℤ → Bool)} [hμp : IsProbabilityMeasure μ]
    (hμ : MeasurePreserving TwoSided.shift μ μ)
    (h : ∀ (n : ℕ) (v : Fin n → Bool),
      Tendsto (fun N => (em x N : Measure (ℤ → Bool)).real (TwoSided.segCylinder 0 v)) U
        (𝓝 (μ.real (TwoSided.segCylinder 0 v)))) :
    Tendsto (em x) U (𝓝 ⟨μ, hμp⟩) := by
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (em x)) (by simp)
  have hν' : Tendsto (em x) U (𝓝 ν) := hν
  have hV : (ν : Measure (ℤ → Bool)) ∈ V x := V_iff.mpr ⟨U, hU, hν'⟩
  have e0 : (ν : Measure (ℤ → Bool)) = μ := ext_zero (V_inv hV) hμ fun n v =>
    tendsto_nhds_unique (tendsto_real hν' (TwoSided.isClopen_segCylinder 0 v)) (h n v)
  have e : ν = ⟨μ, hμp⟩ := ProbabilityMeasure.toMeasure_injective e0
  rwa [← e]

/-! ### Counting words -/

/-- Occurrences of the word `v` in `Z` starting in `[0, m)`. -/
noncomputable def cnt (Z : ℕ → Bool) {n : ℕ} (v : Fin n → Bool) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun j => ∀ k : Fin n, Z (j + k) = v k).card

lemma cnt_mono (Z : ℕ → Bool) {n : ℕ} (v : Fin n → Bool) {m m' : ℕ} (h : m ≤ m') :
    cnt Z v m ≤ cnt Z v m' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma cnt_zero (Z : ℕ → Bool) (v : Fin 0 → Bool) (m : ℕ) : cnt Z v m = m := by
  simp [cnt]

/-- `x` pads `W`. -/
def Pads (x : ℤ → Bool) (W : ℕ → Bool) : Prop := ∀ n : ℕ, x n = W n

lemma em_cyl {x : ℤ → Bool} {W : ℕ → Bool} (hx : Pads x W) {n : ℕ} (v : Fin n → Bool) (N : ℕ) :
    (em x N : Measure (ℤ → Bool)).real (TwoSided.segCylinder 0 v) =
      (cnt W v (N + 1) : ℝ) / (N + 1 : ℕ) := by
  rw [em_real x N (TwoSided.measurableSet_segCylinder 0 v), cnt]
  congr 3
  refine Finset.filter_congr fun i _ => ?_
  rw [TwoSided.mem_segCylinder]
  refine forall_congr' fun k => ?_
  rw [zsh_apply, zero_add, ← hx, add_comm (k : ℤ)]; push_cast; rfl

/-- **The prefix limits do not depend on the padding.** -/
theorem V_eq {x x' : ℤ → Bool} {W : ℕ → Bool} (hx : Pads x W) (hx' : Pads x' W) : V x = V x' := by
  have key : ∀ {x x' : ℤ → Bool}, Pads x W → Pads x' W → V x ⊆ V x' := by
    rintro x x' hx hx' _ ⟨ν, rfl, h⟩
    have hV : (ν : Measure (ℤ → Bool)) ∈ V x := ⟨ν, rfl, h⟩
    obtain ⟨U, hU, hν⟩ := V_iff.mp hV
    refine V_iff.mpr ⟨U, hU, tendsto_of_zero (μ := (ν : Measure (ℤ → Bool)))
      (hμp := ν.2) hU (V_inv hV) fun n v => ?_⟩
    simp only [em_cyl hx']
    have := tendsto_real hν (TwoSided.isClopen_segCylinder 0 v)
    simpa only [em_cyl hx] using this
  exact (key hx hx').antisymm (key hx' hx)

section Word

variable {W Y : ℕ → Bool} {c : Bool} {x : ℤ → Bool}

/-! ### (d) -/

/-- **Lemma 1(d).** Every prefix limit of `W` is an invariant measure on `X`. -/
theorem V_subset_MX (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m))
    (hdef : Dens0 fun i => Y i ≠ W i) (hx : Pads x W) : V x ⊆ MX := by
  rintro _ ⟨ν, rfl, h⟩
  have hV : (ν : Measure (ℤ → Bool)) ∈ V x := ⟨ν, rfl, h⟩
  obtain ⟨U, hU, hν⟩ := V_iff.mp hV
  have hinv := V_inv hV
  refine ⟨inferInstance, hinv, ?_⟩
  have e : TT.Xsᶜ = ⋃ (a : ℤ) (n : ℕ), TwoSided.seg a n ⁻¹' TT.badW n := by
    ext x; simp only [TT.Xs, TT.badW, mem_compl_iff, Set.mem_ofPred_eq, not_forall, mem_iUnion,
      mem_preimage]; rfl
  have h0 : ∀ n, (ν : Measure (ℤ → Bool)) (TwoSided.seg 0 n ⁻¹' TT.badW n) = 0 := by
    intro n
    have hc : IsClopen (TwoSided.seg 0 n ⁻¹' TT.badW n : Set (ℤ → Bool)) :=
      (isClopen_discrete _).preimage (continuous_pi fun i => continuous_apply (0 + (i : ℤ)))
    have h1 := tendsto_real hν hc
    have h2 : Tendsto (fun N => (em x N : Measure (ℤ → Bool)).real
        (TwoSided.seg 0 n ⁻¹' TT.badW n)) atTop (𝓝 0) := by
      refine ((tendsto_add_atTop_iff_nat 1).mpr (dens0_bad hE hdef n)).congr fun N => ?_
      rw [em_real x N hc.isOpen.measurableSet]
      congr 3
      refine Finset.filter_congr fun i _ => ?_
      simp only [mem_preimage, TT.badW, Set.mem_ofPred_eq]
      rw [← ofFn_eq_win]
      have : (fun k : Fin n => W (i + k)) = TwoSided.seg 0 n (zsh i x) := by
        funext k
        simp only [TwoSided.seg]
        rw [zsh_apply, zero_add, ← hx, add_comm (k : ℤ)]; push_cast; rfl
      rw [this]
    exact (measureReal_eq_zero_iff).mp (tendsto_nhds_unique h1 (h2.mono_left hU))
  rw [e]
  refine measure_iUnion_null fun a => measure_iUnion_null fun n => ?_
  rw [TwoSided.measure_seg_preimage]
  simp_rw [TwoSided.measure_segCylinder_of_measurePreserving hinv a]
  rw [← TwoSided.measure_seg_preimage]
  exact h0 n

/-! ### Reading runs -/

lemma P_succ (Y : ℕ → Bool) (j : ℕ) : BL.P Y (j + 1) = BL.P Y j + val (Y j) := by
  rw [P_add]; simp [win, valsum]

lemma W_run (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m)) (j : ℕ) :
    (W (BL.P Y j) = W (BL.P Y j + 1) ↔ Y j = true) ∧ W (BL.P Y (j + 1)) ≠ W (BL.P Y j) := by
  have h := block hE j 2
  have e : win Y j 2 = [Y j, Y (j + 1)] := by simp [win, List.range_succ]
  rw [e] at h
  rw [P_succ]
  revert h
  cases Y j <;> cases Y (j + 1) <;> cases (c ^^ j.bodd) <;>
    simp +contextual [win, valsum, val, E, List.range_succ]

/-- The padding by alternating letters: a run starts at `0`, and no run is longer than `2`. -/
def pad (W : ℕ → Bool) : ℤ → Bool
  | Int.ofNat n => W n
  | Int.negSucc n => (W 0 ^^ !n.bodd)

lemma pads_pad (W : ℕ → Bool) : Pads (pad W) W := fun _ => rfl

lemma noTri_W (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m)) (i : ℕ) :
    ¬ (W i = W (i + 1) ∧ W (i + 1) = W (i + 2)) := by
  rintro ⟨h1, h2⟩
  have h := SS_infix (cover hE i 3) (SS0_E _ _) 0 le_rfl 3
  rw [show win W i 3 = [W i, W (i + 1), W (i + 2)] by simp [win, List.range_succ], ← h2, ← h1] at h
  have := h (by cases W i <;> decide)
  omega

lemma noTri_pad (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m)) : NoTri (pad W) := by
  intro z
  rcases z with n | n
  · exact noTri_W hE n
  · rintro ⟨h1, h2⟩
    rcases n with _ | n
    · have e : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
      rw [e] at h1
      simp [pad] at h1
    · have e : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [e] at h1
      simp only [pad, Nat.bodd_succ] at h1
      revert h1; cases W 0 <;> cases n.bodd <;> simp

lemma isRS_pad (W : ℕ → Bool) : IsRS (pad W) 0 := by
  have e : (0 : ℤ) - 1 = Int.negSucc 0 := rfl
  rw [IsRS, e]
  change (W 0 ^^ !Nat.bodd 0) ≠ W 0
  cases W 0 <;> simp

lemma rs_pad (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m)) (j : ℕ) :
    rs (pad W) j = BL.P Y j ∧ Dz (pad W) j = Y j := by
  have hN := noTri_pad hE
  have h0 := isRS_pad W
  have hD : ∀ j : ℕ, rs (pad W) j = BL.P Y j → Dz (pad W) j = Y j := by
    intro j h
    have h1 := (W_run hE j).1
    have e1 : pad W (BL.P Y j : ℤ) = W (BL.P Y j) := pads_pad W _
    have e2 : pad W ((BL.P Y j : ℤ) + 1) = W (BL.P Y j + 1) := pads_pad W (BL.P Y j + 1)
    rw [Dz, h, e1, e2]
    simp [h1]
  have hr : rs (pad W) j = BL.P Y j := by
    induction j with
    | zero => simp [BL.P, win, valsum]
    | succ j ih => push_cast; rw [rs_succ_eq hN h0, ih, hD j ih, P_succ]; push_cast; rfl
  exact ⟨hr, hD j hr⟩

/-- `zsh i x` starts a run whose run lengths read `v` iff `i` is the start of a run `j` of `W`
with `Y[j, j+n) = v`. -/
lemma mem_G_iff (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m)) {n : ℕ} (v : Fin n → Bool)
    (i : ℕ) : zsh i (pad W) ∈ Bs ∩ Dz ⁻¹' TwoSided.segCylinder 0 v ↔
      ∃ j : ℕ, i = BL.P Y j ∧ ∀ k : Fin n, Y (j + k) = v k := by
  have hN := noTri_pad hE
  have h0 := isRS_pad W
  have hv : ∀ j : ℕ, zsh (BL.P Y j : ℕ) (pad W) ∈ Dz ⁻¹' TwoSided.segCylinder 0 v ↔
      ∀ k : Fin n, Y (j + k) = v k := by
    intro j
    rw [mem_preimage, ← (rs_pad hE j).1, Dz_shift hN h0, TwoSided.mem_segCylinder]
    refine forall_congr' fun k => ?_
    rw [zsh_apply, ← (rs_pad hE (j + k)).2, zero_add, add_comm (k : ℤ)]; push_cast; rfl
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : IsRS (pad W) i := by simpa using isRS_zsh.mp (mem_Bs_iff.mp h1)
    obtain ⟨j, -, hj⟩ := exists_rs_of_isRS hN h0 h3 (by omega) (i + 1) (by
      rw [(rs_pad hE (i + 1)).1]; have := BL.le_P Y (i + 1); omega)
    rw [(rs_pad hE j).1] at hj
    obtain rfl : i = BL.P Y j := by exact_mod_cast hj
    exact ⟨j, rfl, (hv j).mp h2⟩
  · rintro ⟨j, rfl, hj⟩
    refine ⟨mem_Bs_iff.mpr (isRS_zsh.mpr ?_), (hv j).mpr hj⟩
    rw [zero_add, ← (rs_pad hE j).1]; exact isRS_rs hN h0 j

lemma P_strictMono (Y : ℕ → Bool) : StrictMono (BL.P Y) := strictMono_nat_of_lt_succ fun j => by
  rw [P_succ]; have : 1 ≤ val (Y j) := by cases Y j <;> simp [val]
  omega

lemma P_le_iff (Y : ℕ → Bool) (j N : ℕ) : BL.P Y j ≤ N ↔ j ≤ ridx Y N := by
  constructor
  · intro h
    by_contra hc
    have := (P_strictMono Y).monotone (show ridx Y N + 1 ≤ j by omega)
    have := lt_P_ridx_succ Y N
    omega
  · exact fun h => ((P_strictMono Y).monotone h).trans (P_ridx_le Y N)

/-- Counting run starts in a prefix of `W` reads a prefix of `Y`. -/
lemma em_G (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m)) {n : ℕ} (v : Fin n → Bool) (N : ℕ) :
    (em (pad W) N : Measure (ℤ → Bool)).real (Bs ∩ Dz ⁻¹' TwoSided.segCylinder 0 v) =
      (cnt Y v (ridx Y N + 1) : ℝ) / (N + 1 : ℕ) := by
  rw [em_real _ N (measurableSet_Bs.inter
    (measurable_Dz (TwoSided.measurableSet_segCylinder 0 v))), cnt]
  congr 2
  symm
  refine Finset.card_bij (fun j _ => BL.P Y j) (fun j hj => ?_)
    (fun a _ b _ h => (P_strictMono Y).injective h) (fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨Nat.lt_succ_of_le ((P_le_iff Y j N).mpr (by omega)), (mem_G_iff hE v _).mpr ⟨j, rfl, hj.2⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨j, rfl, hj⟩ := (mem_G_iff hE v _).mp hi.2
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((P_le_iff Y j N).mp (by omega)), hj⟩

lemma ridx_tendsto (Y : ℕ → Bool) : Tendsto (ridx Y) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨BL.P Y b, fun N hN => (P_le_iff Y b N).mp hN⟩

lemma ridx_P (Y : ℕ → Bool) (m : ℕ) : ridx Y (BL.P Y (m + 1) - 1) = m := by
  have h1 := P_strictMono Y (Nat.lt_succ_self m)
  refine le_antisymm ?_ ((P_le_iff Y m _).mp (by simp only [Nat.succ_eq_add_one] at h1; omega))
  by_contra hc
  have := (P_le_iff Y (m + 1) (BL.P Y (m + 1) - 1)).mpr (by omega)
  simp only [Nat.succ_eq_add_one] at h1; omega

/-- Replacing `Y` by `W` changes the counts by `o(N)`. -/
lemma cnt_sub (hdef : Dens0 fun i => Y i ≠ W i) {n : ℕ} (v : Fin n → Bool) :
    Tendsto (fun N : ℕ => ((cnt Y v (ridx Y N + 1) : ℝ) - cnt W v (ridx Y N + 1)) / (N + 1 : ℕ))
      atTop (𝓝 0) := by
  set D : ℕ → ℕ := fun m => ((Finset.range m).filter fun j => ∃ t < n, Y (j + t) ≠ W (j + t)).card
  have hD : Dens0 fun j => ∃ t < n, Y (j + t) ≠ W (j + t) :=
    dens0_of_le n 0 (n * n) hdef hdef fun N => by
      have := card_window_le (fun d => Y d ≠ W d) N n
      have : (D N : ℝ) ≤ ((n * (((Finset.range N).filter fun i => Y i ≠ W i).card + n) : ℕ) : ℝ) :=
        by exact_mod_cast this
      push_cast at this
      exact this.trans (le_of_eq (by ring))
  have hle : ∀ m, |(cnt Y v m : ℝ) - cnt W v m| ≤ D m := by
    have key : ∀ (Z Z' : ℕ → Bool) (m : ℕ), cnt Z v m ≤ cnt Z' v m +
        ((Finset.range m).filter fun j => ∃ t < n, Z (j + t) ≠ Z' (j + t)).card := by
      intro Z Z' m
      refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hj ⊢
      by_cases hb : ∃ t < n, Z (j + t) ≠ Z' (j + t)
      · exact Or.inr ⟨hj.1, hb⟩
      · push Not at hb
        exact Or.inl ⟨hj.1, fun k => by rw [← hb k k.2]; exact hj.2 k⟩
    intro m
    have h1 := key Y W m
    have h2 := key W Y m
    simp only [ne_comm (a := W _)] at h2
    have h1' : (cnt Y v m : ℝ) ≤ cnt W v m + D m := by exact_mod_cast h1
    have h2' : (cnt W v m : ℝ) ≤ cnt Y v m + D m := by exact_mod_cast h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine squeeze_zero_norm (fun N => ?_) ((tendsto_add_atTop_iff_nat 1).mpr hD)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N + 1 : ℕ))]
  refine div_le_div_of_nonneg_right ((hle _).trans ?_) (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_mono (Nat.succ_le_succ (ridx_le Y N))))

lemma isClopen_G {n : ℕ} (v : Fin n → Bool) :
    IsClopen (Bs ∩ Dz ⁻¹' TwoSided.segCylinder 0 v) :=
  OM.isClopen_Bs.inter ((TwoSided.isClopen_segCylinder 0 v).preimage OM.continuous_Dz)

/-- Along `U`, the occurrences of `v` in the prefix of `W` of length `ridx Y N + 1` have the
density `μ(B ∩ D⁻¹[v])` relative to `N`. -/
lemma tendsto_cnt (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m))
    (hdef : Dens0 fun i => Y i ≠ W i) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {ν : ProbabilityMeasure (ℤ → Bool)} (hν : Tendsto (em (pad W)) U (𝓝 ν)) {n : ℕ}
    (v : Fin n → Bool) :
    Tendsto (fun N : ℕ => (cnt W v (ridx Y N + 1) : ℝ) / (N + 1 : ℕ)) U
      (𝓝 ((ν : Measure (ℤ → Bool)).real (Bs ∩ Dz ⁻¹' TwoSided.segCylinder 0 v))) := by
  have h := (tendsto_real hν (isClopen_G v)).sub ((cnt_sub hdef v).mono_left hU)
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  rw [em_G hE]; ring

lemma G_zero (v : Fin 0 → Bool) : Bs ∩ Dz ⁻¹' TwoSided.segCylinder 0 v = Bs := by
  ext y; simp [TwoSided.mem_segCylinder]

/-- **The derivative of a prefix limit is the prefix limit along the run counts.** -/
lemma tendsto_palm (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m))
    (hdef : Dens0 fun i => Y i ≠ W i) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {ν : ProbabilityMeasure (ℤ → Bool)} (hν : Tendsto (em (pad W)) U (𝓝 ν)) :
    ∃ h : IsProbabilityMeasure (Palm (ν : Measure (ℤ → Bool))),
      Tendsto (em (pad W)) (U.map (ridx Y)) (𝓝 ⟨Palm ν, h⟩) := by
  have hM : (ν : Measure (ℤ → Bool)) ∈ MX :=
    V_subset_MX hE hdef (pads_pad W) (V_iff.mpr ⟨U, hU, hν⟩)
  have hP := MX.palm_mem hM
  have hprob := MX.prob hP
  refine ⟨hprob, tendsto_of_zero (U := U.map (ridx Y)) ?_ hP.2.1 fun n v => ?_⟩
  · exact (ridx_tendsto Y).mono_left hU
  · rw [Ultrafilter.coe_map, tendsto_map'_iff]
    have hB : (ν : Measure (ℤ → Bool)).real Bs ≠ 0 := by
      rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨MX.Bs_pos hM, measure_ne_top _ _⟩
    have h1 := tendsto_cnt hE hdef hU hν v
    have h2 := tendsto_cnt hE hdef hU hν (Fin.elim0 : Fin 0 → Bool)
    rw [G_zero] at h2
    have h3 := h1.div h2 hB
    have e : (Palm (ν : Measure (ℤ → Bool))).real (TwoSided.segCylinder 0 v) =
        (ν : Measure (ℤ → Bool)).real (Bs ∩ Dz ⁻¹' TwoSided.segCylinder 0 v) /
          (ν : Measure (ℤ → Bool)).real Bs := by
      rw [measureReal_def, Palm_apply _ (TwoSided.measurableSet_segCylinder 0 v),
        ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]; rfl
    rw [e]
    refine h3.congr fun N => ?_
    simp only [Function.comp_apply, Pi.div_apply]
    rw [em_cyl (pads_pad W), cnt_zero]
    have : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : ((ridx Y N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

/-- **Lemma 1(a).** `Dμ ∈ V(W)` for `μ ∈ V(W)`. -/
theorem palm_mem_V (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m))
    (hdef : Dens0 fun i => Y i ≠ W i) (hx : Pads x W) {μ : Measure (ℤ → Bool)} (hμ : μ ∈ V x) :
    Palm μ ∈ V x := by
  rw [V_eq hx (pads_pad W)] at hμ ⊢
  obtain ⟨ν, rfl, h⟩ := hμ
  obtain ⟨U, hU, hν⟩ := V_iff.mp (⟨ν, rfl, h⟩ : (ν : Measure (ℤ → Bool)) ∈ V (pad W))
  obtain ⟨hp, ht⟩ := tendsto_palm hE hdef hU hν
  exact V_iff.mpr ⟨U.map (ridx Y), (ridx_tendsto Y).mono_left hU, ht⟩

/-- **Lemma 1(c).** Every `μ ∈ V(W)` is `Dν` for some `ν ∈ V(W)`. -/
theorem exists_preimage (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m))
    (hdef : Dens0 fun i => Y i ≠ W i) (hx : Pads x W) {μ : Measure (ℤ → Bool)} (hμ : μ ∈ V x) :
    ∃ ν ∈ V x, Palm ν = μ := by
  rw [V_eq hx (pads_pad W)] at hμ ⊢
  obtain ⟨μ, rfl, h⟩ := hμ
  obtain ⟨U, hU, hμ⟩ := V_iff.mp (⟨μ, rfl, h⟩ : (μ : Measure (ℤ → Bool)) ∈ V (pad W))
  set g : ℕ → ℕ := fun m => BL.P Y (m + 1) - 1
  have hg : Tendsto g atTop atTop := tendsto_atTop_mono (fun m => by
    have := BL.le_P Y (m + 1); simp only [g, id]; omega) tendsto_id
  have hU' : ((U.map g : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := hg.mono_left hU
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds ((U.map g).map (em (pad W))) (by simp)
  have hν' : Tendsto (em (pad W)) (U.map g : Ultrafilter ℕ) (𝓝 ν) := hν
  obtain ⟨hp, ht⟩ := tendsto_palm hE hdef hU' hν'
  refine ⟨ν, V_iff.mpr ⟨_, hU', hν'⟩, ?_⟩
  have e : (U.map g).map (ridx Y) = U := by
    rw [Ultrafilter.map_map, show ridx Y ∘ g = id from funext (ridx_P Y), Ultrafilter.map_id]
  rw [e] at ht
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht hμ)

/-- The operator `A`: the run-start measure `μ|_B`, read through the run lengths. -/
noncomputable def A (μ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) := (μ.restrict Bs).map Dz

/-- `Dμ = Aμ / μ(B)`. -/
lemma palm_eq (μ : Measure (ℤ → Bool)) : Palm μ = (μ Bs)⁻¹ • A μ := rfl

/-- **Lemma 1(b).** `Aμ ≤ μ` for `μ ∈ V(W)`. -/
theorem A_le (hE : ∀ m, win W 0 (BL.P Y m) = E c (win Y 0 m))
    (hdef : Dens0 fun i => Y i ≠ W i) (hx : Pads x W) {μ : Measure (ℤ → Bool)} (hμ : μ ∈ V x) :
    A μ ≤ μ := by
  have hM := V_subset_MX hE hdef hx hμ
  rw [V_eq hx (pads_pad W)] at hμ
  obtain ⟨ν, rfl, h⟩ := hμ
  obtain ⟨U, hU, hν⟩ := V_iff.mp (⟨ν, rfl, h⟩ : (ν : Measure (ℤ → Bool)) ∈ V (pad W))
  have hinv : MeasurePreserving TwoSided.shift (ν : Measure (ℤ → Bool)) ν := hM.2.1
  have hP := MX.palm_mem hM
  have hprob := MX.prob hP
  have hPinv : MeasurePreserving TwoSided.shift (Palm (ν : Measure (ℤ → Bool))) (Palm ν) := hP.2.1
  have eA : A (ν : Measure (ℤ → Bool)) = (ν : Measure (ℤ → Bool)) Bs • Palm ν := by
    rw [palm_eq, smul_smul, ENNReal.mul_inv_cancel (MX.Bs_pos hM) (measure_ne_top _ _), one_smul]
  refine TwoSided.le_of_forall_segCylinder_le fun a n v => ?_
  have h0 : A (ν : Measure (ℤ → Bool)) (TwoSided.segCylinder a v) =
      A (ν : Measure (ℤ → Bool)) (TwoSided.segCylinder 0 v) := by
    rw [eA, smul_apply, smul_apply,
      TwoSided.measure_segCylinder_of_measurePreserving hPinv]
  rw [h0, TwoSided.measure_segCylinder_of_measurePreserving hinv, A,
    Measure.map_apply measurable_Dz (TwoSided.measurableSet_segCylinder 0 v),
    Measure.restrict_apply (measurable_Dz (TwoSided.measurableSet_segCylinder 0 v)), inter_comm]
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  refine le_of_tendsto_of_tendsto' (tendsto_cnt hE hdef hU hν v)
    (tendsto_real hν (TwoSided.isClopen_segCylinder 0 v)) fun N => ?_
  rw [em_cyl (pads_pad W)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast cnt_mono W v (Nat.succ_le_succ (ridx_le Y N))

end Word

/-! ### The uniform form of `U` -/

/-- Limit points of empirical measures of length tending to infinity, along varying orbits, are
shift-invariant. -/
lemma inv_of_varying {X : ℕ → ℤ → Bool} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {ν : ProbabilityMeasure (ℤ → Bool)}
    (hν : Tendsto (fun k => em (X k) (N k)) U (𝓝 ν)) :
    MeasurePreserving TwoSided.shift (ν : Measure (ℤ → Bool)) ν := by
  refine TwoSided.measurePreserving_shift_iff.mpr fun a n w => ?_
  rw [← measureReal_eq_measureReal_iff]
  have h1 := (tendsto_real hν (TwoSided.isClopen_segCylinder (a + 1) w)).sub
    (tendsto_real hν (TwoSided.isClopen_segCylinder a w))
  refine sub_eq_zero.mp (tendsto_nhds_unique h1 (Tendsto.mono_left ?_ hU))
  have h0 : Tendsto (fun k => 1 / ((N k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
  refine squeeze_zero_norm (fun k => ?_) h0
  set f : ℕ → ℝ := fun i => if zsh i (X k) ∈ TwoSided.segCylinder a w then 1 else 0 with hf
  have e1 : ∀ i : ℕ, zsh i (X k) ∈ TwoSided.segCylinder (a + 1) w ↔
      zsh (i + 1 : ℕ) (X k) ∈ TwoSided.segCylinder a w := fun i => by
    simp only [TwoSided.mem_segCylinder, zsh_apply]
    refine forall_congr' fun j => ?_
    rw [show a + 1 + (j : ℤ) + i = a + j + (i + 1 : ℕ) by push_cast; ring]
  rw [em_real _ _ (TwoSided.measurableSet_segCylinder _ w),
    em_real _ _ (TwoSided.measurableSet_segCylinder _ w), ← sub_div]
  have e2 : ((((Finset.range (N k + 1)).filter fun i : ℕ =>
        zsh i (X k) ∈ TwoSided.segCylinder (a + 1) w).card : ℝ) -
      ((Finset.range (N k + 1)).filter fun i : ℕ =>
        zsh i (X k) ∈ TwoSided.segCylinder a w).card) = f (N k + 1) - f 0 := by
    rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_range_sub, Finset.sum_sub_distrib]
    simp only [hf, e1]
  rw [e2, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N k + 1 : ℕ))]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [hf]
  split_ifs <;> norm_num

lemma valsum_wd (x : ℤ → Bool) (n : ℕ) :
    (valsum (wd x 0 (n + 1)) : ℝ) / (n + 1 : ℕ) =
      1 + (em x n : Measure (ℤ → Bool)).real {y | y 0 = true} := by
  have hc : ∀ m : ℕ, (wd x 0 m).count true =
      ((Finset.range m).filter fun i : ℕ => zsh i x ∈ {y : ℤ → Bool | y 0 = true}).card := by
    intro m
    induction m with
    | zero => simp [wd]
    | succ m ih =>
      rw [wd_succ, count_append, ih, Finset.range_add_one, Finset.filter_insert]
      by_cases h : x m = true <;> simp [h, zsh_apply]
  have e : (em x n : Measure (ℤ → Bool)).real {y | y 0 = true} =
      ((wd x 0 (n + 1)).count true : ℝ) / (n + 1 : ℕ) := by
    rw [em_real x n (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const), hc]
    congr!
  rw [e, valsum_eq, length_wd]
  have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at this ⊢
  field_simp

/-- **§0, the uniform form of `U`.** Every `μ ∈ inv(X)` has mean letter `3/2` iff the letter means
of the factors of length `n` of the points of `X` tend to `3/2` uniformly. -/
theorem U_iff_uniform : (∀ μ ∈ MX, freq μ = 1 / 2) ↔
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ Xs, ∀ a : ℤ,
      |(valsum (wd x a n) : ℝ) / n - 3 / 2| < ε := by
  constructor
  · intro hU
    by_contra hc
    push Not at hc
    obtain ⟨ε, hε, hc⟩ := hc
    have hc' : ∀ k : ℕ, ∃ x ∈ Xs, ∃ n ≥ k, ε ≤ |(valsum (wd x 0 (n + 1)) : ℝ) / (n + 1 : ℕ) - 3 / 2| := by
      intro k
      obtain ⟨n, hn, x, hx, a, h⟩ := hc (k + 1)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      exact ⟨zsh a x, zsh_mem_Xs hx a, m, by omega, by rwa [wd_zsh, zero_add]⟩
    choose X hX N hN hb using hc'
    have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
    set U : Ultrafilter ℕ := Ultrafilter.of atTop
    have hUt : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds
      (U.map fun k => em (X k) (N k)) (by simp)
    have hν' : Tendsto (fun k => em (X k) (N k)) U (𝓝 ν) := hν
    have hM : (ν : Measure (ℤ → Bool)) ∈ MX := by
      refine ⟨inferInstance, inv_of_varying hNt hUt hν', ?_⟩
      have e : TT.Xsᶜ = ⋃ (a : ℤ) (n : ℕ), TwoSided.seg a n ⁻¹' TT.badW n := by
        ext x; simp only [TT.Xs, TT.badW, mem_compl_iff, Set.mem_ofPred_eq, not_forall, mem_iUnion,
          mem_preimage]; rfl
      rw [e]
      refine measure_iUnion_null fun a => measure_iUnion_null fun n => ?_
      have hcl : IsClopen (TwoSided.seg a n ⁻¹' TT.badW n : Set (ℤ → Bool)) :=
        (isClopen_discrete _).preimage (continuous_pi fun i => continuous_apply (a + (i : ℤ)))
      refine (measureReal_eq_zero_iff).mp (tendsto_nhds_unique (tendsto_real hν' hcl)
        (tendsto_const_nhds.congr fun k => ?_))
      rw [em_real _ _ hcl.isOpen.measurableSet, Finset.filter_false_of_mem
        fun i _ h => h (zsh_mem_Xs (hX k) i a n)]
      simp
    have hcl : IsClopen {y : ℤ → Bool | y 0 = true} :=
      (isClopen_discrete {true}).preimage (continuous_apply (0 : ℤ))
    have h1 := ((tendsto_real hν' hcl).const_add 1).sub_const (3 / 2) |>.abs
    have h2 := ge_of_tendsto' h1 (b := ε) fun k => by rw [← valsum_wd]; exact hb k
    have h3 : (ν : Measure (ℤ → Bool)).real {y | y 0 = true} = 1 / 2 := hU ν hM
    rw [h3] at h2
    norm_num at h2
    linarith
  · intro h μ hμ
    by_contra hf
    have hpos : 0 < |freq μ - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hf)
    obtain ⟨n₀, hn⟩ := h _ hpos
    obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * (freq μ - 1 / 2) = |freq μ - 1 / 2| := by
      rcases le_total 0 (freq μ - 1 / 2) with h0 | h0
      · exact ⟨1, by simp, by rw [abs_of_nonneg h0, one_mul]⟩
      · exact ⟨-1, by simp, by rw [abs_of_nonpos h0]; ring⟩
    obtain ⟨x, hx, hb⟩ := BC.exists_biased_window hμ (σ := σ) (n₀ + 1)
    have h1 := hn (n₀ + 1) (by omega) x hx 0
    have hp : (0 : ℝ) < (n₀ + 1 : ℕ) := by positivity
    rw [hs, BC.bs, length_wd] at hb
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp] at h1
    have h2 := (le_abs_self _).trans_eq
      (abs_mul σ ((valsum (wd x 0 (n₀ + 1)) : ℝ) - 3 / 2 * (n₀ + 1 : ℕ)))
    rw [hσ, one_mul] at h2
    rw [mul_comm ((n₀ + 1 : ℕ) : ℝ) (3 / 2)] at h1
    linarith

/-! ### The literal form of `Z` -/

/-- `Y = ΔW`: the boundaries `P Y j = Y₀ + … + Y_{j−1}` cut `W` into its maximal runs. -/
def IsDelta (W Y : ℕ → Bool) : Prop :=
  ∀ j, (∀ i, BL.P Y j ≤ i → i < BL.P Y (j + 1) → W i = W (BL.P Y j)) ∧
    W (BL.P Y (j + 1)) ≠ W (BL.P Y j)

/-- `Y = ΔW` iff `W` is the alternating run expansion of `Y`. -/
theorem isDelta_iff {W Y : ℕ → Bool} :
    IsDelta W Y ↔ ∀ m, win W 0 (BL.P Y m) = E (W 0) (win Y 0 m) := by
  constructor
  · intro h
    have hc : ∀ j, W (BL.P Y j) = (W 0 ^^ j.bodd) := by
      intro j
      induction j with
      | zero => simp [BL.P, win, valsum]
      | succ j ih =>
        have := (h j).2
        rw [ih] at this
        rw [Nat.bodd_succ]
        revert this; cases W (BL.P Y (j + 1)) <;> cases W 0 <;> cases j.bodd <;> simp
    intro m
    induction m with
    | zero => simp [BL.P, win, valsum]
    | succ m ih =>
      rw [P_succ, win_add, win_add Y 0 m 1, E_append, ih, length_win, zero_add, zero_add]
      congr 1
      have h1 := (h m).1 (BL.P Y m + 1) (by omega)
      rw [P_succ] at h1
      have h2 := hc m
      cases hY : Y m <;> simp_all [win, E, val, List.range_succ]
  · intro hE j
    refine ⟨fun i h1 h2 => ?_, (W_run hE j).2⟩
    rw [P_succ] at h2
    have h3 := (W_run hE j).1
    cases hY : Y j
    · rw [hY] at h2; simp only [val] at h2
      rw [show i = BL.P Y j by simp at h2; omega]
    · rw [hY] at h2; simp only [val] at h2
      rcases (show i = BL.P Y j ∨ i = BL.P Y j + 1 by simp at h2; omega) with rfl | rfl
      · rfl
      · exact (h3.mpr hY).symm

/-- Every word with runs of length at most `2` has a run-length word over `{1,2}`. -/
theorem exists_isDelta {W : ℕ → Bool} (hW : ∀ i, ¬ (W i = W (i + 1) ∧ W (i + 1) = W (i + 2))) :
    ∃ Y, IsDelta W Y := by
  let s : ℕ → ℕ := fun j => Nat.rec 0 (fun _ p => p + val (decide (W p = W (p + 1)))) j
  let Y : ℕ → Bool := fun j => decide (W (s j) = W (s j + 1))
  have hs : ∀ j, BL.P Y j = s j := by
    intro j
    induction j with
    | zero => simp [BL.P, win, valsum, s]
    | succ j ih => rw [P_succ, ih]
  have hrs : ∀ j, s j = 0 ∨ W (s j - 1) ≠ W (s j) := by
    intro j
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      right
      change W (s j + val (decide (W (s j) = W (s j + 1))) - 1) ≠
        W (s j + val (decide (W (s j) = W (s j + 1))))
      by_cases h : W (s j) = W (s j + 1)
      · simp only [h, decide_true, val]
        intro h'
        exact hW (s j) ⟨h, by simpa using h'⟩
      · simp [h, val]
  refine ⟨Y, fun j => ?_⟩
  rw [P_succ, hs]
  by_cases h : W (s j) = W (s j + 1)
  · have hY : Y j = true := by simp [Y, h]
    rw [hY]
    refine ⟨fun i h1 h2 => ?_, fun h' => hW (s j) ⟨h, ?_⟩⟩
    · rcases (show i = s j ∨ i = s j + 1 by simp [val] at h2; omega) with rfl | rfl
      · rfl
      · exact h.symm
    · rw [← h]; simpa [val] using h'.symm
  · have hY : Y j = false := by simp [Y, h]
    rw [hY]
    refine ⟨fun i h1 h2 => ?_, fun h' => h ?_⟩
    · rw [show i = s j by simp [val] at h2; omega]
    · simpa [val] using h'.symm

/-- **barrier-theorem, the Theorem, with `Z` in the note's words.** `U`: every invariant
probability measure on `X` has mean letter `3/2` (frequency `½` of the letter `2`). `Z`: every
infinite word `W` over `{1,2}` with runs of length at most `2` whose run-length word `ΔW` differs
from `W` on a set of density zero has prefix means tending to `3/2`. -/
theorem barrier_delta : (∀ μ ∈ MX, freq μ = 1 / 2) ↔
    ∀ W : ℕ → Bool, (∀ i, ¬ (W i = W (i + 1) ∧ W (i + 1) = W (i + 2))) →
      ∀ Y, IsDelta W Y → (Dens0 fun i => Y i ≠ W i) →
        Tendsto (fun N : ℕ => (valsum (win W 0 N) : ℝ) / N) atTop (𝓝 (3 / 2)) := by
  rw [BC.barrier]
  refine ⟨fun h W _ Y hY hd => h W Y (W 0) (isDelta_iff.mp hY) hd, fun h W Y c hE hd => ?_⟩
  have hc : c = W 0 := by
    have h1 := congrArg List.head? (hE 1)
    rw [P_succ] at h1
    revert h1
    cases hY : Y 0 <;> simp [BL.P, win, valsum, val, E, List.range_succ, hY] <;> exact Eq.symm
  subst hc
  exact h W (noTri_W hE) Y (isDelta_iff.mpr hE) hd

end Kol.BD
