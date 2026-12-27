import CxSum

/-! complexity-exponent, section 4.3: counting stopped records, for a general dictionary. -/
namespace Kol.CX
open List Filter Topology
variable {D : Set (List Bool)} {i j k m n h : ℕ} {p q u v w b : List Bool} {s : ℝ}

/-- z has |M(z)| ≥ n for the first time on its line of descent. -/
def Stop (n : ℕ) (z : List Bool) : Prop := n+4 ≤ Y z ∧ ∀ b v, z = b ++ v → b ≠ [] → Y v < n+4

lemma Y_lt (e : Bool) (p : List Bool) : Y p < Y (e :: p) := by
  have := Y_cons e p; omega

lemma Y_mono (b v : List Bool) : Y v ≤ Y (b ++ v) := by
  induction b with
  | nil => exact le_rfl
  | cons e b ih => exact ih.trans (Y_lt e _).le

/-- (4.2). -/
lemma Stop.bounds (hn : 1 ≤ n) (h : Stop n p) :
    n ≤ (Mk p).length ∧ 3*(Mk p).length < 5*n+8 := by
  obtain ⟨h1,h2⟩ := h
  refine ⟨by unfold Y at h1; omega,?_⟩
  cases p with
  | nil => simp [Y,Mk] at h1; omega
  | cons e p =>
    have a := h2 [e] p rfl (by simp)
    have b := (Y_step e p).2
    unfold Y at a b; omega

lemma stop_exists (n : ℕ) : ∀ p : List Bool, n+4 ≤ Y p → ∃ b v, p = b ++ v ∧ Stop n v
  | [], h => ⟨[],[],rfl,h,fun b v e hb => absurd (append_eq_nil_iff.1 e.symm).1 hb⟩
  | e :: p, h => by
    by_cases q : n+4 ≤ Y p
    · obtain ⟨b,v,rfl,hv⟩ := stop_exists n p q
      exact ⟨e :: b,v,rfl,hv⟩
    · refine ⟨[],e :: p,rfl,h,fun b v r hb => ?_⟩
      cases b with
      | nil => exact absurd rfl hb
      | cons c b =>
        rw [cons_append,cons_eq_cons] at r
        rw [r.2] at q
        have := Y_mono b v; omega

lemma Stop.depth (h : Stop n p) : p.length ≤ n+1 := by
  have grow : ∀ v : List Bool, v.length+4 ≤ Y v := fun v => by
    induction v with
    | nil => simp [Y]
    | cons e v ih => have := Y_lt e v; rw [length_cons]; omega
  cases p with
  | nil => simp
  | cons e p =>
    have a := h.2 [e] p rfl (by simp)
    have := grow p; rw [length_cons]; omega

lemma bounded_finite (N : ℕ) : {p : List Bool | p.length ≤ N}.Finite := by
  have : {p : List Bool | p.length ≤ N} = ⋃ k ∈ Finset.range (N+1), {p | p.length = k} := by
    ext p; simp
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => finite_length_eq Bool k

lemma stop_finite (D : Set (List Bool)) (n : ℕ) : {p | p ∈ D ∧ Stop n p}.Finite :=
  (bounded_finite (n+1)).subset fun _ hp => hp.2.depth

/-- The stopped records of D. -/
noncomputable def stops (D : Set (List Bool)) (n : ℕ) : Finset (List Bool) :=
  (stop_finite D n).toFinset

lemma mem_stops : p ∈ stops D n ↔ p ∈ D ∧ Stop n p := by simp [stops]

/-- At the exponent the sums are bounded below, and for arbitrarily large k the k-th one is up to a
constant the largest so far. -/
lemma good_depths (d : Dict D) : ∃ C : ℝ, 0 < C ∧ ∀ K, ∃ k ≥ K, ∀ i ≤ k,
    Wt D i (ex d) ≤ C*Wt D k (ex d) := by
  have low : ∀ k, 1 ≤ 72^(ex d)*Wt D k (ex d) := by
    intro k
    rcases eq_or_ne k 0 with rfl | k0
    · have := Wt_low d 0 (ex_spec d).1
      rw [pow_zero,mul_one] at this
      have t0 : (0 : ℝ) < 72^(ex d) := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this t0.le)
      rw [Real.rpow_neg (by norm_num),← div_eq_mul_inv,← Real.div_rpow (by norm_num) (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (ex_spec d).1
    · have := Wt_exp d (ex_spec d).1 k0
      rwa [(ex_spec d).2,mul_zero,Real.exp_zero] at this
  by_cases hb : ∃ B, ∀ k, Wt D k (ex d) ≤ B
  · obtain ⟨B,hB⟩ := hb
    have B0 : 0 < B := (Wt_pos d 0 _).trans_le (hB 0)
    refine ⟨B*72^(ex d),by positivity,fun K => ⟨K,le_rfl,fun i _ => ?_⟩⟩
    rw [mul_assoc]
    exact (hB i).trans (le_mul_of_one_le_right B0.le (low K))
  · push Not at hb
    refine ⟨1,one_pos,fun K => ?_⟩
    obtain ⟨m,-,hm⟩ := Finset.exists_max_image (Finset.range (K+1)) (fun k => Wt D k (ex d))
      ⟨0,by simp⟩
    classical
    have ex' : ∃ k, Wt D m (ex d) < Wt D k (ex d) := hb _
    refine ⟨Nat.find ex',?_,fun i hi => ?_⟩
    · by_contra! l
      exact absurd (hm _ (Finset.mem_range.2 (by omega))) (not_le.2 (Nat.find_spec ex'))
    · rw [one_mul]
      rcases hi.lt_or_eq with l | rfl
      · exact (not_lt.1 (Nat.find_min ex' l)).trans (Nat.find_spec ex').le
      · exact le_rfl

lemma sum_union_le {ι α : Type*} [DecidableEq α] (I : Finset ι) (B : ι → Finset α) {f : α → ℝ}
    (hf : ∀ p, 0 ≤ f p) : ∑ p ∈ I.biUnion B, f p ≤ ∑ i ∈ I, ∑ p ∈ B i, f p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi]
    have := Finset.sum_union_inter (s₁ := B i) (s₂ := I.biUnion B) (f := f)
    have := Finset.sum_nonneg (s := B i ∩ I.biUnion B) fun p _ => hf p
    linarith

/-- Lemma 4.2. -/
theorem count_stops (d : Dict D) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c*(n : ℝ)^(ex d) ≤ (stops D n).card := by
  classical
  obtain ⟨C,C0,hC⟩ := good_depths d
  set a := ex d
  have a0 : 0 ≤ a := (ex_spec d).1
  have t0 : (0 : ℝ) < 72^a := by positivity
  refine ⟨1/(72^a*C),by positivity,fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt ((n : ℝ)+4) (show (1 : ℝ) < 4/3 by norm_num)
  obtain ⟨k,hk,big⟩ := hC K
  have reach : ∀ p ∈ layer D k, n+4 ≤ Y p := by
    intro p hp
    have l := (mem_layer.1 hp).1
    have h1 := (Y_pow p).1
    rw [l] at h1
    have h2 : (4/3 : ℝ)^K ≤ (4/3)^k := pow_le_pow_right₀ (by norm_num) hk
    have h3 : (0 : ℝ) < (4/3)^k := by positivity
    have : (n : ℝ)+4 ≤ Y p := by linarith
    exact_mod_cast this
  have cover : layer D k ⊆ (stops D n).biUnion fun v =>
      if v.length ≤ k then below D v (k-v.length) else ∅ := by
    intro p hp
    obtain ⟨b,v,rfl,hv⟩ := stop_exists n p (reach p hp)
    obtain ⟨l,m⟩ := mem_layer.1 hp
    rw [length_append] at l
    refine Finset.mem_biUnion.2 ⟨v,mem_stops.2 ⟨d.tail b v m,hv⟩,?_⟩
    rw [ite_eq_left (by omega)]
    exact mem_below.2 ⟨m,b,by omega,rfl⟩
  have each : ∀ v ∈ stops D n, ∑ p ∈ (if v.length ≤ k then below D v (k-v.length) else ∅),
      (Y p : ℝ)^(-a) ≤ 72^a*(n : ℝ)^(-a)*(C*Wt D k a) := by
    intro v hv
    have W0 := Wt_pos d k a
    split_ifs with l
    · refine (descend d v _ a0).trans ?_
      have h1 := (mem_stops.1 hv).2.1
      have h1 : (n : ℝ) ≤ Y v := by exact_mod_cast (by omega : n ≤ Y v)
      have h2 := Real.rpow_le_rpow_of_nonpos n0 h1 (neg_nonpos.2 a0)
      have h3 := big (k-v.length) (Nat.sub_le _ _)
      have := Wt_pos d (k-v.length) a
      gcongr
    · rw [Finset.sum_empty]; positivity
  have tot : Wt D k a ≤ (stops D n).card*(72^a*(n : ℝ)^(-a)*(C*Wt D k a)) := by
    calc _ ≤ ∑ p ∈ (stops D n).biUnion fun v =>
          if v.length ≤ k then below D v (k-v.length) else ∅, (Y p : ℝ)^(-a) :=
        Finset.sum_le_sum_of_subset_of_nonneg cover fun p _ _ => (term_pos p a).le
      _ ≤ ∑ v ∈ stops D n, ∑ p ∈ (if v.length ≤ k then below D v (k-v.length) else ∅),
          (Y p : ℝ)^(-a) := sum_union_le _ _ fun p => (term_pos p a).le
      _ ≤ _ := by rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ each
  have W0 := Wt_pos d k a
  have na : (0 : ℝ) < (n : ℝ)^a := by positivity
  rw [Real.rpow_neg n0.le] at tot
  have : 1 ≤ (stops D n).card*(72^a*((n : ℝ)^a)⁻¹*C) := by
    refine le_of_mul_le_mul_right ?_ W0
    calc _ = Wt D k a := one_mul _
      _ ≤ _ := tot
      _ = _ := by ring
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  calc _ = (n : ℝ)^a*1 := (mul_one _).symm
    _ ≤ (n : ℝ)^a*((stops D n).card*(72^a*((n : ℝ)^a)⁻¹*C)) :=
      mul_le_mul_of_nonneg_left this na.le
    _ = _ := by field_simp

/-- The records of D with |M(p)| < n. -/
lemma short_finite (D : Set (List Bool)) (n : ℕ) : {p | p ∈ D ∧ (Mk p).length < n}.Finite := by
  refine (bounded_finite n).subset fun p hp => ?_
  have grow : ∀ v : List Bool, v.length+4 ≤ Y v := fun v => by
    induction v with
    | nil => simp [Y]
    | cons e v ih => have := Y_lt e v; rw [length_cons]; omega
  have a := grow p
  have b := hp.2
  change p.length ≤ n
  unfold Y at a; omega

noncomputable def short (D : Set (List Bool)) (n : ℕ) : Finset (List Bool) :=
  (short_finite D n).toFinset

lemma mem_short : p ∈ short D n ↔ p ∈ D ∧ (Mk p).length < n := by simp [short]

/-- For s > a the number of records with |M(p)| < n is O((n+4)^s). -/
theorem short_le (d : Dict D) (h : ex d < s) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ((short D n).card : ℝ) ≤ C*((n : ℝ)+4)^s := by
  classical
  have s0 := (ex_spec d).1.trans h.le
  have sm := summable d h
  refine ⟨(∑' k, Wt D k s)+1,by
    have : 0 ≤ ∑' k, Wt D k s := tsum_nonneg fun k => (Wt_pos d k s).le
    linarith,fun n => ?_⟩
  have N0 : (0 : ℝ) < (n : ℝ)+4 := by positivity
  have P0 : 0 < ((n : ℝ)+4)^s := by positivity
  obtain ⟨N,hN⟩ : ∃ N, ∀ p ∈ short D n, p.length < N := by
    obtain ⟨N,hN⟩ := ((short D n).image length).exists_nat_subset_range
    exact ⟨N,fun p hp => Finset.mem_range.1 (hN (Finset.mem_image_of_mem _ hp))⟩
  have one : ∀ p ∈ short D n, ((n : ℝ)+4)^(-s) ≤ (Y p : ℝ)^(-s) := fun p hp => by
    refine Real.rpow_le_rpow_of_nonpos (Y_pos p) ?_ (neg_nonpos.2 s0)
    have := (mem_short.1 hp).2
    exact_mod_cast (by unfold Y; omega : Y p ≤ n+4)
  have a : (short D n).card*((n : ℝ)+4)^(-s) ≤ ∑ k ∈ Finset.range N, Wt D k s := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ one).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range N) (g := length)
      fun p hp => Finset.mem_range.2 (hN p hp)]
    refine Finset.sum_le_sum fun k _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => (term_pos p s).le
    obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hp
    exact mem_layer.2 ⟨h2,(mem_short.1 h1).1⟩
  have b := a.trans (sm.sum_le_tsum _ fun k _ => (Wt_pos d k s).le)
  rw [Real.rpow_neg N0.le,← div_eq_mul_inv,div_le_iff₀ P0] at b
  linarith

end Kol.CX
#print axioms Kol.CX.count_stops
#print axioms Kol.CX.short_le
