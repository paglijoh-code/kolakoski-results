import LpReturns
import LpIrred

/-! results/structure/lift-path-returns: the test by counting columns. -/
namespace Kol.Lp
open Filter Topology Function Matrix
open Kol.Stat
variable {i : Bool} {n b R h : ℕ} {t : ℝ} {W U l : List Bool} {δ : List Bool → Bool → ℤ}
  {V : Finset (List Bool)} {S : List Bool → Prop}

/-- Every vertex is joined to every vertex by a path. -/
def SC (R : ℕ) (V : Finset (List Bool)) (δ : List Bool → Bool → ℤ) :=
  ∀ W ∈ V, ∀ U ∈ V, ∃ l, Valid R δ W l ∧ dest R δ W l = U

open Classical in
/-- The adjacency matrix, counting edges with multiplicity. -/
noncomputable def adj (R : ℕ) (V : Finset (List Bool)) (δ : List Bool → Bool → ℤ) :
    Matrix V V ℝ := fun W U => ∑ i, if Par R W.1 i ∧ nxt R δ W.1 i = U.1 then 1 else 0

/-- Its spectral radius. -/
noncomputable def lam (R : ℕ) (V : Finset (List Bool)) (δ : List Bool → Bool → ℤ) : ℝ :=
  (spectralRadius ℂ ((adj R V δ).map Complex.ofReal)).toReal

lemma adj_nn (W U) : 0 ≤ adj R V δ W U :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

lemma adj_pos {W U : V} (p : Par R W.1 i) (e : nxt R δ W.1 i = U.1) : 0 < adj R V δ W U :=
  Finset.sum_pos' (fun i _ => by split_ifs <;> norm_num) ⟨i,Finset.mem_univ i,by
    rw [ite_eq_left ⟨p,e⟩]; norm_num⟩

lemma adj_irr (G : Gr R b (V : Set (List Bool)) δ) (sc : SC R V δ) : Irr (adj R V δ) where
  nn := adj_nn
  row W := by
    obtain ⟨i,p⟩ := G.some_par W.2
    exact ⟨⟨_,G.step _ W.2 i p⟩,adj_pos p rfl⟩
  conn W U := by
    obtain ⟨l,vl,e⟩ := sc _ W.2 _ U.2
    refine ⟨l.length,?_⟩
    have nn (n) : ∀ W U, 0 ≤ ((adj R V δ)^n) W U := by
      induction n with
      | zero => intro i j; rw [pow_zero,Matrix.one_apply]; split_ifs <;> norm_num
      | succ n ih =>
        intro i j
        rw [pow_succ,Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (adj_nn k j)
    obtain ⟨W,hW⟩ := W
    induction l generalizing W with
    | nil =>
      obtain rfl : (⟨W,hW⟩ : V) = U := Subtype.ext e
      rw [List.length_nil,pow_zero,Matrix.one_apply_eq]; norm_num
    | cons i l ih =>
      have m := G.step W hW i vl.1
      rw [List.length_cons,pow_succ',Matrix.mul_apply]
      exact Finset.sum_pos' (fun k _ => mul_nonneg (adj_nn _ k) (nn _ k U))
        ⟨⟨_,m⟩,Finset.mem_univ _,mul_pos (adj_pos vl.1 rfl) (ih _ m vl.2 e)⟩

open Classical in
/-- A positive eigenvector of the graph, as a function on words. -/
structure Eig (R : ℕ) (V : Finset (List Bool)) (δ : List Bool → Bool → ℤ) (v : List Bool → ℝ)
    (t : ℝ) : Prop where
  pos : ∀ W ∈ V, 0 < v W
  t0 : 0 < t
  eq : ∀ W ∈ V, (∑ i, if Par R W i then v (nxt R δ W i) else 0) = t*v W

theorem exists_eig (G : Gr R b (V : Set (List Bool)) δ) (sc : SC R V δ) :
    ∃ v, Eig R V δ v (lam R V δ) := by
  classical
  have ne : Nonempty V := G.ne.elim fun W hW => ⟨⟨W,hW⟩⟩
  obtain ⟨v,t,h1,h2,h3⟩ := eigen (adj_irr G sc)
  have e : lam R V δ = t := radius adj_nn h1 h2.le h3
  rw [e]
  let w (W : List Bool) : ℝ := if h : W ∈ V then v ⟨W,h⟩ else 0
  have hw {W} (h : W ∈ V) : w W = v ⟨W,h⟩ := dite_eq_left h
  refine ⟨w,fun W hW => by rw [hw hW]; exact h1 _,h2,fun W hW => ?_⟩
  have := congrFun h3 ⟨W,hW⟩
  rw [hw hW]
  change _ = t*v ⟨W,hW⟩ at this
  rw [← this]
  change _ = ∑ U, (∑ i, if Par R W i ∧ nxt R δ W i = U.1 then (1:ℝ) else 0)*v U
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with p
  · have m := G.step W hW i p
    rw [Finset.sum_eq_single ⟨_,m⟩ (fun U _ g => by
      rw [ite_eq_right fun q => g (Subtype.ext q.2.symm),zero_mul]) fun g =>
        absurd (Finset.mem_univ _) g,ite_eq_left ⟨p,rfl⟩,one_mul,hw m]
  · exact (Finset.sum_eq_zero fun U _ => by rw [ite_eq_right fun q => p q.1,zero_mul]).symm

/-- The transition probabilities `v U/(λ v W)`. -/
noncomputable def ew (R : ℕ) (δ : List Bool → Bool → ℤ) (v : List Bool → ℝ) (t : ℝ)
    (W : List Bool) (i : Bool) : ℝ := v (nxt R δ W i)/(t*v W)

variable {v : List Bool → ℝ}

lemma Eig.bounds (E : Eig R V δ v t) (ne : V.Nonempty) :
    ∃ m K : ℝ, 0 < m ∧ 0 < K ∧ ∀ W ∈ V, m ≤ v W ∧ v W ≤ K := by
  obtain ⟨a,ha,h1⟩ := V.exists_min_image v ne
  obtain ⟨c,hc,h2⟩ := V.exists_max_image v ne
  exact ⟨v a,v c,E.pos a ha,E.pos c hc,fun W hW => ⟨h1 W hW,h2 W hW⟩⟩

lemma Eig.wt (E : Eig R V δ v t) (G : Gr R b (V : Set (List Bool)) δ) :
    ∃ ε, Wt R (V : Set (List Bool)) (ew R δ v t) ε := by
  classical
  obtain ⟨m,K,m0,K0,hb⟩ := E.bounds G.ne
  refine ⟨m/(t*K),div_pos m0 (mul_pos E.t0 K0),fun W hW i p => ?_,fun W hW => ?_⟩
  · exact div_le_div₀ (E.pos _ (G.step W hW i p)).le (hb _ (G.step W hW i p)).1
      (mul_pos E.t0 (E.pos W hW)) (mul_le_mul_of_nonneg_left (hb W hW).2 E.t0.le)
  · calc _ = ∑ i, (if Par R W i then v (nxt R δ W i) else 0)/(t*v W) :=
          Finset.sum_congr rfl fun i _ => by split_ifs; exacts [rfl,(zero_div _).symm]
      _ = 1 := by
          rw [← Finset.sum_div,E.eq W hW]
          exact div_self (mul_pos E.t0 (E.pos W hW)).ne'

/-- Path probabilities are comparable to `λ^{-h}`. -/
lemma Eig.compare (E : Eig R V δ v t) (G : Gr R b (V : Set (List Bool)) δ) {m K : ℝ}
    (hb : ∀ W ∈ V, m ≤ v W ∧ v W ≤ K) (h) : ∀ W ∈ V, ∀ S,
    m*cnt R δ h W S ≤ t^h*(v W*pr R δ (ew R δ v t) h W S) ∧
      t^h*(v W*pr R δ (ew R δ v t) h W S) ≤ K*cnt R δ h W S := by
  classical
  induction h with
  | zero =>
    intro W hW S
    have := hb W hW
    rw [cnt,pr,pr,pow_zero,one_mul]
    split_ifs
    · rw [mul_one,mul_one,mul_one]; exact this
    · rw [mul_zero,mul_zero,mul_zero]; exact ⟨le_rfl,le_rfl⟩
  | succ h ih =>
    intro W hW S
    have e : t^(h+1)*(v W*pr R δ (ew R δ v t) (h+1) W S) = ∑ i, if Par R W i then
        t^h*(v (nxt R δ W i)*pr R δ (ew R δ v t) h (nxt R δ W i) fun l => S (i :: l)) else 0 := by
      rw [pr,Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with p
      · have a := (E.pos W hW).ne'
        have c := E.t0.ne'
        rw [ew,pow_succ]
        field_simp
      · rw [mul_zero,mul_zero]
    have g (c : ℝ) : c*cnt R δ (h+1) W S = ∑ i, if Par R W i then
        c*cnt R δ h (nxt R δ W i) (fun l => S (i :: l)) else 0 := by
      rw [cnt,pr,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [one_mul]; rfl
      · rw [mul_zero]
    rw [e,g m,g K]
    constructor <;> refine Finset.sum_le_sum fun i _ => ?_ <;> split_ifs with p
    · exact (ih _ (G.step W hW i p) _).1
    · exact le_rfl
    · exact (ih _ (G.step W hW i p) _).2
    · exact le_rfl

/-- On a graph as in condition 2 the number of columns at one vertex has growth rate `λ`. -/
theorem count_rate (G : Gr R b (V : Set (List Bool)) δ) (sc : SC R V δ)
    (A : AllLate R (V : Set (List Bool)) δ) (hW : W ∈ V) :
    Tendsto (fun h : ℕ => ((Cols R W h).ncard:ℝ)^(1/(h:ℝ))) atTop (𝓝 (lam R V δ)) := by
  obtain ⟨v,E⟩ := exists_eig G sc
  obtain ⟨m,K,m0,K0,hb⟩ := E.bounds G.ne
  obtain ⟨ε,w⟩ := E.wt G
  have one (h) : pr R δ (ew R δ v (lam R V δ)) h W (fun l => ∃ x, Real R δ W l x) = 1 :=
    pr_all G w h W hW _ fun l hl => (A W hW l hl 0).imp fun _ g => g.2
  have v0 := E.pos W hW
  refine root_lim (div_pos v0 K0) (div_pos v0 m0) E.t0.le (fun h => ?_) fun h => ?_
  all_goals
    have c := E.compare G hb h W hW fun l => ∃ x, Real R δ W l x
    rw [one,mul_one] at c
    rw [G.cols_count hW]
  · rw [div_mul_eq_mul_div,div_le_iff₀ K0]; linarith [c.2]
  · rw [div_mul_eq_mul_div,le_div_iff₀ m0]; linarith [c.1]

/-- A vertex whose reachable set is as small as possible gives a strongly connected graph. -/
lemma terminal (G : Gr R b (V : Set (List Bool)) δ) : ∃ U ∈ V, ∃ V' : Finset (List Bool),
    (V' : Set (List Bool)) = reachable R δ U ∧ SC R V' δ := by
  classical
  have sub {U} (hU : U ∈ V) : reachable R δ U ⊆ V := by
    rintro _ ⟨l,h1,rfl⟩; exact G.dest_mem hU h1
  obtain ⟨U,hU,mn⟩ := V.exists_min_image (fun U => (reachable R δ U).ncard) G.ne
  have fin : (reachable R δ U).Finite := V.finite_toSet.subset (sub hU)
  refine ⟨U,hU,fin.toFinset,fin.coe_toFinset,fun W hW T hT => ?_⟩
  rw [fin.mem_toFinset] at hW hT
  have inc : reachable R δ W ⊆ reachable R δ U := by
    obtain ⟨l,h1,rfl⟩ := hW
    rintro _ ⟨l',h2,rfl⟩
    exact ⟨l++l',(valid_append _).mpr ⟨h1,h2⟩,dest_append _⟩
  rw [← Set.eq_of_subset_of_ncard_le inc (mn W (sub hU hW)) fin] at hT
  exact hT

/-- **The test by counts.** Condition (F) is equivalent to the existence of a strongly connected
graph for which the number of distinct actual `h`-bit columns at one vertex grows, along a sequence
of heights, at the rate given by the spectral radius of the graph. -/
theorem count_test : (∃ F b, CondF F b) ↔ ∃ R b, ∃ V : Finset (List Bool), ∃ δ,
    Gr R b (V : Set (List Bool)) δ ∧ SC R V δ ∧ ∃ W ∈ V,
      limsup (fun h : ℕ => ((Cols R W h).ncard:ℝ)^(1/(h:ℝ))) atTop = lam R V δ := by
  constructor
  · intro F
    obtain ⟨R,b,V,δ,G,A⟩ := condF_iff_graph.mp F
    obtain ⟨V₀,rfl⟩ := G.finite.exists_finset_coe
    obtain ⟨U,hU,V',e,sc⟩ := terminal G
    have G' := G.reach hU
    have A' := G.late_reach hU (A U hU)
    rw [← e] at G' A'
    obtain ⟨W,hW⟩ := G'.ne
    exact ⟨R,b,V',δ,G',sc,W,hW,(count_rate G' sc A' hW).limsup_eq⟩
  · rintro ⟨R,b,V,δ,G,sc,W,hW,e⟩
    by_contra no
    obtain ⟨v,E⟩ := exists_eig G sc
    obtain ⟨m,K,m0,K0,hb⟩ := E.bounds G.ne
    obtain ⟨ε,w⟩ := E.wt G
    obtain ⟨σ,s0,s1,h₀,k⟩ := decay G w fun U hU L => no
      (condF_iff_graph.mpr ⟨_,_,_,_,G.reach hU,G.late_reach hU L⟩)
    have v0 := E.pos W hW
    have u : ∀ᶠ h : ℕ in atTop, ((Cols R W h).ncard:ℝ) ≤ v W/m*(lam R V δ*σ)^h := by
      filter_upwards [eventually_ge_atTop h₀] with h hh
      have a := k h hh W hW
      have c := (E.compare G hb h W hW (Rl R δ Set.univ W)).1
      have a' := mul_le_mul_of_nonneg_left a (mul_nonneg (pow_nonneg E.t0.le h) v0.le)
      have r : (Rl R δ Set.univ W) = fun l => ∃ x, Real R δ W l x :=
        funext fun l => propext ⟨fun ⟨x,_,g⟩ => ⟨x,g⟩,fun ⟨x,g⟩ => ⟨x,Set.mem_univ x,g⟩⟩
      rw [r] at c a'
      rw [G.cols_count hW,div_mul_eq_mul_div,le_div_iff₀ m0,mul_pow]
      linarith
    have := root_limsup (div_pos v0 m0) (mul_nonneg E.t0.le s0.le)
      (fun h => Nat.cast_nonneg _) u
    rw [e] at this
    have := mul_lt_of_lt_one_right E.t0 s1
    linarith

end Kol.Lp
