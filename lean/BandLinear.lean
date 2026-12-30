import BandJump
import Mathlib.Analysis.SpecificLimits.Basic

/-! A regular linear first-age law still needs long stretches with few first ages
(results/returns/split-residues). -/
namespace Kol.Band
open Filter Topology
variable {a d g G L N p q : ℕ}

/-- Numbers more than `G` apart in an interval of length `L` are few. -/
lemma sparse {s : Finset ℕ} (lo : ∀ x ∈ s, a ≤ x) (hi : ∀ x ∈ s, x ≤ a+L)
    (far : ∀ x ∈ s, ∀ y ∈ s, x < y → x+G < y) : s.card ≤ L/(G+1)+1 := by
  rw [← Finset.card_range (L/(G+1)+1)]
  refine Finset.card_le_card_of_injOn (fun x => (x-a)/(G+1)) (fun x hx => ?_) fun x hx y hy e => ?_
  · have := hi x hx
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
  · have h1 := lo x hx
    have h2 := lo y hy
    have k1 := Nat.div_add_mod (x-a) (G+1)
    have k2 := Nat.div_add_mod (y-a) (G+1)
    have m1 := Nat.mod_lt (x-a) (show 0 < G+1 by omega)
    have m2 := Nat.mod_lt (y-a) (show 0 < G+1 by omega)
    dsimp only at e
    rw [e] at k1
    rcases Nat.lt_trichotomy x y with l | l | l
    · have := far x hx y hy l
      omega
    · exact l
    · have := far y hy x hx l
      omega

/-- If the first ages grow like `α p`, then some long stretches of precisions
have few distinct first ages. -/
theorem linear (K : Cons a d) (C : Chain a d) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) (unb : ∀ N, ∃ t ≥ N, Ht a d t) {α β : ℝ}
    (lim : Tendsto (fun p : ℕ => (first a d p : ℝ)/p) atTop (𝓝 α)) (hβ : 0 < β)
    (ab : α*β < 1) {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ p ≥ N,
      (((Finset.Icc p ⌊(1+β)*p⌋₊).image (first a d)).card : ℝ) ≤ ε*p := by
  obtain ⟨G,hG⟩ := exists_nat_gt (2/ε)
  have G0 : (0:ℝ) < G := (by positivity : (0:ℝ) < 2/ε).trans hG
  have G1 : 1 ≤ G := by exact_mod_cast G0
  obtain ⟨A,hA⟩ := jumps K C sm om unb G1
  -- a small error for the linear law
  let c := 1-α*β
  have c0 : 0 < c := by change 0 < 1-α*β; linarith
  let η := c/(2*(2+β))
  have η0 : 0 < η := by positivity
  have ηc : η*(2+β) = c/2 := by change c/(2*(2+β))*(2+β) = c/2; field_simp
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp lim η η0).and (eventually_gt_atTop 0))
  have near {p : ℕ} (h : M ≤ p) : (α-η)*p < first a d p ∧ (first a d p : ℝ) < (α+η)*p := by
    obtain ⟨h1,h2⟩ := hM p h
    have p0 : (0:ℝ) < p := by exact_mod_cast h2
    rw [Real.dist_eq,abs_lt] at h1
    constructor
    · have : α-η < (first a d p : ℝ)/p := by linarith
      rwa [lt_div_iff₀ p0] at this
    · have : (first a d p : ℝ)/p < α+η := by linarith
      rwa [div_lt_iff₀ p0] at this
  obtain ⟨T,hT⟩ := exists_nat_gt ((2*((|α|+η)*(1+β)+A+1))/c)
  obtain ⟨E,hE⟩ := exists_nat_gt (2/ε)
  obtain ⟨p,hp,jump⟩ := hA (N+M+T+E)
  let q := p+1
  let t := ⌊(1+β)*(q:ℝ)⌋₊
  have qt : q ≤ t := Nat.le_floor (by nlinarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)])
  have tq : (t:ℝ) ≤ (1+β)*q := Nat.floor_le (by positivity)
  have b1 := (near (show M ≤ p by omega)).1
  have b2 := (near (show M ≤ t by omega)).2
  have qe : (q:ℝ) = p+1 := by change ((p+1:ℕ):ℝ) = p+1; push_cast; rfl
  have Tp : (T:ℝ) ≤ p := by exact_mod_cast (show T ≤ p by omega)
  have αη : 0 ≤ α+η := by
    by_contra! h
    have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have f0 : (0:ℝ) ≤ first a d t := Nat.cast_nonneg _
    nlinarith
  have top : (first a d t : ℝ)+A+1 < first a d p+p := by
    have h1 : (first a d t : ℝ) < (α+η)*((1+β)*q) := b2.trans_le (by gcongr)
    have h2 := le_abs_self α
    have h3 : 2*((|α|+η)*(1+β)+A+1) < c*p := by
      rw [div_lt_iff₀ c0] at hT
      nlinarith
    have h4 : (α+η)*(1+β) ≤ (|α|+η)*(1+β) := by gcongr
    have h5 : (α+η)*((1+β)*q) = (α-η)*p+(α*β+η*(2+β))*p+(α+η)*(1+β) := by rw [qe]; ring
    have h6 : (α*β+η*(2+β))*p = p-c/2*p := by
      rw [ηc]; change (α*β+(1-α*β)/2)*p = p-(1-α*β)/2*p; ring
    linarith
  have top' : first a d t+A+1 < first a d p+p := by exact_mod_cast top
  have fc := first_le_close K C G1 p
  have low : first a d t < close a d G q := by change _ < close a d G (p+1); omega
  have count := sparse (s := (Finset.Icc q t).image (first a d)) (a := first a d p) (L := p) (G := G)
    (fun x hx => by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      have := (Finset.mem_Icc.mp hj).1
      exact first_mono C (by omega))
    (fun x hx => by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      have := first_mono C (Finset.mem_Icc.mp hj).2
      omega)
    (fun x hx y hy l => by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i0,Ai⟩ := first_spec C i
      obtain ⟨_,Aj⟩ := first_spec C j
      by_contra! no
      have := close_le (G := G) (m := first a d j-first a d i) i0 (by omega) (by omega)
        (Ai.down (Finset.mem_Icc.mp hi).1)
        (by rw [Nat.add_sub_of_le l.le]; exact Aj.down (Finset.mem_Icc.mp hj).1)
      have := first_mono C (Finset.mem_Icc.mp hi).2
      omega)
  refine ⟨q,by omega,?_⟩
  have k1 : (((Finset.Icc q t).image (first a d)).card : ℝ) ≤ (p/(G+1) : ℕ)+1 := by
    exact_mod_cast count
  have k2 : ((p/(G+1) : ℕ) : ℝ) ≤ p/(G+1) := by
    have := @Nat.cast_div_le ℝ _ _ _ p (G+1)
    push_cast at this
    exact this
  have k3 : (p:ℝ)/(G+1) ≤ ε/2*p := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hG
    nlinarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have k4 : (1:ℝ) ≤ ε/2*p := by
    have : (E:ℝ) ≤ p := by exact_mod_cast (show E ≤ p by omega)
    rw [div_lt_iff₀ hε] at hE
    nlinarith
  have k5 : ε*q = ε*p+ε := by rw [qe]; ring
  change (((Finset.Icc q t).image (first a d)).card : ℝ) ≤ ε*q
  linarith

#print axioms linear
end Kol.Band
