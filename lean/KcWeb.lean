/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KcWalk
import KcSwitch
import KolakoskiCore.KeaneGram

/-!
# The walk bounds on the rows of `K`, and the first inequality of Theorem 13

`results/measures/keane-criteria`, Section 3. `web n k q ω` is the parent graph of the row
`r = q + k + (n+1)` at age `d = n + 1` with parent age `d + k`; the weight of a child is a function
`ω` of its masked type. `chW` gives the charge weights, `lnW` the length weights.
-/

namespace Kol
namespace Kc

open Finset Filter Topology Kol.Keane

/-- The parent graph of Section 3.1. -/
def web (n k q : ℕ) (ω : List Bool → ℝ) (h0 : ∀ t, 0 ≤ ω t) :
    Web {x // x ∈ row (q + k)} {x // x ∈ row q} where
  par x := ⟨parent k x, parent_mem_row x.2⟩
  w x := ω (keyK n x)
  E := Finset.univ.filter fun e => (e.1.1, e.2.1) ∈ redges (q + k) n
  s e := ofs n k e.1 ^^ ofs n k e.2
  w0 _ := h0 _
  fst_inj e he e' he' h := by
    have := rnext_unique (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 he').2
      (congrArg Subtype.val h)
    exact Prod.ext h (Subtype.ext (congrArg Prod.snd this))
  snd_inj e he e' he' h := by
    have := rprev_unique (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 he').2
      (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) h
  w_eq e he := by rw [(mem_redges.1 (Finset.mem_filter.1 he).2).2.2.2.1]

/-- The charge weight `ℓ x²` of a masked type. -/
noncomputable def chW (t : List Bool) : ℝ := (Kol.d (Wty (t ++ [false])) : ℝ) ^ 2 / lw t

/-- The length weight. -/
def lnW (t : List Bool) : ℝ := lw t

lemma chW_nonneg (t : List Bool) : 0 ≤ chW t := by unfold chW; positivity

lemma lnW_nonneg (t : List Bool) : 0 ≤ lnW t := Nat.cast_nonneg _

lemma chW_key (n x : ℕ) : chW (keyK n x) = (tQ (n + 1) x : ℝ) := by
  rw [tQ_succ, chW]; push_cast; rfl

/-- The charge version. -/
noncomputable def cw (n k q : ℕ) := web n k q chW chW_nonneg

/-- The length version. -/
def lnw (n k q : ℕ) := web n k q lnW lnW_nonneg

lemma cw_W (n k q : ℕ) : (cw n k q).W = (EV (q + k + (n + 1)) (n + 1) : ℝ) := by
  have : (cw n k q).W = ∑ x : {x // x ∈ row (q + k)}, chW (keyK n x) := rfl
  rw [this, Finset.sum_coe_sort (row (q + k)) (fun x => chW (keyK n x)), EV, Ent,
    Nat.add_sub_cancel]
  push_cast
  exact Finset.sum_congr rfl fun x _ => chW_key n x

lemma cw_viol (n k q : ℕ) (S : Finset ℕ) :
    (cw n k q).viol (fun A => decide (A.1 ∈ S)) = (cost (q + k) n k S : ℝ) := by
  rw [Web.viol, cost]
  push_cast
  refine Finset.sum_bij (fun e _ => (e.1.1, e.2.1)) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).2, ?_⟩
    change decide (parent k e.1 ∈ S) ≠
      ((ofs n k e.1 ^^ ofs n k e.2) ^^ decide (parent k e.2 ∈ S)) at h2
    simp only [guess]
    revert h2
    generalize decide (parent k e.1 ∈ S) = a
    generalize decide (parent k e.2 ∈ S) = b
    generalize ofs n k e.1 = c
    generalize ofs n k e.2 = f
    revert a b c f; decide
  · intro e _ e' _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    obtain ⟨a1, a2, -⟩ := mem_redges.1 h1
    refine ⟨(⟨e.1, a1⟩, ⟨e.2, a2⟩), Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_univ _, h1⟩, ?_⟩, rfl⟩
    change decide (parent k e.1 ∈ S) ≠
      ((ofs n k e.1 ^^ ofs n k e.2) ^^ decide (parent k e.2 ∈ S))
    simp only [guess] at h2
    revert h2
    generalize decide (parent k e.1 ∈ S) = a
    generalize decide (parent k e.2 ∈ S) = b
    generalize ofs n k e.1 = c
    generalize ofs n k e.2 = f
    revert a b c f; decide
  · intro e _
    exact chW_key n e.1

/-- (3.2) in the two forms. -/
theorem cw_F (n k q : ℕ) :
    (cw n k q).F = (Fk (q + k + (n + 1)) (n + 1) k : ℝ) := by
  have e1 : q + k + (n + 1) - (n + 1) - k = q := by omega
  rw [Web.F, cw_W, Fk]
  push_cast
  congr 1
  refine le_antisymm ?_ ?_
  · obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_inf' (s := (row (q + k + (n + 1) - (n + 1) - k)).powerset)
      ⟨∅, Finset.empty_mem_powerset _⟩
      (cost (q + k + (n + 1) - (n + 1)) (n + 1 - 1) k)
    rw [FW, hS, Nat.add_sub_cancel, Nat.add_sub_cancel, ← cw_viol]
    exact Finset.inf'_le _ (Finset.mem_univ _)
  · refine Finset.le_inf' _ _ fun g _ => ?_
    classical
    set S := (row q).filter fun A => ∃ h : A ∈ row q, g ⟨A, h⟩ = true with hS
    have hg : g = fun A => decide (A.1 ∈ S) := by
      funext A
      have : (A.1 ∈ S) ↔ g A = true := by
        rw [hS, Finset.mem_filter]
        exact ⟨fun h => h.2.2, fun h => ⟨A.2, A.2, h⟩⟩
      rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
    rw [hg, cw_viol]
    have := FW_le (r := q + k + (n + 1)) (d := n + 1) (k := k) (S := S)
      (by rw [e1]; exact Finset.filter_subset _ _)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at this
    exact_mod_cast this

/-- `R_m` of row `r` at age `d`, parent age `d + k`, charge weights. -/
noncomputable def Rch (r d k m : ℕ) : ℝ := (cw (d - 1) k (r - d - k)).R m

/-- `R_m` of row `r` at age `d`, parent age `d + k`, length weights. -/
noncomputable def Rlen (r d k m : ℕ) : ℝ := (lnw (d - 1) k (r - d - k)).R m

lemma Rch_nonneg (r d k m : ℕ) : 0 ≤ Rch r d k m := Web.R_nonneg _ _

/-- **The walk bound `F ≥ R_m/(2m)`.** -/
theorem walk_one {r d k m : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) (hm : 1 ≤ m) :
    Rch r d k m / (2 * m) ≤ Fk r d k := by
  obtain ⟨n, q, rfl, rfl⟩ := split_rd hd hk
  have e1 : q + k + (n + 1) - (n + 1) - k = q := by omega
  rw [Rch, e1, Nat.add_sub_cancel, ← cw_F]
  exact Web.walk_bound' _ hm

/-- **The walk bound `F ≥ [1 − (1 − R_m)^{1/m}]/2` for even `m`.** -/
theorem walk_two {r d k m : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) (hm : Even m) (h0 : m ≠ 0)
    (hV : 0 < EV r d) : (1 - (1 - Rch r d k m) ^ (1 / (m : ℝ))) / 2 ≤ Fk r d k := by
  obtain ⟨n, q, rfl, rfl⟩ := split_rd hd hk
  have e1 : q + k + (n + 1) - (n + 1) - k = q := by omega
  rw [Rch, e1, Nat.add_sub_cancel, ← cw_F]
  exact Web.walk_even' _ hm h0 (by rw [cw_W]; exact_mod_cast hV)

/-- A weighted form of `sum_liminf`. -/
theorem sum_liminf_w {G : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {k : ℕ} (h0 : ∀ r d, 0 ≤ G r d)
    (hc : ∀ d, 0 ≤ c d ∧ c d ≤ 1)
    (h : Tendsto (fun D => ∑ d ∈ Icc 1 D, liminf (fun r => G r d) atTop * c d) atTop atTop) :
    Tendsto (fun r => ∑ d ∈ Icc 1 (r / 4 - k), G r d * c d) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨D, hD⟩ := (tendsto_atTop.1 h (b + 1)).exists
  have ev : ∀ d ∈ Icc 1 D, ∀ᶠ r in atTop,
      liminf (fun r => G r d) atTop - 1 / (D + 1) < G r d := by
    intro d _
    refine eventually_lt_of_lt_liminf (sub_lt_self _ (by positivity)) ?_
    exact isBoundedUnder_of ⟨0, fun r => h0 r d⟩
  filter_upwards [(Finset.eventually_all _).2 ev, eventually_ge_atTop (4 * (D + k))] with r h1 h2
  have h3 : Icc 1 D ⊆ Icc 1 (r / 4 - k) := Finset.Icc_subset_Icc le_rfl (by omega)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h3 fun d _ _ =>
    mul_nonneg (h0 r d) (hc d).1)
  have h4 : ∑ d ∈ Icc 1 D, (liminf (fun r => G r d) atTop * c d - 1 / (D + 1)) ≤
      ∑ d ∈ Icc 1 D, G r d * c d := by
    refine Finset.sum_le_sum fun d hd => ?_
    have a := mul_le_mul_of_nonneg_right (h1 d hd).le (hc d).1
    have b : 1 / ((D : ℝ) + 1) * c d ≤ 1 / (D + 1) :=
      mul_le_of_le_one_right (by positivity) (hc d).2
    rw [sub_mul] at a
    linarith
  rw [Finset.sum_sub_distrib] at h4
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h4
  have h5 : (D : ℝ) * (1 / (D + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  linarith

/-- **The walk test for density `1/2`:** for fixed `k` and walk lengths `n_d ≥ 1`,
`Σ_d (liminf_r R_{n_d})/n_d = ∞` implies that `K` has density `1/2`. -/
theorem walk_test {k : ℕ} (hk : 1 ≤ k) (m : ℕ → ℕ) (hm : ∀ d, 1 ≤ m d)
    (h : Tendsto (fun D => ∑ d ∈ Icc 1 D, liminf (fun r => Rch r d k (m d)) atTop / m d)
      atTop atTop) : KeaneProp := by
  have h1 := sum_liminf_w (G := fun r d => Rch r d k (m d)) (c := fun d => 1 / (m d : ℝ))
    (k := k) (fun r d => Rch_nonneg _ _ _ _) (fun d => by
      have : (1 : ℝ) ≤ m d := by exact_mod_cast hm d
      exact ⟨by positivity, (div_le_one (by linarith)).2 this⟩)
    (by simpa only [mul_one_div] using h)
  refine three_five hk (tendsto_atTop_mono' _ ?_ (h1.const_mul_atTop (show (0 : ℝ) < 1 / 2 by
    norm_num)))
  filter_upwards with r
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd' := Finset.mem_Icc.1 hd
  refine le_trans (le_of_eq ?_) (walk_one (r := r) (d := d) (k := k) hd'.1 (by omega) (hm d))
  have : (m d : ℝ) ≠ 0 := by have := hm d; positivity
  field_simp

/-! ### Theorem 13, first inequality -/

open Kol.Tgt

lemma foldl_nonneg {f : ℕ → ℚ} (hf : ∀ z, 0 ≤ f z) :
    ∀ (l : List ℕ) (a : ℚ), 0 ≤ a → 0 ≤ l.foldl (fun s z => s + f z) a
  | [], _, h => h
  | z :: l, _, h => foldl_nonneg hf l _ (add_nonneg h (hf z))

lemma Mpar_nonneg (r d k z : ℕ) : 0 ≤ Mpar r d k z :=
  Finset.sum_nonneg fun x _ => tQ_nonneg d x

lemma rho_nonneg (r d k z : ℕ) : 0 ≤ Tgt.rho r d k z := by unfold Tgt.rho; positivity

/-- The vertical cost at age `d`. -/
def Vert (r k : ℕ) (p : ℕ → List Bool → Bool) (d : ℕ) : ℚ :=
  ((row (r - d)).filter fun x => spin p d x ≠ spin p (d + k) (parent k x)).sum (tQ d)

lemma Vert_le (r k : ℕ) (p : ℕ → List Bool → Bool) (d : ℕ) :
    Vert r k p d / EV r d ≤ Zterm r k p d := by
  refine div_le_div_of_nonneg_right ?_ (EV_nonneg r d)
  refine le_add_of_nonneg_right (foldl_nonneg (fun z => ?_) _ _ le_rfl)
  exact mul_nonneg (rho_nonneg _ _ _ _) (le_min (Mpar_nonneg _ _ _ _) (Mpar_nonneg _ _ _ _))

lemma Zterm_nonneg (r k : ℕ) (p : ℕ → List Bool → Bool) (d : ℕ) : 0 ≤ Zterm r k p d :=
  (div_nonneg (Finset.sum_nonneg fun x _ => tQ_nonneg d x) (EV_nonneg r d)).trans
    (Vert_le r k p d)

/-- Each violated edge has an end that pays its vertical cost. -/
lemma FW_vert {r d k : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) (p : ℕ → List Bool → Bool) :
    FW r d k ≤ 2 * Vert r k p d := by
  obtain ⟨n, q, rfl, rfl⟩ := split_rd hd hk
  have e1 : q + k + (n + 1) - (n + 1) - k = q := by omega
  set S := (row q).filter fun A => p (n + 1 + k) (keyK (n + k) A) = true with hS
  refine (FW_le (S := S) (by rw [e1]; exact Finset.filter_subset _ _)).trans ?_
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Vert, Nat.add_sub_cancel]
  set Q : ℕ → Prop := fun x => spin p (n + 1) x ≠ spin p (n + 1 + k) (parent k x) with hQ
  have hg : ∀ x ∈ row (q + k), guess n k S x =
      ((spin p (n + 1) x ^^ spin p (n + 1 + k) (parent k x)) ^^ p (n + 1) (keyK n x)) := by
    intro x hx
    have h1 : decide (parent k x ∈ S) = p (n + 1 + k) (keyK (n + k) (parent k x)) := by
      rw [hS]
      simp only [Finset.mem_filter, parent_mem_row hx, true_and, Bool.decide_eq_true]
    rw [guess, h1, spin, spin, Nat.add_sub_cancel, show n + 1 + k - 1 = n + k by omega,
      hb_split n k x]
    generalize p (n + 1 + k) (keyK (n + k) (parent k x)) = a
    generalize hb (n + k) (parent k x) = b
    generalize ofs n k x = c
    generalize p (n + 1) (keyK n x) = f
    revert a b c f; decide
  have h2 : cost (q + k) n k S ≤ ∑ e ∈ redges (q + k) n,
      ((if Q e.1 then tQ (n + 1) e.1 else 0) + if Q e.2 then tQ (n + 1) e.2 else 0) := by
    rw [cost, Finset.sum_filter]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨a1, a2, a3⟩ := mem_redges.1 he
    have hw : tQ (n + 1) e.2 = tQ (n + 1) e.1 := by rw [tQ_succ, tQ_succ, a3.2.1]
    have h0 := tQ_nonneg (n + 1) e.1
    rw [hg _ a1, hg _ a2, a3.2.1, hw]
    by_cases q1 : Q e.1
    · rw [ite_eq_left q1]
      split_ifs <;> linarith
    · by_cases q2 : Q e.2
      · rw [ite_eq_left q2]
        split_ifs <;> linarith
      · have b1 : spin p (n + 1) e.1 = spin p (n + 1 + k) (parent k e.1) := not_not.1 q1
        have b2 : spin p (n + 1) e.2 = spin p (n + 1 + k) (parent k e.2) := not_not.1 q2
        rw [ite_eq_right (not_not.2 (by rw [b1, b2]; simp)), ite_eq_right q1, ite_eq_right q2,
          add_zero]
  refine h2.trans ?_
  rw [Finset.sum_add_distrib, two_mul, Finset.sum_filter]
  have h0 : ∀ x, 0 ≤ if Q x then tQ (n + 1) x else 0 := fun x => by
    split_ifs
    · exact tQ_nonneg _ _
    · exact le_rfl
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_image (f := fun x => if Q x then tQ (n + 1) x else 0) (g := Prod.fst)
      fun e he e' he' h => rnext_unique he he' h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => h0 x
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    exact (mem_redges.1 he).1
  · rw [← Finset.sum_image (f := fun x => if Q x then tQ (n + 1) x else 0) (g := Prod.snd)
      fun e he e' he' h => rprev_unique he he' h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => h0 x
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    exact (mem_redges.1 he).2.1

lemma half_F {r d k : ℕ} (hd : 1 ≤ d) (hk : d + k ≤ r) (p : ℕ → List Bool → Bool) :
    Fk r d k / 2 ≤ Zterm r k p d := by
  refine le_trans ?_ (Vert_le r k p d)
  rw [Fk, div_div, mul_comm, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (EV_nonneg r d)
  linarith [FW_vert hd hk p]

/-- The score with the minimum taken separately at each depth. -/
noncomputable def Zsep (r k : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (r / 4 - k), ⨅ p : ℕ → List Bool → Bool, (Zterm r k p d : ℝ)

lemma Zsep_le (r k : ℕ) : Zsep r k ≤ Zr r k := by
  refine le_ciInf fun p => ?_
  rw [Zcost]; push_cast
  exact Finset.sum_le_sum fun d _ => ciInf_le ⟨0, by
    rintro _ ⟨p, rfl⟩
    have := Zterm_nonneg r k p d
    change (0 : ℝ) ≤ (Zterm r k p d : ℝ)
    exact_mod_cast this⟩ p

/-- **(3.6), first inequality, for the depth by depth minimum.** -/
theorem three_six_sep (r k : ℕ) : 1 / 2 * ∑ d ∈ Icc 1 (r / 4 - k), (Fk r d k : ℝ) ≤ Zsep r k := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => le_ciInf fun p => ?_
  have hd' := Finset.mem_Icc.1 hd
  have := half_F (r := r) (d := d) (k := k) hd'.1 (by omega) p
  have h2 : ((Fk r d k / 2 : ℚ) : ℝ) ≤ Zterm r k p d := by exact_mod_cast this
  push_cast at h2
  linarith

/-- **(3.6), first inequality.** -/
theorem three_six_one (r k : ℕ) : 1 / 2 * ∑ d ∈ Icc 1 (r / 4 - k), (Fk r d k : ℝ) ≤ Zr r k :=
  (three_six_sep r k).trans (Zsep_le r k)

/-- **(3.6), second inequality.** -/
theorem three_six_two (r k : ℕ) :
    ((max 0 (Dr r - 2 ^ (r / 4) / N r) : ℚ) : ℝ) ^ 2 * Zr r k ≤ 3 * k + 500 :=
  GSecond_of_comp (GComp_of_gram (Gram.gramBound k)) r

/-- The second inequality for the depth by depth minimum. -/
theorem three_six_two_sep (r k : ℕ) :
    ((max 0 (Dr r - 2 ^ (r / 4) / N r) : ℚ) : ℝ) ^ 2 * Zsep r k ≤ 3 * k + 500 :=
  (mul_le_mul_of_nonneg_left (Zsep_le r k) (sq_nonneg _)).trans (three_six_two r k)

end Kc
end Kol
