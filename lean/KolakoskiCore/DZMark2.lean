import KolakoskiCore.DZFarC

/-!
# dekking-zero-one §10.10: Theorem 20

An admissible shift-invariant law which is Markov of order at most two is i.i.d., and (10.8) holds.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal

lemma ws_cons {β : Measure R} [IsProbabilityMeasure β] (hσ : β.map tl = β) (v : List Bool) :
    ws β v = ws β (false :: v) + ws β (true :: v) := by
  have ht : Measurable tl := by simpa using measurable_tl_iter 1
  have h1 : ws β v = β.real {w | pre v.length (tl w) = v} := by
    conv_lhs => rw [← hσ]
    unfold ws; rw [map_measureReal_apply ht (measurableSet_ws v)]; rfl
  rw [h1]; unfold ws
  rw [← measureReal_union _ (measurableSet_ws _)]
  · congr 1; ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.length_cons, pre_cons, List.cons.injEq]
    cases w 0 <;> simp
  · refine Set.disjoint_left.2 fun w h1 h2 => ?_
    simp only [Set.mem_ofPred_eq, List.length_cons, pre_cons, List.cons.injEq] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) (by simp)

lemma ws_app_le {β : Measure R} [IsProbabilityMeasure β] (hσ : β.map tl = β) (u v : List Bool) :
    ws β (u ++ v) ≤ ws β v := by
  induction u with
  | nil => exact le_rfl
  | cons x u ih =>
    refine le_trans ?_ ih
    rw [ws_cons hσ (u ++ v), List.cons_append]
    have h1 := ws_nonneg β (false :: (u ++ v)); have h2 := ws_nonneg β (true :: (u ++ v))
    cases x <;> linarith

lemma SW_cons {β : Measure R} [IsProbabilityMeasure β] (hσ : β.map tl = β) (n : ℕ) :
    ∀ v, SW n (fun u => ws β (u ++ v)) = ws β v := by
  induction n with
  | zero => intro v; simp [SW]
  | succ n ih =>
    intro v
    rw [ws_cons hσ v, ← ih (false :: v), ← ih (true :: v), ← SW_add, SW]
    exact SW_congr fun u _ => by simp

/-- `β` is Markov of order at most two: the law of the letter at place `n + 2` given the past
depends only on the two letters before it. -/
def Mk2 (β : Measure R) : Prop :=
  ∀ n x y, ∃ κ : ℝ, ∀ u : List Bool, u.length = n →
    ws β (u ++ [x, y, true]) = κ * ws β (u ++ [x, y])

/-- A shift-invariant Markov law has one kernel. -/
lemma Mk2.kernel {β : Measure R} [IsProbabilityMeasure β] (hσ : β.map tl = β) (h : Mk2 β) :
    ∃ K : Bool → Bool → Bool → ℝ, (∀ x y, K x y false + K x y true = 1) ∧
      ∀ u x y z, ws β (u ++ [x, y, z]) = K x y z * ws β (u ++ [x, y]) := by
  let κ : Bool → Bool → ℝ := fun x y => ws β [x, y, true] / ws β [x, y]
  have h1 : ∀ u x y, ws β (u ++ [x, y, true]) = κ x y * ws β (u ++ [x, y]) := fun u x y => by
    obtain ⟨k, hk⟩ := h u.length x y
    have h2 : ws β [x, y, true] = k * ws β [x, y] := by
      rw [← SW_cons hσ u.length [x, y, true], ← SW_cons hσ u.length [x, y], ← SW_mul]
      exact SW_congr hk
    rcases (ws_nonneg β [x, y]).eq_or_lt with h0 | h0
    · have h3 := ws_app_le hσ u [x, y]
      have h4 : ws β (u ++ [x, y]) = 0 := le_antisymm (h0 ▸ h3) (ws_nonneg _ _)
      rw [hk u rfl, h4, mul_zero, mul_zero]
    · rw [hk u rfl]; simp only [κ]; rw [h2, mul_div_cancel_right₀ _ h0.ne']
  refine ⟨fun x y z => if z then κ x y else 1 - κ x y, fun x y => by simp, fun u x y z => ?_⟩
  cases z
  · have := ws_add β (u ++ [x, y])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    simp only [Bool.false_eq_true, ite_false]; rw [h1] at this; linarith
  · simpa using h1 u x y

/-- The law of the constant ray `2^∞` satisfies (10.8). -/
lemma JSineq_of_no_one {β : Measure R} (hβ : Adm β) (hσ : β.map tl = β) (h : ws β [false] = 0) :
    JSineq β := by
  have := hβ.prob
  refine JSineq_of_overlap hβ fun τ hτ => ⟨2, lt_of_eq_of_lt ?_ hτ⟩
  have h1 : ∀ x, ws β [x, false] = 0 := fun x =>
    le_antisymm (h ▸ ws_app_le hσ [x] [false]) (ws_nonneg _ _)
  have h2 : ∀ y, ws β [false, y] = 0 := fun y => by
    have := ws_add β [false]
    have h3 := ws_nonneg β [false, false]; have h4 := ws_nonneg β [false, true]
    simp only [List.cons_append, List.nil_append] at this
    cases y <;> linarith
  have h3 : act eR [true, true] = [true, false] := by decide
  have h4 : ws β [true, true] * (1 - fr β [true, true]) = 0 := by
    have h5 := fr_mul (β := β) [true, true]
    simp only [Nm, Qm, h3, h1, add_zero] at h5
    linarith
  simp only [hS, SW, List.nil_append, List.cons_append, h1, h2, h4]; simp

/-- **Theorem 20.** An admissible shift-invariant law, Markov of order at most two, is i.i.d. and
satisfies (10.8). -/
theorem theorem20 {β : Measure R} (hβ : Adm β) (hσ : β.map tl = β) (hM : Mk2 β) :
    (∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ v b, ws β (v ++ [b]) = (if b then p else 1 - p) * ws β v) ∧
      JSineq β := by
  have := hβ.prob
  have := prob_nx β
  obtain ⟨K, hK1, hK⟩ := hM.kernel hσ
  have P0 := ws_nonneg β
  have S0 : ws β [false] + ws β [true] = 1 := by
    have := ws_add β []; rw [ws_nil] at this; simpa using this.symm
  by_cases hs0 : ws β [false] = 0
  · refine ⟨⟨1, one_pos, le_rfl, fun v b => ?_⟩, JSineq_of_no_one hβ hσ hs0⟩
    have h1 : ws β (v ++ [false]) = 0 := le_antisymm (hs0 ▸ ws_app_le hσ v [false]) (P0 _)
    have := ws_add β v
    cases b <;> simp [h1] ; linarith
  -- the law of `nx`
  set P' := ws (β.map nx) with hP'
  have hK' : ∀ u x y z, P' (u ++ [x, y, z]) = K x y z * P' (u ++ [x, y]) := fun u x y z => by
    refine (hasSum_nx hβ (u ++ [x, y, z])).unique ?_
    refine ((hasSum_nx hβ (u ++ [x, y])).mul_left (K x y z)).congr_fun fun j => ?_
    rw [pj_app, pj_app, hK]
  have hK1' : ∀ x z, P' [x, z] = K true x z * P' [x] := fun x z => by
    refine (hasSum_nx hβ [x, z]).unique ?_
    refine ((hasSum_nx hβ [x]).mul_left (K true x z)).congr_fun fun j => ?_
    exact hK (List.replicate j false) true x z
  have hη : ∀ v, eta β v = ws β v - P' v := fun v => rfl
  have hηK : ∀ u x y z, eta β (u ++ [x, y, z]) = K x y z * eta β (u ++ [x, y]) :=
    fun u x y z => by rw [hη, hη, hK, hK']; ring
  have hr := fun v => eta_rho hβ v
  -- names
  set s := ws β [false] with hs
  set t := ws β [false, true] with ht
  have a1 : s = ws β [false, false] + t := ws_add β [false]
  have a2 : s = ws β [false, false] + ws β [true, false] := ws_cons hσ [false]
  have a3 : ws β [true] = ws β [true, false] + ws β [true, true] := ws_add β [true]
  have a21 : ws β [true, false] = t := by linarith
  have a121 : ws β [false, true, false] = K false true false * t := hK [] false true false
  have a221 : ws β [true, true, false] = K true true false * ws β [true, true] :=
    hK [] true true false
  have a4 : t = K false true false * t + K true true false * ws β [true, true] := by
    have := ws_cons hσ [true, false]; rw [a21, a121, a221] at this; exact this
  have a111 : ws β [false, false, false] = K false false false * ws β [false, false] :=
    hK [] false false false
  have a211 : ws β [true, false, false] = K true false false * t := by
    rw [← a21]; exact hK [] true false false
  have a5 : ws β [false, false]
      = K false false false * ws β [false, false] + K true false false * t := by
    have := ws_cons hσ [false, false]; rw [a111, a211] at this; exact this
  have hs1 : 0 < s := lt_of_le_of_ne (P0 _) (Ne.symm hs0)
  -- the masses of `1^j 2`
  have T : HasSum (fun j => ws β (pj j [])) 1 := by
    have := hasSum_nx hβ []; rwa [ws_nil] at this
  have T0 : ws β (pj 0 []) = ws β [true] := rfl
  have T1 : ws β (pj 1 []) = t := rfl
  have TS := (hasSum_nat_add_iff' 1).2 T
  simp only [Finset.sum_range_one, T0] at TS
  have TS' : HasSum (fun j => ws β (pj (j + 1) [])) s := by
    convert TS using 1; linarith
  -- `β'[1] = t + s c₁`
  have b1 : P' [false] = t + s * K false true false := by
    refine (hasSum_nx hβ [false]).unique ?_
    refine (hasSum_nat_add_iff' 1).1 ?_
    have h0 : ws β (pj 0 [false]) = t := a21
    simp only [Finset.sum_range_one, h0]
    rw [add_sub_cancel_left, mul_comm]
    refine (TS'.mul_left (K false true false)).congr_fun fun j => ?_
    have e1 : pj (j + 1) [false] = List.replicate j false ++ [false, true, false] := by
      simp [pj, List.replicate_succ']
    have e2 : pj (j + 1) [] = List.replicate j false ++ [false, true] := by
      simp [pj, List.replicate_succ']
    rw [e1, e2, hK]
  have hη1 : eta β [false] = 0 := by
    have := hr [false]
    rw [show act eR [false] = [false] by decide] at this; linarith
  have c1 : s = t + s * K false true false := by rw [← b1]; have := hη [false]; linarith
  have c1' : P' [false] = s := by linarith
  have c2' : P' [true] = 1 - s := by
    have := ws_add (β.map nx) []; rw [ws_nil] at this
    have h2 : 1 = P' [false] + P' [true] := this
    linarith
  have c11 : ws β [false, false] = s * K false true false := by linarith
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne (P0 _) fun h0 => hs1.ne' ?_
    refine TS'.unique ?_
    convert hasSum_zero using 2 with j
    have e2 : pj (j + 1) [] = List.replicate j false ++ [false, true] := by
      simp [pj, List.replicate_succ']
    refine le_antisymm ?_ (P0 _)
    rw [e2]; exact (ws_app_le hσ _ _).trans h0.ge
  have hd : K true true false ≠ 0 := fun h0 => by
    rw [h0, zero_mul, add_zero] at a4
    have : K false true false = 1 := by
      have : (K false true false - 1) * t = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h ht0.ne'
    rw [this] at c1; linarith
  have e11 : eta β [false, false] = s * (K false true false - K true false false) := by
    rw [hη, hK1', c1', c11]; ring
  have a22 : ws β [true, true] = 1 - s - t := by linarith
  have e21 : eta β [true, false] = t * (K false true false - K true true false) := by
    rw [hη, hK1', c2', a21]; rw [a22] at a4; linarith
  -- `η[11] = 0`
  have f1 : K false true false = K true false false := by
    by_contra hne
    have h0 : eta β [false, false] ≠ 0 := by
      rw [e11]; exact mul_ne_zero hs1.ne' (sub_ne_zero.2 hne)
    have ha : K false false true ≠ 0 := fun ha => by
      have h1 : ws β [false, false] = 0 := by
        have h2 : HasSum (fun j => ws β (pj (j + 1) [])) t := by
          have := hasSum_single (f := fun j => ws β (pj (j + 1) [])) 0 fun j hj => by
            obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
            have e2 : pj (i.succ + 1) [] = List.replicate i false ++ [false, false, true] := by
              simp [pj, List.replicate_succ']
            rw [e2, hK, ha, zero_mul]
          exact this
        have := TS'.unique h2
        linarith
      have h2 : K true false false = 0 := by
        rw [h1, mul_zero, zero_add] at a5
        rcases mul_eq_zero.1 a5.symm with h | h
        · exact h
        · exact absurd h ht0.ne'
      have h3 : K false true false = 0 := by
        rw [h1] at c11
        rcases mul_eq_zero.1 c11.symm with h | h
        · exact absurd h hs1.ne'
        · exact h
      exact hne (h3.trans h2.symm)
    have h1 : eta β [false, false, true] ≠ 0 := by
      have := hηK [] false false true
      simp only [List.nil_append] at this
      rw [this]; exact mul_ne_zero ha h0
    have h2 := hr [false, false, true]
    rw [show act eR [false, false, true] = [false, true, false] by decide] at h2
    have h3 := hr [false, false, true, false]
    rw [show act eR [false, false, true, false] = [false, true, false, false] by decide] at h3
    have h4 := hηK [false] false true false
    have h5 := hηK [false] true false false
    simp only [List.cons_append, List.nil_append] at h4 h5
    rw [h5, h4, h2] at h3
    have : (K false true false - K true false false) * eta β [false, false, true] = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hne (sub_eq_zero.1 h)
    · exact h1 h
  -- `η[21] = 0`
  have f2 : K false true false = K true true false := by
    by_contra hne
    have h0 : eta β [true, false] ≠ 0 := by
      rw [e21]; exact mul_ne_zero ht0.ne' (sub_ne_zero.2 hne)
    have g1 := hr [true, false]
    rw [show act eR [true, false] = [true, true] by decide] at g1
    have g2 := hr [true, false, false]
    rw [show act eR [true, false, false] = [true, true, true] by decide] at g2
    have g3 := hηK [] true false false
    have g4 := hηK [] true true true
    simp only [List.nil_append] at g3 g4
    rw [g4, g3, g1] at g2
    have g5 : K true true true = K true false false := by
      have : (K true true true - K true false false) * eta β [true, false] = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h h0
    have g6 : K true false true ≠ 0 := by
      have h1 := hK1 true true; have h2 := hK1 true false
      have : K true false true = K true true false := by linarith
      rwa [this]
    have g7 := hηK [] true false true
    simp only [List.nil_append] at g7
    have g8 : eta β [true, false, true] ≠ 0 := by rw [g7]; exact mul_ne_zero g6 h0
    have g9 := hr [true, false, true]
    rw [show act eR [true, false, true] = [true, true, false] by decide] at g9
    have g10 := hr [true, false, true, false]
    rw [show act eR [true, false, true, false] = [true, true, false, true] by decide] at g10
    have g11 := hηK [true] false true false
    have g12 := hηK [true] true false true
    simp only [List.cons_append, List.nil_append] at g11 g12
    rw [g12, g11, g9] at g10
    have g13 : K true false true = K false true false := by
      have : (K true false true - K false true false) * eta β [true, false, true] = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h g8
    have h1 := hK1 true true; have h2 := hK1 true false
    exact hne (by linarith)
  -- all kernels agree
  set c := K false true false with hc
  have e21' : eta β [true, false] = 0 := by rw [e21, ← f2]; ring
  have hsc : s = c := by
    rw [hη, hK1', c2', a21, ← f2] at e21'; linarith
  have hc0 : c ≠ 0 := by rw [f2]; exact hd
  have hac : K false false false = c := by
    rw [c11, ← f1] at a5
    have : s * c * (K false false false - c) = 0 := by
      have e : t = s * (1 - c) := by linarith
      rw [e] at a5; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero hs1.ne' hc0)
    · linarith
  have hall : ∀ x y, K x y false = c := fun x y => by
    cases x <;> cases y
    · exact hac
    · rfl
    · exact f1.symm
    · exact f2.symm
  have hc1 : c < 1 := by
    have : t = s * (1 - c) := by linarith
    by_contra h
    push Not at h
    have : s * (1 - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs1.le (by linarith)
    linarith
  have h1 : ∀ v, ws β (v ++ [false]) = c * ws β v := fun v => by
    rcases List.eq_nil_or_concat' v with rfl | ⟨w, y, rfl⟩
    · rw [ws_nil, mul_one]; exact hsc
    rcases List.eq_nil_or_concat' w with rfl | ⟨u, x, rfl⟩
    · cases y
      · change ws β [false, false] = c * s; rw [c11]; ring
      · change ws β [true, false] = c * ws β [true]; rw [a21]
        have : ws β [true] = 1 - s := by linarith
        rw [this]; rw [hsc] at c1 ⊢; linarith
    · have := hK u x y false
      rw [hall] at this; simpa using this
  have h2 : ∀ v b, ws β (v ++ [b]) = (if b then 1 - c else 1 - (1 - c)) * ws β v := fun v b => by
    have := ws_add β v
    cases b
    · rw [h1]; simp
    · rw [h1] at this; simp only [ite_true]; linarith
  have hcp : 0 < c := by rw [← hsc]; exact hs1
  refine ⟨⟨1 - c, by linarith, by linarith, h2⟩, ?_⟩
  refine theorem19a_markov hβ (n₀ := 0) (r := 0) (π := fun _ => 1 - c)
    (fun _ _ => ⟨by linarith, by linarith⟩) fun u s _ _ => ?_
  rw [h2]; simp

end Ray
end DZ
end Kol
