import BcZ

/-!
# structure/balanced-columns, Section 3: Proposition 3 for laws, and Theorem 1(b)

* `lawInv`: a law on Y as a finitely additive shift-invariant function;
* `prop_three_law`: **Proposition 3**, for a law on Y ⊆ X_K with h-starts of probability (2/3)^h;
* `one_b_rate`: the count for a law on Z, from any bound B·β^j for the lengths of the tiles of K;
* `one_b`, `one_b_sum`: **Theorem 1(b)** with 1/log(1+log(5/3)).
-/

namespace Kol.Bc
open Finset Filter Topology Oa MeasureTheory
open Kol.Strips Kol.DZ Kol.TT Kol.TZ Kol.OM

variable {k : ℕ} {Y : Set (ℤ → Bool)} {μ : Measure (ℤ → Bool)}

/-- A law on Y as an invariant function on the closed and open sets. -/
noncomputable def lawInv [IsProbabilityMeasure μ] (hX : Y ⊆ Xs) (inv : MeasurePreserving (zsh 1) μ μ)
    (supp : μ Yᶜ = 0) : Inv Y ℝ where
  m A := μ.real A
  congr A B _ _ h := by
    refine measureReal_congr ?_
    filter_upwards [(show ∀ᵐ y ∂μ, y ∈ Y from supp)] with y hy
    exact h y hy
  add A B _ cB h := by
    have z : μ.real (A ∩ B) = 0 := by
      rw [measureReal_def,measure_mono_null (show A ∩ B ⊆ Yᶜ from fun y hy hY => h y hY hy.1 hy.2) supp]; rfl
    have := measureReal_union_add_inter (μ := μ) (s := A) (t := B) cB.1.measurableSet
    rwa [z,add_zero] at this
  shift A n cA := (mp_zsh ⟨inferInstance,inv,measure_mono_null (Set.compl_subset_compl.2 hX) supp⟩ n).measureReal_preimage cA.1.measurableSet.nullMeasurableSet

/-- **Proposition 3 for a law.** V contains the phases of the k-starts of Y, and is not everything. -/
theorem prop_three_law [IsProbabilityMeasure μ] (hY : Y ⊆ FC.Yh)
    (inv : MeasurePreserving (zsh 1) μ μ) (supp : μ Yᶜ = 0)
    (hs : ∀ h, μ.real {y | St h y} = (2/3 : ℝ)^h) {V : Finset (List.Vector Bool k)}
    (hV : ∀ y ∈ Y, St k y → (⟨DZ.kp k y,DZ.length_kp k y⟩ : List.Vector Bool k) ∈ V)
    (h0 : V ≠ univ) {B α : ℝ} (hB : 1 ≤ B) (hα : 0 < α)
    (hl : ∀ y ∈ Y, ∀ e : Ed k, y ∈ Ty e → ∀ j ≤ k, (el 1 2 j e : ℝ) ≤ B*2^(α*j)) :
    (k : ℝ)+1 ≤ (1+Real.logb 2 (B*V.card^2))*((1+α)^V.card-1)/α := by
  classical
  have hX : Y ⊆ Xs := fun y hy => Yh_Xs (hY hy)
  let F := lawInv hX inv supp
  let E : Finset (Ed k) := univ.filter fun e => ∃ y ∈ Y, y ∈ Ty e
  have out : ∀ e ∉ E, F.m (Ty e) = 0 := fun e he => by
    rw [← F.empty]
    refine F.congr _ _ (clopen_Ty e) isClopen_empty fun y hy => ⟨fun h => ?_,fun h => h.elim⟩
    exact he (mem_filter.2 ⟨mem_univ _,y,hy,h⟩)
  refine prop_three (E := E) (x := fun e => (3/2 : ℝ)^k*F.m (Ty e)) (fun e he => ?_) h0 ?_
    (fun e => mul_nonneg (by positivity) measureReal_nonneg) (fun j hj => ?_) hB hα fun e he => ?_
  · obtain ⟨-,y,hy,h1,h2,-⟩ := mem_filter.1 he
    have := hV y hy h1
    rwa [show (⟨DZ.kp k y,DZ.length_kp k y⟩ : List.Vector Bool k) = e.1 from Subtype.ext h2] at this
  · refine mem_Circ.2 ⟨fun e he => by simp only [out e he,mul_zero],fun t => ?_⟩
    rw [← mul_sum,F.kirchhoff hX t,mul_sum]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp
  · obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le' hj
    have g := F.tiles hX h j
    change _ = μ.real _ at g
    rw [hs] at g
    simp only [nsmul_eq_mul] at g
    calc _ = (3/2 : ℝ)^(h+j)*∑ e : Ed (h+j), (el 1 2 j e : ℝ)*F.m (Ty e) := by
            rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
      _ = (3/2 : ℝ)^j := by
            rw [g,pow_add,mul_right_comm,← mul_pow]; norm_num
  · obtain ⟨-,y,hy,h⟩ := mem_filter.1 he
    exact hl y hy e h

/-- The count for a law on Z, from a bound for the lengths of the tiles of K. -/
theorem one_b_rate [IsProbabilityMeasure μ] (inv : MeasurePreserving (zsh 1) μ μ)
    (supp : μ Zsᶜ = 0) (hs : ∀ h, μ.real {y | St h y} = (2/3 : ℝ)^h) {B β : ℝ} (hB : 1 ≤ B)
    (hβ : 1 < β) (hl : ∀ j x, ((P^[j] (x+1)-P^[j] x : ℕ) : ℝ) ≤ B*β^j) {c : ℝ}
    (hc : c < 1/Real.logb 2 (1+Real.logb 2 β)) :
    ∀ᶠ k : ℕ in atTop, c*Real.logb 2 k ≤ (count (k+1) : ℝ)-count k := by
  classical
  have a0 : 0 < Real.logb 2 β := Real.logb_pos (by norm_num) hβ
  have l0 : 0 < Real.logb 2 (1+Real.logb 2 β) := Real.logb_pos (by norm_num) (by linarith)
  rw [lt_div_iff₀ l0] at hc
  obtain ⟨k₀,h0⟩ := asym a0 hB hc
  filter_upwards [eventually_ge_atTop k₀] with k hk
  rw [count_real]
  refine h0 k hk _ ?_
  have ve := Vt_card (V := branches k) fun _ => branches_length
  by_cases g : Vt k (branches k) = univ
  · left; rw [← ve,g,card_univ,card_vector,Fintype.card_bool]
  right
  rw [← ve]
  refine prop_three_law Zs_Yh inv supp hs
    (fun y hy hS => mem_filter.2 ⟨mem_univ _,phase_fork hy hS⟩) g hB a0 fun y hy e he j hj => ?_
  obtain ⟨x,rfl⟩ := type_real (Zs_Yh hy) he
  rw [el_K hj,Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
    Real.rpow_natCast]
  exact hl j x

/-- The constant 1/log(1+log(5/3)) = 1.255… -/
noncomputable def cB : ℝ := 1/Real.logb 2 (1+Real.logb 2 (5/3))

/-- **Theorem 1(b)**, the increments. -/
theorem one_b [IsProbabilityMeasure μ] (inv : MeasurePreserving (zsh 1) μ μ)
    (supp : μ Zsᶜ = 0) (hs : ∀ h, μ.real {y | St h y} = (2/3 : ℝ)^h) {c : ℝ} (hc : c < cB) :
    ∀ᶠ k : ℕ in atTop, c*Real.logb 2 k ≤ (count (k+1) : ℝ)-count k :=
  one_b_rate inv supp hs (B := 2) (by norm_num) (by norm_num)
    (fun j x => by linarith [len_le j x]) hc

lemma logb_lt {a : ℝ} {p q : ℕ} (a0 : 0 < a) (q0 : 0 < q) (h : a^q < 2^p) :
    Real.logb 2 a < p/q := by
  have q1 : (0 : ℝ) < q := by exact_mod_cast q0
  rw [lt_div_iff₀ q1,mul_comm,← Real.logb_pow,Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity),
    Real.rpow_natCast]
  exact h

set_option exponentiation.threshold 40000 in
lemma cB_gt : 1.255 < cB := by
  have a : Real.logb 2 (5/3) < (737 : ℕ)/(1000 : ℕ) := logb_lt (by norm_num) (by norm_num) (by norm_num)
  have a0 : 0 < Real.logb 2 (5/3) := Real.logb_pos (by norm_num) (by norm_num)
  have b : Real.logb 2 1.737 < (200 : ℕ)/(251 : ℕ) := logb_lt (by norm_num) (by norm_num) (by norm_num)
  have c := Real.logb_le_logb_of_le (b := 2) (by norm_num) (show 0 < 1+Real.logb 2 (5/3) by linarith)
    (show 1+Real.logb 2 (5/3) ≤ 1.737 by push_cast at a; linarith)
  rw [cB,lt_div_iff₀ (Real.logb_pos (by norm_num) (by linarith))]
  push_cast at b; linarith

set_option exponentiation.threshold 40000 in
lemma cA_gt : 1.505 < cA := by
  have a : Real.logb 2 3 < (24727 : ℕ)/(15601 : ℕ) := logb_lt (by norm_num) (by norm_num) (by norm_num)
  have b : Real.logb 2 (24727/15601) < (200 : ℕ)/(301 : ℕ) :=
    logb_lt (by norm_num) (by norm_num) (by norm_num)
  have c := Real.logb_le_logb_of_le (b := 2) (by norm_num) (show 0 < Real.logb 2 3 by linarith [log3])
    (show Real.logb 2 3 ≤ 24727/15601 by push_cast at a; linarith)
  rw [cA,lt_div_iff₀ (Real.logb_pos (by norm_num) (by linarith [log3]))]
  push_cast at b; linarith

lemma rate_pos {β : ℝ} (hβ : 1 < β) : 0 < 1/Real.logb 2 (1+Real.logb 2 β) :=
  one_div_pos.2 (Real.logb_pos (by norm_num)
    (by linarith [Real.logb_pos (b := 2) (by norm_num) hβ]))

/-- **Theorem 1(b)**, the growth of v. -/
theorem one_b_sum [IsProbabilityMeasure μ] (inv : MeasurePreserving (zsh 1) μ μ)
    (supp : μ Zsᶜ = 0) (hs : ∀ h, μ.real {y | St h y} = (2/3 : ℝ)^h) {c : ℝ} (hc : c < cB) :
    ∀ᶠ n : ℕ in atTop, c*(n*Real.logb 2 n) ≤ (count n : ℝ) :=
  to_sum (rate_pos (by norm_num)) (fun _ => one_b inv supp hs) hc

end Kol.Bc
#print axioms Kol.Bc.prop_three_law
#print axioms Kol.Bc.one_b_rate
#print axioms Kol.Bc.one_b
#print axioms Kol.Bc.cA_gt
#print axioms Kol.Bc.cB_gt
#print axioms Kol.Bc.one_b_sum
