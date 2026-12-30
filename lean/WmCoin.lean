import WmLev

/-!
# structure/self-reading-model, Section 5: counting choices of the bits

The bits of one level are independent fair coins; here this is counting in `Fin M → Bool`.
`tail_count`: a signed sum is rarely large. `guess_count`: if each bit in S is a function of the bits before
it, at most the share 2^(−|S|) of the choices is left.
-/

namespace Kol.Wm
open Finset

lemma sg_xor (a b : Bool) : sg (a ^^ b) = sg a*sg b := by cases a <;> cases b <;> norm_num [sg]
lemma sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> norm_num [sg]
lemma sg_sq (b : Bool) : sg b*sg b = 1 := by cases b <;> norm_num [sg]
lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> norm_num [sg]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma exp_count (a : ι → ℝ) (V t : ℝ) (hV : ∑ i, a i^2 ≤ V) :
    ∑ β : ι → Bool, Real.exp (t*∑ i, sg (β i)*a i) ≤ 2^Fintype.card ι*Real.exp (t^2*V/2) := by
  have e : ∀ β : ι → Bool, Real.exp (t*∑ i, sg (β i)*a i) = ∏ i, Real.exp (t*(sg (β i)*a i)) := fun β => by
    rw [← Real.exp_sum,mul_sum]
  simp only [e]
  rw [← Fintype.prod_sum (fun i (b : Bool) => Real.exp (t*(sg b*a i)))]
  calc _ ≤ ∏ i : ι, 2*Real.exp ((t*a i)^2/2) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun b _ => (Real.exp_pos _).le) fun i _ => ?_
        have := Real.cosh_le_exp_half_sq (t*a i)
        rw [Real.cosh_eq] at this
        rw [Fintype.sum_bool]
        have h1 : t*(sg true*a i) = -(t*a i) := by simp [sg]
        have h2 : t*(sg false*a i) = t*a i := by simp [sg]
        rw [h1,h2]; linarith
    _ = 2^Fintype.card ι*Real.exp (∑ i, (t*a i)^2/2) := by
        rw [prod_mul_distrib,Real.exp_sum]; simp
    _ ≤ _ := by
        gcongr
        rw [← sum_div]
        have : ∑ i, (t*a i)^2 = t^2*∑ i, a i^2 := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hV (sq_nonneg t)
        linarith

lemma tail_one (a : ι → ℝ) {V l : ℝ} (V0 : 0 < V) (l0 : 0 ≤ l) (hV : ∑ i, a i^2 ≤ V) :
    (#{β : ι → Bool | l < ∑ i, sg (β i)*a i} : ℝ) ≤ 2^Fintype.card ι*Real.exp (-(l^2/(2*V))) := by
  have h := exp_count a V (l/V) hV
  have k : (#{β : ι → Bool | l < ∑ i, sg (β i)*a i} : ℝ)*Real.exp (l/V*l) ≤
      ∑ β : ι → Bool, Real.exp (l/V*∑ i, sg (β i)*a i) := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun β hβ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mem_filter.1 hβ).2.le (by positivity))
  have := k.trans h
  rw [← le_div_iff₀ (Real.exp_pos _),mul_div_assoc,← Real.exp_sub] at this
  refine this.trans (le_of_eq ?_)
  congr 2; field_simp; ring

/-- A signed sum is larger than l for at most the share 2exp(−l²/2V) of the signs. -/
theorem tail_count (a : ι → ℝ) {V l : ℝ} (V0 : 0 < V) (l0 : 0 ≤ l) (hV : ∑ i, a i^2 ≤ V) :
    (#{β : ι → Bool | l < |∑ i, sg (β i)*a i|} : ℝ) ≤ 2^Fintype.card ι*(2*Real.exp (-(l^2/(2*V)))) := by
  have h1 := tail_one a V0 l0 hV
  have h2 := tail_one (fun i => -a i) V0 l0 (by simpa using hV)
  have : (#{β : ι → Bool | l < |∑ i, sg (β i)*a i|} : ℝ) ≤
      #{β : ι → Bool | l < ∑ i, sg (β i)*a i}+#{β : ι → Bool | l < ∑ i, sg (β i)*(-a i)} := by
    norm_cast
    refine le_trans (card_le_card fun β hβ => ?_) (card_union_le _ _)
    have := (mem_filter.1 hβ).2
    rw [mem_union,mem_filter,mem_filter]
    rcases lt_abs.1 this with k | k
    · exact Or.inl ⟨mem_univ _,k⟩
    · exact Or.inr ⟨mem_univ _,by simpa using k⟩
  linarith

/-- If each bit in S is a function of the bits before it, there are at most 2^(M−|S|) choices. -/
theorem guess_count {M : ℕ} (S : Finset (Fin M)) (g : Fin M → (Fin M → Bool) → Bool)
    (hg : ∀ i ∈ S, ∀ β β' : Fin M → Bool, (∀ j < i, β j = β' j) → g i β = g i β') :
    (#{β : Fin M → Bool | ∀ i ∈ S, β i = g i β} : ℝ) ≤ 2^M*(1/2)^#S := by
  have c : #{β : Fin M → Bool | ∀ i ∈ S, β i = g i β} ≤ #(univ : Finset (↥(Sᶜ) → Bool)) := by
    refine card_le_card_of_injOn (fun β i => β i.1) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro β hβ β' hβ' e
    have h := (mem_filter.1 (mem_coe.1 hβ)).2; have h' := (mem_filter.1 (mem_coe.1 hβ')).2
    funext i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      by_cases hi : i ∈ S
      · rw [h i hi,h' i hi]; exact hg i hi β β' ih
      · exact congrFun e ⟨i,mem_compl.2 hi⟩
  have s : #S ≤ M := by simpa using card_le_univ S
  have e : (#(univ : Finset (↥(Sᶜ) → Bool)) : ℝ) = 2^(M-#S) := by
    rw [card_univ,Fintype.card_fun]; simp
  calc _ ≤ (#(univ : Finset (↥(Sᶜ) → Bool)) : ℝ) := by exact_mod_cast c
    _ = 2^(M-#S) := e
    _ = _ := by
      rw [one_div,inv_pow,← div_eq_mul_inv,eq_div_iff (by positivity),← pow_add]; congr 1; omega

/-- Two lists of rare events do not fill the space. -/
lemma union_two {κ κ' : Type} {M : ℕ} (T : Finset κ) (T' : Finset κ') (A : κ → (Fin M → Bool) → Prop)
    (A' : κ' → (Fin M → Bool) → Prop) {p q : ℝ}
    (h : ∀ t ∈ T, ∀ X : Finset (Fin M → Bool), (∀ β ∈ X, A t β) → (#X : ℝ) ≤ 2^M*p)
    (h' : ∀ t ∈ T', ∀ X : Finset (Fin M → Bool), (∀ β ∈ X, A' t β) → (#X : ℝ) ≤ 2^M*q)
    (l : #T*p+#T'*q < 1) : ∃ β : Fin M → Bool, (∀ t ∈ T, ¬ A t β) ∧ ∀ t ∈ T', ¬ A' t β := by
  classical
  by_contra! n
  have c : (univ : Finset (Fin M → Bool)) ⊆
      (T.biUnion fun t => univ.filter (A t)) ∪ T'.biUnion fun t => univ.filter (A' t) := fun β _ => by
    rw [mem_union,mem_biUnion,mem_biUnion]
    by_cases k : ∃ t ∈ T, A t β
    · obtain ⟨t,t1,t2⟩ := k; exact Or.inl ⟨t,t1,mem_filter.2 ⟨mem_univ _,t2⟩⟩
    · push Not at k
      obtain ⟨t,t1,t2⟩ := n β k
      exact Or.inr ⟨t,t1,mem_filter.2 ⟨mem_univ _,t2⟩⟩
  have c1 := (card_le_card c).trans (card_union_le _ _)
  have a : (#(T.biUnion fun t => univ.filter (A t)) : ℝ) ≤ #T*(2^M*p) := by
    refine le_trans (Nat.cast_le.2 card_biUnion_le) ?_
    push_cast
    refine (sum_le_card_nsmul _ _ _ fun t ht => h t ht _ fun β hβ => (mem_filter.1 hβ).2).trans ?_
    rw [nsmul_eq_mul]
  have b : (#(T'.biUnion fun t => univ.filter (A' t)) : ℝ) ≤ #T'*(2^M*q) := by
    refine le_trans (Nat.cast_le.2 card_biUnion_le) ?_
    push_cast
    refine (sum_le_card_nsmul _ _ _ fun t ht => h' t ht _ fun β hβ => (mem_filter.1 hβ).2).trans ?_
    rw [nsmul_eq_mul]
  have u : (#(univ : Finset (Fin M → Bool)) : ℝ) = 2^M := by simp
  have c2 : (2 : ℝ)^M ≤ #T*(2^M*p)+#T'*(2^M*q) := by
    rw [← u]; refine le_trans (Nat.cast_le.2 c1) ?_
    push_cast; rw [u]; exact add_le_add a b
  have p0 : (0 : ℝ) < 2^M := by positivity
  nlinarith

/-- A sum of signs σ(y) times the coin of the block l(y), as a sum over the blocks. -/
theorem block_tail {M : ℕ} (Y : Finset ℕ) (l : ℕ → ℕ) (hl : ∀ y ∈ Y, l y < M) (σ : ℕ → Bool) {hi : ℕ}
    (h0 : 0 < hi) (hh : ∀ b, #{y ∈ Y | l y = b} ≤ hi) (hY : #Y ≤ M) (M0 : 0 < M) {t : ℝ} (t0 : 0 ≤ t)
    (X : Finset (Fin M → Bool)) (β' : (Fin M → Bool) → ℕ → Bool) (hb : ∀ β (i : Fin M), β' β i = β i)
    (hX : ∀ β ∈ X, t < |∑ y ∈ Y, sg (β' β (l y) ^^ σ y)|) :
    (#X : ℝ) ≤ 2^M*(2*Real.exp (-(t^2/(2*(hi*M))))) := by
  set a : Fin M → ℝ := fun i => ∑ y ∈ Y with l y = i, sg (σ y) with ha
  have a1 : ∀ i, |a i| ≤ #{y ∈ Y | l y = i} := fun i =>
    (abs_sum_le_sum_abs _ _).trans (by simp [sg_abs])
  have tot : ∑ i : Fin M, (#{y ∈ Y | l y = i} : ℝ) ≤ M := by
    have : ∑ i : Fin M, #{y ∈ Y | l y = i} = #Y := by
      rw [Fin.sum_univ_eq_sum_range (fun i => #{y ∈ Y | l y = i})]
      exact (card_eq_sum_card_fiberwise fun y hy => mem_coe.2 (mem_range.2 (hl y hy))).symm
    exact_mod_cast this.trans_le hY
  have V : ∑ i, a i^2 ≤ hi*M := by
    calc _ ≤ ∑ i : Fin M, (hi : ℝ)*#{y ∈ Y | l y = i} := sum_le_sum fun i _ => by
          have h1 := a1 i
          have h2 : (#{y ∈ Y | l y = i} : ℝ) ≤ hi := by exact_mod_cast hh i
          rw [← sq_abs,sq]
          exact mul_le_mul (h1.trans h2) h1 (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left tot (by positivity)
  have key : ∀ β : Fin M → Bool, ∑ y ∈ Y, sg (β' β (l y) ^^ σ y) = ∑ i, sg (β i)*a i := fun β => by
    have : ∑ i : Fin M, sg (β i)*a i = ∑ i ∈ range M, sg (β' β i)*∑ y ∈ Y with l y = i, sg (σ y) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => sg (β' β i)*∑ y ∈ Y with l y = i, sg (σ y))]
      exact sum_congr rfl fun i _ => by rw [hb]
    rw [this,← sum_fiberwise_of_maps_to (fun y hy => mem_range.2 (hl y hy))]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y hy => by rw [sg_xor,(mem_filter.1 hy).2]
  have := tail_count a (by positivity) t0 V
  rw [Fintype.card_fin] at this
  refine le_trans ?_ this
  exact_mod_cast card_le_card fun β hβ => mem_filter.2 ⟨mem_univ _,by rw [← key]; exact hX β hβ⟩

end Kol.Wm
