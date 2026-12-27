import KolakoskiCore.Range

/-!
# The range theorem: the chunk code and counting, in a form that does not use the
complexity bound (C)

Chunk: starts `c ≤ x < c + 2^I`, window length `L = 3m`.
- `Ltop j` is top(Λ_j), with Λ_j = [σ^j c, σ^j(c + T + L)].
- `Otop j x` is top(Ω_j(x)), with Ω_j(x) = [σ^j x, σ^j(x + L)].
- `δ j x = Ltop j − Otop j x`.

`code_inj` is Lemma 5. `low_card_gen` and `chunk_sum_gen` are Lemma 6 for an arbitrary chunk
exponent I, threshold θ and word set W (every window `S.window m x` of a chunk lies in W), under
the counting hypothesis `2 |W| 16^θ (16/15)^I < 2^I`. `low_card` and `chunk_sum` are the instance
I = 8m, θ = ⌊m/2⌋, W = all words (count 2^{3m}), so they need no complexity bound.
-/

namespace Kol
namespace RG
namespace Sys

open Finset

variable (S : Sys) (m I c : ℕ)

def Ltop (j : ℕ) : ℤ := S.top (S.it j c) (S.it j (c + 2 ^ I + 3 * m) - S.it j c)

def Otop (j x : ℕ) : ℤ := S.top (S.it j x) (S.it j (x + 3 * m) - S.it j x)

def δ (j x : ℕ) : ℤ := S.Ltop m I c j - S.Otop m j x

def window (x : ℕ) : Fin (3 * m) → Bool := fun i => S.x (x + i)

def code (x : ℕ) : (Fin (3 * m) → Bool) × (Fin I → ℤ) :=
  (S.window m x, fun j => S.δ m I c j x)

variable {S m I c}

lemma Otop_le_Ltop {j x : ℕ} (h1 : c ≤ x) (h2 : x < c + 2 ^ I) : S.Otop m j x ≤ S.Ltop m I c j := by
  have a1 := S.it_mono j h1
  have a2 := S.it_mono j (show x ≤ x + 3 * m by omega)
  have a3 := S.it_mono j (show x + 3 * m ≤ c + 2 ^ I + 3 * m by omega)
  have a4 := S.it_mono j (show c ≤ c + 2 ^ I + 3 * m by omega)
  exact S.top_mono a1 (by omega)

lemma δ_nonneg {j x : ℕ} (h1 : c ≤ x) (h2 : x < c + 2 ^ I) : 0 ≤ S.δ m I c j x := by
  have := Otop_le_Ltop (S := S) (m := m) (j := j) h1 h2; unfold δ; linarith

/-- The invariant of Lemma 5's induction at level j. -/
def Inv (S : Sys) (m j x x' : ℕ) : Prop :=
  Agree S.x (S.it j x) (S.it j x') (S.it j (x + 3 * m) - S.it j x) ∧
  S.it j (x + 3 * m) - S.it j x = S.it j (x' + 3 * m) - S.it j x' ∧
  2 ^ j * ((S.it j x' : ℤ) - S.it j x) = 3 ^ j * ((x' : ℤ) - x)

lemma Inv.heights {j x x' : ℕ} (hI : Inv S m j x x') (hδ : S.δ m I c j x = S.δ m I c j x') :
    S.h (S.it j x) = S.h (S.it j x') := by
  obtain ⟨hg, hn, -⟩ := hI
  have hr := S.top_rel hg
  have ho : S.Otop m j x = S.Otop m j x' := by unfold δ at hδ; linarith
  unfold Otop at ho
  rw [← hn] at ho
  linarith

lemma Inv.step {j x x' : ℕ} (hI : Inv S m j x x') (hh : S.h (S.it j x) = S.h (S.it j x')) :
    Inv S m (j + 1) x x' := by
  obtain ⟨hg, hn, hd⟩ := hI
  set n := S.it j (x + 3 * m) - S.it j x
  have e1 : S.it j (x + 3 * m) = S.it j x + n := by
    have := S.it_mono j (show x ≤ x + 3 * m by omega); omega
  have e2 : S.it j (x' + 3 * m) = S.it j x' + n := by
    have := S.it_mono j (show x' ≤ x' + 3 * m by omega); omega
  have hl := S.σ_len hg
  refine ⟨?_, ?_, ?_⟩
  · simp only [it_succ, e1]; exact S.hE _ _ _ hg hh
  · simp only [it_succ, e1, e2]; exact hl
  · simp only [it_succ]
    have f := S.F2 (S.it j x) (S.it j x')
    rw [hh, sub_self, mul_zero, add_zero] at f
    rw [pow_succ, pow_succ]
    linear_combination (2 ^ j : ℤ) * f + 3 * hd

/-- **Lemma 5 (injectivity).** The code is injective on the chunk; no hypothesis on h. -/
theorem code_inj {x x' : ℕ} (h1 : c ≤ x) (h2 : x < c + 2 ^ I) (h1' : c ≤ x') (h2' : x' < c + 2 ^ I)
    (he : S.code m I c x = S.code m I c x') : x = x' := by
  wlog hlt : x < x' generalizing x x'
  · rcases Nat.lt_or_ge x' x with h | h
    · exact (this h1' h2' h1 h2 he.symm h).symm
    · omega
  exfalso
  have hw := congrArg Prod.fst he
  have hd := congrArg Prod.snd he
  simp only [code] at hw hd
  have hδ : ∀ j < I, S.δ m I c j x = S.δ m I c j x' := fun j hj => congrFun hd ⟨j, hj⟩
  rcases Nat.eq_zero_or_pos I with hI0 | hIpos
  · subst hI0; simp at h2 h2'; omega
  have inv : ∀ j < I, Inv S m j x x' := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun i hi => ?_, by simp [it], by simp [it]⟩
      simp only [it, Function.iterate_zero, id] at hi ⊢
      exact congrFun hw ⟨i, by omega⟩
    | succ j ih =>
      have ihj := ih (by omega)
      exact ihj.step (ihj.heights (hδ j (by omega)))
  have last := inv (I - 1) (by omega)
  have fin := last.step (last.heights (hδ (I - 1) (by omega)))
  obtain ⟨-, -, hdist⟩ := fin
  rw [show I - 1 + 1 = I by omega] at hdist
  have hmono := S.it_mono I hlt.le
  have hnat : 2 ^ I * (S.it I x' - S.it I x) = 3 ^ I * (x' - x) := by
    have : ((2 ^ I * (S.it I x' - S.it I x) : ℕ) : ℤ) = ((3 ^ I * (x' - x) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hmono, Nat.cast_sub hlt.le]; exact hdist
    exact_mod_cast this
  have hdvd : 2 ^ I ∣ x' - x := by
    have hc : Nat.Coprime (2 ^ I) (3 ^ I) := Nat.Coprime.pow _ _ (by norm_num)
    exact hc.dvd_of_dvd_mul_left ⟨_, hnat.symm⟩
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-! ### Counting (Lemma 6) -/

lemma geom16 (S : ℕ) : ∑ a ∈ range (S + 1), ((1 : ℚ) / 16) ^ a ≤ 16 / 15 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0 : ℚ) ≤ (1 / 16) ^ (S + 1) := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

/-- Vectors in ℕ^I with sum ≤ S number at most 16^S (16/15)^I (generating function, z = 1/16). -/
lemma vec_count (I S : ℕ) :
    (((Fintype.piFinset fun _ : Fin I => range (S + 1)).filter fun v => ∑ i, v i ≤ S).card : ℚ) ≤
      16 ^ S * (16 / 15) ^ I := by
  set A := (Fintype.piFinset fun _ : Fin I => range (S + 1)).filter fun v => ∑ i, v i ≤ S
  have h1 : (A.card : ℚ) ≤ ∑ v ∈ A, (16 : ℚ) ^ S * ∏ i, ((1 : ℚ) / 16) ^ (v i) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun v hv => ?_
    simp only [A, mem_filter] at hv
    rw [prod_pow_eq_pow_sum, one_div_pow, Nat.cast_one]
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hv.2
  have h2 : ∑ v ∈ A, (16 : ℚ) ^ S * ∏ i, ((1 : ℚ) / 16) ^ (v i) ≤
      ∑ v ∈ Fintype.piFinset fun _ : Fin I => range (S + 1), (16 : ℚ) ^ S * ∏ i, ((1 : ℚ) / 16) ^ (v i) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have h3 : ∑ v ∈ Fintype.piFinset fun _ : Fin I => range (S + 1), ∏ i, ((1 : ℚ) / 16) ^ (v i) =
      (∑ a ∈ range (S + 1), ((1 : ℚ) / 16) ^ a) ^ I := by
    rw [← Finset.prod_univ_sum (t := fun _ : Fin I => range (S + 1)) (f := fun _ a => ((1 : ℚ) / 16) ^ a)]
    simp
  have h4 : (∑ a ∈ range (S + 1), ((1 : ℚ) / 16) ^ a) ^ I ≤ (16 / 15) ^ I :=
    pow_le_pow_left₀ (by positivity) (geom16 S) I
  calc (A.card : ℚ) ≤ _ := h1.trans h2
    _ = 16 ^ S * ∑ v ∈ Fintype.piFinset fun _ : Fin I => range (S + 1), ∏ i, ((1 : ℚ) / 16) ^ (v i) := by
        rw [mul_sum]
    _ ≤ 16 ^ S * (16 / 15) ^ I := by rw [h3]; gcongr

lemma consts (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℚ) * (2 ^ (3 * m) * (16 ^ (m / 2) * (16 / 15) ^ (8 * m))) < 2 ^ (8 * m) := by
  have a : (16 : ℚ) ^ (m / 2) ≤ 4 ^ m := by
    rw [show (16 : ℚ) = 4 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have b : ((16 : ℚ) / 15) ^ (8 * m) ≤ 2 ^ m := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) m
  have c : (2 : ℚ) * (2 ^ (3 * m) * (4 ^ m * 2 ^ m)) < 2 ^ (8 * m) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_succ']
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  calc (2 : ℚ) * (2 ^ (3 * m) * (16 ^ (m / 2) * (16 / 15) ^ (8 * m)))
      ≤ 2 * (2 ^ (3 * m) * (4 ^ m * 2 ^ m)) := by gcongr
    _ < _ := c

/-- Fewer than half the starts of a chunk have deficit total ≤ θ, when all windows lie in W and
`2 |W| 16^θ (16/15)^I < 2^I`. -/
theorem low_card_gen (W : Finset (Fin (3 * m) → Bool))
    (hW : ∀ x ∈ Ico c (c + 2 ^ I), S.window m x ∈ W) (θ : ℕ)
    (hcnt : (2 : ℚ) * (W.card * (16 ^ θ * (16 / 15) ^ I)) < 2 ^ I) :
    2 * ((Ico c (c + 2 ^ I)).filter fun x => ∑ j ∈ range I, S.δ m I c j x ≤ (θ : ℤ)).card
      < 2 ^ I := by
  set low := (Ico c (c + 2 ^ I)).filter fun x => ∑ j ∈ range I, S.δ m I c j x ≤ (θ : ℤ)
  set tgt := W ×ˢ
    ((Fintype.piFinset fun _ : Fin I => range (θ + 1)).filter fun v => ∑ i, v i ≤ θ)
  let f : ℕ → (Fin (3 * m) → Bool) × (Fin I → ℕ) :=
    fun x => (S.window m x, fun j => (S.δ m I c j x).toNat)
  have hmaps : ∀ x ∈ low, f x ∈ tgt := by
    intro x hx
    simp only [low, mem_filter] at hx
    have hx12 := mem_Ico.mp hx.1
    have hnn : ∀ j, 0 ≤ S.δ m I c j x := fun j => δ_nonneg hx12.1 hx12.2
    have hs : ∑ i : Fin I, (S.δ m I c i x).toNat ≤ θ := by
      have : ((∑ i : Fin I, (S.δ m I c i x).toNat : ℕ) : ℤ) = ∑ j ∈ range I, S.δ m I c j x := by
        push_cast
        rw [Fin.sum_univ_eq_sum_range (fun j => ((S.δ m I c j x).toNat : ℤ))]
        exact sum_congr rfl fun j _ => Int.toNat_of_nonneg (hnn j)
      omega
    simp only [tgt, f, mem_product, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨hW x hx.1, fun i => ?_, hs⟩
    have := single_le_sum (f := fun i : Fin I => (S.δ m I c i x).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hinj : Set.InjOn f low := by
    intro x hx x' hx' he
    simp only [coe_filter, low, mem_Ico, Set.mem_ofPred_eq] at hx hx'
    apply code_inj hx.1.1 hx.1.2 hx'.1.1 hx'.1.2
    simp only [f, Prod.mk.injEq] at he
    simp only [code, Prod.mk.injEq]
    refine ⟨he.1, funext fun j => ?_⟩
    have := congrFun he.2 j
    have a := δ_nonneg (S := S) (m := m) (j := j) hx.1.1 hx.1.2
    have b := δ_nonneg (S := S) (m := m) (j := j) hx'.1.1 hx'.1.2
    omega
  have hc := card_le_card_of_injOn f hmaps hinj
  have ht : (tgt.card : ℚ) ≤ W.card * (16 ^ θ * (16 / 15) ^ I) := by
    simp only [tgt, card_product]
    push_cast
    gcongr
    exact vec_count I θ
  have : (2 * low.card : ℚ) < 2 ^ I := by
    calc (2 * low.card : ℚ) ≤ 2 * tgt.card := by gcongr
      _ ≤ _ := by gcongr
      _ < _ := hcnt
  exact_mod_cast this

/-- Fewer than half the starts of a chunk have deficit total ≤ ⌊m/2⌋ (I = 8m). -/
theorem low_card (hm : 1 ≤ m) :
    2 * ((Ico c (c + 2 ^ (8 * m))).filter fun x => ∑ j ∈ range (8 * m), S.δ m (8 * m) c j x ≤ ((m / 2 : ℕ) : ℤ)).card
      < 2 ^ (8 * m) := by
  refine low_card_gen (S := S) (m := m) (I := 8 * m) (c := c) univ (fun _ _ => mem_univ _) (m / 2) ?_
  have hc : (univ : Finset (Fin (3 * m) → Bool)).card = 2 ^ (3 * m) := by simp
  rw [hc]; push_cast
  exact consts m hm

/-- **Lemma 6, (2), general form.** Over a chunk, `2 Σ_x Σ_j δ_j(x) ≥ 2^I (θ + 1)`. -/
theorem chunk_sum_gen (W : Finset (Fin (3 * m) → Bool))
    (hW : ∀ x ∈ Ico c (c + 2 ^ I), S.window m x ∈ W) (θ : ℕ)
    (hcnt : (2 : ℚ) * (W.card * (16 ^ θ * (16 / 15) ^ I)) < 2 ^ I) :
    (2 ^ I * ((θ + 1 : ℕ) : ℤ) : ℤ) ≤
      2 * ∑ x ∈ Ico c (c + 2 ^ I), ∑ j ∈ range I, S.δ m I c j x := by
  set C := Ico c (c + 2 ^ I)
  set low := C.filter fun x => ∑ j ∈ range I, S.δ m I c j x ≤ (θ : ℤ)
  set high := C.filter fun x => ¬ ∑ j ∈ range I, S.δ m I c j x ≤ (θ : ℤ)
  have hl : 2 * low.card < 2 ^ I := low_card_gen W hW θ hcnt
  have hsplit : low.card + high.card = C.card := card_filter_add_card_filter_not _
  have hC : C.card = 2 ^ I := by simp [C]
  have hsum : ∑ x ∈ C, ∑ j ∈ range I, S.δ m I c j x ≥ ∑ x ∈ high, ((θ + 1 : ℕ) : ℤ) := by
    calc ∑ x ∈ C, ∑ j ∈ range I, S.δ m I c j x ≥ ∑ x ∈ high, ∑ j ∈ range I, S.δ m I c j x := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => ?_
          simp only [C, mem_Ico] at hx
          exact sum_nonneg fun j _ => δ_nonneg hx.1 hx.2
      _ ≥ _ := by
          refine sum_le_sum fun x hx => ?_
          simp only [high, mem_filter, not_le] at hx
          push_cast; omega
  rw [sum_const, nsmul_eq_mul] at hsum
  have : 2 ^ I ≤ 2 * high.card := by omega
  have h2 : ((2 ^ I : ℕ) : ℤ) ≤ 2 * high.card := by exact_mod_cast this
  set q : ℤ := ((θ + 1 : ℕ) : ℤ)
  have hq : 0 ≤ q := by positivity
  have : ((2 ^ I : ℕ) : ℤ) = (2 : ℤ) ^ I := by push_cast; rfl
  rw [this] at h2
  nlinarith

/-- **Lemma 6, (2).** Over a chunk, `2 Σ_x Σ_j δ_j(x) ≥ T (⌊m/2⌋ + 1)`, with T = 2^{8m}. -/
theorem chunk_sum (hm : 1 ≤ m) :
    (2 ^ (8 * m) * ((m / 2 + 1 : ℕ) : ℤ) : ℤ) ≤
      2 * ∑ x ∈ Ico c (c + 2 ^ (8 * m)), ∑ j ∈ range (8 * m), S.δ m (8 * m) c j x := by
  refine chunk_sum_gen (S := S) (m := m) (I := 8 * m) (c := c) univ (fun _ _ => mem_univ _) (m / 2) ?_
  have hc : (univ : Finset (Fin (3 * m) → Bool)).card = 2 ^ (3 * m) := by simp
  rw [hc]; push_cast
  exact consts m hm

end Sys
end RG
end Kol
