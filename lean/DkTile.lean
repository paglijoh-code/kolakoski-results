import DkAddr

/-! dekking-law, Lemma 2.1(a), (b): address, key and offset; the mean of 1/L; short tiles. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {x y : ℤ → Bool}

/-- The address fixes the key and the offset. -/
lemma key_of_addr (m : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) (h0 : x 0 = y 0) (h : addr m x = addr m y) :
    kz m x = kz m y ∧ tl m x = tl m y := by
  induction m generalizing x y with
  | zero => exact ⟨by rw [kz_zero,kz_zero,h0],rfl⟩
  | succ m ih =>
    obtain ⟨e1,e2,e3⟩ := addr_eq (m+1) hx hy h
    have k := h
    rw [addr_succ,addr_succ,Fin.cons_inj] at k
    have d : DD x 0 = DD y 0 := by
      rw [DD_zero (noTri_of_mem_Xs hx),DD_zero (noTri_of_mem_Xs hy),k.1]
    have i := ih (DD_mem_Xs hx) (DD_mem_Xs hy) d k.2
    have t := tl_nonpos_th_pos (m+1) hx
    have q := e3 (tl (m+1) x) le_rfl (by omega)
    rw [h0] at q
    refine ⟨?_,e1⟩
    rw [kz_succ,kz_succ,i.1,ph,ph,← e1,Bool.xor_left_inj.1 q]

/-- **Lemma 2.1(a), the masses.** Every key and offset has mass 1/(2·3^h). -/
theorem offset_mass (h : ℕ) {w : List Bool} (hw : w ∈ KS h) {j : ℕ} (hj : j < Lty w) :
    nu.real (Of h w j) = 1/(2*3^h) := by
  have e (S : Set (ℤ → Bool)) : nu.real (Xs ∩ S) = nu.real S := by
    refine measureReal_congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    exact and_iff_right hx
  have k := offset_uniform nu_mem inv_Xs h hj
  rw [e,e,nu_Of h w hw] at k
  exact k

/-- **Lemma 2.1(a).** Letter and address correspond one to one to key and offset. -/
theorem addr_iff_key (m : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) :
    (x 0 = y 0 ∧ addr m x = addr m y) ↔ (kz m x = kz m y ∧ tl m x = tl m y) := by
  refine ⟨fun h => key_of_addr m hx hy h.1 h.2,fun h => ?_⟩
  by_contra g
  have ne : ((x 0,addr m x) : Bool × (Fin m → Fin 3)) ≠ (y 0,addr m y) := fun e =>
    g ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  have dj := cells_disjoint m ne
  have l := ln_int m hx
  have t := tl_nonpos_th_pos m hx
  have hj : (-tl m x).toNat < Lty (kz m x) := by omega
  have sub (z : ℤ → Bool) (hz : z ∈ Xs) (h1 : kz m z = kz m x) (h2 : tl m z = tl m x) :
      cell m (z 0) (addr m z) ≤ᵐ[nu] Of m (kz m x) (-tl m x).toNat := by
    filter_upwards [ae_Xs nu_mem] with u hu hc
    have k := key_of_addr m hu hz hc.1 hc.2
    exact ⟨k.1.trans h1,by rw [Set.mem_ofPred_eq,k.2,h2]; omega⟩
  have a : nu.real (cell m (x 0) (addr m x) ∪ cell m (y 0) (addr m y)) ≤ 1/(2*3^m) := by
    rw [← offset_mass m (kz_mem_KS m x) hj]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [sub x hx rfl rfl,sub y hy h.1.symm h.2.symm] with u h1 h2 h3
    exact h3.elim h1 h2
  rw [measureReal_union dj (meas_cell m _ _),cell_mass,cell_mass] at a
  have : (0:ℝ) < 1/(2*3^m) := by positivity
  linarith

/-- **Lemma 2.1(a), the types.** The key without its last letter is the type. It has mass L/3^h. -/
theorem type_mass (h : ℕ) {u : List Bool} (hu : u.length = h+1) :
    nu.real {x | (kz (h+1) x).dropLast = u} = Lty (u ++ [false])/3^(h+1) := by
  have l (b : Bool) : Lty (u ++ [b]) = valsum (Wty u) := by
    rw [Lty,Wty_snoc (by rintro rfl; simp at hu),length_E]
  have k (b : Bool) : nu.real {x | kz (h+1) x = u ++ [b]} = Lty (u ++ [false])/(2*3^(h+1)) := by
    rw [nu_kz (mem_KS.2 (by simp [hu])),HH,l,l]
  have e : {x | (kz (h+1) x).dropLast = u} = {x | kz (h+1) x = u ++ [false]} ∪ {x | kz (h+1) x = u ++ [true]} := by
    ext x
    have n : kz (h+1) x ≠ [] := List.ne_nil_of_length_eq_add_one (length_kz _ _)
    have q := List.dropLast_append_getLast n
    simp only [Set.mem_ofPred_eq,Set.mem_union]
    constructor
    · intro e; rw [e] at q; rw [← q]
      cases (kz (h+1) x).getLast n <;> simp
    · rintro (e | e) <;> rw [e] <;> exact List.dropLast_concat
  have d : Disjoint {x | kz (h+1) x = u ++ [false]} {x | kz (h+1) x = u ++ [true]} := by
    rw [Set.disjoint_left]; intro x a b
    have := a.symm.trans b
    simp at this
  rw [e,measureReal_union d (measurableSet_kz_eq _ _),k,k]; field_simp; norm_num

lemma card_KS (h : ℕ) : (KS h).card = 2^(h+1) := by
  rw [KS,Finset.card_image_of_injective _ List.ofFn_injective]; simp

/-- **Lemma 2.1(b), the mean.** E[1/L_h] = (2/3)^h. -/
theorem mean_inv (h : ℕ) : ∫ x, (ln h x)⁻¹ ∂nu = (2/3)^h := by
  have e : ∫ x, (ln h x)⁻¹ ∂nu = ∫ x, (fun w => ((Lty w : ℝ))⁻¹) (kz h x) ∂nu :=
    integral_congr_ae (by filter_upwards [ae_Xs nu_mem] with x hx; rw [ln_eq h hx])
  rw [e,integral_kz h fun w => ((Lty w : ℝ))⁻¹]
  have k : ∀ w ∈ KS h, nu.real {x | kz h x = w}*((Lty w : ℝ))⁻¹ = 1/(2*3^h) := fun w hw => by
    have p : (0:ℝ) < Lty w := by
      exact_mod_cast Lty_pos w (List.ne_nil_of_length_eq_add_one (mem_KS.1 hw))
    rw [nu_kz hw,HH]; field_simp
  rw [Finset.sum_congr rfl k,Finset.sum_const,card_KS,nsmul_eq_mul,div_pow,pow_succ]
  push_cast; field_simp

/-- Within one type, at most 2n offsets leave a site of [-n,n] uncovered. -/
theorem cover_key (h n : ℕ) {w : List Bool} (hw : w ∈ KS h) :
    nu.real ({x | ¬(tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x)} ∩ {x | kz h x = w}) ≤ 2*n*(1/(2*3^h)) := by
  set T := {x | ¬(tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x)}
  rw [sum_Of nu_mem]
  let J := (Finset.range (Lty w)).filter fun j => j < n ∨ Lty w ≤ j+n
  have c : J.card ≤ 2*n := by
    have s : J ⊆ Finset.range n ∪ Finset.Ico (Lty w-n) (Lty w) := by
      intro j hj
      simp only [J,Finset.mem_filter,Finset.mem_range,Finset.mem_union,Finset.mem_Ico] at hj ⊢
      omega
    refine (Finset.card_le_card s).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range,Nat.card_Ico]; omega
  have z : ∀ j ∈ Finset.range (Lty w), j ∉ J → nu.real (T ∩ Of h w j) = 0 := fun j hj nj => by
    have g : ¬(j < n ∨ Lty w ≤ j+n) := fun g => nj (Finset.mem_filter.2 ⟨hj,g⟩)
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (show _ ⊆ Xsᶜ from ?_) (ae_iff.1 (ae_Xs nu_mem))
    rintro x ⟨a,b,c⟩ hx
    have l := ln_int h hx
    have b : kz h x = w := b
    have c : tl h x = -(j:ℤ) := c
    rw [b] at l
    exact a (by omega)
  rw [← Finset.sum_subset (Finset.filter_subset _ _) z]
  calc _ ≤ ∑ j ∈ J, (1/(2*3^h) : ℝ) := Finset.sum_le_sum fun j hj => by
        rw [← offset_mass h hw (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)]
        exact measureReal_mono inter_subset_right
    _ = J.card*(1/(2*3^h)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)

/-- **Lemma 2.1(b).** The tile misses a site of [-n,n] with probability at most 2n(2/3)^h. -/
theorem cover (h n : ℕ) : nu.real {x | ¬(tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x)} ≤ 2*n*(2/3)^h := by
  rw [← sum_kz h]
  refine (Finset.sum_le_sum fun w hw => cover_key h n hw).trans (le_of_eq ?_)
  rw [Finset.sum_const,card_KS,nsmul_eq_mul,div_pow,pow_succ]
  push_cast; field_simp

#print axioms addr_iff_key
#print axioms type_mass
#print axioms mean_inv
#print axioms cover
end Kol.Dk
