/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.TargetsWalk
import KolakoskiCore.DekkingHWalk

/-!
# The list walk `Tgt.Tmat` as a Mathlib matrix, and its reversibility

`kw g m k` is the half-edge walk of `TargetsWalk.lean` on the `k`-tiles of `I_g` (`g ≥ k`).

* `nextF_iff`, `prevF_iff`: the list searches are the next and previous same-type cuts.
* `Tmat_entry`: the list matrix `Tgt.Tmat g m k` has the entries of `(kw g m k).T`.
* `Rgm_eq`: `R_{g,m} = 1 − (Σ_a M_a Σ_b |T^{m+1}_{ab}|)/N_g`.
* `hgm_eq`: `h_{g,m} = tr(T^{2(m+1)})/N_g`.

Reversibility is `HWalk.rev`, on `kw g m k`.
-/

namespace Kol.Dek

open Finset Kol.Tgt

-- reversibility of the list matrix, `M_a T_ab = M_b T_ba`, on small rows
#guard (List.range' 2 6).all fun g => (List.range' 1 3).all fun m => (List.range 3).all fun k =>
  let T := Tmat g m k
  (List.range (N (g - k))).all fun a => (List.range (N (g - k))).all fun b =>
    ((cutsOf g k a).length : ℚ) * (T.getD a []).getD b 0 ==
      ((cutsOf g k b).length : ℚ) * (T.getD b []).getD a 0

/-! ### Next and previous cuts -/

theorem nextF_iff {g m i j : ℕ} : nextF g m i = some j ↔
    i < j ∧ j < u (g + 1) ∧ keyK m j = keyK m i ∧ ∀ z, i < z → z < j → keyK m z ≠ keyK m i := by
  unfold nextF
  rw [List.find?_range'_eq_some]
  simp only [beq_iff_eq, List.mem_range'_1, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, h1, fun z hz hz' => h3 z (by omega) hz'⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h3, by omega, fun z hz hz' => h4 z (by omega) hz'⟩

lemma find_rev_range' (p : ℕ → Bool) (s n j : ℕ) :
    ((List.range' s n).reverse).find? p = some j ↔
      s ≤ j ∧ j < s + n ∧ p j = true ∧ ∀ z, j < z → z < s + n → p z = false := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.find?_cons]
    simp only [one_mul]
    cases hp : p (s + n) with
    | true =>
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega, by omega, hp, fun z h1 h2 => by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_contra hne
        have := h4 (s + n) (by omega) (by omega)
        simp [hp] at this
    | false =>
      simp only
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, by omega, h3, fun z hz hz' => ?_⟩
        rcases Nat.lt_or_ge z (s + n) with h | h
        · exact h4 z hz h
        · obtain rfl : z = s + n := by omega
          exact hp
      · rintro ⟨h1, h2, h3, h4⟩
        have : j ≠ s + n := by rintro rfl; simp [hp] at h3
        exact ⟨h1, by omega, h3, fun z hz hz' => h4 z hz (by omega)⟩

theorem prevF_iff {g m i j : ℕ} : prevF g m i = some j ↔
    u g ≤ j ∧ j < i ∧ keyK m j = keyK m i ∧ ∀ z, j < z → z < i → keyK m z ≠ keyK m i := by
  unfold prevF
  rw [find_rev_range']
  simp only [beq_iff_eq, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by omega, h3, fun z hz hz' => h4 z hz (by omega)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by omega, h3, fun z hz hz' => h4 z hz (by omega)⟩

theorem next_prev {g m i j : ℕ} (hi : i ∈ row g) (h : nextF g m i = some j) :
    prevF g m j = some i := by
  rw [row, mem_Ico] at hi
  obtain ⟨h1, h2, h3, h4⟩ := nextF_iff.1 h
  exact prevF_iff.2 ⟨hi.1, h1, h3.symm, fun z hz hz' => h3 ▸ h4 z hz hz'⟩

theorem prev_next {g m i j : ℕ} (hi : i ∈ row g) (h : prevF g m i = some j) :
    nextF g m j = some i := by
  rw [row, mem_Ico] at hi
  obtain ⟨h1, h2, h3, h4⟩ := prevF_iff.1 h
  exact nextF_iff.2 ⟨h2, hi.2, h3.symm, fun z hz hz' => h3 ▸ h4 z hz hz'⟩

/-! ### Half-edges -/

/-- The neighbour of `i` in direction `d` (`true` = next). -/
def nbr (g m : ℕ) (d : Bool) (i : ℕ) : Option ℕ := if d then nextF g m i else prevF g m i

/-- The involution on half-edges `(cut, direction)`. -/
def mate (g m : ℕ) (e : ℕ × Bool) : ℕ × Bool :=
  match nbr g m e.2 e.1 with
  | some j => (j, !e.2)
  | none => e

/-- The sign of a half-edge: `z_m(i) z_m(j)`. -/
def esgn (g m : ℕ) (e : ℕ × Bool) : ℚ :=
  if hb m e.1 = hb m (mate g m e).1 then 1 else -1

/-- The half-edges of `I_g`. -/
def hedges (g : ℕ) : Finset (ℕ × Bool) := row g ×ˢ univ

lemma nbr_spec {g m i j : ℕ} {d : Bool} (hi : i ∈ row g) (h : nbr g m d i = some j) :
    j ∈ row g ∧ nbr g m (!d) j = some i ∧ keyK m j = keyK m i := by
  cases d
  · have h : prevF g m i = some j := h
    have h' := prevF_iff.1 h
    refine ⟨?_, prev_next hi h, h'.2.2.1⟩
    rw [row, mem_Ico] at *; omega
  · have h : nextF g m i = some j := h
    have h' := nextF_iff.1 h
    refine ⟨?_, next_prev hi h, h'.2.2.1⟩
    rw [row, mem_Ico] at *; omega

lemma mem_hedges {g : ℕ} {e : ℕ × Bool} : e ∈ hedges g ↔ e.1 ∈ row g := by simp [hedges]

lemma mate_mem {g m : ℕ} {e : ℕ × Bool} (he : e ∈ hedges g) : mate g m e ∈ hedges g := by
  rw [mem_hedges] at *
  unfold mate
  cases h : nbr g m e.2 e.1 with
  | none => exact he
  | some j => exact (nbr_spec he h).1

lemma mate_mate {g m : ℕ} {e : ℕ × Bool} (he : e ∈ hedges g) : mate g m (mate g m e) = e := by
  rw [mem_hedges] at he
  cases h : nbr g m e.2 e.1 with
  | none =>
    have : mate g m e = e := by simp [mate, h]
    rw [this, this]
  | some j =>
    have h1 : mate g m e = (j, !e.2) := by simp [mate, h]
    rw [h1, mate]
    simp [(nbr_spec he h).2.1]

lemma mate_key {g m : ℕ} {e : ℕ × Bool} (he : e ∈ hedges g) :
    keyK m (mate g m e).1 = keyK m e.1 := by
  rw [mem_hedges] at he
  unfold mate
  cases h : nbr g m e.2 e.1 with
  | none => rfl
  | some j => exact (nbr_spec he h).2.2

lemma esgn_mate {g m : ℕ} {e : ℕ × Bool} (he : e ∈ hedges g) :
    esgn g m (mate g m e) = esgn g m e := by
  unfold esgn; rw [mate_mate he]; exact if_congr eq_comm rfl rfl

lemma esgn_sq (g m : ℕ) (e : ℕ × Bool) : esgn g m e * esgn g m e = 1 := by
  unfold esgn; split_ifs <;> norm_num

/-! ### Blocks -/

lemma row_sub {g k i : ℕ} (hk : k ≤ g) (hi : i ∈ row g) : parent k i ∈ row (g - k) :=
  parent_mem_row (by rwa [Nat.sub_add_cancel hk])

lemma blockOf_lt {g k i : ℕ} (hk : k ≤ g) (hi : i ∈ row g) : blockOf g k i < N (g - k) := by
  have := row_sub hk hi
  rw [row, mem_Ico] at this
  unfold blockOf N; omega

lemma mem_cutsOf {g k a i : ℕ} (hk : k ≤ g) (ha : a < N (g - k)) :
    i ∈ cutsOf g k a ↔ i ∈ row g ∧ blockOf g k i = a := by
  have hr := row_eq_Ico k (g - k)
  rw [Nat.sub_add_cancel hk] at hr
  have hmono := P_iter_mono k
  have h1 := hmono (show u (g - k) + a ≤ u (g - k) + a + 1 by omega)
  have hN : u (g - k) + a + 1 ≤ u (g - k + 1) := by unfold N at ha; omega
  have h2 := hmono hN
  have h3 := hmono (show u (g - k) ≤ u (g - k) + a by omega)
  simp only [cutsOf, List.mem_range'_1, hr, mem_Ico]
  constructor
  · rintro ⟨h4, h5⟩
    have h5 : i < P^[k] (u (g - k) + a + 1) := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [blockOf, parent_eq h4 h5]; omega
  · rintro ⟨h4, h5⟩
    have hp : u (g - k) ≤ parent k i := Nat.le_findGreatest ((le_P_iter k _).trans h4.1) h4.1
    have : parent k i = u (g - k) + a := by unfold blockOf at h5; omega
    have a1 := parent_spec k i
    have a2 := lt_parent_succ k i
    rw [this] at a1 a2; omega

/-- **The signed walk** on the `k`-tiles of `I_g`, as half-edges. -/
noncomputable def kw (g m k : ℕ) (hk : k ≤ g) : HWalk (ℕ × Bool) (N (g - k)) where
  S := hedges g
  μ := mate g m
  s := fun e => (esgn g m e : ℝ)
  β := fun e => blockOf g k e.1
  μ_mem := fun _ he => mate_mem he
  μ_μ := fun _ he => mate_mate he
  s_μ := fun e he => by rw [esgn_mate he]
  s_sq := fun e _ => by exact_mod_cast esgn_sq g m e
  β_lt := fun _ he => blockOf_lt hk (mem_hedges.1 he)

/-! ### List matrices -/

/-- Entry `(i, j)` of a list matrix. -/
def ent (A : List (List ℚ)) (i j : ℕ) : ℚ := (A.getD i []).getD j 0

/-- `A` is an `n × n` list matrix. -/
def IsSq (n : ℕ) (A : List (List ℚ)) : Prop := A.length = n ∧ ∀ r ∈ A, r.length = n

/-- A list matrix as a real matrix. -/
noncomputable def toM (n : ℕ) (A : List (List ℚ)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (ent A i j : ℝ)

lemma foldl_add_eq {α : Type*} (f : α → ℚ) (l : List α) (s : ℚ) :
    l.foldl (fun s e => s + f e) s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

lemma getD_map_range {α : Type*} (f : ℕ → α) (n i : ℕ) (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp

lemma sum_zip_eq (n : ℕ) (r : List ℚ) (B : List (List ℚ)) (hr : r.length = n) (hB : B.length = n)
    (j : ℕ) : ((r.zip B).map fun e => e.1 * e.2.getD j 0).sum =
      ∑ l ∈ range n, r.getD l 0 * ent B l j := by
  induction n generalizing r B with
  | zero => simp [List.length_eq_zero_iff.1 hr]
  | succ n ih =>
    match r, B, hr, hB with
    | a :: r, b :: B, hr, hB =>
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_range_succ',
        ih r B (by simpa using hr) (by simpa using hB)]
      simp [ent, add_comm]

lemma mmul_isSq {n : ℕ} {A B : List (List ℚ)} (hA : IsSq n A) (hB : IsSq n B) :
    IsSq n (mmul A B) := by
  refine ⟨by simp [mmul, hA.1], fun r hr => ?_⟩
  obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
  simp [hB.1]

lemma ent_mmul {n : ℕ} {A B : List (List ℚ)} (hA : IsSq n A) (hB : IsSq n B) {i j : ℕ}
    (hi : i < n) (hj : j < n) : ent (mmul A B) i j = ∑ l ∈ range n, ent A i l * ent B l j := by
  have hi' : i < A.length := by rw [hA.1]; exact hi
  unfold ent mmul
  rw [List.getD_eq_getElem (l := A.map _) _ (by rw [List.length_map]; exact hi'), List.getElem_map,
    getD_map_range _ _ _ (by rw [hB.1]; exact hj),
    foldl_add_eq (fun e : ℚ × List ℚ => e.1 * e.2.getD j 0), zero_add,
    sum_zip_eq n _ B (hA.2 _ (List.getElem_mem hi')) hB.1, List.getD_eq_getElem _ _ hi']
  rfl

lemma toM_mmul {n : ℕ} {A B : List (List ℚ)} (hA : IsSq n A) (hB : IsSq n B) :
    toM n (mmul A B) = toM n A * toM n B := by
  ext i j
  rw [Matrix.mul_apply, toM, ent_mmul hA hB i.2 j.2]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun l => (ent A i l : ℝ) * (ent B l j : ℝ))]
  rfl

lemma mid_isSq (n : ℕ) : IsSq n (mid n) := by
  refine ⟨by simp [mid], fun r hr => ?_⟩
  obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
  simp

lemma toM_mid (n : ℕ) : toM n (mid n) = 1 := by
  ext i j
  simp only [toM, ent, mid]
  rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    simp [h, this]

lemma mpow_spec {n : ℕ} {A : List (List ℚ)} (hA : IsSq n A) (p : ℕ) :
    IsSq n (mpow A p) ∧ toM n (mpow A p) = toM n A ^ p := by
  unfold mpow
  rw [hA.1]
  induction p with
  | zero => exact ⟨mid_isSq n, by simp [toM_mid]⟩
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨mmul_isSq hA ih.1, by rw [toM_mmul hA ih.1, ih.2, pow_succ']⟩

/-! ### The entries of `Tmat` -/

lemma length_foldl_addAt {α : Type*} (f : α → ℕ × ℚ) (l : List α) (v : List ℚ) :
    (l.foldl (fun v o => addAt v (f o).1 (f o).2) v).length = v.length := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; simp [addAt]

lemma getD_foldl_addAt {α : Type*} (f : α → ℕ × ℚ) (l : List α) (v : List ℚ) (b : ℕ)
    (hb : b < v.length) : (l.foldl (fun v o => addAt v (f o).1 (f o).2) v).getD b 0 =
      v.getD b 0 + (l.map fun o => if (f o).1 = b then (f o).2 else 0).sum := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih _ (by simpa [addAt] using hb), List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    unfold addAt
    by_cases h : (f a).1 = b
    · subst h; simp [List.getD_eq_getElem?_getD, hb]
    · simp [List.getD_eq_getElem?_getD, h]

lemma foldl_foldl_flatMap {α β γ : Type*} (F : γ → β → γ) (h : α → List β) (l : List α) (v : γ) :
    l.foldl (fun v i => (h i).foldl F v) v = (l.flatMap h).foldl F v := by
  rw [List.foldl_flatMap]

lemma sum_map_flatMap {α β : Type*} (f : β → ℚ) (h : α → List β) (l : List α) :
    ((l.flatMap h).map f).sum = (l.map fun i => ((h i).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; simp

/-- The list of moves from the cuts of block `a`. -/
def movesOf (g m k a : ℕ) : List (ℕ × ℚ) :=
  (cutsOf g k a).flatMap fun i =>
    [move g m k i (nextF g m i), move g m k i (prevF g m i)]

lemma Tmat_row (g m k a : ℕ) (ha : a < N (g - k)) :
    (Tmat g m k).getD a [] =
      (movesOf g m k a).foldl (fun v e => addAt v e.1 (e.2 / (2 * (cutsOf g k a).length)))
        (List.replicate (N (g - k)) 0) := by
  unfold Tmat movesOf
  rw [getD_map_range _ _ _ ha, List.foldl_flatMap]
  rfl

lemma Tmat_isSq (g m k : ℕ) : IsSq (N (g - k)) (Tmat g m k) := by
  have h1 : (Tmat g m k).length = N (g - k) := by simp [Tmat]
  refine ⟨h1, fun r hr => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hr
  have := Tmat_row g m k a (h1 ▸ ha)
  rw [List.getD_eq_getElem _ _ ha] at this
  rw [this, length_foldl_addAt (fun e : ℕ × ℚ => (e.1, e.2 / (2 * (cutsOf g k a).length)))]
  simp

lemma move_eq (g m k i : ℕ) (d : Bool) : move g m k i (nbr g m d i) =
    (blockOf g k (mate g m (i, d)).1, esgn g m (i, d)) := by
  unfold esgn mate
  cases h : nbr g m d i with
  | none => simp [move]
  | some j => simp [move]

lemma cutsOf_nodup (g k a : ℕ) : (cutsOf g k a).Nodup := List.nodup_range'

lemma cutsOf_toFinset {g k a : ℕ} (hk : k ≤ g) (ha : a < N (g - k)) :
    (cutsOf g k a).toFinset = (row g).filter fun i => blockOf g k i = a := by
  ext i; rw [List.mem_toFinset, mem_cutsOf hk ha, mem_filter]

lemma sum_list_cuts {V : Type*} [AddCommMonoid V] {g k a : ℕ} (hk : k ≤ g) (ha : a < N (g - k))
    (f : ℕ → V) :
    ((cutsOf g k a).map f).sum = ∑ i ∈ row g, if blockOf g k i = a then f i else 0 := by
  rw [← sum_filter, ← cutsOf_toFinset hk ha, List.sum_toFinset _ (cutsOf_nodup g k a)]

lemma sum_hedges {V : Type*} [AddCommMonoid V] (g : ℕ) (f : ℕ × Bool → V) :
    ∑ e ∈ hedges g, f e = ∑ i ∈ row g, (f (i, true) + f (i, false)) := by
  rw [hedges, sum_product]; simp

lemma kw_mass {g m k : ℕ} (hk : k ≤ g) (a : Fin (N (g - k))) :
    (kw g m k hk).mass a = 2 * ((cutsOf g k a).length : ℝ) := by
  rw [HWalk.mass_eq_sum]
  show ∑ e ∈ hedges g, (if blockOf g k e.1 = a then (1 : ℝ) else 0) = _
  rw [sum_hedges]
  have h := sum_list_cuts hk a.2 (fun _ => (2 : ℝ))
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul] at h
  rw [mul_comm, h]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> norm_num

/-- **The bridge**: `Tgt.Tmat` is the half-edge walk. -/
theorem toM_Tmat {g m k : ℕ} (hk : k ≤ g) : toM (N (g - k)) (Tmat g m k) = (kw g m k hk).T := by
  ext a b
  set c : ℚ := 2 * (cutsOf g k a).length with hc
  have h1 : ent (Tmat g m k) a b = (∑ e ∈ hedges g,
      if blockOf g k e.1 = a ∧ blockOf g k (mate g m e).1 = b then esgn g m e else 0) / c := by
    unfold ent
    rw [Tmat_row g m k a a.2,
      getD_foldl_addAt (fun e : ℕ × ℚ => (e.1, e.2 / (2 * (cutsOf g k a).length))) _ _ _
        (by simp [b.2]), sum_hedges, movesOf]
    have h2 : (List.replicate (N (g - k)) (0 : ℚ)).getD b 0 = 0 := by
      simp [List.getD_eq_getElem?_getD]
    rw [h2, zero_add, sum_map_flatMap,
      sum_list_cuts hk a.2, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have e1 := move_eq g m k i true
    have e2 := move_eq g m k i false
    simp only [nbr, ite_true, Bool.false_eq_true, ite_false] at e1 e2
    by_cases h : blockOf g k i = a
    · simp only [h, ite_true, true_and, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, e1, e2, ← hc]
      split_ifs <;> ring
    · simp [h]
  show ((ent (Tmat g m k) a b : ℚ) : ℝ) = (kw g m k hk).fl a b / (kw g m k hk).mass a
  rw [h1, kw_mass, hc, Rat.cast_div, Rat.cast_sum]
  congr 1
  · exact sum_congr rfl fun e _ => by split_ifs <;> simp_all [kw]

/-! ### `R` and `h` in matrix form -/

/-- `r_{g,m}` on block `a`: `1 − Σ_b |T^{m+1}_{ab}|`. -/
noncomputable def rb (g m k : ℕ) (hk : k ≤ g) (a : Fin (N (g - k))) : ℝ :=
  1 - ∑ b, |((kw g m k hk).T ^ (m + 1)) a b|

lemma sum_zipIdx {α : Type*} (l : List α) (d : α) (f : α × ℕ → ℚ) :
    (l.zipIdx.map f).sum = ∑ i ∈ range l.length, f (l.getD i d, i) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.zipIdx_append, List.map_append, List.sum_append, ih, List.length_append,
      List.length_singleton, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [List.getD_append _ _ _ _ (mem_range.1 hi)]
    · simp

lemma sum_list_getD (l : List ℚ) : l.sum = ∑ i ∈ range l.length, l.getD i 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.sum_append, ih, List.length_append, List.length_singleton, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [List.getD_append _ _ _ _ (mem_range.1 hi)]
    · simp

lemma mpow_Tmat {g m k : ℕ} (hk : k ≤ g) (p : ℕ) :
    IsSq (N (g - k)) (mpow (Tmat g m k) p) ∧
      ∀ a b : Fin (N (g - k)), ((ent (mpow (Tmat g m k) p) a b : ℚ) : ℝ) =
        ((kw g m k hk).T ^ p) a b := by
  obtain ⟨h1, h2⟩ := mpow_spec (Tmat_isSq g m k) p
  refine ⟨h1, fun a b => ?_⟩
  rw [← toM_Tmat hk, ← h2]; rfl

/-- **`R_{g,m}` in matrix form.** -/
theorem Rgm_eq {g m k : ℕ} (hk : k ≤ g) :
    (Rgm g m k : ℝ) = (∑ a : Fin (N (g - k)), ((cutsOf g k a).length : ℝ) * rb g m k hk a) / N g := by
  obtain ⟨hs, he⟩ := mpow_Tmat (m := m) hk (m + 1)
  unfold Rgm
  rw [sum_zipIdx _ (0 : ℚ)]
  have hl : (rBlock g m k).length = N (g - k) := by simp [rBlock, hs.1]
  rw [hl, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (((((cutsOf g k i).length : ℚ) * (rBlock g m k).getD i 0 : ℚ)) : ℝ))]
  refine sum_congr rfl fun a _ => ?_
  rw [Rat.cast_mul, Rat.cast_natCast]
  congr 1
  have ha : (a : ℕ) < (mpow (Tmat g m k) (m + 1)).length := by rw [hs.1]; exact a.2
  unfold rBlock rb
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ha), List.getElem_map, sum_list_getD,
    List.length_map, hs.2 _ (List.getElem_mem ha), Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ((((mpow (Tmat g m k) (m + 1))[(a : ℕ)].map fun q => |q|).getD i 0 : ℚ) : ℝ))]
  refine sum_congr rfl fun b _ => ?_
  have hb : (b : ℕ) < (mpow (Tmat g m k) (m + 1))[(a : ℕ)].length := by
    rw [hs.2 _ (List.getElem_mem ha)]; exact b.2
  rw [← he, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hb), List.getElem_map,
    Rat.cast_abs, ent, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]

/-- **`h_{g,m}` in matrix form.** -/
theorem hgm_eq {g m k : ℕ} (hk : k ≤ g) :
    (hgm g m k : ℝ) = Matrix.trace ((kw g m k hk).T ^ (2 * (m + 1))) / N g := by
  obtain ⟨hs, he⟩ := mpow_Tmat (m := m) hk (2 * (m + 1))
  unfold hgm
  rw [sum_zipIdx _ ([] : List ℚ), hs.1, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (((mpow (Tmat g m k) (2 * (m + 1))).getD i []).getD i 0 : ℝ))]
  exact sum_congr rfl fun a _ => he a a

/-! ### Block sizes -/

theorem sum_cuts {g k : ℕ} (hk : k ≤ g) :
    ∑ a : Fin (N (g - k)), ((cutsOf g k a).length : ℝ) = N g := by
  have h := (kw g 0 k hk).sum_mass
  simp_rw [kw_mass] at h
  rw [← mul_sum] at h
  have h2 : (kw g 0 k hk).S.card = 2 * N g := by
    show (hedges g).card = _
    rw [hedges, card_product]
    simp [row, N, mul_comm]
  rw [h2] at h; push_cast at h; linarith

lemma cutsOf_length (g k a : ℕ) :
    (cutsOf g k a).length = P^[k] (u (g - k) + a + 1) - P^[k] (u (g - k) + a) := by
  simp [cutsOf]

lemma P_iter_sub_le (k z d : ℕ) : P^[k] (z + d) ≤ P^[k] z + 2 ^ k * d := by
  induction k generalizing z d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : P (z + d) ≤ P z + 2 * d := by
      induction d with
      | zero => simp
      | succ d ihd => have := P_succ_le (z + d); rw [← add_assoc]; omega
    calc P^[k] (P (z + d)) ≤ P^[k] (P z + 2 * d) := P_iter_mono k h1
      _ ≤ P^[k] (P z) + 2 ^ k * (2 * d) := ih _ _
      _ = _ := by ring

lemma cutsOf_length_le (g k a : ℕ) : (cutsOf g k a).length ≤ 2 ^ k := by
  rw [cutsOf_length]; have := P_iter_sub_le k (u (g - k) + a) 1; omega

lemma P_iter_lt (k z : ℕ) : P^[k] z < P^[k] (z + 1) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h : P z + 1 ≤ P (z + 1) := by
      rw [P_succ]; have := val_pos (Kol.k z); omega
    exact (ih _).trans_le (P_iter_mono k h)

lemma cutsOf_length_pos (g k a : ℕ) : 0 < (cutsOf g k a).length := by
  rw [cutsOf_length]
  have := P_iter_lt k (u (g - k) + a); omega

end Kol.Dek
