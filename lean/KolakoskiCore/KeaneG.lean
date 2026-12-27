/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.KeaneZ

/-!
# keane-criteria (3.6), second inequality: reduction to the Gram bound

Public note `results/measures/keane-criteria`, Theorem 13, proof of the second inequality of (3.6),
which is called (G) in these files. The competitor is `p_{j,t} = sign(x_{j,t})` (`pComp`).

The note's proof has four parts. All but the Gram bound are proved here:
* vertical cost `≤` the variance loss (`vert_le`): a child charged against its parent has its
  signed mean on the wrong side of the parent's;
* boundary cost `≤ ρ m (b_A − b_B)² +` the two parents' internal losses (`pair_le`), so over one
  age `≤ Gram_d + 2·loss` (`bnd_le`);
* `V_d ≥ [D_r − 2^H/N_r]_+²` by the prefix bound (`Y_sq_le`);
* the window telescope `Σ_d loss_d ≤ k N_r` (`Keane.sum_window_le`).

`GComp_of_gram : GramBound k → GComp k`, so with `GSecond_of_comp` and `keane_of_GSecond`:
`GramBound k → Z_r → ∞ → Keane`. `GramBound k` is proved in `KeaneGram.lean` (`gramBound`,
constant 456), giving `keane_of_Z'`. The bound reads:
`Σ_{d ≤ H−k} Σ_{adjacent parents A,B at age d+k} ρ · min(|A|,|B|) · (b_A − b_B)² ≤ 500 N_r`,
the note's Gram/Schur estimate on the terminal row.
-/

namespace Kol
namespace Tgt

open Finset

/-! ### Executable checks (run before the proofs) -/

-- the per-age inequality `numer ≤ 3·loss + Gram_d` (`numer_le`), terminal rows `≤ 7`
#guard (List.range 2).all fun n => (List.range 3).all fun k => (List.range 3).all fun q =>
  decide (((row (q + k)).filter fun x =>
      spin pComp (n + 1) x ≠ spin pComp (n + 1 + k) (parent k x)).sum (tQ (n + 1)) ≤
    lossQ (n + 1) k q)
-- the bracket bound `[D_r − 2^H/N_r]_+² N_r ≤ N_r V_d` (`Y_sq_le`), `r < 14`
#guard (List.range 14).all fun r => (List.range (r / 4 + 1)).all fun d =>
  decide ((max 0 (Dr r - 2 ^ (r / 4) / N r)) ^ 2 * N r ≤ Ent d (r - d))

/-! ### Signed means and spins -/

/-- The signed mean `b = TD/TL` of the `n`-tile of `z`. -/
def bm (n z : ℕ) : ℚ := (TD n z : ℚ) / TL n z

lemma TL_pos_q (n x : ℕ) : (0 : ℚ) < TL n x := by exact_mod_cast TL_pos n x

lemma tQ_eq_bm (n x : ℕ) : tQ n x = TL n x * bm n x ^ 2 := by
  have := (TL_pos_q n x).ne'
  unfold tQ bm; field_simp

lemma bm_succ (n x : ℕ) : bm (n + 1) x = Keane.sg (hb n x) * xt (keyK n x) := by
  unfold bm xt; rw [Keane.TD_succ_sg, TL_succ]; ring

lemma spin_comp (j x : ℕ) :
    spin pComp (j + 1) x = xor (hb j x) (decide (xt (keyK j x) < 0)) := by
  simp [spin, pComp]

/-- Different competitor spins force signed means of opposite sign (or one of them zero). -/
lemma mul_nonpos_of_spin (s1 s2 : Bool) (v1 v2 : ℚ)
    (h : xor s1 (decide (v1 < 0)) ≠ xor s2 (decide (v2 < 0))) :
    (Keane.sg s1 * v1) * (Keane.sg s2 * v2) ≤ 0 := by
  rcases lt_trichotomy v1 0 with h1 | h1 | h1
  · rcases lt_trichotomy v2 0 with h2 | h2 | h2
    · cases s1 <;> cases s2 <;> simp [Keane.sg, h1, h2] at h ⊢ <;> nlinarith
    · subst h2; simp
    · cases s1 <;> cases s2 <;> simp [Keane.sg, h1, not_lt.2 h2.le] at h ⊢ <;> nlinarith
  · subst h1; simp
  · rcases lt_trichotomy v2 0 with h2 | h2 | h2
    · cases s1 <;> cases s2 <;> simp [Keane.sg, h2, not_lt.2 h1.le] at h ⊢ <;> nlinarith
    · subst h2; simp
    · cases s1 <;> cases s2 <;> simp [Keane.sg, not_lt.2 h1.le, not_lt.2 h2.le] at h ⊢ <;> nlinarith

lemma spin_opp {m x y : ℕ} (h : spin pComp (m + 1) x ≠ spin pComp (m' + 1) y) :
    bm (m + 1) x * bm (m' + 1) y ≤ 0 := by
  rw [spin_comp, spin_comp] at h
  rw [bm_succ, bm_succ]
  exact mul_nonpos_of_spin _ _ _ _ h

/-! ### Vertical cost -/

/-- The vertical cost at age `d = n+1` is at most the variance loss `N_r(V_d − V_{d+k})`. -/
lemma vert_le (n k q : ℕ) :
    ((row (q + k)).filter fun x =>
        spin pComp (n + 1) x ≠ spin pComp (n + 1 + k) (parent k x)).sum (tQ (n + 1))
      ≤ lossQ (n + 1) k q := by
  unfold lossQ
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
    (fun x => spin pComp (n + 1) x ≠ spin pComp (n + 1 + k) (parent k x)) _)
    (fun x _ _ => by positivity))
  refine Finset.sum_le_sum fun x hx => ?_
  have hs := (Finset.mem_filter.1 hx).2
  rw [show n + 1 + k = n + k + 1 by omega] at hs ⊢
  have hopp := spin_opp hs
  rw [tQ_eq_bm]
  change (TL (n + 1) x : ℚ) * bm (n + 1) x ^ 2 ≤
    TL (n + 1) x * (bm (n + 1) x - bm (n + k + 1) (parent k x)) ^ 2
  have := TL_pos_q (n + 1) x
  gcongr ?_ * ?_
  nlinarith [sq_nonneg (bm (n + k + 1) (parent k x))]

/-! ### Children of one parent -/

lemma mem_children {k q z x : ℕ} (hz : z ∈ row q) :
    (x ∈ row (q + k) ∧ parent k x = z) ↔ x ∈ Ico (P^[k] z) (P^[k] (z + 1)) := by
  constructor
  · rintro ⟨-, rfl⟩
    exact Finset.mem_Ico.2 ⟨parent_spec k x, lt_parent_succ k x⟩
  · intro hx
    rw [Finset.mem_Ico] at hx
    refine ⟨?_, parent_eq hx.1 hx.2⟩
    rw [row, Finset.mem_Ico] at hz
    rw [row_eq_Ico, Finset.mem_Ico]
    exact ⟨(P_iter_mono k hz.1).trans hx.1, lt_of_lt_of_le hx.2 (P_iter_mono k (by omega))⟩

/-- The internal loss of the parent `z`: `Σ_{children} ℓ_x (b_x − b_z)²`. -/
def loc (n k z : ℕ) : ℚ :=
  ∑ x ∈ Ico (P^[k] z) (P^[k] (z + 1)), (TL n x : ℚ) * (bm n x - bm (n + k) z) ^ 2

lemma loc_nonneg (n k z : ℕ) : 0 ≤ loc n k z :=
  Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (sq_nonneg _)

/-- The children's energy is the parent's energy plus its internal loss (Pythagoras). -/
lemma children_energy (n k z : ℕ) :
    ∑ x ∈ Ico (P^[k] z) (P^[k] (z + 1)), tQ n x = TL (n + k) z * bm (n + k) z ^ 2 + loc n k z := by
  have hz : P^[k] z ≤ P^[k] (z + 1) := P_iter_mono k (show z ≤ z + 1 by omega)
  have hD : (TD (n + k) z : ℚ) = ∑ x ∈ Finset.Ico (P^[k] z) (P^[k] (z + 1)), (TD n x : ℚ) := by
    rw [TD_eq, Function.iterate_add_apply, Function.iterate_add_apply, d_seg_split n hz]
    push_cast; rfl
  have hL : (TL (n + k) z : ℚ) = ∑ x ∈ Finset.Ico (P^[k] z) (P^[k] (z + 1)), (TL n x : ℚ) := by
    rw [TL_eq, Function.iterate_add_apply, Function.iterate_add_apply, len_split n hz]
    push_cast; rfl
  have hp := pyth (Ico (P^[k] z) (P^[k] (z + 1))) (fun x => (TL n x : ℚ)) (fun x => (TD n x : ℚ))
    (fun x _ => TL_pos_q n x)
  have hLpos := TL_pos_q (n + k) z
  unfold loc bm
  rw [← hD, ← hL] at hp
  rw [hp]
  unfold tQ
  field_simp
  ring

lemma lossQ_eq_loc (n k q : ℕ) : lossQ n k q = ∑ z ∈ row q, loc n k z := by
  have hle : u q ≤ u (q + 1) := (u_lt_succ q).le
  unfold lossQ
  rw [row_eq_Ico, sum_Ico_split _ (P_iter_mono k) _ hle, ← row]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_Ico] at hx
  rw [parent_eq hx.1 hx.2]
  rfl

lemma Mpar_eq {n k q z : ℕ} (hz : z ∈ row q) :
    Mpar (q + k + (n + 1)) (n + 1) k z = ∑ x ∈ Ico (P^[k] z) (P^[k] (z + 1)), tQ (n + 1) x := by
  unfold Mpar
  rw [show q + k + (n + 1) - (n + 1) = q + k by omega]
  rw [Finset.sum_filter]
  rw [← Finset.sum_filter]
  congr 1
  ext x
  rw [Finset.mem_filter]
  exact mem_children hz

/-! ### Boundary cost -/

lemma rho_nonneg (r d k z : ℕ) : 0 ≤ rho r d k z := by unfold rho; positivity

lemma rho_le_one (r d k z : ℕ) : rho r d k z ≤ 1 := by
  unfold rho
  simp only
  set h := appear r k d (bdryOf d k z)
  set v := (bucket (TL (d + k) z) (TL (d + k) (z + 1))).2
  have e : ((4 : ℚ) ^ v * (h * (h + 1))) = ((4 ^ v * (h * (h + 1)) : ℕ) : ℚ) := by push_cast; ring
  rw [e]
  rcases Nat.eq_zero_or_pos (4 ^ v * (h * (h + 1))) with h0 | hpos
  · rw [h0]; simp
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hpos

/-- The Gram term of one adjacent pair: `ρ · min(|A|,|B|) · (b_A − b_B)²`. -/
def gramPair (r d k z : ℕ) : ℚ :=
  rho r d k z * min (TL (d + k) z : ℚ) (TL (d + k) (z + 1)) * (bm (d + k) z - bm (d + k) (z + 1)) ^ 2

/-- One switched pair costs at most its Gram term plus the two parents' internal losses. -/
lemma pair_le {n k q z : ℕ} (hz : z ∈ row q) (hz' : z + 1 ∈ row q)
    (hs : spin pComp (n + 1 + k) z ≠ spin pComp (n + 1 + k) (z + 1)) :
    rho (q + k + (n + 1)) (n + 1) k z *
        min (Mpar (q + k + (n + 1)) (n + 1) k z) (Mpar (q + k + (n + 1)) (n + 1) k (z + 1))
      ≤ gramPair (q + k + (n + 1)) (n + 1) k z + (loc (n + 1) k z + loc (n + 1) k (z + 1)) := by
  rw [Mpar_eq hz, Mpar_eq hz', children_energy, children_energy]
  unfold gramPair
  set ρ := rho (q + k + (n + 1)) (n + 1) k z
  have hρ0 := rho_nonneg (q + k + (n + 1)) (n + 1) k z
  have hρ1 := rho_le_one (q + k + (n + 1)) (n + 1) k z
  rw [show n + 1 + k = n + k + 1 by omega] at hs ⊢
  have hopp := spin_opp hs
  set bA := bm (n + k + 1) z
  set bB := bm (n + k + 1) (z + 1)
  set LA := (TL (n + k + 1) z : ℚ)
  set LB := (TL (n + k + 1) (z + 1) : ℚ)
  have hLA : 0 < LA := TL_pos_q _ _
  have hLB : 0 < LB := TL_pos_q _ _
  have l1 := loc_nonneg (n + 1) k z
  have l2 := loc_nonneg (n + 1) k (z + 1)
  set cA := loc (n + 1) k z
  set cB := loc (n + 1) k (z + 1)
  have hA2 : bA ^ 2 ≤ (bA - bB) ^ 2 := by nlinarith [sq_nonneg bB]
  have hB2 : bB ^ 2 ≤ (bA - bB) ^ 2 := by nlinarith [sq_nonneg bA]
  have key : min (LA * bA ^ 2 + cA) (LB * bB ^ 2 + cB) ≤ min LA LB * (bA - bB) ^ 2 + (cA + cB) := by
    rcases le_total LA LB with h | h
    · rw [min_eq_left h]
      refine (min_le_left _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hA2 hLA.le]
    · rw [min_eq_right h]
      refine (min_le_right _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hB2 hLB.le]
  have hmin0 : 0 ≤ min (LA * bA ^ 2 + cA) (LB * bB ^ 2 + cB) :=
    le_min (by positivity) (by positivity)
  calc ρ * min (LA * bA ^ 2 + cA) (LB * bB ^ 2 + cB)
      ≤ ρ * (min LA LB * (bA - bB) ^ 2 + (cA + cB)) := by gcongr
    _ = ρ * min LA LB * (bA - bB) ^ 2 + ρ * (cA + cB) := by ring
    _ ≤ ρ * min LA LB * (bA - bB) ^ 2 + 1 * (cA + cB) := by gcongr
    _ = _ := by ring

/-! ### Lists -/

lemma foldl_add_eq (f : ℕ → ℚ) : ∀ (l : List ℕ) (a : ℚ),
    l.foldl (fun s z => s + f z) a = a + (l.map f).sum
  | [], a => by simp
  | z :: l, a => by rw [List.foldl_cons, foldl_add_eq f l]; simp; ring

lemma filter_sum_le (p : ℕ → Bool) (f g : ℕ → ℚ) :
    ∀ l : List ℕ, (∀ z ∈ l, p z → f z ≤ g z) → (∀ z ∈ l, 0 ≤ g z) →
      ((l.filter p).map f).sum ≤ (l.map g).sum
  | [], _, _ => by simp
  | z :: l, h1, h2 => by
    have ih := filter_sum_le p f g l (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
    by_cases hp : p z
    · simp only [List.filter_cons, hp, ite_true, List.map_cons, List.sum_cons]
      exact add_le_add (h1 z List.mem_cons_self hp) ih
    · simp only [List.filter_cons, hp, List.map_cons, List.sum_cons]
      simp only [Bool.false_eq_true, ite_false]
      linarith [h2 z List.mem_cons_self]

lemma sum_range'_eq (f : ℕ → ℚ) (a : ℕ) :
    ∀ m, ((List.range' a m).map f).sum = ∑ i ∈ Finset.range m, f (a + i)
  | 0 => by simp
  | m + 1 => by
    rw [List.range'_concat, List.map_append, List.sum_append, sum_range'_eq f a m,
      Finset.sum_range_succ]
    simp

lemma sum_row_eq (f : ℕ → ℚ) (q : ℕ) : ∑ z ∈ row q, f z = ∑ i ∈ Finset.range (N q), f (u q + i) := by
  rw [row, Finset.sum_Ico_eq_sum_range]; rfl

/-- `Σ_{adjacent pairs}(loc z + loc (z+1)) ≤ 2 Σ_{z ∈ row q} loc z`. -/
lemma adj_loc_le (f : ℕ → ℚ) (hf : ∀ z, 0 ≤ f z) (q : ℕ) :
    ((List.range' (u q) (N q - 1)).map fun z => f z + f (z + 1)).sum ≤ 2 * ∑ z ∈ row q, f z := by
  rw [sum_range'_eq, sum_row_eq, Finset.sum_add_distrib]
  obtain ⟨m, hm⟩ : ∃ m, N q = m + 1 := ⟨N q - 1, by have := N_pos q; omega⟩
  rw [hm, Nat.add_sub_cancel]
  have a1 : ∑ i ∈ Finset.range m, f (u q + i) ≤ ∑ i ∈ Finset.range (m + 1), f (u q + i) := by
    rw [Finset.sum_range_succ]; linarith [hf (u q + m)]
  have a2 : ∑ i ∈ Finset.range m, f (u q + i + 1) ≤ ∑ i ∈ Finset.range (m + 1), f (u q + i) := by
    rw [Finset.sum_range_succ' (fun i => f (u q + i))]
    simp only [add_assoc]
    linarith [hf (u q + 0)]
  linarith

/-! ### One age -/

/-- The numerator of `Zterm`. -/
def numer (r k : ℕ) (p : ℕ → List Bool → Bool) (d : ℕ) : ℚ :=
  ((row (r - d)).filter fun x => spin p d x ≠ spin p (d + k) (parent k x)).sum (tQ d) +
    ((adj r d k).filter fun z => spin p (d + k) z ≠ spin p (d + k) (z + 1)).foldl
      (fun s z => s + rho r d k z * min (Mpar r d k z) (Mpar r d k (z + 1))) 0

lemma Zterm_eq (r k : ℕ) (p : ℕ → List Bool → Bool) (d : ℕ) :
    Zterm r k p d = numer r k p d / NV r d := rfl

/-- The Gram sum of one age. -/
def gramD (r d k : ℕ) : ℚ := ((adj r d k).map (gramPair r d k)).sum

lemma gramD_nonneg (r d k : ℕ) : 0 ≤ gramD r d k := by
  unfold gramD
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  unfold gramPair
  refine mul_nonneg (mul_nonneg (rho_nonneg _ _ _ _) (le_min (by positivity) (by positivity)))
    (sq_nonneg _)

lemma numer_le (n k q : ℕ) :
    numer (q + k + (n + 1)) k pComp (n + 1)
      ≤ 3 * lossQ (n + 1) k q + gramD (q + k + (n + 1)) (n + 1) k := by
  have e1 : q + k + (n + 1) - (n + 1) = q + k := by omega
  have e2 : q + k + (n + 1) - (n + 1) - k = q := by omega
  have hadj : adj (q + k + (n + 1)) (n + 1) k = List.range' (u q) (N q - 1) := by
    unfold adj; rw [e2]
  have hmem : ∀ z ∈ List.range' (u q) (N q - 1), z ∈ row q ∧ z + 1 ∈ row q := by
    intro z hz
    rw [List.mem_range'_1] at hz
    have hN := N_pos q
    have : u q + N q = u (q + 1) := by unfold N; have := (u_lt_succ q).le; omega
    simp only [row, Finset.mem_Ico]
    omega
  have hv := vert_le n k q
  have hb : ((adj (q + k + (n + 1)) (n + 1) k).filter fun z =>
        spin pComp (n + 1 + k) z ≠ spin pComp (n + 1 + k) (z + 1)).foldl
      (fun s z => s + rho (q + k + (n + 1)) (n + 1) k z *
        min (Mpar (q + k + (n + 1)) (n + 1) k z) (Mpar (q + k + (n + 1)) (n + 1) k (z + 1))) 0
      ≤ gramD (q + k + (n + 1)) (n + 1) k + 2 * lossQ (n + 1) k q := by
    rw [foldl_add_eq, zero_add]
    refine (filter_sum_le _ _
      (fun z => gramPair (q + k + (n + 1)) (n + 1) k z + (loc (n + 1) k z + loc (n + 1) k (z + 1)))
      _ (fun z hz hs => ?_) (fun z _ => ?_)).trans ?_
    · rw [hadj] at hz
      exact pair_le (hmem z hz).1 (hmem z hz).2 (by simpa using hs)
    · refine add_nonneg ?_ (add_nonneg (loc_nonneg _ _ _) (loc_nonneg _ _ _))
      unfold gramPair
      exact mul_nonneg (mul_nonneg (rho_nonneg _ _ _ _) (le_min (by positivity) (by positivity)))
        (sq_nonneg _)
    · rw [List.sum_map_add, lossQ_eq_loc]
      unfold gramD
      rw [hadj]
      have := adj_loc_le (loc (n + 1) k) (loc_nonneg _ _) q
      rw [hadj] at *
      linarith
  unfold numer
  rw [e1]
  linarith

/-! ### `V_d ≥ [D_r − 2^H/N_r]_+²` -/

lemma foldl_max_cases : ∀ (l : List ℚ) (a : ℚ), l.foldl max a = a ∨ l.foldl max a ∈ l
  | [], a => Or.inl rfl
  | y :: l, a => by
    rcases foldl_max_cases l (max a y) with h | h
    · rw [List.foldl_cons, h]
      rcases max_choice a y with h' | h'
      · exact Or.inl h'
      · right; rw [h']; exact List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The bracket `Y = [D_r − 2^H/N_r]_+`. -/
def Ybr (r : ℕ) : ℚ := max 0 (Dr r - 2 ^ (r / 4) / N r)

lemma Y_sq_le {r d : ℕ} (hd : d ≤ r / 4) : Ybr r ^ 2 * N r ≤ Keane.EV r d := by
  have hN : (0 : ℚ) < N r := by exact_mod_cast N_pos r
  set L := (List.range (N r + 1)).map fun j => (|Kol.d (seg (u r) (u r + j))| : ℚ)
  have hDr : Dr r * N r = L.foldl max 0 := by
    unfold Dr; field_simp; rfl
  have hY : Ybr r * N r = max 0 (L.foldl max 0 - 2 ^ (r / 4)) := by
    unfold Ybr
    rw [← hDr, max_mul_of_nonneg _ _ hN.le, zero_mul, sub_mul, div_mul_cancel₀ _ hN.ne']
  have hEV := Keane.EV_nonneg r d
  rcases foldl_max_cases L 0 with h0 | hmem
  · rw [h0] at hY
    have : Ybr r * N r = 0 := by
      rw [hY]; exact max_eq_left (by have h2 : (0 : ℚ) < 2 ^ (r / 4) := (by positivity); linarith)
    have hY0 : Ybr r = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hN.ne'
    rw [hY0]; simpa using hEV
  · obtain ⟨j, hj, hjeq⟩ := List.mem_map.1 hmem
    have hj' : j ≤ N r := by rw [List.mem_range] at hj; omega
    have hdr : d ≤ r := le_trans hd (Nat.div_le_self r 4)
    have pb := prefix_bound d (r - d) j (by rw [show r - d + d = r by omega]; exact hj')
    rw [show r - d + d = r by omega] at pb
    set M := (|Kol.d (seg (u r) (u r + j))| : ℚ)
    have h2 : (2 : ℚ) ^ d ≤ 2 ^ (r / 4) := pow_le_pow_right₀ (by norm_num) hd
    have hYN : (Ybr r * N r) ^ 2 ≤ (max (M - 2 ^ d) 0) ^ 2 := by
      rw [hY, ← hjeq]
      have a0 : 0 ≤ max 0 (M - 2 ^ (r / 4)) := le_max_left _ _
      have a1 : max 0 (M - 2 ^ (r / 4)) ≤ max (M - 2 ^ d) 0 :=
        max_le (le_max_right _ _) ((by linarith : M - 2 ^ (r / 4) ≤ M - 2 ^ d).trans
          (le_max_left _ _))
      exact pow_le_pow_left₀ a0 a1 2
    have : Ybr r ^ 2 * N r * N r ≤ Keane.EV r d * N r := by
      have := hYN.trans pb
      unfold Keane.EV
      nlinarith
    exact le_of_mul_le_mul_right this hN

-- `numer_le` on terminal rows `≤ 8` (vertical + boundary `≤ 3·loss + Gram_d`)
#guard (List.range 2).all fun n => [1, 2].all fun k => (List.range 4).all fun q =>
  decide (numer (q + k + (n + 1)) k pComp (n + 1) ≤
    3 * lossQ (n + 1) k q + gramD (q + k + (n + 1)) (n + 1) k)

/-! ### The reduction -/

/-- **The Gram bound** (the remaining step of (G)): over all tested ages and all
adjacent parent pairs, `Σ ρ · min(|A|,|B|) · (b_A − b_B)² ≤ 500 N_r`. -/
def GramBound (k : ℕ) : Prop :=
  ∀ r, ∑ d ∈ Icc 1 (r / 4 - k), gramD r d k ≤ 500 * N r

/-- The competitor bound of (G), rational form, from the Gram bound. -/
theorem GComp_q_of_gram {k : ℕ} (hG : GramBound k) (r : ℕ) :
    Ybr r ^ 2 * Zcost r k pComp ≤ 3 * k + 500 := by
  have hN : (0 : ℚ) < N r := by exact_mod_cast N_pos r
  rcases Nat.lt_or_ge (r / 4) k with hlt | hge
  · have : Icc 1 (r / 4 - k) = ∅ := by
      rw [show r / 4 - k = 0 by omega]; rfl
    unfold Zcost; rw [this]; simp; positivity
  set D := r / 4 - k
  -- each term
  have hterm : ∀ d ∈ Icc 1 D, Ybr r ^ 2 * Zterm r k pComp d ≤
      (3 * (Keane.EV r d - Keane.EV r (d + k)) + gramD r d k) / N r := by
    intro d hd
    have hd' := Finset.mem_Icc.1 hd
    obtain ⟨n, q, rfl, hr⟩ := Keane.split_rd (r := r) (k := k) hd'.1 (by omega)
    have hnum := numer_le n k q
    rw [← hr] at hnum
    have hloss : lossQ (n + 1) k q = Keane.EV r (n + 1) - Keane.EV r (n + 1 + k) := by
      rw [var_identity]; unfold Keane.EV
      rw [show r - (n + 1) = q + k by omega, show r - (n + 1 + k) = q by omega]
    rw [hloss] at hnum
    have hnum0 : 0 ≤ numer r k pComp (n + 1) := by
      have := Zterm_nonneg r k pComp (n + 1)
      rw [Zterm_eq] at this
      rcases (Keane.EV_nonneg r (n + 1)).lt_or_eq with hp | hz
      · have hp' : (0 : ℚ) < NV r (n + 1) := hp
        exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hp'))
      · unfold numer
        refine add_nonneg (Finset.sum_nonneg fun x _ => tQ_nonneg _ _) ?_
        rw [foldl_add_eq, zero_add]
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
        refine mul_nonneg (rho_nonneg _ _ _ _) (le_min ?_ ?_) <;>
          exact Finset.sum_nonneg fun x _ => tQ_nonneg _ _
    have hY := Y_sq_le (r := r) (d := n + 1) (by omega)
    rw [Zterm_eq]
    change Ybr r ^ 2 * (numer r k pComp (n + 1) / Keane.EV r (n + 1)) ≤ _
    rcases (Keane.EV_nonneg r (n + 1)).lt_or_eq with hp | hz
    · rw [mul_div_assoc', div_le_div_iff₀ hp hN]
      calc Ybr r ^ 2 * numer r k pComp (n + 1) * N r
          = (Ybr r ^ 2 * N r) * numer r k pComp (n + 1) := by ring
        _ ≤ Keane.EV r (n + 1) * numer r k pComp (n + 1) := by gcongr
        _ ≤ Keane.EV r (n + 1) * (3 * (Keane.EV r (n + 1) - Keane.EV r (n + 1 + k)) + gramD r (n + 1) k) := by
            gcongr
        _ = _ := by ring
    · have h0 : numer r k pComp (n + 1) / Keane.EV r (n + 1) = 0 := by rw [← hz, div_zero]
      rw [h0, mul_zero]
      exact div_nonneg (le_trans hnum0 hnum) hN.le
  unfold Zcost
  rw [Finset.mul_sum]
  calc ∑ d ∈ Icc 1 D, Ybr r ^ 2 * Zterm r k pComp d
      ≤ ∑ d ∈ Icc 1 D, (3 * (Keane.EV r d - Keane.EV r (d + k)) + gramD r d k) / N r :=
        Finset.sum_le_sum hterm
    _ = (3 * ∑ d ∈ Icc 1 D, (Keane.EV r d - Keane.EV r (d + k)) + ∑ d ∈ Icc 1 D, gramD r d k) / N r := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (3 * (k * N r) + 500 * N r) / N r := by
        gcongr
        · exact Keane.sum_window_le r k D (by omega)
        · exact hG r
    _ = 3 * k + 500 := by field_simp

/-- **(G), second inequality, from the Gram bound.** -/
theorem GComp_of_gram {k : ℕ} (hG : GramBound k) : GComp k := fun r => by
  have := GComp_q_of_gram hG r
  unfold Ybr at this
  exact_mod_cast this

/-- **(G) ⇒ Keane, modulo the Gram bound.** -/
theorem keane_of_Z_of_gram (hG : ∀ k ≥ 1, GramBound k) (h : ZDiverges) : Keane :=
  keane_of_Z (fun k hk => GSecond_of_comp (GComp_of_gram (hG k hk))) h

end Tgt
end Kol
