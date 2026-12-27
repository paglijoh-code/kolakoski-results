/-
dekking-zero-one, §9.7, (ii) ⟹ (iii): the graphs of keys, and the pigeonhole principle.
-/
import KolakoskiCore.DZMarker

/-!
* `sit h y m`: the key of the site `m` of `Δ^h y`; its successor and its children are determined.
* `Jc C₀ = Σ_{r=1}^{C₀} [4(r+1)²]^r` bounds the number of graphs with at most `C₀` vertices.
* `exists_cycle`: if `|K_h(x)| ≤ C₀` for `h ≤ n` and `n > J(C₀)`, a finite cycle (9.4) exists.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- A typed key. -/
abbrev Key := Bool × List Bool

/-! ### Keys of sites -/

lemma St.pred : ∀ {n : ℕ} {y : ℤ → Bool}, St (n + 1) y → St n y
  | 0, _, _ => trivial
  | _ + 1, _, h => ⟨h.1, St.pred h.2⟩

lemma St.mono {n m : ℕ} (h : m ≤ n) {y : ℤ → Bool} (hS : St n y) : St m y := by
  induction h with
  | refl => exact hS
  | step _ ih => exact ih hS.pred

lemma St.iter : ∀ {h : ℕ} {y : ℤ → Bool}, y ∈ Xs → St h y → Dz^[h] y ∈ Xs
  | 0, _, hy, _ => hy
  | n + 1, y, hy, hS => show Dz^[n] (Dz y) ∈ Xs from St.iter (h := n) (Dz_mem_Xs hy hS.1) hS.2

lemma St.isRS : ∀ {h : ℕ} {y : ℤ → Bool}, St (h + 1) y → IsRS (Dz^[h] y) 0
  | 0, _, hS => hS.1
  | n + 1, y, hS => show IsRS (Dz^[n] (Dz y)) 0 from St.isRS (h := n) hS.2

lemma kp_head : ∀ (h : ℕ) (y : ℤ → Bool), kp (h + 1) y = Dz^[h] y 0 :: kp h y
  | 0, y => rfl
  | h + 1, y => by rw [kp, kp_head h (Dz y)]; rfl

lemma cu_succ' : ∀ (h : ℕ) (y : ℤ → Bool) (m : ℤ), cu (h + 1) y m = cu h y (rs (Dz^[h] y) m)
  | 0, _, _ => rfl
  | h + 1, y, m => by rw [cu, cu_succ' h (Dz y) m]; rfl

/-- The key of the site `m` of `Δ^h y`. -/
noncomputable def sit (h : ℕ) (y : ℤ → Bool) (m : ℤ) : Key := ky h y (cu h y m)

variable {y : ℤ → Bool} {h : ℕ}

lemma sit_fst (hy : y ∈ Xs) (hS : St h y) (m : ℤ) : (sit h y m).1 = Dz^[h] y m := by
  rw [sit, ky, (St_cu hy hS m).2, zsh_apply, zero_add]

lemma tile_cu : ∀ {h : ℕ} {y : ℤ → Bool}, y ∈ Xs → St h y → ∀ m : ℕ,
    wd y 0 (cu h y m).toNat = Wf (wd (Dz^[h] y) 0 m) (kp h y)
  | 0, y, _, _, m => by simp [cu, kp]
  | h + 1, y, hy, hS, m => by
    have hN := noTri_of_mem_Xs hy
    have hD := Dz_mem_Xs hy hS.1
    have h0 : 0 ≤ cu h (Dz y) m := by
      have := (strictMono_cu hD hS.2).monotone (show (0 : ℤ) ≤ m by omega)
      rwa [cu_zero] at this
    have ih := tile_cu hD hS.2 m
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
    rw [cu, hk, wd_rs hN hS.1 k, kp, Wf_snoc, Function.iterate_succ_apply, ← ih, hk]
    simp

/-- One tile further, the phases are updated by `Bf`. -/
lemma kp_next : ∀ {h : ℕ} {y : ℤ → Bool}, y ∈ Xs → St h y →
    kp h (zsh (cu h y 1) y) = Bf [Dz^[h] y 0] (kp h y)
  | 0, _, _, _ => rfl
  | h + 1, y, hy, hS => by
    have hN := noTri_of_mem_Xs hy
    have hD := Dz_mem_Xs hy hS.1
    have ih := kp_next hD hS.2
    have h0 : 0 ≤ cu h (Dz y) 1 := by
      have := (strictMono_cu hD hS.2).monotone (show (0 : ℤ) ≤ 1 by omega)
      rwa [cu_zero] at this
    have ht := tile_cu hD hS.2 1
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
    rw [Nat.cast_one, hk, Int.toNat_natCast] at ht
    have hl := congrArg List.length ht
    rw [length_wd] at hl
    rw [kp, kp, cu, Dz_shift hN hS.1, ih, Bf_snoc, zsh_apply, zero_add, letter_rsZ hN hS.1, hk]
    have e : wd (Dz^[h] (Dz y)) 0 1 = [Dz^[h] (Dz y) 0] := by simp [wd]
    rw [e] at hl
    rw [Function.iterate_succ_apply]
    simp [← hl, Int.bodd_coe]

lemma sit_next (hy : y ∈ Xs) (hS : St h y) (m : ℤ) :
    sit h y (m + 1) = (Dz^[h] y (m + 1), Bf [(sit h y m).1] (sit h y m).2) := by
  refine Prod.ext (sit_fst hy hS _) ?_
  have h1 := kp_next (zsh_mem_Xs hy (cu h y m)) (St_cu hy hS m).1
  rw [cu_shift hy hS, zsh_zsh] at h1
  rw [sit_fst hy hS]
  rw [(St_cu hy hS m).2, zsh_apply, zero_add] at h1
  rw [← show kp h (zsh (cu h y m) y) = (sit h y m).2 from rfl, ← h1]
  change kp h (zsh (cu h y (m + 1)) y) = _
  congr 2; ring

/-- The bit of a key: its first phase. -/
def bt (k : Key) : Bool := k.2.headI

/-- The children of a key. -/
def chK (k : Key) : List Key :=
  match k with
  | (_, []) => []
  | (c, b :: t) => (b, t) :: if c then [(b, Bf [b] t)] else []

lemma sit_succ (hy : y ∈ Xs) (hS : St (h + 1) y) (m : ℤ) :
    sit (h + 1) y m = (Dz^[h + 1] y m,
      Dz^[h] y (rs (Dz^[h] y) m) :: (sit h y (rs (Dz^[h] y) m)).2) := by
  refine Prod.ext (sit_fst hy hS _) ?_
  change kp (h + 1) (zsh (cu (h + 1) y m) y) = _
  rw [kp_head, cu_succ', (St_cu hy hS.pred _).2, zsh_apply, zero_add]; rfl

lemma chK_sit (hy : y ∈ Xs) (hS : St (h + 1) y) (m : ℤ) :
    chK (sit (h + 1) y m) = sit h y (rs (Dz^[h] y) m) ::
      if Dz^[h + 1] y m then [sit h y (rs (Dz^[h] y) m + 1)] else [] := by
  have hX := St.iter hy hS.pred
  have hN := noTri_of_mem_Xs hX
  have h0 := hS.isRS
  rw [sit_succ hy hS, chK]
  have e1 := sit_fst hy hS.pred (rs (Dz^[h] y) m)
  congr 1
  · exact Prod.ext e1.symm rfl
  · split_ifs with hc
    · rw [sit_next hy hS.pred, e1]
      have h2 := rs_succ_eq hN h0 m
      have h3 : Dz (Dz^[h] y) m = true := by rwa [← Function.iterate_succ_apply' Dz]
      have h4 := isRS_rs hN h0 (m + 1)
      have h5 : ¬ IsRS (Dz^[h] y) (rs (Dz^[h] y) m + 1) := fun hRS => by
        obtain ⟨j, hj⟩ := exists_rs_eq hN h0 hRS
        have hm := strictMono_rs hN h0
        have : m < j := hm.lt_iff_lt.1 (by omega)
        have := hm.monotone (show m + 1 ≤ j by omega)
        rw [h3] at h2; simp only [val, ite_true] at h2; push_cast at h2; omega
      rw [IsRS, add_sub_cancel_right, not_not] at h5
      rw [h5]
    · rfl

/-- Adjacency of keys of `y` at depth `h`. -/
def Adj (h : ℕ) (y : ℤ → Bool) (k k' : Key) : Prop := ∃ m, sit h y m = k ∧ sit h y (m + 1) = k'

lemma mem_K_iff (hy : y ∈ Xs) (hS : St h y) {k : Key} : k ∈ K h y ↔ ∃ m, sit h y m = k := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨m, rfl⟩ := exists_cu hy hS a ha
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩; exact ⟨_, (St_cu hy hS m).1, rfl⟩

lemma chK_mem (hy : y ∈ Xs) (hS : St (h + 1) y) {k : Key} (hk : k ∈ K (h + 1) y) :
    ∀ k' ∈ chK k, k' ∈ K h y := by
  obtain ⟨m, rfl⟩ := (mem_K_iff hy hS).1 hk
  rw [chK_sit hy hS]
  intro k' hk'
  rw [mem_K_iff hy hS.pred]
  split_ifs at hk' <;> simp only [mem_cons, not_mem_nil, or_false] at hk'
  · rcases hk' with rfl | rfl <;> exact ⟨_, rfl⟩
  · exact ⟨_, hk'.symm⟩

lemma chK_len (hy : y ∈ Xs) (hS : St (h + 1) y) {k : Key} (hk : k ∈ K (h + 1) y) :
    (chK k).length = val k.1 := by
  obtain ⟨m, rfl⟩ := (mem_K_iff hy hS).1 hk
  rw [chK_sit hy hS, sit_fst hy hS]
  cases Dz^[h + 1] y m <;> simp [val]

lemma chK_lab {k : Key} : ∀ k' ∈ chK k, k'.1 = bt k := by
  obtain ⟨c, _ | ⟨b, t⟩⟩ := k
  · simp [chK]
  · intro k' hk'
    cases c <;> simp only [chK, mem_cons, not_mem_nil, or_false, ite_true, ite_false,
      Bool.false_eq_true] at hk'
    · rw [hk']; rfl
    · rcases hk' with rfl | rfl <;> rfl

lemma chK_chain (hy : y ∈ Xs) (hS : St (h + 1) y) {k : Key} (hk : k ∈ K (h + 1) y) :
    (chK k).IsChain (Adj h y) := by
  obtain ⟨m, rfl⟩ := (mem_K_iff hy hS).1 hk
  rw [chK_sit hy hS]
  split_ifs
  · simp only [isChain_cons_cons, isChain_singleton, and_true]; exact ⟨_, rfl, rfl⟩
  · exact isChain_singleton _

lemma chK_junc (hy : y ∈ Xs) (hS : St (h + 1) y) {k k' : Key} (hk : Adj (h + 1) y k k') :
    ∀ w ∈ (chK k).getLast?, ∀ w' ∈ (chK k').head?, Adj h y w w' := by
  obtain ⟨m, rfl, rfl⟩ := hk
  have h2 := rs_succ_eq (noTri_of_mem_Xs (St.iter hy hS.pred)) hS.isRS m
  rw [← Function.iterate_succ_apply' Dz] at h2
  rw [chK_sit hy hS, chK_sit hy hS]
  intro w hw w' hw'
  rw [head?_cons, Option.mem_some_iff] at hw'
  subst hw'
  cases hc : Dz^[h + 1] y m
  · rw [hc] at h2 hw
    simp at hw
    exact ⟨_, hw, by rw [h2]; rfl⟩
  · rw [hc] at h2 hw
    simp at hw
    refine ⟨_, hw, ?_⟩
    rw [h2]; congr 1; simp [val]; ring

lemma bt_alt (hy : y ∈ Xs) (hS : St (h + 1) y) {k k' : Key} (hk : Adj (h + 1) y k k') :
    bt k' = !bt k := by
  obtain ⟨m, rfl, rfl⟩ := hk
  rw [sit_next hy hS, sit_succ hy hS m]
  simp [bt, Bf]

/-- The successor of a key is determined by its letter. -/
lemma adj_unique (hy : y ∈ Xs) (hS : St h y) {k k₁ k₂ : Key} (h1 : Adj h y k k₁)
    (h2 : Adj h y k k₂) (e : k₁.1 = k₂.1) : k₁ = k₂ := by
  obtain ⟨m, rfl, rfl⟩ := h1
  obtain ⟨m', h3, rfl⟩ := h2
  rw [sit_next hy hS, sit_next hy hS, h3] at *
  exact Prod.ext e rfl

lemma Adj.left (hy : y ∈ Xs) (hS : St h y) {k k' : Key} (h1 : Adj h y k k') : k ∈ K h y :=
  (mem_K_iff hy hS).2 (by obtain ⟨m, e, -⟩ := h1; exact ⟨m, e⟩)

lemma Adj.right (hy : y ∈ Xs) (hS : St h y) {k k' : Key} (h1 : Adj h y k k') : k' ∈ K h y :=
  (mem_K_iff hy hS).2 (by obtain ⟨m, -, e⟩ := h1; exact ⟨_, e⟩)

/-! ### Counting the graphs -/

/-- Labelled graphs on `r + 1 ≤ C₀` vertices with at most two successors, one for each letter. -/
abbrev Code (C₀ : ℕ) : Type :=
  Σ r : Fin C₀, (Fin (r + 1) → Bool × Bool × Option (Fin (r + 1)) × Option (Fin (r + 1)))

/-- `J(C₀) = Σ_{r=1}^{C₀} [4(r+1)²]^r`. -/
def Jc (C₀ : ℕ) : ℕ := ∑ r ∈ Finset.Icc 1 C₀, (4 * (r + 1) ^ 2) ^ r

lemma card_Code (C₀ : ℕ) : Fintype.card (Code C₀) = Jc C₀ := by
  rw [Fintype.card_sigma, Jc]
  simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_bool, Fintype.card_option,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [Fin.sum_univ_eq_sum_range (fun r => (2 * (2 * ((r + 1 + 1) * (r + 1 + 1)))) ^ (r + 1)) C₀,
    Finset.range_eq_Ico, Finset.sum_Ico_add' (fun r => (2 * (2 * ((r + 1) * (r + 1)))) ^ r) 0 C₀ 1]
  refine Finset.sum_congr (by ext; simp) fun r _ => by ring

/-- A labelled graph is coded by `f` through a bijection of its vertex set with `Fin (r + 1)`. -/
def Coded (C₀ : ℕ) (S : Set Key) (A : Key → Key → Prop) (D : Code C₀) : Prop :=
  ∃ φ : S ≃ Fin (D.1 + 1), ∀ k : S, (D.2 (φ k)).1 = k.1.1 ∧ (D.2 (φ k)).2.1 = bt k.1 ∧
    (∀ k' : S, (D.2 (φ k)).2.2.1 = some (φ k') ↔ A k.1 k'.1 ∧ k'.1.1 = false) ∧
    (∀ k' : S, (D.2 (φ k)).2.2.2 = some (φ k') ↔ A k.1 k'.1 ∧ k'.1.1 = true)

lemma exists_code {C₀ : ℕ} (hy : y ∈ Xs) (hS : St h y) (hK : (K h y).ncard ≤ C₀) :
    ∃ D, Coded C₀ (K h y) (Adj h y) D := by
  classical
  have h1 := one_le_K (n := h) hy
  have : Fintype (K h y) := (finite_K h y).fintype
  have hc : Fintype.card (K h y) = (K h y).ncard - 1 + 1 := by
    rw [← Nat.card_eq_fintype_card]; change (K h y).ncard = _; omega
  let φ := Fintype.equivFinOfCardEq hc
  let nx : Bool → K h y → Option (Fin ((K h y).ncard - 1 + 1)) := fun b k =>
    if hk : ∃ k' : K h y, Adj h y k.1 k'.1 ∧ k'.1.1 = b then some (φ hk.choose) else none
  have hnx : ∀ b k (k' : K h y), nx b k = some (φ k') ↔ Adj h y k.1 k'.1 ∧ k'.1.1 = b := by
    intro b k k'
    by_cases hk : ∃ k' : K h y, Adj h y k.1 k'.1 ∧ k'.1.1 = b
    · simp only [nx]
      rw [dite_eq_left hk, Option.some.injEq, φ.injective.eq_iff]
      have h2 := hk.choose_spec
      constructor
      · intro e; rwa [← e]
      · intro h3
        exact Subtype.ext (adj_unique hy hS h2.1 h3.1 (h2.2.trans h3.2.symm))
    · simp only [nx]
      rw [dite_eq_right hk]
      exact iff_of_false (by simp) fun h3 => hk ⟨k', h3⟩
  refine ⟨⟨⟨(K h y).ncard - 1, by omega⟩, fun i =>
    ((φ.symm i).1.1, bt (φ.symm i).1, nx false (φ.symm i), nx true (φ.symm i))⟩, φ, fun k => ?_⟩
  simp only [φ.symm_apply_apply]
  exact ⟨trivial, trivial, hnx false k, hnx true k⟩

/-- Two graphs with the same code are isomorphic. -/
lemma Coded.iso {C₀ : ℕ} {S S' : Set Key} {A A' : Key → Key → Prop} {D : Code C₀}
    (h : Coded C₀ S A D) (h' : Coded C₀ S' A' D) (hA : ∀ k k', A k k' → k ∈ S ∧ k' ∈ S) :
    ∃ ψ : Key → Key, (∀ k ∈ S, ψ k ∈ S' ∧ (ψ k).1 = k.1 ∧ bt (ψ k) = bt k) ∧
      ∀ k k', A k k' → A' (ψ k) (ψ k') := by
  classical
  obtain ⟨φ, H⟩ := h
  obtain ⟨φ', H'⟩ := h'
  let ψ : Key → Key := fun k => if hk : k ∈ S then (φ'.symm (φ ⟨k, hk⟩)).1 else k
  have hψ : ∀ k (hk : k ∈ S), ψ k = (φ'.symm (φ ⟨k, hk⟩)).1 := fun k hk => dite_eq_left hk
  have hcode : ∀ k (hk : k ∈ S), φ' (φ'.symm (φ ⟨k, hk⟩)) = φ ⟨k, hk⟩ := fun k hk =>
    φ'.apply_symm_apply _
  refine ⟨ψ, fun k hk => ?_, fun k k' hkk => ?_⟩
  · rw [hψ k hk]
    have h1 := H ⟨k, hk⟩
    have h2 := H' (φ'.symm (φ ⟨k, hk⟩))
    rw [hcode] at h2
    exact ⟨Subtype.coe_prop _, h2.1.symm.trans h1.1, h2.2.1.symm.trans h1.2.1⟩
  · obtain ⟨hk, hk'⟩ := hA k k' hkk
    rw [hψ k hk, hψ k' hk']
    have h1 := H ⟨k, hk⟩
    have h2 := H' (φ'.symm (φ ⟨k, hk⟩))
    rw [hcode] at h2
    cases hb : k'.1
    · have h3 := (h1.2.2.1 ⟨k', hk'⟩).2 ⟨hkk, hb⟩
      rw [← hcode k' hk'] at h3
      exact ((h2.2.2.1 _).1 h3).1
    · have h3 := (h1.2.2.2 ⟨k', hk'⟩).2 ⟨hkk, hb⟩
      rw [← hcode k' hk'] at h3
      exact ((h2.2.2.2 _).1 h3).1

/-! ### The cycle -/

/-- A cycle from two isomorphic graphs `Γ_j ≅ Γ_{j+p}`, `j ≥ 1`. -/
lemma cycle_of_iso {n j p : ℕ} (hy : y ∈ Xs) (hS : St n y) (hj : 1 ≤ j) (hp : 1 ≤ p)
    (hn : j + p ≤ n) {ψ : Key → Key}
    (h1 : ∀ k ∈ K j y, ψ k ∈ K (j + p) y ∧ (ψ k).1 = k.1 ∧ bt (ψ k) = bt k)
    (h2 : ∀ k k', Adj j y k k' → Adj (j + p) y (ψ k) (ψ k')) :
    ∃ (V : Type) (_ : Finite V), Nonempty (Cy p V) := by
  classical
  have hS' : ∀ i, i ≤ j + p → St i y := fun i hi => hS.mono (by omega)
  let V := {v : Fin p × Key // v.2 ∈ K (j + p - v.1) y}
  have hfin : Finite V := by
    have : {v : Fin p × Key | v.2 ∈ K (j + p - v.1) y}.Finite :=
      ((Set.finite_univ (α := Fin p)).prod (Set.finite_iUnion fun i : Fin p =>
        finite_K (j + p - i) y)).subset fun v hv => ⟨mem_univ _, mem_iUnion.2 ⟨v.1, hv⟩⟩
    exact this.to_subtype
  let AV : Fin p × Key → Fin p × Key → Prop := fun v v' =>
    v.1 = v'.1 ∧ Adj (j + p - v.1) y v.2 v'.2
  let tr : Fin p → Key → Fin p × Key := fun i k =>
    if hi : (i : ℕ) + 1 < p then (⟨i + 1, hi⟩, k) else (⟨0, hp⟩, ψ k)
  have e1 : ∀ i : Fin p, j + p - (i : ℕ) = j + p - (i + 1) + 1 := fun i => by omega
  have trm : ∀ (i : Fin p) k, k ∈ K (j + p - (i + 1)) y → (tr i k).2 ∈ K (j + p - (tr i k).1) y := by
    intro i k hk
    by_cases hi : (i : ℕ) + 1 < p
    · simp only [tr, dite_eq_left hi]; exact hk
    · simp only [tr, dite_eq_right hi]
      rw [show j + p - ((i : ℕ) + 1) = j by omega] at hk
      exact (h1 k hk).1
  have trl : ∀ (i : Fin p) k, k ∈ K (j + p - (i + 1)) y → (tr i k).2.1 = k.1 := by
    intro i k hk
    by_cases hi : (i : ℕ) + 1 < p
    · simp only [tr, dite_eq_left hi]
    · simp only [tr, dite_eq_right hi]
      rw [show j + p - ((i : ℕ) + 1) = j by omega] at hk
      exact (h1 k hk).2.1
  have trv : ∀ (i : Fin p) k, (((tr i k).1 : ℕ) : ZMod p) = ((i : ℕ) : ZMod p) + 1 := by
    intro i k
    by_cases hi : (i : ℕ) + 1 < p
    · simp only [tr, dite_eq_left hi]; push_cast; rfl
    · simp only [tr, dite_eq_right hi]
      have : (i : ℕ) + 1 = p := by omega
      rw [← Nat.cast_one, ← Nat.cast_add, this]; simp
  have tra : ∀ (i : Fin p) k k', Adj (j + p - (i + 1)) y k k' → AV (tr i k) (tr i k') := by
    intro i k k' hk
    by_cases hi : (i : ℕ) + 1 < p
    · simp only [tr, dite_eq_left hi]; exact ⟨rfl, hk⟩
    · simp only [tr, dite_eq_right hi]
      rw [show j + p - ((i : ℕ) + 1) = j by omega] at hk
      exact ⟨rfl, h2 _ _ hk⟩
  have hSv : ∀ i : Fin p, St (j + p - (i + 1) + 1) y := fun i => hS' _ (by omega)
  have hch : ∀ v : V, ∃ l : List V, l.map Subtype.val = (chK v.1.2).map (tr v.1.1) := by
    intro v
    have hv := v.2
    rw [e1] at hv
    have : ∀ u ∈ (chK v.1.2).map (tr v.1.1), u.2 ∈ K (j + p - u.1) y := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
      exact trm _ _ (chK_mem hy (hSv _) hv k hk)
    exact ⟨((chK v.1.2).map (tr v.1.1)).attachWith _ this, List.attachWith_map_subtype_val _⟩
  choose ch hch using hch
  refine ⟨V, hfin, ⟨{
    lev := fun v => ((v.1.1 : ℕ) : ZMod p)
    adj := fun v v' => AV v.1 v'.1
    a := fun v => v.1.2.1
    e := fun v => bt v.1.2
    ch := ch
    ne := fun i => ?_
    adj_lev := fun u v huv => by rw [huv.1]
    path := fun v => ?_
    alt := fun u v huv => ?_
    ch_len := fun v => ?_
    ch_lev := fun v w hw => ?_
    ch_lab := fun v w hw => ?_
    ch_path := fun v => ?_
    ch_junc := fun u v huv w hw w' hw' => ?_ }⟩⟩
  · have : NeZero p := ⟨by omega⟩
    have hi := ZMod.val_lt i
    exact ⟨⟨(⟨i.val, hi⟩, sit (j + p - i.val) y 0),
      (mem_K_iff hy (hS' _ (by omega))).2 ⟨0, rfl⟩⟩, by simp⟩
  · obtain ⟨m, hm⟩ := (mem_K_iff hy (hS' _ (by omega))).1 v.2
    refine ⟨fun z => ⟨(v.1.1, sit (j + p - v.1.1) y (m + z)),
      (mem_K_iff hy (hS' _ (by omega))).2 ⟨_, rfl⟩⟩, ?_, fun z => ⟨rfl, m + z, rfl, ?_⟩⟩
    · refine Subtype.ext (Prod.ext rfl ?_)
      beta_reduce; rw [add_zero]; exact hm
    · beta_reduce; rw [add_assoc]
  · have h3 := huv.2
    rw [e1] at h3
    exact bt_alt hy (hSv _) h3
  · have hv := v.2
    rw [e1] at hv
    have h3 := congrArg List.length (hch v)
    rw [length_map, length_map, chK_len hy (hSv _) hv] at h3
    exact h3
  · have h3 : w.1 ∈ (ch v).map Subtype.val := List.mem_map_of_mem hw
    rw [hch] at h3
    obtain ⟨k, -, hk⟩ := List.mem_map.1 h3
    rw [← hk]; exact trv _ _
  · have h3 : w.1 ∈ (ch v).map Subtype.val := List.mem_map_of_mem hw
    rw [hch] at h3
    obtain ⟨k, hk, hk'⟩ := List.mem_map.1 h3
    have hv := v.2
    rw [e1] at hv
    rw [← hk', trl _ _ (chK_mem hy (hSv _) hv k hk)]
    exact chK_lab k hk
  · have hv := v.2
    rw [e1] at hv
    have h3 : ((ch v).map Subtype.val).IsChain AV := by
      rw [hch, isChain_map]
      exact (chK_chain hy (hSv _) hv).imp fun a b hab => tra _ _ _ hab
    rwa [isChain_map] at h3
  · have h3 : w.1 ∈ ((ch u).map Subtype.val).getLast? := by
      rw [getLast?_map]; exact Option.mem_map_of_mem _ hw
    have h4 : w'.1 ∈ ((ch v).map Subtype.val).head? := by
      rw [head?_map]; exact Option.mem_map_of_mem _ hw'
    rw [hch, getLast?_map] at h3
    rw [hch, head?_map] at h4
    obtain ⟨k, hk, h3⟩ := Option.mem_map.1 h3
    obtain ⟨k', hk', h4⟩ := Option.mem_map.1 h4
    have h5 := huv.2
    rw [e1] at h5
    have h6 := chK_junc hy (hSv _) h5 k hk k' hk'
    rw [← h3, ← h4, ← huv.1]
    exact tra _ _ _ h6

/-- **(ii) ⟹ (iii).** If `|K_h(x)| ≤ C₀` for all `h ≤ n` and `n > J(C₀)`, a cycle (9.4) exists. -/
theorem exists_cycle {x : ℤ → Bool} (hx : x ∈ Xs) {C₀ n : ℕ} (hK : ∀ h ≤ n, (K h x).ncard ≤ C₀)
    (hn : Jc C₀ < n) : ∃ p, 1 ≤ p ∧ ∃ (V : Type) (_ : Finite V), Nonempty (Cy p V) := by
  classical
  obtain ⟨⟨_, a, hSa, -⟩⟩ : Nonempty (K n x) :=
    ((ncard_pos (finite_K n x)).1 (one_le_K hx)).to_subtype
  have hK' : ∀ h ≤ n, (K h (zsh a x)).ncard ≤ C₀ := fun h hh => by rw [K_zsh]; exact hK h hh
  have hy : zsh a x ∈ Xs := zsh_mem_Xs hx a
  generalize zsh a x = y at hSa hK' hy
  have hS : ∀ i : Fin n, St (i + 1) y := fun i => hSa.mono (by omega)
  choose D hD using fun i : Fin n => exists_code hy (hS i) (hK' (i + 1) (by omega))
  obtain ⟨i, i', hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt D (by
    rw [card_Code, Fintype.card_fin]; exact hn)
  wlog hlt : i < i' generalizing i i'
  · exact this i' i hne.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  have h1 := hD i
  rw [e] at h1
  have hlt' : (i : ℕ) < i' := hlt
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hlt'.le
  obtain ⟨ψ, h3, h4⟩ := h1.iso (hD i') fun k k' hk => ⟨hk.left hy (hS i), hk.right hy (hS i)⟩
  have ei : (i' : ℕ) + 1 = i + 1 + p := by omega
  rw [ei] at h3 h4
  exact ⟨p, by omega, cycle_of_iso hy hSa (by omega) (by omega) (by omega) h3 h4⟩

end DZ
end Kol
