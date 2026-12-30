import SrRet

/-! short-returns, Theorem R(c): the n-cells on one side of site 0 in its tile, (5.12). -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {η : Law}

/-- Every site lies in one n-cell. -/
lemma cell_of (n : ℕ) (hx : x ∈ Xs) (z : ℤ) : ∃ l, Dk.En n x l ≤ z ∧ z < Dk.En n x (l+1) := by
  have m := En_mono n hx
  obtain ⟨l,a,b⟩ := Int.exists_greatest_of_bdd (P := fun l => Dk.En n x l ≤ z)
    ⟨(z-Dk.En n x 0).toNat,fun l h => by
      by_contra c
      have e := En_add n hx 0 l.toNat
      have : ((l.toNat:ℕ):ℤ) = l := by omega
      rw [this,zero_add] at e; omega⟩
    ⟨-((Dk.En n x 0-z).toNat:ℕ),by
      have e := En_add n hx (-((Dk.En n x 0-z).toNat:ℕ)) (Dk.En n x 0-z).toNat
      rw [neg_add_cancel] at e; omega⟩
  exact ⟨l,a,not_le.1 fun h => absurd (b _ h) (by omega)⟩

/-- The start of the n-cell of the site z is the start of a numbered cell. -/
lemma cell_start (n : ℕ) (hx : x ∈ Xs) {z l : ℤ} (h : Dk.En n x l ≤ z ∧ z < Dk.En n x (l+1)) :
    z+tl n (zsh z x) = Dk.En n x l := by
  have e := En_zsh n hx h 0
  rw [En_zero,add_zero] at e; omega

open Classical in
/-- The number of n-cells in the h-cell of site 0 beyond the n-cell of site 0, in direction σ. -/
noncomputable def Nr (σ : ℤ) (n h : ℕ) (x : ℤ → Bool) : ℕ :=
  ((Finset.Icc 1 (th h x-tl h x).toNat).filter fun l : ℕ =>
    tl h x ≤ Dk.En n x (σ*l) ∧ Dk.En n x (σ*l) < th h x).card

lemma Nr_mono (σ : ℤ) (n : ℕ) {h h' : ℕ} (k : h ≤ h') (hx : x ∈ Xs) : Nr σ n h x ≤ Nr σ n h' x := by
  classical
  have t := tile_le k hx
  refine Finset.card_le_card fun l hl => ?_
  simp only [Finset.mem_filter,Finset.mem_Icc] at hl ⊢
  omega

/-- If the type occurs only once in the h-cell, the next copy lies beyond the h-cell. -/
lemma once_tau {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {n h : ℕ} (k : n ≤ h) (hx : x ∈ Xs) (o : Once n h x)
    (e : ∃ i, 1 ≤ cp σ n i x) : 1+Nr σ n h x ≤ tau σ n 1 x := by
  classical
  have m := En_mono n hx
  have t := tile_le k hx
  have p : 1 ≤ cp σ n (tau σ n 1 x) x := Nat.sInf_mem (s := {i | 1 ≤ cp σ n i x}) e
  obtain ⟨l,hl⟩ := Finset.card_pos.1 p
  simp only [Finset.mem_filter,Finset.mem_Icc] at hl
  obtain ⟨⟨l1,l2⟩,l3⟩ := hl
  have E0 : Dk.En n x 0 = tl n x := En_zero n x
  have E1 : Dk.En n x 1 = th n x := En_one n x
  have out : ¬(tl h x ≤ Dk.En n x (σ*l) ∧ Dk.En n x (σ*l) < th h x) := fun ⟨a,b⟩ => by
    obtain ⟨c,d⟩ := o _ a b l3
    rw [← E0] at c
    rw [← E1] at d
    have c := m.le_iff_le.1 c
    have d := m.lt_iff_lt.1 d
    rcases hσ with s | s <;> · subst s; omega
  have s : Nr σ n h x ≤ (Finset.Icc 1 (tau σ n 1 x-1)).card := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter,Finset.mem_Icc] at hi ⊢
    refine ⟨hi.1.1,?_⟩
    by_contra c
    refine out ?_
    rcases hσ with s | s
    · subst s
      have a := m.monotone (show 1*(l:ℤ) ≤ 1*(i:ℤ) by omega)
      have b := m.monotone (show (0:ℤ) ≤ 1*(l:ℤ) by omega)
      omega
    · subst s
      have a := m.monotone (show -1*(i:ℤ) ≤ -1*(l:ℤ) by omega)
      have b := m (show -1*(l:ℤ) < 1 by omega)
      omega
  rw [Nat.card_Icc] at s
  omega

/-- The number of sites of the h-cell from site 0 on in direction σ, site 0 included. -/
noncomputable def sd (σ : ℤ) (h : ℕ) (x : ℤ → Bool) : ℤ := if σ = 1 then th h x else 1-tl h x
/-- These sites. -/
noncomputable def Sd (σ : ℤ) (h : ℕ) (x : ℤ → Bool) : Finset ℤ :=
  if σ = 1 then Finset.Ico 0 (th h x) else Finset.Ico (tl h x) 1
lemma card_Sd (σ : ℤ) (h : ℕ) (hx : x ∈ Xs) : ((Sd σ h x).card:ℤ) = sd σ h x := by
  have := tl_nonpos_th_pos h hx
  unfold Sd sd
  split_ifs <;> · rw [Int.card_Ico]; omega

open Classical in
/-- The sites on one side that lie in short cells are covered by few cells. -/
lemma short_sites {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {n h : ℕ} (k : n ≤ h) (hx : x ∈ Xs) {r : ℝ} (hr : 0 ≤ r) :
    (((Sd σ h x).filter fun z => ln n (zsh z x) ≤ r).card : ℝ) ≤ (1+Nr σ n h x)*r := by
  have m := En_mono n hx
  have t := tl_nonpos_th_pos h hx
  have tn := tl_nonpos_th_pos n hx
  have E0 : Dk.En n x 0 = tl n x := En_zero n x
  have E1 : Dk.En n x 1 = th n x := En_one n x
  let T : Finset ℤ := insert (tl n x) (((Finset.Icc 1 (th h x-tl h x).toNat).filter fun l : ℕ =>
    tl h x ≤ Dk.En n x (σ*l) ∧ Dk.En n x (σ*l) < th h x).image fun l : ℕ => Dk.En n x (σ*l))
  have cT : T.card ≤ 1+Nr σ n h x := by
    refine (Finset.card_insert_le _ _).trans ?_
    have : _ ≤ Nr σ n h x := Finset.card_image_le (s := (Finset.Icc 1 (th h x-tl h x).toNat).filter fun l : ℕ =>
      tl h x ≤ Dk.En n x (σ*l) ∧ Dk.En n x (σ*l) < th h x) (f := fun l : ℕ => Dk.En n x (σ*l))
    omega
  have map : ∀ z ∈ (Sd σ h x).filter fun z => ln n (zsh z x) ≤ r, z+tl n (zsh z x) ∈ T := by
    intro z hz
    have hz := (Finset.mem_filter.1 hz).1
    obtain ⟨l,a,b⟩ := cell_of n hx z
    rw [cell_start n hx ⟨a,b⟩]
    have inT : tl h x ≤ z ∧ z < th h x := by
      unfold Sd at hz; split_ifs at hz <;> · rw [Finset.mem_Ico] at hz; omega
    have u := tile_le k (zsh_mem_Xs hx z)
    have w := tile_zsh h hx inT
    have c := cell_start n hx ⟨a,b⟩
    have tl0 := tile_le k hx
    by_cases l0 : l = 0
    · rw [l0,E0]; exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l.natAbs,?_,?_⟩)
    · have s : σ*(l.natAbs:ℤ) = l := by
        rcases hσ with s | s
        · subst s
          simp only [Sd,ite_true,Finset.mem_Ico] at hz
          have := m.lt_iff_lt.1 (show Dk.En n x 0 < Dk.En n x (l+1) by omega)
          omega
        · subst s
          rw [Sd,ite_eq_right (by omega),Finset.mem_Ico] at hz
          have := m.lt_iff_lt.1 (show Dk.En n x l < Dk.En n x 1 by omega)
          omega
      have q : ((l.natAbs:ℕ):ℤ) ≤ th h x-tl h x := by
        rcases le_total 0 l with p | p
        · have := En_add n hx 0 l.natAbs
          rw [zero_add,show ((l.natAbs:ℕ):ℤ) = l by omega] at this
          omega
        · have := En_add n hx l l.natAbs
          rw [show l+((l.natAbs:ℕ):ℤ) = 0 by omega] at this
          omega
      simp only [Finset.mem_filter,Finset.mem_Icc,s]
      omega
    · have s : σ*(l.natAbs:ℤ) = l := by
        rcases hσ with s | s
        · subst s
          simp only [Sd,ite_true,Finset.mem_Ico] at hz
          have := m.lt_iff_lt.1 (show Dk.En n x 0 < Dk.En n x (l+1) by omega)
          omega
        · subst s
          rw [Sd,ite_eq_right (by omega),Finset.mem_Ico] at hz
          have := m.lt_iff_lt.1 (show Dk.En n x l < Dk.En n x 1 by omega)
          omega
      rw [s]
  have fib : ∀ s ∈ T, (((Sd σ h x).filter fun z => ln n (zsh z x) ≤ r).filter
      fun z => z+tl n (zsh z x) = s).card ≤ ⌊r⌋₊ := by
    intro s _
    refine le_trans (Finset.card_le_card (t := Finset.Ico s (s+⌊r⌋₊)) fun z hz => ?_) (by simp)
    simp only [Finset.mem_filter] at hz
    have v := tl_nonpos_th_pos n (zsh_mem_Xs hx z)
    have q : th n (zsh z x)-tl n (zsh z x) ≤ (⌊r⌋₊:ℤ) := by
      have : (th n (zsh z x)-tl n (zsh z x)).toNat ≤ ⌊r⌋₊ := Nat.le_floor (by
        have := hz.1.2
        unfold ln at this
        have c : (((th n (zsh z x)-tl n (zsh z x)).toNat:ℕ):ℤ) = th n (zsh z x)-tl n (zsh z x) := by omega
        have c' : (((th n (zsh z x)-tl n (zsh z x)).toNat:ℕ):ℝ) = (th n (zsh z x):ℝ)-tl n (zsh z x) := by
          exact_mod_cast congrArg (Int.cast (R := ℝ)) c
        rw [c']; exact_mod_cast this)
      omega
    rw [Finset.mem_Ico]; omega
  have := Finset.card_le_mul_card_image_of_maps_to map _ fib
  have a : (((Sd σ h x).filter fun z => ln n (zsh z x) ≤ r).card : ℝ) ≤ (⌊r⌋₊:ℝ)*T.card := by
    exact_mod_cast this
  refine a.trans ?_
  rw [mul_comm]
  have b : (T.card:ℝ) ≤ 1+Nr σ n h x := by exact_mod_cast cT
  exact mul_le_mul b (Nat.floor_le hr) (Nat.cast_nonneg _) (by positivity)

/-- The share of the h-cell in n-cells longer than r. -/
noncomputable def lsh (n h : ℕ) (r : ℝ) : (ℤ → Bool) → ℝ :=
  tileAvg h ({y | r < ln n y}.indicator fun _ => 1)

/-- One height, for one point. -/
lemma one_point {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {n h : ℕ} (k : n ≤ h) (hx : x ∈ Xs) {r δ : ℝ} (hr : 0 ≤ r)
    (a : 2*δ*ln h x < sd σ h x) (b : lsh n h r x ≤ δ) : δ*ln h x ≤ (1+Nr σ n h x)*r := by
  classical
  have t := tl_nonpos_th_pos h hx
  have L := ln_pos h hx
  have s : (((Sd σ h x).filter fun z => ¬ ln n (zsh z x) ≤ r).card : ℝ) ≤ δ*ln h x := by
    unfold lsh tileAvg at b
    rw [div_le_iff₀ L] at b
    refine le_trans ?_ b
    have e : ∑ z ∈ Finset.Ico (tl h x) (th h x), {y | r < ln n y}.indicator (fun _ => (1:ℝ)) (zsh z x) =
        (((Finset.Ico (tl h x) (th h x)).filter fun z => r < ln n (zsh z x)).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun z _ => by simp only [indicator,Set.mem_ofPred_eq]
    rw [e]
    refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
    simp only [Finset.mem_filter,not_le,Finset.mem_Ico] at hz ⊢
    refine ⟨?_,hz.2⟩
    have hz := hz.1
    unfold Sd at hz; split_ifs at hz <;> · rw [Finset.mem_Ico] at hz; omega
  have c := Finset.card_filter_add_card_filter_not (s := Sd σ h x) (fun z => ln n (zsh z x) ≤ r)
  have d : ((Sd σ h x).card:ℝ) = sd σ h x := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (card_Sd σ h hx)
  have c' : (((Sd σ h x).filter fun z => ln n (zsh z x) ≤ r).card : ℝ)+
      ((Sd σ h x).filter fun z => ¬ ln n (zsh z x) ≤ r).card = sd σ h x := by rw [← d,← c]; push_cast; rfl
  have := short_sites hσ k hx hr
  linarith

end Kol.Sr
#print axioms Kol.Sr.one_point
#print axioms Kol.Sr.once_tau
