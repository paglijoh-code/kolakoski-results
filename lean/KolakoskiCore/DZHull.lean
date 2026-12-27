/-
dekking-zero-one, §0.2, Proposition 9.1 and Theorem 8: the smooth hull `X = Xs`, tile lifts, mixing
of the derivative, and the criterion for minimality.
-/
import KolakoskiCore.TileEmbed
import KolakoskiCore.FGKey
import KolakoskiCore.FGNu

/-!
* `tile_lift`: every tile word on the letter `y 0` is read at the origin of a lift of `y`, and the
  iterated pointed derivative at every site of the tile is `y`.
* `mem_Lg_Xs`: the language of `X` is the set of smooth words.
* `mixing`: Proposition 9.1, `Δ = TZ.DD` is topologically mixing on `X`; `closed_deriv`: a closed
  set `F ≠ X` with `Δ^p F ⊆ F` has empty interior in `X`, and so has a finite union.
* `theorem8`: `X` is minimal iff no minimal subshift of `X` has a continuous lock.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG

variable {x y : ℤ → Bool}

lemma hd_of_mem_Q {c : Bool} (hx : x ∈ Q c) : hd x = x := by
  have : ¬ x (-1) = x 0 := by simpa [IsRS] using hx.2.1
  rw [hd, st, ite_eq_right this]; funext z; simp

lemma DD_of_mem_Q {c : Bool} (hx : x ∈ Q c) : DD x = Dz x := by rw [DD, hd_of_mem_Q hx]

/-- **Tile lifts.** -/
theorem tile_lift (hy : y ∈ Xs) (ts : List Bool) : ∃ x ∈ Xs,
    wd x 0 (W (y 0) ts).length = W (y 0) ts ∧
    ∀ m : ℕ, m < (W (y 0) ts).length → DD^[ts.length] (zsh m x) = y := by
  induction ts using List.reverseRecOn with
  | nil => exact ⟨y, hy, by simp [W, Wf, wd], fun m hm => by
      have : m = 0 := by simpa [W, Wf] using hm
      subst this; funext z; simp⟩
  | append_singleton ts t ih =>
    obtain ⟨x, hx, hw, hD⟩ := ih
    have hQ := lf_mem hx t
    have hN := noTri_of_mem_Xs hQ.1
    set L := (W (y 0) ts).length
    have e := wd_rs hN hQ.2.1 L
    rw [Dz_lf hx, hw, hQ.2.2, W, ← Wf_snoc] at e
    have hl : (W (y 0) (ts ++ [t])).length = (rs (lf t x) L).toNat := by
      rw [W, ← e, length_wd]
    refine ⟨lf t x, hQ.1, by rw [hl, e]; rfl, fun m hm => ?_⟩
    obtain ⟨k, hk⟩ := exists_inRun hN (m : ℤ)
    have hst : st (lf t x) = 0 := by
      have : ¬ lf t x (-1) = lf t x 0 := by simpa [IsRS] using hQ.2.1
      rw [st, ite_eq_right this]
    have hk' := hk
    rw [InRun, hst, hd_of_mem_Q hQ, zero_add, zero_add] at hk'
    have hmono := strictMono_rs hN hQ.2.1
    have h0k : 0 ≤ k := by
      by_contra h
      have := hmono.monotone (show k + 1 ≤ 0 by omega)
      rw [rs_zero] at this; omega
    have hkL : k < L := by
      by_contra h
      have := hmono.monotone (show (L : ℤ) ≤ k by omega)
      rw [hl] at hm; omega
    rw [length_append, length_singleton, Function.iterate_succ_apply, hk.DD_eq hN,
      DD_of_mem_Q hQ, Dz_lf hx]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0k
    exact hD n (by omega)

/-- The language of `X` is the set of smooth words. -/
theorem mem_Lg_Xs {w : List Bool} : w ∈ Lg Xs ↔ DB.Smooth w := by
  constructor
  · rintro ⟨x, hx, a, h⟩; rw [← h]; exact hx a _
  · intro hw
    obtain ⟨c, ts, A, B, h, -, -⟩ := tile_embedding w hw 0
    obtain ⟨y, hy, rfl⟩ := LZ.exists_smooth_letter c
    obtain ⟨x, hx, hW, -⟩ := tile_lift hy ts
    refine ⟨x, hx, (A.length : ℤ), ?_⟩
    rw [h, length_append, length_append, wd_add, wd_add] at hW
    have h1 := (append_inj hW (by simp)).1
    have h2 := (append_inj h1 (by simp)).2
    simpa using h2

/-! ### Proposition 9.1 -/

/-- Every smooth word lies in some tile of a `2` of every large depth. -/
theorem in_tile_two {w : List Bool} (hw : DB.Smooth w) :
    ∃ h₀, ∀ h ≥ h₀, ∃ ts : List Bool, ts.length = h ∧ w <:+: W true ts := by
  have key : ∀ k, ∃ l, W true (replicate k true) = true :: l := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl⟩
    | succ k ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨true :: E false l, by rw [replicate_succ', W, Wf_snoc, ← W, hl]; simp [E, val]⟩
  obtain ⟨c, ts, A, B, h, -, -⟩ := tile_embedding w hw 0
  -- the letter `c` sits in the tile `21…`
  obtain ⟨us, A', B', hu⟩ : ∃ us A' B', W true us = A' ++ [c] ++ B' := by
    cases c
    · exact ⟨[false, false], [], [true], by decide⟩
    · exact ⟨[], [], [], rfl⟩
  have hsub : ∀ (ts : List Bool) (A' v B' : List Bool), ∃ ss : List Bool, ss.length = ts.length ∧
      Wf v ts <:+: Wf (A' ++ v ++ B') ss := by
    intro ts
    induction ts with
    | nil => intro A' v B'; exact ⟨[], rfl, A', B', rfl⟩
    | cons t ts ih =>
      intro A' v B'
      obtain ⟨ss, h1, h2⟩ := ih (E (t ^^ A'.length.bodd) A') (E t v)
        (E (t ^^ v.length.bodd) B')
      refine ⟨(t ^^ A'.length.bodd) :: ss, by simp [h1], ?_⟩
      rw [Wf, Wf, E_append, E_append]
      convert h2 using 4
      · rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [length_append, Nat.bodd_add]
        cases t <;> cases A'.length.bodd <;> cases v.length.bodd <;> rfl
  have hpre : ∀ (us ts : List Bool), W true (us ++ ts) = Wf (W true us) ts := by
    intro us ts; simp only [W]
    generalize [true] = v
    induction us generalizing v with
    | nil => rfl
    | cons t us ih => exact ih _
  refine ⟨us.length + ts.length, fun h' hh => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨ss, hs1, hs2⟩ := hsub ts A' [c] B'
  rw [← hu, ← hpre] at hs2
  obtain ⟨l, hl⟩ := key k
  obtain ⟨ss', hs3, hs4⟩ := hsub (us ++ ss) [] [true] l
  refine ⟨replicate k true ++ ss', by simp [hs3, hs1]; omega, ?_⟩
  rw [hpre, hl]
  exact List.IsInfix.trans (List.IsInfix.trans ⟨A, B, h.symm⟩ hs2) hs4

/-- **Proposition 9.1.** `Δ` is topologically mixing on `X`. -/
theorem mixing {U V : Set (ℤ → Bool)} (hU : IsOpen U) (hUX : (U ∩ Xs).Nonempty)
    (hVX : (V ∩ Xs).Nonempty) : ∃ n₀, ∀ n ≥ n₀, ∃ x ∈ U ∩ Xs, DD^[n] x ∈ V := by
  obtain ⟨u, huU, huX⟩ := hUX
  obtain ⟨v, hvV, hvX⟩ := hVX
  obtain ⟨r, hr⟩ := exists_cylinder (hU.mem_nhds huU)
  obtain ⟨h₀, H⟩ := in_tile_two (huX (-r) (2 * r + 1))
  have hQ := lf_mem hvX true
  refine ⟨h₀ + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ts, hts, A, B, hw⟩ := H n (by omega)
  obtain ⟨x, hx, hW, hD⟩ := tile_lift hQ.1 ts
  rw [hQ.2.2, ← hw] at hW hD
  rw [length_append, length_append, length_wd] at hD
  have h1 : wd x A.length (2 * r + 1) = wd u (-r) (2 * r + 1) := by
    rw [length_append, length_append, wd_add, wd_add] at hW
    have h1 := (append_inj hW (by simp)).1
    have h2 := (append_inj h1 (by simp)).2
    simpa using h2
  refine ⟨zsh ((A.length + r : ℕ) : ℤ) x, ⟨hr ?_, zsh_mem_Xs hx _⟩, ?_⟩
  · have h2 := congrArg (List.take (2 * r)) h1
    rw [wd_take _ _ (by omega), wd_take _ _ (by omega)] at h2
    rw [Set.mem_ofPred_eq, wd_zsh, ← h2]; congr 1; push_cast; ring
  · rw [Function.iterate_succ_apply', ← hts, hD _ (by omega), DD_of_mem_Q hQ, Dz_lf hvX]
    exact hvV

/-- A closed `F ⊊ X` with `Δ^p F ⊆ F`, `p ≥ 1`, has empty interior in `X`. -/
theorem closed_deriv {F : Set (ℤ → Bool)} (_hF : IsClosed F) (hne : ∃ x ∈ Xs, x ∉ F) {p : ℕ}
    (hp : 0 < p) (hD : ∀ x ∈ F, DD^[p] x ∈ F) {U : Set (ℤ → Bool)} (hU : IsOpen U)
    (hUX : (U ∩ Xs).Nonempty) : ∃ x ∈ U ∩ Xs, x ∉ F := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hyF⟩ := hne
  obtain ⟨n₀, H⟩ := mixing (V := Fᶜ) hU hUX ⟨y, hyF, hy⟩
  obtain ⟨x, hx, hxF⟩ := H (p * n₀) (Nat.le_mul_of_pos_left _ hp)
  refine hxF ?_
  have : ∀ k, (DD^[p])^[k] x ∈ F := by
    intro k
    induction k with
    | zero => exact hcon x hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  rw [Function.iterate_mul]; exact this n₀

/-- A finite union of such sets has empty interior in `X`; in particular it is not `X`. -/
theorem closed_deriv_iUnion {ι : Type*} (s : Finset ι) (F : ι → Set (ℤ → Bool)) (p : ι → ℕ)
    (h : ∀ i ∈ s, IsClosed (F i) ∧ (∃ x ∈ Xs, x ∉ F i) ∧ 0 < p i ∧ ∀ x ∈ F i, DD^[p i] x ∈ F i)
    {U : Set (ℤ → Bool)} (hU : IsOpen U) (hUX : (U ∩ Xs).Nonempty) :
    ∃ x ∈ U ∩ Xs, ∀ i ∈ s, x ∉ F i := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => obtain ⟨x, hx⟩ := hUX; exact ⟨x, hx, by simp⟩
  | insert i s _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨x, hx, hxF⟩ := closed_deriv h1 h2 h3 h4 hU hUX
    obtain ⟨z, hz, hzF⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (hU.inter h1.isOpen_compl) ⟨x, ⟨hx.1, hxF⟩, hx.2⟩
    exact ⟨z, ⟨hz.1.1, hz.2⟩, Finset.forall_mem_insert _ _ _ |>.2 ⟨hz.1.2, hzF⟩⟩

/-! ### Theorem 8 -/

lemma isClosed_Xs : IsClosed Xs := by
  have : Xs = ⋂ a : ℤ, ⋂ n : ℕ, {x | DB.Smooth (wd x a n)} := by ext; simp [Xs]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun n => (isClosed_wd a n DB.Smooth).1

lemma Xs_inv (x : ℤ → Bool) : zsh 1 x ∈ Xs ↔ x ∈ Xs :=
  ⟨fun h => by simpa [zsh_zsh] using zsh_mem_Xs h (-1), fun h => zsh_mem_Xs h 1⟩

lemma nonempty_Xs : (Xs : Set (ℤ → Bool)).Nonempty :=
  let ⟨x, hx, _⟩ := LZ.exists_smooth_letter true; ⟨x, hx⟩

/-- The site `1` lies in the run of the origin or in the next one. -/
lemma shift_one (hx : NoTri x) : (zsh 1 x 0 = x 0 ∧ DD (zsh 1 x) = DD x) ∨
    (zsh 1 x 0 = !x 0 ∧ DD (zsh 1 x) = zsh 1 (DD x)) := by
  obtain ⟨k, hk⟩ := exists_inRun hx 1
  have h0 := inRun_zero hx
  have hm := strictMono_rs (noTri_hd hx) (isRS_hd hx)
  have h1 : 0 ≤ k := by
    by_contra h
    have := hm.monotone (show k + 1 ≤ 0 by omega)
    have := hk.2; have := h0.1; omega
  have h2 : k ≤ 1 := by
    by_contra h
    have h3 := hm (show (0 : ℤ) + 1 < k by omega)
    have := hk.1; have := h0.2; omega
  have hl := hk.letter hx
  have hD := hk.DD_eq hx
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · left; exact ⟨by simpa using hl, by rw [hD]; funext z; simp⟩
  · right; exact ⟨by simpa using hl, hD⟩

/-- If `X` is minimal it has no continuous lock: `f(Δx)·(±1 by x₀)` is invariant and is negated by
the complement. -/
theorem not_contLock_Xs (hX : MinSub Xs) : ¬ ContLock Xs := by
  rintro ⟨f, hf, h1, h2⟩
  let g : (ℤ → Bool) → ℤ := fun x => f (DD x) * (if x 0 then 1 else -1)
  have hg : ContinuousOn g Xs := by
    refine (hf.comp continuous_DD.continuousOn fun x hx => DD_mem_Xs hx).mul ?_
    exact ((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℤ) else -1)).comp
      (continuous_apply 0)).continuousOn
  have hg1 : ∀ x, g x = 1 ∨ g x = -1 := by
    intro x; rcases h1 (DD x) with h | h <;> cases hx : x 0 <;> simp [g, h, hx]
  have hS : ∀ x ∈ Xs, g (zsh 1 x) = g x := by
    intro x hx
    rcases shift_one (noTri_of_mem_Xs hx) with ⟨a, b⟩ | ⟨a, b⟩
    · simp only [g, a, b]
    · simp only [g, a, b, h2 _ (DD_mem_Xs hx)]; cases x 0 <;> simp
  have hC : ∀ x, g (cpl x) = -g x := by
    intro x
    have : cpl x 0 = !x 0 := rfl
    simp only [g, DD_cpl, this]; cases x 0 <;> simp
  have hcpl : ∀ x ∈ Xs, cpl x ∈ Xs := fun x hx => cpl_mem_Xs_iff.2 hx
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ Xs, g x = 1 := by
    obtain ⟨x, hx⟩ := nonempty_Xs
    rcases hg1 x with h | h
    · exact ⟨x, hx, h⟩
    · exact ⟨cpl x, hcpl x hx, by rw [hC, h]; rfl⟩
  have := hX.min (Xs ∩ g ⁻¹' {1}) inter_subset_left ⟨x, hx, hx1⟩
    (hg.preimage_isClosed_of_isClosed isClosed_Xs isClosed_singleton) fun z => by
      simp only [Set.mem_inter_iff, Xs_inv]
      exact and_congr_right fun hz => by simp [hS z hz]
  have h3 : cpl x ∈ Xs ∩ g ⁻¹' {1} := by rw [this]; exact hcpl x hx
  have h4 : g (cpl x) = 1 := h3.2
  rw [hC, hx1] at h4; omega

/-- If `x` omits `u`, all occurrences of `D(u)` in `Δx` have positions of one parity. -/
lemma parity_pin {u : List Bool} (hu : DB.Smooth u) (hne : u ≠ []) : ∃ γ : Bool, ∀ x ∈ Xs,
    IsRS x 0 → (∀ a, wd x a u.length ≠ u) → ∀ a : ℤ, wd (Dz x) a (DB.Dw u).length = DB.Dw u →
      (x 0 ^^ a.bodd) = γ := by
  obtain ⟨-, γ, hγ⟩ := Kol.Dek.smooth_infix_E hu hne
  refine ⟨γ, fun x hx h0 ho a ha => ?_⟩
  by_contra hcon
  have hN := noTri_of_mem_Xs hx
  set x' := zsh (rs x (a - 1)) x with hx'
  have h0' : IsRS x' 0 := isRS_zsh.2 (by simpa using isRS_rs hN h0 (a - 1))
  have hD : Dz x' = zsh (a - 1) (Dz x) := Dz_shift hN h0 _
  have hc : x' 0 = γ := by
    have h1 : x' 0 = x (rs x (a - 1)) := by simp [hx']
    rw [h1, letter_rsZ hN h0]
    have : (a - 1).bodd = !a.bodd := by
      rw [sub_eq_add_neg, Int.bodd_add]; simp
    rw [this]
    revert hcon; cases x 0 <;> cases a.bodd <;> cases γ <;> simp
  have hw := wd_rs (hN.zsh (rs x (a - 1))) h0' (1 + (DB.Dw u).length + 1)
  rw [← hx', hD, hc, wd_add, wd_add, wd_one, wd_one, wd_zsh, wd_zsh] at hw
  have e : wd (Dz x) (0 + ((1 : ℕ) : ℤ) + (a - 1)) (DB.Dw u).length = DB.Dw u := by
    rw [← ha]; simp only [length_wd]; congr 1; push_cast; ring
  rw [e] at hw
  obtain ⟨A, B, hAB⟩ := hγ (zsh (a - 1) (Dz x) 0)
    (zsh (a - 1) (Dz x) (0 + ((1 + (DB.Dw u).length : ℕ) : ℤ)))
  rw [show [zsh (a - 1) (Dz x) 0] ++ DB.Dw u ++ [zsh (a - 1) (Dz x)
    (0 + ((1 + (DB.Dw u).length : ℕ) : ℤ))] = zsh (a - 1) (Dz x) 0 :: DB.Dw u ++ [zsh (a - 1) (Dz x)
    (0 + ((1 + (DB.Dw u).length : ℕ) : ℤ))] from rfl, ← hAB] at hw
  have hl := congrArg List.length hw
  rw [length_wd, length_append, length_append] at hl
  rw [hl, wd_add, wd_add] at hw
  have h1 := (append_inj hw (by simp)).1
  have h2 := (append_inj h1 (by simp)).2
  exact ho _ h2

/-- **Theorem 8.** `X` is minimal iff no minimal subshift of `X` carries a continuous `±1`-valued
`f` with `f ∘ S = −f`. -/
theorem theorem8 : MinSub Xs ↔ ∀ Z ⊆ Xs, MinSub Z → ¬ ContLock Z := by
  constructor
  · intro hX Z hZ hm
    rw [hX.min Z hZ hm.ne hm.closed hm.inv]; exact not_contLock_Xs hX
  · intro H
    by_contra hX
    -- some smooth word is avoided by a point of `X`
    let P : ℕ → Prop := fun n => ∃ w : List Bool, w.length = n ∧ DB.Smooth w ∧
      ∃ x ∈ Xs, ∀ a, wd x a w.length ≠ w
    have hP : ∃ n, P n := by
      obtain ⟨C, hC, hne, hcl, hi, hCX⟩ : ∃ C ⊆ Xs, C.Nonempty ∧ IsClosed C ∧
          (∀ x, zsh 1 x ∈ C ↔ x ∈ C) ∧ C ≠ Xs := by
        by_contra h
        push Not at h
        exact hX ⟨nonempty_Xs, isClosed_Xs, Xs_inv, h⟩
      obtain ⟨y, hy, hyC⟩ := exists_of_ssubset (hC.ssubset_of_ne hCX)
      obtain ⟨r, hr⟩ := exists_cylinder (hcl.isOpen_compl.mem_nhds hyC)
      obtain ⟨x, hx⟩ := hne
      refine ⟨_, wd y (-r) (2 * r), rfl, hy _ _, x, hC hx, fun a ha => ?_⟩
      rw [length_wd] at ha
      refine hr (show zsh (a + r) x ∈ _ from ?_) ((inv_all hi _ _).2 hx)
      rw [Set.mem_ofPred_eq, wd_zsh, ← ha]; congr 1; ring
    classical
    obtain ⟨u, hul, hu, x, hx, hxu⟩ := Nat.find_spec hP
    have hmin : ∀ v : List Bool, v.length < u.length → DB.Smooth v →
        ∀ x ∈ Xs, ∃ a, wd x a v.length = v := by
      intro v hv hs x hx
      by_contra h
      push Not at h
      exact Nat.find_min hP (hul ▸ hv) ⟨v, rfl, hs, x, hx, h⟩
    have hne : u ≠ [] := by rintro rfl; exact hxu 0 (by simp)
    obtain ⟨hlt, -⟩ := Kol.Dek.smooth_infix_E hu hne
    obtain ⟨A, hAO, hA⟩ := exists_minSub (Y := Xs ∩ ⋂ a : ℤ, {z | wd z a u.length ≠ u})
      ⟨x, hx, by simpa using hxu⟩
      (isClosed_Xs.inter (isClosed_iInter fun a => (isClosed_wd a u.length (· ≠ u)).1)) fun z => by
        simp only [Set.mem_inter_iff, Xs_inv, Set.mem_iInter, Set.mem_ofPred_eq, wd_zsh]
        exact and_congr_right fun _ => ⟨fun h a => by simpa using h (a - 1), fun h a => h _⟩
    have hAX : ∀ z ∈ A, z ∈ Xs := fun z hz => (hAO hz).1
    have hZ := hA.deriv fun z hz => noTri_of_mem_Xs (hAX z hz)
    have hZX : DA A ⊆ Xs := by
      rintro _ ⟨z, ⟨hz, hB⟩, rfl⟩; exact Dz_mem_Xs (hAX z hz) (mem_Bs_iff.1 hB)
    refine H _ hZX hZ (hZ.contLock (w := DB.Dw u) ⟨?_, ?_⟩)
    · obtain ⟨z, hz⟩ := hZ.ne
      obtain ⟨a, ha⟩ := hmin _ hlt (Kol.Dek.smooth_Dw hu) z (hZX hz)
      exact ⟨z, hz, a, ha⟩
    · obtain ⟨γ, hγ⟩ := parity_pin hu hne
      rintro _ ⟨z, ⟨hz, hB⟩, rfl⟩ a b ha hb
      have ho : ∀ a, wd z a u.length ≠ u := by simpa using (hAO hz).2
      have h1 := hγ z (hAX z hz) (mem_Bs_iff.1 hB) ho a ha
      have h2 := hγ z (hAX z hz) (mem_Bs_iff.1 hB) ho b hb
      have h3 : (b - a).bodd = false := by
        rw [sub_eq_add_neg, Int.bodd_add, Int.bodd_neg]; rw [← h2] at h1
        revert h1; cases z 0 <;> cases a.bodd <;> cases b.bodd <;> simp
      have h4 := Int.bodd_add_div2 (b - a)
      rw [h3] at h4
      exact ⟨(b - a).div2, by simp at h4; omega⟩

end DZ
end Kol

