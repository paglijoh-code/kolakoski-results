import KolakoskiCore.DZRay

/-!
# dekking-zero-one §10.3 and §10.5: the centred Kolakoski point and palindromes
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-! ### Uniform convergence to `z_K` -/

lemma rs_Kz_nat (j : ℕ) : rs Kz j = P j := (rs_Dz_nat j).1

lemma le_P_two {m : ℕ} (hm : 2 ≤ m) : m + 1 ≤ P m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [P_succ]; have := val_pos (k m); omega

/-- Agreement of an expansion with `Kz` grows. -/
lemma lf_agree {y : ℤ → Bool} (hy : y ∈ Xs) {M : ℕ} (hM : 1 ≤ M)
    (h : ∀ k : ℤ, -M ≤ k → k ≤ M → y k = Kz k) :
    ∀ k : ℤ, -(M + 1 : ℕ) ≤ k → k ≤ (M + 1 : ℕ) → lf false y k = Kz k := by
  intro k h1 h2
  obtain ⟨hX, h0, hc⟩ := lf_mem hy false
  have hN := noTri_of_mem_Xs hX
  have hr : ∀ i : ℤ, -M ≤ i → i ≤ M + 1 → rs (lf false y) i = rs Kz i := fun i h1 h2 =>
    TZ.rs_congr hN h0 noTri_Kz isRS_Kz (a := -M) (b := M + 1)
      (fun k h1 h2 => by rw [Dz_lf hy, Dz_Kz]; exact h k h1 (by omega)) (by omega)
      (by omega) h1 h2
  obtain ⟨q, hq1, hq2⟩ := exists_idx (rs_lt_succ hN h0) k
  have hm := (strictMono_rs hN h0).monotone
  have a1 : (M + 2 : ℤ) ≤ rs (lf false y) (M + 1) := by
    rw [hr _ (by omega) le_rfl, show (M : ℤ) + 1 = ((M + 1 : ℕ) : ℤ) by push_cast; rfl, rs_Kz_nat]
    exact_mod_cast le_P_two (show 2 ≤ M + 1 by omega)
  have a2 : rs (lf false y) (-M) ≤ -(M + 1) := by
    rw [hr _ le_rfl (by omega), rs_Kz_neg]
    have := le_P_two (show 2 ≤ M + 1 by omega)
    omega
  have b1 : q ≤ M := by
    by_contra hc
    have := hm (show (M : ℤ) + 1 ≤ q by omega); push_cast at h2; omega
  have b2 : -(M : ℤ) ≤ q := by
    by_contra hc
    have := hm (show q + 1 ≤ -(M : ℤ) by omega); push_cast at h1; omega
  have hKz : InRun Kz k q := by
    rw [InRun, st_Kz, hd_Kz, ← hr _ b2 (by omega), ← hr _ (by omega) (by omega)]
    simpa using ⟨hq1, hq2⟩
  have hl : InRun (lf false y) k q := by
    rw [InRun, st_of_isRS h0, hd_of_isRS h0]; simpa using ⟨hq1, hq2⟩
  rw [hl.letter hN, hKz.letter noTri_Kz, hc]; rfl

lemma lf_iter_mem {y : ℤ → Bool} (hy : y ∈ Xs) (c : Bool) (n : ℕ) : (lf c)^[n] y ∈ Xs := by
  induction n with
  | zero => exact hy
  | succ n ih => rw [Function.iterate_succ_apply']; exact (lf_mem ih c).1

/-- **Lemma 10.3(a).** `E₀ⁿ y` agrees with `z_K` on `[-(n-1), n-1]`, for every `y ∈ X`. -/
theorem lf_iter_agree {y : ℤ → Bool} (hy : y ∈ Xs) : ∀ {n : ℕ}, 2 ≤ n →
    ∀ k : ℤ, -(n - 1 : ℕ) ≤ k → k ≤ (n - 1 : ℕ) → (lf false)^[n] y k = Kz k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨hX, h0, hc⟩ := lf_mem hy false
    obtain ⟨hX', h0', hc'⟩ := lf_mem hX false
    have hN := noTri_of_mem_Xs hX'
    change ∀ k : ℤ, _ → _ → lf false (lf false y) k = Kz k
    set u := lf false (lf false y) with hu
    have h1 : u 1 = true := by
      have h2 := letter_rs_succ hN h0' 0
      have h3 := rs_succ_eq hN h0' 0
      rw [Dz_lf hX, hc] at h3
      rw [h3, rs_zero, hc'] at h2
      simpa [val] using h2
    have h2 : u (-1) = true := by
      have := h0'
      rw [IsRS, hc', zero_sub] at this; simpa using this
    intro k k1 k2
    norm_num at k1 k2
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · rw [h2]; decide
    · rw [hc']; decide
    · rw [h1]; decide
  | succ n hn ih =>
    intro k h1 h2
    rw [Function.iterate_succ_apply']
    refine lf_agree (lf_iter_mem hy _ n) (M := n - 1) (by omega) ih k ?_ ?_ <;> omega

lemma lf_Kz : lf false Kz = Kz := by
  have : Kz ∈ Q false := ⟨Kz_mem_Xs, isRS_Kz, by decide⟩
  conv_lhs => rw [← Dz_Kz]
  exact lf_Dz this

/-- `z_K` as a point of `X`. -/
def zK : BX.Z := ⟨Kz, Kz_mem_Xs⟩

/-- `A_K`, the orbit closure of `z_K`. -/
def AK : Sh BX := Ob zK

lemma Kz_symm (k : ℤ) : Kz (-k) = Kz k := by simp [Kz]

/-- `T A_K = A_K`. -/
lemma T_AK : T AK = AK := by
  rw [AK, ← Ob_DZ1]; congr 1; exact Subtype.ext DD_Kz

lemma Kz_mem_AK : Kz ∈ AK.1 := self_mem_Ob zK

lemma AK_sub {Y : Sh BX} (h : Kz ∈ Y.1) : AK.1 ⊆ Y.1 := Ob_sub (x := zK) h

/-- A complement-invariant `T`-fixed subshift is `X`. -/
lemma eq_Xs_of_sym_fixed {Y : Sh BX} (hs : Sym Y.1) (hT : T Y = Y) : Y.1 = Xs := by
  refine eq_Xs_of_tiles fun n => ⟨n, le_rfl, fun c s hl => ?_⟩
  clear hl
  have h1 : ∀ c, [c] ∈ Lg Y.1 := by
    obtain ⟨x, hx⟩ := Y.2.ne
    intro c
    have : ∃ x ∈ Y.1, x 0 = c := by
      by_cases h : x 0 = c
      · exact ⟨x, hx, h⟩
      · refine ⟨cpl x, hs x hx, ?_⟩
        change (!x 0) = c
        revert h; cases x 0 <;> cases c <;> simp
    obtain ⟨x, hx, hc⟩ := this
    exact ⟨x, hx, 0, by simp [wd, hc]⟩
  induction s using List.reverseRecOn with
  | nil => exact h1 c
  | append_singleton s b ih =>
    rw [← hT] at ih
    obtain ⟨t, ht⟩ := E_mem_of_T ih
    rw [show W c (s ++ [b]) = E b (W c s) from Wf_snoc _ _ _]
    by_cases hb : t = b
    · exact hb ▸ ht
    · have := sym_iff.1 hs _ ht
      rw [cw, ← E_not_map] at this
      rwa [show (!t) = b by revert hb; cases t <;> cases b <;> simp] at this

/-- **Lemma 10.3(c).** If `C z_K ∈ A_K`, then `A_K = X`. -/
theorem AK_eq_Xs (h : cpl Kz ∈ AK.1) : AK.1 = Xs := by
  refine eq_Xs_of_sym_fixed (fun x hx => ?_) T_AK
  intro a n
  obtain ⟨b, hb⟩ := hx a n
  obtain ⟨d, hd⟩ := h b n
  refine ⟨d, hd.trans ?_⟩
  rw [wd_cpl, wd_cpl]; exact congrArg _ hb

lemma AK_of_sym (h : Sym AK.1) : AK.1 = Xs := eq_Xs_of_sym_fixed h T_AK

/-- **Lemma 10.3(b).** If the ray of a transition begins with `1^d 2`, then `d` rows later the row
agrees with `C z_K` on `[-(d-1), d-1]`. -/
theorem Tr.agree {z : ℕ → ℤ → Bool} {r : R} (h : Tr z r) {d : ℕ} (hd : 2 ≤ d) (hb : Beg d r) :
    ∀ k : ℤ, -(d - 1 : ℕ) ≤ k → k ≤ (d - 1 : ℕ) → z d k = cpl Kz k := by
  have hz : ∀ j < d, z j = (lf false)^[j] (z 0) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ← ih (by omega), ← h.der j]
      exact (lf_Dz (hb.1 _ hj ▸ h.mem (j + 1))).symm
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hX := (h.mem 0).1
  have h1 : z (e + 1) = cpl ((lf false)^[e + 1] (z 0)) := by
    rw [Function.iterate_succ_apply', lf_not (lf_iter_mem hX _ _), ← hz e (by omega), ← h.der e]
    have h2 := h.mem (e + 1)
    rw [hb.2] at h2
    exact (lf_Dz h2).symm
  intro k h2 h3
  rw [h1, cpl, cpl, lf_iter_agree hX hd k h2 h3]

/-- Points of a closed set agreeing with `x` on all windows. -/
lemma mem_of_agree {Y : Sh B} {x : ℤ → Bool}
    (h : ∀ n : ℕ, ∃ y ∈ Y.1, ∃ a : ℤ, ∀ k : ℤ, -n ≤ k → k ≤ n → y (k + a) = x k) : x ∈ Y.1 := by
  refine mem_of_words Y.2.closed Y.2.inv fun n => ?_
  obtain ⟨y, hy, a, ha⟩ := h n
  have : wd x (-n) (2 * n) = wd (zsh a y) (-n) (2 * n) :=
    wd_ext fun k h1 h2 => (ha k h1 (by push_cast at h2; omega)).symm
  rw [this]
  exact wd_mem_Lg ((inv_all Y.2.inv a y).2 hy) _ _

/-! ### Reflection -/

/-- Reflection in the cut `0`. -/
def rf (x : ℤ → Bool) : ℤ → Bool := fun k => x (-1 - k)

@[simp] lemma rf_rf (x : ℤ → Bool) : rf (rf x) = x := by
  funext k; simp only [rf]; congr 1; ring

lemma noTri_rf {x : ℤ → Bool} (h : NoTri x) : NoTri (rf x) := by
  rintro z ⟨h1, h2⟩
  refine h (-1 - (z + 2)) ⟨?_, ?_⟩
  · rw [show -1 - (z + 2) + 1 = -1 - (z + 1) by ring]; exact h2.symm
  · rw [show -1 - (z + 2) + 1 = -1 - (z + 1) by ring, show -1 - (z + 2) + 2 = -1 - z by ring]
    exact h1.symm

lemma isRS_rf {x : ℤ → Bool} : IsRS (rf x) 0 ↔ IsRS x 0 := by
  simp only [IsRS, rf]; norm_num; exact ne_comm

lemma rf_aux {x : ℤ → Bool} (hN : NoTri x) (h0 : IsRS x 0) (k : ℕ) :
    rs (rf x) k = -rs x (-k) ∧ Dz (rf x) k = Dz x (-1 - k) := by
  have hN' := noTri_rf hN
  have h0' := isRS_rf.2 h0
  have step : ∀ k : ℕ, rs (rf x) k = -rs x (-k) → Dz (rf x) k = Dz x (-1 - k) := by
    intro k hk
    have h1 := rs_succ_eq hN h0 (-1 - k)
    have h2 := isRS_rs hN h0 (-1 - k)
    rw [show (-1 - (k : ℤ)) + 1 = -k by ring] at h1
    have e : Dz x (-1 - k) = decide (x (rs x (-1 - k)) = x (rs x (-1 - k) + 1)) := rfl
    have g : Dz (rf x) k = decide (x (-1 - rs (rf x) k) = x (-1 - (rs (rf x) k + 1))) := rfl
    rw [g, hk]
    cases hd : Dz x (-1 - k)
    · rw [hd] at h1
      simp only [val, Bool.false_eq_true, ite_false, Nat.cast_one] at h1
      rw [show -1 - -rs x (-k) = rs x (-1 - k) by omega,
        show -1 - (-rs x (-k) + 1) = rs x (-1 - k) - 1 by omega]
      exact decide_eq_false h2.symm
    · rw [hd] at h1 e
      simp only [val, ite_true, Nat.cast_ofNat] at h1
      rw [show -1 - -rs x (-k) = rs x (-1 - k) + 1 by omega,
        show -1 - (-rs x (-k) + 1) = rs x (-1 - k) by omega]
      exact decide_eq_true (of_decide_eq_true e.symm).symm
  suffices h : rs (rf x) k = -rs x (-k) from ⟨h, step k h⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := rs_succ_eq hN h0 (-1 - k)
    rw [show (-1 - (k : ℤ)) + 1 = -k by ring] at h1
    push_cast
    rw [rs_succ_eq hN' h0', ih, step k ih, show -((k : ℤ) + 1) = -1 - k by ring, h1]; ring

/-- `Δ` commutes with reflection. -/
theorem Dz_rf {x : ℤ → Bool} (hN : NoTri x) (h0 : IsRS x 0) : Dz (rf x) = rf (Dz x) := by
  funext k
  change _ = Dz x (-1 - k)
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact (rf_aux hN h0 n).2
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - k by omega)
    have := (rf_aux (noTri_rf hN) (isRS_rf.2 h0) n).2
    rw [rf_rf] at this
    rw [hn, this]; congr 1; omega

lemma rf_mem_Xs {x : ℤ → Bool} (hx : x ∈ Xs) : rf x ∈ Xs := by
  have key : ∀ i, ∃ y ∈ Xs, ∃ a : ℤ, DD^[i] (rf x) = zsh a (rf y) := by
    intro i
    induction i with
    | zero => exact ⟨x, hx, 0, (zsh_zero _).symm⟩
    | succ i ih =>
      obtain ⟨y, hy, a, h⟩ := ih
      have hN := noTri_of_mem_Xs hy
      have hh := zsh_mem_Xs hy (st y)
      have h0 : IsRS (hd y) 0 := isRS_hd hN
      have hN' : NoTri (hd y) := noTri_of_mem_Xs hh
      have e : rf y = zsh (st y) (rf (hd y)) := by
        funext k; simp only [rf, hd, zsh_apply]; congr 1; ring
      have hR := noTri_rf hN'
      rw [Function.iterate_succ_apply', h, e, zsh_zsh]
      obtain ⟨k, hk⟩ := exists_inRun hR (a + st y)
      rw [hk.DD_eq hR, DD_of_isRS (isRS_rf.2 h0), Dz_rf hN' h0]
      exact ⟨Dz (hd y), Dz_mem_Xs hh h0, k, rfl⟩
  refine mem_Xs_of_iterates fun i => ?_
  obtain ⟨y, hy, a, h⟩ := key i
  rw [h]; exact (noTri_rf (noTri_of_mem_Xs hy)).zsh _

lemma rf_mem_Q {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) : rf x ∈ Q (!c) := by
  refine ⟨rf_mem_Xs hx.1, isRS_rf.2 hx.2.1, ?_⟩
  have := hx.2.1
  rw [IsRS, hx.2.2, zero_sub] at this
  change x (-1 - 0) = !c
  rw [sub_zero]; revert this; cases x (-1) <;> cases c <;> simp

lemma lf_rf {y : ℤ → Bool} (hy : y ∈ Xs) (c : Bool) : lf (!c) (rf y) = rf (lf c y) := by
  have h := lf_mem hy c
  have := lf_Dz (rf_mem_Q h)
  rwa [Dz_rf (noTri_of_mem_Xs h.1) h.2.1, Dz_lf hy] at this

/-! ### Symmetric points -/

/-- A point symmetric about the site `0` comes from `z_K`. -/
theorem sym_site {x : ℤ → Bool} (hx : x ∈ Xs) (h : ∀ j, x (-j) = x j) : DD x = Kz := by
  have step : ∀ y ∈ Xs, (∀ j, y (-j) = y j) → y ∈ Q (y 0) ∧ Dz y 0 = false ∧
      ∀ j, Dz y (-j) = Dz y j := by
    intro y hy hs
    have hN := noTri_of_mem_Xs hy
    have h1 : y (-1) ≠ y 0 := fun h' => hN (-1) ⟨h', by
      have := hs 1; rw [show (-1 : ℤ) + 1 = 0 by ring, show (-1 : ℤ) + 2 = 1 by ring, ← h', this]⟩
    have h0 : IsRS y 0 := by simpa [IsRS] using h1
    have h2 : Dz y 0 = false := by
      rw [Dz, rs_zero, zero_add]; exact decide_eq_false fun h' => h1 (by rw [hs 1, h'])
    have e1 : rs y 1 = 1 := by
      have := rs_succ_eq hN h0 0; rw [h2] at this; simpa [val] using this
    have e2 : rf y = zsh (rs y 1) y := by
      funext k; rw [e1, zsh_apply, rf, ← hs]; congr 1; ring
    have e3 : rf (Dz y) = zsh 1 (Dz y) := by rw [← Dz_rf hN h0, e2, Dz_shift hN h0]
    refine ⟨⟨hy, h0, rfl⟩, h2, fun j => ?_⟩
    have := congrFun e3 (j - 1)
    simp only [rf, zsh_apply] at this
    rw [show -1 - (j - 1) = -j by ring, sub_add_cancel] at this; exact this
  have iter : ∀ n, ∀ y ∈ Xs, (∀ j, y (-j) = y j) → ∃ u ∈ Xs, Dz y = (lf false)^[n] u := by
    intro n
    induction n with
    | zero => intro y hy hs; exact ⟨Dz y, Dz_mem_Xs hy (step y hy hs).1.2.1, rfl⟩
    | succ n ih =>
      intro y hy hs
      obtain ⟨h1, h2, h3⟩ := step y hy hs
      have hD := Dz_mem_Xs hy h1.2.1
      obtain ⟨u, hu, e⟩ := ih _ hD h3
      refine ⟨u, hu, ?_⟩
      rw [Function.iterate_succ_apply', ← e]
      exact (lf_Dz (h2 ▸ (step _ hD h3).1)).symm
  rw [DD_of_isRS (step x hx h).1.2.1]
  funext k
  obtain ⟨u, hu, e⟩ := iter (k.natAbs + 2) x hx h
  rw [e]
  exact lf_iter_agree hu (by omega) k (by omega) (by omega)

/-- A point symmetric about the cut `0`. -/
theorem sym_cut {x : ℤ → Bool} (hx : x ∈ Xs) (h : rf x = x) : DD (DD x) = Kz := by
  have hN := noTri_of_mem_Xs hx
  have h1 : x (-1) = x 0 := by have := congrFun h 0; simpa [rf] using this
  have hst : st x = -1 := by rw [st, ite_eq_left h1]
  set y := hd x with hy
  have hyX : y ∈ Xs := zsh_mem_Xs hx _
  have hNy := noTri_of_mem_Xs hyX
  have h0 : IsRS y 0 := isRS_hd hN
  have hyx : ∀ k, y k = x (k - 1) := fun k => by rw [hy, hd, hst, zsh_apply]; rfl
  have h2 : Dz y 0 = true := by
    rw [Dz, rs_zero, zero_add, hyx, hyx]; exact decide_eq_true (by simpa using h1)
  have e1 : rs y 1 = 2 := by
    have := rs_succ_eq hNy h0 0; rw [h2] at this; simpa [val] using this
  have e2 : rf y = zsh (rs y 1) y := by
    funext k
    have := congrFun h (k + 1)
    simp only [rf] at this
    rw [e1, zsh_apply, rf, hyx, hyx, show -1 - k - 1 = -1 - (k + 1) by ring, this]
    congr 1; ring
  have e3 : rf (Dz y) = zsh 1 (Dz y) := by rw [← Dz_rf hNy h0, e2, Dz_shift hNy h0]
  refine sym_site (DD_mem_Xs hx) fun j => ?_
  have := congrFun e3 (j - 1)
  simp only [rf, zsh_apply] at this
  rw [show -1 - (j - 1) = -j by ring, sub_add_cancel] at this; exact this

/-- A point antisymmetric about the cut `0`. -/
theorem asym_cut {x : ℤ → Bool} (hx : x ∈ Xs) (h : rf x = cpl x) : DD (DD (DD x)) = Kz := by
  have hN := noTri_of_mem_Xs hx
  have h1 : IsRS x 0 := by
    have := congrFun h 0
    simp only [rf, cpl, sub_zero] at this
    rw [IsRS, zero_sub, this]; cases x 0 <;> simp
  refine sym_cut (DD_mem_Xs hx) ?_
  rw [DD_of_isRS h1, ← Dz_rf hN h1, h, Dz_cpl]

/-! ### Long palindromes -/

/-- Arbitrarily long palindromes. -/
def Pal (Z : Set (ℤ → Bool)) : Prop := ∀ n : ℕ, ∃ w ∈ Lg Z, n ≤ w.length ∧ w.reverse = w

/-- Arbitrarily long words equal to the complement of their reversal. -/
def APal (Z : Set (ℤ → Bool)) : Prop := ∀ n : ℕ, ∃ w ∈ Lg Z, n ≤ w.length ∧ cw w.reverse = w

lemma exists_sym_window {Z : Sh B} (s : Bool) (h : ∀ n : ℕ, ∃ w ∈ Lg Z.1, n ≤ w.length ∧
    w.reverse.map (· ^^ s) = w) (m : ℕ) : ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      ∃ x ∈ Z.1, ∀ j : ℤ, 0 ≤ j → j ≤ m → x (-e - j) = (x j ^^ s) := by
  obtain ⟨w, ⟨y, hy, a, hw⟩, hl, hr⟩ := h (2 * m + 2)
  have key : ∀ i j : ℕ, i + j + 1 = w.length → y (a + i) = (y (a + j) ^^ s) := by
    intro i j hij
    have := congrArg (fun v : List Bool => v[i]?) hr
    simp only [List.getElem?_map] at this
    rw [List.getElem?_reverse (by omega), show w.length - 1 - i = j by omega, ← hw,
      getElem?_wd _ _ (by omega), getElem?_wd _ _ (by omega)] at this
    simpa using this.symm
  have hZ : ∀ b, zsh b y ∈ Z.1 := fun b => (inv_all Z.2.inv b y).2 hy
  obtain ⟨t, ht⟩ | ⟨t, ht⟩ := Nat.even_or_odd' w.length |>.elim fun t ht =>
    ht.elim (fun h => Or.inl ⟨t, h⟩) fun h => (Or.inr ⟨t, h⟩ : (∃ t, w.length = 2 * t) ∨
      ∃ t, w.length = 2 * t + 1)
  · refine ⟨1, .inr rfl, _, hZ (a + t), fun j h0 h1 => ?_⟩
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := key (t - 1 - j) (t + j) (by omega)
    simp only [zsh_apply]
    rw [show -1 - (j : ℤ) + (a + t) = a + (t - 1 - j : ℕ) by omega, this]
    congr 2; push_cast; ring
  · refine ⟨0, .inl rfl, _, hZ (a + t), fun j h0 h1 => ?_⟩
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := key (t - j) (t + j) (by omega)
    simp only [zsh_apply]
    rw [show -0 - (j : ℤ) + (a + t) = a + (t - j : ℕ) by omega, this]
    congr 2; push_cast; ring

lemma exists_sym_point {Z : Sh B} (s : Bool) (h : ∀ n : ℕ, ∃ w ∈ Lg Z.1, n ≤ w.length ∧
    w.reverse.map (· ^^ s) = w) : ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      ∃ x ∈ Z.1, ∀ j : ℤ, x (-e - j) = (x j ^^ s) := by
  let F : ℤ → ℕ → Set (ℤ → Bool) := fun e m =>
    {x | x ∈ Z.1 ∧ ∀ j : ℤ, 0 ≤ j → j ≤ m → x (-e - j) = (x j ^^ s)}
  have hmono : ∀ e m n, m ≤ n → F e n ⊆ F e m := fun e m n hmn x hx =>
    ⟨hx.1, fun j h0 h1 => hx.2 j h0 (by omega)⟩
  obtain ⟨e, he, hne⟩ : ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ ∀ m, (F e m).Nonempty := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m, hm⟩ := hcon 0 (.inl rfl)
    obtain ⟨n, hn⟩ := hcon 1 (.inr rfl)
    obtain ⟨e, he, x, hx, h1⟩ := exists_sym_window s h (max m n)
    rcases he with rfl | rfl
    · exact (hm ▸ hmono _ _ _ (le_max_left m n) ⟨hx, h1⟩ : x ∈ (∅ : Set _))
    · exact (hn ▸ hmono _ _ _ (le_max_right m n) ⟨hx, h1⟩ : x ∈ (∅ : Set _))
  have hc : ∀ m, IsClosed (F e m) := fun m => by
    have : F e m = Z.1 ∩ ⋂ j : ℤ, ⋂ _ : 0 ≤ j, ⋂ _ : j ≤ m, {x | x (-e - j) = (x j ^^ s)} := by
      ext x; simp [F]
    rw [this]
    refine Z.2.closed.inter (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply _) ?_)
    exact (continuous_of_discreteTopology (f := fun b : Bool => b ^^ s)).comp (continuous_apply j)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (F e)
    (fun m => hmono e m (m + 1) (by omega)) hne (hc 0).isCompact hc
  rw [Set.mem_iInter] at hx
  have h0 : ∀ j : ℤ, 0 ≤ j → x (-e - j) = (x j ^^ s) := fun j hj =>
    (hx j.toNat).2 j hj (by omega)
  refine ⟨e, he, x, (hx 0).1, fun j => ?_⟩
  rcases le_or_gt 0 j with hj | hj
  · exact h0 j hj
  · have := h0 (-e - j) (by omega)
    rw [show -e - (-e - j) = j by ring] at this
    rw [this]; cases x (-e - j) <;> cases s <;> rfl

/-- Long words of one of the two kinds put `z_K` in `T³ Z`. -/
theorem Kz_mem_T3 {Z : Sh BX} (h : Pal Z.1 ∨ APal Z.1) : Kz ∈ (T^[3] Z).1 := by
  have key : ∃ x ∈ Z.1, DD^[3] x = Kz := by
    rcases h with h | h
    · obtain ⟨e, he, x, hx, h1⟩ := exists_sym_point false (Z := Z) fun n => by
        simpa using h n
      have hX := Z.2.sub hx
      refine ⟨x, hx, ?_⟩
      rcases he with rfl | rfl
      · have := sym_site hX fun j => by simpa using h1 j
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id, this, DD_Kz]
      · have := sym_cut hX (funext fun j => by
          change x (-1 - j) = x j; simpa using h1 j)
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id, this, DD_Kz]
    · obtain ⟨e, he, x, hx, h1⟩ := exists_sym_point true (Z := Z) fun n => by
        simpa [cw] using h n
      have hX := Z.2.sub hx
      refine ⟨x, hx, ?_⟩
      rcases he with rfl | rfl
      · exact absurd (h1 0) (by simp)
      · exact asym_cut hX (funext fun j => by
          change x (-1 - j) = !x j; simpa using h1 j)
  obtain ⟨x, hx, e⟩ := key
  exact e ▸ DD_iter_mem hx 3

lemma MinSub_eq {Y Y' : Sh B} (hm : MinSub Y.1) (h : Y'.1 ⊆ Y.1) : Y' = Y :=
  Subtype.ext (hm.min _ h Y'.2.ne Y'.2.closed Y'.2.inv)

/-- **Theorem 10.** -/
theorem theorem10 {Z : Sh BX} (hm : MinSub Z.1) (h : Pal Z.1 ∨ APal Z.1) : T^[3] Z = AK :=
  (MinSub_eq (minSub_iter hm 3) (AK_sub (Kz_mem_T3 h))).symm

lemma iter_AK (n : ℕ) : T^[n] AK = AK := Function.iterate_fixed T_AK n

/-- **Theorem 10(a), first part.** -/
theorem theorem10a {Z : Sh BX} (hm : MinSub Z.1) (h : Pal Z.1 ∨ APal Z.1) {p : ℕ} (hp : 1 ≤ p)
    (hZ : T^[p] Z = Z) : Z = AK := by
  have h1 : T^[p * 3] Z = Z := by rw [Function.iterate_mul]; exact Function.iterate_fixed hZ 3
  rw [← h1, show p * 3 = (p * 3 - 3) + 3 by omega, Function.iterate_add_apply, theorem10 hm h,
    iter_AK]

/-- **Theorem 10(a), second part.** If `A_K` is proper it has no free step, and it is LR when it
is minimal. -/
theorem theorem10a_AK (hX : AK.1 ≠ Xs) : ¬ Sym AK.1 ∧ (MinSub AK.1 → LR AK.1) :=
  ⟨fun h => hX (AK_of_sym h), fun hm => lr_of_fixed hm T_AK hX⟩

/-- **Theorem 10(a), third part.** In a minimal `T`-periodic cycle other than `A_K` the palindromes
of both kinds are bounded, with one bound for all members. -/
theorem theorem10a_bound {h : Hi BX} {p : ℕ} (hp : 1 ≤ p) (hper : ∀ i, h.1 (i + p) = h.1 i)
    (hm : ∀ i, MinSub (h.1 i).1) (hA : ∀ i, h.1 i ≠ AK) : ∃ n : ℕ, ∀ i, ∀ w ∈ Lg (h.1 i).1,
      (w.reverse = w ∨ cw w.reverse = w) → w.length ≤ n := by
  have h1 : ∀ i, ∃ n : ℕ, ∀ w ∈ Lg (h.1 i).1, (w.reverse = w ∨ cw w.reverse = w) →
      w.length ≤ n := by
    intro i
    have hp' : T^[p] (h.1 i) = h.1 i := by
      have := T_iter h i p; rwa [hper] at this
    have h2 : ¬ (Pal (h.1 i).1 ∨ APal (h.1 i).1) := fun h' => hA i (theorem10a (hm i) h' hp hp')
    simp only [Pal, APal, not_or, not_forall] at h2
    obtain ⟨⟨a, ha⟩, b, hb⟩ := h2
    push Not at ha hb
    refine ⟨max a b, fun w hw hw' => ?_⟩
    rcases hw' with h' | h'
    · by_contra hc; exact ha w hw (by omega) h'
    · by_contra hc; exact hb w hw (by omega) h'
  choose n hn using h1
  refine ⟨(Finset.range p).sup n, fun i w hw hw' => ?_⟩
  have hi : h.1 i = h.1 (i % p) := by
    have : ∀ q a, h.1 (a + p * q) = h.1 a := fun q => by
      induction q with
      | zero => simp
      | succ q ih => intro a; rw [Nat.mul_succ, ← add_assoc, hper, ih]
    conv_lhs => rw [← Nat.mod_add_div i p, this]
  rw [hi] at hw
  exact (hn _ w hw hw').trans
    (Finset.le_sup (f := n) (Finset.mem_range.2 (Nat.mod_lt _ (by omega))))

/-- `Kz` has arbitrarily long central palindromes. -/
lemma pal_of_Kz {Y : Sh B} (h : Kz ∈ Y.1) : Pal Y.1 := by
  intro n
  refine ⟨wd Kz (-n) (2 * n + 1), wd_mem_Lg h _ _, by simp; omega, ?_⟩
  refine List.ext_getElem? fun i => ?_
  rcases lt_or_ge i (2 * n + 1) with hi | hi
  · rw [List.getElem?_reverse (by simpa using hi), getElem?_wd _ _ hi, length_wd,
      getElem?_wd _ _ (by omega), ← Kz_symm]
    congr 2; omega
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by simpa using hi)]

/-- If `A_K` is contained in every minimal subshift, then `X` is minimal. -/
lemma minimal_of_unique (h : ∀ Z : Sh BX, MinSub Z.1 → Kz ∈ Z.1) : MinSub Xs := by
  obtain ⟨A, hAX, hA⟩ := exists_minSub nonempty_Xs isClosed_Xs Xs_inv
  let Z : Sh BX := ⟨A, hA.ne, hA.closed, hA.inv, hAX⟩
  have hZ : MinSub Z.1 := hA
  have e1 : AK = Z := MinSub_eq hZ (AK_sub (h Z hZ))
  have hK : MinSub AK.1 := e1 ▸ hZ
  let Z' : Sh BX := ⟨cpl ⁻¹' AK.1, hK.cpl.ne, hK.cpl.closed, hK.cpl.inv, fun x hx => by
    have := cpl_mem_Xs (AK.2.sub hx); rwa [cpl_cpl] at this⟩
  have h2 : cpl Kz ∈ AK.1 := h Z' hK.cpl
  rw [← AK_eq_Xs h2]; exact hK

/-- **Theorem 10(b).** -/
theorem theorem10b : List.TFAE [MinSub Xs, ∀ Z : Sh BX, MinSub Z.1 → Pal Z.1,
    ∀ Z : Sh BX, MinSub Z.1 → Pal Z.1 ∨ APal Z.1] := by
  tfae_have 1 → 2 := fun h Z _ => by
    have : Z = full BX := MinSub_eq (Y := full BX) h Z.2.sub
    rw [this]; exact pal_of_Kz (Y := full BX) Kz_mem_Xs
  tfae_have 2 → 3 := fun h Z hZ => .inl (h Z hZ)
  tfae_have 3 → 1 := by
    intro h
    refine minimal_of_unique fun W hW => ?_
    have hne : (Xs ∩ DD^[3] ⁻¹' W.1).Nonempty := by
      obtain ⟨y, hy⟩ := W.2.ne
      have hy := W.2.sub hy
      have : ∀ n, ∀ y ∈ Xs, ∃ x ∈ Xs, DD^[n] x = y := by
        intro n
        induction n with
        | zero => exact fun y hy => ⟨y, hy, rfl⟩
        | succ n ih =>
          intro y hy
          obtain ⟨u, hu, e⟩ := ih y hy
          exact ⟨lf false u, (lf_mem hu _).1, by
            rw [Function.iterate_succ_apply, DD_of_mem_Q (lf_mem hu _), Dz_lf hu, e]⟩
      obtain ⟨x, hx, e⟩ := this 3 y hy
      obtain ⟨y', hy'⟩ := W.2.ne
      obtain ⟨x', hx', e'⟩ := this 3 y' (W.2.sub hy')
      exact ⟨x', hx', by rw [Set.mem_preimage, e']; exact hy'⟩
    let V : Sh BX := Up (Up (Up W))
    obtain ⟨A, hAV, hA⟩ := exists_minSub V.2.ne V.2.closed V.2.inv
    let Z : Sh BX := ⟨A, hA.ne, hA.closed, hA.inv, hAV.trans V.2.sub⟩
    have hZ : MinSub Z.1 := hA
    have h3 : (T^[3] Z).1 ⊆ W.1 := by
      have e : T^[3] V = W := by
        simp only [V, Function.iterate_succ_apply, Function.iterate_zero, id, T_Up]
      rw [← e]
      have a1 : (T Z).1 ⊆ (T V).1 := T_mono hAV
      exact T_mono (T_mono a1)
    exact h3 (Kz_mem_T3 (h Z hZ))
  tfae_finish

end Ray
end DZ
end Kol
