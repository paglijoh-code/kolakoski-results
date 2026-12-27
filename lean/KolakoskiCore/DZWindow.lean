/-
dekking-zero-one, §9.8: Proposition 9.3 (minimal periodic cycles).
-/
import KolakoskiCore.DZPigeon

/-!
* `Wc p`: a cycle of `p` subshifts of `X` with continuous selectors.
* `Wc.cy`: its window graphs form a cycle (9.4).
* `prop93`: for a minimal cycle, no free steps ⟺ one (every) member LR ⟺ one (every) member has
  `p(s) = O(s)`; `lr_of_fixed`: a proper minimal `Z` with `TZ = Z` is LR.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

/-- A cycle of `p` subshifts with selectors of radius at most `R`. -/
structure Wc (p : ℕ) where
  /-- the members -/
  Y : ZMod p → Sh BX
  /-- the selectors -/
  β : ∀ j, (Y j).1 → Bool
  /-- the radius -/
  R : ℕ
  lift : ∀ j z, lf (β j z) z.1 ∈ (Y (j + 1)).1
  alt : ∀ j z, β j ⟨zsh 1 z.1, ((Y j).2.inv _).2 z.2⟩ = !β j z
  win : ∀ j z z', Bl R z.1 = Bl R z'.1 → β j z = β j z'

namespace Wc

variable {p : ℕ} (H : Wc p)

/-- The vertices: words of length `2R + 1` of the members. -/
def V : Type := {v : ZMod p × List Bool // ∃ z : (H.Y v.1).1, v.2 = Bl H.R z.1}

variable {H} {j : ZMod p}

/-- The window of a point. -/
def vt (z : (H.Y j).1) : H.V := ⟨(j, Bl H.R z.1), z, rfl⟩

/-- The shift. -/
def sh (z : (H.Y j).1) : (H.Y j).1 := ⟨zsh 1 z.1, ((H.Y j).2.inv _).2 z.2⟩

/-- The selected lift. -/
noncomputable def lam (z : (H.Y j).1) : (H.Y (j + 1)).1 := ⟨lf (H.β j z) z.1, H.lift j z⟩

/-- `n` consecutive windows. -/
def pt : ℕ → (H.Y j).1 → List H.V
  | 0, _ => []
  | n + 1, z => vt z :: pt n (sh z)

lemma memX (z : (H.Y j).1) : z.1 ∈ Xs := (H.Y j).2.sub z.2

lemma pt_add (m n : ℕ) (z : (H.Y j).1) : pt (m + n) z = pt m z ++ pt n (sh^[m] z) := by
  induction m generalizing z with
  | zero => simp [pt]
  | succ m ih => rw [show m + 1 + n = m + n + 1 by ring, pt, ih, pt]; rfl

lemma sh_iter (m : ℕ) (z : (H.Y j).1) : (sh^[m] z).1 = zsh m z.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change zsh 1 (sh^[m] z).1 = _
    rw [ih, zsh_zsh]; congr 1; push_cast; ring

lemma lam_sh (z : (H.Y j).1) : sh^[val (z.1 0)] (lam z) = lam (sh z) := by
  refine Subtype.ext ?_
  rw [sh_iter]
  change zsh _ (lf _ _) = lf (H.β j (sh z)) (zsh 1 z.1)
  rw [lf_step (memX z), show H.β j (sh z) = !H.β j z from H.alt j z]

lemma vt_inj {z z' : (H.Y j).1} : vt z = vt z' ↔ Bl H.R z.1 = Bl H.R z'.1 :=
  ⟨fun h => congrArg (fun v : H.V => v.1.2) h, fun h => Subtype.ext (Prod.ext rfl h)⟩

lemma exists_vt (v : H.V) : ∃ z : (H.Y v.1.1).1, v = vt z := by
  obtain ⟨⟨j, w⟩, z, hz⟩ := v
  exact ⟨z, Subtype.ext (Prod.ext rfl hz)⟩

/-- A point realising a window. -/
noncomputable def rep (v : H.V) : (H.Y v.1.1).1 := (exists_vt v).choose

lemma rep_vt (z : (H.Y j).1) : Bl H.R (rep (vt z)).1 = Bl H.R z.1 :=
  (vt_inj.1 (exists_vt (vt z)).choose_spec).symm

/-- The children of a window are determined by it. -/
lemma pt_lam_congr {z z' : (H.Y j).1} (h : Bl H.R z.1 = Bl H.R z'.1) :
    pt (val (z.1 0)) (lam z) = pt (val (z'.1 0)) (lam z') := by
  have h0 : z.1 0 = z'.1 0 := Bl_iff.1 h 0 (by omega) (by omega)
  have hb := H.win j z z' h
  have hx := lf_mem (memX z) (H.β j z)
  have hx' := lf_mem (memX z') (H.β j z')
  have hN := noTri_of_mem_Xs hx.1
  have hN' := noTri_of_mem_Xs hx'.1
  have key : ∀ e : ℤ, 0 ≤ e → e < rs (lf (H.β j z) z.1) 1 → ∀ k : ℤ, -H.R ≤ k → k ≤ H.R →
      lf (H.β j z) z.1 (e + k) = lf (H.β j z') z'.1 (e + k) := fun e he he' k h1 h2 => by
    have := (twin hN hx.2.1 hN' hx'.2.1 (M := H.R) (fun k h1 h2 => by
      rw [Dz_lf (memX z), Dz_lf (memX z')]; exact Bl_iff.1 h k h1 h2) he he').2 k h1 h2
    rw [this, hx.2.2, hx'.2.2, hb]; simp
  have hr : rs (lf (H.β j z) z.1) 1 = val (z.1 0) := by
    have := rs_succ_eq hN hx.2.1 0
    rwa [Dz_lf (memX z), rs_zero, zero_add, zero_add] at this
  rw [← h0]
  have e0 : vt (lam z) = vt (lam z') := vt_inj.2 (Bl_iff.2 fun k h1 h2 => by
    have := key 0 le_rfl (by rw [hr]; cases z.1 0 <;> simp [val]) k h1 h2
    rwa [zero_add] at this)
  cases h1 : z.1 0
  · simp only [val, pt, Bool.false_eq_true, ite_false]; rw [e0]
  · have e1 : vt (sh (lam z)) = vt (sh (lam z')) := vt_inj.2 (Bl_iff.2 fun k k1 k2 => by
      have := key 1 (by norm_num) (by rw [hr, h1]; simp [val]) k k1 k2
      change zsh 1 _ k = zsh 1 _ k
      rw [zsh_apply, zsh_apply, add_comm k]; exact this)
    simp only [val, pt, ite_true]; rw [e0, e1]

/-- Adjacent windows. -/
def Ad (u v : H.V) : Prop := ∃ (j : ZMod p) (z : (H.Y j).1), u = vt z ∧ v = vt (sh z)

lemma chain_pt (n : ℕ) (z : (H.Y j).1) : (pt n z).IsChain Ad := by
  induction n generalizing z with
  | zero => simp [pt]
  | succ n ih =>
    cases n with
    | zero => simp [pt]
    | succ n => rw [pt, pt, isChain_cons_cons]; exact ⟨⟨j, z, rfl, rfl⟩, ih (sh z)⟩

lemma length_pt (n : ℕ) (z : (H.Y j).1) : (pt n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [pt, length_cons, ih]

lemma mem_pt {n : ℕ} {z : (H.Y j).1} {v : H.V} (hv : v ∈ pt n z) : ∃ m < n, v = vt (sh^[m] z) := by
  induction n generalizing z with
  | zero => simp [pt] at hv
  | succ n ih =>
    rw [pt, mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := ih hv
      exact ⟨m + 1, by omega, rfl⟩

lemma V_ext {j j' : ZMod p} {z : (H.Y j).1} {z' : (H.Y j').1} (h : vt z = vt z') : j = j' :=
  congrArg (fun v : H.V => v.1.1) h

variable (H) in
/-- The window graphs form a cycle (9.4). -/
noncomputable def cy : Cy p H.V where
  lev v := v.1.1
  adj := Ad
  a v := (rep v).1 0
  e v := H.β _ (rep v)
  ch v := pt (val ((rep v).1 0)) (lam (rep v))
  ne j := by
    obtain ⟨z, hz⟩ := (H.Y j).2.ne
    exact ⟨vt ⟨z, hz⟩, rfl⟩
  adj_lev := by rintro _ _ ⟨j, z, rfl, rfl⟩; rfl
  path v := by
    obtain ⟨z, hz⟩ := exists_vt v
    refine ⟨fun k => vt ⟨zsh k z.1, (inv_all (H.Y _).2.inv _ _).2 z.2⟩, ?_, fun k =>
      ⟨_, ⟨zsh k z.1, (inv_all (H.Y _).2.inv _ _).2 z.2⟩, rfl, ?_⟩⟩
    · exact Eq.trans (vt_inj.2 (by simp)) hz.symm
    · refine vt_inj.2 ?_
      change Bl _ _ = Bl _ (zsh 1 (zsh k z.1))
      rw [zsh_zsh, add_comm]
  alt := by
    rintro _ _ ⟨j, z, rfl, rfl⟩
    exact (H.win _ _ _ (rep_vt (sh z))).trans ((H.alt j z).trans
      (congrArg _ (H.win _ _ _ (rep_vt z)).symm))
  ch_len v := length_pt _ _
  ch_lev v w hw := by obtain ⟨m, -, rfl⟩ := mem_pt hw; rfl
  ch_lab v w hw := by
    obtain ⟨m, hm, rfl⟩ := mem_pt hw
    have h1 : (rep (vt (sh^[m] (lam (rep v))))).1 0 = (sh^[m] (lam (rep v))).1 0 :=
      Bl_iff.1 (rep_vt _) 0 (by omega) (by omega)
    refine h1.trans ?_
    rw [sh_iter, zsh_apply, zero_add]
    have hx := lf_mem (memX (rep v)) (H.β _ (rep v))
    have h2 := (twin (noTri_of_mem_Xs hx.1) hx.2.1 (noTri_of_mem_Xs hx.1) hx.2.1 (M := 0)
      (fun _ _ _ => rfl) (e := 0) le_rfl (by
        have := rs_lt_succ (noTri_of_mem_Xs hx.1) hx.2.1 0; rwa [rs_zero] at this)).1
    have hd := Dz_lf (memX (rep v)) (H.β _ (rep v))
    change lf (H.β _ (rep v)) (rep v).1 m = _
    cases m with
    | zero => exact hx.2.2
    | succ m =>
      cases h3 : (rep v).1 0
      · rw [h3] at hm; simp [val] at hm
      · rw [h3] at hm
        have hm0 : m = 0 := by simp [val] at hm; omega
        subst hm0
        have hN := noTri_of_mem_Xs hx.1
        have h4 := rs_succ_eq hN hx.2.1 0
        rw [hd, h3, rs_zero, zero_add, zero_add] at h4
        have h5 := letter_rsZ hN hx.2.1 0
        have h6 : ¬ IsRS (lf (H.β _ (rep v)) (rep v).1) 1 := fun hR => by
          obtain ⟨i, hi⟩ := exists_rs_eq hN hx.2.1 hR
          have hs := strictMono_rs hN hx.2.1
          have : 0 < i := hs.lt_iff_lt.1 (by rw [rs_zero]; omega)
          have := hs.monotone (show 1 ≤ i by omega)
          simp only [val, ite_true] at h4; push_cast at h4; omega
        rw [IsRS, sub_self, not_not] at h6
        rw [zero_add, Nat.cast_one, ← h6]; exact hx.2.2
  ch_path v := chain_pt _ _
  ch_junc := by
    rintro _ _ ⟨j, z, rfl, rfl⟩ w hw w' hw'
    rw [pt_lam_congr (rep_vt z)] at hw
    rw [pt_lam_congr (rep_vt (sh z))] at hw'
    replace hw' : w' ∈ (pt (val ((sh z).1 0)) (sh^[val (z.1 0)] (lam z))).head? := by
      rw [lam_sh]; exact hw'
    have hc : (pt (val (z.1 0)) (lam z) ++ pt (val ((sh z).1 0))
        (sh^[val (z.1 0)] (lam z))).IsChain Ad := by
      rw [← pt_add]; exact chain_pt _ _
    rw [isChain_append] at hc
    exact hc.2.2 w hw w' hw'

lemma ch_vt (z : (H.Y j).1) : H.cy.ch (vt z) = pt (val (z.1 0)) (lam z) := pt_lam_congr (rep_vt z)

lemma sb_pt (n : ℕ) (z : (H.Y j).1) : ∃ m, H.cy.sb (pt n z) = pt m (lam z) := by
  induction n generalizing z with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih (sh z)
    refine ⟨val (z.1 0) + m, ?_⟩
    change H.cy.sb (vt z :: pt n (sh z)) = _
    rw [pt_add, lam_sh, ← hm, ← ch_vt]; rfl

lemma lb_pt (n : ℕ) (z : (H.Y j).1) : H.cy.lb (pt n z) = wd z.1 0 n := by
  induction n generalizing z with
  | zero => simp [pt, Cy.lb, wd]
  | succ n ih =>
    have h1 : (rep (vt z)).1 0 = z.1 0 := Bl_iff.1 (rep_vt _) 0 (by omega) (by omega)
    have h2 := ih (sh z)
    have h3 := wd_zsh z.1 1 0 n
    rw [add_comm n 1, wd_add, add_comm 1 n]
    change (rep (vt z)).1 0 :: H.cy.lb (pt n (sh z)) = _
    rw [h2, h1]
    change _ :: wd (zsh 1 z.1) 0 n = _
    rw [h3]; simp [wd]

/-- The labels of the iterated images of a window lie in the language of the target member. -/
lemma lb_it_mem (n : ℕ) : ∀ (m : ℕ) {j : ZMod p} (z : (H.Y j).1),
    H.cy.lb (H.cy.sb^[n] (pt m z)) ∈ Lg (H.Y (j + n)).1 := by
  induction n with
  | zero =>
    intro m j z
    rw [Function.iterate_zero, id, lb_pt, Nat.cast_zero, add_zero]
    exact wd_mem_Lg z.2 _ _
  | succ n ih =>
    intro m j z
    obtain ⟨m', hm'⟩ := sb_pt m z
    rw [Function.iterate_succ_apply, hm']
    have := ih m' (lam z)
    rwa [show j + 1 + (n : ZMod p) = j + (n + 1 : ℕ) by push_cast; ring] at this

lemma finite_V [NeZero p] : Finite H.V := by
  have : {v : ZMod p × List Bool | ∃ z : (H.Y v.1).1, v.2 = Bl H.R z.1}.Finite :=
    ((Set.finite_univ (α := ZMod p)).prod (List.finite_length_eq Bool (2 * H.R + 1))).subset
      fun v ⟨z, hz⟩ => ⟨mem_univ _, by rw [Set.mem_ofPred_eq, hz]; exact length_wd _ _ _⟩
  exact this.to_subtype

/-- Every minimal member of a cycle with selectors is LR. -/
lemma isLR [NeZero p] (hm : MinSub (H.Y j).1) : LR (H.Y j).1 := by
  have := finite_V (H := H)
  obtain ⟨Z, q, v, -, -, hLR, hZ, -, -, hv, hw⟩ :=
    H.cy.exists_LR (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)) j
  obtain ⟨z, hz⟩ := exists_vt v
  have hv' : v.1.1 = j := hv
  have hsub : Z.1 ⊆ (H.Y j).1 := le_of_lang fun w hw' => by
    obtain ⟨n, hn, h⟩ := hw w hw'
    refine Lg_infix h ?_
    have h1 := lb_it_mem n 1 z
    rw [show pt 1 z = [v] by rw [pt, ← hz]; rfl, hv', (ZMod.natCast_eq_zero_iff n p).2 hn,
      add_zero] at h1
    exact h1
  rwa [hm.min Z.1 hsub Z.2.ne Z.2.closed Z.2.inv] at hLR

end Wc

/-- **Proposition 9.3**, the main implication: a minimal cycle without free steps is LR. -/
theorem lr_of_no_free {p : ℕ} [NeZero p] (Y : ZMod p → Sh BX) (hT : ∀ j, T (Y (j + 1)) = Y j)
    (hm : ∀ j, MinSub (Y j).1) (hs : ∀ j, ¬ Sym (Y j).1) (j : ZMod p) : LR (Y j).1 := by
  classical
  choose β h1 h2 h3 h4 using fun j => lemma94 (hT j) (hm (j + 1)) (hs (j + 1))
  choose R hR using h3
  obtain ⟨M, hM⟩ := Finite.exists_le R
  let H : Wc p := ⟨Y, fun j z => β j z.1, M, fun j z => (h1 j z.1 z.2 _).2 rfl,
    fun j z => h2 j z.1 z.2, fun j z z' h => hR j z.1 z.2 z'.1 z'.2 (by
      refine Bl_iff.2 fun k k1 k2 => Bl_iff.1 h k ?_ ?_ <;> have := hM j <;> omega)⟩
  exact H.isLR (j := j) (hm j)

/-! ### Free steps -/

lemma lift_word {Y Y' : Sh BX} (h : T Y' = Y) (hs : Sym Y'.1) {w : List Bool} (hw : w ∈ Lg Y.1)
    (c : Bool) : E c w ∈ Lg Y'.1 := by
  rw [← h] at hw
  obtain ⟨t, ht⟩ := E_mem_of_T hw
  rcases Bool.eq_or_eq_not c t with rfl | rfl
  · exact ht
  · rw [E_not_map]; exact sym_iff.1 hs _ ht

/-- If all steps are free, every member is `X`. -/
lemma eq_Xs_of_free {h : Hi BX} (hs : ∀ i, Sym (h.1 (i + 1)).1) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ i, h.1 (i + p) = h.1 i) (i : ℕ) : (h.1 i).1 = Xs := by
  have key : ∀ (ts : List Bool) (w : List Bool) (j : ℕ), w ∈ Lg (h.1 j).1 →
      Wf w ts ∈ Lg (h.1 (j + ts.length)).1 := by
    intro ts
    induction ts with
    | nil => intro w j hw; exact hw
    | cons t ts ih =>
      intro w j hw
      rw [Wf_cons, length_cons, show j + (ts.length + 1) = j + 1 + ts.length by ring]
      exact ih _ _ (lift_word (h.2 j) (hs j) hw t)
  have hp' : ∀ k i, h.1 (i + k * p) = h.1 i := fun k i => by
    induction k with
    | zero => simp
    | succ k ih => rw [add_mul, one_mul, ← add_assoc, hper, ih]
  refine eq_Xs_of_tiles fun n => ⟨i + n * p, by nlinarith, fun c s hl => ?_⟩
  have h1 : [c] ∈ Lg (h.1 0).1 := by
    obtain ⟨x, hx⟩ := (h.1 0).2.ne
    have hN := noTri_of_mem_Xs ((h.1 0).2.sub hx)
    have h0 : [!x 0] ∈ Lg (h.1 0).1 := by
      by_contra hcon
      have : ∀ k, x k = x 0 := fun k => by
        by_contra hk
        refine hcon ⟨x, hx, k, ?_⟩
        simp [wd]; revert hk; cases x k <;> cases x 0 <;> simp
      exact hN 0 ⟨by rw [this, this (0 + 1)], by rw [this (0 + 1), this (0 + 2)]⟩
    rcases Bool.eq_or_eq_not c (x 0) with rfl | rfl
    · exact ⟨x, hx, 0, by simp [wd]⟩
    · exact h0
  have h2 := key s [c] 0 h1
  rw [zero_add, hl, hp'] at h2
  exact h2

section cycle

variable {h : Hi BX} {p : ℕ} (hp : 1 ≤ p) (hper : ∀ i, h.1 (i + p) = h.1 i)

include hper in
lemma per_mod (i : ℕ) : h.1 (i % p) = h.1 i := by
  conv_rhs => rw [← Nat.mod_add_div i p]
  generalize i / p = k
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, ← add_assoc, hper, ih]

include hp hper in
lemma fc_eq_zero : fc h p = 0 ↔ ∀ i, ¬ Sym (h.1 i).1 := by
  classical
  rw [fc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro H i
    have h1 := H (x := (i + (p - 1)) % p) (Finset.mem_range.2 (Nat.mod_lt _ hp))
    rw [← per_mod hper, Nat.mod_add_mod, per_mod hper, show i + (p - 1) + 1 = i + p by omega,
      hper] at h1
    exact h1
  · intro H i _; exact H _

include hp hper in
lemma fc_lt (hX : ∃ i, (h.1 i).1 ≠ Xs) : fc h p < p := by
  classical
  refine lt_of_le_of_ne ((Finset.card_filter_le _ _).trans (by simp)) fun hf => ?_
  obtain ⟨i, hi⟩ := hX
  refine hi (eq_Xs_of_free (fun i => ?_) hp hper i)
  have h1 := Finset.filter_card_eq (hf.trans (Finset.card_range p).symm) (i % p)
    (Finset.mem_range.2 (Nat.mod_lt _ hp))
  rwa [← per_mod hper, Nat.mod_add_mod, per_mod hper] at h1

include hp hper in
lemma lr_of_fc (hm : ∀ i, MinSub (h.1 i).1) (hf : fc h p = 0) (i : ℕ) : LR (h.1 i).1 := by
  have : NeZero p := ⟨by omega⟩
  have e : ∀ n : ℕ, h.1 (n : ZMod p).val = h.1 n := fun n => by
    rw [ZMod.val_natCast, per_mod hper]
  rw [← e i]
  refine lr_of_no_free (fun j : ZMod p => h.1 j.val) (fun j => ?_) (fun j => hm _)
    (fun j => (fc_eq_zero hp hper).1 hf _) _
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective j
  rw [show (n : ZMod p) + 1 = ((n + 1 : ℕ) : ZMod p) by push_cast; rfl, e, e, h.2]

include hp hper in
lemma fc_of_linear (hm : ∀ i, MinSub (h.1 i).1) {i : ℕ}
    (hl : ∃ C : ℕ, ∀ s, 1 ≤ s → pc (h.1 i).1 s ≤ C * s) : fc h p = 0 := by
  by_contra hf
  obtain ⟨C, hC⟩ := hl
  obtain ⟨c, hc, H⟩ := ineq96 hp hper hm i
  set t := (fc h p : ℝ) / p * (Real.log 2 / Real.log (79 / 50)) with ht
  have ht0 : 0 < t := mul_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hf)
    (by exact_mod_cast hp)) (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)))
  have h1 := (tendsto_rpow_atTop ht0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨s, hs1, hs⟩ := ((h1.eventually_gt_atTop ((C : ℝ) / c)).and (eventually_ge_atTop 1)).exists
  have h2 := (H s hs).trans (Nat.cast_le.2 (hC s hs))
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Real.rpow_add hs0, Real.rpow_one] at h2
  push_cast at h2
  simp only [Function.comp_apply] at hs1
  rw [div_lt_iff₀ hc] at hs1
  nlinarith

include hp hper in
/-- **Proposition 9.3**, the equivalences. -/
theorem prop93 (hm : ∀ i, MinSub (h.1 i).1) : List.TFAE [fc h p = 0,
    ∃ i, LR (h.1 i).1, ∀ i, LR (h.1 i).1,
    ∃ i, ∃ C : ℕ, ∀ s, 1 ≤ s → pc (h.1 i).1 s ≤ C * s,
    ∀ i, ∃ C : ℕ, ∀ s, 1 ≤ s → pc (h.1 i).1 s ≤ C * s] := by
  tfae_have 1 → 3 := lr_of_fc hp hper hm
  tfae_have 3 → 2 := fun h => ⟨0, h 0⟩
  tfae_have 2 → 4 := fun ⟨i, hi⟩ => ⟨i, hi.pc_le (h.1 i).2.ne⟩
  tfae_have 3 → 5 := fun H i => (H i).pc_le (h.1 i).2.ne
  tfae_have 5 → 4 := fun h => ⟨0, h 0⟩
  tfae_have 4 → 1 := fun ⟨_, hi⟩ => fc_of_linear hp hper hm hi
  tfae_finish

end cycle

/-- **Proposition 9.3**, last statement: a proper spatially minimal `Z` with `TZ = Z` is LR. -/
theorem lr_of_fixed {Z : Sh BX} (hm : MinSub Z.1) (hZ : T Z = Z) (hX : Z.1 ≠ Xs) : LR Z.1 := by
  let h : Hi BX := ⟨fun _ => Z, fun _ => hZ⟩
  have h1 := fc_lt (h := h) (p := 1) le_rfl (fun _ => rfl) ⟨0, hX⟩
  exact lr_of_fc (h := h) (p := 1) le_rfl (fun _ => rfl) (fun _ => hm) (by omega) 0

end DZ
end Kol
