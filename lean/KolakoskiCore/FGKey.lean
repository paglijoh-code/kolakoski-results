/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.AddressDilation
import KolakoskiCore.Records

/-!
# Typed keys read from a two-sided smooth word (`four-guess-dichotomy`, §1)

`kz n x` is the typed `n`-key of the `n`-tile containing the origin: the source letter
`(DDⁿ x)₀`, then the phase bits from the source down to the letters of `x`. The format is that of
`Kol.keyK`. For smooth `x`:

* `wd_tile`: the word on the tile is `Wty (kz n x)`; `ln_eq`: its length is `Lty (kz n x)`;
* `kz_zsh`: the key is constant on the tile;
* `kz_succ`, `kz_cpl`: complementing `x` flips the terminal phase and nothing else;
* `isClopen_kz`: the key of the origin is locally constant.
-/

namespace Kol
namespace FG

open TT TZ Set List
open OM (cpl)

/-- The terminal phase: the first letter of the `n`-tile of the origin. -/
def ph (n : ℕ) (x : ℤ → Bool) : Bool := x (tl n x)

/-- The phase bits, from the source to the terminal row. -/
def ps : ℕ → (ℤ → Bool) → List Bool
  | 0, _ => []
  | n + 1, x => ps n (DD x) ++ [ph (n + 1) x]

/-- The typed `n`-key of the tile of the origin. -/
def kz (n : ℕ) (x : ℤ → Bool) : List Bool := DD^[n] x 0 :: ps n x

lemma kz_zero (x : ℤ → Bool) : kz 0 x = [x 0] := rfl

lemma kz_succ (n : ℕ) (x : ℤ → Bool) : kz (n + 1) x = kz n (DD x) ++ [ph (n + 1) x] := rfl

@[simp] lemma length_ps (n : ℕ) (x : ℤ → Bool) : (ps n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [ps, ih]

@[simp] lemma length_kz (n : ℕ) (x : ℤ → Bool) : (kz n x).length = n + 1 := by simp [kz]

variable {x y : ℤ → Bool}

lemma ph_zsh (n : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl n x ≤ z ∧ z < th n x) :
    ph n (zsh z x) = ph n x := by
  rw [ph, ph, (tile_zsh n hx hz).1, zsh_apply]; congr 1; ring

/-- The key is constant on the tile. -/
lemma kz_zsh (n : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl n x ≤ z ∧ z < th n x) :
    kz n (zsh z x) = kz n x := by
  induction n generalizing x z with
  | zero =>
    have : z = 0 := by simp only [tl, th] at hz; omega
    subst this; simp [kz_zero]
  | succ n ih =>
    have hN := noTri_of_mem_Xs hx
    obtain ⟨k, hk⟩ := exists_inRun hN z
    rw [kz_succ, kz_succ, hk.DD_eq hN, ih (DD_mem_Xs hx) (idx_mem hx hk hz), ph_zsh _ hx hz]

lemma rs_cpl (x : ℤ → Bool) : rs (cpl x) = rs x := by
  have hn : nxt (cpl x) = nxt x := by funext p; simp [nxt, cpl]
  have hp : prv (cpl x) = prv x := by funext p; simp [prv, cpl]
  funext k; simp only [rs, hn, hp]

lemma tl_cpl (n : ℕ) (x : ℤ → Bool) : tl n (cpl x) = tl n x := by
  cases n with
  | zero => rfl
  | succ n => simp only [tl, DD_cpl, st_cpl, hd_cpl, rs_cpl]

lemma ph_cpl (n : ℕ) (x : ℤ → Bool) : ph n (cpl x) = !(ph n x) := by
  rw [ph, tl_cpl]; rfl

lemma kz_cpl (n : ℕ) (x : ℤ → Bool) :
    kz (n + 1) (cpl x) = kz n (DD x) ++ [!(ph (n + 1) x)] := by
  rw [kz_succ, DD_cpl, ph_cpl]

/-- The word on the tile of the origin is the word of its key. -/
theorem wd_tile (n : ℕ) (hx : x ∈ Xs) :
    wd x (tl n x) (th n x - tl n x).toNat = Wty (kz n x) := by
  induction n generalizing x with
  | zero => simp [tl, th, kz_zero, Wty, W, Wf, wd_one]
  | succ n ih =>
    have hN := noTri_of_mem_Xs hx
    have hN' := noTri_hd hN
    have h0' := isRS_hd hN
    have hD := ih (DD_mem_Xs hx)
    have ht := tl_nonpos_th_pos n (DD_mem_Xs hx)
    set a := tl n (DD x) with ha
    set m := (th n (DD x) - a).toNat with hm
    set X := zsh (rs (hd x) a) (hd x) with hX
    have hNX : NoTri X := hN'.zsh _
    have h0X : IsRS X 0 := isRS_zsh.mpr (by simpa using isRS_rs hN' h0' a)
    have e := wd_rs hNX h0X m
    have hDz : Dz X = zsh a (DD x) := Dz_shift hN' h0' a
    have hrs : rs X m = rs (hd x) (th n (DD x)) - rs (hd x) a := by
      rw [hX, rs_shift hN' h0']; congr 2; omega
    rw [hDz, wd_zsh (DD x), zero_add, hD] at e
    rw [kz_succ]
    have hw : ∀ (w : List Bool) (t : Bool), w ≠ [] → Wty (w ++ [t]) = E t (Wty w) := by
      intro w t hw
      cases w with
      | nil => exact absurd rfl hw
      | cons c ts => simp [Wty, W, Wf_snoc]
    rw [hw _ _ (by simp [kz])]
    have e1 : tl (n + 1) x = st x + rs (hd x) a := rfl
    have e2 : th (n + 1) x = st x + rs (hd x) (th n (DD x)) := rfl
    have e3 : X 0 = ph (n + 1) x := by
      rw [ph, e1, hX, zsh_apply, hd, zsh_apply]; congr 1; ring
    rw [← e3, ← e, hrs, e1, e2, hX, hd, wd_zsh, wd_zsh]
    congr 1
    · ring
    · congr 1; ring

lemma ln_eq (n : ℕ) (hx : x ∈ Xs) : ln n x = Lty (kz n x) := by
  have := tl_nonpos_th_pos n hx
  rw [Lty, ← wd_tile n hx, length_wd, ln]
  exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm

/-! ### The key is locally constant -/

lemma continuous_st : Continuous st :=
  Continuous.comp (g := fun q : Bool × Bool => if q.1 = q.2 then (-1 : ℤ) else 0)
    (f := fun x : ℤ → Bool => (x (-1), x 0)) continuous_of_discreteTopology
    ((continuous_apply (-1)).prodMk (continuous_apply 0))

lemma continuous_hd : Continuous hd :=
  continuous_pi fun _ => OM.continuous_eval_at (continuous_const.add continuous_st)

lemma continuous_DD : Continuous DD := OM.continuous_Dz.comp continuous_hd

lemma continuous_tl (n : ℕ) : Continuous (tl n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have : Continuous fun q : (ℤ → Bool) × ℤ => rs (hd q.1) q.2 :=
      continuous_prod_of_discrete_right.2 fun p => (OM.continuous_rs p).comp continuous_hd
    exact continuous_st.add (this.comp (continuous_id.prodMk (ih.comp continuous_DD)))

lemma continuous_ph (n : ℕ) : Continuous (ph n) := OM.continuous_eval_at (continuous_tl n)

lemma isClopen_kz (n : ℕ) (y : List Bool) : IsClopen {x | kz n x = y} := by
  induction n generalizing y with
  | zero =>
    have : {x : ℤ → Bool | kz 0 x = y} = (fun x => x 0) ⁻¹' {c | [c] = y} := rfl
    rw [this]; exact (isClopen_discrete _).preimage (continuous_apply 0)
  | succ n ih =>
    rcases List.eq_nil_or_concat y with rfl | ⟨w, t, rfl⟩
    · have : {x : ℤ → Bool | kz (n + 1) x = []} = ∅ := by ext x; simp [kz]
      rw [this]; exact isClopen_empty
    · have : {x : ℤ → Bool | kz (n + 1) x = w ++ [t]} =
          DD ⁻¹' {x | kz n x = w} ∩ ph (n + 1) ⁻¹' {t} := by
        ext x; simp [kz_succ, List.append_eq_append_iff_of_size_eq_right]
      rw [List.concat_eq_append, this]
      exact ((ih w).preimage continuous_DD).inter ((isClopen_discrete _).preimage (continuous_ph _))

lemma measurableSet_kz (n : ℕ) (S : Set (List Bool)) : MeasurableSet {x | kz n x ∈ S} := by
  have : {x | kz n x ∈ S} = ⋃ y ∈ S, {x | kz n x = y} := by ext x; simp
  rw [this]
  exact MeasurableSet.biUnion (to_countable _) fun y _ => (isClopen_kz n y).isOpen.measurableSet

end FG
end Kol
