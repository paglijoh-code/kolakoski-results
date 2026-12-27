/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.DZBack

/-!
# Typed keys of a point (dekking-zero-one, §9.6)

* `St n y`: the position `0` of `y` is an `n`-start; `kp n y`: its phase.
* `K n x`: the set of depth-`n` typed keys `(c; t)` of the point `x`.
* `px_le`: **Lemma 9.7**, `p_x(ℓ) ≤ 8 Σ_{κ ∈ K_n(x)} |W_n(κ)|`.
* `theorem6_P`, `theorem6_CP`, `theorem6_TP`, `theorem6_I`: **Theorem 6**.
-/

namespace Kol
namespace DZ

open List TT TZ OM Set FG MeasureTheory Filter Topology

variable {B : Base}

/-- `0` is an `n`-start of `y`: a run start whose run index is an `(n-1)`-start of `Δy`. -/
def St : ℕ → (ℤ → Bool) → Prop
  | 0, _ => True
  | n + 1, y => IsRS y 0 ∧ St n (Dz y)

/-- The phase of the `n`-start `0`, listed from `Δⁿy` down to `y`. -/
noncomputable def kp : ℕ → (ℤ → Bool) → List Bool
  | 0, _ => []
  | n + 1, y => kp n (Dz y) ++ [y 0]

/-- The set `K_n(x)` of typed keys `(c; t)`. -/
def K (n : ℕ) (x : ℤ → Bool) : Set (Bool × List Bool) :=
  {k | ∃ a : ℤ, St n (zsh a x) ∧ k = (Dz^[n] (zsh a x) 0, kp n (zsh a x))}

@[simp] lemma length_kp (n : ℕ) (y : ℤ → Bool) : (kp n y).length = n := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [kp, length_append, ih]; rfl

lemma finite_K (n : ℕ) (x : ℤ → Bool) : (K n x).Finite := by
  refine ((Set.finite_univ (α := Bool)).prod (List.finite_length_eq Bool n)).subset ?_
  rintro _ ⟨a, -, rfl⟩
  exact ⟨mem_univ _, length_kp _ _⟩

lemma K_zsh (n : ℕ) (x : ℤ → Bool) (b : ℤ) : K n (zsh b x) = K n x := by
  ext k
  constructor
  · rintro ⟨a, h1, h2⟩
    rw [zsh_zsh] at h1 h2; exact ⟨_, h1, h2⟩
  · rintro ⟨a, h1, h2⟩
    refine ⟨a - b, ?_⟩
    rw [zsh_zsh, sub_add_cancel]; exact ⟨h1, h2⟩

/-! ### Starts and first-child paths -/

lemma IsFC.mono {h : Hi B} {n m : ℕ} {z : ℕ → ℤ → Bool} {w : ℕ → Bool} (H : IsFC h n z w)
    (hm : m ≤ n) : IsFC h m z w :=
  ⟨fun j hj => H.mem j (by omega), fun j hj => H.lift j (by omega), fun j hj => H.der j (by omega)⟩

lemma ph_snoc (w : ℕ → Bool) (n : ℕ) : ph w 0 (n + 1) = ph w 0 n ++ [w n] := by
  simp [ph, List.range'_concat]

lemma St_of_fc {h : Hi B} {n : ℕ} {z : ℕ → ℤ → Bool} {w : ℕ → Bool} (H : IsFC h n z w) :
    St n (z n) ∧ Dz^[n] (z n) = z 0 ∧ kp n (z n) = ph w 0 n := by
  induction n with
  | zero => exact ⟨trivial, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (H.mono (Nat.le_succ n))
    have hq := H.lift n (Nat.lt_succ_self n)
    have hd := H.der n (Nat.lt_succ_self n)
    exact ⟨⟨hq.2.1, by rwa [hd]⟩, by rw [Function.iterate_succ_apply, hd, h2],
      by rw [kp, hd, h3, ph_snoc, hq.2.2]⟩

lemma fc_of_St {h : Hi B} {n : ℕ} : ∀ {y : ℤ → Bool}, y ∈ (h.1 n).1 → St n y →
    ∃ z w, IsFC h n z w ∧ z n = y := by
  induction n with
  | zero =>
    intro y hy _
    exact ⟨fun _ => y, fun _ => true, ⟨fun j hj => by
      obtain rfl : j = 0 := by omega
      exact hy, by simp, by simp⟩, rfl⟩
  | succ n ih =>
    intro y hy hS
    have hv : Dz y ∈ (h.1 n).1 := by rw [← h.2 n]; exact ⟨y, hy, DD_of_isRS hS.1⟩
    obtain ⟨z, w, H, e⟩ := ih hv hS.2
    refine ⟨Function.update z (n + 1) y, Function.update w n (y 0),
      ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, Function.update_self ..⟩
    · rcases Nat.lt_or_ge j (n + 1) with h1 | h1
      · rw [Function.update_of_ne (by omega)]; exact H.mem j (by omega)
      · obtain rfl : j = n + 1 := by omega
        rw [Function.update_self]; exact hy
    · rcases Nat.lt_or_ge j n with h1 | h1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact H.lift j h1
      · obtain rfl : j = n := by omega
        rw [Function.update_self, Function.update_self]
        exact ⟨B.sub ((h.1 _).2.sub hy), hS.1, rfl⟩
    · rcases Nat.lt_or_ge j n with h1 | h1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact H.der j h1
      · obtain rfl : j = n := by omega
        rw [Function.update_self, Function.update_of_ne (by omega), e]

/-- The key at the cut `m` of a first-child path. -/
lemma key_mem {h : Hi B} {n : ℕ} {z : ℕ → ℤ → Bool} {w : ℕ → Bool} (H : IsFC h n z w) (m : ℕ) :
    (z 0 m, Bf (wd (z 0) 0 m) (ph w 0 n)) ∈ K n (z n) := by
  obtain ⟨z', w', H', e0, hr, e⟩ := H.recentre' m
  obtain ⟨r, hr⟩ := hr n
  obtain ⟨h1, h2, h3⟩ := St_of_fc H'
  rw [hr] at h1 h2 h3
  refine ⟨r, h1, ?_⟩
  rw [h2, h3, e0, zsh_apply, zero_add]
  exact Prod.ext rfl e.symm

/-- The constant history `X, X, …`. -/
def hX : Hi BX := ⟨fun _ => full BX, fun _ => T_full⟩

/-- Along a history, the phases of the keys of a point of level `n` lie in `Φ_n`. -/
lemma K_sub_Phi {h : Hi B} {n : ℕ} {y : ℤ → Bool} (hy : y ∈ (h.1 n).1) :
    K n y ⊆ (univ : Set Bool) ×ˢ Phi h n := by
  rintro _ ⟨a, hS, rfl⟩
  obtain ⟨z, w, H, e⟩ := fc_of_St ((inv_all (h.1 n).2.inv _ _).2 hy) hS
  refine ⟨mem_univ _, z, w, H, ?_⟩
  have := (St_of_fc H).2.2
  rw [e] at this
  rw [this]; rfl

/-! ### Lemma 9.7 -/

/-- The number `p_x(ℓ)` of factors of length `ℓ` of the point `x`. -/
noncomputable def px (x : ℤ → Bool) (l : ℕ) : ℕ := (range fun a : ℤ => wd x a l).ncard

lemma finite_fac (x : ℤ → Bool) (l : ℕ) : (range fun a : ℤ => wd x a l).Finite :=
  (List.finite_length_eq Bool l).subset (by rintro _ ⟨a, rfl⟩; exact length_wd _ _ _)

lemma px_eq_pc (x : BX.Z) (l : ℕ) : px x.1 l = pc (Ob x).1 l := by
  refine congrArg ncard (Set.ext fun u => ?_)
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨mem_Lg_Ob.2 ⟨a, by rw [length_wd]⟩, length_wd _ _ _⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := mem_Lg_Ob.1 h1
    exact ⟨a, by rw [← h2]; exact ha⟩

lemma one_le_px (x : ℤ → Bool) (l : ℕ) : 1 ≤ px x l :=
  (ncard_pos (finite_fac x l)).2 ⟨_, 0, rfl⟩

/-- **Lemma 9.7**: if all tiles `W_n(2; t)` have length at least `ℓ`, then
`p_x(ℓ) ≤ 8 Σ_{κ ∈ K_n(x)} |W_n(κ)|`. -/
theorem px_le {x : ℤ → Bool} (hx : x ∈ Xs) {n l : ℕ}
    (hl : ∀ ts : List Bool, ts.length = n → l ≤ (W true ts).length) :
    px x l ≤ ∑ k ∈ (finite_K n x).toFinset, 8 * (W k.1 k.2).length := by
  classical
  let f : (Bool × List Bool) → ℕ × (Fin 3 → Bool) → List Bool := fun k r =>
    ((Wf (k.1 :: ofFn r.2) k.2).drop r.1).take l
  let D : (Bool × List Bool) → Finset (ℕ × (Fin 3 → Bool)) := fun k =>
    Finset.range (W k.1 k.2).length ×ˢ Finset.univ
  have hsub : (range fun a : ℤ => wd x a l) ⊆
      ((finite_K n x).toFinset.biUnion fun k => (D k).image (f k) : Finset (List Bool)) := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨z, w, a, H, ha⟩ := exists_root hX n (zsh b x) (zsh_mem_Xs hx b)
    obtain ⟨p, p1, p2⟩ := exists_site z w 0 n a
    have hk := key_mem H p
    have hzx : z n = zsh (b + -a) x := by
      have : z n = zsh (-a) (zsh b x) := by rw [ha, zsh_zsh]; simp
      rw [this, zsh_zsh, add_comm]
    rw [hzx, K_zsh] at hk
    set t := Bf (wd (z 0) 0 p) (ph w 0 n) with ht
    have htl : t.length = n := by simp [t]
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨_, (finite_K n x).mem_toFinset.2 hk, Finset.mem_image.2
      ⟨(a - ell z w 0 n p, fun i => z 0 ((p + 1 : ℕ) + (i : ℕ))), ?_, ?_⟩⟩
    · refine Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_univ _⟩
      rw [ell_add] at p2
      have e : wd (z 0) p 1 = [z 0 p] := by simp [wd]
      rw [e, ← ht] at p2
      change a - _ < (Wf [z 0 p] t).length
      omega
    · have eV : z 0 p :: ofFn (fun i : Fin 3 => z 0 ((p + 1 : ℕ) + (i : ℕ))) = wd (z 0) p 4 := by
        rw [show 4 = 1 + 3 from rfl, wd_add]
        have e : wd (z 0) p 1 = [z 0 p] := by simp [wd]
        rw [e]; rfl
      change ((Wf (z 0 p :: ofFn (fun i : Fin 3 => z 0 ((p + 1 : ℕ) + (i : ℕ)))) t).drop
        (a - ell z w 0 n p)).take l = wd x b l
      rw [eV]
      have e3 := path_top n 0 (by rwa [zero_add]) (p + 4)
      rw [zero_add, wd_add, Wf_append, zero_add] at e3
      set R := ell z w 0 n p with hR
      have hX' : (Wf (wd (z 0) 0 p) (ph w 0 n)).length = R := rfl
      have hlen : a + l ≤ ell z w 0 n (p + 4) := by
        have h1 := ell_add z w 0 n (p + 1) 3
        have hN : NoTri (z 0) := noTri_of_mem_Xs ((hX.1 0).2.sub (H.mem 0 (Nat.zero_le _)))
        obtain ⟨ts, h2, h3⟩ := length_Wf_mem (three_mem hN ((p + 1 : ℕ) : ℤ) le_rfl)
          (Bf (wd (z 0) 0 (p + 1)) (ph w 0 n))
        have h4 := hl ts (by rw [h2]; simp)
        rw [show p + 4 = p + 1 + 3 by ring, h1]; omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le p1
      obtain ⟨m, hm⟩ : ∃ m, ell z w 0 n (p + 4) = R + (d + (l + m)) :=
        ⟨ell z w 0 n (p + 4) - (R + d + l), by omega⟩
      rw [hm, wd_add] at e3
      have e4 := (append_inj e3 (by rw [length_wd, hX'])).2
      rw [← e4, wd_add, drop_left' (by rw [length_wd]; omega), wd_add,
        take_left' (length_wd _ _ _), hzx, wd_zsh]
      congr 1; omega
  have h1 : px x l ≤ _ := (ncard_le_ncard hsub (Finset.finite_toSet _)).trans
    (ncard_coe_finset _).le
  refine h1.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_))
  refine Finset.card_image_le.trans ?_
  simp [D]; omega

/-! ### Theorem 6 -/

/-- `κ_min(n)`: the least number of depth-`n` typed keys of a point of `X`. -/
noncomputable def kmin (n : ℕ) : ℕ := sInf ((fun x => (K n x).ncard) '' Xs)

/-- `p_min(ℓ)`: the least number of factors of length `ℓ` of a point of `X`. -/
noncomputable def pmin (l : ℕ) : ℕ := sInf ((fun x => px x l) '' Xs)

lemma kmin_le {n : ℕ} {x : ℤ → Bool} (hx : x ∈ Xs) : kmin n ≤ (K n x).ncard :=
  Nat.sInf_le ⟨x, hx, rfl⟩

lemma exists_kmin (n : ℕ) : ∃ x ∈ Xs, (K n x).ncard = kmin n :=
  Nat.sInf_mem (nonempty_Xs.image _)

lemma pmin_le {l : ℕ} {x : ℤ → Bool} (hx : x ∈ Xs) : pmin l ≤ px x l := Nat.sInf_le ⟨x, hx, rfl⟩

lemma one_le_pmin (l : ℕ) : 1 ≤ pmin l := by
  obtain ⟨x, -, h⟩ : pmin l ∈ (fun x => px x l) '' Xs := Nat.sInf_mem (nonempty_Xs.image _)
  rw [← h]; exact one_le_px x l

lemma one_le_K {n : ℕ} {x : ℤ → Bool} (hx : x ∈ Xs) : 1 ≤ (K n x).ncard := by
  obtain ⟨z, w, a, H, ha⟩ := exists_root hX n x hx
  have := key_mem H 0
  rw [ha, K_zsh]
  exact (ncard_pos (finite_K n _)).2 ⟨_, this⟩

lemma one_le_kmin (n : ℕ) : 1 ≤ kmin n := by
  obtain ⟨x, hx, h⟩ := exists_kmin n
  rw [← h]; exact one_le_K hx

/-- **(P)**: `limsup log₂ κ_min(n) / n > ½`. -/
def CondP : Prop :=
  ((1 / 2 : ℝ) : EReal) < limsup (fun n : ℕ => ((Real.logb 2 (kmin n) / n : ℝ) : EReal)) atTop

/-- `θ* = (½ + log₂ 1.50008) / log₂ 1.49992`. -/
noncomputable def thetaStar : ℝ := (1 / 2 + Real.logb 2 1.50008) / Real.logb 2 1.49992

/-- **(C)**: `limsup log p_min(ℓ) / log ℓ > θ*`. -/
def CondC : Prop :=
  (thetaStar : EReal) < limsup (fun l : ℕ => ((Real.log (pmin l) / Real.log l : ℝ) : EReal)) atTop

lemma condP_of {δ : ℝ} (hδ : 0 < δ)
    (h : ∃ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((1 / 2 + δ) * n) ≤ kmin n) : CondP := by
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (show (1 / 2 : ℝ) < 1 / 2 + δ by linarith))
    (le_limsup_of_frequently_le ((h.and_eventually (eventually_ge_atTop 1)).mono ?_))
  rintro n ⟨h1, hn⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [EReal.coe_le_coe_iff, le_div_iff₀ hn0]
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this

/-- **Theorem 6**, `(P) ⟹` Dekking's conjecture. -/
theorem theorem6_P (hP : CondP) : Tgt.Dekking := by
  by_contra hD
  have hr : ∃ s, ∀ V, Tgt.IsFactor V → ¬ InB s V := by
    by_contra hcon
    push Not at hcon
    exact hD (dekking_of_rank hcon)
  obtain ⟨h, q, o, q0, q1, o0, ho, hb⟩ := exists_history hr
  refine absurd hP (not_lt.2 ?_)
  have hlim : Tendsto (fun n : ℕ => ((1 / 2 + (1 / n + o n / n) : ℝ) : EReal)) atTop
      (𝓝 ((1 / 2 + (0 + 0) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      ((tendsto_one_div_atTop_nhds_zero_nat.add ho).const_add _)
  rw [add_zero, add_zero] at hlim
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨y, hy⟩ := (h.1 n).2.ne
  have h1 : kmin n ≤ 2 * (Phi h n).ncard := by
    refine (kmin_le (Yh_sub_Xs ((h.1 n).2.sub hy))).trans ?_
    refine (ncard_le_ncard (K_sub_Phi hy) (finite_univ.prod (finite_Phi h n))).trans ?_
    rw [ncard_prod, ncard_univ]; simp
  have h2 : (kmin n : ℝ) ≤ 2 ^ (1 + (q * n + o n)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (hb n) (by norm_num)
  have h3 : (0 : ℝ) < kmin n := by exact_mod_cast one_le_kmin n
  have h4 := Real.logb_le_logb_of_le (b := 2) (by norm_num) h3 h2
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at h4
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hn0]
  have : (1 / 2 + (1 / (n : ℝ) + o n / n)) * n = n / 2 + 1 + o n := by field_simp; ring
  rw [this]; nlinarith

/-- **Theorem 6**, the hypothesis of Theorem 4 implies (P). -/
theorem theorem6_TP (hF : liminf (fun n : ℕ => Real.logb 2 (Fn n (2 ^ n)) / n) atTop < 1 / 2) :
    CondP := by
  classical
  obtain ⟨r, hr1, hr2⟩ := exists_between hF
  have hbdd : IsCoboundedUnder (· ≥ ·) atTop fun n : ℕ => Real.logb 2 (Fn n (2 ^ n)) / n :=
    IsBoundedUnder.isCoboundedUnder_ge
      ⟨2, eventually_map.2 ((eventually_ge_atTop 1).mono fun _ => logb_Fn_le)⟩
  refine condP_of (δ := 1 / 2 - r) (by linarith)
    (((frequently_lt_of_liminf_lt hbdd hr1).and_eventually (eventually_ge_atTop 1)).mono ?_)
  rintro n ⟨h1, hn⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hx, e⟩ := exists_kmin n
  obtain ⟨z, w, a, H, ha⟩ := exists_root hX n x hx
  have hz0 : z 0 ∈ Xs := (hX.1 0).2.sub (H.mem 0 (Nat.zero_le _))
  set V := wd (z 0) 0 (2 ^ n) with hV
  have hVl : V.length = 2 ^ n := length_wd _ _ _
  set S : Finset (List Bool) := ((finite_K n x).image Prod.snd).toFinset with hS
  have hmem : ∀ p ∈ Finset.range (2 ^ n + 1), Bf (V.take p) (ph w 0 n) ∈ S := by
    intro p hp
    rw [Finset.mem_range] at hp
    have hk := key_mem H p
    have : V.take p = wd (z 0) 0 p := by
      have := wd_add (z 0) 0 p (2 ^ n - p)
      rw [Nat.add_sub_cancel' (by omega)] at this
      rw [hV, this, take_left' (length_wd _ _ _)]
    rw [hS, Set.Finite.mem_toFinset, this]
    rw [ha, K_zsh]
    exact ⟨_, hk, rfl⟩
  have hc := Finset.card_eq_sum_card_fiberwise hmem
  rw [Finset.card_range] at hc
  have hle : ∀ t ∈ S, ((Finset.range (2 ^ n + 1)).filter fun p => Bf (V.take p) (ph w 0 n) = t).card
      ≤ Fn n (2 ^ n) := by
    intro t ht
    obtain ⟨k, ⟨b, -, rfl⟩, rfl⟩ := ((finite_K n x).image Prod.snd).mem_toFinset.1 ht
    have := vis_le_Fn (hz0 0 (2 ^ n)) hVl.le (length_ph w 0 n) (length_kp n (zsh b x))
    rwa [vis, hVl] at this
  have h2 := hc.le.trans (Finset.sum_le_card_nsmul _ _ _ hle)
  rw [smul_eq_mul] at h2
  have h3 : S.card ≤ kmin n := by
    rw [← e, hS, ← ncard_eq_toFinset_card _ ((finite_K n x).image Prod.snd)]; exact ncard_image_le (finite_K n x)
  have h4 : 2 ^ n + 1 ≤ kmin n * Fn n (2 ^ n) := h2.trans (Nat.mul_le_mul_right _ h3)
  have hF0 : 0 < Fn n (2 ^ n) := Nat.pos_of_ne_zero fun h => by rw [h] at h4; omega
  have h5 : (Fn n (2 ^ n) : ℝ) ≤ 2 ^ (r * n) := by
    rw [div_lt_iff₀ hn0] at h1
    calc (Fn n (2 ^ n) : ℝ) = 2 ^ Real.logb 2 (Fn n (2 ^ n)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hF0)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
  have h6 : (2 : ℝ) ^ n ≤ kmin n * 2 ^ (r * n) := by
    have : ((2 ^ n + 1 : ℕ) : ℝ) ≤ kmin n * Fn n (2 ^ n) := by exact_mod_cast h4
    push_cast at this
    have h7 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (kmin n))
    linarith
  rw [show (1 / 2 + (1 / 2 - r)) * (n : ℝ) = n - r * n by ring, Real.rpow_sub (by norm_num),
    Real.rpow_natCast]
  exact (div_le_iff₀ (by positivity)).2 h6

/-- **Theorem 6**, `(C) ⟹ (P)`, given Input (9.0). -/
theorem theorem6_CP (h90 : Bnd 0.50008) (hC : CondC) : CondP := by
  classical
  obtain ⟨c, hc, h1⟩ := h90.tile_ge (by norm_num)
  obtain ⟨D, hD, h2⟩ := h90.tile_le (by norm_num)
  set a : ℝ := 2 - 0.50008 with ha
  set b : ℝ := 1 + 0.50008 with hb
  have ha1 : 1 < a := by rw [ha]; norm_num
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by rw [hb]; norm_num
  clear_value a b
  have hla : 0 < Real.logb 2 a := Real.logb_pos (by norm_num) ha1
  obtain ⟨θ, h3, h4⟩ := EReal.lt_iff_exists_real_btwn.1 hC
  rw [EReal.coe_lt_coe_iff] at h3
  have hθ : a ^ θ = 2 ^ (θ * Real.logb 2 a) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) ha0]
  have hbl : b = 2 ^ Real.logb 2 b := (Real.rpow_logb (by norm_num) (by norm_num) hb0).symm
  set δ := θ * Real.logb 2 a - 1 / 2 - Real.logb 2 b with hδ
  have hδ0 : 0 < δ := by
    have e : thetaStar = (1 / 2 + Real.logb 2 b) / Real.logb 2 a := by
      rw [thetaStar, ha, hb]; norm_num
    rw [e, div_lt_iff₀ hla] at h3
    rw [hδ]; linarith
  have hθ0 : 0 < θ := by
    have : 0 < Real.logb 2 b := Real.logb_pos (by norm_num) (by rw [hb]; norm_num)
    by_contra h
    have : θ * Real.logb 2 a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hla.le
    have h6 := hδ0.trans_eq hδ
    linarith only [this, h6, ‹0 < Real.logb 2 b›]
  -- the constant
  set c' : ℝ := (c / a) ^ θ / (8 * D) with hc'
  have hc0 : 0 < c' := by positivity
  have hf := frequently_lt_of_lt_limsup (by isBoundedDefault) h4
  refine condP_of (δ := δ / 2) (by linarith) (frequently_atTop.2 fun N => ?_)
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ c' * 2 ^ (δ / 2 * n) := by
    have : Tendsto (fun n : ℕ => c' * (2 : ℝ) ^ (δ / 2 * n)) atTop atTop := by
      refine Tendsto.const_mul_atTop hc0 ?_
      refine (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp ?_
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
    exact this.eventually_ge_atTop 1
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hev
  set M := max N N'
  obtain ⟨l, hl1, hl2⟩ := frequently_atTop.1 hf (max 2 (⌈c * a ^ M⌉₊ + 1))
  have hl3 : 2 ≤ l := (le_max_left _ _).trans hl1
  have hl4 : c * a ^ M < l := by
    refine (Nat.le_ceil _).trans_lt ?_
    exact_mod_cast (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans hl1)
  have hl0 : (0 : ℝ) < l := by positivity
  have hll : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl3)
  rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hll, ← Real.log_rpow hl0] at hl2
  have hpm : (0 : ℝ) < pmin l := by exact_mod_cast one_le_pmin l
  replace hl2 := (Real.log_lt_log_iff (by positivity) hpm).1 hl2
  have hex : ∃ n : ℕ, (l : ℝ) ≤ c * a ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (l / c) ha1
    exact ⟨n, by rw [div_lt_iff₀' hc] at hn; exact hn.le⟩
  set n := Nat.find hex
  have hn : (l : ℝ) ≤ c * a ^ n := Nat.find_spec hex
  have hMn : M < n := by
    by_contra h
    have : c * a ^ n ≤ c * a ^ M := by gcongr; exacts [ha1.le, not_lt.1 h]
    linarith
  have hn1 : c / a * a ^ n < l := by
    have h5 := not_le.1 (Nat.find_min hex (m := n - 1) (by omega))
    have : a ^ n = a ^ (n - 1) * a := by rw [← pow_succ]; congr 1; omega
    rw [this]
    calc c / a * (a ^ (n - 1) * a) = c * a ^ (n - 1) := by field_simp
      _ < l := h5
  refine ⟨n, by omega, ?_⟩
  obtain ⟨x, hx, e⟩ := exists_kmin n
  have h5 := (pmin_le (l := l) hx).trans (px_le hx (n := n) (l := l) fun ts hts => by
    have := h1 ts; rw [hts] at this; exact_mod_cast hn.trans this)
  have h6 : (pmin l : ℝ) ≤ kmin n * (8 * (D * b ^ n)) := by
    refine (Nat.cast_le.2 h5).trans ?_
    push_cast
    rw [← e, ncard_eq_toFinset_card _ (finite_K n x), ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
    obtain ⟨r, -, rfl⟩ := (finite_K n x).mem_toFinset.1 hk
    have := h2 (Dz^[n] (zsh r x) 0) (kp n (zsh r x))
    rw [length_kp] at this
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have h7 : (c / a) ^ θ * 2 ^ (θ * Real.logb 2 a * n) ≤ (l : ℝ) ^ θ := by
    rw [Real.rpow_mul (by norm_num), ← hθ, Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul ha0.le, mul_comm θ, Real.rpow_mul ha0.le, Real.rpow_natCast,
      ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
  have h8 : b ^ n = 2 ^ (Real.logb 2 b * n) := by
    rw [Real.rpow_mul (by norm_num), ← hbl, Real.rpow_natCast]
  have h9 : c' * 2 ^ ((1 / 2 + δ) * n) ≤ kmin n := by
    have e1 : (2 : ℝ) ^ (θ * Real.logb 2 a * n) = 2 ^ ((1 / 2 + δ) * n) * b ^ n := by
      rw [h8, ← Real.rpow_add (by norm_num)]; congr 1; rw [hδ]; ring
    rw [e1] at h7
    have hbn : 0 < b ^ n := by positivity
    rw [hc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hbn
    calc _ = (c / a) ^ θ * (2 ^ ((1 / 2 + δ) * n) * b ^ n) := by ring
      _ ≤ pmin l := h7.trans hl2.le
      _ ≤ _ := h6
      _ = _ := by ring
  refine le_trans ?_ h9
  have h10 := hN' n ((le_max_right N N').trans hMn.le)
  have e2 : (2 : ℝ) ^ ((1 / 2 + δ) * n) = 2 ^ ((1 / 2 + δ / 2) * n) * 2 ^ (δ / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [e2]
  have h11 : (0 : ℝ) < 2 ^ ((1 / 2 + δ / 2) * n) := by positivity
  nlinarith

/-- **Theorem 6**, the exponent: `limsup log p_min(ℓ)/log ℓ > 1 + log 2/(2 log 1.49992)` implies
alternative I. -/
theorem theorem6_I' (h90 : Bnd 0.50008)
    (h : ((1 + Real.log 2 / (2 * Real.log 1.49992) : ℝ) : EReal) <
      limsup (fun l : ℕ => ((Real.log (pmin l) / Real.log l : ℝ) : EReal)) atTop) : AltI := by
  rw [altI_iff_not_altII]
  intro h2
  obtain ⟨⟨Z, -, -, hZ⟩, -⟩ := theorem5b' h90 h2
  refine absurd h (not_lt.2 ((limsup_le_limsup ?_).trans (hZ 0)))
  obtain ⟨z, hz⟩ := Z.2.ne
  filter_upwards [eventually_ge_atTop 1] with l hl
  rw [EReal.coe_le_coe_iff]
  have h0 : (0 : ℝ) < pmin l := by exact_mod_cast one_le_pmin l
  have h1 : pmin l ≤ pc Z.1 l := by
    refine (pmin_le (Z.2.sub hz)).trans ((px_eq_pc ⟨z, Z.2.sub hz⟩ l).le.trans ?_)
    exact pc_mono_sub (Ob_sub (Y := Z) (x := ⟨z, Z.2.sub hz⟩) hz) l
  have : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hl)
  have h3 : (pmin l : ℝ) ≤ pc Z.1 l := by exact_mod_cast h1
  change _ ≤ Real.log (pc Z.1 l) / _
  gcongr

/-- **Theorem 6**, the exponent `1.85487`. -/
theorem theorem6_I (h90 : Bnd 0.50008)
    (h : ((1.85487 : ℝ) : EReal) ≤
      limsup (fun l : ℕ => ((Real.log (pmin l) / Real.log l : ℝ) : EReal)) atTop) : AltI :=
  theorem6_I' h90 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 num_5b') h)

lemma thetaStar_eq :
    thetaStar = (Real.log 2 / 2 + Real.log 1.50008) / Real.log 1.49992 := by
  have h1 : 0 < Real.log 1.49992 := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [thetaStar, Real.logb, Real.logb]; field_simp

set_option exponentiation.threshold 3000 in
/-- `θ* = 1.85513…`. -/
lemma num_theta : 1.85513 < thetaStar ∧ thetaStar < 1.85514 := by
  have h1 : 0 < Real.log 1.49992 := Real.log_pos (by norm_num)
  rw [thetaStar_eq, lt_div_iff₀ h1, div_lt_iff₀ h1]
  constructor
  · have h : Real.log (1.49992 ^ 1844) < Real.log (2 ^ 497 * 1.50008 ^ 994) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    push_cast at h; linarith
  · have h : Real.log (2 ^ 711 * 1.50008 ^ 1422) < Real.log (1.49992 ^ 2638) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    push_cast at h; linarith

/-- **Theorem 6**, `(C) ⟹ I`. -/
theorem theorem6_CI (h90 : Bnd 0.50008) (hC : CondC) : AltI := by
  refine theorem6_I' h90 (lt_trans (EReal.coe_lt_coe_iff.2 ?_) hC)
  have h1 : 0 < Real.log 1.49992 := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : Real.log 1.49992 < Real.log 1.50008 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [thetaStar_eq, lt_div_iff₀ h1]
  have : (1 + Real.log 2 / (2 * Real.log 1.49992)) * Real.log 1.49992 =
      Real.log 1.49992 + Real.log 2 / 2 := by field_simp
  linarith

end DZ
end Kol
