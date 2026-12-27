/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.CtlTile

/-!
# The self-reader over `{5, 10, 15}`: density of the patterns, and local decoding

`card_bad`: sites with a pattern of index above `J` have density at most `(n+1) 8^{-J}` in every
initial segment. `lock_local`: `t + Z (par t)` modulo 2 is decided by a bounded window at `t`.
-/

namespace Kol
namespace CT
open Finset
open SR (P P_succ P_zero)

/-! ### Density -/

/-- Sites within `A` before one of the marks `F 1, F 2, …`, whose gaps are at least `A (G + 1)`,
have density at most `1 / G`. -/
lemma card_ends {F : ℕ → ℕ} {A G : ℕ} (hF : ∀ R, F R + A * (G + 1) ≤ F (R + 1))
    (S : ℕ → Prop) [DecidablePred S] (hS : ∀ t, S t → ∃ R, t < F (R + 1) ∧ F (R + 1) ≤ t + A) (M : ℕ) :
    ((range M).filter S).card * G ≤ M := by
  have hmono : StrictMono F ∨ A = 0 := by
    rcases Nat.eq_zero_or_pos A with h | h
    · exact Or.inr h
    · exact Or.inl (strictMono_nat_of_lt_succ fun R => by have := hF R; nlinarith)
  have hA : ∀ t, S t → 0 < A := fun t ht => by obtain ⟨R, h1, h2⟩ := hS t ht; omega
  have hlow : ∀ t, S t → ∀ e < G, ∃ R, F R + A * (e + 1) ≤ t ∧ t < F (R + 1) ∧ F (R + 1) ≤ t + A := by
    intro t ht e he
    obtain ⟨R, h1, h2⟩ := hS t ht
    refine ⟨R, ?_, h1, h2⟩
    have := hF R
    have h3 : A * (e + 1) + A ≤ A * (G + 1) := by nlinarith
    omega
  have : (((range M).filter S) ×ˢ range G).card ≤ (range M).card := by
    refine card_le_card_of_injOn (fun x => x.1 - A * (x.2 + 1)) ?_ ?_
    · rintro ⟨t, e⟩ h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_range] at h ⊢
      omega
    · rintro ⟨t, e⟩ h ⟨t', e'⟩ h' heq
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_range] at h h' heq
      have hA := hA t h.1.2
      have hm := hmono.resolve_right (by omega)
      obtain ⟨R, a1, a2, a3⟩ := hlow t h.1.2 e h.2
      obtain ⟨R', b1, b2, b3⟩ := hlow t' h'.1.2 e' h'.2
      have c1 : R < R' + 1 := hm.lt_iff_lt.1 (by omega)
      have c2 : R' < R + 1 := hm.lt_iff_lt.1 (by omega)
      obtain rfl : R = R' := by omega
      have c3 : e = e' := by
        rcases Nat.lt_trichotomy e e' with g | g | g
        · have : A * (e + 1) + A ≤ A * (e' + 1) := by nlinarith
          omega
        · exact g
        · have : A * (e' + 1) + A ≤ A * (e + 1) := by nlinarith
          omega
      subst c3
      simp only [Prod.mk.injEq, and_true]; omega
  rwa [card_product, card_range, card_range] at this

lemma cl_val (i : ℕ) : cl i = 5 ∨ cl i = 10 ∨ cl i = 15 := col_pos _ _

lemma tile_len (n R : ℕ) : 25 * 9 ^ n ≤ (P X)^[n + 2] (R + 1) - (P X)^[n + 2] R ∧
    (P X)^[n + 2] (R + 1) ≤ (P X)^[n + 2] R + 225 * 9 ^ n := by
  rw [P_iter, P_iter, PP_succ]
  have h : 25 ≤ X R * cl R ∧ X R * cl R ≤ 225 := by
    rcases X_val R with h | h | h <;> rcases cl_val R with h' | h' | h' <;> rw [h, h'] <;> norm_num
  have : 0 < 9 ^ n := by positivity
  constructor
  · rw [mul_add, Nat.add_sub_cancel_left]; nlinarith
  · nlinarith

/-- `L + 1` last children in a row end the big tile. -/
lemma last_chain {L : ℕ} : ∀ {q : ℕ}, (∀ m < L, φ q m = true) → q + 1 = (P X)^[L] (par^[L] q + 1) := by
  induction L with
  | zero => intro q _; rfl
  | succ L ih =>
    intro q h
    rw [Function.iterate_succ_apply par, Function.iterate_succ_apply' (P X),
      ← ih (q := par q) (fun m hm => by rw [← φ_succ]; exact h _ (by omega))]
    obtain ⟨d, hd, hq⟩ := exists_child q
    have := h 0 (by omega)
    rw [hq, φ_child_zero hd] at this
    have := of_decide_eq_true this
    rw [P_succ]; omega

lemma card_chain (H L M : ℕ) :
    ((range M).filter fun t => ∀ m ≤ L, φ t (H + 2 + m) = true).card * (9 ^ L - 1) ≤ M := by
  have h9 : 1 ≤ 9 ^ L := Nat.one_le_pow _ _ (by norm_num)
  refine card_ends (F := (P X)^[H + 2 + (L + 1)]) (A := 225 * 9 ^ H) (fun R => ?_) _ (fun t ht => ?_) M
  · have := (tile_len (H + (L + 1)) R).1
    rw [show H + (L + 1) + 2 = H + 2 + (L + 1) by ring] at this
    have e : 225 * 9 ^ H * (9 ^ L - 1 + 1) = 25 * 9 ^ (H + (L + 1)) := by
      rw [Nat.sub_add_cancel h9]; ring
    have := (P_iter_mono (H + 2 + (L + 1))).monotone (Nat.le_succ R)
    simp only [Nat.succ_eq_add_one] at this
    omega
  · have hc := last_chain (L := L + 1) (q := par^[H + 2] t) (fun m hm => by
      rw [← φ_add]; exact ht m (by omega))
    refine ⟨par^[L + 1] (par^[H + 2] t), ?_⟩
    rw [Function.iterate_add_apply, ← hc]
    have := mem_tile (H + 2) t
    have := (tile_len H (par^[H + 2] t)).2
    omega

lemma nine_eight {v : ℕ} (h : 1 ≤ v) : 8 ^ v ≤ 9 ^ v - 1 := by
  have := Nat.pow_lt_pow_left (show 8 < 9 by norm_num) (show v ≠ 0 by omega); omega

open Classical in
/-- **Density of the high patterns.** -/
theorem card_bad (J n M : ℕ) :
    (((range M).filter (Bad J n)).card : ℝ) ≤ (n + 1) * (1 / 8) ^ J * M := by
  set S : ℕ → ℕ → Finset ℕ := fun j h => (range M).filter fun t =>
    ∀ m ≤ 4 ^ (j + 1), φ t ((h + 4 ^ (j + 1) - 2) + 2 + m) = true with hS
  have four : ∀ j, 4 ≤ 4 ^ (j + 1) := fun j => by
    rw [pow_succ]; have := Nat.pow_pos (n := j) (show 0 < 4 by norm_num); omega
  have hsub : (range M).filter (Bad J n) ⊆
      (Finset.Ico (J + 1) (J + 1 + M)).biUnion fun j => (range (n + 1)).biUnion fun h => S j h := by
    intro t ht
    obtain ⟨htM, j, hj, h, hh, hp⟩ := mem_filter.1 ht
    rw [mem_range] at htM
    simp only [mem_biUnion, mem_Ico, mem_range]
    refine ⟨j, ⟨by omega, ?_⟩, h, by omega, mem_filter.2 ⟨mem_range.2 htM, fun m hm => ?_⟩⟩
    · by_contra hc
      have := hp _ (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
      rw [φ_high (by have := lt_four_pow j; omega)] at this; exact absurd this (by simp)
    · have := hp (4 ^ (j + 1) + m) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      rw [← this]; congr 1; have := four j; omega
  have hone : ∀ j h, ((S j h).card : ℝ) ≤ (1 / 8) ^ (j + 1) * M := by
    intro j h
    have h1 := card_chain (h + 4 ^ (j + 1) - 2) (4 ^ (j + 1)) M
    have h2 : (S j h).card * 8 ^ (j + 1) ≤ M := by
      refine (Nat.mul_le_mul_left _ ?_).trans h1
      exact (Nat.pow_le_pow_right (by norm_num) (lt_four_pow j).le).trans
        (nine_eight (by have := four j; omega))
    have h3 : ((S j h).card : ℝ) * 8 ^ (j + 1) ≤ M := by exact_mod_cast h2
    rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h3
  have hgeo : ∀ K, ∑ j ∈ Finset.Ico (J + 1) (J + 1 + K), ((1 : ℝ) / 8) ^ (j + 1) ≤
      (1 / 8) ^ J - (1 / 8) ^ (J + K) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [show J + 1 + (K + 1) = J + 1 + K + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
      have : (0 : ℝ) < (1 / 8) ^ (J + K) := by positivity
      rw [show J + 1 + K + 1 = (J + K) + 2 by ring, pow_add _ (J + K) 2, show J + (K + 1) = J + K + 1 by ring,
        pow_succ _ (J + K)]
      linarith
  calc (((range M).filter (Bad J n)).card : ℝ)
      ≤ ∑ j ∈ Finset.Ico (J + 1) (J + 1 + M), ∑ h ∈ range (n + 1), ((S j h).card : ℝ) := by
        refine (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)).trans ?_
        rw [Nat.cast_sum]
        exact sum_le_sum fun j _ => by
          have := card_biUnion_le (s := range (n + 1)) (t := fun h => S j h)
          exact_mod_cast this
    _ ≤ ∑ j ∈ Finset.Ico (J + 1) (J + 1 + M), ((n : ℝ) + 1) * ((1 / 8) ^ (j + 1) * M) :=
        sum_le_sum fun j _ => (sum_le_card_nsmul _ _ _ fun h _ => hone j h).trans
          (by rw [card_range, nsmul_eq_mul]; push_cast; exact le_rfl)
    _ = (n + 1) * M * ∑ j ∈ Finset.Ico (J + 1) (J + 1 + M), ((1 : ℝ) / 8) ^ (j + 1) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ ≤ (n + 1) * M * (1 / 8) ^ J := by
        refine mul_le_mul_of_nonneg_left ((hgeo M).trans ?_) (by positivity)
        have : (0 : ℝ) < (1 / 8) ^ (J + M) := by positivity
        linarith
    _ = _ := by ring

/-! ### Local decoding -/

/-- The windows of radius `r` at `t` and `t'` agree. -/
def Eqv (r t t' : ℕ) : Prop := r ≤ t ∧ r ≤ t' ∧ ∀ u ≤ 2 * r, X (t - r + u) = X (t' - r + u)

lemma Eqv.mono {r r' t t' : ℕ} (h : Eqv r t t') (hr : r' ≤ r) : Eqv r' t t' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, by omega, fun u hu => ?_⟩
  have := h3 (r - r' + u) (by omega)
  rwa [show t - r + (r - r' + u) = t - r' + u by omega,
    show t' - r + (r - r' + u) = t' - r' + u by omega] at this

lemma X_le (i : ℕ) : 5 ≤ X i ∧ X i ≤ 15 := by have := X_val i; omega

/-- The next run boundary after `s` is where the letter first changes. -/
lemma next_eq {s s' k k' N : ℕ} (hN : 15 < N) (h : ∀ u < N, X (s + u) = X (s' + u))
    (h1 : P X k ≤ s) (h2 : s < P X (k + 1)) (h1' : P X k' ≤ s') (h2' : s' < P X (k' + 1)) :
    P X (k + 1) + s' = P X (k' + 1) + s := by
  have aux : ∀ {s s' k k' : ℕ}, (∀ u < N, X (s + u) = X (s' + u)) → P X k ≤ s → s < P X (k + 1) →
      P X k' ≤ s' → s' < P X (k' + 1) → P X (k' + 1) + s ≤ P X (k + 1) + s' := by
    intro s s' k k' h h1 h2 h1' h2'
    by_contra hc
    have b := X_le k
    have e0 := P_succ X k
    have e0' := P_succ X k'
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h2.le
    have a1 := h u (by omega)
    have a2 := h 0 (by omega)
    rw [← hu] at a1
    have a3 : X (s' + u) = cl k' := by
      have := X_run (i := k') (d := s' + u - P X k') (by omega)
      rwa [show P X k' + (s' + u - P X k') = s' + u by omega] at this
    have a4 : X (s' + 0) = cl k' := by
      have := X_run (i := k') (d := s' - P X k') (by omega)
      rwa [show P X k' + (s' - P X k') = s' + 0 by omega] at this
    have a5 : X (s + 0) = cl k := by
      have := X_run (i := k) (d := s - P X k) (by omega)
      rwa [show P X k + (s - P X k) = s + 0 by omega] at this
    have := cl_ne k
    rw [cl_eq (k + 1)] at this
    exact this (by rw [a1, a3, ← a4, ← a2, a5])
  have := aux h h1 h2 h1' h2'
  have := aux (fun u hu => (h u hu).symm) h1' h2' h1 h2
  omega

/-- Reading the runs of two equal windows forward. -/
lemma runs_eq {s s' N : ℕ} (h : ∀ u < N, X (s + u) = X (s' + u)) (u : ℕ) (hu : 15 * u + 31 ≤ N) :
    P X (par s + 1 + u) + s' = P X (par s' + 1 + u) + s ∧ P X (par s + 1 + u) ≤ s + 15 * (u + 1) := by
  induction u with
  | zero =>
    refine ⟨next_eq (by omega) h (par_le s) (lt_par s) (par_le s') (lt_par s'), ?_⟩
    have := par_le s; have := P_succ X (par s); have := X_le (par s); simp only [add_zero]; omega
  | succ u ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : s ≤ P X (par s + 1 + u) := (lt_par s).le.trans (SR.P_mono X_pos (by omega))
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h3
    have ha' : P X (par s' + 1 + u) = s' + a := by omega
    have := next_eq (N := N - a) (by omega) (s := s + a) (s' := s' + a) (fun v hv => by
      have := h (a + v) (by omega); rwa [← add_assoc, ← add_assoc] at this)
      (k := par s + 1 + u) (k' := par s' + 1 + u) ha.le
      (by rw [← ha]; exact SR.P_lt_succ X_pos _) ha'.le
      (by rw [← ha']; exact SR.P_lt_succ X_pos _)
    refine ⟨by rw [← add_assoc, ← add_assoc]; omega, ?_⟩
    rw [← add_assoc, P_succ]; have := X_le (par s + 1 + u); omega

/-- Equal windows have equal windows one level up, with the same offset. -/
theorem Eqv.up {R t t' : ℕ} (h : Eqv (15 * R + 60) t t') :
    Eqv R (par t) (par t') ∧ t + P X (par t') = t' + P X (par t) ∧
    ∀ u ≤ 2 * R, cl (par t - R + u) = cl (par t' - R + u) := by
  obtain ⟨h1, h2, h3⟩ := h
  set r := 15 * R + 60 with hr
  set s := t - r with hs
  set s' := t' - r with hs'
  have h : ∀ u < 2 * r + 1, X (s + u) = X (s' + u) := fun u hu => h3 u (by omega)
  have key := runs_eq h
  -- `par t` is at least `R + 1` runs after `par s + 1`
  have hlow : par s + 1 + (R + 1) ≤ par t := by
    have := (key (R + 1) (by omega)).2
    have h4 : P X (par s + 1 + (R + 1)) < P X (par t + 1) := by have := lt_par t; omega
    have := (SR.P_strictMono X_pos).lt_iff_lt.1 h4; omega
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show par s + 1 ≤ par t by omega)
  have hvb : 5 * v ≤ r := by
    have h5 : ∀ v, P X (par s + 1) + 5 * v ≤ P X (par s + 1 + v) := by
      intro v; induction v with
      | zero => simp
      | succ v ih => rw [← add_assoc, P_succ X (par s + 1 + v)]; have := X_le (par s + 1 + v); omega
    have := h5 v; rw [← hv] at this
    have := par_le t; have := lt_par s; omega
  -- reach of the forward reading, measured from `t`
  have key2 : ∀ u, u ≤ v + R + 1 →
      P X (par s + 1 + u) + s' = P X (par s' + 1 + u) + s := by
    intro u hu
    induction u with
    | zero => exact (key 0 (by omega)).1
    | succ u ih =>
      have h1 := ih (by omega)
      have h3 : s ≤ P X (par s + 1 + u) := (lt_par s).le.trans (SR.P_mono X_pos (by omega))
      have hfar : ∀ w, P X (par t + w) ≤ t + 15 * w := by
        intro w; induction w with
        | zero => exact par_le t
        | succ w ih => rw [← add_assoc, P_succ]; have := X_le (par t + w); omega
      have hup : P X (par s + 1 + u) ≤ t + 15 * R := by
        rcases Nat.le_total u v with g | g
        · exact ((SR.P_mono X_pos (by omega)).trans (par_le t)).trans (by omega)
        · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le g
          rw [← add_assoc, ← hv]; exact (hfar w).trans (by omega)
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h3
      have ha' : P X (par s' + 1 + u) = s' + a := by omega
      have := next_eq (N := 2 * r + 1 - a) (by omega) (s := s + a) (s' := s' + a) (fun v hv => by
        have := h (a + v) (by omega); rwa [← add_assoc, ← add_assoc] at this)
        (k := par s + 1 + u) (k' := par s' + 1 + u) ha.le
        (by rw [← ha]; exact SR.P_lt_succ X_pos _) ha'.le
        (by rw [← ha']; exact SR.P_lt_succ X_pos _)
      rw [← add_assoc, ← add_assoc]; omega
  have hpt' : par t' = par s' + 1 + v := by
    have a := key2 v (by omega)
    have b := key2 (v + 1) (by omega)
    rw [← hv] at a
    rw [← add_assoc, ← hv, ← add_assoc] at b
    have := par_le t; have := lt_par t
    exact par_eq (by omega) (by omega)
  have hXeq : ∀ u ≤ v + R, X (par s + 1 + u) = X (par s' + 1 + u) := by
    intro u hu
    have a := key2 u (by omega)
    have b := key2 (u + 1) (by omega)
    rw [← add_assoc, ← add_assoc, P_succ, P_succ] at b; omega
  have hv2 : R + 1 ≤ v := by omega
  refine ⟨⟨by omega, by omega, fun u hu => ?_⟩, ?_, fun u hu => ?_⟩
  · have := hXeq (v - R + u) (by omega)
    rwa [show par s + 1 + (v - R + u) = par t - R + u by omega,
      show par s' + 1 + (v - R + u) = par t' - R + u by omega] at this
  · have := key2 v (by omega)
    rw [← hv, ← hpt'] at this; omega
  · have a := key2 (v - R + u) (by omega)
    have hup : P X (par s + 1 + (v - R + u)) ≤ t + 15 * R := by
      have hfar : ∀ w, P X (par t + w) ≤ t + 15 * w := by
        intro w; induction w with
        | zero => exact par_le t
        | succ w ih => rw [← add_assoc, P_succ]; have := X_le (par t + w); omega
      exact (SR.P_mono X_pos (by omega : par s + 1 + (v - R + u) ≤ par t + R)).trans (hfar R)
    have h3 : s ≤ P X (par s + 1 + (v - R + u)) :=
      (lt_par s).le.trans (SR.P_mono X_pos (by omega))
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h3
    have := h b (by omega)
    rw [← hb, show s' + b = P X (par s' + 1 + (v - R + u)) by omega, ← cl_eq, ← cl_eq] at this
    rwa [show par s + 1 + (v - R + u) = par t - R + u by omega,
      show par s' + 1 + (v - R + u) = par t' - R + u by omega] at this

lemma Eqv.X {R t t' : ℕ} (h : Eqv R t t') : X t = X t' := by
  have := h.2.2 R (by omega)
  rwa [Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2.1] at this

/-- Radii: `rad m` decides the history up to height `m`. -/
def rad : ℕ → ℕ
  | 0 => 60
  | m + 1 => 15 * rad m + 60

lemma φ_local {m : ℕ} : ∀ {t t' : ℕ}, Eqv (rad m) t t' → φ t m = φ t' m := by
  have zero : ∀ {t t' : ℕ}, Eqv 60 t t' → φ t 0 = φ t' 0 := by
    intro t t' h
    obtain ⟨h1, h2, -⟩ := Eqv.up (R := 0) h
    obtain ⟨d, hd, e⟩ := exists_child t
    obtain ⟨d', hd', e'⟩ := exists_child t'
    obtain rfl : d = d' := by omega
    conv_lhs => rw [e, φ_child_zero hd]
    conv_rhs => rw [e', φ_child_zero hd']
    rw [h1.X]
  induction m with
  | zero => exact zero
  | succ m ih => intro t t' h; rw [φ_succ, φ_succ]; exact ih (Eqv.up h).1

lemma rad_mono : Monotone rad := monotone_nat_of_le_succ fun m => by rw [rad]; omega

/-- **The lock, locally.** -/
theorem lock_local {t t' : ℕ} (h : Eqv (rad 2) t t') :
    (t + Z (par t)) % 2 = (t' + Z (par t')) % 2 := by
  obtain ⟨h1, o1, c1⟩ := Eqv.up (R := rad 1) h
  obtain ⟨h2, o2, c2⟩ := Eqv.up (R := rad 0) h1
  obtain ⟨h3, o3, c3⟩ := Eqv.up (R := 0) h2
  -- the parity of `t` from the local data
  have par_t : ∀ t, ∃ d1 d2 d3 q, d1 = t - P X (par t) ∧ d2 = par t - P X (par (par t)) ∧
      d3 = par (par t) - P X (par (par (par t))) ∧ q = par t % 5 ∧
      (t + Z (par t)) % 2 = (d1 + q + (par t / 5 + Z (par t)) + d2 + cl (par (par (par t))) * (B d3 + d3) +
        d2 * cl (par (par t))) % 2 := by
    intro t
    refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    obtain ⟨d1, hd1, e1⟩ := exists_child t
    obtain ⟨d2, hd2, e2⟩ := exists_child (par t)
    obtain ⟨d3, hd3, e3⟩ := exists_child (par (par t))
    rw [show t - P X (par t) = d1 by omega, show par t - P X (par (par t)) = d2 by omega,
      show par (par t) - P X (par (par (par t))) = d3 by omega]
    have a1 := P_run hd2.le
    rw [← e2] at a1
    have a2 := P_run hd3.le
    rw [← e3] at a2
    have a3 := PP_par _ d3 hd3.le
    rw [← e3] at a3
    have : d3 * cl (par (par (par t))) = cl (par (par (par t))) * d3 := mul_comm _ _
    rw [mul_add]
    omega
  obtain ⟨d1, d2, d3, q, e1, e2, e3, e4, e5⟩ := par_t t
  obtain ⟨d1', d2', d3', q', e1', e2', e3', e4', e5'⟩ := par_t t'
  have p1 := par_le t; have p1' := par_le t'
  have p2 := par_le (par t); have p2' := par_le (par t')
  have p3 := par_le (par (par t)); have p3' := par_le (par (par t'))
  have hq : par t % 5 = par t' % 5 := by
    have := five_dvd_P (par (par t)); have := five_dvd_P (par (par t')); omega
  have g2 : cl (par (par t)) = cl (par (par t')) := by
    have := c2 (rad 0) (by omega)
    rwa [Nat.sub_add_cancel h2.1, Nat.sub_add_cancel h2.2.1] at this
  have g3 : cl (par (par (par t))) = cl (par (par (par t'))) := by simpa using c3 0 (by omega)
  have bit : (par t / 5 + Z (par t)) % 2 = (par t' / 5 + Z (par t')) % 2 := by
    have hr : 60 ≤ rad 1 := by simp [rad]
    have k1 := h1.1; have k1' := h1.2.1
    have := c1 (rad 1 + 2 - par t % 5 ) (by omega)
    rw [show par t - rad 1 + (rad 1 + 2 - par t % 5) = 5 * (par t / 5) + 2 by omega,
      show par t' - rad 1 + (rad 1 + 2 - par t % 5) = 5 * (par t' / 5) + 2 by omega,
      (cl_block _).2.2.1, (cl_block _).2.2.1] at this
    have z1 := Z_block (par t / 5) (r := par t % 5) (Nat.mod_lt _ (by norm_num))
    have z2 := Z_block (par t' / 5) (r := par t' % 5) (Nat.mod_lt _ (by norm_num))
    rw [Nat.div_add_mod] at z1 z2
    rw [z1, z2]
    split_ifs at this <;> omega
  rw [e5, e5', show d1 = d1' by omega, show d2 = d2' by omega, show d3 = d3' by omega,
    show q = q' by omega, g2, g3]
  omega

/-- The lock with the patterns of index above `J` left out. -/
noncomputable def D (J t : ℕ) : ℕ := (t + Z (par t) + Zn (J + 1) (φ (par t))) % 2

/-- The radius that decides `D J`. -/
def rD (J : ℕ) : ℕ := rad (2 * 4 ^ (J + 1) + 2)

lemma D_local {J t t' : ℕ} (h : Eqv (rD J) t t') : D J t = D J t' := by
  have a := lock_local (h.mono (rad_mono (by omega)))
  have b : Zn (J + 1) (φ (par t)) = Zn (J + 1) (φ (par t')) := by
    unfold Zn; congr 1
    refine filter_congr fun j hj => ?_
    have hj := mem_range.1 hj
    have : 4 ^ (j + 1) ≤ 4 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact forall₂_congr fun m hm => by
      have := (Finset.mem_Icc.1 hm).2
      rw [← φ_succ, ← φ_succ, φ_local (h.mono (rad_mono (by omega)))]
  unfold D; rw [b]; omega

/-- Without high patterns `D J` is the parity of the site. -/
lemma D_good {J n t : ℕ} (hn : 1 ≤ n) (h : ¬ Bad J n t) : D J t = t % 2 := by
  have : Z (par t) = Zn (J + 1) (φ (par t)) := by
    rw [Z_eq (N := par t + (J + 1)) (by omega)]
    unfold Zn; congr 1; ext j
    simp only [mem_filter, mem_range]
    refine ⟨fun ⟨_, hp⟩ => ⟨?_, hp⟩, fun ⟨h, hp⟩ => ⟨by omega, hp⟩⟩
    by_contra hc
    exact h ⟨j, by omega, 1, hn, fun m hm => by rw [add_comm, φ_succ]; exact hp m hm⟩
  unfold D; rw [this]; omega

end CT
end Kol
