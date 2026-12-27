import KolakoskiCore.SRDet

/-!
# Polynomial factor complexity

Section 4.6 of the published note `structure/self-reader-barrier`: with the balancing policy the
word of Theorem 2 has at most `A (l + 1) ^ B` factors of length `l`.
-/

namespace Kol
namespace SR

/-- The factors of length `l` of `c`. -/
def Fac (c : ℕ → ℕ) (l : ℕ) : Set (Fin l → ℕ) := Set.range fun x : ℕ => fun i : Fin l => c (x + i)

lemma ncard_range_le {ι α β : Type*} [Fintype β] (f : ι → α) (g : ι → β)
    (h : ∀ x y, g x = g y → f x = f y) : (Set.range f).ncard ≤ Fintype.card β := by
  classical
  have : ∀ y : Set.range f, ∃ x, f x = y := fun y => y.2
  choose r hr using this
  have inj : Function.Injective fun y => g (r y) := by
    intro y z e
    apply Subtype.ext; rw [← hr y, ← hr z]; exact h _ _ e
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ inj

/-- The type of the finite data. -/
abbrev DT (p : Pr) (C T : ℕ) : Type :=
  Fin (2 ^ (T + 4)) × (Fin (T + 2 * p.s + 3) → Fin (2 * C + 1)) ×
    (Fin 3 → Fin (T + p.D + 1) → Bool) ×
    (Fin (p.D + 2) → Fin (2 * (2 ^ p.s + 1) ^ (p.D + 1) + 1)) ×
    (Fin (p.D + 2) → Fin (2 * (2 ^ p.s + 1) ^ (p.D + 1)) → Fin (2 ^ p.s + 2))

section cx
variable {p : Pr} {θ : ℕ → Bool} {c : ℕ → ℕ} (h : Ws p θ c)

/-- The finite data of a base. -/
def dat (p : Pr) (c : ℕ → ℕ) (C T k : ℕ) : DT p C T :=
  (Fin.ofNat _ k, fun w => Fin.ofNat _ (Ex c (it c w k) + C).toNat, fun q n => X c (k + q) n,
    fun v => Fin.ofNat _ (it c v (k + 2) - it c v k), fun v r => Fin.ofNat _ (c (it c v k + r)))

include h

lemma Dat_of_dat (hs : 3 ≤ p.s) {C : ℕ} (hC : ∀ y, |Ex c y| ≤ C) {T k k' : ℕ} (hk : p.b₀ ≤ k)
    (hk' : p.b₀ ≤ k') (e : dat p c C T k = dat p c C T k') : Dat p c k k' T := by
  unfold dat at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  have hpos := h.1.pos
  have ex : ∀ w ≤ T + 2 * p.s + 2, Ex c (it c w k) = Ex c (it c w k') := by
    intro w hw
    have := congrArg Fin.val (congrFun e2 ⟨w, by omega⟩)
    simp only [Fin.ofNat] at this
    have a1 := abs_le.1 (hC (it c w k)); have a2 := abs_le.1 (hC (it c w k'))
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have len : ∀ v ≤ p.D + 1, ∀ x, it c v (x + 2) ≤ it c v x + 2 * (2 ^ p.s + 1) ^ (p.D + 1) := by
    intro v hv x
    refine (it_add_le h.1 (by omega) v x 2).trans ?_
    have : (2 ^ p.s + 1) ^ v ≤ (2 ^ p.s + 1) ^ (p.D + 1) := Nat.pow_le_pow_right (by positivity) hv
    omega
  refine ⟨hk, hk', fun v hv => ?_, fun w => ?_, fun w hw => ex w (by omega), fun q hq n hn => ?_⟩
  · have b1 := (it_mono hpos v).monotone (show k ≤ k + 2 by omega)
    have b2 := (it_mono hpos v).monotone (show k' ≤ k' + 2 by omega)
    have b3 := len v hv k
    have b4 := len v hv k'
    have b5 := congrArg Fin.val (congrFun e4 ⟨v, by omega⟩)
    simp only [Fin.ofNat] at b5
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at b5
    refine ⟨by omega, fun r hr => ?_⟩
    have b6 := congrArg Fin.val (congrFun (congrFun e5 ⟨v, by omega⟩) ⟨r, by omega⟩)
    simp only [Fin.ofNat] at b6
    have l1 : ∀ y, c y ≤ 2 ^ p.s + 1 := h.1.le_Q (by omega)
    rwa [Nat.mod_eq_of_lt (by have := l1 (it c v k + r); omega),
      Nat.mod_eq_of_lt (by have := l1 (it c v k' + r); omega)] at b6
  · induction w with
    | zero => intro _; exact congrArg Fin.val e1
    | succ w ih =>
      intro hw
      have i1 := ih (by omega)
      have i2 := ex w (by omega)
      unfold Ex at i2
      rw [← it_succ, ← it_succ] at i2
      have i3 : 25 * it c (w + 1) k ≡ 25 * it c (w + 1) k' [MOD 2 ^ (T + 4)] := by
        have j1 := (Nat.modEq_iff_dvd.1 (i1.mul_left 43))
        rw [Nat.modEq_iff_dvd]
        have : ((25 * it c (w + 1) k' : ℕ) : ℤ) - (25 * it c (w + 1) k : ℕ) =
            ((43 * it c w k' : ℕ) : ℤ) - (43 * it c w k : ℕ) := by push_cast; linarith
        rwa [this]
      refine Nat.ModEq.cancel_left_of_coprime ?_ i3
      exact Nat.Coprime.pow_left _ (by norm_num)
  · exact congrFun (congrFun e3 ⟨q, by omega⟩) ⟨n, by omega⟩

omit h in
lemma card_DT (p : Pr) (C : ℕ) : ∃ K R : ℕ, ∀ T, Fintype.card (DT p C T) ≤ K * R ^ T := by
  refine ⟨2 ^ 4 * (2 * C + 1) ^ (2 * p.s + 3) * 2 ^ (3 * (p.D + 1)) *
    ((2 * (2 ^ p.s + 1) ^ (p.D + 1) + 1) ^ (p.D + 2) *
      ((2 ^ p.s + 2) ^ (2 * (2 ^ p.s + 1) ^ (p.D + 1))) ^ (p.D + 2)),
    2 * (2 * C + 1) * 2 ^ 3, fun T => le_of_eq ?_⟩
  simp only [DT, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  rw [mul_pow, mul_pow, ← pow_mul 2 3 T, ← pow_mul 2 _ 3, pow_add 2 T 4,
    show T + 2 * p.s + 3 = T + (2 * p.s + 3) by ring, pow_add _ T,
    show (T + p.D + 1) * 3 = 3 * T + 3 * (p.D + 1) by ring, pow_add 2 (3 * T)]
  ring

/-- **Section 4.6, polynomial complexity.** -/
theorem poly_complexity (hp : Bal p) {om δ : Bool}
    (hδ : ∀ k, p.b₀ ≤ k → X c k p.D = (Gp om c k ^^ δ)) :
    ∃ A B : ℕ, ∀ l, (Fac c l).ncard ≤ A * (l + 1) ^ B := by
  classical
  have hs := hp.hs
  have hpos := h.1.pos
  obtain ⟨C, hC⟩ := balance hp h
  obtain ⟨K, R, hK⟩ := card_DT p C
  set Q := 2 ^ p.s + 1 with hQ
  have hQ1 : 1 ≤ Q := Nat.succ_le_succ (Nat.zero_le _)
  -- the count at one depth
  have main : ∀ l j, l ≤ 2 ^ j → (Fac c l).ncard ≤ (p.b₀ + K) * (Q * (R + 1)) ^ (j * (p.u + 3)) := by
    intro l j hl
    set T := j * (p.u + 3) with hT
    have ht : ∀ x, ∃ κ, it c T κ ≤ x ∧ x < it c T (κ + 1) := exists_tile hpos T
    choose κ k1 k2 using ht
    have hstart : it c T p.b₀ ≤ Q ^ T * p.b₀ := by
      have := it_add_le h.1 (by omega) T 0 p.b₀
      rwa [zero_add, show it c T 0 = 0 from Function.iterate_fixed (P_zero c) T, zero_add] at this
    have hlen : ∀ x, x - it c T (κ x) < Q ^ T := by
      intro x
      have := it_add_le h.1 (by omega) T (κ x) 1
      rw [← hQ, mul_one] at this
      have := k1 x; have := k2 x; omega
    have hlate : ∀ x, ¬ x < it c T p.b₀ → p.b₀ ≤ κ x := by
      intro x hx
      have := (it_mono hpos T).lt_iff_lt.1 ((not_lt.1 hx).trans_lt (k2 x)); omega
    let g : ℕ → Fin (Q ^ T * p.b₀) ⊕ (Fin (Q ^ T) × DT p C T) := fun x =>
      if hx : x < it c T p.b₀ then Sum.inl ⟨x, by omega⟩
      else Sum.inr (⟨x - it c T (κ x), hlen x⟩, dat p c C T (κ x))
    have hcard := ncard_range_le (fun x : ℕ => fun i : Fin l => c (x + i)) g (by
      intro x y e
      simp only [g] at e
      by_cases hx : x < it c T p.b₀ <;> by_cases hy : y < it c T p.b₀ <;>
        simp only [hx, hy, dite_true, dite_false, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq,
          Prod.mk.injEq, reduceCtorEq] at e
      · rw [e]
      · obtain ⟨e1, e2⟩ := e
        have W := Dat_of_dat h hs hC (hlate x hx) (hlate y hy) e2
        have E := (determinism hp.toGood h hδ W T le_rfl).2
        funext i
        have t1 := tile_grow hp.toGood h (show p.b₀ ≤ κ x + 1 by have := hlate x hx; omega) j T le_rfl
        have a1 := k1 x; have a2 := k1 y; have a3 := k2 x
        have := E (x - it c T (κ x) + i) (by rw [show κ x + 2 = κ x + 1 + 1 by ring]; omega)
        rw [show it c T (κ x) + (x - it c T (κ x) + i) = x + i by omega,
          show it c T (κ y) + (x - it c T (κ x) + i) = y + i by omega] at this
        exact this)
    refine hcard.trans ?_
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_pow]
    have r1 : R ^ T ≤ (R + 1) ^ T := Nat.pow_le_pow_left (by omega) _
    have r2 : 1 ≤ (R + 1) ^ T := Nat.one_le_pow _ _ (by omega)
    have r3 := (hK T).trans (Nat.mul_le_mul_left K r1)
    calc _ ≤ Q ^ T * p.b₀ * (R + 1) ^ T + Q ^ T * (K * (R + 1) ^ T) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ r2) (Nat.mul_le_mul_left _ r3)
      _ = _ := by ring
  set b := (Q * (R + 1)) ^ (p.u + 3) with hb
  refine ⟨(p.b₀ + K) * 2 ^ b, b, fun l => ?_⟩
  have hl : l ≤ 2 ^ Nat.clog 2 l := Nat.le_pow_clog (by norm_num) l
  have hl2 : 2 ^ Nat.clog 2 l ≤ 2 * (l + 1) := by
    rcases Nat.lt_or_ge 1 l with h1 | h1
    · have := Nat.pow_pred_clog_lt_self 2 h1
      have h3 : 0 < Nat.clog 2 l := Nat.clog_pos (by norm_num) h1
      obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 l = m + 1 := ⟨Nat.clog 2 l - 1, by omega⟩
      rw [hm] at this ⊢
      rw [pow_succ]; simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at this; omega
    · rw [Nat.clog_of_right_le_one h1]; simp; omega
  refine (main l _ hl).trans ?_
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  rw [mul_comm (Nat.clog 2 l), pow_mul, ← hb, ← mul_pow]
  calc b ^ Nat.clog 2 l ≤ (2 ^ b) ^ Nat.clog 2 l := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = (2 ^ Nat.clog 2 l) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hl2 _

end cx

end SR
end Kol
