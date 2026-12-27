/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.SingleAge

/-!
# Parallel-bundle rigidity over a window

`SingleAge.lean` proves the one-step forms: `type_succ`, `sign_succ` and `bundle_transport`.
`bundle_window` is the form for a whole window: if `type_m(i) = type_m(j)` and the letters
agree on `(i, i+δ]` and `(j, j+δ]`, then `type_m(i+δ) = type_m(j+δ)` and
`z_{i+δ} z_{j+δ} = z_i z_j`. So every edge `(i+t, j+t)` of a bundle carries one sign
(`bundle_sign_const`).
-/

namespace Kol

theorem bundle_window {m i j : ℕ} (ht : keyK m i = keyK m j) (δ : ℕ)
    (hc : ∀ t < δ, k (i + t + 1) = k (j + t + 1)) :
    keyK m (i + δ) = keyK m (j + δ) ∧ (zb m (i + δ) ^^ zb m (j + δ)) = (zb m i ^^ zb m j) := by
  induction δ with
  | zero => exact ⟨ht, rfl⟩
  | succ δ ih =>
    obtain ⟨h1, h2⟩ := ih fun t ht' => hc t (by omega)
    obtain ⟨h3, h4⟩ := bundle_transport h1 (hc δ (by omega))
    exact ⟨h3, h4.trans h2⟩

/-- **Sign rigidity of a bundle.** All edges `(i+t, j+t)`, `t ≤ δ`, carry the sign of `(i, j)`. -/
theorem bundle_sign_const {m i j δ : ℕ} (ht : keyK m i = keyK m j)
    (hc : ∀ t < δ, k (i + t + 1) = k (j + t + 1)) :
    ∀ t ≤ δ, keyK m (i + t) = keyK m (j + t) ∧ (zb m (i + t) ^^ zb m (j + t)) = (zb m i ^^ zb m j) :=
  fun t htd => bundle_window ht t fun s hs => hc s (by omega)

end Kol
