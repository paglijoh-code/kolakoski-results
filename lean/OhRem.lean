import OhCor

/-! # one-height: the remarks of §4.3 and §8 -/

namespace Kol.Oh
open List Kol.Lc Kol.Lc.Cut Kol.FS Filter Topology

/-- §4.3: one cutting only, with the constant 5. Here it follows from Theorem 2. -/
theorem one_cutting {m : ℕ} {u : List Bool} (hm : 3 ≤ m) (hu : DB.Smooth u) :
    |(d u : ℝ)| ≤ 5*del m*u.length+3*2^m := by
  have := theorem_two hm hu
  have := mul_nonneg (del_nonneg m) (Nat.cast_nonneg (α := ℝ) u.length)
  linarith

/-- §4.3 and §8: a constant below 1 at all large heights would prove uniform balance. -/
theorem below_one {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (h : ∀ᶠ m in atTop, DX ≤ c*del m) :
    DX = 0 := by
  by_contra g
  have p := lt_of_le_of_ne DX_nonneg (Ne.symm g)
  have q : DX < DX*((2-c)) := by nlinarith
  obtain ⟨m,hm,hd⟩ := (h.and (del_ev q)).exists
  have a := mul_le_mul_of_nonneg_left hd h0
  have : 0 < DX*(1-c)^2 := mul_pos p (by have : 0 < 1-c := by linarith
                                         positivity)
  nlinarith

lemma ee_le (m : ℕ) : ee m ≤ 2*del (m+1) := by
  refine ciSup_le fun w => (abs_add_le _ _).trans ?_
  rw [abs_rr,abs_rr]
  linarith [psi_del (m+1) w,psi_del (m+1) (C w)]

/-- §8: what the question on the factor m·2^√m would give. The right side says that
liminf (e_{m-1}+e_m+e_{m+1}) = 0. -/
theorem open_factor {c : ℝ} (hc : 0 < c)
    (h : ∀ m : ℕ, 3 ≤ m → del m ≤ c*(ee (m-1)+ee m+ee (m+1))) :
    DX = 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop, ee (m-1)+ee m+ee (m+1) < ε := by
  constructor
  · intro g ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (del_ev (c := ε/7) (by rw [g]; positivity))
    refine Eventually.frequently (eventually_atTop.2 ⟨N+1,fun m hm => ?_⟩)
    linarith [ee_le (m-1),ee_le m,ee_le (m+1),hN (m-1+1) (by omega),hN (m+1) (by omega),
      hN (m+1+1) (by omega)]
  · intro g
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) DX_nonneg
    obtain ⟨m,hm,h3⟩ := ((g (3/7*ε/c) (by positivity)).and_eventually
      (eventually_ge_atTop 3)).exists
    rw [lt_div_iff₀ hc] at hm
    linarith [h m h3,theorem_two_DX h3]

end Kol.Oh
