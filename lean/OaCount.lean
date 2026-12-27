import OaPress

/-!
# relatives/odd-alphabet-complexity, §7: counting the words of bounded size

For a system `Sys` and a threshold N, `cnt N k u` counts the words v of length k with Z(uv) < N.

* `count_le`, `count_ge`: with d the zero of `ph`, the total count of words with Z < N lies between
  two constant multiples of N^d.
-/

namespace Kol.Oa
open List Filter Topology

noncomputable def cnt (Z : List Bool → ℝ) (N : ℝ) (k : ℕ) (u : List Bool) : ℝ :=
  ∑ v ∈ bt k, if Z (v++u) < N then 1 else 0

noncomputable def tot (Z : List Bool → ℝ) (N : ℝ) (m : ℕ) (u : List Bool) : ℝ :=
  ∑ k ∈ Finset.range m, cnt Z N k u

noncomputable def WW (R : List Bool → ℝ) (d : ℝ) (m : ℕ) (u : List Bool) : ℝ :=
  ∑ v ∈ bt m, R (v++u)^(-d)

variable {R Q Z : List Bool → ℝ} {c K c1 L B d N : ℝ}

lemma cnt_zero (u) : cnt Z N 0 u = if Z u < N then 1 else 0 := by
  rw [cnt,bt,Finset.sum_singleton,nil_append]

lemma cnt_succ (k u) : cnt Z N (k+1) u = cnt Z N k (true::u)+cnt Z N k (false::u) := by
  unfold cnt
  rw [sum_snoc,Finset.sum_add_distrib]
  simp only [append_assoc,singleton_append]

lemma tot_succ (m u) : tot Z N (m+1) u =
    (if Z u < N then 1 else 0)+tot Z N m (true::u)+tot Z N m (false::u) := by
  unfold tot
  rw [Finset.sum_range_succ',cnt_zero]
  simp only [cnt_succ]
  rw [Finset.sum_add_distrib]; ring

lemma tot_nn (m u) : 0 ≤ tot Z N m u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma WW_succ (m u) : WW R d (m+1) u = WW R d m (true::u)+WW R d m (false::u) := by
  unfold WW
  rw [sum_snoc,Finset.sum_add_distrib]
  simp only [append_assoc,singleton_append]

namespace Sys
variable (h : Sys R Q Z c K c1 L B)
include h

lemma tot_zero (m u) (hu : N ≤ Z u) : tot Z N m u = 0 := by
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun v _ => ite_eq_right ?_
  have a := h.Z_ge u v
  have b := one_le_pow₀ h.L1.le (n := v.length)
  have := h.Z1 u
  nlinarith

lemma WW_le (hd : 0 ≤ d) (m u) : WW R d m u ≤ c^(-d)*R u^(-d)*U R d m := by
  unfold WW U
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have a := h.Rp u; have b := h.Rp v; have k := h.c0
  refine (anti (by positivity) (h.low u v) hd).trans_eq ?_
  rw [Real.mul_rpow k.le (by positivity),Real.mul_rpow a.le b.le,mul_assoc]

lemma WW_ge (hd : 0 ≤ d) (m u) : R u^(-d)*U Q d m ≤ WW R d m u := by
  unfold WW U
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Real.mul_rpow (h.Rp u).le (h.Qp v).le]
  exact anti (h.Rp _) (h.up u v) hd

/-- The upper estimate, by induction on the depth. -/
lemma tot_le (hd : 0 ≤ d) {k A : ℝ} (k0 : 0 < k) (hk : ∀ l, k ≤ U Q d l) (hN : 0 < N)
    (hA : A = (4*(B*N))^d/k) (m u) (hu : Z u ≤ B*N) : 1+tot Z N m u ≤ A*WW R d m u := by
  have B0 : 0 < B := by linarith [h.B1]
  have r (m) : 1 ≤ A*WW R d m u := by
    have ru := h.Rp u
    have a := h.WW_ge hd m u
    have p : 0 < (4*(B*N))^d := by positivity
    have q : (4*(B*N))^(-d) ≤ R u^(-d) := anti ru (by linarith [h.RZ u]) hd
    have q0 : 0 < (4*(B*N))^(-d) := by positivity
    calc (1 : ℝ) = A*((4*(B*N))^(-d)*k) := by
          rw [hA,Real.rpow_neg (by positivity)]; field_simp
      _ ≤ A*WW R d m u := by
          refine mul_le_mul_of_nonneg_left ?_ (by rw [hA]; positivity)
          exact (mul_le_mul q (hk m) k0.le (q0.le.trans q)).trans a
  induction m generalizing u with
  | zero => simpa [tot] using r 0
  | succ m ih =>
    by_cases z : Z u < N
    · have g (e : Bool) : Z (e::u) ≤ B*N := (h.g2 e u).trans (mul_le_mul_of_nonneg_left z.le B0.le)
      have k (e : Bool) (m) : 1 ≤ A*WW R d m (e::u) := by
        have ru := h.Rp (e::u)
        have a := h.WW_ge hd m (e::u)
        have p : 0 < (4*(B*N))^d := by positivity
        have q : (4*(B*N))^(-d) ≤ R (e::u)^(-d) := anti ru (by linarith [h.RZ (e::u),g e]) hd
        have q0 : 0 < (4*(B*N))^(-d) := by positivity
        calc (1 : ℝ) = A*((4*(B*N))^(-d)*k) := by
              rw [hA,Real.rpow_neg (by positivity)]; field_simp
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by rw [hA]; positivity)
              exact (mul_le_mul q (hk m) k0.le (q0.le.trans q)).trans a
      have i1 := ih (true::u) (g true) (k true)
      have i2 := ih (false::u) (g false) (k false)
      rw [tot_succ,WW_succ,ite_eq_left z]; linarith
    · rw [h.tot_zero _ _ (not_lt.1 z),add_zero]; exact r _

/-- The lower estimate, by induction on the depth. -/
lemma tot_ge (hd : 0 ≤ d) {k A : ℝ} (k0 : 0 < k) (hk : ∀ l, U R d l ≤ k) (hN : 0 < N)
    (hA : A = N^d/(c^(-d)*k)) (m u) (hu : N ≤ L^m*Z u) : A*WW R d m u ≤ 1+tot Z N m u := by
  have cd : 0 < c^(-d) := Real.rpow_pos_of_pos h.c0 _
  have A0 : 0 < A := by rw [hA]; positivity
  have L0 : 0 < L := by linarith [h.L1]
  have r (m u) (z : N ≤ Z u) : A*WW R d m u ≤ 1 := by
    have q := anti hN (z.trans (h.ZR u)) hd
    have ru := Real.rpow_pos_of_pos (h.Rp u) (-d)
    calc _ ≤ A*(c^(-d)*N^(-d)*k) := by
          refine mul_le_mul_of_nonneg_left ((h.WW_le hd m u).trans ?_) A0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left q cd.le) (hk m) (U_pos h.Rp _ _).le
            (by positivity)
      _ = 1 := by rw [hA,Real.rpow_neg hN.le]; field_simp
  induction m generalizing u with
  | zero =>
    have := r 0 u (by simpa using hu)
    simpa [tot] using this
  | succ m ih =>
    by_cases z : Z u < N
    · have g (e : Bool) : N ≤ L^m*Z (e::u) := by
        refine hu.trans ?_
        rw [pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.g1 e u) (by positivity)
      have i1 := ih (true::u) (g true)
      have i2 := ih (false::u) (g false)
      rw [tot_succ,WW_succ,ite_eq_left z]; linarith
    · have := r (m+1) u (not_lt.1 z)
      rw [h.tot_zero _ _ (not_lt.1 z),add_zero]; exact this

lemma count_le (hd : 0 < d) (z : ph R c d = 0) :
    ∃ k, 0 < k ∧ ∀ N : ℝ, Z [] ≤ N → ∀ m, tot Z N m [] ≤ k*N^d := by
  obtain ⟨k1,p1,h1⟩ := h.J_low hd z
  obtain ⟨k2,p2,h2⟩ := h.U_up hd z
  have B0 := h.B1
  have z1 := h.Z1 []
  refine ⟨(4*B)^d/k1*k2,by positivity,fun N hN m => ?_⟩
  have N0 : 0 < N := by linarith
  have a := h.tot_le hd.le p1 h1 N0 rfl m [] (by nlinarith)
  have e : WW R d m [] = U R d m := by simp [WW,U]
  rw [e] at a
  have b := mul_le_mul_of_nonneg_left (h2 m) (show 0 ≤ (4*(B*N))^d/k1 by positivity)
  have f : (4*(B*N))^d = (4*B)^d*N^d := by
    rw [← mul_assoc,Real.mul_rpow (by positivity) N0.le]
  have : (4*(B*N))^d/k1*k2 = (4*B)^d/k1*k2*N^d := by rw [f]; ring
  linarith

lemma count_ge (hd : 0 < d) (z : ph R c d = 0) :
    ∃ k, 0 < k ∧ ∀ N : ℝ, Z [] < N → ∃ m0, ∀ m, m0 ≤ m → k*N^d ≤ tot Z N m [] := by
  obtain ⟨k1,p1,h1⟩ := h.U_low hd.le z
  obtain ⟨k2,p2,h2⟩ := h.U_up hd z
  have cd : 0 < c^(-d) := Real.rpow_pos_of_pos h.c0 _
  have z1 := h.Z1 []
  refine ⟨k1/(c^(-d)*k2)/2,by positivity,fun N hN => ?_⟩
  have N0 : 0 < N := by linarith
  obtain ⟨m0,hm⟩ := pow_unbounded_of_one_lt N h.L1
  refine ⟨m0+1,fun m hm' => ?_⟩
  have g : N ≤ L^m*Z [] := by
    have := pow_le_pow_right₀ h.L1.le (show m0 ≤ m by omega)
    nlinarith
  have a := h.tot_ge hd.le p2 h2 N0 rfl m [] g
  have e : WW R d m [] = U R d m := by simp [WW,U]
  rw [e] at a
  have b := mul_le_mul_of_nonneg_left (h1 m) (show 0 ≤ N^d/(c^(-d)*k2) by positivity)
  have one : 1 ≤ tot Z N m [] := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    rw [tot_succ,ite_eq_left hN]
    linarith [tot_nn (Z := Z) (N := N) n [true],tot_nn (Z := Z) (N := N) n [false]]
  have : k1/(c^(-d)*k2)/2*N^d = N^d/(c^(-d)*k2)*k1/2 := by ring
  linarith

end Sys
end Kol.Oa
#print axioms Kol.Oa.Sys.count_le
#print axioms Kol.Oa.Sys.count_ge
