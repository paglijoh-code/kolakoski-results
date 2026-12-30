import CrStop
import CrInfo

/-! critical-order, Theorem 3: the entropy formula, with the monotone defects K_a(n). -/
namespace Kol.Cr
open Kol.CX Kol.Dk Filter Topology
variable {t w u : List Bool} {k n f g j : ℕ} {N : ℝ}

/-- φ(x) = x log x. -/
noncomputable def ph (x : ℝ) : ℝ := x*Real.log x
/-- X_{j+1} for the chain with root w: the length after j+1 steps over its mean. -/
noncomputable def Xx (w : List Bool) (j : ℕ) (u : List Bool) : ℝ := zz u/(zz w*(3/2)^j)
/-- m_a. -/
noncomputable def mm (w : List Bool) : ℝ := zz w*(2/3)
/-- K_a(n) = E φ(X_τ), where τ is the first j with Y_j ≥ n+3. -/
noncomputable def KK (a : Option Bool) (n : ℕ) : ℝ :=
  St (Up ((n:ℝ)+3)) (fun j u => ph (Xx (rt a) j u)) n 0 (rt a)

lemma mm_pos (w : List Bool) : 0 < mm w := mul_pos (zz_pos w) (by norm_num)
lemma Xx_pos (w : List Bool) (j : ℕ) (u : List Bool) : 0 < Xx w j u :=
  div_pos (zz_pos u) (mul_pos (zz_pos w) (by positivity))

lemma Mm_X (w : List Bool) (j : ℕ) (u : List Bool) : Mm j u = mm w*Xx w j u := by
  have h := (zz_pos w).ne'
  unfold Mm mm Xx
  rw [pow_succ,show (2/3:ℝ)^j = ((3/2)^j)⁻¹ by rw [← inv_pow]; norm_num]
  field_simp

lemma Xx_mean (w : List Bool) (j : ℕ) (u : List Bool) :
    Xx w (j+1) (Pd true u)+Xx w (j+1) (Pd false u) = 2*Xx w j u := by
  have := Mm_mean j u
  simp only [Mm_X w] at this
  have h := (mm_pos w).ne'
  apply mul_left_cancel₀ h; linarith

lemma Xx_root (w : List Bool) : Xx w 0 w = 1 := by unfold Xx; simp [(zz_pos w).ne']

/-- φ(X_j) is a submartingale. -/
lemma ph_sub (w : List Bool) (j : ℕ) (u : List Bool) : 2*ph (Xx w j u) ≤
    ph (Xx w (j+1) (Pd true u))+ph (Xx w (j+1) (Pd false u)) := by
  have h := Real.convexOn_mul_log.2 (Xx_pos w (j+1) (Pd true u)).le (Xx_pos w (j+1) (Pd false u)).le
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1/2*Xx w (j+1) (Pd true u)+1/2*Xx w (j+1) (Pd false u) = Xx w j u := by
    linarith [Xx_mean w j u]
  rw [e] at h; unfold ph; linarith

/-- The two bounds at the stopping time. -/
lemma at_stop (w : List Bool) (j : ℕ) (u : List Bool) (h1 : N ≤ zz u) (h2 : yy u < N) :
    (Real.log N-Real.log (mm w)+Real.log (3/2)/2)*Mm j u-mm w*ph (Xx w j u) ≤
      Real.log (3/2)*(3*N*(2/3)^(j+1)+j*Mm j u) ∧
    Real.log (3/2)*(3*N*(2/3)^(j+1)+j*Mm j u) ≤
    (Real.log N+Real.log 2-Real.log (mm w)+2*Real.log (3/2))*Mm j u-mm w*ph (Xx w j u) := by
  have N0 : 0 < N := (yy_pos u).trans h2
  have y0 := zz_pos u
  have y2 : zz u < 2*N := (zz_lt u).trans (by linarith)
  have L0 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have M0 : 0 < Mm j u := mul_pos y0 (by positivity)
  have l1 : Real.log N ≤ Real.log (zz u) := Real.log_le_log N0 h1
  have l2 : Real.log (zz u) ≤ Real.log N+Real.log 2 := by
    rw [add_comm,← Real.log_mul (by norm_num) N0.ne']; exact Real.log_le_log y0 y2.le
  have e : Real.log (zz u) = Real.log (Xx w j u)+Real.log (mm w)+(j+1)*Real.log (3/2) := by
    have : zz u = Xx w j u*mm w*(3/2)^(j+1) := by
      have := Mm_X w j u
      rw [mul_comm (Xx w j u),← this,Mm,mul_assoc,← mul_pow]; norm_num
    rw [this,Real.log_mul (mul_pos (Xx_pos w j u) (mm_pos w)).ne' (by positivity),
      Real.log_mul (Xx_pos w j u).ne' (mm_pos w).ne',Real.log_pow]
    push_cast; ring
  have p : mm w*ph (Xx w j u) = Mm j u*Real.log (Xx w j u) := by rw [Mm_X w]; unfold ph; ring
  have a1 : 3*N*(2/3)^(j+1) ≤ 3*Mm j u := by
    unfold Mm; nlinarith [show (0:ℝ) < (2/3)^(j+1) by positivity]
  have a2 : 3/2*Mm j u ≤ 3*N*(2/3)^(j+1) := by
    unfold Mm; nlinarith [show (0:ℝ) < (2/3)^(j+1) by positivity]
  have b1 := mul_le_mul_of_nonneg_left l1 M0.le
  have b2 := mul_le_mul_of_nonneg_left l2 M0.le
  have c1 := mul_le_mul_of_nonneg_left a1 L0.le
  have c2 := mul_le_mul_of_nonneg_left a2 L0.le
  rw [p]
  rw [e] at b1 b2
  constructor <;> linarith

/-- (4.3) for one root: C_a(n) up to a bounded term. -/
theorem formula_43 (w : List Bool) (n f : ℕ) (h1 : yy w < (n:ℝ)+3) (h2 : (n:ℝ)+3 ≤ zz w+f) :
    ∃ C : ℝ, HasSum (fun k => (2/3:ℝ)^k*Ew Pd k (fun u => min (n:ℝ) (u.length+1)) w) C ∧
      mm w*(Real.log ((n:ℝ)+3)-St (Up ((n:ℝ)+3)) (fun j u => ph (Xx w j u)) f 0 w-Real.log (mm w)
        +Real.log (3/2)/2) ≤ Real.log (3/2)*(C-(yy w-9)) ∧
      Real.log (3/2)*(C-(yy w-9)) ≤
      mm w*(Real.log ((n:ℝ)+3)-St (Up ((n:ℝ)+3)) (fun j u => ph (Xx w j u)) f 0 w-Real.log (mm w)
        +Real.log 2+2*Real.log (3/2)) := by
  set N : ℝ := (n:ℝ)+3
  have h := later f 0 w h2
  have v : min N (yy w) = yy w := min_eq_right h1.le
  have g : HasSum (fun k => (2/3:ℝ)^k*Ew Pd k (fun u => min N (yy u)) w)
      (yy w+St (Up N) (fun j w => 3*N*(2/3)^(j+1)+j*Mm j w) f 0 w) := by
    rw [← hasSum_nat_add_iff' 1]
    convert h using 1
    · funext k; simp only [Ew]; ring
    · rw [Finset.sum_range_one]; simp only [Ew,v]; push_cast; ring
  have t := (hasSum_geometric_of_lt_one (r := (2/3:ℝ)) (by norm_num) (by norm_num)).mul_left 3
  refine ⟨_,(g.sub t).congr_fun fun k => ?_,?_⟩
  · have : (fun u : List Bool => min (n:ℝ) (u.length+1)) = fun u => min N (yy u)+-3 := by
      funext u
      rw [← min_add_add_right]; unfold yy N; ring_nf
    rw [this,Ew_add,Ew_const]; ring
  · have m1 : St (Up N) Mm f 0 w = mm w := by rw [St_mean Mm_mean]; unfold Mm mm; ring
    have lo := St_mono (N := N) (F := fun j u => (Real.log N-Real.log (mm w)+Real.log (3/2)/2)*Mm j u+
        -mm w*ph (Xx w j u)) (G := fun j u => Real.log (3/2)*(3*N*(2/3)^(j+1)+j*Mm j u)+0*Mm j u)
      (fun j u a b => by have := (at_stop w j u a b).1; linarith) f 0 w h2 h1
    have hi := St_mono (N := N) (G := fun j u => (Real.log N+Real.log 2-Real.log (mm w)+
        2*Real.log (3/2))*Mm j u+-mm w*ph (Xx w j u))
      (F := fun j u => Real.log (3/2)*(3*N*(2/3)^(j+1)+j*Mm j u)+0*Mm j u)
      (fun j u a b => by have := (at_stop w j u a b).2; linarith) f 0 w h2 h1
    rw [St_lin,St_lin (F := fun j u => 3*N*(2/3)^(j+1)+j*Mm j u),m1] at lo
    rw [St_lin (F := fun j u => 3*N*(2/3)^(j+1)+j*Mm j u),St_lin,m1] at hi
    constructor <;> linarith

end Kol.Cr
