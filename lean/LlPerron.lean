import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecificLimits.Basic

/-! limit-laws, Section 4.2: a positive matrix contracts the quotients of nonnegative vectors, with a
rate that does not depend on the vectors. -/
namespace Kol.Ll
open Matrix Finset

variable {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} {L : Set ι} {b θ : ℝ} {u v : ι → ℝ}

/-- u lies between m·v and m·(1+θ)·v for some m. -/
def Rt (θ : ℝ) (u v : ι → ℝ) : Prop := ∃ m : ℝ, 0 < m ∧ ∀ w, m*v w ≤ u w ∧ u w ≤ m*(1+θ)*v w

/-- Entries between 1 and b on L. -/
structure Pos (B : Matrix ι ι ℝ) (L : Set ι) (b : ℝ) : Prop where
  one : 1 ≤ b
  low : ∀ w ∈ L, ∀ w' ∈ L, 1 ≤ B w w'
  up : ∀ w w', B w w' ≤ b

/-- A nonnegative vector supported on L. -/
def Sup (L : Set ι) (u : ι → ℝ) : Prop := (∀ w, 0 ≤ u w) ∧ ∀ w ∉ L, u w = 0

lemma Pos.bounds (h : Pos B L b) (hu : Sup L u) {w' : ι} (hw : w' ∈ L) :
    ∑ w, u w ≤ (u ᵥ* B) w' ∧ (u ᵥ* B) w' ≤ b*∑ w, u w := by
  constructor
  · refine Finset.sum_le_sum fun w _ => ?_
    by_cases k : w ∈ L
    · exact le_mul_of_one_le_right (hu.1 w) (h.low w k w' hw)
    · rw [hu.2 w k,zero_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (h.up w w') (hu.1 w)

/-- The first step: the quotients are bounded. -/
lemma Pos.first (h : Pos B L b) (hu : Sup L u) (hv : Sup L v) (su : 0 < ∑ w, u w)
    (sv : 0 < ∑ w, v w) (zu : ∀ w ∉ L, (u ᵥ* B) w = 0) (zv : ∀ w ∉ L, (v ᵥ* B) w = 0) :
    Rt (b^2-1) (u ᵥ* B) (v ᵥ* B) := by
  have b0 : 0 < b := zero_lt_one.trans_le h.one
  set s := ∑ w, u w
  set t := ∑ w, v w
  refine ⟨s/(b*t),by positivity,fun w => ?_⟩
  by_cases k : w ∈ L
  · obtain ⟨a1,a2⟩ := h.bounds hu k
    obtain ⟨c1,c2⟩ := h.bounds hv k
    constructor
    · refine le_trans ?_ a1
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left c2 su.le
    · refine a2.trans ?_
      have e : s/(b*t)*(1+(b^2-1)) = b*s/t := by field_simp; ring
      rw [e,div_mul_eq_mul_div,le_div_iff₀ sv]
      exact mul_le_mul_of_nonneg_left c1 (by positivity)
  · rw [zu w k,zv w k]; simp

/-- Every further step shrinks the excess by the factor 1 − 1/b. -/
lemma Pos.step (h : Pos B L b) (hu : Sup L u) (hv : Sup L v) (sv : 0 < ∑ w, v w)
    (zu : ∀ w ∉ L, (u ᵥ* B) w = 0) (zv : ∀ w ∉ L, (v ᵥ* B) w = 0) (t0 : 0 ≤ θ) (r : Rt θ u v) :
    Rt ((1-1/b)*θ) (u ᵥ* B) (v ᵥ* B) := by
  obtain ⟨m,m0,r⟩ := r
  have b0 : 0 < b := zero_lt_one.trans_le h.one
  set s := ∑ w, u w with hs
  set t := ∑ w, v w with ht
  have g1 : Sup L (u - m • v) := ⟨fun w => by have := (r w).1; simp; linarith,
    fun w k => by simp [hu.2 w k,hv.2 w k]⟩
  have g2 : Sup L ((m*(1+θ)) • v - u) := ⟨fun w => by have := (r w).2; simp; linarith,
    fun w k => by simp [hu.2 w k,hv.2 w k]⟩
  have s1 : ∑ w, (u - m • v) w = s-m*t := by
    simp [Finset.sum_sub_distrib,Finset.mul_sum,hs,ht]
  have s2 : ∑ w, ((m*(1+θ)) • v - u) w = m*(1+θ)*t-s := by
    simp [Finset.sum_sub_distrib,Finset.mul_sum,hs,ht]
  have p1 : 0 ≤ s-m*t := s1 ▸ Finset.sum_nonneg fun w _ => g1.1 w
  have p2 : 0 ≤ m*(1+θ)*t-s := s2 ▸ Finset.sum_nonneg fun w _ => g2.1 w
  set α := (s-m*t)/t with hα
  have α0 : 0 ≤ α := div_nonneg p1 sv.le
  have eα : α*t = s-m*t := div_mul_cancel₀ _ sv.ne'
  have b1 : 0 ≤ 1-1/b := by rw [sub_nonneg,div_le_one b0]; exact h.one
  refine ⟨m+α/b,by positivity,fun w => ?_⟩
  by_cases k : w ∈ L
  · have a1 := (h.bounds g1 k).1
    have a2 := (h.bounds g2 k).1
    have c := (h.bounds hv k).2
    have c0 : 0 ≤ (v ᵥ* B) w := sv.le.trans (h.bounds hv k).1
    rw [s1,sub_vecMul,smul_vecMul] at a1
    rw [s2,sub_vecMul,smul_vecMul] at a2
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at a1 a2
    set x := (v ᵥ* B) w
    have q : x/b ≤ t := by rwa [div_le_iff₀ b0,mul_comm]
    have q1 : α*(x/b) ≤ s-m*t := eα ▸ mul_le_mul_of_nonneg_left q α0
    have n : 0 ≤ m*θ-α := by
      by_contra! n
      have := mul_neg_of_neg_of_pos n sv
      linarith [show (m*θ-α)*t = m*(1+θ)*t-s by rw [sub_mul,eα]; ring]
    have q2 : (m*θ-α)*(x/b) ≤ m*(1+θ)*t-s := by
      refine (mul_le_mul_of_nonneg_left q n).trans_eq ?_
      rw [sub_mul,eα]; ring
    constructor
    · calc (m+α/b)*x = m*x+α*(x/b) := by ring
        _ ≤ _ := by linarith
    · have z : 0 ≤ α/b*((1-1/b)*θ)*x := by positivity
      calc (u ᵥ* B) w ≤ m*(1+θ)*x-(m*θ-α)*(x/b) := by linarith
        _ = (m+α/b*1+m*((1-1/b)*θ))*x := by ring
        _ ≤ (m+α/b)*(1+(1-1/b)*θ)*x := by linarith [show (m+α/b)*(1+(1-1/b)*θ)*x =
            (m+α/b*1+m*((1-1/b)*θ))*x+α/b*((1-1/b)*θ)*x by ring]
  · rw [zu w k,zv w k]; simp

omit [Fintype ι] in
lemma Rt.unscale {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (r : Rt θ (c • u) (d • v)) : Rt θ u v := by
  obtain ⟨m,m0,r⟩ := r
  refine ⟨m*d/c,by positivity,fun w => ?_⟩
  obtain ⟨a,e⟩ := r w
  simp only [Pi.smul_apply,smul_eq_mul] at a e
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hc]; linarith
  · rw [show m*d/c*(1+θ)*v w = m*(1+θ)*(d*v w)/c by ring,le_div_iff₀ hc]; linarith

lemma Rt.close (r : Rt θ u v) (hv : ∀ w, 0 ≤ v w) (su : ∑ w, u w = 1) (sv : ∑ w, v w = 1)
    (t0 : 0 ≤ θ) (w : ι) : |u w-v w| ≤ θ := by
  obtain ⟨m,m0,r⟩ := r
  have a1 : m ≤ 1 := by
    have := Finset.sum_le_sum fun w (_ : w ∈ univ) => (r w).1
    rwa [← Finset.mul_sum,su,sv,mul_one] at this
  have a2 : 1 ≤ m*(1+θ) := by
    have := Finset.sum_le_sum fun w (_ : w ∈ univ) => (r w).2
    rwa [← Finset.mul_sum,su,sv,mul_one] at this
  have v1 : v w ≤ 1 := sv ▸ Finset.single_le_sum (fun w _ => hv w) (mem_univ w)
  have v0 := hv w
  have e : m*θ ≤ θ := mul_le_of_le_one_left t0 a1
  obtain ⟨b1,b2⟩ := r w
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 v1)]
  · nlinarith [mul_nonneg t0 (sub_nonneg.2 v1),mul_nonneg (sub_nonneg.2 e) v0,
      mul_nonneg (sub_nonneg.2 a1) v0]

/-- A map whose vectors are transformed by a positive matrix contracts all of them to one point,
with one rate for all. -/
theorem contract {X : Type*} {V : Set X} {F : X → X} {f : X → ι → ℝ} {c : X → ℝ}
    (h : Pos B L b) (hF : ∀ x ∈ V, F x ∈ V) (hf : ∀ x ∈ V, Sup L (f x))
    (h1 : ∀ x ∈ V, ∑ w, f x w = 1) (c0 : ∀ x ∈ V, 0 < c x)
    (hB : ∀ x ∈ V, f x ᵥ* B = c x • f (F x)) (j : ℕ) {x y : X} (hx : x ∈ V) (hy : y ∈ V) (w : ι) :
    |f (F^[j+1] x) w-f (F^[j+1] y) w| ≤ (1-1/b)^j*(b^2-1) := by
  have b0 : 0 < b := zero_lt_one.trans_le h.one
  have b1 : 0 ≤ 1-1/b := by rw [sub_nonneg,div_le_one b0]; exact h.one
  have b2 : 0 ≤ b^2-1 := by nlinarith [h.one]
  have it (j : ℕ) {x : X} (hx : x ∈ V) : F^[j] x ∈ V := by
    induction j with
    | zero => exact hx
    | succ j ih => rw [Function.iterate_succ_apply']; exact hF _ ih
  have z {x : X} (hx : x ∈ V) : ∀ w ∉ L, (f x ᵥ* B) w = 0 := fun w k => by
    rw [hB x hx,Pi.smul_apply,(hf _ (hF x hx)).2 w k,smul_zero]
  have s {x : X} (hx : x ∈ V) : 0 < ∑ w, f x w := by rw [h1 x hx]; exact one_pos
  have key : Rt ((1-1/b)^j*(b^2-1)) (f (F^[j+1] x)) (f (F^[j+1] y)) := by
    induction j with
    | zero =>
      have r := h.first (hf x hx) (hf y hy) (s hx) (s hy) (z hx) (z hy)
      rw [hB x hx,hB y hy] at r
      rw [pow_zero,one_mul]
      exact r.unscale (c0 x hx) (c0 y hy)
    | succ j ih =>
      have X := it (j+1) hx
      have Y := it (j+1) hy
      have r := h.step (hf _ X) (hf _ Y) (s Y) (z X) (z Y) (by positivity) ih
      rw [hB _ X,hB _ Y] at r
      rw [Function.iterate_succ_apply' F (j+1),Function.iterate_succ_apply' F (j+1),pow_succ',
        mul_assoc]
      exact r.unscale (c0 _ X) (c0 _ Y)
  exact key.close (hf _ (it _ hy)).1 (h1 _ (it _ hx)) (h1 _ (it _ hy)) (by positivity) w

end Kol.Ll
#print axioms Kol.Ll.contract
