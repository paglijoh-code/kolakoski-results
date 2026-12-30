import SlPath
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! structure/split-lifts, "A test on any infinite sequence of minimal lifts": the forbidden
distances. -/
namespace Kol.Sl
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Band
open Kol.FS (Ms)
open Kol.OM (Lg Fr)
open Kol.TT (Xs)
open Filter

variable {a d : ℕ}

lemma mm_top (B : ℝ) : ∃ J, ∀ j ≥ J, B ≤ mm j := by
  obtain ⟨J,h⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 4/3 by norm_num)).eventually_ge_atTop B)
  exact ⟨J,fun j hj => by have := h j hj; have := mm_ge j; linarith⟩

variable (ha : 3 ≤ a) (gr : Growing a d) (unb : ∀ N, ∃ t ≥ N, Ht a d t)
include ha gr unb

/-- The overlap of neighbouring bands contains the expansion of a triple. -/
theorem overlap_room : ∃ q ≥ 1, ∀ i, L a (q+i)+mm i ≤ R a d (q+i-1) := by
  obtain ⟨N,h⟩ := gr 3
  have h := h N le_rfl
  refine ⟨N+1,by omega,fun i => ?_⟩
  have t := triple ha unb (j := N+1) (x := L a (N+1)) le_rfl
    (h.trans (Rmono a d (Nat.le_succ N))) i
  have l := (inside (d := d) (j := N+1) (x := L a (N+1)) (z := R a d (N+1)) le_rfl le_rfl i).1
  have r := (inside (d := d) (j := N) (x := L a N) (z := L a (N+1)+3) le_rfl h i).2
  rw [show N+1+i-1 = N+i by omega]
  have := P_iter_mono i (Nat.le_add_right (L a (N+1)) 3)
  omega

variable {Y : ℕ → Ms FC.Yh} (dY : ∀ h, D (Y (h+1)) = Y h) {M h₀ : ℕ} (T : Tame Y M h₀)
  (o : FC.Yh ≠ Xs)
include dY T o

/-- **Second exclusion, distances.** Two late occurrences `x < y` of words of one phase, with `x`
in the band of age `j`, have `|y-P(x)| ≥ c·m_j`. -/
theorem distance {n s : ℕ} (hs : h₀ ≤ s) (big : M*2^s < n/3) :
    ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ x ≥ N, ∀ y > x, seg x (x+n) ∈ Lg (Y s).1 → seg y (y+n) ∈ Lg (Y s).1 →
      ∃ j, (L a j ≤ x ∧ x+n ≤ R a d j ∧ x < L a (j+1)) ∧ c*mm j ≤ |(y:ℝ)-P x| := by
  obtain ⟨q,q1,room⟩ := overlap_room ha gr unb
  obtain ⟨N,hN⟩ := unique_late ha gr unb dY T o hs big
  obtain ⟨J,hJ⟩ := mm_top (2^(q+1)*n)
  refine ⟨1/2^(q+1),by positivity,N+L a (J+q),fun x hx y xy mx my => ?_⟩
  obtain ⟨j,⟨l,r⟩,ux⟩ := hN x (by omega) mx
  obtain ⟨j',⟨l',r'⟩,uy⟩ := hN y (by omega) my
  have up {z i : ℕ} (r : z+n ≤ R a d i) (u : ∀ b, L a b ≤ z ∧ z+n ≤ R a d b → b = i) :
      z < L a (i+1) := by
    by_contra c
    have := u (i+1) ⟨by omega,r.trans (Rmono a d (Nat.le_succ i))⟩
    omega
  have dn {z i : ℕ} (i1 : 1 ≤ i) (l : L a i ≤ z)
      (u : ∀ b, L a b ≤ z ∧ z+n ≤ R a d b → b = i) : R a d (i-1) < z+n := by
    by_contra c
    have := u (i-1) ⟨(Lmono ha (Nat.sub_le i 1)).trans l,by omega⟩
    omega
  have x1 := up r ux
  have y1 := up r' uy
  have jJ : J+q ≤ j := by
    by_contra c
    have := Lmono ha (show j+1 ≤ J+q by omega)
    omega
  refine ⟨j,⟨l,r,x1⟩,?_⟩
  have jj : j ≤ j' := by
    by_contra c
    have := Lmono ha (show j'+1 ≤ j by omega)
    omega
  have ne : j' ≠ j+1 := by
    rintro rfl
    exact no_consecutive ha gr unb dY T o hs big ⟨l,r,mx⟩ ⟨l',r',my⟩
  have step (i : ℕ) : L a (i+1)+1 = P (L a i) := by
    rw [Ls]; exact left_succ (by have := LL ha i; omega)
  have key : ∃ i ≥ j, (R a d (i-1):ℝ)-L a i-n ≤ |(y:ℝ)-P x| := by
    rcases jj.eq_or_lt with e | e
    · subst e
      refine ⟨j,le_rfl,?_⟩
      have h1 := dn (by omega) l ux
      have h2 := step j
      have h4 : P (L a j)+(x-L a j) ≤ P x := by
        have := FS.P_step_ge l
        omega
      have h5 : R a d (j-1)+y ≤ P x+n+L a j := by omega
      have h6 : (R a d (j-1):ℝ)+y ≤ P x+n+L a j := by exact_mod_cast h5
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · refine ⟨j+2,by omega,?_⟩
      have h1 := dn (by omega) l' uy
      have h2 := Rmono a d (show j+2-1 ≤ j'-1 by omega)
      have h3 := step (j+1)
      have h4 := P_mono (show x ≤ L a (j+1)-1 by omega)
      have h5 : P (L a (j+1)-1)+1 ≤ P (L a (j+1)) := by
        have := FS.P_step_ge (show L a (j+1)-1 ≤ L a (j+1) by omega)
        omega
      have h6 : R a d (j+2-1)+P x ≤ y+n+L a (j+2) := by
        rw [show j+1+1 = j+2 from rfl] at h3
        omega
      have h7 : (R a d (j+2-1):ℝ)+P x ≤ y+n+L a (j+2) := by exact_mod_cast h6
      exact le_trans (by linarith) (le_abs_self _)
  obtain ⟨i,ij,hi⟩ := key
  have g := room (i-q)
  rw [show q+(i-q) = i by omega] at g
  have g : (L a i:ℝ)+mm (i-q) ≤ R a d (i-1) := by exact_mod_cast g
  have b := mm_add (i-q) q
  rw [show i-q+q = i by omega] at b
  have b : (mm j:ℝ) ≤ 2^q*mm (i-q) := by exact_mod_cast (mm_mono ij).trans b
  have c := hJ j (by omega)
  have p : (0:ℝ) < 2^q := by positivity
  rw [pow_succ] at c ⊢
  have b' : (mm j:ℝ)/2^q ≤ mm (i-q) := by rw [div_le_iff₀ p]; linarith
  have c' : (n:ℝ) ≤ mm j/2^q/2 := by
    rw [div_div,le_div_iff₀ (by positivity)]; linarith
  have : 1/(2^q*2)*(mm j:ℝ) = mm j/2^q/2 := by field_simp
  rw [this]
  linarith

omit ha gr unb dY T o in
/-- A linear lower bound for expansions gives the exponential growth of `m_i`. -/
theorem mm_exp {κ K : ℝ} (k1 : 1 < κ) (lo : ∀ x n : ℕ, κ*n-K ≤ (P (x+n):ℝ)-P x) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, c*κ^j ≤ mm j := by
  obtain ⟨J,hJ⟩ := mm_top (K/(κ-1)+1)
  have F : κ*(K/(κ-1))-K = K/(κ-1) := by
    have : κ-1 ≠ 0 := by linarith
    field_simp; ring
  have step (i : ℕ) : κ*mm i-K ≤ mm (i+1) := by
    obtain ⟨N,h⟩ := mm_late i
    obtain ⟨x,hx,e⟩ := mm_attained (i+1) N
    have h := h x hx
    have m := P_iter_mono i (Nat.le_add_right x 3)
    have l := lo (P^[i] x) (P^[i] (x+3)-P^[i] x)
    rw [Nat.add_sub_cancel' m] at l
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
    rw [← e,Nat.cast_sub (P_mono m)]
    refine le_trans ?_ l
    have : (mm i:ℝ) ≤ (P^[i] (x+3)-P^[i] x : ℕ) := by exact_mod_cast h
    nlinarith
  have big (i : ℕ) : K/(κ-1)+κ^i ≤ mm (J+i) := by
    induction i with
    | zero => rw [pow_zero]; exact hJ J le_rfl
    | succ i ih =>
      have := step (J+i)
      have : κ*(K/(κ-1)+κ^i) ≤ κ*mm (J+i) := mul_le_mul_of_nonneg_left ih (by linarith)
      rw [← Nat.add_assoc,pow_succ]
      linarith
  have K0 : 0 ≤ K := by have := lo 0 0; norm_num at this; exact this
  have F0 : 0 ≤ K/(κ-1) := div_nonneg K0 (by linarith)
  have k0 : 0 < κ := by linarith
  refine ⟨1/κ^J,by positivity,fun j => ?_⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  rcases le_total J j with l | l
  · have := big (j-J)
    rw [Nat.add_sub_cancel' l] at this
    calc κ^j = κ^J*κ^(j-J) := by rw [← pow_add,Nat.add_sub_cancel' l]
      _ ≤ κ^J*mm j := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have := mm_two j
    have m : (1:ℝ) ≤ mm j := by exact_mod_cast (show 1 ≤ mm j by omega)
    calc κ^j ≤ κ^J := pow_le_pow_right₀ k1.le l
      _ ≤ κ^J*mm j := le_mul_of_one_le_right (by positivity) m

omit gr unb dY T o in
/-- A linear upper bound for expansions gives the exponential growth of the left band ends. -/
theorem left_exp {β K : ℝ} (b1 : 1 < β) (K0 : 0 ≤ K) (up : ∀ x : ℕ, (P x:ℝ) ≤ β*x+K) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, (L a j:ℝ) ≤ C*β^j := by
  have F : β*(K/(β-1)) = K+K/(β-1) := by
    have : β-1 ≠ 0 := by linarith
    field_simp; ring
  have F0 : 0 ≤ K/(β-1) := div_nonneg K0 (by linarith)
  have a0 : (3:ℝ) ≤ a := by exact_mod_cast ha
  have key (j : ℕ) : (L a j:ℝ)+K/(β-1) ≤ (a+K/(β-1))*β^j := by
    induction j with
    | zero => simp [L]
    | succ j ih =>
      have h : (L a (j+1):ℝ) ≤ P (L a j) := by
        rw [Ls]; exact_mod_cast Nat.sub_le _ _
      have := up (L a j)
      have : β*((L a j:ℝ)+K/(β-1)) ≤ β*((a+K/(β-1))*β^j) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      rw [pow_succ]
      linarith
  exact ⟨a+K/(β-1),by linarith,fun j => by have := key j; linarith⟩

/-- **Distances as a power of the start.** Linear bounds with slopes `κ` and `β` for actual
expansions give the exponent `log κ/log β`. -/
theorem distance_pow {n s : ℕ} (hs : h₀ ≤ s) (big : M*2^s < n/3) {κ β K : ℝ} (k1 : 1 < κ)
    (b1 : 1 < β) (lo : ∀ x n : ℕ, κ*n-K ≤ (P (x+n):ℝ)-P x) (up : ∀ x : ℕ, (P x:ℝ) ≤ β*x+K) :
    ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ x ≥ N, ∀ y > x, seg x (x+n) ∈ Lg (Y s).1 → seg y (y+n) ∈ Lg (Y s).1 →
      c*(x:ℝ)^(Real.log κ/Real.log β) ≤ |(y:ℝ)-P x| := by
  have K0 : 0 ≤ K := by have := lo 0 0; norm_num at this; exact this
  obtain ⟨c,c0,N,h⟩ := distance ha gr unb dY T o hs big
  obtain ⟨c1,c10,h1⟩ := mm_exp k1 lo
  obtain ⟨C,C0,h2⟩ := left_exp ha b1 K0 up
  have k0 : 0 < κ := by linarith
  have b0 : 0 < β := by linarith
  set α := Real.log κ/Real.log β with hα
  have α0 : 0 ≤ α := div_nonneg (Real.log_nonneg k1.le) (Real.log_nonneg b1.le)
  have e : β^α = κ := by
    rw [Real.rpow_def_of_pos b0,hα,mul_div_cancel₀ _ (Real.log_pos b1).ne',Real.exp_log k0]
  have p : 0 < (C*β)^α := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨c*c1/(C*β)^α,by positivity,N,fun x hx y xy mx my => ?_⟩
  obtain ⟨j,⟨-,-,l⟩,g⟩ := h x hx y xy mx my
  refine le_trans ?_ g
  have q : (x:ℝ) ≤ C*β*β^j := by
    have a : (x:ℝ) ≤ L a (j+1) := by exact_mod_cast l.le
    have := h2 (j+1)
    rw [pow_succ] at this
    linarith
  have r : (x:ℝ)^α ≤ (C*β)^α*κ^j := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg x) q α0).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast β j,← Real.rpow_mul b0.le,
      mul_comm (j:ℝ) α,Real.rpow_mul b0.le,e,Real.rpow_natCast]
  calc c*c1/(C*β)^α*(x:ℝ)^α ≤ c*c1/(C*β)^α*((C*β)^α*κ^j) :=
        mul_le_mul_of_nonneg_left r (by positivity)
    _ = c*(c1*κ^j) := by field_simp
    _ ≤ c*mm j := mul_le_mul_of_nonneg_left (h1 j) c0.le

/-- The elementary exponent `log(4/3)/log(5/3)`. -/
theorem distance_elementary {n s : ℕ} (hs : h₀ ≤ s) (big : M*2^s < n/3) :
    ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ x ≥ N, ∀ y > x, seg x (x+n) ∈ Lg (Y s).1 → seg y (y+n) ∈ Lg (Y s).1 →
      c*(x:ℝ)^(Real.log (4/3)/Real.log (5/3)) ≤ |(y:ℝ)-P x| :=
  distance_pow ha gr unb dY T o hs big (K := 2/3) (by norm_num) (by norm_num)
    (fun x n => by
      have := P_growth (Nat.le_add_right x n)
      have m := P_mono (Nat.le_add_right x n)
      have : 4*n+3*P x ≤ 3*P (x+n)+2 := by omega
      have : (4*n+3*P x:ℝ) ≤ 3*P (x+n)+2 := by exact_mod_cast this
      linarith)
    (fun x => by
      have a := P_eq_add (Nat.zero_le x)
      have b := valsum_eq (seg 0 x)
      have c := count_false_seg 0 x
      have e := OM.length_count (seg 0 x)
      rw [length_seg] at e b
      rw [Nat.zero_add] at c
      have z : P 0 = 0 := by decide
      have : 3*P x ≤ 5*x+2 := by omega
      have : (3*P x:ℝ) ≤ 5*x+2 := by exact_mod_cast this
      linarith)

end Kol.Sl
