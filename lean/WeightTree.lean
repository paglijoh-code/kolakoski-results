import WeightBase

/-! The tree of children and the weighted count of lost roots
(results/returns/weighted-starts). -/
namespace Kol.Weight
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages Filter
variable {h i j m n t u v w x y z M X : ℕ} {E D : Set ℕ} {a A B : ℝ}

/-- Every sufficiently long factor has mean letter at least `a`. -/
def Mean (a : ℝ) := ∃ n₀ : ℕ, ∀ x n : ℕ, n₀ ≤ n → a*n ≤ (P (x+n) : ℝ)-P x

/-- The row of a cut: `u i ≤ y < u (i+1)`. -/
def row (y : ℕ) := Nat.findGreatest (fun i => Kol.u i ≤ y) y

lemma u_next (i : ℕ) : Kol.u (i+1) = P (Kol.u i) := Function.iterate_succ_apply' _ _ _

lemma u_big (i : ℕ) : i+2 ≤ Kol.u i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [u_next]
    have := PR.P_gt (show 2 ≤ Kol.u i by omega)
    omega

lemma u_mono : StrictMono Kol.u := strictMono_nat_of_lt_succ fun i => by
  rw [u_next]
  exact PR.P_gt (by have := u_big i; omega)

lemma row_spec (hy : 2 ≤ y) : Kol.u (row y) ≤ y ∧ y < Kol.u (row y+1) := by
  have h0 : Kol.u 0 ≤ y := hy
  refine ⟨Nat.findGreatest_spec (P := fun i => Kol.u i ≤ y) (Nat.zero_le y) h0,?_⟩
  by_contra! c
  have := u_big (row y+1)
  have : row y+1 ≤ row y :=
    Nat.le_findGreatest (P := fun i => Kol.u i ≤ y) (by omega) c
  omega

lemma row_eq (l : Kol.u i ≤ y) (r : y < Kol.u (i+1)) : row y = i := by
  have := u_big i
  obtain ⟨h1,h2⟩ := row_spec (show 2 ≤ y by omega)
  have a := u_mono.lt_iff_lt.mp (h1.trans_lt r)
  have b := u_mono.lt_iff_lt.mp (l.trans_lt h2)
  omega

lemma row_mono (hx : 2 ≤ x) (xy : x ≤ y) : row x ≤ row y := by
  have h1 := row_spec hx
  have h2 := row_spec (hx.trans xy)
  have := u_mono.lt_iff_lt.mp (h1.1.trans_lt (xy.trans_lt h2.2))
  omega

/-- The weight `A^(-i)` of a cut in row `i`; cuts 0 and 1 lie in no row. -/
noncomputable def wt (A : ℝ) (y : ℕ) : ℝ := if 2 ≤ y then A⁻¹^row y else 0

/-- `W_A(D)` is finite. -/
def Light (A : ℝ) (D : Set ℕ) := Summable (D.indicator (wt A))

lemma wt_nonneg (hA : 1 < A) (y : ℕ) : 0 ≤ wt A y := by
  unfold wt; split_ifs <;> positivity

lemma wt_pos (hA : 1 < A) (hy : 2 ≤ y) : 0 < wt A y := by
  rw [wt,ite_eq_left hy]; positivity

lemma wt_anti (hA : 1 < A) (hx : 2 ≤ x) (xy : x ≤ y) : wt A y ≤ wt A x := by
  rw [wt,wt,ite_eq_left hx,ite_eq_left (hx.trans xy)]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hA.le) (row_mono hx xy)

lemma ind_nonneg (hA : 1 < A) (D : Set ℕ) (y : ℕ) : 0 ≤ D.indicator (wt A) y :=
  Set.indicator_nonneg (fun y _ => wt_nonneg hA y) y

lemma Light.mono (hA : 1 < A) (h : Light A D) (s : E ⊆ D) : Light A E :=
  h.of_nonneg_of_le (ind_nonneg hA E)
    fun y => Set.indicator_le_indicator_of_subset s (fun y => wt_nonneg hA y) y

lemma light_finite (A : ℝ) (h : D.Finite) : Light A D :=
  summable_of_hasFiniteSupport (h.subset Set.support_indicator_subset)

lemma Light.union (hA : 1 < A) (h : Light A D) (g : Light A E) : Light A (D ∪ E) := by
  refine (h.add g).of_nonneg_of_le (ind_nonneg hA _) fun y => ?_
  have h1 := ind_nonneg hA D y
  have h2 := ind_nonneg hA E y
  by_cases a : y ∈ D
  · rw [Set.indicator_of_mem (Set.mem_union_left E a),← Set.indicator_of_mem a (wt A)]; linarith
  · by_cases b : y ∈ E
    · rw [Set.indicator_of_mem (Set.mem_union_right D b),← Set.indicator_of_mem b (wt A)]; linarith
    · rw [Set.indicator_of_notMem (by simp [a,b])]; linarith

/-- Moving a set forward keeps its weight finite. -/
lemma Light.shift (hA : 1 < A) (h : Light A D) (d : ℕ) : Light A ((· + d) '' D) := by
  have inj : Function.Injective (· + d : ℕ → ℕ) := add_left_injective d
  have low : Light A ((· + d) '' (D ∩ Set.Iio 2)) :=
    light_finite A (((Set.finite_Iio 2).inter_of_right D).image _)
  have high : Light A ((· + d) '' (D ∩ Set.Ici 2)) := by
    unfold Light
    rw [← inj.summable_iff (fun x hx => Set.indicator_of_notMem
      (by rintro ⟨y,_,e⟩; exact hx ⟨y,e⟩) _)]
    refine h.of_nonneg_of_le (fun y => ind_nonneg hA _ _) fun y => ?_
    change ((· + d) '' (D ∩ Set.Ici 2)).indicator (wt A) (y+d) ≤ _
    by_cases c : y ∈ D ∩ Set.Ici 2
    · rw [Set.indicator_of_mem (show y+d ∈ (· + d) '' (D ∩ Set.Ici 2) from ⟨y,c,rfl⟩),Set.indicator_of_mem c.1]
      exact wt_anti hA c.2 (Nat.le_add_right y d)
    · rw [Set.indicator_of_notMem (by rintro ⟨z,hz,e⟩; exact c (inj e ▸ hz))]
      exact ind_nonneg hA D y
  refine (low.union hA high).mono hA ?_
  rintro _ ⟨y,hy,rfl⟩
  rcases Nat.lt_or_ge y 2 with c | c
  · exact .inl ⟨y,⟨hy,c⟩,rfl⟩
  · exact .inr ⟨y,⟨hy,c⟩,rfl⟩

lemma Light.partial (hA : 1 < A) (h : Light A D) (s : Finset ℕ) :
    ∑ y ∈ s, D.indicator (wt A) y ≤ ∑' y, D.indicator (wt A) y :=
  h.sum_le_tsum s fun y _ => ind_nonneg hA D y

lemma light_of (hA : 1 < A) (C : ℝ) (h : ∀ X, ∑ y ∈ Finset.Ico 2 X, D.indicator (wt A) y ≤ C) :
    Light A D := by
  refine summable_of_sum_range_le (ind_nonneg hA D) (c := C) fun X => ?_
  refine le_trans ?_ (h (X+2))
  rw [← Finset.sum_subset (s₁ := Finset.Ico 2 X) (fun y hy => by simp at hy ⊢; omega)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by simp at hy ⊢; omega)
      fun y _ _ => ind_nonneg hA D y
  · intro y hy hn
    have : ¬ 2 ≤ y := by simp at hy hn; omega
    simp [Set.indicator,wt,this]

/-! ### Descendants -/

lemma iter_zero (h : ℕ) : P^[h] 0 = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply',ih,P_zero]

lemma iter_lt (h : ℕ) (xy : x < y) : P^[h] x < P^[h] y := by
  induction h with
  | zero => exact xy
  | succ h ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact RO.P_lt_iff.mpr ih

/-- Every cut has an ancestor `h` rows earlier. -/
lemma ancestor (h z : ℕ) : ∃ y, P^[h] y ≤ z ∧ z < P^[h] (y+1) := by
  classical
  have big (m : ℕ) : m ≤ P^[h] m := le_P_iter h m
  have ex : ∃ m, z < P^[h] m := ⟨z+1,by have := big (z+1); omega⟩
  have pos : Nat.find ex ≠ 0 := fun e => by
    have := Nat.find_spec ex
    rw [e,iter_zero] at this
    omega
  refine ⟨Nat.find ex-1,?_,by rw [Nat.sub_add_cancel (by omega)]; exact Nat.find_spec ex⟩
  exact not_lt.mp (Nat.find_min ex (by omega))

lemma row_desc (hy : 2 ≤ y) (l : P^[t] y ≤ z) (r : z < P^[t] (y+1)) : row z = row y+t := by
  obtain ⟨h1,h2⟩ := row_spec hy
  have e (i : ℕ) : Kol.u (i+t) = P^[t] (Kol.u i) := by
    unfold Kol.u
    rw [Nat.add_comm,Function.iterate_add_apply]
  apply row_eq
  · rw [e]; exact (P_iter_mono t h1).trans l
  · rw [show row y+t+1 = row y+1+t by omega,e]; exact r.trans_le (P_iter_mono t h2)

lemma wt_desc (hA : 1 < A) (hy : 2 ≤ y) (l : P^[t] y ≤ z) (r : z < P^[t] (y+1)) :
    wt A y = A^t*wt A z := by
  have := le_P_iter t y
  rw [wt,wt,ite_eq_left hy,ite_eq_left (by omega),row_desc hy l r,pow_add,inv_pow A t]
  field_simp

lemma blocks (f : ℕ → ℝ) (g : ℕ → ℕ) (hg : Monotone g) (l : m ≤ X) :
    ∑ y ∈ Finset.Ico m X, ∑ z ∈ Finset.Ico (g y) (g (y+1)), f z =
      ∑ z ∈ Finset.Ico (g m) (g X), f z := by
  induction X, l using Nat.le_induction with
  | base => simp
  | succ X l ih =>
    rw [Finset.sum_Ico_succ_top l,ih,Finset.sum_Ico_consecutive _ (hg l) (hg (Nat.le_succ X))]

/-- The weighted sum over descendants, row by row. -/
lemma weigh (hA : 1 < A) (f : ℕ → ℝ) (t : ℕ) (hX : 2 ≤ X) :
    ∑ y ∈ Finset.Ico 2 X, wt A y*∑ z ∈ Finset.Ico (P^[t] y) (P^[t] (y+1)), f z =
      A^t*∑ z ∈ Finset.Ico (P^[t] 2) (P^[t] X), wt A z*f z := by
  rw [← blocks _ (P^[t]) (P_iter_mono t) hX,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mem_Ico] at hy hz
  rw [wt_desc hA hy.1 hz.1 hz.2]
  ring

/-! ### Growth of the number of eligible descendants -/

lemma twos (x n : ℕ) : P (x+n) = P x+n+((Finset.Ico x (x+n)).filter fun i => k i = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,P_succ,ih,Finset.Ico_add_one_right_eq_Icc,← Finset.insert_right_Ico (by omega),
      Finset.filter_insert]
    split_ifs with c
    · rw [Finset.card_insert_of_notMem (by simp),c]; simp [val]; omega
    · rw [Bool.not_eq_true] at c; rw [c]; simp [val]; omega

lemma three_wide (hy : k y = true) (j : ℕ) : P^[2+j] y+3+j ≤ P^[2+j] (y+1) ∨
    P^[3+j] y+3+j ≤ P^[3+j] (y+1) := by
  have step (m L : ℕ) (hL : 3 ≤ L) (h : P^[m] y+L ≤ P^[m] (y+1)) :
      P^[m+1] y+(L+1) ≤ P^[m+1] (y+1) := by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := expand (show P^[m] y ≤ P^[m] (y+1) by omega)
    omega
  induction j with
  | zero =>
    have e1 : P (y+1) = P y+2 := by rw [P_succ,hy]; rfl
    have e2 : P (P y+2) = P (P y)+val (k (P y))+val (k (P y+1)) := by
      rw [P_succ,P_succ]
    have i2 (x : ℕ) : P^[2] x = P (P x) := rfl
    have i3 (x : ℕ) : P^[3] x = P (P (P x)) := rfl
    simp only [Nat.add_zero]
    rw [i2,i2,i3,i3,e1]
    cases c1 : k (P y) <;> cases c2 : k (P y+1) <;> rw [c1,c2] at e2 <;> simp only [val] at e2
    · right
      set b := P y
      have s1 : P (b+1) = P b+1 := by rw [P_succ,c1]; rfl
      have a1 : k (P b) = b.bodd := k_P b
      have a2 : k (P b+1) = !b.bodd := by rw [← s1,k_P,Nat.bodd_succ]
      rw [e2]
      have : P (P b+2) = P (P b)+val (k (P b))+val (k (P b+1)) := by rw [P_succ,P_succ]
      simp only [Bool.false_eq_true,ite_false]
      rw [show P b+1+1 = P b+2 by omega,this,a1,a2]
      cases b.bodd <;> simp [val]
    all_goals left; rw [e2]; simp
  | succ j ih =>
    rcases ih with h | h
    · left; have := step (2+j) (3+j) (by omega) (by omega); rw [show 2+(j+1) = 2+j+1 by omega]; omega
    · right; have := step (3+j) (3+j) (by omega) (by omega); rw [show 3+(j+1) = 3+j+1 by omega]; omega

lemma wide_desc (hy : k y = true) (j : ℕ) : P^[3+j] y+3+j ≤ P^[3+j] (y+1) := by
  rcases three_wide hy j with h | h
  · have := expand (show P^[2+j] y ≤ P^[2+j] (y+1) by omega)
    rw [← Function.iterate_succ_apply' P,← Function.iterate_succ_apply' P] at this
    rw [show 3+j = 2+j+1 by omega]
    change _ at this
    simp only [Nat.succ_eq_add_one] at this
    omega
  · exact h

/-- Every eligible cut has at least `B^h` eligible descendants `h` rows later. -/
lemma many (ha : Mean a) (hB : 1 < B) (Ba : B < a) : ∃ h > 0, ∀ y, k y = true →
    B^h ≤ (((Finset.Ico (P^[h] y) (P^[h] (y+1))).filter fun i => k i = true).card : ℝ) := by
  obtain ⟨n₀,h₀⟩ := ha
  have B0 : 0 < B := by linarith
  have a0 : 0 < a := by linarith
  set c := 3+n₀ with hc
  obtain ⟨m,hm⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < a/B by rwa [one_lt_div B0])).eventually_ge_atTop (3*B^c+3))).exists
  have len (y : ℕ) (hy : k y = true) (m : ℕ) : n₀+3 ≤ P^[c+m] (y+1)-P^[c+m] y ∧
      P^[c+m] y ≤ P^[c+m] (y+1) ∧ a^m ≤ (P^[c+m] (y+1) : ℝ)-P^[c+m] y := by
    have g (m : ℕ) := wide_desc hy (n₀+m)
    simp only [← Nat.add_assoc] at g
    induction m with
    | zero =>
      have := g 0
      have r : (P^[c+0] y : ℝ)+1 ≤ P^[c+0] (y+1) := by
        exact_mod_cast (show P^[c+0] y+1 ≤ P^[c+0] (y+1) by simp only [hc] at *; omega)
      exact ⟨by simp only [hc] at *; omega,by simp only [hc] at *; omega,by rw [pow_zero]; linarith⟩
    | succ m ih =>
      have w := g (m+1)
      obtain ⟨h1,h2,h3⟩ := ih
      refine ⟨by simp only [hc] at *; omega,by simp only [hc] at *; omega,?_⟩
      have s := h₀ (P^[c+m] y) (P^[c+m] (y+1)-P^[c+m] y) (by omega)
      rw [Nat.add_sub_of_le h2,Nat.cast_sub h2] at s
      rw [← Nat.add_assoc,Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
      nlinarith
  refine ⟨c+m,by omega,fun y hy => ?_⟩
  obtain ⟨_,h2,h3⟩ := len y hy m
  have t := twos (P^[c+m] y) (P^[c+m] (y+1)-P^[c+m] y)
  have e := expand h2
  rw [Nat.add_sub_of_le h2] at t
  set N := ((Finset.Ico (P^[c+m] y) (P^[c+m] (y+1))).filter fun i => k i = true).card
  have n3 : P^[c+m] (y+1) ≤ P^[c+m] y+3*N+3 := by omega
  have n3 : (P^[c+m] (y+1) : ℝ) ≤ P^[c+m] y+3*N+3 := by exact_mod_cast n3
  have pB : (1 : ℝ) ≤ B^m := one_le_pow₀ hB.le
  rw [div_pow,le_div_iff₀ (by positivity)] at hm
  rw [pow_add]
  nlinarith

/-! ### Lost roots -/

/-- There is a path of `n` cuts from `y` outside `E`. -/
def Av (E : Set ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, y => y ∉ E ∧ ∃ z, P y ≤ z ∧ z < P (y+1) ∧ Av E n z

/-- Eligible cuts from which every path meets `E`. -/
def Lost (E : Set ℕ) : Set ℕ := {y | k y = true ∧ ∃ n, ¬ Av E n y}

lemma Av.le (h : Av E n y) (l : m ≤ n) : Av E m y := by
  induction m generalizing n y with
  | zero => trivial
  | succ m ih =>
    obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
    obtain ⟨h1,z,h2,h3,h4⟩ := h
    exact ⟨h1,z,h2,h3,ih h4 (by omega)⟩

lemma av_add (c : ∀ t < h, ∀ i, P^[t] y ≤ i → i < P^[t] (y+1) → i ∉ E)
    (l : P^[h] y ≤ z) (r : z < P^[h] (y+1)) (g : Av E m z) : Av E (h+m) y := by
  induction h generalizing y with
  | zero =>
    obtain rfl : z = y := by simp only [Function.iterate_zero,id] at l r; omega
    rwa [Nat.zero_add]
  | succ h ih =>
    obtain ⟨y',l',r'⟩ := ancestor h z
    rw [Function.iterate_succ_apply] at l r
    have a : P y < y'+1 := by
      by_contra! q
      have := P_iter_mono h q
      omega
    have b : y' < P (y+1) := by
      by_contra! q
      have := P_iter_mono h q
      omega
    rw [show h+1+m = h+m+1 by omega]
    refine ⟨c 0 (by omega) y le_rfl (Nat.lt_succ_self y),y',by omega,b,ih (fun t ht i li ri => ?_) l' r'⟩
    apply c (t+1) (by omega) i
    · rw [Function.iterate_succ_apply]; exact (P_iter_mono t (by omega)).trans li
    · rw [Function.iterate_succ_apply]; exact ri.trans_le (P_iter_mono t (by omega))

/-- A cut that is not lost starts an infinite path. -/
lemma path_of (hy : ∀ n, Av E n y) : ∃ p : ℕ → ℕ, p 0 = y ∧ Path E p := by
  have next (y : {y // ∀ n, Av E n y}) : ∃ z : {y // ∀ n, Av E n y},
      P y.1 ≤ z.1 ∧ z.1 ≤ P y.1+1 := by
    obtain ⟨y,hy⟩ := y
    have s := RO.P_lt_iff.mpr (Nat.lt_succ_self y)
    have e : P (y+1) ≤ P y+2 := by rw [P_succ]; unfold val; split_ifs <;> omega
    by_contra! no
    have f1 : ∃ n, ¬ Av E n (P y) := by
      by_contra! c
      have := no ⟨P y,c⟩ le_rfl
      simp only at this
      omega
    have f2 : ∃ n, ¬ Av E n (P y+1) := by
      by_contra! c
      have := no ⟨P y+1,c⟩ (Nat.le_succ _)
      simp only at this
      omega
    obtain ⟨n1,h1⟩ := f1
    obtain ⟨n2,h2⟩ := f2
    obtain ⟨_,z,l,r,g⟩ := hy (n1+n2+1)
    rcases (show z = P y ∨ z = P y+1 by omega) with rfl | rfl
    · exact h1 (g.le (by omega))
    · exact h2 (g.le (by omega))
  choose f hf using next
  let p (n : ℕ) : {y // ∀ n, Av E n y} := f^[n] ⟨y,hy⟩
  have s (n : ℕ) : p (n+1) = f (p n) := Function.iterate_succ_apply' _ _ _
  refine ⟨fun n => (p n).1,rfl,fun j => ?_,fun j => ?_,fun j => ((p j).2 1).1⟩
  · simp only [s]; exact (hf _).1
  · simp only [s]; exact (hf _).2

open Classical in
/-- The lost roots have finite weight. -/
theorem lost_light (ha : Mean a) (hA : 1 < A) (Aa : A < a) (hE : Light A E) : Light A (Lost E) := by
  obtain ⟨B,AB,Ba⟩ := exists_between Aa
  obtain ⟨h,h0,hh⟩ := many ha (hA.trans AB) Ba
  have B0 : 0 < B := by linarith
  have A0 : 0 < A := by linarith
  let ρ := (A/B)^h
  have ρ0 : 0 ≤ ρ := by positivity
  have ρ1 : ρ < 1 := pow_lt_one₀ (by positivity) (by rwa [div_lt_one B0]) (by omega)
  let W := ∑' y, E.indicator (wt A) y
  let C := ∑ t ∈ Finset.range h, A^t*W
  let e (i : ℕ) : ℝ := if i ∈ E then 1 else 0
  let bad (n y : ℕ) : ℝ := if k y = true ∧ ¬ Av E (n*h) y then 1 else 0
  have e0 (i : ℕ) : 0 ≤ e i := by simp only [e]; split_ifs <;> norm_num
  have bad0 (n i : ℕ) : 0 ≤ bad n i := by simp only [bad]; split_ifs <;> norm_num
  have W0 : 0 ≤ W := tsum_nonneg (ind_nonneg hA E)
  have C0 : 0 ≤ C := Finset.sum_nonneg fun t _ => by positivity
  have step (n y : ℕ) : bad (n+1) y ≤
      ∑ t ∈ Finset.range h, ∑ i ∈ Finset.Ico (P^[t] y) (P^[t] (y+1)), e i +
        (B^h)⁻¹*∑ i ∈ Finset.Ico (P^[h] y) (P^[h] (y+1)), bad n i := by
    have n1 : 0 ≤ ∑ t ∈ Finset.range h, ∑ i ∈ Finset.Ico (P^[t] y) (P^[t] (y+1)), e i :=
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ => e0 i
    have n2 : 0 ≤ (B^h)⁻¹*∑ i ∈ Finset.Ico (P^[h] y) (P^[h] (y+1)), bad n i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => bad0 n i)
    by_cases c : k y = true ∧ ¬ Av E ((n+1)*h) y
    · have b1 : bad (n+1) y = 1 := ite_eq_left c
      rw [b1]
      by_cases s : ∃ t < h, ∃ i, P^[t] y ≤ i ∧ i < P^[t] (y+1) ∧ i ∈ E
      · obtain ⟨t,ht,i,l,r,iE⟩ := s
        have m1 : (1 : ℝ) ≤ ∑ i ∈ Finset.Ico (P^[t] y) (P^[t] (y+1)), e i := by
          have : e i = 1 := ite_eq_left iE
          rw [← this]
          exact Finset.single_le_sum (fun i _ => e0 i) (Finset.mem_Ico.mpr ⟨l,r⟩)
        have m2 := Finset.single_le_sum
          (f := fun t => ∑ i ∈ Finset.Ico (P^[t] y) (P^[t] (y+1)), e i)
          (fun t _ => Finset.sum_nonneg fun i _ => e0 i) (Finset.mem_range.mpr ht)
        linarith
      · push Not at s
        have all : (((Finset.Ico (P^[h] y) (P^[h] (y+1))).filter fun i => k i = true).card : ℝ) ≤
            ∑ i ∈ Finset.Ico (P^[h] y) (P^[h] (y+1)), bad n i := by
          rw [Finset.card_filter,Nat.cast_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          split_ifs with ki
          · have : bad n i = 1 := ite_eq_left ⟨ki,fun g => c.2 (by
              rw [show (n+1)*h = h+n*h by ring]
              exact av_add s hi.1 hi.2 g)⟩
            rw [this]; norm_num
          · rw [Nat.cast_zero]; exact bad0 n i
        have := (hh y c.1).trans all
        have : 1 ≤ (B^h)⁻¹*∑ i ∈ Finset.Ico (P^[h] y) (P^[h] (y+1)), bad n i := by
          rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]; linarith
        linarith
    · have b0 : bad (n+1) y = 0 := ite_eq_right c
      rw [b0]; linarith
  have main (n : ℕ) : ∀ X ≥ 2, ∑ y ∈ Finset.Ico 2 X, wt A y*bad n y ≤ C/(1-ρ) := by
    induction n with
    | zero =>
      intro X _
      have : ∑ y ∈ Finset.Ico 2 X, wt A y*bad 0 y = 0 := Finset.sum_eq_zero fun y _ => by
        have : bad 0 y = 0 := ite_eq_right (by rw [Nat.zero_mul]; exact fun g => g.2 trivial)
        rw [this,mul_zero]
      rw [this]
      exact div_nonneg C0 (by linarith)
    | succ n ih =>
      intro X hX
      have h1 := Finset.sum_le_sum fun y (_ : y ∈ Finset.Ico 2 X) =>
        mul_le_mul_of_nonneg_left (step n y) (wt_nonneg hA y)
      have h2 : ∑ y ∈ Finset.Ico 2 X, wt A y*(∑ t ∈ Finset.range h,
          ∑ i ∈ Finset.Ico (P^[t] y) (P^[t] (y+1)), e i +
          (B^h)⁻¹*∑ i ∈ Finset.Ico (P^[h] y) (P^[h] (y+1)), bad n i) =
          ∑ t ∈ Finset.range h, A^t*∑ z ∈ Finset.Ico (P^[t] 2) (P^[t] X), wt A z*e z +
          ρ*∑ z ∈ Finset.Ico (P^[h] 2) (P^[h] X), wt A z*bad n z := by
        simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum (Finset.range h)]
        rw [Finset.sum_comm]
        congr 1
        · exact Finset.sum_congr rfl fun t _ => weigh hA e t hX
        · have : ρ = (B^h)⁻¹*A^h := by simp only [ρ]; rw [div_pow]; ring
          rw [this,mul_assoc,← weigh hA (bad n) h hX,Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      have h3 : ∑ t ∈ Finset.range h, A^t*∑ z ∈ Finset.Ico (P^[t] 2) (P^[t] X), wt A z*e z ≤ C := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans (le_of_eq ?_) (hE.partial hA (Finset.Ico (P^[t] 2) (P^[t] X)))
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [e,Set.indicator]
        split_ifs <;> simp
      have h4 : ∑ z ∈ Finset.Ico (P^[h] 2) (P^[h] X), wt A z*bad n z ≤ C/(1-ρ) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico (le_P_iter h 2) le_rfl)
          fun z _ _ => mul_nonneg (wt_nonneg hA z) (bad0 n z))
          (ih _ (hX.trans (le_P_iter h X)))
      have h5 : C+ρ*(C/(1-ρ)) = C/(1-ρ) := by
        have : 1-ρ ≠ 0 := by linarith
        field_simp
        ring
      have h6 := mul_le_mul_of_nonneg_left h4 ρ0
      linarith
  apply light_of hA (C/(1-ρ))
  intro X
  rcases Nat.lt_or_ge X 2 with c | hX
  · rw [Finset.Ico_eq_empty (by omega),Finset.sum_empty]
    exact div_nonneg C0 (by linarith)
  choose N hN using fun y : ℕ => show ∃ n, y ∈ Lost E → ¬ Av E n y by
    by_cases c : y ∈ Lost E
    · obtain ⟨n,hn⟩ := c.2; exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun q => (c q).elim⟩
  let n := (Finset.Ico 2 X).sup N
  refine le_trans (Finset.sum_le_sum fun y hy => ?_) (main n X hX)
  by_cases c : y ∈ Lost E
  · have : bad n y = 1 := ite_eq_left ⟨c.1,fun g => hN y c (g.le
      ((Finset.le_sup (f := N) hy).trans (Nat.le_mul_of_pos_right n h0)))⟩
    rw [Set.indicator_of_mem c,this,mul_one]
  · rw [Set.indicator_of_notMem c]
    exact mul_nonneg (wt_nonneg hA y) (bad0 n y)

#print axioms path_of
#print axioms lost_light
end Kol.Weight
