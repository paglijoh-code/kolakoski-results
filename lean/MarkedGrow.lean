import MarkedEnds

/-! marked-endpoints (3), the growing loss at both ends of an unsupplied empty cut. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c x y z r q n m N t j p : ℕ}

/-- A width sequence of two cuts followed under a shifted sum. -/
structure Widths (f g : ℕ → ℕ) : Prop where
  start : f 0+1 = g 0
  le : ∀ t, f t ≤ g t
  next : ∀ t, g (t+1)-f (t+1) = P (g t)-P (f t)
  /-- The shift is the same at both cuts and leaves both runs meeting the interval. -/
  shift : ∀ t, f t+2 = g t → k (f t) = false → k (f t+1) = false →
    k (f (t+1)) ≠ k (f (t+1)+1)

lemma Widths.mono {f g : ℕ → ℕ} (h : Widths f g) (t : ℕ) : g t-f t ≤ g (t+1)-f (t+1) := by
  rw [h.next]; have := SQ.P_add_ge (h.le t); omega

lemma two_step {f : ℕ} (e : f+2 = m) : P m-P f = val (k f)+val (k (f+1)) := by
  subst e
  rw [show f+2 = f+1+1 by omega,P_succ,P_succ]; omega

lemma three_step (l : p+3 ≤ q) : q-p+1 ≤ P q-P p := by
  have := SQ.P_add3 p
  have := SQ.P_add_ge (show p+3 ≤ q by omega)
  omega

/-- Once the width is at least two it is unbounded. -/
lemma Widths.far {f g : ℕ → ℕ} (h : Widths f g) (two : ∃ t, f t+2 ≤ g t) (M : ℕ) :
    ∃ t, M ≤ g t-f t := by
  have three : ∃ t, 3 ≤ g t-f t := by
    obtain ⟨t,l⟩ := two
    by_contra! no
    have a := no t
    have b := no (t+1)
    have c := no (t+1+1)
    have e : f t+2 = g t := by omega
    have u := h.next t
    rw [two_step e] at u
    have k0 : k (f t) = false := by
      cases i : k (f t)
      · rfl
      · rw [i] at u; cases l : k (f t+1) <;> rw [l] at u <;> simp [val] at u <;> omega
    have k1 : k (f t+1) = false := by
      cases i : k (f t+1)
      · rfl
      · rw [i] at u; cases l : k (f t) <;> rw [l] at u <;> simp [val] at u <;> omega
    rw [k0,k1] at u
    simp only [val] at u
    have e' : f (t+1)+2 = g (t+1) := by simp at u; omega
    have v := h.next (t+1)
    rw [two_step e'] at v
    have s := h.shift t e k0 k1
    revert v s
    cases k (f (t+1)) <;> cases k (f (t+1)+1) <;> simp [val] <;> omega
  induction M with
  | zero => exact ⟨0,by omega⟩
  | succ M ih =>
    obtain ⟨t,l⟩ := ih
    by_cases s : 3 ≤ g t-f t
    · refine ⟨t+1,?_⟩
      rw [h.next]
      have := three_step (show f t+3 ≤ g t by omega)
      omega
    obtain ⟨u,hu⟩ := three
    exact ⟨u,by omega⟩

/-- Exponential growth above the affine fixed point. -/
lemma Widths.exp {f g : ℕ → ℕ} (h : Widths f g) (two : ∃ t, f t+2 ≤ g t) :
    ∃ T, ∀ t, ((13/9 : ℝ))^t+1 ≤ ((g (T+t)-f (T+t) : ℕ) : ℝ) := by
  obtain ⟨T,hT⟩ := h.far two 47
  refine ⟨T,fun t => ?_⟩
  suffices ((13/9 : ℝ))^t+45.5 ≤ ((g (T+t)-f (T+t) : ℕ) : ℝ) by linarith
  induction t with
  | zero =>
    have : (47 : ℝ) ≤ ((g T-f T : ℕ) : ℝ) := by exact_mod_cast hT
    rw [pow_zero,Nat.add_zero]
    linarith
  | succ t ih =>
    have b := (band (h.le (T+t))).1
    rw [← h.next] at b
    have b' : (13 : ℝ)*((g (T+t)-f (T+t) : ℕ) : ℝ) ≤
      9*((g (T+t+1)-f (T+t+1) : ℕ) : ℝ)+182 := by exact_mod_cast b
    rw [pow_succ,← Nat.add_assoc]
    linarith

lemma cross (e : phs n x = phs n y) (l : k x = k y) : phs n (x+1) = phs n (y+1) :=
  (Dek.phs_step_iff l).mpr e

lemma uncross (e : phs n (x+1) = phs n (y+1)) (l : k x = k y) : phs n x = phs n y :=
  (Dek.phs_step_iff l).mp e

/-- A constant itinerary with known crossings gives equal finite histories. -/
lemma same_left (f : ℕ → ℕ) (h : ∀ i, f (i+1)+1 = P (f i)) (one : ∀ i, k (f (i+1)) = false)
    (par : ∀ i, (f i).bodd = (f (i+1)).bodd) (n i : ℕ) : phs n (f i) = phs n (f (i+1)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [phs_succ,phs_succ,par,← h,← h,cross (ih (i+1)) (by rw [one,one])]

lemma same_right (f : ℕ → ℕ) (h : ∀ i, f (i+1) = P (f i)+1) (one : ∀ i, k (P (f i)) = false)
    (par : ∀ i, (f i).bodd = (f (i+1)).bodd) (n i : ℕ) : phs n (f i) = phs n (f (i+1)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [phs_succ,phs_succ,par]
    exact congrArg _ (uncross (((congrArg (phs n) (h i)).symm.trans (ih (i+1))).trans
      (congrArg (phs n) (h (i+1)))) (by rw [one,one]))

lemma left_widths (ha : 3 ≤ a) :
    Widths (fun t => left^[t+1] a) (fun t => left^[t] (P a)) := by
  have base (t : ℕ) : left^[t+1] a = left^[t] (left a) := Function.iterate_succ_apply _ _ _
  have la := left_grows ha
  have big (t : ℕ) : 3 ≤ left^[t+1] a := by have := grows ha (t+1); omega
  have le (t : ℕ) : left^[t+1] a ≤ left^[t] (P a) := by
    rw [base]
    have := lam_add (show 3 ≤ left a by omega) (show left a ≤ P a by unfold left; omega) t
    omega
  have fn (t : ℕ) : left^[t+1+1] a = P (left^[t+1] a)-1 := Function.iterate_succ_apply' _ _ _
  have gn (t : ℕ) : left^[t+1] (P a) = P (left^[t] (P a))-1 := Function.iterate_succ_apply' _ _ _
  refine ⟨?_,le,?_,?_⟩
  · show left a+1 = P a
    have := le_P a
    unfold left; omega
  · intro t
    show left^[t+1] (P a)-left^[t+1+1] a = _
    rw [fn,gn]
    have := P_mono (le t)
    have := le_P (left^[t+1] a)
    have := big t
    omega
  · intro t _ _ _
    show k (left^[t+1+1] a) ≠ k (left^[t+1+1] a+1)
    have := le_P (left^[t+1] a)
    have := big t
    rw [fn,show P (left^[t+1] a)-1+1 = P (left^[t+1] a) by omega,SQ.k_pred_P (by omega),k_P]
    cases (left^[t+1] a).bodd <;> simp

lemma right_widths (a : ℕ) :
    Widths (fun t => right^[t] (P a)) (fun t => right^[t+1] a) := by
  have base (t : ℕ) : right^[t+1] a = right^[t] (right a) := Function.iterate_succ_apply _ _ _
  have le (t : ℕ) : right^[t] (P a) ≤ right^[t+1] a := by
    rw [base]; exact right_mono (by unfold right; omega) t
  have fn (t : ℕ) : right^[t+1+1] a = P (right^[t+1] a)+1 := Function.iterate_succ_apply' _ _ _
  have gn (t : ℕ) : right^[t+1] (P a) = P (right^[t] (P a))+1 := Function.iterate_succ_apply' _ _ _
  refine ⟨rfl,le,?_,?_⟩
  · intro t
    show right^[t+1+1] a-right^[t+1] (P a) = _
    rw [fn,gn]; omega
  · intro t e k0 k1
    show k (right^[t+1] (P a)) ≠ k (right^[t+1] (P a)+1)
    rw [gn]
    have u := P_succ (right^[t] (P a))
    have v := P_succ (right^[t] (P a)+1)
    have k0' : k (right^[t] (P a)) = false := k0
    have k1' : k (right^[t] (P a)+1) = false := k1
    rw [k0'] at u
    rw [k1'] at v
    simp only [val,Bool.false_eq_true,ite_false] at u v
    rw [← u,k_P,← v,k_P]
    simp

lemma left_two (ha : 3 ≤ a) (no : ¬ Supply a a) :
    ∃ t, left^[t+1] a+2 ≤ left^[t] (P a) := by
  by_contra! bad
  have w := left_widths ha
  have one (t : ℕ) : left^[t+1] a+1 = left^[t] (P a) := by
    induction t with
    | zero => exact w.start
    | succ t ih =>
      have := w.mono t
      have := bad (t+1)
      have := w.le (t+1)
      omega
  have fn (t : ℕ) : left^[t+1] a = P (left^[t] a)-1 := Function.iterate_succ_apply' _ _ _
  have big (t : ℕ) : 3 ≤ left^[t] a := by have := grows ha t; omega
  have lk (t : ℕ) : k (left^[t+1] a) = false := by
    have n := w.next t
    rw [← one t,← one (t+1),P_succ] at n
    cases h : k (left^[t+1] a)
    · rfl
    · rw [h] at n; simp [val] at n
  have odd (t : ℕ) : (left^[t] a).bodd = true := by
    have h := lk t
    rw [fn,SQ.k_pred_P (by have := big t; omega)] at h
    simpa using h
  apply no
  apply (hit_supply le_rfl).mp
  intro r
  refine ⟨left a,left_grows ha,by simp [seg_self],?_⟩
  exact (same_left (fun i => left^[i] a) (fun i => by
    have := fn i; have := le_P (left^[i] a); have := big i; omega) lk
    (fun i => by rw [odd,odd]) r 0).symm

lemma right_two (no : ¬ Supply a a) :
    ∃ t, right^[t] (P a)+2 ≤ right^[t+1] a := by
  by_contra! bad
  have w := right_widths a
  have one (t : ℕ) : right^[t] (P a)+1 = right^[t+1] a := by
    induction t with
    | zero => exact w.start
    | succ t ih =>
      have := w.mono t
      have := bad (t+1)
      have := w.le (t+1)
      omega
  have fn (t : ℕ) : right^[t+1] a = P (right^[t] a)+1 := Function.iterate_succ_apply' _ _ _
  have lk (t : ℕ) : k (P (right^[t] a)) = false := by
    have n := w.next t
    rw [← one t,← one (t+1),P_succ] at n
    have e : P (right^[t] a) = right^[t] (P a) := by have := fn t; have := one t; omega
    rw [e]
    cases h : k (right^[t] (P a))
    · rfl
    · rw [h] at n; simp [val] at n
  have even (t : ℕ) : (right^[t] a).bodd = false := by rw [← k_P]; exact lk t
  apply no
  apply (hit_supply le_rfl).mp
  intro r
  refine ⟨right a,by have := le_P a; unfold right; omega,by simp [seg_self],?_⟩
  exact (same_right (fun i => right^[i] a) fn lk (fun i => by rw [even,even]) r 0).symm

/-- Estimate (3). The conclusion includes finiteness of E. -/
theorem margins (ha : 3 ≤ a) (no : ¬ Supply a a) :
    ∃ c : ℝ, 0 < c ∧ ∃ J, ∀ j ≥ J, ∀ x : ℕ, (x : ℝ) ≤ left^[j] a+c*(13/9)^j →
      ∃ e : ℕ, E x = e ∧ (e : ℝ) ≤ right^[j] a-c*(13/9)^j := by
  obtain ⟨T,hT⟩ := (left_widths ha).exp (left_two ha no)
  obtain ⟨U,hU⟩ := (right_widths a).exp (right_two no)
  obtain ⟨R,hR⟩ := no_hit le_rfl no
  let m : ℝ := 13/9
  have m1 : 1 ≤ m := by unfold m; norm_num
  have m0 : 0 < m := by linarith
  let c := (m^(T+U+1))⁻¹
  have c0 : 0 < c := by unfold c; positivity
  have scale (V t : ℕ) (hV : V ≤ T+U) (ht : V ≤ t) : c*m^(t+1) ≤ m^(t-V) := by
    unfold c
    rw [inv_mul_le_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ m1 (by omega)
  refine ⟨c,c0,T+U+R+1,fun j hj x hx => ?_⟩
  obtain ⟨t,rfl⟩ : ∃ t, j = t+1 := ⟨j-1,by omega⟩
  have a1 := hT (t-T)
  have b1 := hU (t-U)
  rw [Nat.add_sub_of_le (by omega)] at a1 b1
  have a2 := scale T t (by omega) (by omega)
  have b2 := scale U t (by omega) (by omega)
  rw [Nat.cast_sub ((left_widths ha).le t)] at a1
  rw [Nat.cast_sub ((right_widths a).le t)] at b1
  change c*(13/9 : ℝ)^(t+1) ≤ (13/9 : ℝ)^(t-T) at a2
  change c*(13/9 : ℝ)^(t+1) ≤ (13/9 : ℝ)^(t-U) at b2
  have xl : x+1 ≤ left^[t] (P a) := by
    have : ((x+1 : ℕ) : ℝ) ≤ ((left^[t] (P a) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have lt := not_le.mp (mt (empty ha t).mp (hR (t+1) (by omega)))
  have lt := (E_mono (show x ≤ left^[t] (P a)-1 by omega)).trans_lt lt
  obtain ⟨e,he⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt lt)
  refine ⟨e,he.symm,?_⟩
  rw [← he,Nat.cast_lt] at lt
  have : (e : ℝ) ≤ ((right^[t] (P a) : ℕ) : ℝ) := by exact_mod_cast (by omega : e ≤ right^[t] (P a))
  linarith

/-- The stated consequence. Losses of size o((13/9)^j) along arbitrarily large depths. -/
theorem small_losses (ha : 3 ≤ a) : Supply a a ↔
    ∀ ε : ℝ, 0 < ε → ∀ J, ∃ j ≥ J, ∃ x z : ℕ, x ≤ z ∧ Hit 0 x z ∧
      (x : ℝ) ≤ left^[j] a+ε*(13/9)^j ∧ right^[j] a-ε*(13/9)^j ≤ (z : ℝ) := by
  constructor
  · intro h ε pos J
    have e : 0 < ε*(13/9 : ℝ)^J := by positivity
    refine ⟨J,le_rfl,left^[J] a,right^[J] a,pads_le le_rfl J,?_,by linarith,by linarith⟩
    exact (full_test ha le_rfl J 0).mpr ((hit_supply le_rfl).mpr h _)
  · intro h
    by_contra no
    obtain ⟨c,c0,J,g⟩ := margins ha no
    obtain ⟨j,hj,x,z,xz,q,lo,hi⟩ := h (c/2) (by linarith) J
    have p : 0 < c*(13/9 : ℝ)^j := by positivity
    obtain ⟨e,he,le⟩ := g j hj x (by linarith)
    have i := (le_E xz).mpr q
    rw [he,Nat.cast_le] at i
    have i' : (z : ℝ) ≤ e := by exact_mod_cast i
    linarith

#print axioms margins
#print axioms small_losses
end Kol.Pairs
