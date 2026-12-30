import SrTree
import OdWord

/-! short-returns, Lemma 8 and Theorem 3, over any two letters with odd sum. -/
namespace Kol.Sr
open Finset Kol.Od

variable (v : Bool → ℕ)

/-- `W_m`, from the first m letters of s. -/
def Wd (V : List Bool) (s : List Bool) (m : ℕ) : List Bool := run (X v) V (s.take m)
/-- `L_m`. -/
def Ln (V : List Bool) (s : List Bool) (m : ℕ) : ℕ := (Wd v V s m).length

/-- `fix_n(V)`, the share of the states of depth n that crossing V does not move. -/
noncomputable def fixn (n : ℕ) (V : List Bool) : ℝ := pr n fun s => g v V s = s

variable {v}
lemma Wd_succ (V s : List Bool) {m : ℕ} (h : m < s.length) :
    Wd v V s (m+1) = X v s[m] (Wd v V s m) := by
  unfold Wd; rw [List.take_succ_eq_append_getElem h,run_append]; rfl

lemma Ln_zero (V s : List Bool) : Ln v V s 0 = V.length := rfl
lemma Ln_succ (V s : List Bool) {m : ℕ} (h : m < s.length) :
    Ln v V s (m+1) = S v (Wd v V s m) := by
  unfold Ln; rw [Wd_succ V s h,length_X]

lemma g_eq_iff (V s : List Bool) : g v V s = s ↔ ∀ m < s.length, 2 ∣ Ln v V s m := by
  induction s generalizing V with
  | nil => simp [g]
  | cons c s ih =>
    rw [g,List.cons.injEq,ih,List.length_cons,Nat.forall_lt_succ_left]
    refine and_congr ?_ Iff.rfl
    rw [Ln_zero,Nat.dvd_iff_mod_eq_zero,Nat.mod_two_of_bodd]
    cases c <;> cases V.length.bodd <;> simp

/-- `fix_n(V)` is the probability that `L_0, …, L_{n-1}` are all even. -/
theorem fixn_eq (n : ℕ) (V : List Bool) : fixn v n V = pr n fun s => ∀ m < n, 2 ∣ Ln v V s m :=
  pr_congr n fun s hs => by rw [g_eq_iff,hs]

/-- **(7.1)** for a word w with an even sum: the two words `I_{c'}(I_c(w))`, `I_{c'}(I_{!c}(w))`. -/
lemma two_up (c c' : Bool) (w : List Bool) (h : 2 ∣ S v w) :
    2*(S v (X v c' (X v c w))+S v (X v c' (X v (!c) w))) = (v false+v true)^2*S v w := by
  have n := oe_not (v := v) (X v c w)
  rw [← X_not,length_X] at n
  obtain ⟨m,hm⟩ := h
  rw [hm,show (2*m+1)/2 = m by omega,show 2*m/2 = m by omega] at n
  have a := S_X (v := v) c' (X v c w)
  have b := S_X (v := v) c' (X v (!c) w)
  have e : (v c'+v (!c') : ℤ) = v false+v true := by cases c' <;> simp [add_comm]
  zify
  rw [a,b,hm]; push_cast
  linear_combination 2*(v c' : ℤ)*n.1+2*(v (!c') : ℤ)*n.2+2*(v false+v true : ℤ)*m*e

/-- If a+b has the exponent k-1, the exponents of a and b are equal and at most k-2, or one is k-1
and the other is at least k. -/
lemma two_exp {a b k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hk : multiplicity 2 (a+b)+1 = k) :
    (multiplicity 2 a = multiplicity 2 b ∧ multiplicity 2 a+2 ≤ k) ∨
    (multiplicity 2 a+1 = k ∧ k ≤ multiplicity 2 b) ∨
    (multiplicity 2 b+1 = k ∧ k ≤ multiplicity 2 a) := by
  have dv : ∀ {x : ℕ}, x ≠ 0 → ∀ n, 2^n ∣ x ↔ n ≤ multiplicity 2 x := fun hx n =>
    multiplicity_dvd_iff_le hx
  have hs : a+b ≠ 0 := by omega
  have lt : ∀ {x y : ℕ}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → multiplicity 2 x < multiplicity 2 y →
      multiplicity 2 (x+y) = multiplicity 2 x := fun {x y} hx hy hxy h => by
    refine le_antisymm ?_ ((dv hxy _).1 (dvd_add ((dv hx _).2 le_rfl) ((dv hy _).2 h.le)))
    by_contra q
    have := (Nat.dvd_add_left ((dv hy (multiplicity 2 x+1)).2 h)).1
      ((dv hxy (multiplicity 2 x+1)).2 (by omega))
    have := (dv hx _).1 this
    omega
  rcases lt_trichotomy (multiplicity 2 a) (multiplicity 2 b) with h | h | h
  · right; left; have := lt ha hb hs h; omega
  · left; refine ⟨h,?_⟩
    obtain ⟨x,hx⟩ := (dv ha _).2 le_rfl
    obtain ⟨y,hy⟩ := (dv hb _).2 h.le
    have o : ∀ {z t : ℕ}, z ≠ 0 → z = 2^(multiplicity 2 a)*t → multiplicity 2 z = multiplicity 2 a →
        ¬2 ∣ t := fun {z t} hz e q d => by
      obtain ⟨r,rfl⟩ := d
      have := (dv hz (multiplicity 2 a+1)).1 ⟨r,by rw [pow_succ,mul_assoc]; exact e⟩
      omega
    have ox := o ha hx rfl
    have oy := o hb hy h.symm
    have : 2^(multiplicity 2 a+1) ∣ a+b := by
      obtain ⟨r,hr⟩ : 2 ∣ x+y := by omega
      refine ⟨r,?_⟩
      calc a+b = 2^multiplicity 2 a*x+2^multiplicity 2 a*y := congrArg₂ (·+·) hx hy
        _ = _ := by rw [← mul_add,hr,pow_succ,mul_assoc]
    have := (dv hs _).1 this
    omega
  · right; right; have := lt hb ha (by omega) h; rw [add_comm b a] at this; omega

lemma S_pos (hv : ∀ c, 0 < v c) {w : List Bool} (h : w ≠ []) : 0 < S v w := by
  cases w with
  | nil => exact absurd rfl h
  | cons x w => rw [S_cons]; have := hv x; omega
lemma X_ne (hv : ∀ c, 0 < v c) (c : Bool) {w : List Bool} (h : w ≠ []) : X v c w ≠ [] := by
  intro e; have := length_X (v := v) c w; have := S_pos hv h; simp_all

lemma half_exp (hq : Odd (v false+v true)) {L x : ℕ} (hL : L ≠ 0) (h2 : 2 ∣ L)
    (h : 2*x = (v false+v true)^2*L) : multiplicity 2 x+1 = multiplicity 2 L := by
  obtain ⟨m,rfl⟩ := h2
  have hx : x = (v false+v true)^2*m := by
    have : 2*x = 2*((v false+v true)^2*m) := by rw [h]; ring
    omega
  have q0 : v false+v true ≠ 0 := hq.pos.ne'
  have m0 : m ≠ 0 := by rintro rfl; simp at hL
  have q : multiplicity 2 (v false+v true) = 0 :=
    multiplicity_eq_zero_of_not_dvd (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hq)
  rw [hx,Nat.multiplicity_mul (pow_ne_zero _ q0) m0,Nat.multiplicity_mul two_ne_zero m0,Nat.multiplicity_pow,q,
    Nat.multiplicity_self one_lt_two]
  omega

/-- The set-up of Lemma 8: two columns that differ only in the entry number m = p+1. -/
lemma flip_lengths {V s s' : List Bool} {p : ℕ} (h1 : p+1 < s.length)
    (h2 : s' = s.set p (!s[p])) :
    Ln v V s' (p+1) = Ln v V s (p+1) ∧
    Wd v V s' p = Wd v V s p := by
  have w : Wd v V s' p = Wd v V s p := by
    unfold Wd; rw [h2,List.take_set_of_le le_rfl]
  refine ⟨?_,w⟩
  rw [Ln_succ V s' (by rw [h2,List.length_set]; omega),Ln_succ V s (by omega),w]

/-- **Lemma 8**: s and s' differ only in the entry number m = p+1, and `L_m` is even. The entries
are numbered from 1 in the note, so `s[p]` is `s_m`. -/
theorem lemma_eight {V s s' : List Bool} {p : ℕ} (h1 : p+2 < s.length)
    (h2 : s' = s.set p (!s[p])) (e : 2 ∣ Ln v V s (p+1)) :
    Ln v V s (p+1) = Ln v V s' (p+1) ∧
    2*(Ln v V s (p+3)+Ln v V s' (p+3)) = (v false+v true)^2*Ln v V s (p+1) := by
  have l' : s'.length = s.length := by rw [h2,List.length_set]
  obtain ⟨a,w⟩ := flip_lengths (v := v) (V := V) (by omega) h2
  refine ⟨a.symm,?_⟩
  rw [Ln_succ V s (by omega)] at e
  rw [Ln_succ V s (by omega : p+2 < _),Ln_succ V s' (by omega : p+2 < _),
    Wd_succ V s (by omega : p+1 < _),Wd_succ V s' (by omega : p+1 < _),
    Wd_succ V s (by omega : p < _),Wd_succ V s' (by omega : p < _),w,Ln_succ V s (by omega)]
  have x1 : s'[p]'(by omega) = !s[p] := by simp [h2]
  have x2 : s'[p+1]'(by omega) = s[p+1] := by simp [h2]
  rw [x1,x2]
  exact two_up _ _ _ e

lemma Wd_ne (hv : ∀ c, 0 < v c) {V : List Bool} (hV : V ≠ []) (s : List Bool) (m : ℕ) :
    Wd v V s m ≠ [] := by
  unfold Wd
  generalize s.take m = t
  induction t generalizing V with
  | nil => exact hV
  | cons c t ih => exact ih (X_ne hv c hV)
lemma Ln_ne (hv : ∀ c, 0 < v c) {V : List Bool} (hV : V ≠ []) (s : List Bool) (m : ℕ) :
    Ln v V s m ≠ 0 := fun h => Wd_ne hv hV s m (List.length_eq_zero_iff.1 h)

/-- **Lemma 8**, the exponents: with k = v_m the two values of `v_{m+2}` are equal and at most k-2,
or one is k-1 and the other is at least k. -/
theorem lemma_eight_exp (hv : ∀ c, 0 < v c) (hq : Odd (v false+v true)) {V s s' : List Bool}
    (hV : V ≠ []) {p : ℕ} (h1 : p+2 < s.length) (h2 : s' = s.set p (!s[p]))
    (e : 2 ∣ Ln v V s (p+1)) :
    let k := multiplicity 2 (Ln v V s (p+1))
    let x := multiplicity 2 (Ln v V s (p+3))
    let y := multiplicity 2 (Ln v V s' (p+3))
    (x = y ∧ x+2 ≤ k) ∨ (x+1 = k ∧ k ≤ y) ∨ (y+1 = k ∧ k ≤ x) :=
  two_exp (Ln_ne hv hV _ _) (Ln_ne hv hV _ _)
    (half_exp hq (Ln_ne hv hV _ _) e (lemma_eight h1 h2 e).2)

/-- **(7.2)** in the form used below. -/
lemma drop (hq : Odd (v false+v true)) : Drop (X v) (S v) := fun u e =>
  ⟨false,fun c c' i h => by
    by_contra q
    push Not at q
    obtain ⟨⟨_,a⟩,_,b⟩ := q
    rw [Bool.xor_false] at b
    have t := two_up c c' u e
    refine h ?_
    have d : 2^(i+2) ∣ (v false+v true)^2*S v u := by
      rw [← t,pow_succ' 2 (i+1)]; exact mul_dvd_mul_left 2 (dvd_add a b)
    exact (Nat.Coprime.pow (i+2) 2 (Nat.coprime_two_left.2 hq)).dvd_of_dvd_mul_left d⟩

lemma four {A B C D : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (a : A ∨ C) (b : B ∨ D) : (1/2 : ℝ) ≤ (((if A then 1 else 0)+(if B then 1 else 0))/2+
      ((if C then 1 else 0)+(if D then 1 else 0))/2)/2 := by
  split_ifs <;> first | (exfalso; tauto) | norm_num

/-- **(7.2)**: given the first m-1 letters, that is `W_{m-1}`, two further fair letters give
`v_{m+2} ≤ v_m-1` with probability at least 1/2. -/
theorem seven_two (hv : ∀ c, 0 < v c) (hq : Odd (v false+v true)) {w : List Bool} (hw : w ≠ [])
    (h : 1 ≤ multiplicity 2 (S v w)) :
    1/2 ≤ pr 2 fun t => multiplicity 2 (S v (run (X v) w t)) ≤ multiplicity 2 (S v w)-1 := by
  classical
  have s0 := (S_pos hv hw).ne'
  have e : 2 ∣ S v w := by simpa using (multiplicity_dvd_iff_le (p := 2) s0 (n := 1)).2 h
  have one : ∀ c', multiplicity 2 (S v (X v c' (X v false w))) ≤ multiplicity 2 (S v w)-1 ∨
      multiplicity 2 (S v (X v c' (X v true w))) ≤ multiplicity 2 (S v w)-1 := fun c' => by
    have := two_exp (S_pos hv (X_ne hv c' (X_ne hv false hw))).ne'
      (S_pos hv (X_ne hv c' (X_ne hv true hw))).ne' (half_exp hq s0 e (two_up false c' w e))
    omega
  have a := one false
  have b := one true
  rw [pr_succ,pr_succ,pr_succ,pr_zero,pr_zero,pr_zero,pr_zero]
  exact four a b

/-- **Theorem 3**, with "`v_m ≤ a`" written as "`2^(a+1)` does not divide `L_m`". -/
theorem theorem_three (hq : Odd (v false+v true)) (V : List Bool) {a n : ℕ} (ha : 1 ≤ a)
    (hn : 1 ≤ n) (r : ℝ) :
    pr n (fun s => (∀ m < n, 2 ∣ Ln v V s m) ∧
      r*n ≤ ((range n).filter fun m => ¬2^(a+1) ∣ Ln v V s m).card) ≤
      (1-(1/2)^a : ℝ)^(r*n/(2*a)-2) := by
  obtain ⟨N,rfl⟩ : ∃ N, n = N+1 := ⟨n-1,by omega⟩
  refine le_trans ?_ (trials_real (drop hq) ha N ⌈r*(N+1 : ℕ)-1⌉₊ V (Nat.le_ceil _))
  rw [Q,← pr_take N]
  refine pr_mono _ fun s hs ⟨h1,h2⟩ => ?_
  -- the letter `s_m` acts on `L_{m+1}` only, so the levels are read one step earlier
  have key : ∀ i < N, S v (run (X v) V ((s.take N).take i)) = Ln v V s (i+1) := fun i hi => by
    rw [List.take_take,min_eq_left hi.le,Ln_succ V s (by omega)]; rfl
  refine ⟨fun i hi => by rw [key i hi]; exact h1 _ (by omega),Nat.ceil_le.2 ?_⟩
  have c : ((range (N+1)).filter fun m => ¬2^(a+1) ∣ Ln v V s m).card ≤
      low (X v) (S v) a N V (s.take N)+1 := by
    unfold low
    rw [card_filter,card_filter,sum_range_succ']
    refine add_le_add (sum_le_sum fun i hi => ?_) (by split_ifs <;> simp)
    rw [key i (mem_range.1 hi)]
  have c' := (Nat.cast_le (α := ℝ)).2 c
  push_cast at c' h2 ⊢
  linarith

/-- **Theorem 3**, with the exponents `v_m`. -/
theorem theorem_three_exp (hv : ∀ c, 0 < v c) (hq : Odd (v false+v true)) {V : List Bool}
    (hV : V ≠ []) {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (r : ℝ) :
    pr n (fun s => (∀ m < n, 2 ∣ Ln v V s m) ∧
      r*n ≤ ((range n).filter fun m => multiplicity 2 (Ln v V s m) ≤ a).card) ≤
      (1-(1/2)^a : ℝ)^(r*n/(2*a)-2) := by
  convert theorem_three hq V ha hn r using 8 with s m
  rw [multiplicity_dvd_iff_le (Ln_ne hv hV s m)]; omega

end Kol.Sr
