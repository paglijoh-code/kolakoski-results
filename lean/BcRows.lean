import BcLat
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# structure/balanced-columns, Lemma 1 and the minor in Proposition 4

* `lemma_one`: **Lemma 1**, with the rank m as the number of pivots.
* `minor`: the minor of nearly proportional rows, and the bound for k that follows.
-/

namespace Kol.Bc
open Finset

variable {ι : Type*} [Fintype ι] {L : ℕ → ι → ℤ} {n k : ℕ} {w : ι → ℝ}

/-- A determinant whose columns are bounded. -/
lemma det_cols {P : Type*} [Fintype P] [DecidableEq P] {A : Matrix P P ℝ} {B : P → ℝ}
    (h : ∀ p s, |A p s| ≤ B s) : |A.det| ≤ (Fintype.card P).factorial*∏ s, B s := by
  rw [Matrix.det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ σ ∈ (univ : Finset (Equiv.Perm P)),
      |Equiv.Perm.sign σ • ∏ i, A (σ i) i| ≤ ∏ s, B s := by
    intro σ _
    have e : |Equiv.Perm.sign σ • ∏ i, A (σ i) i| = ∏ i, |A (σ i) i| := by
      rw [← abs_prod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [e]
    exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => h _ _
  refine (sum_le_sum this).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]

lemma fac_le (m : ℕ) : (m+1).factorial ≤ (m+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ,pow_succ,mul_comm]
    exact Nat.mul_le_mul (ih.trans (Nat.pow_le_pow_left (by omega) _)) le_rfl

/-- The product of a relation with the vector w. -/
lemma rel_dot {a : ℕ → ℤ} {v : ℕ → ℝ} (hv : ∀ j < n, ∑ s, L j s*w s = v j)
    (h : ∑ j ∈ range n, a j • L j = 0) : ∑ j ∈ range n, a j*v j = 0 := by
  have : ∑ j ∈ range n, a j*v j = ∑ s, ((∑ j ∈ range n, a j • L j) s : ℤ)*w s := by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← hv j (mem_range.mp hj),mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [this,h]; simp

/-- Values (p/q)^j with p prime to q: a row that is no pivot multiplies the index by q. -/
lemma mult_of_pow {p q : ℕ} (hq : 0 < q) (cp : Nat.Coprime q p) {c : ℝ} (c0 : c ≠ 0)
    (hv : ∀ j < n, ∑ s, L j s*w s = c*((p : ℝ)/q)^j) : Mult L n q := by
  intro i hi _ a h
  have e := rel_dot (n := i+1) (fun j hj => hv j (by omega)) h
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e2 : ∑ j ∈ range (i+1), (a j*(p : ℤ)^j*(q : ℤ)^(i-j)) = 0 := by
    have : ((∑ j ∈ range (i+1), (a j*(p : ℤ)^j*(q : ℤ)^(i-j)) : ℤ) : ℝ) =
        (q : ℝ)^i*c⁻¹*∑ j ∈ range (i+1), a j*(c*((p : ℝ)/q)^j) := by
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have : (q : ℝ)^i = q^(i-j)*q^j := by
        rw [← pow_add]; congr 1; have := mem_range.mp hj; omega
      rw [this,div_pow]; field_simp
    rw [e,mul_zero] at this
    exact_mod_cast this
  rw [sum_range_succ,Nat.sub_self,pow_zero,mul_one] at e2
  have d : (q : ℤ) ∣ ∑ j ∈ range i, (a j*(p : ℤ)^j*(q : ℤ)^(i-j)) := by
    refine dvd_sum fun j hj => ?_
    have := mem_range.mp hj
    exact (dvd_pow_self _ (by omega)).mul_left _
  have d2 : (q : ℤ) ∣ a i*(p : ℤ)^i := (dvd_add_right d).mp (e2 ▸ dvd_zero _)
  exact (IsCoprime.pow_right (Nat.isCoprime_iff_coprime.mpr cp)).dvd_of_dvd_mul_right d2

omit [Fintype ι] in
lemma piv_succ (n : ℕ) : (Pivot L n ∧ piv L (n+1) = insert n (piv L n)) ∨ piv L (n+1) = piv L n := by
  classical
  by_cases p : Pivot L n
  · left; refine ⟨p,?_⟩
    ext j; simp only [mem_piv,mem_insert]
    constructor
    · rintro ⟨h,q⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact .inr ⟨h,q⟩
      · exact .inl h
    · rintro (rfl | ⟨h,q⟩)
      · exact ⟨by omega,p⟩
      · exact ⟨by omega,q⟩
  · right
    ext j; simp only [mem_piv]
    constructor
    · rintro ⟨h,q⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact ⟨h,q⟩
      · exact absurd q p
    · rintro ⟨h,q⟩; exact ⟨by omega,q⟩

omit [Fintype ι] in
lemma row_zero (h : 0 < n) (z : piv L n = ∅) (s : ι) : L 0 s = 0 := by
  have p : ¬ Pivot L 0 := fun p => by
    have := mem_piv.mpr ⟨h,p⟩
    rw [z] at this; simp at this
  have e : qr L 0 = 0 := by simpa [Pivot] using p
  have := congrFun e s
  simpa [qr] using this

omit [Fintype ι] in
lemma piv_mono {m n : ℕ} (h : m ≤ n) : piv L m ⊆ piv L n := fun _ hj =>
  mem_piv.mpr ⟨(mem_piv.mp hj).1.trans_le h,(mem_piv.mp hj).2⟩

/-- **Lemma 1**, first estimate, for every beginning of the list of rows. -/
lemma step_one {E a : ℝ} (hE : 1 ≤ E) (hv : ∀ j < n, ∑ s, L j s*w s = (3/2 : ℝ)^j)
    (hb : ∀ j < n, ∀ s, |(L j s : ℝ)| ≤ E*2^(a*j)) :
    (n : ℝ) ≤ (piv L n).card*(1+Real.logb 2 ((piv L n).card*E))+a*∑ p ∈ piv L n, (p : ℝ) := by
  classical
  have hm : Mult L n 2 := mult_of_pow (p := 3) (q := 2) (c := 1) (by norm_num) (by norm_num) one_ne_zero
    (fun j hj => by rw [hv j hj]; norm_num)
  obtain ⟨c,-,h⟩ := index_le hm
  set m := (piv L n).card with hmd
  have mn : m ≤ n := (card_le_card fun j hj => mem_range.mpr (mem_piv.mp hj).1).trans_eq (card_range n)
  have E0 : 0 < E := by linarith
  have up : (2 : ℝ)^(n-m) ≤ m.factorial*∏ p : piv L n, (E*2^(a*(p : ℕ))) := by
    refine le_trans (b := |((Matrix.of fun p s : piv L n => L p (c s)).det : ℝ)|) ?_ ?_
    · rw [← Int.cast_abs,Int.abs_eq_natAbs]; exact_mod_cast h
    · have e : ((Matrix.of fun p s : piv L n => L p (c s)).det : ℝ) =
          (Matrix.of fun s p : piv L n => (L p (c s) : ℝ)).det := by
        rw [← Matrix.det_transpose]
        have := (Int.castRingHom ℝ).map_det (Matrix.of fun p s : piv L n => L p (c s)).transpose
        exact this
      rw [e,hmd,← Fintype.card_coe]
      exact det_cols fun s p => hb _ (mem_piv.mp p.2).1 _
  have pr : ∏ p : piv L n, (E*2^(a*(p : ℕ))) = E^m*(2 : ℝ)^(a*∑ p ∈ piv L n, (p : ℝ)) := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,mul_sum,
      Real.rpow_sum_of_pos two_pos,← prod_coe_sort (piv L n) fun p => (2 : ℝ)^(a*(p : ℝ))]
  rw [pr] at up
  rcases Nat.eq_zero_or_pos m with m0 | m0
  · have p0 : piv L n = ∅ := card_eq_zero.mp m0
    rw [m0,p0] at up ⊢
    simp only [Nat.sub_zero,Nat.factorial_zero,Nat.cast_one,pow_zero,sum_empty,mul_zero,
      Real.rpow_zero,mul_one] at up
    have : n = 0 := by
      by_contra ne
      have := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) ne
      linarith
    simp [this]
  · have mr : (0 : ℝ) < m := by exact_mod_cast m0
    have f : (m.factorial : ℝ) ≤ (m : ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
    have up2 : (2 : ℝ)^(n-m) ≤ (m*E)^m*(2 : ℝ)^(a*∑ p ∈ piv L n, (p : ℝ)) := by
      refine up.trans ?_
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_right f (by positivity)
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) up2
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
      Real.logb_rpow (by norm_num) (by norm_num),Real.logb_self_eq_one (by norm_num),
      Nat.cast_sub mn] at this
    linarith

/-- **Lemma 1.** -/
theorem lemma_one {E a : ℝ} (hE : 1 ≤ E) (ha : 0 < a)
    (hb : ∀ j ≤ k, ∀ s, |(L j s : ℝ)| ≤ E*2^(a*j)) (hv : ∀ j ≤ k, ∑ s, L j s*w s = (3/2 : ℝ)^j) :
    (k : ℝ)+1 ≤ (1+Real.logb 2 ((piv L (k+1)).card*E))*((1+a)^(piv L (k+1)).card-1)/a := by
  classical
  set D := 1+Real.logb 2 ((piv L (k+1)).card*E) with hD
  have pos1 : 1 ≤ (piv L (k+1)).card := by
    rw [Nat.one_le_iff_ne_zero,Ne,card_eq_zero]
    intro z
    have := hv 0 (by omega)
    have z := row_zero (by omega) z
    simp [z] at this
  have D1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ (piv L (k+1)).card*E := by
      have : (1 : ℝ) ≤ (piv L (k+1)).card := by exact_mod_cast pos1
      nlinarith
    have := Real.logb_nonneg (b := 2) (by norm_num) this
    linarith
  have st : ∀ n ≤ k+1, (n : ℝ) ≤ (piv L n).card*D+a*∑ p ∈ piv L n, (p : ℝ) := by
    intro n hn
    refine (step_one hE (fun j hj => hv j (by omega)) fun j _ => hb j (by omega)).trans ?_
    rcases Nat.eq_zero_or_pos (piv L n).card with z | z
    · rw [z]; simp
    · have z' : (0 : ℝ) < (piv L n).card := by exact_mod_cast z
      have c := card_le_card (piv_mono (L := L) hn)
      have c' : ((piv L n).card : ℝ) ≤ (piv L (k+1)).card := by exact_mod_cast c
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right c' (by linarith : (0 : ℝ) ≤ E))
      have : 1+Real.logb 2 ((piv L n).card*E) ≤ D := by rw [hD]; linarith
      nlinarith
  have main : ∀ n ≤ k+1, (piv L n).card*D+a*∑ p ∈ piv L n, (p : ℝ) ≤
      D*((1+a)^(piv L n).card-1)/a := by
    intro n
    induction n with
    | zero => intro _; simp [piv]
    | succ n ih =>
      intro hn
      have i := ih (by omega)
      have s := st n (by omega)
      rcases piv_succ (L := L) n with ⟨-,e⟩ | e
      · have nm : n ∉ piv L n := fun h => absurd (mem_piv.mp h).1 (by omega)
        rw [e,card_insert_of_notMem nm,sum_insert nm]
        rw [le_div_iff₀ ha] at i ⊢
        push_cast
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left s (mul_pos ha ha).le,mul_le_mul_of_nonneg_left i ha.le]
      · rw [e]; exact i
  have := (st (k+1) le_rfl).trans (main (k+1) le_rfl)
  push_cast at this
  exact this

/-- The minor of rows u_pΛ + E_p. -/
lemma det_near {P : Type*} [Fintype P] [DecidableEq P] {A M : Matrix P P ℝ} {u l : P → ℝ} {b C : ℝ}
    (hA : ∀ p s, A p s = u p*l s+M p s) (hu : ∀ p, |u p| ≤ b) (hl : ∀ s, |l s| ≤ C)
    (hM : ∀ p s, |M p s| ≤ C) (b1 : 1 ≤ b) :
    |A.det| ≤ (Fintype.card P+1).factorial*(b*C^Fintype.card P) := by
  have e : A.det = (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ s => -l s)
      (Matrix.of fun p _ => u p) M).det := by
    rw [Matrix.det_fromBlocks_one₁₁]
    congr 1
    ext p s
    rw [hA]
    simp [Matrix.mul_apply]; ring
  rw [e]
  have := det_cols (A := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ s => -l s)
    (Matrix.of fun p _ => u p) M) (B := Sum.elim (fun _ => b) fun _ => C) (by
      rintro (p | p) (s | s)
      · simpa using b1
      · simpa using hl s
      · simpa using hu p
      · simpa using hM p s)
  simpa [Fintype.card_sum,add_comm] using this

/-- **Proposition 4**, the powers of N and the minor. -/
theorem minor {N : ℕ} {C : ℝ} {l : ι → ℝ} {M : ℕ → ι → ℝ} (hN : 3 ≤ N) (odd : N.bodd = true) (hC : 1 ≤ C)
    (hv : ∀ j ≤ k, ∑ s, L j s*w s = ((N : ℝ)/2)^j)
    (hL : ∀ j ≤ k, ∀ s, (L j s : ℝ) = ((N : ℝ)/2)^j*l s+M j s) (hl : ∀ s, |l s| ≤ C)
    (hM : ∀ j ≤ k, ∀ s, |M j s| ≤ C) :
    ∃ m, 1 ≤ m ∧ m ≤ Fintype.card ι ∧ (2 : ℝ)^k ≤ (N*(m+1)*C)^m := by
  classical
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have N3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  let R : ℕ → ι → ℤ := fun i => L (k-i)
  have hR : ∀ j < k+1, ∑ s, R j s*w s = ((N : ℝ)/2)^k*(((2 : ℕ) : ℝ)/N)^j := by
    intro j hj
    rw [hv (k-j) (by omega)]
    have : ((N : ℝ)/2)^k = ((N : ℝ)/2)^(k-j)*((N : ℝ)/2)^j := by rw [← pow_add]; congr 1; omega
    rw [this,mul_assoc,← mul_pow]
    have : (N : ℝ)/2*((2 : ℕ)/N) = 1 := by push_cast; field_simp
    rw [this,one_pow,mul_one]
  have cp : Nat.Coprime N 2 := by
    rw [Nat.coprime_two_right,Nat.odd_iff,Nat.mod_two_of_bodd,odd]; rfl
  have hm : Mult R (k+1) N := mult_of_pow (by omega) cp (by positivity) hR
  obtain ⟨c,d0,h⟩ := index_le hm
  set m := (piv R (k+1)).card with hmd
  have m1 : 1 ≤ m := by
    rw [Nat.one_le_iff_ne_zero,hmd,Ne,card_eq_zero]
    intro z
    have := hR 0 (by omega)
    have z := row_zero (by omega) z
    simp only [z,Int.cast_zero,zero_mul,sum_const_zero,pow_zero,mul_one] at this
    have p : (0 : ℝ) < ((N : ℝ)/2)^k := by positivity
    linarith
  have mk : m ≤ k+1 :=
    (card_le_card fun j hj => mem_range.mpr (mem_piv.mp hj).1).trans_eq (card_range _)
  have md : m ≤ Fintype.card ι := by
    have := (piv_ind (L := R) (n := k+1)).fintype_card_le_finrank
    rwa [Fintype.card_coe,Module.finrank_fintype_fun_eq_card] at this
  refine ⟨m,m1,md,?_⟩
  have up : (N : ℝ)^(k+1-m) ≤ (m+1).factorial*(((N : ℝ)/2)^k*C^m) := by
    refine le_trans (b := |((Matrix.of fun p s : piv R (k+1) => R p (c s)).det : ℝ)|) ?_ ?_
    · rw [← Int.cast_abs,Int.abs_eq_natAbs]; exact_mod_cast h
    · have e : ((Matrix.of fun p s : piv R (k+1) => R p (c s)).det : ℝ) =
          (Matrix.of fun p s : piv R (k+1) => (R p (c s) : ℝ)).det :=
        (Int.castRingHom ℝ).map_det _
      rw [e,hmd,← Fintype.card_coe]
      refine det_near (P := piv R (k+1)) (u := fun p => ((N : ℝ)/2)^(k-(p : ℕ)))
        (l := fun s => l (c s)) (M := Matrix.of fun (p s : piv R (k+1)) => M (k-(p : ℕ)) (c s)) (fun p s => hL _ (by omega) _) ?_ (fun s => hl _)
        (fun p s => hM _ (by omega) _) (one_le_pow₀ (by linarith))
      intro p
      rw [abs_of_pos (by positivity)]
      exact pow_le_pow_right₀ (by linarith) (by omega)
  have f : ((m+1).factorial : ℝ) ≤ ((m : ℝ)+1)^m := by exact_mod_cast fac_le m
  have e1 : (N : ℝ)^k = (N : ℝ)^(k+1-m)*(N : ℝ)^(m-1) := by rw [← pow_add]; congr 1; omega
  have P : (0 : ℝ) < (N : ℝ)^(k+1-m) := by positivity
  have h1 : (2 : ℝ)^k ≤ (m+1).factorial*C^m*(N : ℝ)^(m-1) := by
    rw [div_pow,e1] at up
    have t : (0 : ℝ) < 2^k := by positivity
    have := mul_le_mul_of_nonneg_left up t.le
    have e2 : (2 : ℝ)^k*((m+1).factorial*((N : ℝ)^(k+1-m)*(N : ℝ)^(m-1)/2^k*C^m)) =
        (N : ℝ)^(k+1-m)*((m+1).factorial*C^m*(N : ℝ)^(m-1)) := by field_simp
    rw [e2,mul_comm] at this
    exact le_of_mul_le_mul_left this P
  refine h1.trans ?_
  rw [mul_pow,mul_pow]
  have h2 : (N : ℝ)^(m-1) ≤ (N : ℝ)^m := pow_le_pow_right₀ (by linarith) (by omega)
  have C0 : 0 < C^m := by positivity
  calc _ ≤ ((m : ℝ)+1)^m*C^m*(N : ℝ)^m := by gcongr
    _ = _ := by ring

end Kol.Bc
#print axioms Kol.Bc.lemma_one
#print axioms Kol.Bc.minor
