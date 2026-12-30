import FrFork
import FrFour
import LlHand

/-! first-repeats, Theorem 3: growth of the first repeat, from letter sums alone. -/
namespace Kol.Fr
open List Function Filter Kol.Hist
variable {n m x y a b p q : ℕ}

/-- Letter sums of the words of n letters of K lie between rm·n - C and rp·n + C, with constants
C₂, C₀ large enough for the induction. -/
structure Rate (rm rp C C2 C0 : ℝ) : Prop where
  one : 1 < rm
  le : rm ≤ rp
  C_nonneg : 0 ≤ C
  C2_nonneg : 0 ≤ C2
  C0_nonneg : 0 ≤ C0
  hC2 : C ≤ (rm-1)*C2
  hC0 : C+1 ≤ (rp-1)*C0
  lo : ∀ u v : ℕ, u ≤ v → rm*((v:ℝ)-u)-C ≤ (P v:ℝ)-P u
  hi : ∀ u v : ℕ, u ≤ v → (P v:ℝ)-P u ≤ rp*((v:ℝ)-u)+C

/-- By hand: 13n/9 - 44/9 ≤ letter sum ≤ 14n/9 + 44/9. -/
lemma hand (u v : ℕ) (uv : u ≤ v) :
    13*(v-u) ≤ 9*(P v-P u)+44 ∧ 9*(P v-P u) ≤ 14*(v-u)+44 := by
  have Lo := RO.sub_le_P_sub
  have Hi (x t : ℕ) : P (x+t)-P x ≤ 2*t := by
    have := P_sub_le (show x ≤ x+t by omega); omega
  obtain ⟨c,c1,c2⟩ : ∃ c, u ≤ P c ∧ P c ≤ u+1 := by
    obtain ⟨c,h1,h2⟩ := exists_run u
    rcases h1.eq_or_lt with e | l
    · exact ⟨c,e.ge,by omega⟩
    · exact ⟨c+1,h2.le,by have := P_succ_le c; omega⟩
  obtain ⟨d,d1,d2⟩ := exists_run v
  have d3 := P_succ_le d
  by_cases cd : c ≤ d
  · obtain ⟨t,r,ht,hr⟩ : ∃ t r, d = c+6*t+r ∧ r ≤ 5 := ⟨(d-c)/6,(d-c)%6,by omega,by omega⟩
    obtain ⟨m0,m1,m2,m3⟩ := Ll.many_runs c t
    have nine : P d ≤ P (c+6*t)+9 := by
      have mm := P_mono (show d ≤ c+6*t+5 by omega)
      generalize c+6*t = e at mm
      have s0 := P_succ e
      have s1 : P (e+2) = _ := P_succ (e+1)
      have s2 : P (e+3) = _ := P_succ (e+2)
      have s3 : P (e+4) = _ := P_succ (e+3)
      have s4 : P (e+5) = _ := P_succ (e+4)
      have z := FC.no_222 e
      have : val (k e)+val (k (e+1))+val (k (e+2)) ≤ 5 := by
        revert z
        cases k e <;> cases k (e+1) <;> cases k (e+2) <;> simp
      have i3 : val (k (e+3)) ≤ 2 := by cases k (e+3) <;> decide
      have i4 : val (k (e+4)) ≤ 2 := by cases k (e+4) <;> decide
      omega
    have g := P_mono (show c+6*t ≤ d by omega)
    have g0 := P_mono (show c ≤ c+6*t by omega)
    have a1 := Lo u (P c-u); have a2 := Hi u (P c-u)
    have b1 := Lo (P (c+6*t)) (P d-P (c+6*t)); have b2 := Hi (P (c+6*t)) (P d-P (c+6*t))
    have e1 := Lo (P d) (v-P d); have e2 := Hi (P d) (v-P d)
    rw [show u+(P c-u) = P c by omega] at a1 a2
    rw [show P (c+6*t)+(P d-P (c+6*t)) = P d by omega] at b1 b2
    rw [show P d+(v-P d) = v by omega] at e1 e2
    have q1 := P_mono c1
    have q2 := P_mono g
    have q3 := P_mono d1
    omega
  · have := P_mono (show d+1 ≤ c by omega)
    have a1 := Lo u (v-u); have a2 := Hi u (v-u)
    rw [show u+(v-u) = v by omega] at a1 a2
    omega

/-- The rates proved by hand. -/
theorem rate_hand : Rate (13/9) (14/9) 5 12 11 where
  one := by norm_num
  le := by norm_num
  C_nonneg := by norm_num
  C2_nonneg := by norm_num
  C0_nonneg := by norm_num
  hC2 := by norm_num
  hC0 := by norm_num
  lo u v h := by
    have := (hand u v h).1
    have m := P_mono h
    have : (13*((v:ℝ)-u)) ≤ 9*((P v:ℝ)-P u)+44 := by
      rw [← Nat.cast_sub h,← Nat.cast_sub m]; exact_mod_cast this
    linarith
  hi u v h := by
    have := (hand u v h).2
    have m := P_mono h
    have : (9*((P v:ℝ)-P u)) ≤ 14*((v:ℝ)-u)+44 := by
      rw [← Nat.cast_sub h,← Nat.cast_sub m]; exact_mod_cast this
    linarith

/-- The lifting lemma: the letter sum of the first repeated word, plus 1, is n⁺. -/
theorem lifting (h : (R n : ℕ∞) < L n) : ∃ a b, a < b ∧ b+n = R n ∧
    seg a (a+n) = seg b (b+n) ∧ R (P (b+n)-P b+1) ≤ F (R n) := by
  obtain ⟨a,b,l,e,w⟩ := R_spec n
  refine ⟨a,b,l,e,w,?_⟩
  have p : a.bodd = b.bodd := by
    refine parity (n := n) (lt_of_le_of_lt (Nat.cast_le.2 ?_) h) (by rwa [e]) w
    omega
  obtain ⟨len,g⟩ := expand w p
  have m := P_mono (show b ≤ b+n by omega)
  refine R_le (RO.P_lt_iff.2 l) ?_ (win_iff.2 fun i hi => g i (by omega))
  rw [← e]; unfold F; omega

section
variable {rm rp C C2 C0 : ℝ}

/-- The exponent. -/
noncomputable def expo (rm rp : ℝ) : ℝ := Real.log rp/Real.log rm

lemma Rate.expo_one (H : Rate rm rp C C2 C0) : 1 ≤ expo rm rp := by
  have := H.one
  rw [expo,one_le_div (Real.log_pos H.one)]
  exact Real.log_le_log (by linarith) H.le

lemma Rate.pow_le (H : Rate rm rp C C2 C0) {z : ℝ} {i : ℕ} (h : rm^i ≤ z) :
    rp^i ≤ z^(expo rm rp) := by
  have h1 := H.one
  have h2 := H.le
  have e : rm^(expo rm rp) = rp := by
    rw [Real.rpow_def_of_pos (by linarith),expo,mul_div_cancel₀ _ (Real.log_pos h1).ne',
      Real.exp_log (by linarith)]
  calc rp^i = (rm^i)^(expo rm rp) := by
        rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (by linarith),mul_comm,
          Real.rpow_mul (by linarith),e]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by linarith [H.expo_one])

lemma Rate.F_le (H : Rate rm rp C C2 C0) (N : ℕ) : (F N:ℝ)+C0 ≤ rp*(N+C0) := by
  have := H.hi 0 N (Nat.zero_le N)
  have h := H.hC0
  rw [P_zero] at this
  unfold F
  push_cast at this ⊢
  linarith

/-- first-repeats, Theorem 3(a). -/
theorem Rate.three_a (H : Rate rm rp C C2 C0) {n0 n1 : ℕ} (h0 : C2 < n0) (h01 : n0 ≤ n1)
    (h : ∀ n, n0 ≤ n → n < n1 → (R n : ℕ∞) < L n) :
    (R n1:ℝ) ≤ rp*(R n0+C0)*(((n1:ℝ)-C2)/(n0-C2))^(expo rm rp) := by
  have hr := H.one
  have hrp := H.le
  have c0 := H.C0_nonneg
  have p0 : 0 < (n0:ℝ)-C2 := by linarith
  have h01' : (n0:ℝ) ≤ n1 := by exact_mod_cast h01
  rcases h01.eq_or_lt with rfl | lt
  · rw [div_self p0.ne',Real.one_rpow]
    have : (0:ℝ) ≤ R n0 := Nat.cast_nonneg _
    nlinarith
  by_contra bad
  have Q : ∀ i : ℕ, ∃ m, n0 ≤ m ∧ m < n1 ∧ rm^i*((n0:ℝ)-C2) ≤ m-C2 ∧
      (R m:ℝ)+C0 ≤ rp^i*(R n0+C0) := by
    intro i
    induction i with
    | zero => exact ⟨n0,le_rfl,lt,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨m,m0,m1,g,g'⟩ := ih
      obtain ⟨a,b,l,e,w,up⟩ := lifting (h m m0 m1)
      have mono := P_mono (show b ≤ b+m by omega)
      have lo := H.lo b (b+m) (by omega)
      have grow := RO.sub_le_P_sub b m
      have up' : (R (P (b+m)-P b+1):ℝ) ≤ F (R m) := by exact_mod_cast up
      have F' := H.F_le (R m)
      have r2 : (R (P (b+m)-P b+1):ℝ)+C0 ≤ rp^(i+1)*(R n0+C0) := by
        have := mul_le_mul_of_nonneg_left g' (show 0 ≤ rp by linarith)
        rw [pow_succ]; linarith
      by_cases c : P (b+m)-P b+1 < n1
      · refine ⟨_,by omega,c,?_,r2⟩
        have := mul_le_mul_of_nonneg_left g (show 0 ≤ rm by linarith)
        have := H.hC2
        rw [pow_succ]
        push_cast [Nat.cast_sub mono] at lo ⊢
        linarith
      · exfalso
        refine bad ?_
        have m1' : (m:ℝ) ≤ n1 := by exact_mod_cast m1.le
        have k1 : rm^i ≤ ((n1:ℝ)-C2)/(n0-C2) := by rw [le_div_iff₀ p0]; linarith
        have k2 := H.pow_le k1
        have k3 : (R n1:ℝ) ≤ R (P (b+m)-P b+1) := by exact_mod_cast R_mono (not_lt.1 c)
        have k4 : rp^(i+1)*(R n0+C0) ≤
            rp*(R n0+C0)*(((n1:ℝ)-C2)/(n0-C2))^(expo rm rp) := by
          have : 0 ≤ rp*((R n0:ℝ)+C0) := by
            have : (0:ℝ) ≤ R n0 := Nat.cast_nonneg _
            exact mul_nonneg (by linarith) (by linarith)
          have := mul_le_mul_of_nonneg_left k2 this
          rw [pow_succ]; linarith
        linarith
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (((n1:ℝ)-C2)/(n0-C2)) hr
  obtain ⟨m,-,m1,g,-⟩ := Q i
  rw [div_lt_iff₀ p0] at hi
  have m1' : (m:ℝ) ≤ n1 := by exact_mod_cast m1.le
  linarith

lemma one_le_rpow_nat (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β) : (1:ℝ) ≤ (n:ℝ)^β :=
  Real.one_le_rpow (by exact_mod_cast hn) hβ

/-- first-repeats, Theorem 3(a), the alternative. -/
theorem Rate.three_alt (H : Rate rm rp C C2 C0) : (∃ᶠ n in atTop, (R n : ℕ∞) = L n) ∨
    ∃ C' : ℝ, ∀ n ≥ 1, (R n:ℝ) ≤ C'*(n:ℝ)^(expo rm rp) := by
  by_cases f : ∃ᶠ n in atTop, (R n : ℕ∞) = L n
  · exact Or.inl f
  right
  obtain ⟨N,hN⟩ := eventually_atTop.1 (not_frequently.1 f)
  obtain ⟨M,hM⟩ := exists_nat_gt C2
  set n0 := max N M with hn0
  have h0 : C2 < n0 := hM.trans_le (by exact_mod_cast le_max_right N M)
  have β := H.expo_one
  have p0 : 0 < (n0:ℝ)-C2 := by linarith
  have c0 := H.C0_nonneg
  have rp0 : 0 ≤ rp := by linarith [H.one,H.le]
  have R0 : (0:ℝ) ≤ R n0 := Nat.cast_nonneg _
  have A0 : 0 ≤ rp*((R n0:ℝ)+C0) := mul_nonneg rp0 (by linarith)
  have B0 : 0 ≤ (1/((n0:ℝ)-C2))^(expo rm rp) := Real.rpow_nonneg (by positivity) _
  refine ⟨rp*(R n0+C0)*(1/(n0-C2))^(expo rm rp)+R n0,fun n hn => ?_⟩
  have o := one_le_rpow_nat hn (show 0 ≤ expo rm rp by linarith)
  rcases le_total n n0 with l | l
  · have : (R n:ℝ) ≤ R n0 := by exact_mod_cast R_mono l
    nlinarith [mul_nonneg A0 B0]
  · have a := H.three_a h0 l fun m hm _ => lt_of_le_of_ne (R_le_L m)
      (hN m ((le_max_left N M).trans hm))
    have l' : (n0:ℝ) ≤ n := by exact_mod_cast l
    have z : (((n:ℝ)-C2)/(n0-C2))^(expo rm rp) ≤
        (1/((n0:ℝ)-C2))^(expo rm rp)*(n:ℝ)^(expo rm rp) := by
      rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
      refine Real.rpow_le_rpow (div_nonneg (by linarith) p0.le) ?_ (by linarith)
      rw [one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith [H.C2_nonneg]) p0.le
    have := mul_le_mul_of_nonneg_left z A0
    have : 0 ≤ (R n0:ℝ)*(n:ℝ)^(expo rm rp) := by positivity
    linarith

end

/-! ### The words W_j -/

/-- ℓ_j(x): the length of W_j(x) = K(P^j(x), F^j(x)]. -/
def ell (j x : ℕ) : ℕ := F^[j] x-P^[j] x

lemma iter_le_F (j x : ℕ) : P^[j] x ≤ F^[j] x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact (P_mono ih).trans (Nat.le_succ _)

lemma F_eq (j x : ℕ) : F^[j] x = P^[j] x+ell j x := by
  have := iter_le_F j x; unfold ell; omega

lemma ell_succ (j x : ℕ) : ell (j+1) x = P (F^[j] x)-P (P^[j] x)+1 := by
  have := P_mono (iter_le_F j x)
  unfold ell
  rw [iterate_succ_apply',iterate_succ_apply']
  change P (F^[j] x)+1-_ = _
  omega

/-- W_j depends only on the column. -/
theorem word_eq (e : Col p = Col q) (j : ℕ) : ell j p = ell j q ∧
    seg (P^[j] p) (F^[j] p) = seg (P^[j] q) (F^[j] q) := by
  induction j with
  | zero => simp [ell,seg_self]
  | succ j ih =>
    obtain ⟨l,w⟩ := ih
    rw [F_eq,F_eq,← l] at w
    obtain ⟨g1,g2⟩ := expand w (congrFun e j)
    have l' : ell (j+1) p = ell (j+1) q := by
      rw [ell_succ,ell_succ,F_eq,F_eq,← l,g1]
    refine ⟨l',?_⟩
    rw [F_eq,F_eq,← l',win_iff,iterate_succ_apply',iterate_succ_apply']
    intro i hi
    rw [ell_succ,F_eq] at hi
    exact g2 i (by omega)

lemma ell_four (j x : ℕ) : (4/3:ℝ)^j ≤ ell j x+1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := P_growth (iter_le_F j x)
    have : 4*(ell j x+1) ≤ 3*(ell (j+1) x+1) := by rw [ell_succ]; unfold ell; omega
    have : (4*((ell j x:ℝ)+1)) ≤ 3*(ell (j+1) x+1) := by exact_mod_cast this
    rw [pow_succ]; linarith

section
variable {rm rp C C2 C0 : ℝ}

lemma Rate.ell_step (H : Rate rm rp C C2 C0) (j x : ℕ) :
    rm*(ell j x)-C+1 ≤ ell (j+1) x := by
  have := H.lo _ _ (iter_le_F j x)
  have m := P_mono (iter_le_F j x)
  rw [ell_succ]
  unfold ell
  push_cast [Nat.cast_sub m,Nat.cast_sub (iter_le_F j x)]
  linarith

lemma Rate.F_iter (H : Rate rm rp C C2 C0) (j x : ℕ) : (F^[j] x:ℝ)+C0 ≤ rp^j*(x+C0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := H.F_le (F^[j] x)
    have := mul_le_mul_of_nonneg_left ih (show 0 ≤ rp by linarith [H.one,H.le])
    rw [iterate_succ_apply',pow_succ]; linarith

lemma R_ell (l : p < q) (e : Col p = Col q) (j : ℕ) : R (ell j p) ≤ F^[j] q := by
  obtain ⟨g,w⟩ := word_eq e j
  rw [F_eq,F_eq,← g] at w
  refine R_le ?_ (by rw [F_eq j q,← g]) w
  exact iter_lt l j
where iter_lt {p q : ℕ} (l : p < q) (j : ℕ) : P^[j] p < P^[j] q := by
        induction j with
        | zero => exact l
        | succ j ih => rw [iterate_succ_apply',iterate_succ_apply']; exact RO.P_lt_iff.2 ih

/-- first-repeats, Theorem 3(b). -/
theorem Rate.three_b (H : Rate rm rp C C2 C0) (nd : ¬ DC) :
    ∃ C' : ℝ, ∀ n ≥ 1, (R n:ℝ) ≤ C'*(n:ℝ)^(expo rm rp) := by
  classical
  obtain ⟨p,q,l,e⟩ := not_DC.1 nd
  have h1 := H.one
  have h2 := H.le
  have c0 := H.C0_nonneg
  obtain ⟨j0,hj0⟩ := pow_unbounded_of_one_lt (C2+2) (show (1:ℝ) < 4/3 by norm_num)
  have start : 1 ≤ (ell j0 p:ℝ)-C2 := by linarith [ell_four j0 p]
  have grow : ∀ i, rm^i ≤ (ell (j0+i) p:ℝ)-C2 := by
    intro i
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have := H.ell_step (j0+i) p
      have := mul_le_mul_of_nonneg_left ih (show 0 ≤ rm by linarith)
      have := H.hC2
      rw [pow_succ,← Nat.add_assoc]; linarith
  have β := H.expo_one
  have rp0 : 0 ≤ rp := by linarith
  have T0 : 0 ≤ rp^(j0+1)*((q:ℝ)+C0) := by positivity
  refine ⟨F^[j0] q+rp^(j0+1)*(q+C0),fun n hn => ?_⟩
  have o := one_le_rpow_nat hn (show 0 ≤ expo rm rp by linarith)
  have ex : ∃ i, n ≤ ell (j0+i) p := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (n:ℝ) h1
    refine ⟨i,?_⟩
    have := grow i
    have := H.C2_nonneg
    exact_mod_cast (show (n:ℝ) ≤ ell (j0+i) p by linarith)
  have g1 := Nat.find_spec ex
  have g2 := fun i (hi : i < Nat.find ex) => Nat.find_min ex hi
  generalize Nat.find ex = i at g1 g2
  have up : (R n:ℝ) ≤ F^[j0+i] q := by exact_mod_cast (R_mono g1).trans (R_ell l e _)
  have F0 : (0:ℝ) ≤ F^[j0] q := Nat.cast_nonneg _
  rcases i with _ | i
  · rw [Nat.add_zero] at up
    have a := mul_le_mul_of_nonneg_left o F0
    have b := mul_nonneg T0 (zero_le_one.trans o)
    linarith
  · have g : (ell (j0+i) p:ℝ) ≤ n := by exact_mod_cast (not_le.1 (g2 i (Nat.lt_succ_self i))).le
    have k := H.pow_le (show rm^i ≤ (n:ℝ) by linarith [grow i,H.C2_nonneg])
    have f := H.F_iter (j0+(i+1)) q
    have : rp^(j0+(i+1))*((q:ℝ)+C0) = rp^(j0+1)*(q+C0)*rp^i := by ring
    have := mul_le_mul_of_nonneg_left k T0
    have := mul_nonneg F0 (zero_le_one.trans o)
    linarith

/-- The Corollary to Theorem 3. -/
theorem Rate.corollary (H : Rate rm rp C C2 C0)
    (h : ∀ C' : ℝ, ∃ n ≥ 1, C' < R n/(n:ℝ)^(expo rm rp)) :
    DC ∧ ∃ᶠ n in atTop, (R n : ℕ∞) = L n ∧ bn n = 0 := by
  have no : ¬ ∃ C' : ℝ, ∀ n ≥ 1, (R n:ℝ) ≤ C'*(n:ℝ)^(expo rm rp) := by
    rintro ⟨C',b⟩
    obtain ⟨n,hn,l⟩ := h C'
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)] at l
    linarith [b n hn]
  refine ⟨?_,?_⟩
  · by_contra nd; exact no (H.three_b nd)
  · exact (H.three_alt.resolve_right no).mono fun n e => ⟨e,bn_zero e⟩

end

/-- The exponent by hand is below 1.2016. -/
theorem expo_hand : expo (13/9) (14/9) < 1.2016 := by
  have a : Real.log ((14/9)^129) < Real.log ((13/9)^155) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at a
  have p : 0 < Real.log (13/9) := Real.log_pos (by norm_num)
  rw [expo,div_lt_iff₀ p]
  push_cast at a
  linarith

end Kol.Fr
