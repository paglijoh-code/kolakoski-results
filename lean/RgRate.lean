import RgSmooth

/-!
# structure/decoding-group-random-elements, §6: Theorem F, the survival rate

1/Pr(F_n > 0) = 2n + 2 log n + c + O((log n)/n).
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open Filter
open scoped Topology

/-! ### Two lemmas on sequences -/

/-- (2 + log n)/n. -/
noncomputable def ell (n : ℕ) : ℝ := (2+Real.log n)/n
lemma ell_step {n : ℕ} (hn : 1 ≤ n) : (1+Real.log n)/(n*(n+1)) ≤ ell n-ell (n+1) := by
  have p : (0:ℝ) < n := Nat.cast_pos.2 hn
  have l : Real.log ((n+1:ℕ):ℝ) ≤ Real.log n+1/n := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (n+1)/n by positivity)
    rw [Real.log_div (by positivity) p.ne'] at this
    have e : ((n:ℝ)+1)/n-1 = 1/n := by field_simp; ring
    push_cast; linarith
  unfold ell
  have q : (2+Real.log ((n+1:ℕ):ℝ))/((n+1:ℕ):ℝ) ≤ (2+(Real.log n+1/n))/(n+1) := by
    push_cast at l ⊢
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine le_trans (le_of_eq ?_) (sub_le_sub_left q _)
  field_simp; ring
lemma ell_zero : Tendsto ell atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 2
  have b : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)) atTop (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    exact this
  have := a.add b
  rw [add_zero] at this
  exact this.congr fun n => by unfold ell; rw [add_div]

/-- Steps of order (log n)/n² give a limit with error (log n)/n. -/
lemma limit_of {c : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ n, N ≤ n → |c (n+1)-c n| ≤ K*((1+Real.log n)/(n*(n+1)))) :
    ∃ L, ∀ n, N ≤ n → |c n-L| ≤ K*ell n := by
  have st : ∀ n, N ≤ n → |c (n+1)-c n| ≤ K*(ell n-ell (n+1)) := fun n hn =>
    (h n hn).trans (mul_le_mul_of_nonneg_left (ell_step (hN.trans hn)) hK)
  have t : ∀ n, N ≤ n → ∀ k, |c (n+k)-c n| ≤ K*(ell n-ell (n+k)) := fun n hn k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := st (n+k) (hn.trans (Nat.le_add_right _ _))
      calc _ = |(c (n+k+1)-c (n+k))+(c (n+k)-c n)| := by rw [sub_add_sub_cancel]; rfl
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add this ih)
        _ = _ := by rw [← add_assoc]; ring
  have lp : ∀ n, 0 ≤ ell n := fun n => by
    unfold ell
    have := Real.log_natCast_nonneg n
    positivity
  have cs : CauchySeq fun k => c (N+k) := by
    refine cauchySeq_of_le_tendsto_0 (fun k => 2*(K*ell (N+k))) (fun n m k hn hm => ?_) ?_
    · have a : ∀ i, k ≤ i → |c (N+i)-c (N+k)| ≤ K*ell (N+k) := fun i hi => by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
        have := t (N+k) (Nat.le_add_right _ _) d
        rw [← add_assoc]
        refine this.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (lp _)) hK)
      rw [Real.dist_eq]
      calc _ = |(c (N+n)-c (N+k))-(c (N+m)-c (N+k))| := by rw [sub_sub_sub_cancel_right]
        _ ≤ _ := abs_sub _ _
        _ ≤ _ := by linarith [a n hn,a m hm]
    · have := ((ell_zero.comp (tendsto_add_atTop_nat N)).const_mul K).const_mul 2
      rw [mul_zero,mul_zero] at this
      exact this.congr fun k => by show 2*(K*ell (k+N)) = _; rw [add_comm]
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨L,fun n hn => ?_⟩
  have u : Tendsto (fun k => |c n-c (N+k)|) atTop (𝓝 |c n-L|) := (hL.const_sub _).abs
  refine le_of_tendsto u (eventually_atTop.2 ⟨n-N,fun k hk => ?_⟩)
  have := t n hn (N+k-n)
  rw [show n+(N+k-n) = N+k by omega,abs_sub_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (lp _)) hK)

/-- Finitely many terms can be absorbed into the constant. -/
lemma absorb {f g : ℕ → ℝ} {C : ℝ} {N M : ℕ} (hg : ∀ n, M ≤ n → 0 < g n)
    (h : ∀ n, N ≤ n → M ≤ n → f n ≤ C*g n) : ∃ C', 0 ≤ C' ∧ ∀ n, M ≤ n → f n ≤ C'*g n := by
  refine ⟨|C|+∑ n ∈ range N, |f n/g n|,by positivity,fun n hn => ?_⟩
  have p := hg n hn
  by_cases q : N ≤ n
  · refine (h n q hn).trans (mul_le_mul_of_nonneg_right ?_ p.le)
    exact (le_abs_self C).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
  · have a : |f n/g n| ≤ ∑ n ∈ range N, |f n/g n| :=
      single_le_sum (f := fun n => |f n/g n|) (fun _ _ => abs_nonneg _) (mem_range.2 (not_le.1 q))
    rw [← div_le_iff₀ p]
    exact (le_abs_self _).trans (a.trans (le_add_of_nonneg_left (abs_nonneg _)))

/-! ### The survival probabilities -/

/-- **Pr(F_n > 0).** -/
noncomputable def sv (n : ℕ) : ℝ := hh n 0
open Classical in
/-- `sv n` is the share of the elements of G_n with a fixed string. -/
theorem sv_eq (n : ℕ) : sv n = (#((Gf n).filter fun g => ∃ z, g z = z):ℝ)/#(Gf n) := by
  unfold sv hh Ex
  congr 1
  rw [card_eq_sum_ones,sum_filter]
  push_cast
  refine sum_congr rfl fun g _ => ?_
  rw [wf_zero]
  have : 0 < fx n g ↔ ∃ z, g z = z := by
    unfold fx
    rw [sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _]
    constructor
    · rintro ⟨z,_,h⟩
      by_contra q
      rw [ite_eq_right fun e => q ⟨z,e⟩] at h; exact lt_irrefl _ h
    · rintro ⟨z,h⟩; exact ⟨z,mem_univ _,by rw [ite_eq_left h]; exact zero_lt_one⟩
  by_cases h : 0 < fx n g
  · rw [ite_eq_left h,ite_eq_left (this.1 h)]
  · rw [ite_eq_right h,ite_eq_right fun q => h (this.2 q)]

lemma sv_two : sv 2 = 1/4 := by unfold sv; rw [hh_two]; norm_num
lemma sv_nonneg (n : ℕ) : 0 ≤ sv n := hh_nonneg le_rfl zero_le_one n
lemma sv_a (n : ℕ) : 2*sv (n+2)^2 ≤ sv (n+2)-sv (n+3) := (four_a le_rfl zero_le_one n).1
lemma sv_b (n : ℕ) : sv (n+2)-sv (n+3) ≤ 2*sv (n+1)*sv (n+2) := (four_a le_rfl zero_le_one n).2
lemma sv_le (n : ℕ) : sv (n+2) ≤ 1/4 := by
  induction n with
  | zero => exact sv_two.le
  | succ n ih => have := sv_a n; have := sq_nonneg (sv (n+2)); linarith
/-- h_{j+1} ≥ h_j/2. -/
lemma sv_half (n : ℕ) : sv (n+2)/2 ≤ sv (n+3) := by
  cases n with
  | zero =>
    have : sv 2-sv 3 = 2*sv 2^2 := four_a_two
    rw [sv_two] at this ⊢; linarith
  | succ n =>
    have a := sv_b (n+1)
    have b := sv_le n
    have c := sv_nonneg (n+3)
    have := mul_le_mul_of_nonneg_right b c
    change sv (n+3)-sv (n+4) ≤ 2*sv (n+2)*sv (n+3) at a
    show sv (n+3)/2 ≤ sv (n+4)
    nlinarith
lemma sv_pos (n : ℕ) : 0 < sv (n+2) := by
  induction n with
  | zero => rw [sv_two]; norm_num
  | succ n ih => have := sv_half n; exact (half_pos ih).trans_le this
/-- 1/h_{j+1} − 1/h_j ≥ 2, so 1/h_n ≥ 2n. -/
lemma sv_inv (n : ℕ) : 2*((n:ℝ)+2) ≤ 1/sv (n+2) := by
  induction n with
  | zero => rw [sv_two]; norm_num
  | succ n ih =>
    have a := sv_a n
    have p := sv_pos n
    have q : 0 < sv (n+3) := sv_pos (n+1)
    have : 1/sv (n+2)+2 ≤ 1/sv (n+3) := by
      rw [div_add' _ _ _ p.ne',div_le_div_iff₀ p q]
      nlinarith
    show _ ≤ 1/sv (n+3)
    push_cast; linarith

/-- The increments: 0 ≤ 1/h_{j+1} − 1/h_j − 2 − 4h_j ≤ C h_j². -/
lemma sv_incr (n : ℕ) : 0 ≤ 1/sv (n+5)-1/sv (n+4)-2-4*sv (n+4) ∧
    1/sv (n+5)-1/sv (n+4)-2-4*sv (n+4) ≤ 100000000*sv (n+4)^2 := by
  have p : 0 < sv (n+4) := sv_pos (n+2)
  have q : 0 < sv (n+5) := sv_pos (n+3)
  have f := five_c n
  have h1 : sv (n+3)/2 ≤ sv (n+4) := sv_half (n+1)
  have l : sv (n+4) ≤ 1/4 := sv_le (n+2)
  have hf : sv (n+4)/2 ≤ sv (n+5) := sv_half (n+2)
  have h3 : sv (n+1) ≤ 16*sv (n+4) := by
    cases n with
    | zero =>
      have a : sv 1 ≤ 1 := by
        refine (Ex_mono fun g _ => (wz_01 g).2).trans_eq (Ex_const 1)
      have b := sv_half 0
      have c := sv_half 1
      rw [show sv (0+2) = 1/4 from sv_two] at b
      change sv 3/2 ≤ sv 4 at c
      change 1/4/2 ≤ sv 3 at b
      show sv 1 ≤ 16*sv 4
      linarith
    | succ n =>
      have a := sv_half n
      have b := sv_half (n+1)
      have c := sv_half (n+2)
      change sv (n+3)/2 ≤ sv (n+4) at b
      change sv (n+4)/2 ≤ sv (n+5) at c
      show sv (n+2) ≤ 16*sv (n+5)
      have := sv_nonneg (n+5)
      linarith
  have z1 := sv_nonneg (n+1)
  have z3 := sv_nonneg (n+3)
  change 0 ≤ sv (n+4)-sv (n+5)-2*sv (n+4)^2 ∧
    sv (n+4)-sv (n+5)-2*sv (n+4)^2 ≤ 32*sv (n+1)^2*sv (n+3)^2 at f
  generalize sv (n+4) = h at *
  generalize sv (n+5) = k at *
  have e2 : 32*sv (n+1)^2*sv (n+3)^2 ≤ 32768*h^4 := by
    have a : sv (n+1)^2 ≤ (16*h)^2 := pow_le_pow_left₀ z1 h3 2
    have b : sv (n+3)^2 ≤ (2*h)^2 := pow_le_pow_left₀ z3 (by linarith) 2
    calc _ = 32*(sv (n+1)^2*sv (n+3)^2) := by ring
      _ ≤ 32*((16*h)^2*(2*h)^2) := by gcongr
      _ = _ := by ring
  obtain ⟨f1,f2⟩ := f
  have f2 := f2.trans e2
  set e := h-k-2*h^2 with he
  have k' : k = h-2*h^2-e := by rw [he]; ring
  have id : 1/k-1/h-2-4*h = (e*(1+2*h+4*h^2)+8*h^4)/(h*k) := by
    have a : k ≠ 0 := q.ne'
    have b : h ≠ 0 := p.ne'
    field_simp
    rw [k']; ring
  rw [id]
  constructor
  · positivity
  · rw [div_le_iff₀ (mul_pos p q)]
    have h2 : h^2/2 ≤ h*k := by nlinarith
    have b1 : 1+2*h+4*h^2 ≤ 2 := by nlinarith
    calc _ ≤ 32768*h^4*2+8*h^4 := by
          have := mul_le_mul f2 b1 (by positivity) (by positivity)
          linarith
      _ ≤ 100000000*h^2*(h^2/2) := by nlinarith [pow_pos p 4]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- One step of the upper bound, for real numbers. -/
lemma up_step {x h k A : ℝ} (hx : 4 ≤ x) (p : 0 < h) (i : 2*x ≤ 1/h) (hA : 0 ≤ A)
    (a : 1/k-1/h-2-4*h ≤ A*h^2) :
    1/k-1/h ≤ 2+(4+A)*(Real.log (x+1)-Real.log x) := by
  have xp : 0 < x := by linarith
  have b : h ≤ 1/(2*x) := by
    rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ p] at i; linarith
  have d : 1/(2*x) ≤ Real.log (x+1)-Real.log x := by
    rw [← Real.log_div (by positivity) xp.ne']
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < (x+1)/x by positivity)
    refine le_trans ?_ this
    rw [inv_div,one_sub_div (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1 : h ≤ 1 := b.trans ((div_le_one (by positivity)).2 (by linarith))
  have h2 : h^2 ≤ h := by nlinarith
  have := mul_le_mul_of_nonneg_left (b.trans d) (show 0 ≤ 4+A by linarith)
  have := mul_le_mul_of_nonneg_left h2 hA
  linarith
/-- The upper bound for any sequence with such increments. -/
lemma up_seq {f : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (p : ∀ n, 0 < f n)
    (i : ∀ n : ℕ, 2*((n:ℝ)+4) ≤ 1/f n)
    (inc : ∀ n, 1/f (n+1)-1/f n-2-4*f n ≤ A*f n^2) (n : ℕ) :
    1/f n ≤ 2*((n:ℝ)+4)+(4+A)*(1+Real.log ((n:ℝ)+4))+1/f 0 := by
  induction n with
  | zero =>
    have l : 0 ≤ Real.log (((0:ℕ):ℝ)+4) := Real.log_nonneg (by norm_num)
    have : 0 ≤ (4+A)*(1+Real.log (((0:ℕ):ℝ)+4)) := by positivity
    have z : 0 ≤ 2*(((0:ℕ):ℝ)+4) := by positivity
    exact le_add_of_nonneg_left (add_nonneg z this)
  | succ n ih =>
    have u := up_step (by linarith [Nat.cast_nonneg (α := ℝ) n]) (p n) (i n) hA (inc n)
    have g : ((n+1:ℕ):ℝ)+4 = (n:ℝ)+4+1 := by push_cast; ring
    rw [g]
    linarith
lemma up_all {f : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (p : ∀ n, 0 < f (n+4))
    (i : ∀ n : ℕ, 2*((n:ℝ)+4) ≤ 1/f (n+4))
    (inc : ∀ n, 1/f (n+5)-1/f (n+4)-2-4*f (n+4) ≤ A*f (n+4)^2) :
    ∃ K, 0 ≤ K ∧ ∀ n : ℕ, 4 ≤ n → 1/f n ≤ 2*n+K*(1+Real.log n) := by
  have key := up_seq (f := fun n => f (n+4)) hA p i inc
  have s4 : 0 < 1/f (0+4) := one_div_pos.2 (p 0)
  refine ⟨4+A+1/f (0+4),by positivity,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have k : 1/f (m+4) ≤ 2*((m:ℝ)+4)+(4+A)*(1+Real.log ((m:ℝ)+4))+1/f (0+4) := key m
  have l : 0 ≤ Real.log ((m+4:ℕ):ℝ) := Real.log_natCast_nonneg _
  have c : ((m+4:ℕ):ℝ) = m+4 := by push_cast; ring
  rw [c] at l ⊢
  have q := mul_nonneg s4.le l
  linarith
lemma sv_low (n : ℕ) : 2*((n:ℝ)+4) ≤ 1/sv (n+4) := by
  have := sv_inv (n+2); push_cast at this
  exact le_trans (by linarith) this
/-- 1/h_n ≤ 2n + K(1 + log n). -/
lemma sv_up : ∃ K, 0 ≤ K ∧ ∀ n : ℕ, 4 ≤ n → 1/sv n ≤ 2*n+K*(1+Real.log n) :=
  up_all (A := 100000000) (by norm_num) (fun n => sv_pos (n+2)) sv_low fun n => (sv_incr n).2

/-- **Theorem F (survival)**: 1/Pr(F_n > 0) = 2n + 2 log n + c + O((log n)/n), n ≥ 2. -/
theorem theorem_F : ∃ c C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    |1/sv n-(2*n+2*Real.log n+c)| ≤ C*(Real.log n/n) := by
  obtain ⟨K,hK,up⟩ := sv_up
  let b : ℕ → ℝ := fun n => 1/sv n-2*n-2*Real.log n
  obtain ⟨L,hL⟩ := limit_of (c := b) (K := 100000000+2*K+4) (by positivity) (N := 4) (by norm_num)
      fun n hn => by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have a := sv_incr m
    have u := up (m+4) hn
    have p : 0 < sv (m+4) := sv_pos (m+2)
    have i : 2*((m:ℝ)+4) ≤ 1/sv (m+4) := by
      have := sv_inv (m+2); push_cast at this
      show _ ≤ 1/sv (m+2+2); linarith
    have l : 0 ≤ Real.log ((m+4:ℕ):ℝ) := Real.log_natCast_nonneg _
    have e : b (m+4+1)-b (m+4) = (1/sv (m+5)-1/sv (m+4)-2-4*sv (m+4))-(2/((m+4:ℕ):ℝ)-4*sv (m+4))
        +(2/((m+4:ℕ):ℝ)-2*(Real.log ((m+4+1:ℕ):ℝ)-Real.log ((m+4:ℕ):ℝ))) := by
      show 1/sv (m+5)-2*((m+4+1:ℕ):ℝ)-2*Real.log ((m+4+1:ℕ):ℝ)-
        (1/sv (m+4)-2*((m+4:ℕ):ℝ)-2*Real.log ((m+4:ℕ):ℝ)) = _
      push_cast; ring
    rw [e]
    have cs : ((m+4:ℕ):ℝ) = m+4 := by push_cast; ring
    have i' : 2*((m+4:ℕ):ℝ) ≤ 1/sv (m+4) := by rw [cs]; exact i
    have x4 : (4:ℝ) ≤ ((m+4:ℕ):ℝ) := by rw [cs]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have cs1 : ((m+4+1:ℕ):ℝ) = ((m+4:ℕ):ℝ)+1 := by push_cast; ring
    rw [cs1]
    generalize ((m+4:ℕ):ℝ) = x at *
    have xp : 0 < x := by linarith
    generalize sv (m+4) = h at *
    generalize 1/sv (m+5)-1/h-2-4*h = r at *
    have hb : h ≤ 1/(2*x) := by
      rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ p] at i'; linarith
    have r1 : r ≤ 100000000*((1+Real.log x)/(x*(x+1))) := by
      refine a.2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have : h^2 ≤ (1/(2*x))^2 := pow_le_pow_left₀ p.le hb 2
      refine this.trans ?_
      rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg l (sq_nonneg x)]
    have r2 : 0 ≤ 2/x-4*h ∧ 2/x-4*h ≤ 2*K*((1+Real.log x)/(x*(x+1))) := by
      constructor
      · have : 4*(1/(2*x)) = 2/x := by field_simp; ring
        linarith
      · have w : 1 ≤ h*(2*x+K*(1+Real.log x)) := by
          rwa [div_le_iff₀ p,mul_comm] at u
        have k : 2/x-4*h ≤ 2*(h*(K*(1+Real.log x)))/x := by
          rw [sub_le_iff_le_add,div_le_iff₀ xp,add_mul,div_mul_cancel₀ _ xp.ne']
          nlinarith
        have k2 : h*(K*(1+Real.log x)) ≤ 1/(2*x)*(K*(1+Real.log x)) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
        refine k.trans ?_
        rw [div_le_iff₀ xp]
        have : 1/(2*x)*(K*(1+Real.log x)) ≤ K*((1+Real.log x)/(x*(x+1)))*x := by
          rw [show 1/(2*x)*(K*(1+Real.log x)) = K*(1+Real.log x)/(2*x) by ring,
            show K*((1+Real.log x)/(x*(x+1)))*x = K*(1+Real.log x)/(x+1) by field_simp]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        linarith
    have r3 : 0 ≤ 2/x-2*(Real.log (x+1)-Real.log x) ∧
        2/x-2*(Real.log (x+1)-Real.log x) ≤ 4*((1+Real.log x)/(x*(x+1))) := by
      rw [← Real.log_div (by positivity) xp.ne']
      have s := Real.log_le_sub_one_of_pos (show (0:ℝ) < (x+1)/x by positivity)
      have t := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < (x+1)/x by positivity)
      have e1 : (x+1)/x-1 = 1/x := by field_simp; ring
      have e2 : 1-((x+1)/x)⁻¹ = 1/x-1/(x*(x+1)) := by field_simp; ring
      rw [e1] at s
      rw [e2] at t
      have e3 : 2/x = 2*(1/x) := by ring
      have e4 : 1/(x*(x+1)) ≤ (1+Real.log x)/(x*(x+1)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have e5 : 0 ≤ (1+Real.log x)/(x*(x+1)) := by positivity
      constructor <;> linarith
    have z : 0 ≤ (1+Real.log x)/(x*(x+1)) := by positivity
    have zK : 0 ≤ K*((1+Real.log x)/(x*(x+1))) := mul_nonneg hK z
    have a1 := a.1
    rw [abs_le]
    constructor <;> linarith [r2.1,r2.2,r3.1,r3.2]
  have ab := absorb (f := fun n => |1/sv n-(2*n+2*Real.log n+L)|) (g := fun n => Real.log n/n)
    (C := 4*(100000000+2*K+4)) (N := 4) (M := 2) (fun n hn => by
      have : (1:ℝ) < n := by exact_mod_cast hn
      exact div_pos (Real.log_pos this) (by linarith)) fun n hn _ => by
    have := hL n hn
    have e : b n-L = 1/sv n-(2*n+2*Real.log n+L) := by show 1/sv n-2*n-2*Real.log n-L = _; ring
    rw [e] at this
    refine this.trans ?_
    rw [show 4*(100000000+2*K+4)*(Real.log n/n) = (100000000+2*K+4)*(4*(Real.log n/n)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
    have l2 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    unfold ell
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨C,hC,k⟩ := ab
  exact ⟨L,C,hC,k⟩

/-- **The rate of p_n** (the share of fixed strings in `structure/fixed-columns`):
p_n = 2Pr(F_n > 0). -/
theorem pn_sv (n : ℕ) : pn (n+1) = 2*sv (n+1) := by
  classical
  let R : Pn (n+1) → ℝ := cut (wf (n+1) 0)
  have a := mean_L R (cut_off _)
  have b : Ex (n+1) R = sv (n+1) := (Ex_congr (cut_eq (wf_V 0))).symm
  rw [b] at a
  rw [← a]
  unfold pn
  congr 1
  rw [← sum_subset (Sn_sub (n+1)) fun g hg h => ?_]
  · rw [card_eq_sum_ones]
    push_cast
    refine sum_congr rfl fun g hg => ?_
    obtain ⟨h,z,hz⟩ := mem_Sn.1 hg
    show 1 = cut (wf (n+1) 0) g
    rw [cut_in _ h,wf_zero,ite_eq_left]
    unfold fx
    exact (sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).2 ⟨z,mem_univ _,by
      rw [ite_eq_left hz]; exact zero_lt_one⟩
  · show cut (wf (n+1) 0) g = 0
    rw [cut_in _ (mem_Hn.1 hg),wf_zero,ite_eq_right]
    intro q
    unfold fx at q
    obtain ⟨z,_,hz⟩ := (sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).1 q
    refine h (mem_Sn.2 ⟨mem_Hn.1 hg,z,?_⟩)
    by_contra r
    rw [ite_eq_right r] at hz; exact lt_irrefl _ hz

#print axioms theorem_F
#print axioms pn_sv
end Kol.Rg
