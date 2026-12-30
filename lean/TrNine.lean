import TrEarly

/-! first-repeats, Theorem 9: the equivalences under a rate for prefixes, P(N) = λN + o(N^τ). -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist Kol.Fr
variable {a b c h i j l m n s x y : ℕ} {u v w : ℕ × ℕ}

/-- (9.1): P(N) = λN + o(N^τ). -/
def Pre (lam tau : ℝ) : Prop := Tendsto (fun N : ℕ => ((P N:ℝ)-lam*N)/(N:ℝ)^tau) atTop (𝓝 0)

lemma pre_small {lam tau : ℝ} (H : Pre lam tau) {ε : ℝ} (he : 0 < ε) :
    ∃ K ≥ 0, ∀ N : ℕ, |(P N:ℝ)-lam*N| ≤ ε*(N:ℝ)^tau+K := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (H.eventually (Metric.ball_mem_nhds 0 he))
  refine ⟨∑ i ∈ Finset.range (M+1), |(P i:ℝ)-lam*i|,Finset.sum_nonneg fun i _ => abs_nonneg _,fun N => ?_⟩
  have p0 : (0:ℝ) ≤ (N:ℝ)^tau := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases c : N < M+1
  · have := Finset.single_le_sum (f := fun i : ℕ => |(P i:ℝ)-lam*i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 c)
    have : 0 ≤ ε*(N:ℝ)^tau := by positivity
    linarith
  · have h := hM N (by omega)
    have N1 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have pp : 0 < (N:ℝ)^tau := Real.rpow_pos_of_pos N1 _
    rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos pp,div_lt_iff₀ pp] at h
    have : 0 ≤ ∑ i ∈ Finset.range (M+1), |(P i:ℝ)-lam*i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith

/-- C·y^τ is below εy + K. -/
lemma sub_linear {tau : ℝ} (t0 : 0 < tau) (t1 : tau < 1) {C ε : ℝ} (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ K ≥ 0, ∀ y : ℝ, 1 ≤ y → C*y^tau ≤ ε*y+K := by
  have t := (tendsto_rpow_neg_atTop (show 0 < 1-tau by linarith)).const_mul C
  rw [mul_zero] at t
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (t.eventually_lt_const he)
  refine ⟨C*(max Y 1)^tau,by positivity,fun y hy => ?_⟩
  have y0 : 0 < y := by linarith
  have K0 : 0 ≤ C*(max Y 1)^tau := by positivity
  by_cases c : Y ≤ y
  · have e : y^tau = y*y^(-(1-tau)) := by
      rw [← Real.rpow_one_add' y0.le (by linarith)]; congr 1; ring
    have := mul_le_mul_of_nonneg_right (hY y c).le y0.le
    rw [e]; linarith
  · have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow y0.le ((not_le.1 c).le.trans (le_max_left Y 1)) t0.le) hC
    have : 0 ≤ ε*y := by positivity
    linarith

/-- first-repeats, (9.2). -/
theorem iter_rate {G : ℕ → ℕ} {lam tau C : ℝ} (l1 : 1 < lam) (t0 : 0 < tau) (t1 : tau < 1) (hC : 0 ≤ C)
    (hG : ∀ x : ℕ, |(G x:ℝ)-lam*x| ≤ C*(1+x)^tau) :
    ∃ D ≥ 0, ∀ h x : ℕ, |(G^[h] x:ℝ)-lam^h*x| ≤ D*lam^h*(1+x)^tau := by
  have l0 : 0 < lam := by linarith
  set μ := lam^((1+1/tau)/2) with hμ
  have ti : 1 < 1/tau := by rw [lt_div_iff₀ t0]; linarith
  have m1 : lam < μ := by
    conv_lhs => rw [← Real.rpow_one lam]
    exact Real.rpow_lt_rpow_of_exponent_lt l1 (by linarith)
  have m2 : μ^tau < lam := by
    rw [hμ,← Real.rpow_mul l0.le]
    conv_rhs => rw [← Real.rpow_one lam]
    refine Real.rpow_lt_rpow_of_exponent_lt l1 ?_
    have : (1+1/tau)/2*tau = (tau+1)/2 := by field_simp
    linarith
  have m0 : 0 < μ := by linarith
  obtain ⟨K,K0,hK⟩ := sub_linear t0 t1 hC (show 0 < μ-lam by linarith)
  set Z := (K+1)/(μ-1) with hZ
  have Z0 : 0 ≤ Z := div_nonneg (by linarith) (by linarith)
  have Ze : Z*(μ-1) = K+1 := div_mul_cancel₀ _ (by linarith)
  have grow : ∀ i x : ℕ, 1+(G^[i] x:ℝ)+Z ≤ μ^i*(1+x+Z) := fun i x => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply']
      have a := (abs_le.1 (hG (G^[i] x))).2
      have b := hK (1+(G^[i] x:ℝ)) (by linarith [(G^[i] x).cast_nonneg (α := ℝ)])
      have c := mul_le_mul_of_nonneg_left ih m0.le
      rw [pow_succ]
      nlinarith
  set ρ := μ^tau/lam with hρ
  have r0 : 0 ≤ ρ := by positivity
  have r1 : ρ < 1 := by rw [hρ,div_lt_one l0]; exact m2
  set D := C*(1+Z)^tau/lam with hD
  have D0 : 0 ≤ D := by positivity
  have gs : ∀ h, ∑ i ∈ Finset.range h, ρ^i ≤ (1-ρ)⁻¹ := fun h => by
    rw [← tsum_geometric_of_lt_one r0 r1]
    exact (summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun i _ => pow_nonneg r0 i
  have main : ∀ h x : ℕ, |(G^[h] x:ℝ)-lam^h*x| ≤ lam^h*(D*(1+x)^tau*∑ i ∈ Finset.range h, ρ^i) := fun h x => by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [iterate_succ_apply']
      have x0 : (0:ℝ) ≤ x := Nat.cast_nonneg _
      have g0 : (0:ℝ) ≤ G^[h] x := Nat.cast_nonneg _
      have a := hG (G^[h] x)
      have b : (1+(G^[h] x:ℝ))^tau ≤ (μ^tau)^h*((1+Z)^tau*(1+x)^tau) := by
        rw [← Real.mul_rpow (by linarith) (by linarith),← Real.rpow_natCast (μ^tau) h,← Real.rpow_mul m0.le,
          mul_comm tau,Real.rpow_mul m0.le,Real.rpow_natCast,← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.rpow_le_rpow (by linarith) ?_ t0.le
        have := grow h x
        have : μ^h*(1+x+Z) ≤ μ^h*((1+Z)*(1+x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_nonneg Z0 x0]
        linarith
      have c := mul_le_mul_of_nonneg_left b hC
      have e : C*((μ^tau)^h*((1+Z)^tau*(1+x)^tau)) = lam^(h+1)*(D*(1+x)^tau*ρ^h) := by
        rw [hD,hρ,div_pow]; field_simp; ring
      have f := mul_le_mul_of_nonneg_left ih l0.le
      rw [Finset.sum_range_succ]
      have t := abs_add_le ((G (G^[h] x):ℝ)-lam*(G^[h] x)) (lam*((G^[h] x:ℝ)-lam^h*x))
      rw [abs_mul lam,abs_of_pos l0] at t
      rw [show (G (G^[h] x):ℝ)-lam^(h+1)*x = (G (G^[h] x):ℝ)-lam*(G^[h] x)+lam*((G^[h] x:ℝ)-lam^h*x) by ring]
      refine t.trans ((add_le_add (a.trans (c.trans e.le)) f).trans (le_of_eq ?_))
      ring
  refine ⟨D*(1-ρ)⁻¹,mul_nonneg D0 (inv_nonneg.2 (by linarith)),fun h x => (main h x).trans ?_⟩
  calc _ ≤ lam^h*(D*(1+x)^tau*(1-ρ)⁻¹) := by have := gs h; gcongr
    _ = _ := by ring

lemma pre_bound {lam tau : ℝ} (t0 : 0 < tau) (H : Pre lam tau) :
    ∃ C ≥ 0, ∀ x : ℕ, |(P x:ℝ)-lam*x| ≤ C*(1+x)^tau ∧ |(Fr.F x:ℝ)-lam*x| ≤ C*(1+x)^tau := by
  obtain ⟨K,K0,hK⟩ := pre_small H one_pos
  refine ⟨K+2,by linarith,fun x => ?_⟩
  have x0 : (0:ℝ) ≤ x := Nat.cast_nonneg _
  have a : (x:ℝ)^tau ≤ (1+x)^tau := Real.rpow_le_rpow x0 (by linarith) t0.le
  have b : (1:ℝ) ≤ (1+x)^tau := Real.one_le_rpow (by linarith) t0.le
  have c := hK x
  have d : K ≤ K*(1+x:ℝ)^tau := le_mul_of_one_le_right K0 b
  have e : |(P x:ℝ)-lam*x|+1 ≤ (K+2)*(1+x)^tau := by linarith
  refine ⟨by linarith,?_⟩
  have : (Fr.F x:ℝ)-lam*x = (P x-lam*x)+1 := by unfold Fr.F; push_cast; ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]; exact e

/-- Step 2: (9.1) gives (∗). -/
theorem star_pre {lam tau : ℝ} (l1 : 1 < lam) (t0 : 0 < tau) (t1 : tau < 1) (H : Pre lam tau) : Star := by
  intro ε he
  obtain ⟨C,C0,hC⟩ := pre_bound t0 H
  obtain ⟨D,D0,hD⟩ := iter_rate l1 t0 t1 C0 fun x => (hC x).1
  obtain ⟨K,K0,hK⟩ := sub_linear t0 t1 (show 0 ≤ (2+ε)*D by positivity) (show 0 < ε/2 by positivity)
  obtain ⟨B,hB⟩ := (A_top.eventually_gt_atTop ((K+2+2*ε)/(ε/2))).exists
  refine ⟨B,fun v hv h => ?_⟩
  rw [div_lt_iff₀ (by positivity)] at hB
  have pv := row_pc hv
  have v2 : v.2 ≤ N B := by
    have := (desc_pc root_pc hv).2.2; exact this
  have NB : (N B:ℝ) = A B+1 := by rw [A_eq]; ring
  have l0 : 0 < lam^h := by positivity
  have l2 : 1 ≤ lam^h := one_le_pow₀ l1.le
  set X : ℝ := (1+(N B:ℝ))^tau with hX
  have mono : ∀ z : ℕ, z ≤ N B → (1+(z:ℝ))^tau ≤ X := fun z hz => by
    have : (z:ℝ) ≤ N B := Nat.cast_le.2 hz
    exact Real.rpow_le_rpow (by positivity) (by linarith) t0.le
  have k := hK (1+N B) (by linarith [(N B).cast_nonneg (α := ℝ)])
  have a1 := (abs_le.1 (hD h v.2)).2
  have a2 := (abs_le.1 (hD h v.1)).1
  have b1 := mul_le_mul_of_nonneg_left (mono _ v2) (mul_nonneg D0 l0.le)
  have b2 := mul_le_mul_of_nonneg_left (mono _ (pv.lt.le.trans v2)) (mul_nonneg D0 l0.le)
  have a3 := (abs_le.1 (hD h (N B))).1
  have le2 : (v.2:ℝ) ≤ v.1+2 := by exact_mod_cast pv.le
  have up : L h v ≤ lam^h*(2+2*D*X) := by
    unfold L
    have := mul_le_mul_of_nonneg_left le2 l0.le
    linarith
  have top : P^[h] (N B) = N (B+h) := it_add h B 2
  have dn : lam^h*(N B-D*X-1) ≤ A (B+h) := by
    rw [A_eq,← top]; linarith
  have Ap : 0 < A (B+h) := lt_of_lt_of_le one_pos (A_pos _)
  unfold q
  rw [div_lt_iff₀ Ap]
  refine up.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left dn he.le))
  rw [mul_left_comm]
  refine mul_lt_mul_of_pos_left ?_ l0
  rw [← hX,NB] at k
  rw [NB]
  linarith

/-- Step 3: chains of words. -/
theorem chain_long {rm rp C C2 C0 lam tau : ℝ} (H : Rate rm rp C C2 C0) (lr : rm < lam)
    (te : lam^tau = rm) (t0 : 0 < tau) (hp : Pre lam tau) {n e : ℕ → ℕ} (hn : ∀ j, n j ≤ e j)
    (hs : ∀ j, n (j+1) = P (e j)-P (e j-n j)+1) (h0 : C2 < n 0) {E : ℝ} (hE : ∀ j, (e j:ℝ) ≤ E*lam^j) :
    ∃ c > 0, ∀ j, c*lam^j ≤ n j := by
  have r1 := H.one
  have l1 : 1 < lam := r1.trans lr
  have l0 : 0 < lam := by linarith
  have r0 : 0 < rm := by linarith
  have E0 : 0 ≤ E := by have := hE 0; rw [pow_zero,mul_one] at this; exact (Nat.cast_nonneg _).trans this
  have cast : ∀ j, (n (j+1):ℝ) = P (e j)-P (e j-n j)+1 := fun j => by
    rw [hs j,Nat.cast_add,Nat.cast_sub (P_mono (Nat.sub_le _ _)),Nat.cast_one]
  have cs : ∀ j, ((e j-n j:ℕ):ℝ) = e j-n j := fun j => Nat.cast_sub (hn j)
  set c' := (n 0:ℝ)-C2 with hc'
  have c0 : 0 < c' := by linarith
  have low : ∀ j, c'*rm^j ≤ n j-C2 := fun j => by
    induction j with
    | zero => simp [hc']
    | succ j ih =>
      have a := H.lo (e j-n j) (e j) (Nat.sub_le _ _)
      rw [cs] at a
      have := mul_le_mul_of_nonneg_left ih r0.le
      have := H.hC2
      rw [cast,pow_succ]; linarith
  set ε := c'*(lam-rm)/2 with hε
  have e0 : 0 < ε := by have : 0 < lam-rm := by linarith
                        positivity
  obtain ⟨K,K0,hK⟩ := pre_small hp (show 0 < ε/(4*(E^tau+1)) by positivity)
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((2*K+1)/(ε/2)) r1
  have small : ∀ j, J ≤ j → |(n (j+1):ℝ)-lam*n j| ≤ ε*rm^j := fun j hj => by
    have rj : (2*K+1)/(ε/2) < rm^j := hJ.trans_le (pow_le_pow_right₀ r1.le hj)
    rw [div_lt_iff₀ (by positivity)] at rj
    have bd : ∀ z : ℕ, z ≤ e j → |(P z:ℝ)-lam*z| ≤ ε/4*rm^j+K := fun z hz => by
      refine (hK z).trans ?_
      have z1 : (z:ℝ)^tau ≤ E^tau*rm^j := by
        have : (z:ℝ) ≤ E*lam^j := (Nat.cast_le.2 hz).trans (hE j)
        refine (Real.rpow_le_rpow (Nat.cast_nonneg _) this t0.le).trans (le_of_eq ?_)
        rw [Real.mul_rpow E0 (by positivity),← Real.rpow_natCast lam,← Real.rpow_mul l0.le,mul_comm (j:ℝ),
          Real.rpow_mul l0.le,te,Real.rpow_natCast]
      have Et : 0 ≤ E^tau := Real.rpow_nonneg E0 _
      have : ε/(4*(E^tau+1))*(z:ℝ)^tau ≤ ε/4*rm^j := by
        calc _ ≤ ε/(4*(E^tau+1))*((E^tau+1)*rm^j) := by
              refine mul_le_mul_of_nonneg_left (z1.trans ?_) (by positivity)
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by field_simp
      linarith
    have a := abs_le.1 (bd _ le_rfl)
    have b := abs_le.1 (bd _ (Nat.sub_le (e j) (n j)))
    rw [cs] at b
    rw [cast,abs_le]
    constructor <;> linarith [a.1,a.2,b.1,b.2]
  have lin : ∀ i, lam^i*(c'/2*rm^J) ≤ n (J+i)-c'/2*rm^(J+i) := fun i => by
    induction i with
    | zero =>
      have := low J; have := H.C2_nonneg
      rw [pow_zero,one_mul,Nat.add_zero]; linarith
    | succ i ih =>
      have a := (abs_le.1 (small (J+i) (by omega))).1
      have b := mul_le_mul_of_nonneg_left ih l0.le
      have d : ε*rm^(J+i) = c'/2*lam*rm^(J+i)-c'/2*(rm^(J+i)*rm) := by rw [hε]; ring
      rw [d] at a
      rw [← Nat.add_assoc,pow_succ lam,pow_succ rm (J+i)]; linarith
  have rJ : 1 ≤ rm^J := one_le_pow₀ r1.le
  have lJ : 0 < lam^J := by positivity
  refine ⟨c'/2/lam^J,by positivity,fun j => ?_⟩
  have C2n := H.C2_nonneg
  by_cases q : J ≤ j
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le q
    have a := lin i
    have b : c'/2/lam^J*lam^(J+i) = lam^i*(c'/2) := by rw [pow_add]; field_simp
    have d : lam^i*(c'/2) ≤ lam^i*(c'/2*rm^J) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) rJ) (by positivity)
    have f : 0 ≤ c'/2*rm^(J+i) := by positivity
    rw [b]; linarith
  · have a := low j
    have b : 1 ≤ rm^j := one_le_pow₀ r1.le
    have d : c' ≤ c'*rm^j := le_mul_of_one_le_right c0.le b
    have f : c'/2/lam^J*lam^j ≤ c'/2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ lJ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1.le (by omega)) (by linarith)
    linarith

/-- Steps 4 and 5: such a chain of repeated words gives R(n) = O(n). -/
theorem chain_linear {rm rp C C2 C0 lam tau : ℝ} (H : Rate rm rp C C2 C0) (lr : rm < lam)
    (te : lam^tau = rm) (t0 : 0 < tau) (t1 : tau < 1) (hp : Pre lam tau) {n e : ℕ → ℕ} (hn : ∀ j, n j ≤ e j)
    (hs : ∀ j, n (j+1) = P (e j)-P (e j-n j)+1) (h0 : C2 < n 0) (hF : ∀ j, e j ≤ Fr.F^[j] (e 0))
    (hR : ∀ j, R (n j) ≤ e j) : ∃ D : ℝ, ∀ n : ℕ, 1 ≤ n → (R n:ℝ) ≤ D*n := by
  classical
  have l1 : 1 < lam := H.one.trans lr
  have l0 : 0 < lam := by linarith
  obtain ⟨Z,Z0,hZ⟩ := pre_bound t0 hp
  obtain ⟨D,D0,hD⟩ := iter_rate l1 t0 t1 Z0 fun x => (hZ x).2
  set E := (e 0:ℝ)+D*(1+(e 0:ℝ))^tau with hE
  have E0 : 0 ≤ E := by positivity
  have he : ∀ j, (e j:ℝ) ≤ E*lam^j := fun j => by
    have a : (e j:ℝ) ≤ Fr.F^[j] (e 0) := Nat.cast_le.2 (hF j)
    have b := (abs_le.1 (hD j (e 0))).2
    rw [hE,add_mul]; linarith
  obtain ⟨c,c0,hc⟩ := chain_long H lr te t0 hp hn hs h0 he
  refine ⟨E+E*lam/c,fun m hm => ?_⟩
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ex : ∃ j, m ≤ n j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((m:ℝ)/c) l1
    rw [div_lt_iff₀ c0] at hj
    exact ⟨j,by exact_mod_cast (show (m:ℝ) ≤ n j by linarith [hc j])⟩
  have g1 := Nat.find_spec ex
  have g2 := fun i hi => not_le.1 (Nat.find_min ex (m := i) hi)
  generalize Nat.find ex = j at g1 g2
  have up : (R m:ℝ) ≤ E*lam^j := by
    refine le_trans ?_ (he j)
    exact_mod_cast (R_mono g1).trans (hR j)
  rcases j with _ | j
  · rw [pow_zero,mul_one] at up
    have a : E ≤ E*m := le_mul_of_one_le_right E0 m1
    have b : 0 ≤ E*lam/c*m := by positivity
    linarith
  · have a : (n j:ℝ) ≤ m := by exact_mod_cast (g2 j (Nat.lt_succ_self j)).le
    have b : lam^j ≤ m/c := by rw [le_div_iff₀ c0]; linarith [hc j]
    have d : E*lam^(j+1) ≤ E*lam/c*m := by
      calc _ = E*lam*lam^j := by ring
        _ ≤ E*lam*(m/c) := mul_le_mul_of_nonneg_left b (by positivity)
        _ = _ := by ring
    have f : 0 ≤ E*m := by positivity
    linarith

section
variable {rm rp C C2 C0 lam tau : ℝ}

/-- Step 5. -/
theorem nine_linear (H : Rate rm rp C C2 C0) (lr : rm < lam) (te : lam^tau = rm) (t0 : 0 < tau) (t1 : tau < 1)
    (hp : Pre lam tau) (nd : ¬DC) : ∃ D : ℝ, ∀ n : ℕ, 1 ≤ n → (R n:ℝ) ≤ D*n := by
  obtain ⟨p,r,l,e⟩ := not_DC.1 nd
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (C2+1) (show (1:ℝ) < 4/3 by norm_num)
  refine chain_linear H lr te t0 t1 hp (n := fun j => ell (J+j) r) (e := fun j => Fr.F^[J+j] r)
    (fun j => by unfold ell; omega) (fun j => ?_) (by have := ell_four J r; change C2 < (ell J r:ℝ); linarith) (fun j => ?_)
    (fun j => ?_)
  · change ell (J+j+1) r = _
    rw [ell_succ]
    have := F_eq (J+j) r
    rw [show Fr.F^[J+j] r-ell (J+j) r = P^[J+j] r by omega]
  · rw [← iterate_add_apply,show j+(J+0) = J+j by omega]
  · rw [← (word_eq e (J+j)).1]; exact R_ell l e _

/-- Step 4. -/
theorem nine_four (H : Rate rm rp C C2 C0) (lr : rm < lam) (te : lam^tau = rm) (t0 : 0 < tau) (t1 : tau < 1)
    (hp : Pre lam tau) (dc : DC) : ∃ᶠ n in atTop, (R n:ℕ∞) = Fr.L n := by
  by_contra no
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 (not_frequently.1 no)
  have lt : ∀ n, n0 ≤ n → (R n:ℕ∞) < Fr.L n := fun n hn => lt_of_le_of_ne (R_le_L n) (hn0 n hn)
  obtain ⟨M,hM⟩ := exists_nat_gt (max C2 n0)
  have M1 := (le_max_left _ _).trans_lt hM
  have M2 : n0 ≤ M := by exact_mod_cast ((le_max_right _ _).trans_lt hM).le
  let nx : ℕ → ℕ := fun n => P (R n)-P (R n-n)+1
  let ns : ℕ → ℕ := fun j => nx^[j] M
  have le : ∀ n, n ≤ R n := fun n => by obtain ⟨a,b,-,h,-⟩ := R_spec n; omega
  have grow : ∀ n, n ≤ nx n := fun n => by
    have := PL.P_add_le (R n-n) n
    rw [Nat.sub_add_cancel (le n)] at this
    change n ≤ P (R n)-P (R n-n)+1; omega
  have big : ∀ j, M ≤ ns j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      change M ≤ nx^[j+1] M
      rw [iterate_succ_apply']; exact ih.trans (grow _)
  have st : ∀ j, ns (j+1) = nx (ns j) := fun j => iterate_succ_apply' _ _ _
  obtain ⟨D,hD⟩ := chain_linear H lr te t0 t1 hp (n := ns) (e := fun j => R (ns j)) (fun j => le _) st M1
    (fun j => by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        obtain ⟨a,b,-,hb,-,g⟩ := lifting (lt (ns j) (M2.trans (big j)))
        rw [hb,show b = R (ns j)-ns j by omega] at g
        rw [iterate_succ_apply']
        rw [st]
        exact g.trans (Nat.succ_le_succ (P_mono ih))) (fun j => le_rfl)
  have fr := far_R (star_pre (H.one.trans lr) t0 t1 hp) dc
  obtain ⟨n,h1,h2⟩ := ((fr.eventually_gt_atTop D).and (eventually_ge_atTop 1)).exists
  have : (0:ℝ) < n := by exact_mod_cast h2
  rw [lt_div_iff₀ this] at h1
  linarith [hD n h2]

/-- If no word of n letters has a conflict, some word of n letters has both next letters. -/
lemma bn_top (h : Fr.L n = ⊤) : bn n ≠ 0 := by
  classical
  obtain ⟨a,b,ab,-,e⟩ := R_spec n
  have ex : ∃ i, k (a+i) ≠ k (b+i) := by
    by_contra! q
    refine Restart.aperiodic (b-a) (by omega) a fun i hi => ?_
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [q t]; congr 1; omega
  have g1 := Nat.find_spec ex
  have g2 := fun i hi => not_not.1 (Nat.find_min ex (m := i) hi)
  generalize Nat.find ex = i at g1 g2
  have ni : n ≤ i := by
    by_contra q; exact g1 (win_iff.1 e i (by omega))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' ni
  have w : seg (a+t) (a+t+n) = seg (b+t) (b+t+n) := win_iff.2 fun s hs => by
    rw [Nat.add_assoc,Nat.add_assoc]; exact g2 (t+s) (by omega)
  have : seg (a+t) (a+t+n) ∈ Bw n := by
    refine ⟨a+t,b+t,?_,?_,rfl,w.symm,by rw [Nat.add_assoc,Nat.add_assoc]; exact g1⟩ <;>
      · rw [h]; exact ENat.natCast_lt_top _
  exact (Set.ncard_pos (Bw_finite n)).2 ⟨_,this⟩ |>.ne'

/-- first-repeats, Theorem 9 (under a rate for prefixes, which is open): r = rm, τ = ln r/ln λ. -/
theorem theorem_nine (H : Rate rm rp C C2 C0) (lr : rm < lam) (hp : Pre lam (Real.log rm/Real.log lam)) :
    FarL ∧
    [DC, Tendsto (fun n : ℕ => (R n:ℝ)/n) atTop atTop, ∃ᶠ n in atTop, (R n:ℕ∞) = Fr.L n,
      ∃ᶠ n in atTop, bn n = 0, ∃ b0 : ℕ, ∃ᶠ n in atTop, Fr.L n ≠ ⊤ ∧ bn n ≤ b0].TFAE ∧
    (¬DC → (∃ D : ℝ, ∀ n : ℕ, 1 ≤ n → (R n:ℝ) ≤ D*n) ∧ ∀ B : ℕ, ∀ᶠ n in atTop, Fr.L n ≠ ⊤ → B < bn n) := by
  have r1 := H.one
  have l1 : 1 < lam := r1.trans lr
  have a := Real.log_pos r1
  have b := Real.log_pos l1
  have t0 : 0 < Real.log rm/Real.log lam := div_pos a b
  have t1 : Real.log rm/Real.log lam < 1 := by
    rw [div_lt_one b]; exact Real.log_lt_log (by linarith) lr
  have te : lam^(Real.log rm/Real.log lam) = rm := by
    rw [Real.rpow_def_of_pos (by linarith),mul_div_cancel₀ _ b.ne',Real.exp_log (by linarith)]
  have st := star_pre l1 t0 t1 hp
  have fl := far_L st
  have no : ¬DC → (∃ D : ℝ, ∀ n : ℕ, 1 ≤ n → (R n:ℝ) ≤ D*n) ∧
      ∀ B : ℕ, ∀ᶠ n in atTop, Fr.L n ≠ ⊤ → B < bn n := fun nd => by
    obtain ⟨D,hD⟩ := nine_linear H lr te t0 t1 hp nd
    exact ⟨⟨D,hD⟩,(late fl hD).2⟩
  refine ⟨fl,?_,no⟩
  tfae_have 1 → 2 := far_R st
  tfae_have 2 → 1 := fun h => by
    by_contra nd
    obtain ⟨D,hD⟩ := (no nd).1
    obtain ⟨n,h1,h2⟩ := ((h.eventually_gt_atTop D).and (eventually_ge_atTop 1)).exists
    have : (0:ℝ) < n := by exact_mod_cast h2
    rw [lt_div_iff₀ this] at h1
    linarith [hD n h2]
  tfae_have 1 → 3 := nine_four H lr te t0 t1 hp
  tfae_have 3 → 4 := fun h => h.mono fun n e => bn_zero e
  tfae_have 4 → 5 := fun h => ⟨0,h.mono fun n e => ⟨fun z => bn_top z e,e.le⟩⟩
  tfae_have 5 → 1 := fun ⟨b0,h⟩ => by
    by_contra nd
    obtain ⟨n,⟨h1,h2⟩,h3⟩ := (h.and_eventually ((no nd).2 b0)).exists
    exact absurd (h3 h1) (by omega)
  tfae_finish

end

/-- Theorem 9 with r = 13/9, by hand. -/
theorem nine_hand {lam : ℝ} (lr : 13/9 < lam) (hp : Pre lam (Real.log (13/9)/Real.log lam)) :
    FarL ∧
    [DC, Tendsto (fun n : ℕ => (R n:ℝ)/n) atTop atTop, ∃ᶠ n in atTop, (R n:ℕ∞) = Fr.L n,
      ∃ᶠ n in atTop, bn n = 0, ∃ b0 : ℕ, ∃ᶠ n in atTop, Fr.L n ≠ ⊤ ∧ bn n ≤ b0].TFAE ∧
    (¬DC → (∃ D : ℝ, ∀ n : ℕ, 1 ≤ n → (R n:ℝ) ≤ D*n) ∧ ∀ B : ℕ, ∀ᶠ n in atTop, Fr.L n ≠ ⊤ → B < bn n) :=
  theorem_nine rate_hand lr hp

end Kol.Tr
