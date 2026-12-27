import RunsCore
import KolakoskiCore.ChvatalCert

/-! column-match-runs: a persistent pair mass forces a definite imbalance. -/
namespace Kol.Runs
open Filter Topology

/-- Growth of the squares, and the comparison of power series. -/
lemma series {r : ℕ → ℝ} {w : ℕ → ℝ} {L x c : ℝ} (r0 : 0 < r 0) (rp : ∀ i, 0 ≤ r i)
    (rL : ∀ i, r i ≤ L^i) (L0 : 0 < L) (Lx : L < x)
    (h : ∀ i, c*∑ m ∈ (Finset.range 17).filter (· ≤ i), w m*r (i-m) ≤ r i) :
    c*∑ m ∈ Finset.range 17, w m/x^m ≤ 1 := by
  have x0 : 0 < x := L0.trans Lx
  let a : ℕ → ℝ := fun i => r i/x^i
  have ap : ∀ i, 0 ≤ a i := fun i => div_nonneg (rp i) (pow_pos x0 i).le
  have sm : Summable a := by
    refine Summable.of_nonneg_of_le ap (fun i => ?_)
      (summable_geometric_of_lt_one (div_nonneg L0.le x0.le) ((div_lt_one x0).2 Lx))
    rw [div_pow]
    exact div_le_div_of_nonneg_right (rL i) (pow_pos x0 i).le
  have S0 : 0 < ∑' i, a i := by
    refine sm.tsum_pos ap 0 ?_
    change 0 < r 0/x^0
    rw [pow_zero,div_one]; exact r0
  have hm : ∀ m, HasSum (fun i => if m ≤ i then w m/x^m*a (i-m) else 0)
      (w m/x^m*∑' i, a i) := by
    intro m
    rw [← hasSum_nat_add_iff' m]
    have z : ∑ i ∈ Finset.range m, (if m ≤ i then w m/x^m*a (i-m) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have := Finset.mem_range.1 hi
      exact ite_eq_right (by omega)
    rw [z,sub_zero]
    refine (sm.hasSum.mul_left (w m/x^m)).congr_fun ?_
    intro i
    rw [ite_eq_left (by omega),Nat.add_sub_cancel]
  have tot := (hasSum_sum (s := Finset.range 17) fun m _ => hm m).mul_left c
  have le := hasSum_le (fun i => ?_) tot sm.hasSum
  · rw [← Finset.sum_mul,← mul_assoc] at le
    exact le_of_mul_le_mul_right (by linarith) S0
  · have := div_le_div_of_nonneg_right (h i) (pow_pos x0 i).le
    refine le_trans (le_of_eq ?_) this
    rw [mul_div_assoc,Finset.sum_div,Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with q
    · change w m/x^m*(r (i-m)/x^(i-m)) = _
      rw [div_mul_div_comm,← pow_add,Nat.add_sub_cancel' q]
    · rfl

lemma ultra (U : Ultrafilter ℕ) {f : ℕ → ℝ} {B : ℝ} (h : ∀ n, f n ∈ Set.Icc 0 B) :
    ∃ a, Tendsto f U (𝓝 a) := by
  obtain ⟨a,-,ha⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map f)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall h)))
  exact ⟨a,ha⟩

lemma card_Et (t M : ℕ) : (Et t M).card ≤ M*M := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,Finset.card_range]
lemma R_sub (t M : ℕ) : R t M ⊆ Et t M := Finset.filter_subset _ _
lemma Et_anti {s t : ℕ} (h : s ≤ t) (M : ℕ) : Et t M ⊆ Et s M := by
  intro z hz
  obtain ⟨a,b⟩ := mem_Et.1 hz
  exact mem_Et.2 ⟨a,(Hist.phs_iff s).2 fun j hj => (Hist.phs_iff t).1 b j (by omega)⟩
lemma R_anti {s t : ℕ} (h : s ≤ t) (M : ℕ) : R t M ⊆ R s M :=
  Finset.filter_subset_filter _ (Et_anti h M)

/-- If the histories keep a positive pair mass at every depth, the matches cannot make up a share c
of the pairs. -/
theorem criterion {c l1 l : ℝ} (T : ∀ m < 17, low m [] = v m)
    (hl : ∀ᶠ N : ℕ in atTop, (P N : ℝ)+1 ≤ l1*N) (l0 : 0 < l1) (ll : l1 < l) (c0 : 0 < c)
    (big : 1 < c*∑ m ∈ Finset.range 17, (wt m : ℝ)/(l^2)^m)
    (hyp : ∃ᶠ t in atTop, ∀ᶠ N : ℕ in atTop, c*((Et t N).card : ℝ) ≤ (R t N).card)
    {ε : ℝ} (e0 : 0 < ε) : ∃ t, ∀ᶠ N : ℕ in atTop, ((Et t N).card : ℝ) ≤ ε*(N : ℝ)^2 := by
  by_contra! g
  have g' : ∀ t, ∃ N : ℕ, N ≥ t+1 ∧ ε*(N : ℝ)^2 < (Et t N).card := fun t =>
    frequently_atTop.1 (g t) (t+1)
  choose N hN mass using g'
  obtain ⟨N0,hN0⟩ := eventually_atTop.1 hl
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have UT : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have Np : ∀ n, (0 : ℝ) < N n := fun n => by
    have := hN n; exact_mod_cast (by omega : 0 < N n)
  have Ntop : Tendsto (fun n => (N n : ℝ)) U atTop := by
    refine (tendsto_natCast_atTop_atTop.comp ?_).mono_left UT
    exact tendsto_atTop_mono (fun n => show n ≤ N n by have := hN n; omega) tendsto_id
  have three : ∀ i n, (sz i (N n) : ℝ) ≤ 3^i*N n := by
    intro i n
    induction i with
    | zero => rw [pow_zero,one_mul]; exact le_rfl
    | succ i ih =>
      have a : ∀ y, P y ≤ 2*y := fun y => by
        induction y with
        | zero => exact P_zero.le
        | succ y ih => 
          have s := P_succ y
          have : val (k y) ≤ 2 := by cases k y <;> decide
          omega
      have a := a (sz i (N n))
      have p : 1 ≤ sz i (N n) := by
        have := sz_ge i (N n); have := hN n; omega
      have : sz (i+1) (N n) ≤ 3*sz i (N n) := by
        rw [sz_succ]; omega
      have : (sz (i+1) (N n) : ℝ) ≤ 3*sz i (N n) := by exact_mod_cast this
      rw [pow_succ]; nlinarith
  have shrink : ∀ i, ∀ᶠ n in (U : Filter ℕ), (sz i (N n) : ℝ) ≤ l1^i*N n := by
    intro i
    have ev : ∀ᶠ n in (U : Filter ℕ), N0 ≤ n := UT (eventually_ge_atTop N0)
    filter_upwards [ev] with n hn
    induction i with
    | zero => rw [pow_zero,one_mul]; exact le_rfl
    | succ i ih =>
      have := hN0 (sz i (N n)) (by have := sz_ge i (N n); have := hN n; omega)
      rw [sz_succ,pow_succ]
      push_cast
      nlinarith
  have bdd : ∀ (F : ℕ → ℕ → Finset (ℕ × ℕ)), (∀ t M, (F t M).card ≤ M*M) → ∀ t i n,
      ((F t (sz i (N n))).card : ℝ)/(N n : ℝ)^2 ∈ Set.Icc 0 ((3^i)^2) := by
    intro F hF t i n
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (pow_pos (Np n) 2),← mul_pow]
    have a : ((F t (sz i (N n))).card : ℝ) ≤ sz i (N n)*sz i (N n) := by exact_mod_cast hF _ _
    have b := three i n
    have : (0 : ℝ) ≤ sz i (N n) := Nat.cast_nonneg _
    nlinarith
  have cR : ∀ t M, (R t M).card ≤ M*M := fun t M =>
    (Finset.card_le_card (R_sub t M)).trans (card_Et t M)
  choose EE hE using fun t i => ultra U (bdd Et card_Et t i)
  choose DD hD using fun t i => ultra U (bdd R cR t i)
  have D0 : ∀ t i, 0 ≤ DD t i := fun t i => ge_of_tendsto' (hD t i) fun n => (bdd R cR t i n).1
  have Dan : ∀ i s t, s ≤ t → DD t i ≤ DD s i := fun i s t h =>
    le_of_tendsto_of_tendsto' (hD t i) (hD s i) fun n =>
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (R_anti h _))
        (pow_pos (Np n) 2).le
  have DE : ∀ t i, DD t i ≤ EE t i := fun t i =>
    le_of_tendsto_of_tendsto' (hD t i) (hE t i) fun n =>
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (R_sub _ _))
        (pow_pos (Np n) 2).le
  have Elow : ∀ t, ε ≤ EE t 0 := by
    intro t
    refine ge_of_tendsto (hE t 0) ?_
    have ev : ∀ᶠ n in (U : Filter ℕ), t ≤ n := UT (eventually_ge_atTop t)
    filter_upwards [ev] with n hn
    rw [le_div_iff₀ (pow_pos (Np n) 2)]
    refine (mass n).le.trans ?_
    exact_mod_cast Finset.card_le_card (Et_anti hn (N n))
  have Dup : ∀ t i, DD t i ≤ (l1^2)^i := by
    intro t i
    refine le_of_tendsto (hD t i) ?_
    filter_upwards [shrink i] with n hn
    rw [div_le_iff₀ (pow_pos (Np n) 2)]
    have a : ((R t (sz i (N n))).card : ℝ) ≤ sz i (N n)*sz i (N n) := by exact_mod_cast cR _ _
    have : (0 : ℝ) ≤ sz i (N n) := Nat.cast_nonneg _
    calc _ ≤ _ := a
      _ ≤ (l1^i*N n)*(l1^i*N n) := mul_le_mul hn hn this (this.trans hn)
      _ = _ := by rw [← pow_mul,mul_comm 2 i,pow_mul]; ring
  have share : ∃ᶠ t in atTop, ∀ i, c*EE t i ≤ DD t i := by
    refine hyp.mono fun t ht i => ?_
    refine le_of_tendsto_of_tendsto ((hE t i).const_mul c) (hD t i) ?_
    obtain ⟨M0,hM0⟩ := eventually_atTop.1 ht
    have ev : ∀ᶠ n in (U : Filter ℕ), M0 ≤ n := UT (eventually_ge_atTop M0)
    filter_upwards [ev] with n hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hM0 _ (by have := sz_ge i (N n); have := hN n; omega))
      (pow_pos (Np n) 2).le
  have age : ∀ t i, ∑ m ∈ (Finset.range 17).filter (· ≤ i), (wt m : ℝ)*DD (t+m) (i-m) ≤
      EE t i := by
    intro t i
    have small : Tendsto (fun n => 13746*(sz i (N n) : ℝ)/(N n : ℝ)^2) U (𝓝 0) := by
      have z : Tendsto (fun n => 13746*3^i/(N n : ℝ)) U (𝓝 0) := Ntop.const_div_atTop _
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) z
      rw [div_le_div_iff₀ (pow_pos (Np n) 2) (Np n)]
      have := three i n
      have := Np n
      nlinarith [mul_le_mul_of_nonneg_right (three i n) (Np n).le]
    have lhs := tendsto_finsetSum ((Finset.range 17).filter (· ≤ i)) fun m _ =>
      (hD (t+m) (i-m)).const_mul (wt m : ℝ)
    have rhs := (hE t i).add small
    rw [add_zero] at rhs
    refine le_of_tendsto_of_tendsto' lhs rhs fun n => ?_
    have a := ages T t i (N n)
    have a' : ∑ m ∈ (Finset.range 17).filter (· ≤ i), (wt m : ℝ)*(R (t+m) (sz (i-m) (N n))).card ≤
        (Et t (sz i (N n))).card+13746*sz i (N n) := by exact_mod_cast a
    rw [← add_div]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right a' (pow_pos (Np n) 2).le)
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => (mul_div_assoc _ _ _).symm
  have bb : ∀ i, BddBelow (Set.range fun t => DD t i) := fun i =>
    ⟨0,by rintro _ ⟨t,rfl⟩; exact D0 t i⟩
  let r : ℕ → ℝ := fun i => ⨅ t, DD t i
  have rle : ∀ t i, r i ≤ DD t i := fun t i => ciInf_le (bb i) t
  have low' : ∀ i q, (∀ t, q ≤ EE t i) → c*q ≤ r i := by
    intro i q hq
    refine le_ciInf fun t => ?_
    obtain ⟨s,hs,h⟩ := frequently_atTop.1 share t
    exact ((mul_le_mul_of_nonneg_left (hq s) c0.le).trans (h i)).trans (Dan i t s hs)
  have final := series (r := r) (w := fun m => (wt m : ℝ)) (L := l1^2) (x := l^2) (c := c)
    ((mul_pos c0 e0).trans_le (low' 0 ε Elow)) (fun i => le_ciInf fun t => D0 t i)
    (fun i => (rle 0 i).trans (Dup 0 i)) (pow_pos l0 2)
    (by nlinarith) (fun i => low' i _ fun t => (Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (rle (t+m) (i-m)) (Nat.cast_nonneg _)).trans (age t i))
  linarith

/-- A prefix of length N has sum at most 14N/9 up to a constant, by the kernel-checked depth-4
certificate. -/
theorem prefix_sum (N : ℕ) : 9*(P N : ℤ) ≤ 14*N+180 := by
  have cut : ∃ n, N ≤ P^[4] n ∧ P^[4] n ≤ N+16 := by
    have hex : ∃ n, N ≤ P^[4] n := ⟨N,le_P_iter 4 N⟩
    classical
    refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
    rcases h : Nat.find hex with _|m
    · have : P^[4] 0 = 0 := Function.iterate_fixed P_zero 4
      rw [this]; omega
    · have a := Nat.find_min hex (show m < Nat.find hex by omega)
      have b : P^[4] (m+1)-P^[4] m ≤ 2^4 := by simpa using iter_sub_le 4 (Nat.le_succ m)
      omega
  obtain ⟨n,h1,h2⟩ := cut
  have b := Ch.bound_of_check Ch.check_small (List.replicate 3 false++[true]) (by simp) (pre n)
  simp only [Ch.gainW,Ch.gw,Ch.Wf_rep_comp,length_comp,length_pre,Ch.count_comp,
    Bool.not_false] at b
  have c : (pre N).count true ≤ (pre (P^[4] n)).count true := by
    rw [pre_take h1]; exact (List.take_sublist _ _).count_le true
  have s : P N = N+(pre N).count true := by
    have := valsum_eq (pre N)
    rw [length_pre] at this
    exact this
  have c' : ((pre N).count true : ℤ) ≤ (pre (P^[4] n)).count true := by exact_mod_cast c
  have h2' : (P^[4] n : ℤ) ≤ N+16 := by exact_mod_cast h2
  have s' : (P N : ℤ) = N+(pre N).count true := by exact_mod_cast s
  linarith

end Kol.Runs
#print axioms Kol.Runs.criterion
#print axioms Kol.Runs.prefix_sum
