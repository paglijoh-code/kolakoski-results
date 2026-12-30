import SingleTouch

/-! singleton-doubling: one-sided control of the doubling difference is the same as convergence
(results/returns/singleton-doubling). The proof replaces the local limit profiles and dyadic
averages of the note by direct inequalities. -/
namespace Kol.Sg
open Filter Topology
variable {V : ℕ → ℕ} {M m N a b s : ℕ} {p r δ ε C : ℝ}

lemma mono_from {B : ℕ} (h : ∀ n ≥ B, V n ≤ V (n+1)) : ∀ a b, B ≤ a → a ≤ b → V a ≤ V b := by
  intro a b ha ab
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega)).trans (h (a+d) (by omega))

/-- Bounded average gives bounded increments near n. -/
lemma lipschitz (S : Shape V) (C : ℝ) (C0 : 0 ≤ C) : ∃ K A : ℕ, ∀ n ≥ A, (V n:ℝ) ≤ C*n →
    ∀ m, n ≤ m → m ≤ 4*n → V (m+1) ≤ V m+K := by
  obtain ⟨B,few⟩ := S.few
  obtain ⟨K,hK⟩ := exists_nat_gt (3*C+1)
  refine ⟨K+30,2*B+100,fun n hn h m m1 m2 => ?_⟩
  obtain ⟨m₀,a1,a2,a3⟩ : ∃ m₀, (n+1)/2 ≤ m₀ ∧ m₀ < n ∧ V (m₀+1) ≤ V m₀+K := by
    by_contra! all
    have : ∀ d, (n+1)/2+d ≤ n → K*d ≤ V ((n+1)/2+d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := ih (by omega)
        have := all ((n+1)/2+d) (by omega) (by omega)
        rw [Nat.mul_succ,← Nat.add_assoc]
        omega
    have g := this (n-(n+1)/2) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at g
    have g : (K:ℝ)*((n-(n+1)/2:ℕ):ℝ) ≤ V n := by exact_mod_cast g
    have w : (n:ℝ) ≤ 2*((n-(n+1)/2:ℕ):ℝ)+1 := by
      exact_mod_cast (show n ≤ 2*(n-(n+1)/2)+1 by omega)
    have n1 : (100:ℝ) ≤ n := by exact_mod_cast (show 100 ≤ n by omega)
    generalize ((n-(n+1)/2:ℕ):ℝ) = W at *
    have : (3*C+1)*W ≤ K*W := mul_le_mul_of_nonneg_right hK.le (by linarith)
    have : C*(n:ℝ) ≤ C*(3*W) := mul_le_mul_of_nonneg_left (by linarith) C0
    linarith
  have := few ((n+1)/2) (by omega) m₀ m (by omega) (by omega) (by omega) (by omega)
  omega

/-- One-sided control outside a set of density zero holds at every large length. -/
lemma control (S : Shape V) {σ : ℝ} (hσ : |σ| = 1)
    (dz : ∀ ε > 0, DensityZero {n | ε < σ*D V n}) (C : ℝ) (C0 : 0 ≤ C) (e0 : 0 < ε) :
    ∃ A : ℕ, ∀ n ≥ A, (V n:ℝ) ≤ C*n → σ*((V (2*n):ℝ)-2*V n) ≤ ε*n := by
  obtain ⟨K,A,lip⟩ := lipschitz S C C0
  obtain ⟨B,mo⟩ := S.mono
  have mo := mono_from mo
  obtain ⟨η,hη⟩ : ∃ η : ℝ, η = min 1 (ε/(4*(K+1))) := ⟨_,rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have η2 : η*(4*(K+1)) ≤ ε := by
    have : η ≤ ε/(4*(K+1)) := by rw [hη]; exact min_le_right _ _
    exact (le_div_iff₀ (by positivity)).mp this
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((dz (ε/4) (by positivity)).eventually (gt_mem_nhds (show 0 < η/4 by positivity)))
  refine ⟨A+B+T+1,fun n hn hC => ?_⟩
  by_contra! bad
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lip := lip n (by omega) hC
  have up : ∀ h c, n ≤ c → c+h ≤ 4*n → V (c+h) ≤ V c+h*K := by
    intro h c hc
    induction h with
    | zero => intro _; simp
    | succ h ih =>
      intro hh
      have := ih (by omega)
      have := lip (c+h) (by omega) (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc c h 1]
      omega
  have all : ∀ h : ℕ, (h:ℝ) ≤ η*n → n+h ∈ {n | ε/4 < σ*D V n} := by
    intro h hh
    have hn' : h ≤ n := by
      have : (h:ℝ) ≤ n := hh.trans (by nlinarith)
      exact_mod_cast this
    rw [Set.mem_ofPred_eq]
    have u1 := up h n le_rfl (by omega)
    have u2 := up (2*h) (2*n) (by omega) (by omega)
    have l1 := mo n (n+h) (by omega) (by omega)
    have l2 := mo (2*n) (2*n+2*h) (by omega) (by omega)
    rw [← Nat.mul_add] at u2 l2
    have u1 : (V (n+h):ℝ) ≤ V n+h*K := by exact_mod_cast u1
    have u2 : (V (2*(n+h)):ℝ) ≤ V (2*n)+2*h*K := by exact_mod_cast u2
    have l1 : (V n:ℝ) ≤ V (n+h) := by exact_mod_cast l1
    have l2 : (V (2*n):ℝ) ≤ V (2*(n+h)) := by exact_mod_cast l2
    have p0 : (0:ℝ) < ((n+h:ℕ):ℝ) := by exact_mod_cast (show 0 < n+h by omega)
    have q : ((n+h:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (show n+h ≤ 2*n by omega)
    have hK : 2*(h:ℝ)*K ≤ ε/2*n := by
      have : (h:ℝ)*(4*(K+1)) ≤ η*n*(4*(K+1)) := mul_le_mul_of_nonneg_right hh (by positivity)
      have : η*(4*(K+1))*n ≤ ε*n := mul_le_mul_of_nonneg_right η2 n0.le
      have : (0:ℝ) ≤ h := Nat.cast_nonneg _
      linarith
    unfold D
    rw [← mul_div_assoc,lt_div_iff₀ p0]
    have k1 : ε/4*((n+h:ℕ):ℝ) ≤ ε/2*n := by nlinarith
    refine k1.trans_lt ?_
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl | rfl <;> linarith
  have cnt : η*n ≤ (({n | ε/4 < σ*D V n} ∩ Set.Iio (2*n+1)).ncard:ℝ) := by
    have fin : ({n | ε/4 < σ*D V n} ∩ Set.Iio (2*n+1)).Finite :=
      (Set.finite_Iio _).subset Set.inter_subset_right
    have := Set.ncard_le_ncard_of_injOn (s := (Finset.range (⌊η*n⌋₊+1) : Set ℕ))
      (t := {n | ε/4 < σ*D V n} ∩ Set.Iio (2*n+1)) (fun h => n+h) (fun h hh => by
        have hh := Finset.mem_range.mp (Finset.mem_coe.mp hh)
        have : (h:ℝ) ≤ η*n := (Nat.le_floor_iff (by positivity)).mp (by omega)
        refine ⟨all h this,?_⟩
        have : (h:ℝ) ≤ n := this.trans (by nlinarith)
        have : h ≤ n := by exact_mod_cast this
        exact Set.mem_Iio.mpr (by omega)) (fun a _ b _ e => Nat.add_left_cancel e) fin
    rw [Set.ncard_coe_finset,Finset.card_range] at this
    have : ((⌊η*n⌋₊:ℝ)+1) ≤ (({n | ε/4 < σ*D V n} ∩ Set.Iio (2*n+1)).ncard:ℝ) := by
      exact_mod_cast this
    exact (Nat.lt_floor_add_one _).le.trans this
  have g := hT (2*n+1) (by omega)
  rw [div_lt_iff₀ (by exact_mod_cast (show 0 < 2*n+1 by omega))] at g
  have g := cnt.trans_lt g
  push_cast at g
  have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith

/-- All values of V(n)/n with a ≤ n ≤ b are at most r. -/
def Low (V : ℕ → ℕ) (r : ℝ) (a b : ℕ) := ∀ y, a ≤ y → y ≤ b → (V y:ℝ) ≤ r*y

lemma Low.up {r' : ℝ} (h : Low V r a b) (l : r ≤ r') : Low V r' a b := fun y h1 h2 =>
  (h y h1 h2).trans (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _))

/-- A low value spreads one percent to the right at one of six doublings. -/
lemma spread_right (S : Shape V) (L : IsLow V p) (e0 : 0 < ε) : ∃ N₀, ∀ N ≥ N₀, ∃ e < 6,
    (V (2^e*N):ℝ) ≤ (p+ε)*((2^e*N:ℕ):ℝ) → Low V (p+3*ε) (2^e*N) (2^e*N+9*(2^e*N)/1000) := by
  obtain ⟨A,hA⟩ := L.below ε e0
  obtain ⟨B,hB⟩ := S.low
  refine ⟨2*A+B+1000,fun N hN => ?_⟩
  obtain ⟨e,he,c⟩ := hB N (by omega)
  refine ⟨e,he,fun low y y1 y2 => ?_⟩
  have nM := two_pow_le (N := N) e
  generalize 2^e*N = M at *
  obtain ⟨m1,mM,_,_⟩ := radius (M := M) (by omega)
  generalize rad : 9*M/1000 = m at *
  obtain ⟨f,g⟩ := line (W := fun n => (V n:ℤ)) (M := M) m1 (fun n n1 n2 => by
    have := c n (by omega) (by omega)
    exact_mod_cast this)
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le y1
  have f := f h (by omega)
  have g := g m le_rfl mM
  generalize (V (M+1):ℤ)-V M = s at f g
  have f : (V (M+h):ℝ) ≤ V M+h*s := by exact_mod_cast f
  have g : (V (M-m):ℝ) ≤ V M-m*s := by exact_mod_cast g
  have q := hA (M-m) (by omega)
  rw [Nat.cast_sub mM] at q
  have m0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have hm : (h:ℝ) ≤ m := by exact_mod_cast (show h ≤ m by omega)
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have t : (m:ℝ)*(s-(p-ε)) ≤ 2*ε*M := by linarith
  have t2 : (h:ℝ)*(s-(p-ε)) ≤ 2*ε*M := by
    rcases le_total (s-(p-ε)) 0 with o | o
    · exact (mul_nonpos_of_nonneg_of_nonpos h0 o).trans (by positivity)
    · exact (mul_le_mul_of_nonneg_right hm o).trans t
  push_cast
  have : 0 ≤ ε*(h:ℝ) := by positivity
  linarith

/-- Values close to a noninteger r cannot be approached from below at all six doublings. -/
lemma no_touch (S : Shape V) (d0 : 0 < δ) (hδ : ∀ z : ℤ, δ ≤ |r-z|) : ∃ N₀, ∀ N ≥ N₀,
    (∀ e < 6, (r-δ/1000)*((2^e*N:ℕ):ℝ) ≤ V (2^e*N)) → ¬ Low V r (N/2) (33*N) := by
  obtain ⟨B,hB⟩ := S.high
  refine ⟨B+1000,fun N hN h low => ?_⟩
  obtain ⟨e,he,c⟩ := hB N (by omega)
  have h := h e he
  have nM := two_pow_le (N := N) e
  have Mn : 2^e*N ≤ 32*N := by
    have : 2^e ≤ 2^5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul_right N this
  generalize 2^e*N = M at *
  obtain ⟨m1,mM,r1,_⟩ := radius (M := M) (by omega)
  obtain ⟨y,y1,y2,g⟩ := leave (W := fun n => -(V n:ℤ)) (p := -r) (δ := δ) m1 mM (fun n n1 n2 => by
    have := c n (by omega) (by omega)
    have : 2*(V (n+1):ℤ) ≤ V (n+2)+V n := by exact_mod_cast this
    linarith) (fun z => by
      have := hδ (-z)
      rwa [← abs_neg,show -(-r-(z:ℝ)) = r-((-z:ℤ):ℝ) by push_cast; ring])
  have q := low y (by omega) (by omega)
  push_cast at g
  have M0 : (1000:ℝ) ≤ M := by exact_mod_cast (show 1000 ≤ M by omega)
  have : 0 < δ*(((9*M/1000:ℕ):ℝ)-0.001*M) := mul_pos d0 (by linarith)
  linarith

/-- The two one-sided controls, at every large length with bounded average. -/
def Up (V : ℕ → ℕ) := ∀ C ≥ (0:ℝ), ∀ ε > (0:ℝ), ∃ A : ℕ, ∀ n ≥ A, (V n:ℝ) ≤ C*n →
  (V (2*n):ℝ) ≤ 2*V n+ε*n
def Down (V : ℕ → ℕ) := ∀ C ≥ (0:ℝ), ∀ ε > (0:ℝ), ∃ A : ℕ, ∀ n ≥ A, (V n:ℝ) ≤ C*n →
  2*(V n:ℝ) ≤ V (2*n)+ε*n

/-- One growth step for low intervals. -/
def Grows (V : ℕ → ℕ) (p : ℝ) := ∀ η > (0:ℝ), ∃ η' > (0:ℝ), ∀ A : ℕ, ∃ B : ℕ, ∀ a ≥ B, ∀ b,
  a+64 ≤ b → b ≤ 4*a → Low V (p+η') a b → ∃ a' b', A ≤ a' ∧ a'+64 ≤ b' ∧ Low V (p+η) a' b' ∧
    1004*(b*a') ≤ 1000*(a*b')

lemma low_nonneg (L : IsLow V p) : 0 ≤ p := by
  by_contra! n
  obtain ⟨y,hy,g⟩ := L.near (-p/2) (by linarith) 1
  have : (1:ℝ) ≤ y := by exact_mod_cast hy
  have : (0:ℝ) ≤ V y := Nat.cast_nonneg _
  nlinarith

lemma grows_up (S : Shape V) (L : IsLow V p) (U : Up V) : Grows V p := by
  intro η h0
  have p0 := low_nonneg L
  obtain ⟨N₀,sp⟩ := spread_right S L (show 0 < η/3 by positivity)
  obtain ⟨T,hT⟩ := U (p+η) (by positivity) (η/30) (by positivity)
  obtain ⟨B,mo⟩ := S.mono
  have mo := mono_from mo
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((p+η)/(η/60))
  rw [div_lt_iff₀ (by positivity)] at hQ
  refine ⟨η/30,by positivity,fun A => ⟨N₀+T+B+Q+A+100000,fun a ha b ab b4 low => ?_⟩⟩
  -- five doublings
  have dbl : ∀ e : ℕ, e ≤ 5 → Low V (p+η/30+e*(η/30)) (2^e*a) (2^e*b) := by
    intro e
    induction e with
    | zero => intro _; simpa using low
    | succ e ih =>
      intro he y y1 y2
      have ih := ih (by omega)
      have pa := two_pow_le (N := a) e
      rw [show 2^(e+1)*a = 2*(2^e*a) by ring] at y1
      rw [show 2^(e+1)*b = 2*(2^e*b) by ring] at y2
      obtain ⟨z,hz⟩ : ∃ z, z = (y+1)/2 := ⟨_,rfl⟩
      have g := ih z (by omega) (by omega)
      have e5 : (e:ℝ) ≤ 4 := by exact_mod_cast (show e ≤ 4 by omega)
      have z0 : (0:ℝ) ≤ z := Nat.cast_nonneg _
      have rr : p+η/30+e*(η/30) ≤ p+η := by nlinarith
      have g2 := hT z (by omega) (g.trans (mul_le_mul_of_nonneg_right rr z0))
      have m : (V y:ℝ) ≤ V (2*z) := by exact_mod_cast mo y (2*z) (by omega) (by omega)
      have zy : 2*(z:ℝ) ≤ y+1 := by exact_mod_cast (show 2*z ≤ y+1 by omega)
      have yQ : (Q:ℝ) ≤ y := by exact_mod_cast (show Q ≤ y by omega)
      have rp : 0 ≤ p+η/30+e*(η/30)+η/60 := by positivity
      have t := mul_le_mul_of_nonneg_left zy rp
      have t2 : (Q:ℝ)*(η/60) ≤ y*(η/60) := mul_le_mul_of_nonneg_right yQ (by positivity)
      have rr' : p+η/30+e*(η/30)+η/60 ≤ p+η := by nlinarith
      push_cast
      linarith
  obtain ⟨e,he,sp⟩ := sp b (by omega)
  have lo := dbl e (by omega)
  have pa := two_pow_le (N := a) e
  have pb := two_pow_le (N := b) e
  have e5 : (e:ℝ) ≤ 5 := by exact_mod_cast (show e ≤ 5 by omega)
  have lo := lo.up (show p+η/30+e*(η/30) ≤ p+η/3 by nlinarith)
  have ab' : 2^e*a ≤ 2^e*b := Nat.mul_le_mul_left _ (by omega)
  have sp := sp (lo (2^e*b) ab' le_rfl)
  rw [show p+3*(η/3) = p+η by ring] at sp
  have key : b*(2^e*a) = a*(2^e*b) := by ring
  refine ⟨2^e*a,2^e*b+9*(2^e*b)/1000,by omega,by omega,fun y y1 y2 => ?_,?_⟩
  · rcases Nat.le_total y (2^e*b) with o | o
    · exact lo.up (by linarith) y y1 o
    · exact sp y o y2
  · rw [key]
    calc 1004*(a*(2^e*b)) = a*(1004*(2^e*b)) := by ring
      _ ≤ a*(1000*(2^e*b+9*(2^e*b)/1000)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

lemma grows_down (S : Shape V) (L : IsLow V p) (U : Down V) : Grows V p := by
  intro η h0
  have p0 := low_nonneg L
  obtain ⟨N₀,sp⟩ := spread_right S L (show 0 < η/3 by positivity)
  obtain ⟨T,hT⟩ := U (2*(p+η)) (by positivity) (η/30) (by positivity)
  obtain ⟨B,mo⟩ := S.mono
  have mo := mono_from mo
  obtain ⟨Q,hQ⟩ := exists_nat_gt (32*(p+η)/(η/30))
  rw [div_lt_iff₀ (by positivity)] at hQ
  refine ⟨η/30,by positivity,fun A => ⟨32*(N₀+T+B+Q+A+1000000),fun a ha b ab b4 low => ?_⟩⟩
  -- five halvings
  have hlf : ∀ k : ℕ, k ≤ 5 → ∀ y : ℕ, a ≤ 2^k*y → 2^k*y ≤ b → (V y:ℝ) ≤ (p+η/30+k*(η/30))*y := by
    intro k
    induction k with
    | zero => intro _ y y1 y2; simpa using low y (by simpa using y1) (by simpa using y2)
    | succ k ih =>
      intro hk y y1 y2
      have pk : 2^(k+1) ≤ 2^5 := Nat.pow_le_pow_right (by norm_num) hk
      have ylo : 32*y ≥ a := y1.trans (Nat.mul_le_mul_right y pk)
      rw [show 2^(k+1)*y = 2^k*(2*y) by ring] at y1 y2
      have ih := ih (by omega) (2*y) y1 y2
      have k5 : (k:ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
      have y0 : (0:ℝ) ≤ y := Nat.cast_nonneg _
      have m : (V y:ℝ) ≤ V (2*y) := by exact_mod_cast mo y (2*y) (by omega) (by omega)
      have rr : p+η/30+k*(η/30) ≤ p+η := by nlinarith
      push_cast at ih ⊢
      have t := mul_le_mul_of_nonneg_right rr y0
      have g := hT y (by omega) (by linarith)
      have : 0 ≤ η*(y:ℝ) := by positivity
      linarith
  obtain ⟨N,hN⟩ : ∃ N, N = b/32 := ⟨_,rfl⟩
  obtain ⟨e,he,sp⟩ := sp N (by omega)
  obtain ⟨a',ha'⟩ : ∃ a', a' = (a+2^(5-e)-1)/2^(5-e) := ⟨_,rfl⟩
  have num : a ≤ 2^(5-e)*a' ∧ 2^(5-e)*a' ≤ a+31 ∧ a'+64 ≤ 2^e*N+9*(2^e*N)/1000 ∧ a' ≤ 2^e*N ∧
      2^(5-e)*(2^e*N) ≤ b ∧ b ≤ 2^(5-e)*(2^e*N)+31 ∧ A ≤ a' ∧ 2^(5-e) ≤ 32 := by
    clear sp
    interval_cases e <;> norm_num at ha' ⊢ <;> omega
  clear ha' hN
  have nM := two_pow_le (N := N) e
  generalize 2^e*N = M at *
  obtain ⟨n1,n2,n3,n4,n5,n6,n7,n8⟩ := num
  have low' : ∀ y, a' ≤ y → y ≤ M → (V y:ℝ) ≤ (p+η/3)*y := by
    intro y y1 y2
    have g := hlf (5-e) (by omega) y (n1.trans (Nat.mul_le_mul_left _ y1))
      ((Nat.mul_le_mul_left _ y2).trans n5)
    have e5 : ((5-e:ℕ):ℝ) ≤ 5 := by exact_mod_cast (show 5-e ≤ 5 by omega)
    exact g.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))
  have sp := sp (low' M n4 le_rfl)
  rw [show p+3*(η/3) = p+η by ring] at sp
  refine ⟨a',M+9*M/1000,n7,n3,fun y y1 y2 => ?_,?_⟩
  · rcases Nat.le_total y M with o | o
    · exact (low' y y1 o).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    · exact sp y o y2
  · have k0 : 0 < 2^(5-e) := by positivity
    generalize 2^(5-e) = K at *
    refine Nat.le_of_mul_le_mul_left ?_ k0
    have h1 : 1009*M ≤ 1000*(M+9*M/1000)+1000 := by omega
    generalize M+9*M/1000 = b' at *
    have t1 : b*(K*a') ≤ b*(a+31) := Nat.mul_le_mul_left _ n2
    have t2 : a*(1009*(K*M)) ≤ a*(1000*(K*b')+32000) := Nat.mul_le_mul_left _ (by
      calc 1009*(K*M) = K*(1009*M) := by ring
        _ ≤ K*(1000*b'+1000) := Nat.mul_le_mul_left _ h1
        _ = 1000*(K*b')+1000*K := by ring
        _ ≤ _ := by omega)
    have t3 : a*(1009*b) ≤ a*(1009*(K*M)+31279) := Nat.mul_le_mul_left _ (by omega)
    have big : 1000000 ≤ a := by linarith
    have t4 : 1000000*b ≤ a*b := Nat.mul_le_mul_right b big
    have t5 : a*64 ≤ a*b := Nat.mul_le_mul_left _ (by omega)
    have t6 : a ≤ b := by omega
    calc K*(1004*(b*a')) = 1004*(b*(K*a')) := by ring
      _ ≤ 1004*(b*(a+31)) := by gcongr
      _ ≤ 1000*(a*(K*b')) := by
        have e1 : a*(1009*(K*M)) = 1009*(a*(K*M)) := by ring
        have e2 : a*(1000*(K*b')+32000) = 1000*(a*(K*b'))+32000*a := by ring
        have e3 : a*(1009*b) = 1009*(a*b) := by ring
        have e4 : a*(1009*(K*M)+31279) = 1009*(a*(K*M))+31279*a := by ring
        have e5 : b*(a+31) = a*b+31*b := by ring
        rw [e1,e2] at t2
        rw [e3,e4] at t3
        rw [e5]
        omega
      _ = _ := by ring

/-- Repeated growth reaches ratio 3, or gains the factor 1.004 each time. -/
lemma chain_grow (G : Grows V p) : ∀ s, ∀ η > (0:ℝ), ∃ η' > (0:ℝ), ∀ A : ℕ, ∃ B : ℕ, ∀ a ≥ B, ∀ b,
    a+64 ≤ b → b ≤ 4*a → Low V (p+η') a b → ∃ a' b', A ≤ a' ∧ a'+64 ≤ b' ∧ Low V (p+η) a' b' ∧
    (3*a' ≤ b' ∨ (b' ≤ 4*a' ∧ 1004^s*(b*a') ≤ 1000^s*(a*b'))) := by
  intro s
  induction s with
  | zero =>
    intro η h0
    exact ⟨η,h0,fun A => ⟨A,fun a ha b ab b4 low => ⟨a,b,ha,ab,low,Or.inr ⟨b4,by
      rw [Nat.mul_comm b a,pow_zero,pow_zero]⟩⟩⟩⟩
  | succ s ih =>
    intro η h0
    obtain ⟨η₁,h1,G⟩ := G η h0
    obtain ⟨η₂,h2,ih⟩ := ih (min η₁ η) (lt_min h1 h0)
    refine ⟨η₂,h2,fun A => ?_⟩
    obtain ⟨B,hB⟩ := G A
    obtain ⟨B',hB'⟩ := ih (max A B)
    refine ⟨B',fun a ha b ab b4 low => ?_⟩
    obtain ⟨a₁,b₁,g1,g2,g3,g4⟩ := hB' a ha b ab b4 low
    rcases g4 with g4 | ⟨g4,g5⟩
    · exact ⟨a₁,b₁,by omega,g2,g3.up (by linarith [min_le_right η₁ η]),Or.inl g4⟩
    · obtain ⟨a₂,b₂,k1,k2,k3,k4⟩ := hB a₁ (by omega) b₁ g2 g4
        (g3.up (by linarith [min_le_left η₁ η]))
      refine ⟨a₂,b₂,k1,k2,k3,?_⟩
      rcases Nat.lt_or_ge (4*a₂) b₂ with o | o
      · exact Or.inl (by omega)
      · refine Or.inr ⟨o,?_⟩
        rcases Nat.eq_zero_or_pos a₁ with z | z
        · omega
        have b0 : 0 < b₁ := by omega
        refine Nat.le_of_mul_le_mul_right (c := a₁*b₁) ?_ (Nat.mul_pos z b0)
        calc 1004^(s+1)*(b*a₂)*(a₁*b₁) = (1004^s*(b*a₁))*(1004*(b₁*a₂)) := by ring
          _ ≤ (1000^s*(a*b₁))*(1000*(a₁*b₂)) := Nat.mul_le_mul g5 k4
          _ = _ := by ring

set_option exponentiation.threshold 400 in
/-- Low intervals of ratio 3 occur arbitrarily far out. -/
lemma low_octave (S : Shape V) (L : IsLow V p) (G : Grows V p) (e0 : 0 < ε) (A : ℕ) :
    ∃ a b, A ≤ a ∧ 3*a ≤ b ∧ a < b ∧ Low V (p+ε) a b := by
  have p0 := low_nonneg L
  obtain ⟨η,h0,h⟩ := chain_grow G 300 ε e0
  obtain ⟨B,h⟩ := h (A+1)
  obtain ⟨B',mo⟩ := S.mono
  have mo := mono_from mo
  obtain ⟨Q,hQ⟩ := exists_nat_gt (64*(p+η)/(η/2))
  rw [div_lt_iff₀ (by positivity)] at hQ
  obtain ⟨x,hx,g⟩ := L.near (η/2) (by positivity) (B+B'+Q+200)
  obtain ⟨a,b,g1,g2,g3,g4⟩ := h (x-64) (by omega) x (by omega) (by omega) (fun y y1 y2 => by
    have m : (V y:ℝ) ≤ V x := by exact_mod_cast mo y x (by omega) y2
    have xy : (x:ℝ) ≤ y+64 := by exact_mod_cast (show x ≤ y+64 by omega)
    have yQ : (Q:ℝ) ≤ y := by exact_mod_cast (show Q ≤ y by omega)
    have t := mul_le_mul_of_nonneg_left xy (show 0 ≤ p+η/2 by positivity)
    have t2 := mul_le_mul_of_nonneg_right yQ (show 0 ≤ η/2 by positivity)
    linarith)
  refine ⟨a,b,by omega,?_,by omega,g3⟩
  rcases g4 with g4 | ⟨_,g5⟩
  · exact g4
  have xp : 0 < x := by omega
  have num : 3*1000^300 ≤ 1004^300 := by norm_num
  have t1 : 3*1000^300*(x*a) ≤ 1000^300*(x*b) := by
    calc 3*1000^300*(x*a) ≤ 1004^300*(x*a) := Nat.mul_le_mul_right _ num
      _ ≤ 1000^300*((x-64)*b) := g5
      _ ≤ 1000^300*(x*b) := by gcongr; omega
  have : (1000^300*x)*(3*a) ≤ (1000^300*x)*b := by
    calc (1000^300*x)*(3*a) = 3*1000^300*(x*a) := by ring
      _ ≤ _ := t1
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos (by positivity) xp)

/-- In a dyadic orbit the first point at or after a is less than 2a. -/
lemma first_hit {n : ℕ} (na : n < a) (K : ℕ) (h : a ≤ 2^K*n) : ∃ e ≤ K, a ≤ 2^e*n ∧ 2^e*n < 2*a := by
  classical
  have ex : ∃ e, a ≤ 2^e*n := ⟨K,h⟩
  have s := Nat.find_spec ex
  have mi := fun k => Nat.find_min ex (m := k)
  have le := Nat.find_min' ex h
  generalize Nat.find ex = e at *
  refine ⟨e,le,s,?_⟩
  cases e with
  | zero => simp at s; omega
  | succ e =>
    have := mi e (Nat.lt_succ_self e)
    rw [show 2^(e+1)*n = 2*(2^e*n) by ring]
    omega

/-- A one-sided control keeps V(n)/n below every noninteger above the lower limit. -/
lemma stays_up (S : Shape V) (L : IsLow V p) (U : Up V) (pr : p < r) (d0 : 0 < δ)
    (hδ : ∀ z : ℤ, δ ≤ |r-z|) : ∃ A, ∀ n ≥ A, (V n:ℝ) ≤ r*n := by
  by_contra! often
  have p0 := low_nonneg L
  obtain ⟨ε,hε⟩ : ∃ ε, ε = min (δ/1000) ((r-p)/2)/20 := ⟨_,rfl⟩
  have e0 : 0 < ε := by
    rw [hε]; exact div_pos (lt_min (by positivity) (by linarith)) (by norm_num)
  have e1 : 20*ε ≤ δ/1000 := by rw [hε]; linarith [min_le_left (δ/1000) ((r-p)/2)]
  have e2 : 20*ε ≤ (r-p)/2 := by rw [hε]; linarith [min_le_right (δ/1000) ((r-p)/2)]
  obtain ⟨T,hT⟩ := U r (by linarith) ε e0
  obtain ⟨T',hT'⟩ := no_touch S d0 hδ
  obtain ⟨B,mo⟩ := S.mono
  have mo := mono_from mo
  obtain ⟨Q,hQ⟩ := exists_nat_gt (255*r/ε)
  rw [div_lt_iff₀ e0] at hQ
  obtain ⟨a,b,a1,a3,ab,low⟩ := low_octave S L (grows_up S L U) (show 0 < (r-p)/2 by linarith)
    (T+T'+B+Q+1000)
  classical
  have ex : ∃ n, a ≤ n ∧ r*n < V n := by
    obtain ⟨n,hn,g⟩ := often a; exact ⟨n,hn,g⟩
  have sp := Nat.find_spec ex
  have mi := fun k => Nat.find_min ex (m := k)
  generalize Nat.find ex = n at sp mi
  obtain ⟨n1,n2⟩ := sp
  have nb : b < n := by
    by_contra! o
    have := low n n1 o
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    nlinarith
  have before (y : ℕ) (y1 : a ≤ y) (y2 : y < n) : (V y:ℝ) ≤ r*y := by
    by_contra! o
    exact mi y y2 ⟨y1,o⟩
  obtain ⟨N,hN⟩ : ∃ N, N = (n+255)/256 := ⟨_,rfl⟩
  have down : ∀ j : ℕ, j ≤ 8 → a ≤ 2^(8-j)*N →
      (r-(j+1)*ε)*((2^(8-j)*N:ℕ):ℝ) ≤ V (2^(8-j)*N) := by
    intro j
    induction j with
    | zero =>
      intro _ _
      have m : (V n:ℝ) ≤ V (2^(8-0)*N) := by
        exact_mod_cast mo n _ (by omega) (by norm_num; omega)
      have l : ((2^(8-0)*N:ℕ):ℝ) ≤ n+255 := by
        exact_mod_cast (show 2^(8-0)*N ≤ n+255 by norm_num; omega)
      have q : (Q:ℝ) ≤ ((2^(8-0)*N:ℕ):ℝ) := by
        exact_mod_cast (show Q ≤ 2^(8-0)*N by norm_num; omega)
      generalize ((2^(8-0)*N:ℕ):ℝ) = Y at *
      have := mul_le_mul_of_nonneg_left l (show 0 ≤ r by linarith)
      have := mul_le_mul_of_nonneg_right q e0.le
      rw [Nat.cast_zero]
      linarith
    | succ j ih =>
      intro hj ha
      have e : 2^(8-j)*N = 2*(2^(8-(j+1))*N) := by
        rw [show 8-j = (8-(j+1))+1 by omega]; ring
      have ih := ih (by omega) (by omega)
      have lt : 2^(8-(j+1))*N < n := by
        have : 2^(8-(j+1)) ≤ 2^7 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := Nat.mul_le_mul_right N this
        omega
      rw [e] at ih
      generalize 2^(8-(j+1))*N = y at *
      have g := hT y (by omega) (before y ha lt)
      have y0 : (0:ℝ) ≤ y := Nat.cast_nonneg _
      have : 0 ≤ ε*(y:ℝ) := by positivity
      push_cast at ih ⊢
      linarith
  have big : b < N := by
    by_contra! o
    have hit : ∃ e ≤ 8, a ≤ 2^e*N ∧ 2^e*N ≤ b := by
      rcases Nat.lt_or_ge N a with q | q
      · obtain ⟨e,h1,h2,h3⟩ := first_hit q 8 (by norm_num; omega)
        exact ⟨e,h1,h2,by omega⟩
      · exact ⟨0,by omega,by simpa using q,by simpa using o⟩
    obtain ⟨e,h1,h2,h3⟩ := hit
    have d := down (8-e) (by omega) (by rwa [show 8-(8-e) = e by omega])
    rw [show 8-(8-e) = e by omega] at d
    have l := low _ h2 h3
    have y0 : (0:ℝ) < ((2^e*N:ℕ):ℝ) := by exact_mod_cast (show 0 < 2^e*N by omega)
    have j8 : ((8-e:ℕ):ℝ) ≤ 8 := by exact_mod_cast (show 8-e ≤ 8 by omega)
    generalize ((2^e*N:ℕ):ℝ) = Y at *
    have : r-(((8-e:ℕ):ℝ)+1)*ε ≤ p+(r-p)/2 := le_of_mul_le_mul_right (d.trans l) y0
    nlinarith
  refine hT' N (by omega) (fun e he => ?_) (fun y y1 y2 => before y (by omega) (by omega))
  have pn := two_pow_le (N := N) e
  have d := down (8-e) (by omega) (by rw [show 8-(8-e) = e by omega]; omega)
  rw [show 8-(8-e) = e by omega] at d
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) d
  have j8 : ((8-e:ℕ):ℝ) ≤ 8 := by exact_mod_cast (show 8-e ≤ 8 by omega)
  nlinarith

lemma stays_down (S : Shape V) (L : IsLow V p) (U : Down V) (pr : p < r) (d0 : 0 < δ)
    (hδ : ∀ z : ℤ, δ ≤ |r-z|) : ∃ A, ∀ n ≥ A, (V n:ℝ) ≤ r*n := by
  by_contra! often
  have p0 := low_nonneg L
  obtain ⟨ε,hε⟩ : ∃ ε, ε = min (δ/1000) ((r-p)/2)/20 := ⟨_,rfl⟩
  have e0 : 0 < ε := by
    rw [hε]; exact div_pos (lt_min (by positivity) (by linarith)) (by norm_num)
  have e1 : 20*ε ≤ δ/1000 := by rw [hε]; linarith [min_le_left (δ/1000) ((r-p)/2)]
  have e2 : 20*ε ≤ (r-p)/2 := by rw [hε]; linarith [min_le_right (δ/1000) ((r-p)/2)]
  obtain ⟨T,hT⟩ := U (2*r) (by linarith) ε e0
  obtain ⟨T',hT'⟩ := no_touch S d0 hδ
  obtain ⟨B,mo⟩ := S.mono
  obtain ⟨n₀,hn₀,big₀⟩ := often (T+T'+B+1000)
  obtain ⟨a,b,a1,a3,ab,low⟩ := low_octave S L (grows_down S L U) (show 0 < (r-p)/2 by linarith)
    (n₀+1)
  classical
  have n2 := Nat.findGreatest_spec (P := fun n => r*n < V n) (show n₀ ≤ a by omega) big₀
  have n1 := Nat.le_findGreatest (P := fun n => r*n < V n) (show n₀ ≤ a by omega) big₀
  have n3 := Nat.findGreatest_le (P := fun n : ℕ => r*n < V n) a
  have mi := fun j => Nat.findGreatest_is_greatest (P := fun n : ℕ => r*n < V n) (n := a) (k := j)
  generalize Nat.findGreatest (fun n : ℕ => r*n < V n) a = n at n1 n2 n3 mi
  have lowr : ∀ y, a ≤ y → y ≤ b → (V y:ℝ) ≤ r*y := low.up (by linarith)
  have na : n < a := by
    by_contra! o
    exact (lowr n o (by omega)).not_gt n2
  have after (y : ℕ) (y1 : n < y) (y2 : y ≤ b) : (V y:ℝ) ≤ r*y := by
    rcases Nat.le_total y a with o | o
    · exact not_lt.mp (mi y y1 o)
    · exact lowr y o y2
  have n0 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have climb : ∀ j : ℕ, 2^j*n ≤ b → (r-j*ε)*((2^j*n:ℕ):ℝ) ≤ V (2^j*n) := by
    intro j
    induction j with
    | zero => intro _; simpa using n2.le
    | succ j ih =>
      intro hj
      have e : 2^(j+1)*n = 2*(2^j*n) := by ring
      rw [e] at hj ⊢
      have ih := ih (by omega)
      have pn := two_pow_le (N := n) j
      have bd : (V (2^j*n):ℝ) ≤ 2*r*((2^j*n:ℕ):ℝ) := by
        rcases Nat.lt_or_ge n (2^j*n) with o | o
        · refine (after _ o (by omega)).trans ?_
          have : 0 ≤ r*((2^j*n:ℕ):ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
          linarith
        · have q : 2^j*n = n := by omega
          rw [q]
          have m : (V n:ℝ) ≤ V (n+1) := by exact_mod_cast mo n (by omega)
          have g := after (n+1) (by omega) (by omega)
          push_cast at g
          nlinarith
      generalize 2^j*n = y at *
      have g := hT y (by omega) bd
      have y0 : (0:ℝ) ≤ y := Nat.cast_nonneg _
      have : 0 ≤ ε*(y:ℝ) := by positivity
      push_cast at ih ⊢
      linarith
  have far : 2^8*n < a := by
    by_contra! o
    obtain ⟨e,h1,h2,h3⟩ := first_hit na 8 o
    have d := climb e (by omega)
    have l := low _ h2 (by omega)
    have y0 : (0:ℝ) < ((2^e*n:ℕ):ℝ) := by exact_mod_cast (show 0 < 2^e*n by omega)
    have j8 : (e:ℝ) ≤ 8 := by exact_mod_cast h1
    generalize ((2^e*n:ℕ):ℝ) = Y at *
    have : r-e*ε ≤ p+(r-p)/2 := le_of_mul_le_mul_right (d.trans l) y0
    nlinarith
  refine hT' (4*n) (by omega) (fun e he => ?_) (fun y y1 y2 => after y (by omega) (by omega))
  have q : 2^e*(4*n) = 2^(e+2)*n := by ring
  have : 2^(e+2) ≤ 2^8 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := Nat.mul_le_mul_right n this
  rw [q]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (climb (e+2) (by omega))
  have j8 : ((e+2:ℕ):ℝ) ≤ 8 := by exact_mod_cast (show e+2 ≤ 8 by omega)
  nlinarith

/-- One-sided control outside sets of density zero forces convergence to the lower limit. -/
theorem converges (S : Shape V) (L : IsLow V p) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (dz : ∀ ε > 0, DensityZero {n | ε < σ*D V n}) :
    Tendsto (fun n : ℕ => (V n:ℝ)/n) atTop (𝓝 p) := by
  have ha : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have stay : ∀ r δ : ℝ, p < r → 0 < δ → (∀ z : ℤ, δ ≤ |r-z|) → ∃ A, ∀ n ≥ A, (V n:ℝ) ≤ r*n := by
    intro r δ pr d0 hδ
    rcases hσ with rfl | rfl
    · refine stays_up S L (fun C C0 ε e0 => ?_) pr d0 hδ
      obtain ⟨A,h⟩ := control S ha dz C C0 e0
      exact ⟨A,fun n hn g => by linarith [h n hn g]⟩
    · refine stays_down S L (fun C C0 ε e0 => ?_) pr d0 hδ
      obtain ⟨A,h⟩ := control S ha dz C C0 e0
      exact ⟨A,fun n hn g => by linarith [h n hn g]⟩
  rw [Metric.tendsto_nhds]
  intro ε e0
  have f1 := Int.floor_le p
  have f2 := Int.lt_floor_add_one p
  obtain ⟨h,hh⟩ : ∃ h, h = min (ε/2) ((⌊p⌋+1-p)/2) := ⟨_,rfl⟩
  have h0 : 0 < h := by rw [hh]; exact lt_min (by positivity) (by linarith)
  have h1 : h ≤ ε/2 := by rw [hh]; exact min_le_left _ _
  have h2 : h ≤ (⌊p⌋+1-p)/2 := by rw [hh]; exact min_le_right _ _
  obtain ⟨A,hA⟩ := stay (p+h) (min h ((⌊p⌋+1-p)/2)) (by linarith)
    (lt_min h0 (by linarith)) (fun z => by
      rcases Int.lt_or_le ⌊p⌋ z with o | o
      · have : (⌊p⌋:ℝ)+1 ≤ z := by exact_mod_cast o
        rw [abs_of_nonpos (by linarith)]
        exact (min_le_right _ _).trans (by linarith)
      · have : (z:ℝ) ≤ ⌊p⌋ := by exact_mod_cast o
        rw [abs_of_nonneg (by linarith)]
        exact (min_le_left _ _).trans (by linarith))
  obtain ⟨B,hB⟩ := L.below (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop (A+B+1)] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have g1 := (div_le_iff₀ n0).mpr (hA n (by omega))
  have g2 := (le_div_iff₀ n0).mpr (hB n (by omega))
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- Convergence makes the doubling difference tend to zero. -/
theorem D_zero (h : Tendsto (fun n : ℕ => (V n:ℝ)/n) atTop (𝓝 p)) : Tendsto (D V) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => (V (2*n):ℝ)/((2*n:ℕ):ℝ)) atTop (𝓝 p) :=
    h.comp (tendsto_id.const_mul_atTop' (by norm_num))
  have := (h2.sub h).const_mul 2
  rw [sub_self,mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (D_eq hn).symm

/-- A sequence tending to zero exceeds a fixed level only on a set of density zero. -/
theorem zero_of_tendsto {σ : ℝ} (h : Tendsto (D V) atTop (𝓝 0)) (e0 : 0 < ε) :
    DensityZero {n | ε < σ*D V n} := by
  have h := h.const_mul σ
  rw [mul_zero] at h
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds e0))
  have bd (N : ℕ) : (({n | ε < σ*D V n} ∩ Set.Iio N).ncard:ℝ) ≤ A := by
    have : ({n | ε < σ*D V n} ∩ Set.Iio N).ncard ≤ (Set.Iio A).ncard := by
      refine Set.ncard_le_ncard (fun n hn => ?_) (Set.finite_Iio _)
      by_contra o
      exact lt_asymm (hA n (not_lt.mp o)) hn.1
    rw [Set.ncard_Iio,Nat.card_Iio] at this
    exact_mod_cast this
  refine squeeze_zero (fun N => by positivity) (fun N => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (A:ℝ))
  exact div_le_div_of_nonneg_right (bd N) (Nat.cast_nonneg _)

#print axioms converges
#print axioms D_zero
#print axioms zero_of_tendsto
end Kol.Sg
