import SingleShape

/-! singleton-doubling: the six-length test (results/returns/singleton-doubling).
Only the shape of the count is used here. -/
namespace Kol.Sg
open Filter Topology

/-- The number p is the lower limit of V(n)/n. -/
structure IsLow (V : ℕ → ℕ) (p : ℝ) : Prop where
  below : ∀ ε > 0, ∃ A, ∀ n ≥ A, (p-ε)*n ≤ V n
  near : ∀ ε > 0, ∀ A, ∃ n ≥ A, (V n : ℝ) ≤ (p+ε)*n

/-- The doubling difference. -/
noncomputable def D (V : ℕ → ℕ) (n : ℕ) : ℝ := ((V (2*n) : ℝ)-2*V n)/n

/-- Natural density zero. -/
def DensityZero (A : Set ℕ) := Tendsto (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ)/N) atTop (𝓝 0)

/-- Positive upper natural density. -/
def UpperPos (A : Set ℕ) := ∃ c > (0:ℝ), ∀ N₀, ∃ N ≥ N₀, c*N ≤ ((A ∩ Set.Iio N).ncard : ℝ)

lemma UpperPos.not_zero {A : Set ℕ} (h : UpperPos A) : ¬ DensityZero A := by
  intro z
  obtain ⟨c,c0,h⟩ := h
  obtain ⟨N₀,g⟩ := eventually_atTop.mp (z.eventually (gt_mem_nhds c0))
  obtain ⟨N,hN,q⟩ := h (N₀+1)
  have := g N (by omega)
  have n0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_lt_iff₀ n0] at this
  linarith

variable {V : ℕ → ℕ} {M m N : ℕ} {p r δ : ℝ}

/-- A concave integer sequence lies below its line at the centre. -/
lemma line {W : ℕ → ℤ} (m1 : 1 ≤ m) (c : ∀ n, M ≤ n+m → n+2 ≤ M+m → W (n+2)+W n ≤ 2*W (n+1)) :
    (∀ h ≤ m, W (M+h) ≤ W M+h*(W (M+1)-W M)) ∧
    ∀ h ≤ m, h ≤ M → W (M-h) ≤ W M-h*(W (M+1)-W M) := by
  constructor
  · have key : ∀ h, h ≤ m → W (M+h) ≤ W M+h*(W (M+1)-W M) ∧
        (h+1 ≤ m → W (M+h+1)-W (M+h) ≤ W (M+1)-W M) := by
      intro h
      induction h with
      | zero => intro _; exact ⟨by simp,fun _ => le_rfl⟩
      | succ h ih =>
        intro hm
        obtain ⟨i1,i2⟩ := ih (by omega)
        have i2 := i2 hm
        refine ⟨?_,fun l => ?_⟩
        · push_cast
          rw [← Nat.add_assoc]
          linarith
        · have := c (M+h) (by omega) (by omega)
          rw [show M+(h+1)+1 = M+h+2 by omega,show M+(h+1) = M+h+1 by omega]
          linarith
    exact fun h hm => (key h hm).1
  · have key : ∀ h, h ≤ m → h ≤ M → W (M-h) ≤ W M-h*(W (M+1)-W M) ∧
        W (M+1)-W M ≤ W (M-h+1)-W (M-h) := by
      intro h
      induction h with
      | zero => intro _ _; exact ⟨by simp,le_rfl⟩
      | succ h ih =>
        intro hm hM
        obtain ⟨i1,i2⟩ := ih (by omega) (by omega)
        have g := c (M-(h+1)) (by omega) (by omega)
        rw [show M-(h+1)+2 = M-h+1 by omega,show M-(h+1)+1 = M-h by omega] at g
        have s : W (M+1)-W M ≤ W (M-(h+1)+1)-W (M-(h+1)) := by
          rw [show M-(h+1)+1 = M-h by omega]; linarith
        refine ⟨?_,s⟩
        rw [show M-(h+1)+1 = M-h by omega] at s
        push_cast
        linarith
    exact fun h hm hM => (key h hm hM).1

/-- An integer slope leaves a line of slope p at one of the two ends. -/
lemma leave {W : ℕ → ℤ} (m1 : 1 ≤ m) (mM : m ≤ M)
    (c : ∀ n, M ≤ n+m → n+2 ≤ M+m → W (n+2)+W n ≤ 2*W (n+1)) (hδ : ∀ z : ℤ, δ ≤ |p-z|) :
    ∃ y, M ≤ y+m ∧ y ≤ M+m ∧ (W y:ℝ)-p*y ≤ W M-p*M-m*δ := by
  obtain ⟨f,b⟩ := line m1 c
  have f := f m le_rfl
  have b := b m le_rfl mM
  generalize W (M+1)-W M = s at f b
  have d := hδ s
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have f' : (W (M+m):ℝ) ≤ W M+m*s := by exact_mod_cast f
  have b' : (W (M-m):ℝ) ≤ W M-m*s := by exact_mod_cast b
  rcases le_total p s with o | o
  · rw [abs_of_nonpos (by linarith)] at d
    refine ⟨M-m,by omega,by omega,?_⟩
    rw [Nat.cast_sub mM]
    have := mul_le_mul_of_nonneg_left d m0
    linarith
  · rw [abs_of_nonneg (by linarith)] at d
    refine ⟨M+m,by omega,le_rfl,?_⟩
    push_cast
    have := mul_le_mul_of_nonneg_left d m0
    linarith

/-- The ninth-of-a-thousandth radius. -/
lemma radius (h : 1000 ≤ M) : 1 ≤ 9*M/1000 ∧ 9*M/1000 ≤ M ∧ (0.009:ℝ)*M-1 ≤ ((9*M/1000:ℕ):ℝ) ∧
    ((9*M/1000:ℕ):ℝ) ≤ 0.009*M := by
  refine ⟨by omega,by omega,?_,?_⟩
  · have : (9*M:ℝ) ≤ 1000*((9*M/1000:ℕ):ℝ)+1000 := by
      exact_mod_cast (show 9*M ≤ 1000*(9*M/1000)+1000 by omega)
    linarith
  · have : 1000*((9*M/1000:ℕ):ℝ) ≤ (9*M:ℝ) := by
      exact_mod_cast (show 1000*(9*M/1000) ≤ 9*M by omega)
    linarith

lemma two_pow_le (e : ℕ) : N ≤ 2^e*N := Nat.le_mul_of_pos_left _ (by positivity)

/-- Among N, 2N, ..., 32N at least one value of V(n)/n exceeds p by 0.006 δ. -/
theorem six_lengths (S : Shape V) (L : IsLow V p) (d0 : 0 < δ) (hδ : ∀ z : ℤ, δ ≤ |p-z|) :
    ∃ N₀, ∀ N ≥ N₀, ∃ e < 6, (p+0.006*δ)*((2^e*N:ℕ):ℝ) < V (2^e*N) := by
  obtain ⟨A,hA⟩ := L.below (0.001*δ) (by positivity)
  obtain ⟨B,hB⟩ := S.low
  refine ⟨2*A+B+1000,fun N hN => ?_⟩
  obtain ⟨e,he,c⟩ := hB N (by omega)
  refine ⟨e,he,?_⟩
  by_contra! low
  have nM := two_pow_le (N := N) e
  generalize 2^e*N = M at *
  obtain ⟨m1,mM,r1,r2⟩ := radius (M := M) (by omega)
  obtain ⟨y,y1,y2,g⟩ := leave (W := fun n => (V n:ℤ)) m1 mM (fun n n1 n2 => by
    have := c n (by omega) (by omega)
    exact_mod_cast this) hδ
  have q := hA y (by omega)
  have y2' : (y:ℝ) ≤ M+((9*M/1000:ℕ):ℝ) := by exact_mod_cast y2
  generalize ((9*M/1000:ℕ):ℝ) = m at *
  have M0 : (1000:ℝ) ≤ M := by exact_mod_cast (show 1000 ≤ M by omega)
  push_cast at g
  have : (0:ℝ) ≤ δ*(0.006*M+0.001*y-m) := by nlinarith
  have : 0.006*(M:ℝ)+0.001*y-m < 0 := by linarith
  nlinarith

/-- Counting by at most ten dilations. -/
lemma upper_of {A : Set ℕ} {κ : ℝ} (κ0 : 0 < κ) (h : ∀ X₀ : ℕ, ∃ X ≥ X₀, ∃ Q : Finset ℕ,
    κ*(X:ℝ) ≤ Q.card ∧ ∀ q ∈ Q, ∃ i < 10, 2^i*q ∈ A ∧ 2^i*q < 32*X) : UpperPos A := by
  classical
  refine ⟨κ/320,by positivity,fun N₀ => ?_⟩
  obtain ⟨X,hX,Q,c,g⟩ := h N₀
  refine ⟨32*X,by omega,?_⟩
  have fin : (A ∩ Set.Iio (32*X)).Finite := (Set.finite_Iio _).subset Set.inter_subset_right
  have sub : Q ⊆ (Finset.range 10).biUnion fun i => Q.filter fun q => 2^i*q ∈ A ∧ 2^i*q < 32*X := by
    intro q hq
    obtain ⟨i,hi,u⟩ := g q hq
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,Finset.mem_filter.mpr ⟨hq,u⟩⟩
  have each (i : ℕ) : (Q.filter fun q => 2^i*q ∈ A ∧ 2^i*q < 32*X).card ≤
      (A ∩ Set.Iio (32*X)).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun q => 2^i*q) (fun q hq => ?_) ?_ fin
    · exact (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    · intro a _ b _ e
      exact Nat.eq_of_mul_eq_mul_left (by positivity) e
  have := (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => each i))
  rw [Finset.card_range,smul_eq_mul] at this
  have : (Q.card:ℝ) ≤ 10*((A ∩ Set.Iio (32*X)).ncard:ℝ) := by exact_mod_cast this
  push_cast
  linarith

/-- In a finite chain with a large total change some step is large. -/
lemma some_step (g : ℕ → ℝ) (s : ℝ) (e : ℕ) (h : g 0+e*s < g e) : ∃ i < e, s < g (i+1)-g i := by
  by_contra! all
  have : ∀ k ≤ e, g k ≤ g 0+k*s := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := all k (by omega)
      push_cast
      linarith
  have := this e le_rfl
  linarith

lemma D_eq {n : ℕ} (h : 1 ≤ n) : D V n = 2*((V (2*n):ℝ)/((2*n:ℕ):ℝ)-(V n:ℝ)/n) := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold D
  push_cast
  field_simp

/-- Six-length test: if the lower limit is not an integer and is below 1.99, then the doubling
difference exceeds δ/1000 in both directions on sets of positive upper density. -/
theorem both_signs (S : Shape V) (L : IsLow V p) (p2 : p < 1.99) (d0 : 0 < δ)
    (hδ : ∀ z : ℤ, δ ≤ |p-z|) :
    UpperPos {n | δ/1000 < D V n} ∧ UpperPos {n | D V n < -(δ/1000)} := by
  obtain ⟨A,hA⟩ := six_lengths S L d0 hδ
  obtain ⟨B,hB⟩ := S.mono
  have d1 : δ ≤ 1 := by
    have h1 := hδ ⌊p⌋
    have := Int.floor_le p
    have := Int.lt_floor_add_one p
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
  have mono : ∀ a b, B ≤ a → a ≤ b → V a ≤ V b := by
    intro a b ha ab
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (ih (by omega)).trans (hB (a+d) (by omega))
  have base : ∀ X₀ : ℕ, ∃ X ≥ X₀, ∃ Q : Finset ℕ, (δ/1000000)*(X:ℝ) ≤ Q.card ∧ ∀ q ∈ Q,
      A+1 ≤ q ∧ 32*q ≤ X ∧ (V (32*q):ℝ) ≤ (p+0.001*δ)*((32*q:ℕ):ℝ) := by
    intro X₀
    obtain ⟨T,hT⟩ := exists_nat_gt (1000000/δ)
    obtain ⟨X,hX,g⟩ := L.near (0.0005*δ) (by positivity) (X₀+64*(A+1)+2*B+T+1)
    have x0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have big : 1000000 < δ*(X:ℝ) := by
      have : (T:ℝ) ≤ X := by exact_mod_cast (show T ≤ X by omega)
      rw [div_lt_iff₀ d0] at hT
      nlinarith
    obtain ⟨h,hh⟩ : ∃ h : ℕ, h = ⌊0.0001*δ*X/32⌋₊ := ⟨_,rfl⟩
    have h1 : (h:ℝ) ≤ 0.0001*δ*X/32 := by rw [hh]; exact Nat.floor_le (by positivity)
    have h2 : 0.0001*δ*X/32 < h+1 := by rw [hh]; exact Nat.lt_floor_add_one _
    have h3 : 64*h ≤ X := by
      have : (64*h:ℝ) ≤ X := by nlinarith
      exact_mod_cast this
    refine ⟨X,by omega,Finset.Ioc (X/32-h) (X/32),?_,fun q hq => ?_⟩
    · rw [Nat.card_Ioc,show X/32-(X/32-h) = h by omega]
      linarith
    · have hq := Finset.mem_Ioc.mp hq
      have l : X ≤ 32*q+32*h := by omega
      have l' : (X:ℝ) ≤ ((32*q:ℕ):ℝ)+32*h := by exact_mod_cast l
      refine ⟨by omega,by omega,?_⟩
      have m : (V (32*q):ℝ) ≤ V X := by exact_mod_cast mono (32*q) X (by omega) (by omega)
      have hp : p+0.0005*δ ≤ 2 := by linarith
      have qX : ((32*q:ℕ):ℝ) ≤ X := by exact_mod_cast (show 32*q ≤ X by omega)
      generalize ((32*q:ℕ):ℝ) = Y at *
      have a1 : (1-0.0001*δ)*(X:ℝ) ≤ Y := by linarith
      have a2 : (0.9999:ℝ)*X ≤ Y := by nlinarith
      have : (p+0.0005*δ)*(X-Y) ≤ 2*(X-Y) := mul_le_mul_of_nonneg_right hp (by linarith)
      have : (X:ℝ)-Y ≤ 0.0001*δ*X := by linarith
      have : δ*(0.9999*(X:ℝ)) ≤ δ*Y := mul_le_mul_of_nonneg_left a2 d0.le
      linarith
  have conv (n : ℕ) (hn : 1 ≤ n) (c : ℝ) : c*(n:ℝ) < V n ↔ c < (V n:ℝ)/n :=
    (lt_div_iff₀ (by exact_mod_cast (show 0 < n by omega))).symm
  constructor
  · refine upper_of (κ := δ/1000000) (by positivity) fun X₀ => ?_
    obtain ⟨X,hX,Q,c,g⟩ := base X₀
    refine ⟨X,hX,Q,c,fun q hq => ?_⟩
    obtain ⟨q1,q2,low⟩ := g q hq
    obtain ⟨e,he,up⟩ := hA (32*q) (by omega)
    have up := (conv _ (Nat.mul_pos (by positivity) (by omega)) _).mp up
    have low : (V (32*q):ℝ)/((32*q:ℕ):ℝ) ≤ p+0.001*δ :=
      (div_le_iff₀ (by exact_mod_cast (show 0 < 32*q by omega))).mpr low
    have e6 : (e:ℝ) ≤ 5 := by exact_mod_cast (show e ≤ 5 by omega)
    obtain ⟨i,hi,s⟩ := some_step (fun i => (V (2^i*(32*q)):ℝ)/((2^i*(32*q):ℕ):ℝ)) (δ/1000) e (by
      rw [pow_zero,Nat.one_mul]
      nlinarith)
    refine ⟨i+5,by omega,?_,?_⟩
    · rw [Set.mem_ofPred_eq,show 2^(i+5)*q = 2^i*(32*q) by ring,
        D_eq (Nat.mul_pos (by positivity) (by omega)),show 2*(2^i*(32*q)) = 2^(i+1)*(32*q) by ring]
      linarith
    · have : 2^i ≤ 2^4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2^(i+5)*q = 2^i*(32*q) := by ring
        _ ≤ 2^4*X := Nat.mul_le_mul this q2
        _ < 32*X := by omega
  · refine upper_of (κ := δ/1000000) (by positivity) fun X₀ => ?_
    obtain ⟨X,hX,Q,c,g⟩ := base X₀
    refine ⟨X,hX,Q,c,fun q hq => ?_⟩
    obtain ⟨q1,q2,low⟩ := g q hq
    obtain ⟨e,he,up⟩ := hA q (by omega)
    have up := (conv _ (Nat.mul_pos (by positivity) (by omega)) _).mp up
    have low : (V (32*q):ℝ)/((32*q:ℕ):ℝ) ≤ p+0.001*δ :=
      (div_le_iff₀ (by exact_mod_cast (show 0 < 32*q by omega))).mpr low
    have e6 : ((5-e:ℕ):ℝ) ≤ 5 := by exact_mod_cast (show 5-e ≤ 5 by omega)
    obtain ⟨i,hi,s⟩ := some_step (fun i => -((V (2^(e+i)*q):ℝ)/((2^(e+i)*q:ℕ):ℝ))) (δ/1000) (5-e) (by
      rw [Nat.add_zero,show e+(5-e) = 5 by omega,show 2^5*q = 32*q by norm_num]
      nlinarith)
    refine ⟨e+i,by omega,?_,?_⟩
    · rw [Set.mem_ofPred_eq,D_eq (Nat.mul_pos (by positivity) (by omega)),
        show 2*(2^(e+i)*q) = 2^(e+(i+1))*q by ring]
      linarith
    · have : 2^(e+i) ≤ 2^4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2^(e+i)*q ≤ 2^4*q := Nat.mul_le_mul_right q this
        _ < 32*X := by omega

/-- A limit of V(n)/n is an integer. -/
theorem limit_int (S : Shape V) (h : Tendsto (fun n : ℕ => (V n:ℝ)/n) atTop (𝓝 p)) :
    ∃ z : ℤ, p = z := by
  by_contra! no
  have ev (ε : ℝ) (e0 : 0 < ε) : ∃ A, ∀ n ≥ A, (p-ε)*n ≤ V n ∧ (V n:ℝ) ≤ (p+ε)*n := by
    obtain ⟨A,g⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h ε e0)
    refine ⟨A+1,fun n hn => ?_⟩
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have q := g n (by omega)
    rw [Real.dist_eq,abs_lt] at q
    exact ⟨(le_div_iff₀ n0).mp (by linarith),(div_le_iff₀ n0).mp (by linarith)⟩
  have L : IsLow V p := ⟨fun ε e => (ev ε e).imp fun A g n hn => (g n hn).1,fun ε e A => by
    obtain ⟨B,g⟩ := ev ε e
    exact ⟨max A B,le_max_left _ _,(g _ (le_max_right _ _)).2⟩⟩
  have d0 : 0 < |p-round p| := abs_pos.mpr (sub_ne_zero.mpr (no _))
  obtain ⟨A,hA⟩ := six_lengths S L d0 (fun z => round_le p z)
  obtain ⟨B,hB⟩ := ev (0.006*|p-round p|) (by positivity)
  obtain ⟨e,_,g⟩ := hA (max A B) (le_max_left _ _)
  have := (hB (2^e*max A B) ((le_max_right _ _).trans (two_pow_le e))).2
  linarith

#print axioms both_signs
#print axioms limit_int
end Kol.Sg
