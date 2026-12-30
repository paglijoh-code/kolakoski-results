import SingleRoots
import SingleLimit

/-! singleton-doubling: two evaluations of the endpoint formula, the bounds for upper ratio at most
one, and slope one (results/returns/singleton-doubling). -/
namespace Kol.Sg
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest Kol.StripTest
open Kol.Pairs Kol.One Filter Topology
variable {a b c x y z r t n m N L i j R : ℕ} {α β u : ℕ → ℕ} {p q s ε : ℝ}

lemma tele (mo : StrictMono α) (h : j ≤ i) :
    α j+∑ l ∈ Finset.Ico j i, (α (l+1)-α l) = α i := by
  induction i, h using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    rw [Finset.sum_Ico_succ_top h,← Nat.add_assoc,ih]
    have : α i < α (i+1) := mo (Nat.lt_succ_self i)
    omega

lemma sum_upper (mo : StrictMono α) (ji : j ≤ i) (im : i < m) (g : ∀ l > i, n ≤ u l+1) :
    α j+∑ l ∈ Finset.Ico j m, min (α (l+1)-α l) (n-1-u l) ≤
      α i+min (α (i+1)-α i) (n-1-u i) := by
  have e1 := Finset.sum_Ico_consecutive (fun l => min (α (l+1)-α l) (n-1-u l)) ji im.le
  have e2 := Finset.sum_eq_sum_Ico_succ_bot im (fun l => min (α (l+1)-α l) (n-1-u l))
  have e3 : ∑ l ∈ Finset.Ico (i+1) m, min (α (l+1)-α l) (n-1-u l) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      have := g l (by have := (Finset.mem_Ico.mp hl).1; omega)
      omega
  have e4 := Finset.sum_le_sum (s := Finset.Ico j i)
    (f := fun l => min (α (l+1)-α l) (n-1-u l)) (g := fun l => α (l+1)-α l)
    fun l _ => Nat.min_le_left _ _
  have e5 := tele mo ji
  omega

lemma sum_lower (mo : StrictMono α) (ji : j ≤ i) (im : i < m)
    (g : ∀ l ≥ j, l < i → α (l+1)-α l ≤ n-1-u l) :
    α i+min (α (i+1)-α i) (n-1-u i) ≤
      α j+∑ l ∈ Finset.Ico j m, min (α (l+1)-α l) (n-1-u l) := by
  have e1 := Finset.sum_Ico_consecutive (fun l => min (α (l+1)-α l) (n-1-u l)) ji im.le
  have e2 := Finset.sum_eq_sum_Ico_succ_bot im (fun l => min (α (l+1)-α l) (n-1-u l))
  have e4 := Finset.sum_le_sum (s := Finset.Ico j i)
    (g := fun l => min (α (l+1)-α l) (n-1-u l)) (f := fun l => α (l+1)-α l)
    fun l hl => by
      have := g l (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2
      exact le_min le_rfl this
  have e5 := tele mo ji
  omega

/-- Both endpoint differences are eventually nondecreasing. -/
def Incr (α β : ℕ → ℕ) := ∃ i₀, ∀ i ≥ i₀, β i-α (i+1) ≤ β (i+1)-α (i+2) ∧
  β i-α i ≤ β (i+1)-α (i+1)

lemma up_chain {f : ℕ → ℕ} {i₀ : ℕ} (h : ∀ i ≥ i₀, f i ≤ f (i+1)) (l : i₀ ≤ i) (g : i ≤ j) :
    f i ≤ f j := by
  induction j, g using Nat.le_induction with
  | base => exact le_rfl
  | succ j g ih => exact ih.trans (h j (by omega))

namespace Ends
variable (E : Ends α β R)
include E

/-- The two evaluations of the endpoint formula. -/
theorem two_values (I : Incr α β) : ∃ i₀, ∀ i ≥ i₀,
    U (β i-α (i+1)+1) ≤ α i ∧ α (i+1) ≤ U (β i-α i+1) := by
  obtain ⟨i₁,h⟩ := E.formula
  obtain ⟨i₂,I⟩ := I
  obtain ⟨i₃,g0⟩ := E.gap 0
  obtain ⟨j,hj⟩ : ∃ j, j = max i₁ (max i₂ i₃) := ⟨_,rfl⟩
  obtain ⟨n₀,h⟩ := h j (by omega)
  obtain ⟨i₄,g⟩ := E.gap n₀
  refine ⟨max j i₄,fun i hi => ?_⟩
  have g := g i (by omega)
  have st := E.step i
  constructor
  · obtain ⟨_,M,h⟩ := h (β i-α (i+1)+1) (by omega)
    rw [h (max M (i+1)) (by omega)]
    refine (sum_upper (u := fun l => β l-α (l+1)) E.mono (i := i) (by omega) (by omega)
      fun l hl => ?_).trans (by omega)
    have := up_chain (f := fun l => β l-α (l+1)) (fun l hl => (I l (by omega)).1)
      (show i ≤ i by omega) hl.le
    omega
  · obtain ⟨_,M,h⟩ := h (β i-α i+1) (by omega)
    rw [h (max M (i+1)) (by omega)]
    refine le_trans (by omega) (sum_lower (u := fun l => β l-α (l+1)) E.mono (i := i)
      (by omega) (by omega) fun l h1 h2 => ?_)
    have := up_chain (f := fun l => β l-α l) (i₀ := j) (fun l hl => (I l (by omega)).2)
      h1 h2.le
    have := g0 l (by omega)
    have := E.step l
    omega

/-- With one root sequence both endpoint differences increase. -/
lemma incr_one (R1 : R = 1) : Incr α β := by
  subst R1
  obtain ⟨i₁,h⟩ := E.per
  obtain ⟨i₂,g⟩ := E.gap 0
  refine ⟨max i₁ i₂,fun i hi => ?_⟩
  obtain ⟨e1,e2⟩ := h i (by omega)
  have e3 := (h (i+1) (by omega)).1
  have g := g i (by omega)
  have st := E.step i
  have a1 := SQ.P_add_ge (show α (i+1) ≤ β i by omega)
  have a2 := SQ.P_add_ge (show α i ≤ β i by omega)
  have p1 := le_P (α (i+1))
  have p2 := le_P (α i)
  rw [left_eq] at e1 e3
  rw [right_eq] at e2
  rw [show i+1+1 = i+2 by omega] at e3
  constructor
  · rw [e2,e3]; omega
  · rw [e2,show α (i+1) = P (α i)-1 from e1]; omega

/-- Under the fourth-power ceiling almost a quarter of the cuts below n give singletons. -/
theorem lower (nr : ¬ TailRec) : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → 0.245*(n:ℝ) ≤ U n := by
  obtain ⟨X,h4⟩ := no_four nr
  obtain ⟨i₀,st⟩ := E.starts
  obtain ⟨n₀,st⟩ := st (i₀+X+3) (by omega)
  obtain ⟨n₁,ag⟩ := E.agree
  have big := E.ge (i₀+X+3)
  refine ⟨n₀+n₁+3000000,fun n hn => ?_⟩
  have n6 : (3000000:ℝ) ≤ n := by
    have := (Nat.cast_le (α := ℝ)).mpr (show 3000000 ≤ n by omega)
    rwa [Nat.cast_ofNat] at this
  have c := F_ge (n := n) (Finset.range (⌊0.245*(n:ℝ)⌋₊+1)) fun x hx g => by
    have hx : x ≤ ⌊0.245*(n:ℝ)⌋₊ := by have := Finset.mem_range.mp hx; omega
    have hx := (Nat.le_floor_iff (by positivity)).mp hx
    rcases Nat.lt_or_ge x (α (i₀+X+3)) with o | o
    · exact (st n (by omega)).1 x o g
    · have l := left_four_real (show 3 ≤ x by omega)
      have : ((left^[4] x:ℕ):ℝ) ≤ ((x+n:ℕ):ℝ) := by push_cast; linarith
      have : left^[4] x ≤ x+n := by exact_mod_cast this
      have := left_iter_ge (show 3 ≤ x by omega) 4
      exact h4 x (by omega) (g.sub le_rfl (by omega) (by omega))
  rw [ag n (by omega),Finset.card_range] at c
  have c : ((⌊0.245*(n:ℝ)⌋₊:ℝ)+1) ≤ U n := by exact_mod_cast c
  have := Nat.lt_floor_add_one (0.245*(n:ℝ))
  linarith

lemma large (C : ℕ) : ∃ i₀, ∀ i ≥ i₀, (C:ℝ) ≤ α i :=
  ⟨C,fun i hi => by exact_mod_cast hi.trans (E.ge i)⟩

/-- The comparison of the two ratios when consecutive starts grow by the factor s. -/
theorem ratio_bound (I : Incr α β) (s1 : 1 ≤ s)
    (gr : ∃ i₀, ∀ i ≥ i₀, s*(α i:ℝ) ≤ α (i+1)) (p0 : 0 < p) (p1 : p ≤ 1)
    (lo : ∀ ε > 0, ∃ A : ℕ, ∀ n : ℕ, n ≥ A → (p-ε)*(n:ℝ) ≤ U n)
    (hi : ∀ ε > 0, ∃ A : ℕ, ∀ n : ℕ, n ≥ A → (U n:ℝ) ≤ (q+ε)*n) :
    s*p/(1+(s-1)*p) ≤ q := by
  have pos : 0 < 1+(s-1)*p := by nlinarith
  rw [div_le_iff₀ pos]
  obtain ⟨i₁,tv⟩ := E.two_values I
  obtain ⟨i₂,gr⟩ := gr
  obtain ⟨i₄,g0⟩ := E.gap 0
  have key : ∀ ε, 0 < ε → ε < p → s*(p-ε) ≤ (q+ε)*(1+(s-1)*(p-ε)) := by
    intro ε e0 ep
    obtain ⟨A,lo⟩ := lo ε e0
    obtain ⟨B,hi⟩ := hi ε e0
    obtain ⟨i₃,g⟩ := E.gap (A+B)
    obtain ⟨i,ii⟩ : ∃ i, i = i₁+i₂+i₃+i₄+1 := ⟨_,rfl⟩
    have g := g i (by omega)
    have st := E.step i
    obtain ⟨t1,t2⟩ := tv i (by omega)
    have gr := gr i (by omega)
    have l := lo (β i-α (i+1)+1) (by omega)
    have h := hi (β i-α i+1) (by omega)
    have t1 : (U (β i-α (i+1)+1):ℝ) ≤ α i := by exact_mod_cast t1
    have t2 : (α (i+1):ℝ) ≤ U (β i-α i+1) := by exact_mod_cast t2
    have c1 : ((β i-α (i+1)+1:ℕ):ℝ) = β i-α (i+1)+1 := by
      rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
    have c2 : ((β i-α i+1:ℕ):ℝ) = β i-α i+1 := by
      rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
    rw [c1] at l
    rw [c2] at h
    have a0 : (1:ℝ) ≤ α i := by exact_mod_cast (show 1 ≤ α i by have := E.ge i; omega)
    have bb : (α i:ℝ) ≤ β i := by exact_mod_cast (show α i ≤ β i by omega)
    generalize (α i:ℝ) = a at *
    generalize (α (i+1):ℝ) = a' at *
    generalize (β i:ℝ) = b at *
    generalize hp : p-ε = p' at *
    generalize hq : q+ε = q' at *
    have p'0 : 0 < p' := by linarith
    have l' := l.trans t1
    have h' := t2.trans h
    have a'0 : 0 < a' := by nlinarith
    have q'0 : 0 < q' := by
      by_contra! o
      have : q'*(b-a+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg o (by linarith)
      linarith
    have e1 : p'*a' ≤ q'*(a+p'*(a'-a)) := by
      calc p'*a' ≤ p'*(q'*(b-a+1)) := mul_le_mul_of_nonneg_left h' p'0.le
        _ = q'*(p'*(b-a'+1)+p'*(a'-a)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) q'0.le
    have e2 : s*(a+p'*(a'-a)) ≤ a'*(1+(s-1)*p') := by
      have : 0 ≤ (1-p')*(a'-s*a) := mul_nonneg (by linarith) (by linarith)
      linarith
    have e3 : (s*p')*a' ≤ (q'*(1+(s-1)*p'))*a' := by
      calc (s*p')*a' = s*(p'*a') := by ring
        _ ≤ s*(q'*(a+p'*(a'-a))) := mul_le_mul_of_nonneg_left e1 (by linarith)
        _ = q'*(s*(a+p'*(a'-a))) := by ring
        _ ≤ q'*(a'*(1+(s-1)*p')) := mul_le_mul_of_nonneg_left e2 q'0.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right e3 a'0
  by_contra! no
  -- let ε tend to zero
  have c1 : Tendsto (fun ε : ℝ => (q+ε)*(1+(s-1)*(p-ε))-s*(p-ε)) (𝓝[>] 0)
      (𝓝 ((q+0)*(1+(s-1)*(p-0))-s*(p-0))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have : 0 ≤ (q+0)*(1+(s-1)*(p-0))-s*(p-0) := by
    refine ge_of_tendsto c1 ?_
    filter_upwards [Ioo_mem_nhdsGT p0] with ε he
    have := key ε he.1 he.2
    linarith
  rw [add_zero,sub_zero] at this
  linarith

/-- One root sequence: consecutive starts grow by nearly 3/2. -/
lemma grow_one (R1 : R = 1) : ∃ i₀, ∀ i ≥ i₀, 1.4999*(α i:ℝ) ≤ α (i+1) := by
  subst R1
  obtain ⟨i₁,h⟩ := E.per
  obtain ⟨i₂,g⟩ := E.large 100000000
  refine ⟨i₁+i₂+1,fun i hi => ?_⟩
  have g := g i (by omega)
  rw [Nat.cast_ofNat] at g
  have l := (left_real (show 1 ≤ α i by have := E.ge i; omega)).1
  rw [(h i (by omega)).1]
  linarith

/-- With one root sequence the upper ratio exceeds 0.36. -/
theorem upper_one (R1 : R = 1) (nr : ¬ TailRec)
    (hi : ∀ ε > 0, ∃ A : ℕ, ∀ n : ℕ, n ≥ A → (U n:ℝ) ≤ (q+ε)*n) : 0.36 < q := by
  by_contra! no
  obtain ⟨A,hi⟩ := hi 0.005 (by norm_num)
  obtain ⟨i₁,tv⟩ := E.two_values (E.incr_one R1)
  obtain ⟨i₂,gr⟩ := E.grow_one R1
  obtain ⟨i₃,bl⟩ := E.below (no_four nr)
  obtain ⟨i₄,g⟩ := E.gap A
  obtain ⟨i₅,la⟩ := E.large 100000000
  obtain ⟨i,ii⟩ : ∃ i, i = i₁+i₂+i₃+i₄+i₅+3 := ⟨_,rfl⟩
  have la := la i (by omega)
  rw [Nat.cast_ofNat] at la
  have g := g i (by omega)
  have st := E.step i
  have h := hi (β i-α i+1) (by omega)
  have t2 : (α (i+1):ℝ) ≤ U (β i-α i+1) := by exact_mod_cast (tv i (by omega)).2
  have gr := gr i (by omega)
  have b1 : (β i:ℝ) ≤ (left^[4] (α i):ℕ) := by exact_mod_cast (bl i (by omega)).le
  have b2 := left_four_real (show 3 ≤ α i by have := E.ge i; omega)
  have c2 : ((β i-α i+1:ℕ):ℝ) = β i-α i+1 := by
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
  have bb : (α i:ℝ) ≤ β i := by exact_mod_cast (show α i ≤ β i by omega)
  rw [c2] at h
  have : (q+0.005)*((β i:ℝ)-α i+1) ≤ 0.365*((β i:ℝ)-α i+1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- The two root sequences when the upper ratio is at most one. -/
theorem pair_facts (R2 : R = 2) (F : ¬ Supply 5 5)
    (sq : ∃ i₀, ∀ i ≥ i₀, 1.79*(α (i+1):ℝ) ≤ β i) :
    Incr α β ∧ (∃ i₀, ∀ i ≥ i₀, 1.18*(α i:ℝ) ≤ α (i+1)) ∧
    ∃ i₀, ∀ i ≥ i₀, 1.4999*(α i:ℝ) ≤ α (i+2) ∧ (β i:ℝ) ≤ 2.2503*α i := by
  subst R2
  obtain ⟨i₁,h⟩ := E.per
  obtain ⟨i₂,la⟩ := E.large 100000000
  obtain ⟨i₃,sq⟩ := sq
  obtain ⟨i₄,bl⟩ := E.below (no_two F)
  obtain ⟨i₅,g0⟩ := E.gap 0
  have all : ∀ i ≥ i₁+i₂+i₃+i₄+i₅+3, 1.4999*(α i:ℝ) ≤ α (i+2) ∧ (β i:ℝ) ≤ 2.2503*α i ∧
      1.79*(α (i+1):ℝ) ≤ β i := fun i hi => by
    have la := la i (by omega)
    rw [Nat.cast_ofNat] at la
    have g3 : 3 ≤ α i := by have := E.ge i; omega
    have l := (left_real (show 1 ≤ α i by omega)).1
    have b1 : (β i:ℝ) ≤ (left^[2] (α i):ℕ) := by exact_mod_cast (bl i (by omega)).le
    have b2 := left_two_real g3
    refine ⟨?_,by linarith,sq i (by omega)⟩
    rw [(h i (by omega)).1]
    linarith
  have gr : ∀ i ≥ i₁+i₂+i₃+i₄+i₅+3, 1.18*(α i:ℝ) ≤ α (i+1) := fun i hi => by
    have h1 := all i hi
    have h2 := all (i+1) (by omega)
    rw [show i+1+1 = i+2 by omega] at h2
    have : (0:ℝ) ≤ α i := Nat.cast_nonneg _
    linarith [h1.1,h2.2.1,h2.2.2]
  refine ⟨⟨i₁+i₂+i₃+i₄+i₅+3,fun i hi => ?_⟩,⟨_,gr⟩,⟨i₁+i₂+i₃+i₄+i₅+3,fun i hi => ⟨(all i hi).1,(all i hi).2.1⟩⟩⟩
  have h1 := all i hi
  have h2 := all (i+1) (by omega)
  rw [show i+1+1 = i+2 by omega] at h2
  have g1 := g0 i (by omega)
  have g2 := g0 (i+1) (by omega)
  rw [show i+1+1 = i+2 by omega] at g2
  have s1 := E.step i
  have s2 := E.step (i+1)
  have p : (0:ℝ) ≤ α i := Nat.cast_nonneg _
  have k1 : (β i:ℝ)+α (i+2) ≤ β (i+1)+α (i+1) := by linarith [h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2]
  have k2 : (β i:ℝ)+α (i+1) ≤ β (i+1)+α i := by linarith [h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2]
  have k1 : β i+α (i+2) ≤ β (i+1)+α (i+1) := by exact_mod_cast k1
  have k2 : β i+α (i+1) ≤ β (i+1)+α i := by exact_mod_cast k2
  omega

/-- Two root sequences force an upper ratio above 0.97. -/
theorem upper_two (R2 : R = 2) (F : ¬ Supply 5 5)
    (sq : ∃ i₀, ∀ i ≥ i₀, 1.79*(α (i+1):ℝ) ≤ β i)
    (hi : ∀ ε > 0, ∃ A : ℕ, ∀ n : ℕ, n ≥ A → (U n:ℝ) ≤ (q+ε)*n) : 0.97 < q := by
  by_contra! no
  obtain ⟨I,_,i₂,fa⟩ := E.pair_facts R2 F sq
  obtain ⟨A,hi⟩ := hi 0.005 (by norm_num)
  obtain ⟨i₁,tv⟩ := E.two_values I
  obtain ⟨i₄,g⟩ := E.gap A
  obtain ⟨i₅,la⟩ := E.large 100000000
  have up : ∀ i ≥ i₁+i₂+i₄+i₅+3, (α (i+1):ℝ) ≤ 1.2195*α i := fun i ii => by
    have la := la i (by omega)
    rw [Nat.cast_ofNat] at la
    have g := g i (by omega)
    have st := E.step i
    have h := hi (β i-α i+1) (by omega)
    have t2 : (α (i+1):ℝ) ≤ U (β i-α i+1) := by exact_mod_cast (tv i (by omega)).2
    have fa := (fa i (by omega)).2
    have c2 : ((β i-α i+1:ℕ):ℝ) = β i-α i+1 := by
      rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
    have bb : (α i:ℝ) ≤ β i := by exact_mod_cast (show α i ≤ β i by omega)
    rw [c2] at h
    have : (q+0.005)*((β i:ℝ)-α i+1) ≤ 0.975*((β i:ℝ)-α i+1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  obtain ⟨i,ii⟩ : ∃ i, i = i₁+i₂+i₄+i₅+3 := ⟨_,rfl⟩
  have u1 := up i (by omega)
  have u2 := up (i+1) (by omega)
  rw [show i+1+1 = i+2 by omega] at u2
  have fa := (fa i (by omega)).1
  have la := la i (by omega)
  rw [Nat.cast_ofNat] at la
  linarith

/-- The endpoint equality at slope one. -/
def _root_.Kol.Sg.Balanced (α β : ℕ → ℕ) := ∀ ε > (0:ℝ), ∃ i₀, ∀ i ≥ i₀,
  |(β i:ℝ)-α i-α (i+1)| ≤ ε*α i

/-- Slope one forces the endpoint equality. -/
theorem balanced (I : Incr α β) (nr : ¬ TailRec)
    (h : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 1)) : Balanced α β := by
  intro ε e0
  have e1 : 0 < ε/10 := by positivity
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h (min (ε/10) 1) (by positivity))
  have hA (n : ℕ) (hn : A+1 ≤ n) : (1-ε/10)*(n:ℝ) ≤ U n ∧ (U n:ℝ) ≤ (1+ε/10)*n := by
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have := hA n (by omega)
    rw [Real.dist_eq] at this
    obtain ⟨l1,l2⟩ := abs_lt.mp (this.trans_le (min_le_left _ _))
    constructor
    · exact ((lt_div_iff₀ n0).mp (by linarith : 1-ε/10 < (U n:ℝ)/n)).le
    · exact ((div_lt_iff₀ n0).mp (by linarith : (U n:ℝ)/n < 1+ε/10)).le
  obtain ⟨i₁,tv⟩ := E.two_values I
  obtain ⟨i₃,bl⟩ := E.below (no_four nr)
  obtain ⟨i₄,g⟩ := E.gap (A+1)
  obtain ⟨C,hC⟩ := exists_nat_ge (100000+100/ε)
  obtain ⟨i₅,la⟩ := E.large C
  refine ⟨i₁+i₃+i₄+i₅+3,fun i ii => ?_⟩
  have la := hC.trans (la i (by omega))
  have dv : 0 < 100/ε := by positivity
  have g := g i (by omega)
  have st := E.step i
  have h1 := (hA (β i-α (i+1)+1) (by omega)).1
  have h2 := (hA (β i-α i+1) (by omega)).2
  obtain ⟨t1,t2⟩ := tv i (by omega)
  have t1 : (U (β i-α (i+1)+1):ℝ) ≤ α i := by exact_mod_cast t1
  have t2 : (α (i+1):ℝ) ≤ U (β i-α i+1) := by exact_mod_cast t2
  have b1 : (β i:ℝ) ≤ (left^[4] (α i):ℕ) := by exact_mod_cast (bl i (by omega)).le
  have b2 := left_four_real (show 3 ≤ α i by have := E.ge i; omega)
  have c1 : ((β i-α (i+1)+1:ℕ):ℝ) = β i-α (i+1)+1 := by
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
  have c2 : ((β i-α i+1:ℕ):ℝ) = β i-α i+1 := by
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
  have bb : (α (i+1):ℝ) ≤ β i := by exact_mod_cast (show α (i+1) ≤ β i by omega)
  have ss : (α i:ℝ) ≤ α (i+1) := by exact_mod_cast st.le
  rw [c1] at h1
  rw [c2] at h2
  have ea : 100 ≤ ε*α i := by
    have : 100/ε ≤ α i := by linarith
    rw [div_le_iff₀ e0] at this
    linarith
  have m1 : ε/10*((β i:ℝ)-α (i+1)+1) ≤ ε/10*(6*α i) :=
    mul_le_mul_of_nonneg_left (by linarith) e1.le
  have m2 : ε/10*((β i:ℝ)-α i+1) ≤ ε/10*(6*α i) :=
    mul_le_mul_of_nonneg_left (by linarith) e1.le
  rw [abs_le]
  constructor <;> linarith

/-- The endpoint equality suffices for slope one. -/
theorem slope_one (B : Balanced α β) : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 1) := by
  classical
  have key : ∀ ε, 0 < ε → ε ≤ 1/2 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |(U n:ℝ)-n| ≤ 2*ε*n+1 := by
    intro ε e0 e2
    obtain ⟨i₀,B⟩ := B ε e0
    obtain ⟨i₁,h⟩ := E.formula
    obtain ⟨i₂,g0⟩ := E.gap 0
    obtain ⟨j,hj⟩ : ∃ j, j = max i₀ (max i₁ i₂) := ⟨_,rfl⟩
    obtain ⟨n₀,h⟩ := h j (by omega)
    refine ⟨n₀+β j+2,fun n hn => ?_⟩
    obtain ⟨_,M,h⟩ := h n (by omega)
    obtain ⟨i₃,gn⟩ := E.gap n
    have gj := g0 j (by omega)
    have cu (l : ℕ) (hl : j ≤ l) : ((β l-α (l+1):ℕ):ℝ) = β l-α (l+1) :=
      Nat.cast_sub (by have := g0 l (by omega); omega)
    have cv (l : ℕ) (hl : j ≤ l) : ((β l-α l:ℕ):ℝ) = β l-α l :=
      Nat.cast_sub (by have := g0 l (by omega); have := E.step l; omega)
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [abs_le]
    constructor
    · -- the first index whose interval is not complete
      have ex : ∃ i, j ≤ i ∧ n ≤ β i-α i := ⟨max j i₃,by omega,by
        have := gn (max j i₃) (by omega); have := E.step (max j i₃); omega⟩
      have sp := Nat.find_spec ex
      have mi := fun l => Nat.find_min ex (m := l)
      generalize Nat.find ex = i at *
      have ji : j < i := by
        refine lt_of_le_of_ne sp.1 fun e => ?_
        subst e
        omega
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt ji
      have pre : β (j+d)-α (j+d) < n := by
        by_contra! o
        exact mi (j+d) (by omega) ⟨by omega,o⟩
      have low := sum_lower (n := n) (m := max M (j+d+2)) (u := fun l => β l-α (l+1)) E.mono
        (i := j+d+1) sp.1 (by omega) fun l h1 h2 => by
          have : ¬ n ≤ β l-α l := fun o => mi l h2 ⟨h1,o⟩
          have := g0 l (by omega)
          have := E.step l
          omega
      rw [← h _ (by omega)] at low
      have B1 := abs_le.mp (B (j+d) (by omega))
      have B2 := abs_le.mp (B (j+d+1) (by omega))
      have q1 : ((β (j+d)-α (j+d):ℕ):ℝ) ≤ n := by exact_mod_cast pre.le
      rw [cv _ (by omega)] at q1
      have q2 : (n:ℝ) ≤ ((β (j+d+1)-α (j+d+1):ℕ):ℝ) := by exact_mod_cast sp.2
      rw [cv _ (by omega)] at q2
      have ss : (α (j+d):ℝ) ≤ α (j+d+1) := by exact_mod_cast (E.step (j+d)).le
      have a0 : (0:ℝ) ≤ α (j+d+1) := Nat.cast_nonneg _
      have m1 : ε*(α (j+d):ℝ) ≤ ε*α (j+d+1) := mul_le_mul_of_nonneg_left ss e0.le
      have a2 : (α (j+d+1):ℝ) ≤ 2*n := by nlinarith
      have m2 : ε*(α (j+d+1):ℝ) ≤ ε*(2*n) := mul_le_mul_of_nonneg_left a2 e0.le
      have st := E.step (j+d+1)
      rcases Nat.le_total (α (j+d+1+1)-α (j+d+1)) (n-1-(β (j+d+1)-α (j+d+1+1))) with o | o
      · rw [min_eq_left o] at low
        have : (α (j+d+1+1):ℝ) ≤ U n := by exact_mod_cast (show α (j+d+1+1) ≤ U n by omega)
        linarith [B2.1,B2.2]
      · rw [min_eq_right o] at low
        have : (α (j+d+1):ℝ)+n ≤ U n+1+((β (j+d+1)-α (j+d+1+1):ℕ):ℝ) := by
          exact_mod_cast (show α (j+d+1)+n ≤ U n+1+(β (j+d+1)-α (j+d+1+1)) by omega)
        rw [cu _ (by omega)] at this
        linarith [B2.1,B2.2]
    · -- the last index whose interval has begun
      have ex : ∃ i, ∀ l > i, n ≤ β l-α (l+1)+1 := ⟨i₃,fun l hl => by
        have := gn l (by omega); omega⟩
      have sp := Nat.find_spec ex
      have mi := fun l => Nat.find_min ex (m := l)
      generalize Nat.find ex = i at *
      have ji : j ≤ i := by
        by_contra! o
        have := sp j (by omega)
        have := E.step j
        omega
      have beg : β i-α (i+1)+1 < n ∨ i = j := by
        by_contra! o
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne ji (Ne.symm o.2))
        refine mi (j+d) (by omega) fun l hl => ?_
        rcases Nat.lt_or_ge (j+d+1) l with q | q
        · exact sp l q
        · rw [show l = j+d+1 by omega]; exact o.1
      have beg : β i-α (i+1) < n := by
        rcases beg with o | o
        · omega
        · rw [o]; omega
      have up := sum_upper (n := n) (m := max M (i+1)) (u := fun l => β l-α (l+1)) E.mono
        ji (by omega) sp
      rw [← h _ (by omega)] at up
      have B1 := abs_le.mp (B i (by omega))
      have q1 : ((β i-α (i+1):ℕ):ℝ) ≤ n := by exact_mod_cast beg.le
      rw [cu _ (by omega)] at q1
      have a0 : (0:ℝ) ≤ α i := Nat.cast_nonneg _
      have a2 : (α i:ℝ) ≤ 2*n := by nlinarith
      have m2 : ε*(α i:ℝ) ≤ ε*(2*n) := mul_le_mul_of_nonneg_left a2 e0.le
      have : (U n:ℝ)+((β i-α (i+1):ℕ):ℝ) ≤ α i+n := by
        exact_mod_cast (show U n+(β i-α (i+1)) ≤ α i+n by omega)
      rw [cu _ (by omega)] at this
      linarith [B1.1,B1.2]
  refine Metric.tendsto_atTop.mpr fun ε e0 => ?_
  obtain ⟨N,h⟩ := key (min (ε/8) (1/2)) (by positivity) (min_le_right _ _)
  obtain ⟨C,hC⟩ := exists_nat_gt (4/ε)
  refine ⟨N+C+1,fun n hn => ?_⟩
  have h := h n (by omega)
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : 4/ε < n := hC.trans_le (by exact_mod_cast (show C ≤ n by omega))
  rw [div_lt_iff₀ e0] at n1
  have m := mul_le_mul_of_nonneg_right (min_le_left (ε/8) (1/2)) n0.le
  rw [Real.dist_eq,show (U n:ℝ)/n-1 = ((U n:ℝ)-n)/n by field_simp,abs_div,abs_of_pos n0,
    div_lt_iff₀ n0]
  linarith

end Ends

#print axioms Ends.two_values
#print axioms Ends.lower
#print axioms Ends.ratio_bound
#print axioms Ends.upper_two
#print axioms Ends.balanced
#print axioms Ends.slope_one
end Kol.Sg
