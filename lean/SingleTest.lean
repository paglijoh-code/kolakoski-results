import SingleBounds

/-! singleton-doubling: the final statements (results/returns/singleton-doubling).
`U n` counts the words of length n that occur once in the Kolakoski word, `Pairs.F n` those that
occur a positive finite number of times. `TailRec` says that the suffix from site 3 is recurrent. -/
namespace Kol.Sg
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest Kol.StripTest
open Kol.Pairs Kol.One Filter Topology
open scoped ENNReal
variable {a b c x y z r t n m N L i j R : ℕ} {α β : ℕ → ℕ} {p q s ε l σ : ℝ}

/-- The lower limit of U(n)/n. -/
noncomputable def low : ℝ≥0∞ := liminf (fun n : ℕ => (U n:ℝ≥0∞)/n) atTop
/-- The upper limit of U(n)/n. -/
noncomputable def high : ℝ≥0∞ := limsup (fun n : ℕ => (U n:ℝ≥0∞)/n) atTop

lemma low_le_high : low ≤ high := liminf_le_limsup

lemma quot (hn : 1 ≤ n) : (U n:ℝ≥0∞)/n = ENNReal.ofReal ((U n:ℝ)/n) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]

lemma low_isLow (h : low < ⊤) : IsLow U low.toReal := by
  have e := ENNReal.ofReal_toReal h.ne
  constructor
  · intro ε e0
    rcases lt_or_ge (low.toReal-ε) 0 with o | o
    · refine ⟨0,fun n _ => ?_⟩
      have : (0:ℝ) ≤ n := Nat.cast_nonneg _
      have := mul_nonpos_of_nonpos_of_nonneg o.le this
      exact this.trans (Nat.cast_nonneg _)
    · have lt : ENNReal.ofReal (low.toReal-ε) < low := by
        conv_rhs => rw [← e]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      obtain ⟨A,g⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf lt)
      refine ⟨A+1,fun n hn => ?_⟩
      have g := g n (by omega)
      rw [quot (by omega)] at g
      have g := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg o).mp g
      exact ((lt_div_iff₀ (by exact_mod_cast (show 0 < n by omega))).mp g).le
  · intro ε e0 A
    have t0 : 0 ≤ low.toReal := ENNReal.toReal_nonneg
    have lt : low < ENNReal.ofReal (low.toReal+ε) := by
      conv_lhs => rw [← e]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨n,hn,g⟩ := frequently_atTop.mp (frequently_lt_of_liminf_lt (by isBoundedDefault) lt)
      (A+1)
    refine ⟨n,by omega,?_⟩
    rw [quot (by omega)] at g
    have g := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp g
    exact ((div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega))).mp g).le

lemma high_below (q0 : 0 < q) (h : high < ENNReal.ofReal q) :
    ∃ A : ℕ, ∀ n : ℕ, n ≥ A → (U n:ℝ) ≤ q*n := by
  obtain ⟨A,g⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt h)
  refine ⟨A+1,fun n hn => ?_⟩
  have g := g n (by omega)
  rw [quot (by omega)] at g
  have g := (ENNReal.ofReal_lt_ofReal_iff q0).mp g
  exact ((div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega))).mp g).le

lemma high_isHigh (h : high < ⊤) (ε : ℝ) (e0 : 0 < ε) :
    ∃ A : ℕ, ∀ n : ℕ, n ≥ A → (U n:ℝ) ≤ (high.toReal+ε)*n := by
  have t0 : 0 ≤ high.toReal := ENNReal.toReal_nonneg
  refine high_below (by linarith) ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal h.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

lemma low_often (h : low < ENNReal.ofReal p) (p0 : 0 < p) (N : ℕ) : ∃ n ≥ N, (U n:ℝ) < p*n := by
  obtain ⟨n,hn,g⟩ := frequently_atTop.mp (frequently_lt_of_liminf_lt (by isBoundedDefault) h) (N+1)
  refine ⟨n,by omega,?_⟩
  rw [quot (by omega)] at g
  have g := (ENNReal.ofReal_lt_ofReal_iff p0).mp g
  exact (div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega))).mp g

lemma of_tendsto (h : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 l)) :
    low = ENNReal.ofReal l ∧ high = ENNReal.ofReal l := by
  have g : Tendsto (fun n : ℕ => (U n:ℝ≥0∞)/n) atTop (𝓝 (ENNReal.ofReal l)) := by
    refine (ENNReal.tendsto_ofReal h).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (quot hn).symm
  exact ⟨g.liminf_eq,g.limsup_eq⟩

lemma rec_zero (h : TailRec) : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  have : (U n:ℝ) ≤ 2 := by exact_mod_cast recurrent_two h n
  gcongr

lemma enum_unique {α' β' : ℕ → ℕ} (M : Enum α β) (M' : Enum α' β') : α' = α ∧ β' = β := by
  have r : Set.range α' = Set.range α := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩; exact (M.all _ _ (M'.mem i)).imp fun j h => h.1
    · rintro ⟨i,rfl⟩; exact (M'.all _ _ (M.mem i)).imp fun j h => h.1
  have e := (M'.mono.range_inj_of_wellFoundedLT M.mono).mp r
  refine ⟨e,funext fun i => ?_⟩
  have := M'.mem i
  rw [e] at this
  exact this.first (M.mem i)

/-- **Endpoint restrictions.** If cut 3 lacks supply and limsup U(n)/n < 1.1, the pairs of ends of
the roots form one of five sets, every [x,P(x)+L] with x large recurs arbitrarily late at each
precision, and with two roots the ends satisfy b_i ≥ 1.60 a_{i+1}. -/
theorem endpoint_restrictions (A : ¬ Supply 3 3) (h : high < ENNReal.ofReal 1.1) :
    (Roots = {(4,5)} ∨ Roots = {(4,4)} ∨ Roots = {(5,5)} ∨ Roots = {(6,6),(7,8)} ∨
      Roots = {(7,8),(8,9)}) ∧
    (∀ L, ∃ X, ∀ x ≥ X, Strong x (P x+L)) ∧
    (Roots = {(6,6),(7,8)} ∨ Roots = {(7,8),(8,9)} →
      (∀ α β, Enum α β → ∃ i₀, ∀ i ≥ i₀, 1.60*(α (i+1):ℝ) ≤ β i) ∧
      ∃ X, ∀ x ≥ X, Strong x ⌊1.60*(x:ℝ)⌋₊) :=
  small_upper A (high_below (by norm_num) h)

/-- **Endpoint representation.** For a nonrecurrent tail and liminf U(n)/n < 1.99. The structure
`Ends` contains the periodic lists; `Ends.formula` is the counting formula. If cut 3 has supply the
lists come from cut 5 and m = 10 or 11; otherwise they list all maximal supplied intervals. -/
theorem representation (nr : ¬ TailRec) (h : low < ENNReal.ofReal 1.99) :
    (Supply 3 3 ∧ ∃ m, 10 ≤ m ∧ m ≤ 11 ∧
      Ends (fun i => left^[i] 5) (fun i => right^[i] m) 1 ∧
      ∃ i₀, ∀ i ≥ i₀, left^[i+3] 5 ≤ right^[i] m) ∨
    (¬ Supply 3 3 ∧ ∃ α β R, Enum α β ∧ Ends α β R ∧ R ≤ {r | Root Supply r}.ncard ∧
      ∃ i₀, ∀ i ≥ i₀, α (i+1) ≤ β i ∧ ¬ Hit 0 (α (i+1)-1) (β i+1)) := by
  by_cases A : Supply 3 3
  · obtain ⟨m,m1,m2,_,E⟩ := ends_five A nr
    refine Or.inl ⟨A,m,m1,m2,E,1,fun i hi => ?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    have g := surplus (x := m) (y := left^[3] 5) (t := 1)
      ((show left^[1] (left^[3] 5) ≤ right^[1] 10 by decide +kernel).trans (right_mono (by omega) 1)) d
    have := left_iter_ge (show 3 ≤ left^[3] 5 by decide +kernel) (1+d)
    rw [Function.iterate_add_apply]
    omega
  · have L := listed_of A fun N => low_often h (by norm_num) N
    exact Or.inr ⟨A,ends_listed A L⟩

/-- Some endpoint lists exist. -/
lemma some_ends (nr : ¬ TailRec) (h : low < ENNReal.ofReal 1.99) : ∃ α β R, Ends α β R := by
  rcases representation nr h with ⟨_,m,_,_,E,_⟩ | ⟨_,α,β,R,_,E,_⟩
  · exact ⟨_,_,_,E⟩
  · exact ⟨α,β,R,E⟩

/-- Below 1.99 a nonrecurrent tail has lower ratio above 0.24. -/
theorem low_big (nr : ¬ TailRec) (h : low < ENNReal.ofReal 1.99) : 0.24 < low.toReal := by
  obtain ⟨α,β,R,E⟩ := some_ends nr h
  obtain ⟨N,g⟩ := E.lower nr
  obtain ⟨n,hn,q⟩ := (low_isLow (h.trans ENNReal.ofReal_lt_top)).near 0.001 (by norm_num) (N+1)
  have g := g n (by omega)
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have := le_of_mul_le_mul_right (g.trans q) n0
  linarith

lemma low_real (h : low < ENNReal.ofReal 1.99) : low.toReal < 1.99 := by
  have := (ENNReal.toReal_lt_toReal (h.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr h
  rwa [ENNReal.toReal_ofReal (by norm_num)] at this

/-- A finite limit of U(n)/n below 1.99 is zero, for a recurrent tail, or one. -/
theorem limit_zero_one (h : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 l)) (l2 : l < 1.99) :
    (TailRec ∧ l = 0) ∨ (¬ TailRec ∧ l = 1) := by
  by_cases nr : TailRec
  · exact Or.inl ⟨nr,tendsto_nhds_unique h (rec_zero nr)⟩
  · refine Or.inr ⟨nr,?_⟩
    have e := (of_tendsto h).1
    have lw : low < ENNReal.ofReal 1.99 := by
      rw [e]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr l2
    have big := low_big nr lw
    have l0 : 0 ≤ l := ge_of_tendsto' h fun n => by positivity
    rw [e,ENNReal.toReal_ofReal l0] at big
    obtain ⟨α,β,R,E⟩ := some_ends nr lw
    obtain ⟨z,rfl⟩ := limit_int E.shape h
    have z1 : 0 < z := by exact_mod_cast (show (0:ℝ) < z by linarith)
    have z2 : z < 2 := by exact_mod_cast (show (z:ℝ) < 2 by linarith)
    rw [show z = 1 by omega]
    norm_num

lemma root_image : {r | Root Supply r} = Prod.fst '' Roots := by
  ext a
  constructor
  · rintro ⟨b,h,l⟩; exact ⟨(a,b),⟨h,l⟩,rfl⟩
  · rintro ⟨⟨a',b⟩,⟨h,l⟩,rfl⟩; exact ⟨b,h,l⟩

lemma root_single {e : ℕ × ℕ} (h : Roots = {e}) : {r | Root Supply r}.ncard = 1 := by
  rw [root_image,h,Set.image_singleton,Set.ncard_singleton]

lemma root_pair {e f : ℕ × ℕ} (h : Roots = {e,f}) : {r | Root Supply r}.ncard ≤ 2 := by
  rw [root_image,h,Set.image_pair]
  exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

/-- The endpoint lists when limsup U(n)/n ≤ 1 and cut 3 lacks supply. -/
lemma lists_one (A : ¬ Supply 3 3) (h : high ≤ 1) : ∃ α β R, Enum α β ∧ Ends α β R ∧
    (Supply 5 5 → R = 1) ∧ (R = 1 ∨ (R = 2 ∧ ¬ Supply 5 5 ∧
      ∃ i₀, ∀ i ≥ i₀, 1.79*(α (i+1):ℝ) ≤ β i)) := by
  have one (v : ℝ) (hv : 1 < v) : high < ENNReal.ofReal v :=
    h.trans_lt (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hv)
  have L := listed_of A fun N => low_often (low_le_high.trans_lt (one 1.99 (by norm_num)))
    (by norm_num) N
  obtain ⟨α,β,R,M,E,cd,last⟩ := ends_listed A L
  have rp := E.rpos
  have five (F : Supply 5 5) : R = 1 := by
    have : {r | Root Supply r}.ncard = 1 := by
      rcases roots_five A F with g | g | g <;> exact root_single g
    omega
  refine ⟨α,β,R,M,E,five,?_⟩
  by_cases F : Supply 5 5
  · exact Or.inl (five F)
  have two : {r | Root Supply r}.ncard ≤ 2 := by
    rcases (endpoint_restrictions A (one 1.1 (by norm_num))).1 with g | g | g | g | g
    · exact (root_single g).le.trans (by omega)
    · exact (root_single g).le.trans (by omega)
    · exact (root_single g).le.trans (by omega)
    · exact root_pair g
    · exact root_pair g
  rcases (show R = 1 ∨ R = 2 by omega) with o | o
  · exact Or.inl o
  · refine Or.inr ⟨o,F,?_⟩
    obtain ⟨i₁,g⟩ := E.squeeze A F last (high_below (by norm_num) (one 1.0001 (by norm_num)))
      (by norm_num)
    obtain ⟨i₂,la⟩ := E.large 100000
    refine ⟨i₁+i₂,fun i hi => ?_⟩
    have g := g i (by omega)
    have la := la (i+1) (by omega)
    rw [Nat.cast_ofNat] at la
    linarith

/-- **Oscillation.** If limsup U(n)/n ≤ 1 then either the tail is recurrent and both ratios vanish,
or the lower ratio p exceeds 0.24 and the upper ratio is at least 1.18p/(1+0.18p); if moreover the
upper ratio is below 0.97, it exceeds 0.36 and is at least 1.49p/(1+0.49p). -/
theorem oscillation (h : high ≤ 1) :
    (TailRec ∧ low = 0 ∧ high = 0) ∨
    (¬ TailRec ∧ 0.24 < low.toReal ∧
      1.18*low.toReal/(1+0.18*low.toReal) ≤ high.toReal ∧
      (high.toReal < 0.97 → 0.36 < high.toReal ∧
        1.49*low.toReal/(1+0.49*low.toReal) ≤ high.toReal)) := by
  by_cases nr : TailRec
  · have := of_tendsto (rec_zero nr)
    rw [ENNReal.ofReal_zero] at this
    exact Or.inl ⟨nr,this⟩
  refine Or.inr ⟨nr,?_⟩
  have ht : high < ⊤ := h.trans_lt ENNReal.one_lt_top
  have lt : low < ⊤ := low_le_high.trans_lt ht
  have l2 : low < ENNReal.ofReal 1.99 := (low_le_high.trans h).trans_lt (by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have big := low_big nr l2
  have p1 : low.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (low_le_high.trans h)
    rwa [ENNReal.toReal_one] at this
  have lo := (low_isLow lt).below
  have hi := high_isHigh ht
  have one {α β : ℕ → ℕ} (E : Ends α β 1) (v : ℝ) (v1 : 1 ≤ v) (v2 : v ≤ 1.49) :
      v*low.toReal/(1+(v-1)*low.toReal) ≤ high.toReal := by
    refine E.ratio_bound (E.incr_one rfl) v1 ?_ (by linarith) p1 lo hi
    obtain ⟨i₀,g⟩ := E.grow_one rfl
    refine ⟨i₀,fun i ii => le_trans ?_ (g i ii)⟩
    have : (0:ℝ) ≤ α i := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have fin {α β : ℕ → ℕ} (E : Ends α β 1) : 0.24 < low.toReal ∧
      1.18*low.toReal/(1+0.18*low.toReal) ≤ high.toReal ∧
      (high.toReal < 0.97 → 0.36 < high.toReal ∧
        1.49*low.toReal/(1+0.49*low.toReal) ≤ high.toReal) := by
    have a1 := one E 1.18 (by norm_num) (by norm_num)
    have a2 := one E 1.49 (by norm_num) le_rfl
    rw [show (1.18:ℝ)-1 = 0.18 by norm_num] at a1
    rw [show (1.49:ℝ)-1 = 0.49 by norm_num] at a2
    exact ⟨big,a1,fun _ => ⟨E.upper_one rfl nr hi,a2⟩⟩
  by_cases A : Supply 3 3
  · obtain ⟨m,_,_,_,E⟩ := ends_five A nr
    exact fin E
  obtain ⟨α,β,R,_,E,_,o⟩ := lists_one A h
  rcases o with rfl | ⟨R2,F,sq⟩
  · exact fin E
  · obtain ⟨I,gr,_⟩ := E.pair_facts R2 F sq
    have a1 := E.ratio_bound I (by norm_num) gr (by linarith) p1 lo hi
    rw [show (1.18:ℝ)-1 = 0.18 by norm_num] at a1
    refine ⟨big,a1,fun g => ?_⟩
    have := E.upper_two R2 F sq hi
    linarith

/-- An upper ratio of at most 0.36 forces recurrence of the tail. -/
theorem recurrent_of_upper (h : high ≤ ENNReal.ofReal 0.36) : TailRec := by
  have h1 : high ≤ 1 := h.trans (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have t := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by norm_num)] at t
  rcases oscillation h1 with g | ⟨_,_,_,g⟩
  · exact g.1
  · have := (g (by linarith)).1
    linarith

/-- A limit below one forces recurrence of the tail. -/
theorem recurrent_of_limit (h : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 l)) (l1 : l < 1) :
    TailRec := by
  rcases limit_zero_one h (by linarith) with g | g
  · exact g.1
  · linarith [g.2]

/-- An endpoint that reaches the third image of its start is too far for slope one. -/
lemma not_balanced (E : Ends α β 1) (f : ∃ i₀, ∀ i ≥ i₀, left^[3] (α i) ≤ β i) :
    ¬ Balanced α β := by
  intro B
  obtain ⟨i₁,B⟩ := B 0.1 (by norm_num)
  obtain ⟨i₂,f⟩ := f
  obtain ⟨i₃,pe⟩ := E.per
  obtain ⟨i₄,la⟩ := E.large 100000
  obtain ⟨i,ii⟩ : ∃ i, i = i₁+i₂+i₃+i₄+3 := ⟨_,rfl⟩
  have B := (abs_le.mp (B i (by omega))).2
  have f := f i (by omega)
  have la := la i (by omega)
  rw [Nat.cast_ofNat] at la
  have g3 : 3 ≤ α i := by have := E.ge i; omega
  have h1 := left_iter_ge g3 1
  have h2 := left_iter_ge g3 2
  have l1 := left_real (show 1 ≤ α i by omega)
  have l2 := (left_real (show 1 ≤ left^[1] (α i) by omega)).1
  have l3 := (left_real (show 1 ≤ left^[2] (α i) by omega)).1
  change _ ≤ ((left^[2] (α i):ℕ):ℝ) at l2
  change _ ≤ ((left^[3] (α i):ℕ):ℝ) at l3
  change 1.49995*(left (α i):ℝ)-1386 ≤ _ at l2
  have f : ((left^[3] (α i):ℕ):ℝ) ≤ β i := by exact_mod_cast f
  rw [(pe i (by omega)).1] at B
  linarith [l1.1,l1.2]

/-- **Slope one, necessity.** -/
theorem slope_one_forces (nr : ¬ TailRec)
    (h : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 1)) :
    ¬ Supply 3 3 ∧ (Roots = {(4,4)} ∨ Roots = {(5,5)} ∨ Roots = {(6,6),(7,8)} ∨
      Roots = {(7,8),(8,9)}) ∧ ∀ α β, Enum α β → Balanced α β := by
  have h1 : high ≤ 1 := by rw [(of_tendsto h).2,ENNReal.ofReal_one]
  have A : ¬ Supply 3 3 := fun A => by
    have l2 : low < ENNReal.ofReal 1.99 := (low_le_high.trans h1).trans_lt (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
    rcases representation nr l2 with ⟨_,m,_,_,E,i₀,f⟩ | g
    · refine not_balanced E ⟨i₀,fun i hi => ?_⟩ (E.balanced (E.incr_one rfl) nr h)
      rw [← Function.iterate_add_apply,Nat.add_comm]
      exact f i hi
    · exact g.1 A
  obtain ⟨α,β,R,M,E,five,o⟩ := lists_one A h1
  have B : Balanced α β := by
    rcases o with o | ⟨R2,F,sq⟩
    · exact E.balanced (E.incr_one o) nr h
    · exact E.balanced (E.pair_facts R2 F sq).1 nr h
  refine ⟨A,?_,fun α' β' M' => by obtain ⟨rfl,rfl⟩ := enum_unique M M'; exact B⟩
  rcases (endpoint_restrictions A (h1.trans_lt (by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)))).1 with g | g
  · exfalso
    have m : ((4,5) : ℕ × ℕ) ∈ Roots := by rw [g]; exact rfl
    have R1 := five (supply_sub m.1.2.2.1 (by omega) le_rfl le_rfl)
    subst R1
    refine not_balanced E ⟨left^[4] 4,fun i hi => ?_⟩ B
    obtain ⟨t,p,q,h,pq,e1,e2⟩ := from_root A _ _ (M.mem i)
    have mem : (p,q) ∈ Roots := ⟨h,pq⟩
    rw [g] at mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp mem)
    have t4 : 4 ≤ t := by
      by_contra! o
      have g1 := left_iter_le (a := 4) t (4-t) (by omega)
      rw [show t+(4-t) = 4 by omega,e1] at g1
      have g2 := E.ge i
      have g3 := left_iter_le (a := 4) (t+1) (3-t) (by omega)
      rw [show t+1+(3-t) = 4 by omega,Function.iterate_succ_apply',e1] at g3
      have := left_grows (show 3 ≤ α i by have := (M.mem i).1; omega)
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le t4
    have s := surplus (x := 5) (y := left^[3] 4) (t := 4) (by decide +kernel) d
    have := left_iter_ge (show 3 ≤ left^[3] 4 by decide +kernel) (4+d)
    rw [← e1,← e2,← Function.iterate_add_apply,Nat.add_comm 3,Function.iterate_add_apply]
    omega
  · exact g

/-- **Slope one, sufficiency.** -/
theorem slope_one_of (A : ¬ Supply 3 3) (r : Roots = {(4,4)} ∨ Roots = {(5,5)} ∨
    Roots = {(6,6),(7,8)} ∨ Roots = {(7,8),(8,9)}) (M : Enum α β) (B : Balanced α β) :
    Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 1) := by
  have L : Listed := by
    rcases r with g | g | g | g
    · have m : ((4,4) : ℕ × ℕ) ∈ Roots := by rw [g]; exact rfl
      by_contra F
      have := root_six (fun f => F (Or.inl f)) m.1
      omega
    · have m : ((5,5) : ℕ × ℕ) ∈ Roots := by rw [g]; exact rfl
      exact Or.inl m.1.2.2.1
    · have m : ((7,8) : ℕ × ℕ) ∈ Roots := by rw [g]; exact Or.inr rfl
      exact Or.inr ⟨(7,8),by decide,m.1⟩
    · have m : ((7,8) : ℕ × ℕ) ∈ Roots := by rw [g]; exact Or.inl rfl
      exact Or.inr ⟨(7,8),by decide,m.1⟩
  obtain ⟨α',β',R,M',E,_⟩ := ends_listed A L
  obtain ⟨rfl,rfl⟩ := enum_unique M' M
  exact E.slope_one B

/-- **One-sided control below ratio one.** -/
theorem one_sided (h : low < 1) (hσ : σ = 1 ∨ σ = -1)
    (dz : ∀ ε > 0, DensityZero {n | ε < σ*D U n}) : TailRec := by
  by_contra nr
  have l2 : low < ENNReal.ofReal 1.99 := h.trans (by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  obtain ⟨α,β,R,E⟩ := some_ends nr l2
  have t := converges E.shape (low_isLow (h.trans ENNReal.one_lt_top)) hσ dz
  refine nr (recurrent_of_limit t ?_)
  have := (ENNReal.toReal_lt_toReal (h.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr h
  rwa [ENNReal.toReal_one] at this

/-- The tolerance form follows from a one-sided bound by o(1) off a set of density zero. -/
lemma tolerance {f : ℕ → ℝ} {S : Set ℕ} {g : ℕ → ℝ} (hS : DensityZero S)
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ n ∉ S, f n ≤ g n) (e0 : 0 < ε) :
    DensityZero {n | ε < f n} := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hg.eventually (gt_mem_nhds e0))
  have bd (N : ℕ) : (({n | ε < f n} ∩ Set.Iio N).ncard:ℝ)/N ≤
      ((S ∩ Set.Iio N).ncard:ℝ)/N+A/N := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have sub : {n | ε < f n} ∩ Set.Iio N ⊆ (S ∩ Set.Iio N) ∪ Set.Iio A := by
      rintro n ⟨h1,h2⟩
      by_cases s : n ∈ S
      · exact Or.inl ⟨s,h2⟩
      · refine Or.inr ?_
        by_contra o
        have a := hA n (not_lt.mp o)
        have b := h n s
        have c : ε < f n := h1
        linarith
    have := (Set.ncard_le_ncard sub (((Set.finite_Iio N).inter_of_right S).union
      (Set.finite_Iio A))).trans (Set.ncard_union_le _ _)
    rw [show (Set.Iio A).ncard = A by rw [Set.ncard_Iio,Nat.card_Iio]] at this
    exact_mod_cast this
  refine squeeze_zero (fun N => by positivity) bd ?_
  have := hS.add (tendsto_const_div_atTop_nhds_zero_nat (A:ℝ))
  rwa [add_zero] at this

/-- The same with the hypothesis D(n) ≤ o(1) or -D(n) ≤ o(1) off a set of density zero. -/
theorem one_sided' (h : low < 1) (hσ : σ = 1 ∨ σ = -1) {S : Set ℕ} {g : ℕ → ℝ}
    (hS : DensityZero S) (hg : Tendsto g atTop (𝓝 0)) (b : ∀ n ∉ S, σ*D U n ≤ g n) : TailRec :=
  one_sided h hσ fun _ e0 => tolerance hS hg b e0

/-- **Both signs of excess.** δ is at most the distance of the lower ratio to every integer. -/
theorem both_excess (nr : ¬ TailRec) (h : low < ENNReal.ofReal 1.99) {δ : ℝ} (d0 : 0 < δ)
    (hδ : ∀ z : ℤ, δ ≤ |low.toReal-z|) :
    UpperPos {n | δ/1000 < D U n} ∧ UpperPos {n | D U n < -(δ/1000)} := by
  obtain ⟨α,β,R,E⟩ := some_ends nr h
  exact both_signs E.shape (low_isLow (h.trans ENNReal.ofReal_lt_top)) (low_real h) d0 hδ

lemma pos_of_not_zero {S : Set ℕ} (h : ¬ DensityZero S) : UpperPos S := by
  unfold UpperPos
  by_contra! no
  refine h (Metric.tendsto_atTop.mpr fun ε e0 => ?_)
  obtain ⟨N₀,g⟩ := no ε e0
  refine ⟨N₀+1,fun N hN => ?_⟩
  have n0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ n0]
  exact g N (by omega)

/-- **The convergence criterion.** If liminf U(n)/n < 1.99, convergence of U(n)/n is equivalent to
one-sided control for one fixed sign, and to control for both signs. The limit is zero or one. If
U(n)/n does not converge, both signs have linear excess on sets of positive upper density. -/
theorem convergence (h : low < ENNReal.ofReal 1.99) :
    ((∃ l, Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 l)) ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ε > 0, DensityZero {n | ε < σ*D U n}) ∧
    ((∃ l, Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 l)) ↔
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ ε > 0, DensityZero {n | ε < σ*D U n}) ∧
    (∀ l, Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 l) → l = 0 ∨ l = 1) ∧
    ((¬ ∃ l, Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 l)) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ ε > 0, UpperPos {n | ε < σ*D U n}) := by
  have back (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (dz : ∀ ε > 0, DensityZero {n | ε < σ*D U n}) :
      ∃ l, Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 l) := by
    by_cases nr : TailRec
    · exact ⟨0,rec_zero nr⟩
    · obtain ⟨α,β,R,E⟩ := some_ends nr h
      exact ⟨_,converges E.shape (low_isLow (h.trans ENNReal.ofReal_lt_top)) hσ dz⟩
  have fwd (l : ℝ) (t : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 l)) (σ : ℝ) (ε : ℝ)
      (e0 : 0 < ε) : DensityZero {n | ε < σ*D U n} := zero_of_tendsto (D_zero t) e0
  refine ⟨⟨fun ⟨l,t⟩ => ⟨1,Or.inl rfl,fwd l t 1⟩,fun ⟨σ,s,d⟩ => back σ s d⟩,
    ⟨fun ⟨l,t⟩ σ _ => fwd l t σ,fun d => back 1 (Or.inl rfl) (d 1 (Or.inl rfl))⟩,fun l t => ?_,
    fun no σ s => ?_⟩
  · have e := (of_tendsto t).1
    rw [e] at h
    rcases limit_zero_one t ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp h) with g | g
    · exact Or.inl g.2
    · exact Or.inr g.2
  · by_contra! o
    exact no (back σ s fun ε e0 => by_contra fun d => o ε e0 (pos_of_not_zero d))

#print axioms endpoint_restrictions
#print axioms representation
#print axioms limit_zero_one
#print axioms oscillation
#print axioms recurrent_of_upper
#print axioms slope_one_forces
#print axioms slope_one_of
#print axioms one_sided'
#print axioms both_excess
#print axioms convergence
end Kol.Sg
