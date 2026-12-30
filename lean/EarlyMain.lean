import EarlyFrame

/-! early-atoms, first claim: an occurrence that starts early, of a word that occurs twice, is
carried by at most two paths. -/
namespace Kol.Early
open Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Desc Filter Topology
variable {n J ℓ x y t p q : ℕ → ℕ} {M D K C : ℕ} {ε α β : ℝ} {c : ℕ → ℕ → ℝ} {ω ω' : ℕ → ℕ}
  {X Y L T A B m : ℕ}

/-- The hypotheses on the lengths n and on two occurrences of a word of length ℓ, after the cuts
x and y. Only x has to be early. The letter J is the least level with `n ≤ u J`. -/
structure Repeats (M D : ℕ) (ε : ℝ) (n J ℓ x y : ℕ → ℕ) : Prop where
  grow : Tendsto n atTop atTop
  inc : ∀ j, F (n j+1) ≤ F (n j)+D
  level : ∀ j, Least (n j) (J j)
  pos : 0 < ε
  long : ∀ j, ε*n j ≤ ℓ j
  short : ∀ j, ℓ j ≤ n j
  start : ∀ j, x j ≤ M*n j
  other : ∀ j, y j ≠ x j
  same : ∀ j, seg (y j) (y j+ℓ j) = seg (x j) (x j+ℓ j)

lemma Repeats.comp (h : Repeats M D ε n J ℓ x y) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Repeats M D ε (n ∘ φ) (J ∘ φ) (ℓ ∘ φ) (x ∘ φ) (y ∘ φ) :=
  ⟨h.grow.comp hφ.tendsto_atTop,fun _ => h.inc _,fun _ => h.level _,h.pos,fun _ => h.long _,
    fun _ => h.short _,fun _ => h.start _,fun _ => h.other _,fun _ => h.same _⟩

lemma Repeats.symm (h : Repeats M D ε n J ℓ x y) (hy : ∀ j, y j ≤ M*n j) :
    Repeats M D ε n J ℓ y x :=
  ⟨h.grow,h.inc,h.level,h.pos,h.long,h.short,hy,fun j => (h.other j).symm,fun j => (h.same j).symm⟩

lemma Repeats.factor (h : Repeats M D ε n J ℓ x y) : ∃ K : ℕ, ∀ j, n j ≤ K*ℓ j := by
  obtain ⟨K,hK⟩ := exists_nat_ge (1/ε)
  refine ⟨K,fun j => ?_⟩
  have a : 1 ≤ (K:ℝ)*ε := (div_le_iff₀ h.pos).mp hK
  have b : (n j:ℝ) ≤ K*ℓ j := by
    calc (n j:ℝ) = 1*n j := (one_mul _).symm
      _ ≤ K*ε*n j := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)
      _ = K*(ε*n j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.long j) (Nat.cast_nonneg _)
  exact_mod_cast b

/-! ### The seeds of two occurrences -/

/-- The common reduction of the two occurrences, without their first letters, ends after T steps
with words of length at most one after the cuts A and B. -/
def Ends (X Y L T A B : ℕ) : Prop := ∃ w ≤ 1, Red (X+1) (X+L) (Y+1) T A (A+w) B

/-- What the seeds say about the two occurrences. -/
structure Seeds (X Y L T A B : ℕ) : Prop where
  pos : 1 ≤ A
  lt : A < B
  col : phs T B = phs T A
  left : P^[T] (A-3) ≤ X
  right : X+L ≤ P^[T] (A+4)
  left' : P^[T] (B-3) ≤ Y
  right' : Y+L ≤ P^[T] (B+4)
  inner' : P^[T] B ≤ Y+L

lemma good_start (l : 1 ≤ L) (same : seg Y (Y+L) = seg X (X+L)) : Good 0 (X+1) (X+L) (Y+1) := by
  have a : At 0 X (X+L) Y := ⟨by rw [Nat.add_sub_cancel_left]; exact same,rfl⟩
  have b := a.sub (x := X+1) (z := X+L) (by omega) (by omega) le_rfl
  rw [Nat.add_sub_cancel_left] at b
  exact ⟨by omega,by omega,by omega,b⟩

lemma ends_ex (l : 1 ≤ L) (same : seg Y (Y+L) = seg X (X+L)) : ∃ T A B, Ends X Y L T A B := by
  have g := good_start l same
  obtain ⟨t,p,q,p',r,s⟩ := Red.ends g _ 0 _ _ _ le_rfl .zero
  have := (r.facts g).good.le
  exact ⟨t,p,p',q-p,by omega,by rwa [show p+(q-p) = q by omega]⟩

lemma Ends.seeds (h : Ends X Y L T A B) (xy : X < Y) (l : 1 ≤ L)
    (same : seg Y (Y+L) = seg X (X+L)) : Seeds X Y L T A B := by
  obtain ⟨w,w1,h⟩ := h
  have f := h.facts (good_start l same)
  have e : Y+1+(X+L-(X+1)) = Y+L := by omega
  have a := cover_left f.lo
  have a' := cover_left f.lo'
  have b := cover_right f.hi
  have b' := cover_right f.hi'
  have i := f.inner'
  rw [e] at b' i
  exact ⟨f.good.pos,f.order (by omega),f.good.copy.bits,by omega,b.trans (iter_mono T (by omega)),
    by omega,b'.trans (iter_mono T (by omega)),(iter_mono T (by omega)).trans i⟩

/-- The seeds lie far below the level of the word. -/
lemma ends_far (U : Unbounded) (M D K C : ℕ) : ∃ N, ∀ n ≥ N, F (n+1) ≤ F n+D → ∀ J, Least n J →
    ∀ X Y L T A B, X < Y → X ≤ M*n → L ≤ n → n ≤ K*L → seg Y (Y+L) = seg X (X+L) →
    Ends X Y L T A B → T+C ≤ J := by
  obtain ⟨N,far⟩ := steps_far U (M+1) D (2*K) C
  refine ⟨N+K+1,fun n hn hd J hJ X Y L T A B xy xM Ln len same ⟨w,_,r⟩ => ?_⟩
  have L2 : 2 ≤ L := by
    by_contra! l
    have : K*L ≤ K*1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have e : (M+1)*n = M*n+n := by ring
  refine far n (by omega) hd J hJ (X+1) (X+L) (Y+1) T A (A+w) B (good_start (by omega) same)
    (by omega) (by omega) (by omega) ?_ r
  calc n ≤ K*L := len
    _ ≤ K*(2*(X+L-(X+1))) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Seven sites at a level that goes to infinity cover the occurrence after x. -/
lemma Repeats.cover (U : Unbounded) (h : Repeats M D ε n J ℓ x y) : ∃ t p : ℕ → ℕ,
    (∀ᶠ j in atTop, P^[t j] (p j-3) ≤ x j ∧ x j+ℓ j ≤ P^[t j] (p j+4)) ∧
    Tendsto (fun j => J j-t j) atTop atTop := by
  obtain ⟨K,hK⟩ := h.factor
  have one (j : ℕ) : ∃ t p, 1 ≤ ℓ j → (P^[t] (p-3) ≤ x j ∧ x j+ℓ j ≤ P^[t] (p+4)) ∧
      ((x j < y j ∧ ∃ q, Ends (x j) (y j) (ℓ j) t p q) ∨
        (y j < x j ∧ ∃ q, Ends (y j) (x j) (ℓ j) t q p)) := by
    by_cases l : 1 ≤ ℓ j
    · rcases Nat.lt_or_gt_of_ne (h.other j) with g | g
      · obtain ⟨t,p,q,e⟩ := ends_ex l (h.same j).symm
        have s := e.seeds g l (h.same j).symm
        exact ⟨t,q,fun _ => ⟨⟨s.left',s.right'⟩,Or.inr ⟨g,p,e⟩⟩⟩
      · obtain ⟨t,p,q,e⟩ := ends_ex l (h.same j)
        have s := e.seeds g l (h.same j)
        exact ⟨t,p,fun _ => ⟨⟨s.left,s.right⟩,Or.inl ⟨g,q,e⟩⟩⟩
    · exact ⟨0,0,fun g => absurd g l⟩
  choose t p f using one
  have long : ∀ᶠ j in atTop, 1 ≤ ℓ j := by
    filter_upwards [tendsto_atTop.mp h.grow 1] with j hj
    by_contra! l
    have := hK j
    rw [show ℓ j = 0 by omega,Nat.mul_zero] at this
    omega
  refine ⟨t,p,long.mono fun j hj => (f j hj).1,tendsto_atTop.mpr fun C => ?_⟩
  obtain ⟨N,far⟩ := ends_far U M D K C
  filter_upwards [long,tendsto_atTop.mp h.grow N] with j l hN
  have run : t j+C ≤ J j := by
    rcases (f j l).2 with ⟨g,q,e⟩ | ⟨g,q,e⟩
    · exact far _ hN (h.inc j) _ (h.level j) _ _ _ _ _ _ g (h.start j) (h.short j) (hK j)
        (h.same j) e
    · exact far _ hN (h.inc j) _ (h.level j) _ _ _ _ _ _ g (g.le.trans (h.start j)) (h.short j)
        (hK j) (h.same j).symm e
  omega

/-! ### Limiting shares of all of K -/

/-- The limiting shares: `c i v` is the limit of P^[J-i] v / n, so the cell of the site v+1 of
level i has the limiting length c i (v+1) - c i v. -/
abbrev Profile (n J : ℕ → ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  Frame n J (fun _ => 0) (fun _ => 0) (fun _ => P) c

lemma rel_zero (x : ℕ → ℕ) (j : ℕ) : rel n J (fun _ => 0) (fun _ => 0) x j = (x j:ℝ)/n j := by
  unfold rel
  rw [iter_zero,Nat.cast_zero,sub_zero]

lemma place_zero (i v j : ℕ) : place J (fun _ => 0) (fun _ => 0) i v j = P^[J j-i] v := by
  unfold place
  rw [iter_zero,Nat.zero_add,Nat.sub_zero]

/-- Three bounded sequences of positions have limits along a common profile. -/
lemma extract_three (hn : Tendsto n atTop atTop) (hJ : ∀ j, Least (n j) (J j))
    (a : Fin 3 → ℕ → ℕ) (Q : ℕ) (ha : ∀ i j, a i j ≤ Q*n j) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ c, Profile (n ∘ φ) (J ∘ φ) c ∧ ∃ v : Fin 3 → ℝ,
      ∀ i, Tendsto (fun j => (a i (φ j):ℝ)/n (φ j)) atTop (𝓝 (v i)) := by
  have deep : Tendsto (fun j => J j-0) atTop atTop := by
    refine tendsto_atTop.mpr fun C => ?_
    filter_upwards [tendsto_atTop.mp hn (Kol.u C+1)] with j hj
    by_contra! l
    have := row_mono (show J j ≤ C by omega)
    have := (hJ j).1
    omega
  obtain ⟨φ,hφ,R,c,f⟩ := exists_frame (H := 0) (s := fun _ => 0) (e := fun _ => 0) hn hJ
    (fun _ => Nat.zero_le _) deep (fun _ => Nat.zero_le _)
  have hR : R = fun _ => P := by
    funext i v
    obtain ⟨j,hj⟩ := (f.tree i v).exists
    simp only [Function.comp_apply,iter_zero,Nat.zero_add] at hj
    exact hj.symm
  subst hR
  obtain ⟨ψ,hψ,v,hv⟩ := extract_real (fun j i => (a i (φ j):ℝ)/n (φ j)) (fun _ => Q) fun i =>
    Eventually.of_forall fun j => by
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
      exact_mod_cast ha i (φ j)
  exact ⟨φ ∘ ψ,hφ.comp hψ,c,f.comp hψ,v,hv⟩

/-- The occurrence of length ℓ after x is carried by the paths ω and ω', with limiting ends α and
α+β in units of n. -/
structure Concentrated (M : ℕ) (n J ℓ x : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α β : ℝ) (ω ω' : ℕ → ℕ) :
    Prop where
  /-- The limiting intersection weights are the limits of the actual ones. -/
  weight : ∀ i v, Tendsto (fun j => ((Finset.Ioc (P^[J j-i] v) (P^[J j-i] (v+1)) ∩
    Finset.Ioc (x j) (x j+ℓ j)).card:ℝ)/n j) atTop (𝓝 (inter c α (α+β) i v))
  /-- They are carried by at most two paths, one of them of mass at least β/2. -/
  carried : Carried (fun _ => P) c α (α+β) ω ω'
  /-- The paths stay in the first sites of the levels. -/
  inside : ∀ i, ω i < Kol.u (i+6*(M+1)) ∧ ω' i < Kol.u (i+6*(M+1))
  /-- No site of the paths has a marked copy at another cut at every finite precision. -/
  marked : ∀ i, (∃ r, ∀ b, b ≠ ω i → ¬ At r (ω i) (ω i+1) b) ∧
    ∃ r, ∀ b, b ≠ ω' i → ¬ At r (ω' i) (ω' i+1) b

/-- **A site of positive mass has no marked copy at a different cut**, at some finite precision. -/
theorem no_copy (U : Unbounded) (hd : ∀ j, F (n j+1) ≤ F (n j)+D) (f : Profile n J c) {i v : ℕ}
    (h : 0 < share c i v) : ∃ r, ∀ b, b ≠ v → ¬ At r v (v+1) b := by
  by_contra! bad
  obtain ⟨Q,hQ⟩ := exists_nat_gt (c i v)
  obtain ⟨K,hK⟩ := exists_nat_gt (1/share c i v)
  obtain ⟨R,N,far⟩ := long_single U Q D K
  have K0 : (0:ℝ) < K := (one_div_pos.mpr h).trans hK
  have small : 1/(K:ℝ) < share c i v := (one_div_lt h K0).mp hK
  have a := (f.lim i v).eventually_lt_const hQ
  have b := (f.share_lim i v).eventually_const_lt small
  obtain ⟨j,a,b,g,n1⟩ := (a.and (b.and ((tendsto_atTop.mp f.len N).and
    (tendsto_atTop.mp f.len 1)))).exists
  have np : (0:ℝ) < n j := by exact_mod_cast n1
  rw [rel_zero,place_zero,div_lt_iff₀ np] at a
  rw [place_zero,place_zero,lt_div_iff₀ np,one_div,inv_mul_lt_iff₀ K0] at b
  obtain ⟨b',ne,q⟩ := bad (R+(J j-i))
  refine far (n j) g (hd j) (P^[J j-i] v) (P^[J j-i] (v+1)) (iter_mono _ (by omega))
    (by exact_mod_cast a.le) ?_ (P^[J j-i] b') (fun e => ne (iter_inj _ e))
    (at_iter (by omega) (J j-i) R q)
  have m := iter_mono (J j-i) (Nat.le_succ v)
  have : (n j:ℝ) ≤ ((K*(P^[J j-i] (v+1)-P^[J j-i] v):ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_sub m]
    exact b.le
  exact_mod_cast this

/-- **A fixed interval with later supply has vanishing padded length** at level J. -/
theorem padded_vanish (U : Unbounded) (hd : ∀ j, F (n j+1) ≤ F (n j)+D)
    (hn : Tendsto n atTop atTop) (hJ : ∀ j, Least (n j) (J j)) {a b : ℕ} (ha : 3 ≤ a) (ab : a ≤ b)
    (s : Supply a b) (i : ℕ) : Tendsto (fun j =>
      ((right^[J j-i] b:ℝ)-left^[J j-i] a)/n j) atTop (𝓝 0) := by
  have order (t : ℕ) : left^[t] a ≤ right^[t] b :=
    (left_le_iter a t).trans ((iter_mono t ab).trans (right_ge_iter b t))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨K,hK⟩ := exists_nat_gt (1/δ)
  have K0 : (0:ℝ) < K := (one_div_pos.mpr hδ).trans hK
  obtain ⟨R,N,far⟩ := long_hit U (2^(a+1)) D K
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp ((tendsto_atTop.mp hn N).and (tendsto_atTop.mp hn 1))
  refine ⟨j₀,fun j l => ?_⟩
  obtain ⟨g,n1⟩ := hj j l
  have np : (0:ℝ) < n j := by exact_mod_cast n1
  have o : (left^[J j-i] a:ℝ) ≤ right^[J j-i] b := by exact_mod_cast order (J j-i)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (sub_nonneg.mpr o) np.le),div_lt_iff₀ np]
  by_contra! big
  refine far (n j) g (hd j) (left^[J j-i] a) (right^[J j-i] b) (by have := grows ha (J j-i); omega) (order _) ?_ ?_ R le_rfl
    ((full_test ha ab (J j-i) R).mpr ((hit_supply ab).mpr s _))
  · have e : a ≤ Kol.u a := by have := u_ge a; omega
    refine ((left_le_iter a _).trans (iter_mono _ e)).trans ?_
    rw [row_iter]
    exact (row_mono (by omega)).trans ((hJ j).up n1 a)
  · have k1 : 1 ≤ K*δ := (div_le_iff₀ hδ).mp hK.le
    have : (n j:ℝ) ≤ ((K*(right^[J j-i] b-left^[J j-i] a):ℕ):ℝ) := by
      rw [Nat.cast_mul,Nat.cast_sub (order _)]
      calc (n j:ℝ) = 1*n j := (one_mul _).symm
        _ ≤ K*δ*n j := mul_le_mul_of_nonneg_right k1 np.le
        _ = K*(δ*n j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left big K0.le
    exact_mod_cast this

/-- Concentration along a sequence for which all limits exist. -/
theorem concentrated (U : Unbounded) (h : Repeats M D ε n J ℓ x y) (f : Profile n J c)
    (hx : Tendsto (fun j => (x j:ℝ)/n j) atTop (𝓝 α))
    (hl : Tendsto (fun j => (ℓ j:ℝ)/n j) atTop (𝓝 β)) :
    ∃ ω ω', Concentrated M n J ℓ x c α β ω ω' := by
  have pos : ∀ᶠ j in atTop, (0:ℝ) < n j :=
    (tendsto_atTop.mp h.grow 1).mono fun j hj => by exact_mod_cast hj
  have bβ : ε ≤ β := ge_of_tendsto hl (pos.mono fun j hj => (le_div_iff₀ hj).mpr (h.long j))
  have a0 : 0 ≤ α := ge_of_tendsto' hx fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hx' : Tendsto (rel n J (fun _ => 0) (fun _ => 0) x) atTop (𝓝 α) :=
    hx.congr fun j => (rel_zero x j).symm
  have hz : Tendsto (rel n J (fun _ => 0) (fun _ => 0) (fun j => x j+ℓ j)) atTop (𝓝 (α+β)) :=
    (hx.add hl).congr fun j => by rw [rel_zero,Nat.cast_add,add_div]
  obtain ⟨t,p,cov,far⟩ := h.cover U
  have top : ∀ᶠ j in atTop, x j+ℓ j ≤ Kol.u (J j+6*(M+1)) := by
    filter_upwards [tendsto_atTop.mp h.grow 3] with j hj
    have a := (h.level j).far hj (M+1)
    have b := h.start j
    have c := h.short j
    have e : (M+1)*n j = M*n j+n j := by ring
    omega
  have big : α+β ≤ c 0 (Kol.u (6*(M+1))) := by
    refine le_of_tendsto_of_tendsto hz (f.lim 0 _) (top.mono fun j hj => rel_mono ?_)
    rw [place_zero,Nat.sub_zero,row_iter,Nat.add_comm (6*(M+1))]
    exact hj
  have ag : α < α+β := lt_add_of_pos_right _ (h.pos.trans_le bβ)
  obtain ⟨ω,ω',C⟩ := two_paths f.sys a0 ag ⟨_,big⟩
    (f.thin U cov (by simpa using far) hx' hz)
  have meets (i v : ℕ) (q : 0 < inter c α (α+β) i v) :
      v < Kol.u (i+6*(M+1)) ∧ ∃ r, ∀ b, b ≠ v → ¬ At r v (v+1) b := by
    obtain ⟨q1,q2,-,-⟩ := inter_pos.mp q
    refine ⟨?_,no_copy U h.inc f (i := i) (sub_pos.mpr q1)⟩
    obtain ⟨j,a,b,d⟩ := (((f.lim i v).eventually_lt hz q2).and
      (top.and (tendsto_atTop.mp f.deep i))).exists
    have a := rel_lt a
    rw [place_zero] at a
    have a := a.trans_le b
    rw [show J j+6*(M+1) = i+6*(M+1)+(J j-i) by omega,← row_iter] at a
    exact (iter_mono _).reflect_lt a
  refine ⟨ω,ω',fun i v => ?_,C,fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩⟩
  · have := f.inter_lim hx' hz i v
    simpa only [place_zero] using this
  · exact (meets i _ ((C.only i _).mpr (Or.inl rfl))).1
  · exact (meets i _ ((C.only i _).mpr (Or.inr rfl))).1
  · exact (meets i _ ((C.only i _).mpr (Or.inl rfl))).2
  · exact (meets i _ ((C.only i _).mpr (Or.inr rfl))).2

lemma Repeats.ratio (h : Repeats M D ε n J ℓ x y)
    (hl : Tendsto (fun j => (ℓ j:ℝ)/n j) atTop (𝓝 β)) : ε ≤ β ∧ β ≤ 1 := by
  have pos : ∀ᶠ j in atTop, (0:ℝ) < n j :=
    (tendsto_atTop.mp h.grow 1).mono fun j hj => by exact_mod_cast hj
  exact ⟨ge_of_tendsto hl (pos.mono fun j hj => (le_div_iff₀ hj).mpr (h.long j)),
    le_of_tendsto hl (pos.mono fun j hj => (div_le_one hj).mpr (by exact_mod_cast h.short j))⟩

/-- **An early occurrence of a repeated word is carried by at most two paths**, along a
subsequence, and one of them has mass at least half the length, in units of n. -/
theorem one_occurrence (U : Unbounded) (h : Repeats M D ε n J ℓ x y) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ c α β ω ω', Profile (n ∘ φ) (J ∘ φ) c ∧ ε ≤ β ∧ β ≤ 1 ∧
      Tendsto (fun j => (x (φ j):ℝ)/n (φ j)) atTop (𝓝 α) ∧
      Tendsto (fun j => (ℓ (φ j):ℝ)/n (φ j)) atTop (𝓝 β) ∧
      Concentrated M (n ∘ φ) (J ∘ φ) (ℓ ∘ φ) (x ∘ φ) c α β ω ω' ∧
      (β/2 ≤ mass c ω ∨ β/2 ≤ mass c ω') := by
  obtain ⟨φ,hφ,c,f,v,hv⟩ := extract_three h.grow h.level ![x,ℓ,ℓ] (M+1) (by
    intro i j
    have e : (M+1)*n j = M*n j+n j := by ring
    have a := h.start j
    have b := h.short j
    fin_cases i
    · change x j ≤ _; omega
    · change ℓ j ≤ _; omega
    · change ℓ j ≤ _; omega)
  obtain ⟨ω,ω',C⟩ := concentrated U (h.comp hφ) f (hv 0) (hv 1)
  obtain ⟨b1,b2⟩ := (h.comp hφ).ratio (hv 1)
  refine ⟨φ,hφ,c,v 0,v 1,ω,ω',f,b1,b2,hv 0,hv 1,C,?_⟩
  simpa only [add_sub_cancel_left] using C.carried.half

/-- **If both occurrences are early, one subsequence serves both.** -/
theorem both_occurrences (U : Unbounded) (h : Repeats M D ε n J ℓ x y) (hy : ∀ j, y j ≤ M*n j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c α α' β ω ω' θ θ', Profile (n ∘ φ) (J ∘ φ) c ∧
      ε ≤ β ∧ β ≤ 1 ∧
      Tendsto (fun j => (x (φ j):ℝ)/n (φ j)) atTop (𝓝 α) ∧
      Tendsto (fun j => (y (φ j):ℝ)/n (φ j)) atTop (𝓝 α') ∧
      Tendsto (fun j => (ℓ (φ j):ℝ)/n (φ j)) atTop (𝓝 β) ∧
      Concentrated M (n ∘ φ) (J ∘ φ) (ℓ ∘ φ) (x ∘ φ) c α β ω ω' ∧
      Concentrated M (n ∘ φ) (J ∘ φ) (ℓ ∘ φ) (y ∘ φ) c α' β θ θ' := by
  obtain ⟨φ,hφ,c,f,v,hv⟩ := extract_three h.grow h.level ![x,y,ℓ] (M+1) (by
    intro i j
    have e : (M+1)*n j = M*n j+n j := by ring
    have a := h.start j
    have b := h.short j
    have d := hy j
    fin_cases i
    · change x j ≤ _; omega
    · change y j ≤ _; omega
    · change ℓ j ≤ _; omega)
  obtain ⟨ω,ω',C⟩ := concentrated U (h.comp hφ) f (hv 0) (hv 2)
  obtain ⟨θ,θ',C'⟩ := concentrated U ((h.symm hy).comp hφ) f (hv 1) (hv 2)
  obtain ⟨b1,b2⟩ := (h.comp hφ).ratio (hv 2)
  exact ⟨φ,hφ,c,v 0,v 1,v 2,ω,ω',θ,θ',f,b1,b2,hv 0,hv 1,hv 2,C,C'⟩

#print axioms Kol.Early.no_copy
#print axioms Kol.Early.padded_vanish
#print axioms Kol.Early.one_occurrence
#print axioms Kol.Early.both_occurrences
end Kol.Early
