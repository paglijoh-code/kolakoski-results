import EarlyHull

/-! early-atoms, second claim: if both occurrences are early, their seeds stay at a fixed even
distance, with a limiting marked word whose column is fixed, or they separate, and after moving
to a later level the two occurrences are carried by distinct paths. -/
namespace Kol.Early
open Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Desc Filter Topology
open Kol.Hist (Col)
variable {n J ℓ x y t p q s e : ℕ → ℕ} {M D : ℕ} {ε α α' β γ γ' : ℝ} {c c' : ℕ → ℕ → ℝ}
  {R : ℕ → ℕ → ℕ} {ω ω' θ θ' : ℕ → ℕ} {m w g v : ℕ}

/-! ### Two early occurrences with all their limits -/

/-- Two early occurrences, x before y, whose positions have limits along the profile c. Their
common reduction ends at the cuts p and q of level J - t. -/
structure Both (M D : ℕ) (ε : ℝ) (n J ℓ x y t p q : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α α' β : ℝ) :
    Prop where
  base : Repeats M D ε n J ℓ x y
  order : ∀ j, x j < y j
  early : ∀ j, y j ≤ M*n j
  size : ∀ j, 3 ≤ n j
  profile : Profile n J c
  limX : Tendsto (fun j => (x j:ℝ)/n j) atTop (𝓝 α)
  limY : Tendsto (fun j => (y j:ℝ)/n j) atTop (𝓝 α')
  limL : Tendsto (fun j => (ℓ j:ℝ)/n j) atTop (𝓝 β)
  ends : ∀ j, Ends (x j) (y j) (ℓ j) (t j) (p j) (q j)
  low : ∀ j, t j ≤ J j
  /-- The seeds and both their distances, up to the roots and down to level J, are unbounded. -/
  deep : Tendsto (fun j => J j-t j) atTop atTop
  depth : Tendsto t atTop atTop
  seed : Tendsto p atTop atTop

lemma Both.comp (h : Both M D ε n J ℓ x y t p q c α α' β) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Both M D ε (n ∘ φ) (J ∘ φ) (ℓ ∘ φ) (x ∘ φ) (y ∘ φ) (t ∘ φ) (p ∘ φ) (q ∘ φ) c α α' β :=
  ⟨h.base.comp hφ,fun _ => h.order _,fun _ => h.early _,fun _ => h.size _,h.profile.comp hφ,
    h.limX.comp hφ.tendsto_atTop,h.limY.comp hφ.tendsto_atTop,h.limL.comp hφ.tendsto_atTop,
    fun _ => h.ends _,fun _ => h.low _,h.deep.comp hφ.tendsto_atTop,
    h.depth.comp hφ.tendsto_atTop,h.seed.comp hφ.tendsto_atTop⟩

lemma Repeats.one_le (h : Repeats M D ε n J ℓ x y) {j : ℕ} (hn : 1 ≤ n j) : 1 ≤ ℓ j := by
  have a : (0:ℝ) < ε*n j := mul_pos h.pos (by exact_mod_cast hn)
  exact_mod_cast a.trans_le (h.long j)

lemma Both.seeds (h : Both M D ε n J ℓ x y t p q c α α' β) (j : ℕ) :
    Seeds (x j) (y j) (ℓ j) (t j) (p j) (q j) :=
  (h.ends j).seeds (h.order j) (h.base.one_le (by have := h.size j; omega)) (h.base.same j)

theorem exists_both (U : Unbounded) (h : Repeats M D ε n J ℓ x y) (xy : ∀ j, x j < y j)
    (hy : ∀ j, y j ≤ M*n j) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t p q c α α' β,
      Both M D ε (n ∘ φ) (J ∘ φ) (ℓ ∘ φ) (x ∘ φ) (y ∘ φ) t p q c α α' β := by
  obtain ⟨K,hK⟩ := h.factor
  obtain ⟨N,far⟩ := ends_far U M D K 0
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp (tendsto_atTop.mp h.grow (N+3))
  obtain ⟨φ₀,h₀,c,f,v,hv⟩ := extract_three h.grow h.level ![x,y,ℓ] (M+1) (by
    intro i j
    have e : (M+1)*n j = M*n j+n j := by ring
    have a := h.start j
    have b := h.short j
    have d := hy j
    fin_cases i
    · change x j ≤ _; omega
    · change y j ≤ _; omega
    · change ℓ j ≤ _; omega)
  let φ : ℕ → ℕ := φ₀ ∘ (·+j₀)
  have shift : StrictMono (·+j₀) := fun a b l => Nat.add_lt_add_right l j₀
  have hφ : StrictMono φ := h₀.comp shift
  have big (j) : N+3 ≤ n (φ j) := hj _ ((Nat.le_add_left _ _).trans (h₀.le_apply))
  have one (j) : 1 ≤ ℓ (φ j) := h.one_le (by have := big j; omega)
  choose t p q en using fun j => ends_ex (one j) (h.same (φ j))
  have sd (j) := (en j).seeds (xy (φ j)) (one j) (h.same (φ j))
  have grow := h.grow.comp hφ.tendsto_atTop
  have deep : Tendsto (fun j => J (φ j)-t j) atTop atTop := by
    refine tendsto_atTop.mpr fun C => ?_
    obtain ⟨N',far'⟩ := ends_far U M D K C
    filter_upwards [tendsto_atTop.mp grow N'] with j hj
    have := far' _ hj (h.inc _) _ (h.level _) _ _ _ _ _ _ (xy _) (h.start _) (h.short _) (hK _)
      (h.same _) (en j)
    omega
  refine ⟨φ,hφ,t,p,q,c,v 0,v 1,v 2,h.comp hφ,fun _ => xy _,fun _ => hy _,
    fun j => by have := big j; change 3 ≤ n (φ j); omega,f.comp shift,
    (hv 0).comp shift.tendsto_atTop,(hv 1).comp shift.tendsto_atTop,
    (hv 2).comp shift.tendsto_atTop,en,fun j => ?_,deep,?_,?_⟩
  · exact far _ (by have := big j; omega) (h.inc _) _ (h.level _) _ _ _ _ _ _ (xy _) (h.start _)
      (h.short _) (hK _) (h.same _) (en j)
  · refine tendsto_atTop.mpr fun C => ?_
    filter_upwards [tendsto_atTop.mp grow (K*(2^C*7)+1)] with j hj
    by_contra! l
    have a := (sd j).left
    have b := (sd j).right.trans ((iter_mono (t j) (show p j+4 ≤ p j-3+7 by omega)).trans
      (iter_diff (t j) (p j-3) 7))
    have d : 2^t j*7 ≤ 2^C*7 := Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by omega) l.le)
    have g : K*ℓ (φ j) ≤ K*(2^C*7) := Nat.mul_le_mul_left _ (by omega)
    have := hK (φ j)
    change _ ≤ n (φ j) at hj
    omega
  · refine tendsto_atTop.mpr fun B => ?_
    filter_upwards [tendsto_atTop.mp deep (6*(2*K+1)+(B+4))] with j hj
    by_contra! l
    have a := low_row (h.level (φ j)) (by have := big j; omega) (2*K+1) (B+4) (by omega)
    have b : ℓ (φ j) ≤ Kol.u (J (φ j)-(6*(2*K+1)+(B+4))+(B+4)) := by
      have r := (sd j).right.trans (iter_mono (t j)
        (show p j+4 ≤ Kol.u (B+4) by have := u_ge (B+4); omega))
      rw [row_iter] at r
      have := row_mono (show B+4+t j ≤ J (φ j)-(6*(2*K+1)+(B+4))+(B+4) by omega)
      omega
    have d := Nat.mul_le_mul_left K b
    have e := hK (φ j)
    have two := u_ge (J (φ j)-(6*(2*K+1)+(B+4))+(B+4))
    set W := Kol.u (J (φ j)-(6*(2*K+1)+(B+4))+(B+4))
    have r : (2*K+1)*W = 2*(K*W)+W := by ring
    omega

/-! ### Seeds at a bounded distance -/

/-- The first r entries of an infinite column. -/
def bits (r : ℕ) (a : ℕ → Bool) : List Bool := (List.range r).map a

lemma phs_bits (r x : ℕ) : phs r x = bits r (Col x) := rfl

/-- The action of a word on infinite columns. Entry r depends on the first r+1 entries only. -/
def move (v : List Bool) (a : ℕ → Bool) : ℕ → Bool := fun r => (Bf v (bits (r+1) a)).getD r false

/-- A two-sided limit of K with the parity columns of its cuts: `row i` is the letter after the
cut i, and `col i` is the column of the cut i. The columns of the cuts 0 and m agree. -/
structure Marked (m : ℕ) (row : ℤ → Bool) (col : ℤ → ℕ → Bool) : Prop where
  pos : 0 < m
  even : Even m
  /-- Every finite window, with any number of bits of its columns, occurs arbitrarily far out. -/
  recur : ∀ L N A : ℕ, ∃ a ≥ A, L ≤ a ∧ ∀ i : ℤ, |i| ≤ L →
    k ((a:ℤ)+i).toNat = row i ∧ ∀ r < N, Col ((a:ℤ)+i).toNat r = col i r
  same : col m = col 0

/-- The columns move through the letters as those of K do. -/
lemma Marked.rule {row : ℤ → Bool} {col : ℤ → ℕ → Bool} (h : Marked m row col) (i : ℤ) (r : ℕ) :
    Bf [row i] (bits r (col i)) = bits r (col (i+1)) := by
  obtain ⟨a,-,la,f⟩ := h.recur (i.natAbs+1) r 0
  obtain ⟨f1,f2⟩ := f i (abs_le.mpr ⟨by omega,by omega⟩)
  have f3 := (f (i+1) (abs_le.mpr ⟨by omega,by omega⟩)).2
  have e : ((a:ℤ)+(i+1)).toNat = ((a:ℤ)+i).toNat+1 := by omega
  rw [e] at f3
  have b1 : bits r (col i) = phs r ((a:ℤ)+i).toNat :=
    List.map_congr_left fun x hx => (f2 x (List.mem_range.mp hx)).symm
  have b2 : bits r (col (i+1)) = phs r (((a:ℤ)+i).toNat+1) :=
    List.map_congr_left fun x hx => (f3 x (List.mem_range.mp hx)).symm
  rw [b1,b2,← f1]
  exact B_phs r _

lemma seg_map (a m : ℕ) : seg a (a+m) = (List.range m).map fun i => k (a+i) := by
  induction m with
  | zero => simp [seg_self]
  | succ m ih =>
    rw [List.range_succ,List.map_append,← ih,← Nat.add_assoc,seg_snoc (Nat.le_add_right a m)]
    rfl

/-- **The fixed column.** An actual factor of length m of K fixes the column at the cut 0. -/
theorem Marked.fixed {row : ℤ → Bool} {col : ℤ → ℕ → Bool} (h : Marked m row col) :
    ∃ v : List Bool, v.length = m ∧ (∃ a, seg a (a+m) = v) ∧
      (∀ r, Bf v (bits r (col 0)) = bits r (col 0)) ∧ move v (col 0) = col 0 := by
  obtain ⟨v,hv⟩ : ∃ v, v = (List.range m).map fun i : ℕ => row (i:ℤ) := ⟨_,rfl⟩
  have key (r : ℕ) : ∃ a, seg a (a+m) = v ∧ Bf v (bits r (col 0)) = bits r (col 0) := by
    obtain ⟨a,-,-,f⟩ := h.recur m r 0
    have s : seg a (a+m) = v := by
      rw [seg_map,hv]
      refine List.map_congr_left fun i hi => ?_
      have := (f i (by have := List.mem_range.mp hi; rw [Nat.abs_cast]; exact_mod_cast this.le)).1
      rwa [show ((a:ℤ)+(i:ℤ)).toNat = a+i by omega] at this
    have b1 : bits r (col 0) = phs r a := List.map_congr_left fun x hx => by
      have := (f 0 (by simp)).2 x (List.mem_range.mp hx)
      rw [show ((a:ℤ)+0).toNat = a by omega] at this
      exact this.symm
    have b2 : bits r (col 0) = phs r (a+m) := List.map_congr_left fun x hx => by
      have := (f m (by rw [Nat.abs_cast])).2 x (List.mem_range.mp hx)
      rw [show ((a:ℤ)+(m:ℤ)).toNat = a+m by omega,h.same] at this
      exact this.symm
    exact ⟨a,s,by rw [b1,← s,Bf_seg r (Nat.le_add_right a m),← b2,b1]⟩
  obtain ⟨a,s,-⟩ := key 0
  refine ⟨v,by simp [hv],⟨a,s⟩,fun r => (key r).choose_spec.2,?_⟩
  funext r
  unfold move
  rw [(key (r+1)).choose_spec.2]
  simp [bits]

/-- Seeds at a constant distance m give a limiting marked word. -/
theorem marked_limit (hp : Tendsto p atTop atTop) (ht : Tendsto t atTop atTop) (m0 : 0 < m)
    (gap : ∀ j, q j = p j+m) (same : ∀ j, phs (t j) (q j) = phs (t j) (p j)) :
    ∃ row col, Marked m row col := by
  obtain ⟨φ,hφ,l,hl⟩ := extract_bool fun j (i : ℤ × Option ℕ) =>
    match i.2 with
    | none => k ((p j:ℤ)+i.1).toNat
    | some r => Col ((p j:ℤ)+i.1).toNat r
  have hp := hp.comp hφ.tendsto_atTop
  have ht := ht.comp hφ.tendsto_atTop
  have eq (j r) (g : r < t j) : Col (p j+m) r = Col (p j) r := by
    have := (Kol.Hist.phs_iff _).mp (same j) r g
    rwa [gap] at this
  refine ⟨fun i => l (i,none),fun i r => l (i,some r),m0,?_,?_,?_⟩
  · obtain ⟨j,hj⟩ := (tendsto_atTop.mp ht 1).exists
    have := eq (φ j) 0 hj
    rw [Kol.Hist.col_zero,Kol.Hist.col_zero,Nat.bodd_add] at this
    rw [Nat.even_iff,Nat.mod_two_of_bodd]
    revert this
    cases (p (φ j)).bodd <;> cases m.bodd <;> decide
  · intro L N A
    have win : ∀ᶠ j in atTop, ∀ i ∈ Finset.Icc (-(L:ℤ)) L,
        k ((p (φ j):ℤ)+i).toNat = l (i,none) ∧
        ∀ r ∈ Finset.range N, Col ((p (φ j):ℤ)+i).toNat r = l (i,some r) :=
      (Filter.eventually_all_finset _).mpr fun i _ => (hl (i,none)).and
        ((Filter.eventually_all_finset _).mpr fun r _ => hl (i,some r))
    obtain ⟨j,a,b⟩ := (win.and (tendsto_atTop.mp hp (A+L))).exists
    have b : A+L ≤ p (φ j) := b
    refine ⟨p (φ j),by omega,by omega,fun i hi => ?_⟩
    obtain ⟨a1,a2⟩ := a i (Finset.mem_Icc.mpr (abs_le.mp hi))
    exact ⟨a1,fun r hr => a2 r (Finset.mem_range.mpr hr)⟩
  · funext r
    obtain ⟨j,a,b,d⟩ := ((hl ((m:ℤ),some r)).and ((hl (0,some r)).and
      (tendsto_atTop.mp ht (r+1)))).exists
    have a : Col ((p (φ j):ℤ)+(m:ℤ)).toNat r = _ := a
    have b : Col ((p (φ j):ℤ)+0).toNat r = _ := b
    rw [show ((p (φ j):ℤ)+(m:ℤ)).toNat = p (φ j)+m by omega] at a
    rw [show ((p (φ j):ℤ)+0).toNat = p (φ j) by omega] at b
    rw [← a,← b]
    exact eq (φ j) r d

/-! ### Seeds at a growing distance -/

lemma inter_two {i z : ℕ} (hc : c i z ≤ c i (z+1)) (hg : γ ≤ α') :
    inter c α γ i z+inter c α' γ' i z ≤ share c i z := by
  have e : share c i z = c i (z+1)-c i z := rfl
  rw [e]
  unfold inter
  have a1 := min_le_left (c i (z+1)) γ
  have a2 := min_le_right (c i (z+1)) γ
  have a3 := min_le_left (c i (z+1)) γ'
  have b1 := le_max_left (c i z) α
  have b2 := le_max_left (c i z) α'
  have b3 := le_max_right (c i z) α'
  rcases max_cases 0 (min (c i (z+1)) γ-max (c i z) α) with ⟨p,-⟩ | ⟨p,-⟩
  · rcases max_cases 0 (min (c i (z+1)) γ'-max (c i z) α') with ⟨q,-⟩ | ⟨q,-⟩
    · rw [p,q]; linarith
    · rw [p,q]; linarith
  · rcases max_cases 0 (min (c i (z+1)) γ'-max (c i z) α') with ⟨q,-⟩ | ⟨q,-⟩
    · rw [p,q]; linarith
    · rw [p,q]; linarith

/-- Disjoint intervals share the mass of an atom. -/
lemma interMass_two (S : Sys R c) (hg : γ ≤ α') (ω : ℕ → ℕ) :
    interMass c α γ ω+interMass c α' γ' ω ≤ mass c ω := by
  have b (a g : ℝ) (i : ℕ) : interMass c a g ω ≤ inter c a g i (ω i) :=
    ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩; exact inter_nonneg _ _⟩ i
  exact le_ciInf fun i => (add_le_add (b α γ i) (b α' γ' i)).trans
    (inter_two (S.mono i (Nat.le_succ _)) hg)

/-- **The separated alternative.** The lists (e,e+w] and (e+g,e+g+v] of level s have at most seven
sites each, are disjoint, and contain the ancestors of the first and of the second occurrence.
They are the roots of the limiting shares c'. -/
structure Apart (M : ℕ) (n J ℓ x y t s e : ℕ → ℕ) (w g v : ℕ) (R : ℕ → ℕ → ℕ)
    (c c' : ℕ → ℕ → ℝ) (α α' β a a' : ℝ) (ω ω' θ θ' : ℕ → ℕ) : Prop where
  le : ∀ j, s j ≤ J j-t j
  far : Tendsto (fun j => J j-t j-s j) atTop atTop
  frame : Frame n J s e R c'
  first : ∀ j, P^[J j-s j] (e j) ≤ x j ∧ x j+ℓ j ≤ P^[J j-s j] (e j+w)
  second : ∀ j, P^[J j-s j] (e j+g) ≤ y j ∧ y j+ℓ j ≤ P^[J j-s j] (e j+g+v)
  seven : w ≤ 7 ∧ v ≤ 7
  apart : w ≤ g
  span : ∀ j, 1 ≤ s j → g+v ≤ 14
  root : ∀ j, s j = 0 → e j+g+v ≤ Kol.u (6*(M+1)+4)
  limX : Tendsto (rel n J s e x) atTop (𝓝 a)
  limY : Tendsto (rel n J s e y) atTop (𝓝 a')
  carriedX : Carried R c' a (a+β) ω ω'
  carriedY : Carried R c' a' (a'+β) θ θ'
  /-- The paths of an occurrence start in its own list. -/
  rootX : ω 0 < w ∧ ω' 0 < w
  rootY : (g ≤ θ 0 ∧ θ 0 < g+v) ∧ (g ≤ θ' 0 ∧ θ' 0 < g+v)
  /-- Two distinct atoms, one for each occurrence. -/
  atoms : ∃ π π', (π = ω ∨ π = ω') ∧ (π' = θ ∨ π' = θ') ∧ π ≠ π' ∧
    β/2 ≤ mass c' π ∧ β/2 ≤ mass c' π'
  /-- The two words are disjoint. -/
  words : ∀ j, x j+ℓ j ≤ y j
  /-- If one original path meets both occurrences at every level, the level s goes to infinity. -/
  shared : ∀ π : ℕ → ℕ, (∀ i, 0 < inter c α (α+β) i (π i)) →
    (∀ i, 0 < inter c α' (α'+β) i (π i)) → Tendsto s atTop atTop
  /-- An original path that carries all of both occurrences has mass at least 2β. -/
  double : ∀ π : ℕ → ℕ, interMass c α (α+β) π = β → interMass c α' (α'+β) π = β → 2*β ≤ mass c π

/-- Data at the common level, before the limits. -/
lemma Both.level (h : Both M D ε n J ℓ x y t p q c α α' β) (gap : ∀ j, p j+7 ≤ q j) :
    ∃ s e w g v : ℕ → ℕ, ∀ j, s j ≤ J j-t j ∧
      (P^[J j-s j] (e j) ≤ x j ∧ x j+ℓ j ≤ P^[J j-s j] (e j+w j)) ∧
      (P^[J j-s j] (e j+g j) ≤ y j ∧ y j+ℓ j ≤ P^[J j-s j] (e j+g j+v j)) ∧
      w j ≤ 7 ∧ v j ≤ 7 ∧ w j ≤ g j ∧ (1 ≤ s j → g j+v j ≤ 14) ∧
      (s j = 0 → e j+g j+v j ≤ Kol.u (6*(M+1)+4)) ∧
      q j ≤ p j+2^(J j-t j-s j)*(g j+v j) := by
  have one (j : ℕ) : ∃ s e w g v : ℕ, s ≤ J j-t j ∧
      (P^[J j-s] e ≤ x j ∧ x j+ℓ j ≤ P^[J j-s] (e+w)) ∧
      (P^[J j-s] (e+g) ≤ y j ∧ y j+ℓ j ≤ P^[J j-s] (e+g+v)) ∧
      w ≤ 7 ∧ v ≤ 7 ∧ w ≤ g ∧ (1 ≤ s → g+v ≤ 14) ∧ (s = 0 → e+g+v ≤ Kol.u (6*(M+1)+4)) ∧
      q j ≤ p j+2^(J j-t j-s)*(g+v) := by
    have S := h.seeds j
    have low := h.low j
    have top : q j+4 ≤ P^[J j-t j] (Kol.u (6*(M+1)+4)) := by
      have a := (h.base.level j).far (h.size j) (M+1)
      have b := h.early j
      have d := h.base.short j
      have r : (M+1)*n j = M*n j+n j := by ring
      have i : P^[t j] (q j) ≤ P^[t j] (Kol.u (J j-t j+6*(M+1))) := by
        rw [row_iter,show J j-t j+6*(M+1)+t j = J j+6*(M+1) by omega]
        exact S.inner'.trans (by omega)
      have i : q j ≤ Kol.u (J j-t j+6*(M+1)) := by
        by_contra! l
        exact absurd (Kol.Weight.iter_lt (t j) l) (not_lt.mpr i)
      rw [row_iter,show 6*(M+1)+4+(J j-t j) = J j-t j+6*(M+1)+4 by omega]
      exact (Nat.add_le_add_right i 4).trans (row_add _ _)
    obtain ⟨d,dh,e,w,g,v,a1,a2,a3,a4,w7,v7,wg,sp,ro,far⟩ := common_level (gap j) top
    have split (z : ℕ) : P^[J j-(J j-t j-d)] z = P^[t j] (P^[d] z) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    refine ⟨J j-t j-d,e,w,g,v,Nat.sub_le _ _,?_,?_,w7,v7,wg,fun l => sp (by omega),
      fun l => ro (by omega),?_⟩
    · rw [split,split]
      exact ⟨(iter_mono _ a1).trans S.left,S.right.trans (iter_mono _ a2)⟩
    · rw [split,split]
      exact ⟨(iter_mono _ a3).trans S.left',S.right'.trans (iter_mono _ a4)⟩
    · rwa [show J j-t j-(J j-t j-d) = d by omega]
  choose s e w g v hh using one
  exact ⟨s,e,w,g,v,hh⟩

/-- The separated alternative, once the limits exist. -/
lemma apart_core {n J ℓ x y t p q s e : ℕ → ℕ} {w g v : ℕ} {R : ℕ → ℕ → ℕ} {c c' : ℕ → ℕ → ℝ}
    {α α' β a a' : ℝ} (U : Unbounded) (H : Both M D ε n J ℓ x y t p q c α α' β)
    (f : Frame n J s e R c') (far : Tendsto (fun j => J j-t j-s j) atTop atTop)
    (G : ∀ j, s j ≤ J j-t j ∧
      (P^[J j-s j] (e j) ≤ x j ∧
        x j+ℓ j ≤ P^[J j-s j] (e j+w)) ∧
      (P^[J j-s j] (e j+g) ≤ y j ∧
        y j+ℓ j ≤ P^[J j-s j] (e j+g+v)) ∧
      w ≤ 7 ∧ v ≤ 7 ∧ w ≤ g ∧ (1 ≤ s j → g+v ≤ 14) ∧
      (s j = 0 → e j+g+v ≤ Kol.u (6*(M+1)+4)))
    (hx : Tendsto (rel n J s e x) atTop (𝓝 a)) (hy : Tendsto (rel n J s e y) atTop (𝓝 a')) :
    ∃ ω ω' θ θ', Apart M n J ℓ x y t s e w g v R c c' α α' β a a' ω ω' θ θ' := by
  have pos (j) : (0:ℝ) < n j := by
    have : 3 ≤ n j := H.size j
    exact_mod_cast (show 0 < n j by omega)
  have shiftL {z : ℕ → ℕ} {b : ℝ}
      (hz : Tendsto (rel n J s e z) atTop (𝓝 b)) :
      Tendsto (rel n J s e
        (fun j => z j+ℓ j)) atTop (𝓝 (b+β)) :=
    (hz.add H.limL).congr fun j => by
      unfold rel
      rw [Nat.cast_add]
      ring
  have hx' := shiftL hx
  have hy' := shiftL hy
  have βpos : 0 < β := H.base.pos.trans_le (H.base.ratio H.limL).1
  have at0 (z j : ℕ) : place J s e 0 z j =
      P^[J j-s j] (e j+z) := rfl
  have topX : a+β ≤ c' 0 w := le_of_tendsto_of_tendsto' hx' (f.lim 0 w) fun j =>
    rel_mono (by have a := (G j).2.1.2; rw [← at0] at a; exact a)
  have topY : a'+β ≤ c' 0 (g+v) := le_of_tendsto_of_tendsto' hy' (f.lim 0 (g+v)) fun j =>
    rel_mono (by have a := (G j).2.2.1.2; rw [Nat.add_assoc,← at0] at a; exact a)
  have botX : 0 ≤ a := by
    rw [← f.sys.zero 0]
    exact le_of_tendsto_of_tendsto' (f.lim 0 0) hx fun j => rel_mono (by rw [at0]; exact (G j).2.1.1)
  have botY : c' 0 g ≤ a' := le_of_tendsto_of_tendsto' (f.lim 0 g) hy fun j =>
    rel_mono (by rw [at0]; exact (G j).2.2.1.1)
  have botY0 : 0 ≤ a' := by
    rw [← f.sys.zero 0]
    exact (f.sys.mono 0 (Nat.zero_le _)).trans botY
  have far' : Tendsto (fun j => J j-s j-t j) atTop atTop :=
    far.congr fun j => Nat.sub_right_comm _ _ _
  obtain ⟨ω,ω',CX⟩ := two_paths f.sys botX (lt_add_of_pos_right _ βpos) ⟨_,topX⟩
    (f.thin U (p := p) (t := t)
      (Eventually.of_forall fun j => ⟨(H.seeds j).left,(H.seeds j).right⟩) far' hx hx')
  obtain ⟨θ,θ',CY⟩ := two_paths f.sys botY0 (lt_add_of_pos_right _ βpos) ⟨_,topY⟩
    (f.thin U (p := q) (t := t)
      (Eventually.of_forall fun j => ⟨(H.seeds j).left',(H.seeds j).right'⟩) far' hy hy')
  have rX (z) (hz : z = ω 0 ∨ z = ω' 0) : z < w := by
    obtain ⟨-,a,-,-⟩ := inter_pos.mp ((CX.only 0 z).mpr hz)
    exact (f.sys.mono 0).reflect_lt (a.trans_le topX)
  have rY (z) (hz : z = θ 0 ∨ z = θ' 0) : g ≤ z ∧ z < g+v := by
    obtain ⟨-,a,b,-⟩ := inter_pos.mp ((CY.only 0 z).mpr hz)
    exact ⟨Nat.lt_succ_iff.mp ((f.sys.mono 0).reflect_lt (botY.trans_lt b)),
      (f.sys.mono 0).reflect_lt (a.trans_le topY)⟩
  have wg : w ≤ g := (G 0).2.2.2.2.2.1
  have words (j) : x j+ℓ j ≤ y j :=
    (G j).2.1.2.trans ((iter_mono _ (by omega)).trans (G j).2.2.1.1)
  have sep : α+β ≤ α' := le_of_tendsto_of_tendsto' (H.limX.add H.limL) H.limY fun j => by
    change (x j:ℝ)/n j+(ℓ j:ℝ)/n j ≤ (y j:ℝ)/n j
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast words j) (pos j).le
  have hX := CX.half
  have hY := CY.half
  rw [add_sub_cancel_left] at hX hY
  refine ⟨ω,ω',θ,θ',fun j => (G j).1,far,f,fun j => (G j).2.1,fun j => (G j).2.2.1,
    ⟨(G 0).2.2.2.1,(G 0).2.2.2.2.1⟩,wg,fun j => (G j).2.2.2.2.2.2.1,
    fun j => (G j).2.2.2.2.2.2.2,hx,hy,CX,CY,⟨rX _ (Or.inl rfl),rX _ (Or.inr rfl)⟩,
    ⟨rY _ (Or.inl rfl),rY _ (Or.inr rfl)⟩,?_,words,?_,?_⟩
  · have ne {a b : ℕ → ℕ} (ha : a 0 = ω 0 ∨ a 0 = ω' 0) (hb : b 0 = θ 0 ∨ b 0 = θ' 0) : a ≠ b := by
      rintro rfl
      have := rX _ ha
      have := rY _ hb
      omega
    rcases hX with hX | hX
    · rcases hY with hY | hY
      · exact ⟨_,_,Or.inl rfl,Or.inl rfl,ne (Or.inl rfl) (Or.inl rfl),hX,hY⟩
      · exact ⟨_,_,Or.inl rfl,Or.inr rfl,ne (Or.inl rfl) (Or.inr rfl),hX,hY⟩
    · rcases hY with hY | hY
      · exact ⟨_,_,Or.inr rfl,Or.inl rfl,ne (Or.inr rfl) (Or.inl rfl),hX,hY⟩
      · exact ⟨_,_,Or.inr rfl,Or.inr rfl,ne (Or.inr rfl) (Or.inr rfl),hX,hY⟩
  · intro π a b
    have avoid (σ : ℕ) : ∀ᶠ j in atTop, s j ≠ σ := by
      obtain ⟨-,a1,-,-⟩ := inter_pos.mp (a σ)
      obtain ⟨-,-,b1,-⟩ := inter_pos.mp (b σ)
      have lz : Tendsto (rel n J (fun _ => 0) (fun _ => 0)
          (fun j => x j+ℓ j)) atTop (𝓝 (α+β)) :=
        (H.limX.add H.limL).congr fun j => by
          rw [rel_zero,Nat.cast_add,add_div]
      have ly : Tendsto (rel n J (fun _ => 0) (fun _ => 0)
          (fun j => y j)) atTop (𝓝 α') :=
        H.limY.congr fun j => (rel_zero _ j).symm
      filter_upwards [(H.profile.lim σ _).eventually_lt lz a1,
        ly.eventually_lt (H.profile.lim σ _) b1] with j a2 b2 es
      have a2 := rel_lt a2
      have b2 := rel_lt b2
      rw [place_zero] at a2 b2
      have g1 := (G j).2.1.2
      have g2 := (G j).2.2.1.1
      rw [es] at g1 g2
      have a3 := (iter_mono (J j-σ)).reflect_lt (a2.trans_le g1)
      have b3 := (iter_mono (J j-σ)).reflect_lt (g2.trans_lt b2)
      omega
    refine tendsto_atTop.mpr fun S => ?_
    filter_upwards [(Filter.eventually_all_finset (Finset.range S)).mpr fun σ _ => avoid σ]
      with j hj
    by_contra! l
    exact hj _ (Finset.mem_range.mpr l) rfl
  · intro π a b
    have := interMass_two (α := α) (γ' := α'+β) H.profile.sys sep π
    linarith

theorem apart_of (U : Unbounded) (h : Both M D ε n J ℓ x y t p q c α α' β)
    (gap : Tendsto (fun j => q j-p j) atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ s e w g v R c' a a' ω ω' θ θ', Apart M (n ∘ φ) (J ∘ φ) (ℓ ∘ φ) (x ∘ φ) (y ∘ φ) (t ∘ φ)
      s e w g v R c c' α α' β a a' ω ω' θ θ' := by
  obtain ⟨j₀,hj⟩ := eventually_atTop.mp (tendsto_atTop.mp gap 7)
  have shift : StrictMono (·+j₀) := fun a b l => Nat.add_lt_add_right l j₀
  have h₁ := h.comp shift
  obtain ⟨s,e,w,g,v,F⟩ := h₁.level fun j => by
    have : 7 ≤ q (j+j₀)-p (j+j₀) := hj _ (Nat.le_add_left _ _)
    change p (j+j₀)+7 ≤ q (j+j₀)
    omega
  let V := Kol.u (6*(M+1)+4)
  have gv (j) : g j+v j ≤ V+14 := by
    obtain ⟨-,-,-,-,-,-,a,b,-⟩ := F j
    rcases Nat.eq_zero_or_pos (s j) with z | z
    · have := b z; change _ ≤ V at this; omega
    · have := a z; omega
  have far₁ : Tendsto (fun j => J (j+j₀)-t (j+j₀)-s j) atTop atTop := by
    refine tendsto_atTop.mpr fun C => ?_
    filter_upwards [tendsto_atTop.mp (gap.comp shift.tendsto_atTop) (2^C*(V+14)+1)] with j hj
    by_contra! l
    obtain ⟨-,-,-,-,-,-,-,-,a⟩ := F j
    have b : 2^(J (j+j₀)-t (j+j₀)-s j)*(g j+v j) ≤ 2^C*(V+14) :=
      Nat.mul_le_mul (pow_le_pow_right₀ (by omega) l.le) (gv j)
    have a : q (j+j₀) ≤ p (j+j₀)+2^(J (j+j₀)-t (j+j₀)-s j)*(g j+v j) := a
    have hj : _ ≤ q (j+j₀)-p (j+j₀) := hj
    omega
  obtain ⟨φ₁,i₁,w',-,ew⟩ := const_sub w 7 (Eventually.of_forall fun j => (F j).2.2.2.1).frequently
  obtain ⟨φ₂,i₂,g',-,eg⟩ := const_sub (g ∘ φ₁) (V+14)
    (Eventually.of_forall fun j => (Nat.le_add_right _ _).trans (gv (φ₁ j))).frequently
  obtain ⟨φ₃,i₃,v',-,ev⟩ := const_sub (v ∘ φ₁ ∘ φ₂) (V+14)
    (Eventually.of_forall fun j => (Nat.le_add_left _ _).trans (gv (φ₁ (φ₂ j)))).frequently
  let φ₄ := φ₁ ∘ φ₂ ∘ φ₃
  have i₄ : StrictMono φ₄ := i₁.comp (i₂.comp i₃)
  have ew (j) : w (φ₄ j) = w' := ew _
  have eg (j) : g (φ₄ j) = g' := eg _
  have ev (j) : v (φ₄ j) = v' := ev _
  have h₄ := h₁.comp i₄
  have far₄ := far₁.comp i₄.tendsto_atTop
  have he (j) : e (φ₄ j) ≤ Kol.u (s (φ₄ j)+6*(M+1)) := by
    obtain ⟨a,⟨b,-⟩,-⟩ := F (φ₄ j)
    have l := (h₄.base.level j).far (h₄.size j) (M+1)
    have r : (M+1)*(n (φ₄ j+j₀)) = M*n (φ₄ j+j₀)+n (φ₄ j+j₀) := by ring
    have st : x (φ₄ j+j₀) ≤ M*n (φ₄ j+j₀) := h₄.base.start j
    have l : (M+1)*n (φ₄ j+j₀) ≤ Kol.u (J (φ₄ j+j₀)+6*(M+1)) := l
    have a : s (φ₄ j) ≤ J (φ₄ j+j₀)-t (φ₄ j+j₀) := a
    have b : P^[J (φ₄ j+j₀)-s (φ₄ j)] (e (φ₄ j)) ≤ x (φ₄ j+j₀) := b
    by_contra! g
    have g := Kol.Weight.iter_lt (J (φ₄ j+j₀)-s (φ₄ j)) g
    rw [row_iter,show s (φ₄ j)+6*(M+1)+(J (φ₄ j+j₀)-s (φ₄ j)) = J (φ₄ j+j₀)+6*(M+1) by omega] at g
    omega
  obtain ⟨φ₅,i₅,R,c',f⟩ := exists_frame (n := n ∘ (·+j₀) ∘ φ₄) (J := J ∘ (·+j₀) ∘ φ₄)
    (s := s ∘ φ₄) (e := e ∘ φ₄) h₄.base.grow h₄.base.level
    (fun j => ((F (φ₄ j)).1.trans (Nat.sub_le _ _)))
    (tendsto_atTop_mono (fun j => by
      change J (φ₄ j+j₀)-t (φ₄ j+j₀)-s (φ₄ j) ≤ J (φ₄ j+j₀)-s (φ₄ j); omega) far₄) he
  let ψ := φ₄ ∘ φ₅
  have iψ : StrictMono ψ := i₄.comp i₅
  -- limits of the positions relative to the roots
  have bound (z : ℕ → ℕ) (hz : ∀ j, z j ≤ M*n (j+j₀))
      (lo : ∀ j, P^[J (j+j₀)-s j] (e j) ≤ z j) (i : ℕ) :
      |rel (n ∘ (·+j₀) ∘ ψ) (J ∘ (·+j₀) ∘ ψ) (s ∘ ψ) (e ∘ ψ) (z ∘ ψ) i| ≤ M := by
    have a : (P^[J (ψ i+j₀)-s (ψ i)] (e (ψ i)):ℝ) ≤ z (ψ i) := by exact_mod_cast lo (ψ i)
    have b : (z (ψ i):ℝ) ≤ M*n (ψ i+j₀) := by exact_mod_cast hz (ψ i)
    change |((z (ψ i):ℝ)-P^[J (ψ i+j₀)-s (ψ i)] (e (ψ i)))/n (ψ i+j₀)| ≤ M
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr a) (Nat.cast_nonneg _))]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
    have : (0:ℝ) ≤ P^[J (ψ i+j₀)-s (ψ i)] (e (ψ i)) := Nat.cast_nonneg _
    linarith
  have ex (j) : P^[J (j+j₀)-s j] (e j) ≤ x (j+j₀) := (F j).2.1.1
  have ey (j) : P^[J (j+j₀)-s j] (e j) ≤ y (j+j₀) :=
    (iter_mono _ (Nat.le_add_right _ _)).trans (F j).2.2.1.1
  obtain ⟨φ₆,i₆,l,hl⟩ := extract_real
    (fun i (b : Bool) => rel (n ∘ (·+j₀) ∘ ψ) (J ∘ (·+j₀) ∘ ψ) (s ∘ ψ) (e ∘ ψ)
      ((fun j => cond b (x (j+j₀)) (y (j+j₀))) ∘ ψ) i) (fun _ => M) fun b =>
    Eventually.of_forall fun i => by
      cases b
      · exact bound (fun j => y (j+j₀)) (fun j => h.early _) ey i
      · exact bound (fun j => x (j+j₀)) (fun j => h.base.start _) ex i
  let φ := ψ ∘ φ₆
  have iφ : StrictMono φ := iψ.comp i₆
  have H := h₁.comp iφ
  have f := f.comp i₆
  have far := far₁.comp iφ.tendsto_atTop
  have hx := hl true
  have hy := hl false
  have G (j) : s (φ j) ≤ J (φ j+j₀)-t (φ j+j₀) ∧
      (P^[J (φ j+j₀)-s (φ j)] (e (φ j)) ≤ x (φ j+j₀) ∧
        x (φ j+j₀)+ℓ (φ j+j₀) ≤ P^[J (φ j+j₀)-s (φ j)] (e (φ j)+w')) ∧
      (P^[J (φ j+j₀)-s (φ j)] (e (φ j)+g') ≤ y (φ j+j₀) ∧
        y (φ j+j₀)+ℓ (φ j+j₀) ≤ P^[J (φ j+j₀)-s (φ j)] (e (φ j)+g'+v')) ∧
      w' ≤ 7 ∧ v' ≤ 7 ∧ w' ≤ g' ∧ (1 ≤ s (φ j) → g'+v' ≤ 14) ∧
      (s (φ j) = 0 → e (φ j)+g'+v' ≤ Kol.u (6*(M+1)+4)) := by
    have a := F (φ j)
    have b1 : w (φ j) = w' := ew _
    have b2 : g (φ j) = g' := eg _
    have b3 : v (φ j) = v' := ev _
    rw [b1,b2,b3] at a
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,
      a.2.2.2.2.2.2.2.1⟩
  obtain ⟨ω,ω',θ,θ',A⟩ := apart_core U H f far G hx hy
  exact ⟨(·+j₀) ∘ φ,shift.comp iφ,s ∘ φ,e ∘ φ,w',g',v',R,c',l true,l false,ω,ω',θ,θ',A⟩

/-- **Two early occurrences.** Along a subsequence, the seeds p < q of the two occurrences go to
infinity, as do their distances from the roots and from level J, and their columns agree through
t bits. Either q - p is a constant m, and there is a two-sided limit of K with equal columns at
the cuts 0 and m, or q - p goes to infinity and the two occurrences separate. -/
theorem two_early (U : Unbounded) (h : Repeats M D ε n J ℓ x y) (xy : ∀ j, x j < y j)
    (hy : ∀ j, y j ≤ M*n j) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t p q c α α' β,
      Both M D ε (n ∘ φ) (J ∘ φ) (ℓ ∘ φ) (x ∘ φ) (y ∘ φ) t p q c α α' β ∧
      (∀ j, p j < q j ∧ phs (t j) (q j) = phs (t j) (p j)) ∧
      ((∃ m, (∀ j, q j = p j+m) ∧ ∃ row col, Marked m row col) ∨
       (Tendsto (fun j => q j-p j) atTop atTop ∧ ∃ s e w g v R c' a a' ω ω' θ θ',
          Apart M (n ∘ φ) (J ∘ φ) (ℓ ∘ φ) (x ∘ φ) (y ∘ φ) t s e w g v R c c' α α' β a a'
            ω ω' θ θ')) := by
  obtain ⟨φ,hφ,t,p,q,c,α,α',β,B⟩ := exists_both U h xy hy
  by_cases g : Tendsto (fun j => q j-p j) atTop atTop
  · obtain ⟨ψ,hψ,A⟩ := apart_of U B g
    have B' := B.comp hψ
    exact ⟨φ ∘ ψ,hφ.comp hψ,t ∘ ψ,p ∘ ψ,q ∘ ψ,c,α,α',β,B',
      fun j => ⟨(B'.seeds j).lt,(B'.seeds j).col⟩,Or.inr ⟨g.comp hψ.tendsto_atTop,A⟩⟩
  · rw [tendsto_atTop] at g
    push Not at g
    obtain ⟨Q,g⟩ := g
    obtain ⟨ψ,hψ,m,-,e⟩ := const_sub (fun j => q j-p j) Q
      ((not_eventually.mp g).mono fun j hj => by omega)
    have B' := B.comp hψ
    have S (j) : p (ψ j) < q (ψ j) ∧ phs (t (ψ j)) (q (ψ j)) = phs (t (ψ j)) (p (ψ j)) :=
      ⟨(B'.seeds j).lt,(B'.seeds j).col⟩
    have gap (j) : q (ψ j) = p (ψ j)+m := by have := e j; have := (S j).1; omega
    refine ⟨φ ∘ ψ,hφ.comp hψ,t ∘ ψ,p ∘ ψ,q ∘ ψ,c,α,α',β,B',S,Or.inl ⟨m,gap,?_⟩⟩
    exact marked_limit B'.seed B'.depth (by have := gap 0; have := (S 0).1; omega) gap
      fun j => (S j).2

#print axioms Kol.Early.Marked.rule
#print axioms Kol.Early.Marked.fixed
#print axioms Kol.Early.two_early
end Kol.Early
