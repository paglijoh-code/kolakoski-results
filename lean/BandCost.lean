import BandTrans

/-! What the failure of consecutive occupied ages costs
(results/returns/occupied-ages, last part). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
variable {a b d c g h i j l m n p q r s t u v w x y z D E F N : ℕ}

/-- Every supplied interval from cut 4 on lies in a band. -/
def Max (a d : ℕ) := ∀ s t, 4 ≤ s → s ≤ t → Supply s t → ∃ i, L a i ≤ s ∧ t ≤ R a d i

/-- Band `p` as a word starts at cut `x`, inside band `j`. -/
structure At (a d p j x : ℕ) : Prop where
  lo : L a j ≤ x
  hi : x+(wd a d p).length ≤ R a d j
  word : seg x (x+(wd a d p).length) = wd a d p

lemma At.age (ha : 3 ≤ a) (h : At a d p j x) : ∃ k, j = p+k ∧ Age a d p k := by
  have r := h.hi
  have e := h.word
  rw [show (wd a d p).length = R a d p-L a p from length_seg _ _] at r e
  obtain ⟨_,D,_,f⟩ := occ ha h.lo r e
  obtain ⟨k,e,y,h,_⟩ := f.age ha
  rw [Nat.zero_add] at h
  exact ⟨k,e,y,h⟩

/-- No two adjacent ages are occupied at precision `p`. -/
def Gap (a d p : ℕ) := ∀ i, ¬ (Age a d p i ∧ Age a d p (i+1))

lemma not_cons : ¬ Cons a d ↔ ∃ p, Gap a d p := by
  unfold Cons Gap; push Not; rfl

lemma nonadjacent (ha : 3 ≤ a) (G : Gap a d p) (h : At a d p j x) : ¬ At a d p (j+1) y := by
  intro h'
  obtain ⟨k,e,A⟩ := h.age ha
  obtain ⟨k',e',A'⟩ := h'.age ha
  rw [show k' = k+1 by omega] at A'
  exact G k ⟨A,A'⟩

lemma no_common (C : Chain a d) (G : Gap a d p) {Z : List Bool} (hZ : Rec Z) :
    ¬ (wd a d p <:+: Z ∧ wd a d (p+1) <:+: Z) := by
  rintro ⟨h1,h2⟩
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨n,hn⟩ := (rec_in C).mp hZ
  have key (i : ℕ) (w : wd a d i <:+: Z) : ∃ m, n = i+m ∧ Age a d i m := by
    obtain ⟨c,l,r,e⟩ := hn.sub w
    exact At.age ha ⟨l,r,e⟩
  obtain ⟨m,e,A1⟩ := key _ h1
  obtain ⟨m',e',A2⟩ := key _ h2
  rw [show m = m'+1 by omega] at A1
  exact G m' ⟨A2.down (by omega),A1⟩

lemma same_band (ha : 3 ≤ a) (G : Gap a d p) (h : At a d p j x) (h' : At a d p l x) : j = l := by
  have aux {j l : ℕ} (h : At a d p j x) (h' : At a d p l x) : l ≤ j := by
    by_contra! c
    exact nonadjacent ha G h ⟨(Lmono ha c).trans h'.lo,
      h.hi.trans (Rmono a d (Nat.le_succ j)),h.word⟩
  exact le_antisymm (aux h' h) (aux h h')

/-- The containing ages do not decrease with the starts. -/
lemma ordered_ages (ha : 3 ≤ a) (G : Gap a d p) (h : At a d p j x) (h' : At a d p l y)
    (xy : x ≤ y) : j ≤ l := by
  by_contra! c
  have := h'.hi
  have := same_band ha G h ⟨(Lmono ha c.le).trans h.lo,by omega,h.word⟩
  omega

lemma change_ends (ha : 3 ≤ a) (G : Gap a d p) (h : At a d p j x) (h' : At a d p l y)
    (xy : x < y) (jl : j ≠ l) : j+2 ≤ l ∧ x < L a (j+1) ∧ R a d j < y+(wd a d p).length := by
  have le := ordered_ages ha G h h' xy.le
  have ne : l ≠ j+1 := fun e => nonadjacent ha G h (e ▸ h')
  refine ⟨by omega,?_,?_⟩
  · by_contra! c
    exact nonadjacent ha G h ⟨c,h.hi.trans (Rmono a d (Nat.le_succ j)),h.word⟩
  · by_contra! c
    exact jl (same_band ha G ⟨h.lo.trans xy.le,c,h'.word⟩ h')

/-- A change of age moves the start by a factor `4/3`. -/
lemma change_far (ha : 3 ≤ a) (G : Gap a d p) (h : At a d p j x) (h' : At a d p l y)
    (xy : x < y) (jl : j ≠ l) : 4*x ≤ 3*y+5 := by
  obtain ⟨h1,h2,_⟩ := change_ends ha G h h' xy jl
  have h3 := (Lmono ha h1).trans h'.lo
  have h4 := P_growth (Nat.zero_le (L a (j+1)))
  have h5 : L a (j+2) = P (L a (j+1))-1 := Function.iterate_succ_apply' left _ a
  rw [show P 0 = 0 by decide] at h4
  omega

lemma located (C : Chain a d) (p : ℕ) : ∃ N, ∀ x ≥ N,
    seg x (x+(wd a d p).length) = wd a d p → ∃ j, At a d p j x := by
  obtain ⟨N,h⟩ := cover (by have := C.lo; omega) C.grow (wd a d p).length
  exact ⟨N,fun x hx e => (h x hx).imp fun j hj => ⟨hj.1,hj.2,e⟩⟩

/-- Consecutive starts change their age infinitely often. -/
lemma changes (C : Chain a d) (N : ℕ) : ∃ x ≥ N, ∃ y > x, ∃ j l, j ≠ l ∧
    At a d p j x ∧ At a d p l y ∧
    ∀ z, x < z → z < y → seg z (z+(wd a d p).length) ≠ wd a d p := by
  classical
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨M,hM⟩ := located C p
  have rc : Rec (wd a d p) := (rec_in C).mpr ⟨p,self_in a d p⟩
  obtain ⟨u,hu,eu⟩ := rc (M+N)
  obtain ⟨j,hj⟩ := hM u (by omega) eu
  have ex : ∃ y, u ≤ y ∧ seg y (y+(wd a d p).length) = wd a d p ∧ ¬ At a d p j y := by
    obtain ⟨y,hy,e⟩ := rc (u+R a d j+1)
    exact ⟨y,by omega,e,fun h => by have := h.hi; omega⟩
  obtain ⟨uy,ey,ny⟩ := Nat.find_spec ex
  have mn := fun z => Nat.find_min (H := ex) (m := z)
  obtain ⟨l,hl⟩ := hM _ (by omega) ey
  set y := Nat.find ex with hy
  have un : u < y := lt_of_le_of_ne uy fun e => ny (e ▸ hj)
  let Q (x : ℕ) := seg x (x+(wd a d p).length) = wd a d p
  have le : u ≤ Nat.findGreatest Q (y-1) := Nat.le_findGreatest (P := Q) (by omega) eu
  have sx : Q (Nat.findGreatest Q (y-1)) :=
    Nat.findGreatest_spec (P := Q) (m := u) (by omega) eu
  have up := Nat.findGreatest_le (P := Q) (y-1)
  refine ⟨Nat.findGreatest Q (y-1),by omega,y,by omega,j,l,fun e => ny (e ▸ hl),?_,hl,fun z h1 h2 e =>
    Nat.findGreatest_is_greatest (P := Q) h1 (by omega) e⟩
  by_contra c
  exact mn _ (by omega) ⟨le,sx,c⟩

/-- A word across the overlap of two late neighbouring bands, with one more
site on both sides, never occurs later. -/
lemma never_later (C : Chain a d) (M : Max a d) : ∃ I, ∀ i ≥ I, ∀ x y n, x < L a (i+1) →
    R a d i < x+n → x < y → seg x (x+n) ≠ seg y (y+n) := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨N,hN⟩ := C.grow 0
  have o := hN N le_rfl
  have l5 := LL ha (N+1)
  have l6 := Llt ha (Nat.lt_succ_self N)
  have l7 := LL ha N
  have lo := C.lo
  have no : ¬ Supply (L a (N+1)-1) (R a d N+1) := by
    intro s
    obtain ⟨j,h1,h2⟩ := M _ _ (by omega) (by omega) s
    have : j < N+1 := by
      by_contra! c
      have := Lmono ha c
      omega
    have := Rmono a d (Nat.lt_succ_iff.mp this)
    omega
  unfold Supply at no
  push Not at no
  obtain ⟨q,hq⟩ := no
  refine ⟨N+q,fun i hi x y n h1 h2 xy e => hq ?_⟩
  have e1 : L a (i+1) = left^[i-N] (L a (N+1)) := by
    unfold L
    rw [← Function.iterate_add_apply]
    congr 1; omega
  have e2 : R a d i = right^[i-N] (R a d N) := by
    unfold R
    rw [← Function.iterate_add_apply]
    congr 1; omega
  rw [e1] at h1
  rw [e2] at h2
  exact (from_repeat (by omega) (by omega) xy e h1 h2).weaken (by omega)

/-- The word from a late start through the second word after a change of age
occurs only once in `K`. -/
lemma unique_return (C : Chain a d) (M : Max a d) (G : Gap a d p) : ∃ N, ∀ x ≥ N, ∀ y > x,
    ∀ j l, j ≠ l → At a d p j x → At a d p l y → ∀ z,
    seg z (z+(y+(wd a d p).length-x)) = seg x (y+(wd a d p).length) → z = x := by
  classical
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨I,hI⟩ := never_later C M
  refine ⟨3*R a d I+10,fun x hx y xy j l jl h h' z e => ?_⟩
  obtain ⟨_,h1,h2⟩ := change_ends ha G h h' xy jl
  have far := change_far ha G h h' xy jl
  have r := h.hi
  have jI : I ≤ j := by
    by_contra! c
    have := Rmono a d c.le
    omega
  generalize hn : y+(wd a d p).length-x = n at e
  rw [show y+(wd a d p).length = x+n by omega] at e h2
  rcases Nat.lt_trichotomy z x with zx | rfl | zx
  · exfalso
    have ex : ∃ m, z < L a m := ⟨z,by have := LL ha z; omega⟩
    have s := Nat.find_spec ex
    have mn := fun t => Nat.find_min (H := ex) (m := t)
    by_cases c : z < L a (I+1)
    · exact hI I le_rfl z x n c (by omega) zx e
    · have mI : I+1 < Nat.find ex := by
        by_contra! c'
        have := Lmono ha c'
        omega
      obtain ⟨m,hm⟩ : ∃ m, Nat.find ex = m+1 := ⟨Nat.find ex-1,by omega⟩
      rw [hm] at s mI
      have lz : L a m ≤ z := not_lt.mp (mn m (by omega))
      by_cases b : R a d m < z+n
      · exact hI m (by omega) z x n s b zx e
      · have len : (seg x (x+n)).length = n := by rw [length_seg,Nat.add_sub_cancel_left]
        have rc : Rec (seg x (x+n)) := (rec_in C).mpr ⟨m,z,lz,by rw [len]; omega,by rw [len,e]⟩
        obtain ⟨t,ht,et⟩ := rc (x+1)
        rw [len] at et
        exact hI j jI x t n h1 h2 (by omega) et.symm
  · rfl
  · exact (hI j jI x z n h1 h2 zx e.symm).elim

/-- When consecutive ages fail, either every positive age distance dies out or a
fixed divisor at least 2 divides all sufficiently precise ages. -/
theorem failure_alternatives (ha : 3 ≤ a) : ¬ Cons a d ↔
    (∀ m, ∃ p₀, ∀ p ≥ p₀, ∀ i D, 0 < D → D ≤ m → ¬ (Age a d p i ∧ Age a d p (i+D))) ∨
    ∃ g ≥ 2, ∃ p₀, ∀ p ≥ p₀, ∀ i, Age a d p i → g ∣ i := by
  have all0 (p g : ℕ) (hg : ∀ i, Age a d p i → g ∣ i) (e : g = 0) (i : ℕ)
      (h : Age a d p i) : i = 0 := by
    have := hg i h
    rw [e] at this
    exact Nat.eq_zero_of_zero_dvd this
  rw [cons_gcd ha,not_and_or]
  constructor
  · rintro (h | h)
    · left
      intro m
      induction m with
      | zero => exact ⟨0,fun _ _ _ _ _ _ => by omega⟩
      | succ m ih =>
        obtain ⟨p₀,hp⟩ := ih
        push Not at h
        have := h (m+1)
        unfold Pers at this
        push Not at this
        obtain ⟨q,hq⟩ := this (Nat.succ_pos m)
        refine ⟨max p₀ q,fun p hp' i D h0 h1 ⟨A,B⟩ => ?_⟩
        rcases Nat.lt_or_ge m D with c | c
        · obtain rfl : D = m+1 := by omega
          exact hq i (A.down (by omega)) (B.down (by omega))
        · exact hp p (by omega) i D h0 c ⟨A,B⟩
    · right
      push Not at h
      obtain ⟨p,g,hg,g1⟩ := h
      by_cases g0 : g = 0
      · exact ⟨2,le_rfl,p,fun q hq i A => by
          rw [all0 p g hg g0 i (A.down hq)]; exact dvd_zero 2⟩
      · exact ⟨g,by omega,p,fun q hq i A => hg i (A.down hq)⟩
  · rintro (h | ⟨g,g2,p,h⟩)
    · left
      rintro ⟨D,D0,hD⟩
      obtain ⟨p,hp⟩ := h D
      obtain ⟨i,A,B⟩ := hD p
      exact hp p le_rfl i D D0 le_rfl ⟨A,B⟩
    · right
      intro c
      have := c p g (h p le_rfl)
      omega

/-- What the failure of consecutive ages at precision `p` costs. -/
theorem failure_costs (C : Chain a d) (M : Max a d) (G : Gap a d p) :
    (∀ Z, Rec Z → ¬ (wd a d p <:+: Z ∧ wd a d (p+1) <:+: Z)) ∧
    (∃ N, ∀ x ≥ N, seg x (x+(wd a d p).length) = wd a d p → ∃! j, At a d p j x) ∧
    (∀ j x y, At a d p j x → ¬ At a d p (j+1) y) ∧
    (∀ j l x y, At a d p j x → At a d p l y → x ≤ y → j ≤ l) ∧
    (∀ j l x y, At a d p j x → At a d p l y → x < y → j ≠ l → 4*x ≤ 3*y+5) ∧
    (∀ N, ∃ x ≥ N, ∃ y > x, ∃ j l, j ≠ l ∧ At a d p j x ∧ At a d p l y ∧
      ∀ z, x < z → z < y → seg z (z+(wd a d p).length) ≠ wd a d p) ∧
    ∃ N, ∀ x ≥ N, ∀ y > x, ∀ j l, j ≠ l → At a d p j x → At a d p l y → ∀ z,
      seg z (z+(y+(wd a d p).length-x)) = seg x (y+(wd a d p).length) → z = x := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨N,hN⟩ := located C p
  exact ⟨fun Z hZ => no_common C G hZ,
    ⟨N,fun x hx e => (hN x hx e).imp fun j hj => ⟨hj,fun l hl => same_band ha G hl hj⟩⟩,
    fun j x y h => nonadjacent ha G h,
    fun j l x y h h' => ordered_ages ha G h h',
    fun j l x y h h' => change_far ha G h h',changes C,unique_return C M G⟩

#print axioms not_cons
#print axioms failure_alternatives
#print axioms failure_costs
end Kol.Band
