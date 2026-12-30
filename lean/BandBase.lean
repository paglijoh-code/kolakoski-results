import RankTransfer

/-! One chain of bands grown from a seed: ages at finite precision, placement of
one band in another, decoding, and the greatest common divisor of the ages
(results/returns/split-residues, two-phase-locks and occupied-ages). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
variable {a b d g i j k m n p q r s t x y z u v D E : ℕ}

/-- What the notes use about the chain: the seed `[a,a+d]` has arbitrarily late
marked copies at every precision, and neighbouring bands overlap more and more. -/
structure Chain (a d : ℕ) : Prop where
  lo : 4 ≤ a
  wd : d ≤ 1
  late : Strong a (a+d)
  grow : Growing a d

/-- A copy of the seed at `y`, inside band `i`, matching `p` mark bits. -/
structure Pl (a d p i y : ℕ) : Prop where
  lo : L a i ≤ y
  hi : y+d ≤ R a d i
  word : seg a (a+d) = seg y (y+d)
  bits : phs p a = phs p y

/-- The set `S_p`. -/
def Age (a d p i : ℕ) := ∃ y, Pl a d p i y

/-- The interval `[x,z]` lies inside band `j`. -/
structure Ins (a d j x z : ℕ) : Prop where
  lo : L a j ≤ x
  le : x ≤ z
  hi : z ≤ R a d j

/-- Translation by `D`, possibly zero, keeping the word and `q` mark bits. -/
structure Sh (q x z D : ℕ) : Prop where
  word : seg x z = seg (x+D) (z+D)
  bits : phs q x = phs q (x+D)

lemma Sh.ofShift (s : Shift q x z D) : Sh q x z D := ⟨s.eq,s.bits⟩
lemma Sh.shift (s : Sh q x z D) (h : 0 < D) : Shift q x z D := ⟨h,s.word,s.bits⟩
lemma Sh.zero (q x z : ℕ) : Sh q x z 0 := ⟨rfl,rfl⟩

lemma Sh.inner (s : Sh q x z D) (l : x ≤ u) (h : u ≤ v) (r : v ≤ z) : Sh q u v D := by
  rcases Nat.eq_zero_or_pos D with rfl | h0
  · exact Sh.zero _ _ _
  · exact .ofShift ((s.shift h0).inner l h r)

lemma Sh.trans (s : Sh q x z D) (t : Sh q (x+D) (z+D) E) : Sh q x z (D+E) := by
  refine ⟨?_,?_⟩
  · rw [s.word,t.word,Nat.add_assoc,Nat.add_assoc]
  · rw [s.bits,t.bits,Nat.add_assoc]

/-- Crossing a common word keeps every equality of marks, in both directions. -/
lemma cross (w : seg x z = seg (x+D) (z+D)) (l : x ≤ u) (h : u ≤ z) (n : ℕ) :
    phs n x = phs n (x+D) ↔ phs n u = phs n (u+D) := by
  induction u, l using Nat.le_induction with
  | base => rfl
  | succ u l ih =>
    rw [ih (by omega)]
    have s : Sh 0 x z D := ⟨w,rfl⟩
    have e := (s.inner l (Nat.le_succ u) h).word
    rw [show u+1+D = u+D+1 by omega,seg_single,seg_single] at e
    rw [show u+1+D = u+D+1 by omega]
    exact (Dek.phs_step_iff (List.cons.inj e).1).symm

lemma strictR (h : x < y) (n : ℕ) : right^[n] x < right^[n] y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact Nat.add_lt_add_right (RO.P_lt_iff.mpr ih) 1

lemma leL (hy : 3 ≤ y) (h : left^[n] x ≤ left^[n] y) : x ≤ y := by
  by_contra! c
  have := strictL hy c n
  omega

lemma leR (h : right^[n] x ≤ right^[n] y) : x ≤ y := by
  by_contra! c
  have := strictR c n
  omega

lemma Ladd (a i k : ℕ) : L a (i+k) = left^[i] (L a k) := Function.iterate_add_apply _ _ _ _
lemma Radd (a d i k : ℕ) : R a d (i+k) = right^[i] (R a d k) :=
  Function.iterate_add_apply _ _ _ _

lemma Llt (ha : 3 ≤ a) (h : i < j) : L a i < L a j := by
  have := LL ha i
  have e := left_grows (show 3 ≤ L a i by omega)
  rw [← Ls] at e
  exact (Nat.lt_of_succ_le e).trans_le (Lmono ha h)

lemma band (a d j : ℕ) : Ins a d j (L a j) (R a d j) := ⟨le_rfl,LR a d j,le_rfl⟩

lemma Age.down (h : Age a d q i) (le : p ≤ q) : Age a d p i := by
  obtain ⟨y,s⟩ := h
  exact ⟨y,s.lo,s.hi,s.word,truncBits le s.bits⟩

lemma Age.zero (a d p : ℕ) : Age a d p 0 := ⟨a,le_rfl,le_rfl,rfl,rfl⟩

lemma ofHas (h : HasAge a d i) (p : ℕ) : Age a d p i := by
  obtain ⟨y,s⟩ := h
  exact ⟨y,s.lo,s.hi,s.word,s.bits p⟩

/-- Placement of the whole band `i` in the band `i+k`. -/
theorem place (ha : 3 ≤ a) (h : Pl a d (q+i) k y) :
    ∃ D, Sh q (L a i) (R a d i) D ∧ L a i+D = left^[i] y ∧
      L a (i+k) ≤ L a i+D ∧ R a d i+D ≤ R a d (i+k) := by
  have ay : a ≤ y := (LL ha k).trans h.lo |> (Nat.le_add_right _ _).trans
  have key (D : ℕ) (l : L a i+D = left^[i] y) (r : R a d i+D = right^[i] (y+d)) :
      L a i+D = left^[i] y ∧ L a (i+k) ≤ L a i+D ∧ R a d i+D ≤ R a d (i+k) := by
    refine ⟨l,?_,?_⟩
    · rw [l,Ladd]; exact lm.iterate i h.lo
    · rw [r,Radd]; exact rm.iterate i h.hi
  rcases Nat.eq_or_lt_of_le ay with rfl | lt
  · exact ⟨0,Sh.zero _ _ _,key 0 rfl rfl⟩
  have e : a+(y-a) = y := by omega
  have e' : a+d+(y-a) = y+d := by omega
  obtain ⟨D,s,r,l⟩ := lift ha (Nat.le_add_right a d)
    (⟨by omega,by rw [e,e']; exact h.word,by rw [e]; exact h.bits⟩ : Shift (q+i) a (a+d) (y-a))
  have l' := l a le_rfl (Nat.le_add_right a d)
  rw [e] at l'
  rw [e'] at r
  exact ⟨D,.ofShift s,key D l' r⟩

/-- Decoding: an occurrence of band `i` in band `i+k` gives an age. -/
theorem decodeBand' (ha : 3 ≤ a) (s : Sh m (L a i) (R a d i) D)
    (l : L a (i+k) ≤ L a i+D) (r : R a d i+D ≤ R a d (i+k)) :
    ∃ y, Pl a d (m+i) k y ∧ L a i+D = left^[i] y := by
  rcases Nat.eq_zero_or_pos D with rfl | h0
  · have hk : k = 0 := by
      by_contra c
      have := Llt ha (show i < i+k by omega)
      omega
    subst hk
    exact ⟨a,⟨le_rfl,le_rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨e,t,l',r'⟩ := pull ha (Nat.le_add_right a d) (s.shift h0)
  refine ⟨a+e,⟨?_,?_,?_,t.bits⟩,l'⟩
  · apply leL (n := i) (by omega)
    rw [← Ladd,← l']; exact l
  · apply leR (n := i)
    rw [← Radd,show a+e+d = a+d+e by omega,← r']; exact r
  · rw [t.eq,show a+d+e = a+e+d by omega]

/-- Ages add, at the cost of the precision used by the first one. -/
theorem Age.add (ha : 3 ≤ a) (h : Age a d p i) (h' : Age a d (p+i) k) : Age a d p (i+k) := by
  obtain ⟨y,s⟩ := h
  obtain ⟨w,t⟩ := h'
  obtain ⟨D,m,_,l,r⟩ := place ha t
  have n := m.inner s.lo (Nat.le_add_right y d) s.hi
  have := s.lo
  have := s.hi
  refine ⟨y+D,by omega,by omega,?_,?_⟩
  · rw [s.word,n.word,show y+d+D = y+D+d by omega]
  · rw [s.bits,n.bits]

/-- Every late cut, with room `w` to its right, lies in a band. -/
theorem cover (ha : 3 ≤ a) (gr : Growing a d) (w : ℕ) :
    ∃ N, ∀ y ≥ N, ∃ i, L a i ≤ y ∧ y+w ≤ R a d i := by
  obtain ⟨N,h⟩ := gr w
  refine ⟨L a N,fun y hy => ?_⟩
  have ay : a ≤ y := (Lmono ha (Nat.zero_le N)).trans hy
  obtain ⟨i,l,r⟩ := bracket ha ay
  have ni : N ≤ i := by
    by_contra! c
    have := Lmono ha (show i+1 ≤ N by omega)
    omega
  have := h i ni
  exact ⟨i,l,by omega⟩

/-- The two facts that the arguments use about the divisor `g`: at every
precision all large multiples of `g` are ages, and at some precision all ages
are multiples of `g`. -/
structure Period (a d g : ℕ) : Prop where
  pos : 0 < g
  avail : ∀ p, ∃ M, ∀ m ≥ M, g ∣ m → Age a d p m
  divis : ∃ p, ∀ i, Age a d p i → g ∣ i

/-- `r` is a residue modulo `k` of ages at every precision. -/
def Stab (a d k r : ℕ) := ∀ p, ∃ i, Age a d p i ∧ i ≡ r [MOD k]

/-- `g` is the greatest common divisor of `k` and the stable residues. -/
def Divisor (a d k g : ℕ) := g ∣ k ∧ (∀ r, Stab a d k r → g ∣ r) ∧
  ∀ t, t ∣ k → (∀ r, Stab a d k r → t ∣ r) → t ∣ g

lemma Stab.add (ha : 3 ≤ a) (h : Stab a d k r) (h' : Stab a d k s) : Stab a d k (r+s) := by
  intro p
  obtain ⟨i,hi,ei⟩ := h p
  obtain ⟨l,hl,el⟩ := h' (p+i)
  exact ⟨i+l,hi.add ha hl,ei.add el⟩

lemma Stab.zero (a d k : ℕ) : Stab a d k 0 := fun p => ⟨0,Age.zero a d p,rfl⟩

lemma Stab.mul (ha : 3 ≤ a) (h : Stab a d k r) (n : ℕ) : Stab a d k (n*r) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact Stab.zero a d k
  | succ n ih => rw [Nat.succ_mul]; exact ih.add ha h

lemma Stab.congr (h : Stab a d k r) (e : r ≡ s [MOD k]) : Stab a d k s := fun p => by
  obtain ⟨i,hi,ei⟩ := h p
  exact ⟨i,hi,ei.trans e⟩

/-- The stable residues are the multiples of one divisor of `k`. -/
theorem stable (ha : 3 ≤ a) (hk : 0 < k) :
    ∃ g > 0, g ∣ k ∧ ∀ r, Stab a d k r ↔ g ∣ r := by
  classical
  have ex : ∃ r, 0 < r ∧ Stab a d k r :=
    ⟨k,hk,(Stab.zero a d k).congr (by simp [Nat.ModEq])⟩
  let g := Nat.find ex
  have spec : 0 < g ∧ Stab a d k g := Nat.find_spec ex
  have all (r : ℕ) (h : Stab a d k r) : g ∣ r := by
    have e : r+(k-1)*((r/g)*g) ≡ r%g [MOD k] := by
      have f : r+(k-1)*((r/g)*g) = r%g+k*((r/g)*g) := by
        have := Nat.mod_add_div' r g
        obtain ⟨c,rfl⟩ : ∃ c, k = c+1 := ⟨k-1,by omega⟩
        rw [Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
        omega
      rw [f]
      simp [Nat.ModEq]
    have st := (h.add ha ((spec.2.mul ha (r/g)).mul ha (k-1))).congr e
    by_contra c
    have pos : 0 < r%g := Nat.pos_of_ne_zero fun z => c (Nat.dvd_of_mod_eq_zero z)
    exact Nat.find_min ex (Nat.mod_lt r spec.1) ⟨pos,st⟩
  refine ⟨g,spec.1,all k ((Stab.zero a d k).congr (by simp [Nat.ModEq])),fun r => ⟨all r,?_⟩⟩
  rintro ⟨c,rfl⟩
  rw [Nat.mul_comm]
  exact spec.2.mul ha c

theorem divisor_exists (ha : 3 ≤ a) (hk : 0 < k) : ∃ g, Divisor a d k g := by
  obtain ⟨g,_,h,e⟩ := stable (d := d) ha hk
  exact ⟨g,h,fun r => (e r).mp,fun t _ f => f g ((e g).mpr dvd_rfl)⟩

/-- An exact return makes the divisor a period. -/
theorem period (ha : 3 ≤ a) (hk : 0 < k) (ex : HasAge a d k) (hg : Divisor a d k g) :
    Period a d g ∧ ∀ r, Stab a d k r ↔ g ∣ r := by
  classical
  obtain ⟨c,c0,ck,e⟩ := stable (d := d) ha hk
  have gc : g = c := Nat.dvd_antisymm (hg.2.1 c ((e c).mpr dvd_rfl))
    (hg.2.2 c ck fun r => (e r).mp)
  subst gc
  refine ⟨⟨c0,?_,?_⟩,e⟩
  · intro p
    have ch (r : ℕ) : ∃ i, Stab a d k r → Age a d p i ∧ i ≡ r [MOD k] := by
      by_cases h : Stab a d k r
      · obtain ⟨i,hi⟩ := h p; exact ⟨i,fun _ => hi⟩
      · exact ⟨0,fun h' => (h h').elim⟩
    choose f hf using ch
    refine ⟨(Finset.range k).sup f,fun m hm gm => ?_⟩
    have st : Stab a d k (m%k) := ((e m).mpr gm).congr (Nat.mod_modEq m k).symm
    obtain ⟨h1,h2⟩ := hf _ st
    have le : f (m%k) ≤ m :=
      (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.mod_lt m hk))).trans hm
    obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' le).mp (h2.trans (Nat.mod_modEq m k))
    have step (n : ℕ) : Age a d p (f (m%k)+k*n) := by
      induction n with
      | zero => exact h1
      | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc]; exact ih.add ha (ofHas ex _)
    have := step n
    rwa [show f (m%k)+k*n = m by omega] at this
  · have ch (r : ℕ) : ∃ p, ¬ Stab a d k r → ∀ i, Age a d p i → ¬ i ≡ r [MOD k] := by
      by_cases h : Stab a d k r
      · exact ⟨0,fun h' => (h' h).elim⟩
      · unfold Stab at h
        push Not at h
        obtain ⟨p,hp⟩ := h
        exact ⟨p,fun _ => hp⟩
    choose f hf using ch
    refine ⟨(Finset.range k).sup f,fun i hi => ?_⟩
    have st : Stab a d k (i%k) := by
      by_contra c
      exact hf _ c i (hi.down (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.mod_lt i hk))))
        (Nat.mod_modEq i k).symm
    exact (e i).mp (st.congr (Nat.mod_modEq i k))

/-- Every band moves into all high bands of its class, keeping `q` bits. -/
theorem Period.move (H : Period a d g) (ha : 3 ≤ a) (j q : ℕ) :
    ∃ M, ∀ m ≥ M, j ≡ m [MOD g] → ∃ D, Sh q (L a j) (R a d j) D ∧
      L a m ≤ L a j+D ∧ R a d j+D ≤ R a d m := by
  obtain ⟨M,h⟩ := H.avail (q+j)
  refine ⟨M+j,fun m hm e => ?_⟩
  obtain ⟨y,s⟩ := h (m-j) (by omega) ((Nat.modEq_iff_dvd' (by omega)).mp e)
  obtain ⟨D,t,_,l,r⟩ := place ha s
  rw [show j+(m-j) = m by omega] at l r
  exact ⟨D,t,l,r⟩

/-- A high index in the class of `j`. -/
lemma high (hg : 0 < g) (j N : ℕ) : ∃ m ≥ N, j ≡ m [MOD g] := by
  refine ⟨j+g*N,?_,by simp [Nat.ModEq]⟩
  have := Nat.le_mul_of_pos_left N hg
  omega

/-- For the eleven seeds supply already gives arbitrarily late copies. -/
theorem chain (lo : 4 ≤ a) (wd : d ≤ 1) (gr : Growing a d) (sup : Supply a (a+d)) :
    Chain a d := by
  classical
  refine ⟨lo,wd,?_,gr⟩
  by_contra bad
  unfold Strong Late at bad
  push Not at bad
  obtain ⟨q,N,no⟩ := bad
  have small (p : ℕ) (hp : q ≤ p) : ∃ e < N, Shift p a (a+d) e := by
    obtain ⟨e,s⟩ := sup p
    refine ⟨e,?_,s⟩
    by_contra! c
    exact no e c ⟨s.pos,s.eq,truncBits hp s.bits⟩
  have ex : ∃ e, Whole a (a+d) e := by
    by_contra! c
    unfold Whole at c
    push Not at c
    choose f hf using c
    let p := max q ((Finset.range N).sup f)
    obtain ⟨e,he,s⟩ := small p (le_max_left _ _)
    exact hf e ⟨s.pos,s.eq,truncBits ((Finset.le_sup (f := f)
      (Finset.mem_range.mpr he)).trans (le_max_right _ _)) s.bits⟩
  obtain ⟨e,w⟩ := ex
  have ub := (classification lo wd).mp gr
  have big : 995 < a+e := by
    by_contra! c
    exact fresh17 lo (by omega) (by have := (w 0).pos; omega) c (w 17).bits.symm
  have touch : ∃ j, Touch a d j ∧ L a (j+1) ≤ 994 := by
    have p := covers ⟨a-4,by omega⟩ ⟨d,by omega⟩
    obtain ⟨⟨b,e,j,r,l⟩,q,u⟩ := List.any_eq_true.mp p
    simp only [Bool.and_eq_true_iff,beq_iff_eq,Nat.sub_add_cancel lo] at u
    obtain ⟨rfl,rfl⟩ := u
    have v : checkRow b e j r l := List.all_eq_true.mp rows _ q
    unfold checkRow at v
    obtain ⟨er,el,_,_,f⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp v).1
    exact ⟨j,by unfold Touch; omega,by omega⟩
  obtain ⟨j,tj,lj⟩ := touch
  have mono (n : ℕ) : L a (j+n+1) ≤ R a d (j+n) := by
    induction n with
    | zero => exact tj
    | succ n ih =>
      rw [← Nat.add_assoc,Ls a (j+n+1),Rs]
      have := P_mono ih
      unfold left right
      omega
  obtain ⟨i,l,r⟩ := bracket (show 3 ≤ a by omega) (Nat.le_add_right a e)
  have ij : j+1 ≤ i := by
    by_contra! c
    have := Lmono (show 3 ≤ a by omega) (show i+1 ≤ j+1 by omega)
    omega
  have m := mono (i-j)
  rw [show j+(i-j) = i by omega] at m
  have age : HasAge a d i := ⟨a+e,l,by omega,
    by rw [show a+e+d = a+d+e by omega]; exact (w 0).eq,fun n => (w n).bits⟩
  obtain ⟨n,hn,y,s⟩ := Ages.late (show 3 ≤ a by omega) (show 0 < i by omega) age (N+1)
  have ly := (LL (show 3 ≤ a by omega) n).trans s.lo
  refine no (y-a) (by omega) ⟨by omega,?_,?_⟩
  · rw [show a+(y-a) = y by omega,show a+d+(y-a) = y+d by omega]; exact s.word
  · rw [show a+(y-a) = y by omega]; exact s.bits q

#print axioms place
#print axioms decodeBand'
#print axioms period
#print axioms divisor_exists
#print axioms chain
end Kol.Band
