import BandSplit

/-! Consecutive occupied ages: common placement, exact or unbounded splits, and
large jumps of the first close pair of ages
(results/returns/split-residues). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.OM Filter
open Kol.Strips (Split)
variable {a b d c g i j l m n p q r s t x y z u v D F G N : ℕ}

/-- Every precision admits two consecutive occupied ages. -/
def Cons (a d : ℕ) := ∀ p, ∃ i, Age a d p i ∧ Age a d p (i+1)

/-- Band `i` moves by `D` into band `n`, keeping `q` mark bits. -/
structure Fit (a d q i n D : ℕ) : Prop where
  sh : Sh q (L a i) (R a d i) D
  lo : L a n ≤ L a i+D
  hi : R a d i+D ≤ R a d n

/-- The word of band `i`. -/
def wd (a d i : ℕ) := seg (L a i) (R a d i)

lemma Fit.trans (f : Fit a d q i n D) (h : Fit a d q n m F) : Fit a d q i m (D+F) := by
  have o := LR a d i
  have h1 := f.lo
  have h2 := f.hi
  have h3 := h.lo
  have h4 := h.hi
  exact ⟨f.sh.trans (h.sh.inner f.lo (by omega) f.hi),by omega,by omega⟩

lemma Age.fit (ha : 3 ≤ a) (h : Age a d (q+i) n) : ∃ D, Fit a d q i (i+n) D := by
  obtain ⟨y,s⟩ := h
  obtain ⟨D,t,_,l,r⟩ := place ha s
  exact ⟨D,t,l,r⟩

/-- Arbitrarily high bands hold copies of the seed. -/
lemma Chain.far (C : Chain a d) (p N : ℕ) : ∃ i ≥ N, Age a d p i := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨M,h⟩ := cover ha C.grow d
  obtain ⟨D,hD,s⟩ := C.late p (M+R a d N+1)
  obtain ⟨i,l,r⟩ := h (a+D) (by omega)
  refine ⟨i,?_,a+D,l,r,by rw [s.eq,show a+d+D = a+D+d by omega],s.bits⟩
  by_contra! c
  have := Rmono a d c.le
  omega

/-- Two bands move into one common band. -/
lemma Cons.pair (K : Cons a d) (ha : 3 ≤ a) (q : ℕ) (e : ℕ) : ∀ i,
    ∃ n D F, Fit a d q i n D ∧ Fit a d q (i+e) n F := by
  induction e with
  | zero => exact fun i => ⟨i,0,0,⟨.zero _ _ _,le_rfl,le_rfl⟩,⟨.zero _ _ _,le_rfl,le_rfl⟩⟩
  | succ e ih =>
    intro i
    obtain ⟨n,h,h'⟩ := K (q+(i+(e+1)))
    obtain ⟨D,f⟩ := (h'.down (show q+i ≤ _ by omega)).fit ha
    obtain ⟨F,f'⟩ := h.fit ha
    obtain ⟨m,D',F',k,k'⟩ := ih (i+(n+1))
    rw [show i+(n+1)+e = i+(e+1)+n by omega] at k'
    exact ⟨m,_,_,f.trans k,f'.trans k'⟩

/-- Any finite list of bands moves into one band of arbitrarily large age. -/
theorem Cons.list (K : Cons a d) (C : Chain a d) (q N : ℕ) (l : List ℕ) :
    ∃ n ≥ N, ∀ i ∈ l, ∃ D, Fit a d q i n D := by
  have ha : 3 ≤ a := by have := C.lo; omega
  induction l with
  | nil => exact ⟨N,le_rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨n,_,h⟩ := ih
    have two : ∃ m D F, Fit a d q i m D ∧ Fit a d q n m F := by
      rcases le_total i n with e | e
      · obtain ⟨m,D,F,f,f'⟩ := K.pair ha q (n-i) i
        rw [Nat.add_sub_of_le e] at f'
        exact ⟨m,D,F,f,f'⟩
      · obtain ⟨m,D,F,f,f'⟩ := K.pair ha q (i-n) n
        rw [Nat.add_sub_of_le e] at f'
        exact ⟨m,F,D,f',f⟩
    obtain ⟨m,D,F,f,f'⟩ := two
    obtain ⟨k,hk,A⟩ := C.far (q+m) N
    obtain ⟨H,g⟩ := A.fit ha
    refine ⟨m+k,by omega,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_,f.trans g⟩
    · obtain ⟨T,t⟩ := h j hj
      exact ⟨_,(t.trans f').trans g⟩

lemma Fit.rank (f : Fit a d q i n D) (h : InB s (wd a d i)) : InB s (wd a d n) := by
  have o := LR a d i
  have h1 := f.lo
  have h2 := f.hi
  unfold wd at h
  rw [f.sh.word] at h
  exact Place.sub_seg h1 (by omega) h2 h

/-- Ranks go up along an occupied age. -/
lemma rise (ha : 3 ≤ a) (h : Age a d p n) (ip : i ≤ p) (r : InB s (wd a d i)) :
    InB s (wd a d (i+n)) := by
  obtain ⟨D,f⟩ := (h.down (show 0+i ≤ p by omega)).fit ha
  exact f.rank r

/-- Under omission the bands have a greatest rank. -/
theorem band_top (C : Chain a d) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) :
    ∃ s, (∃ i, InB s (wd a d i)) ∧ ∀ i, ¬ InB (s+1) (wd a d i) := by
  classical
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨h,y,ms⟩ := misses_of_omitted sm om
  have cap (i : ℕ) : ¬ InB (2^h-1) (wd a d i) := by
    have := rank_le ms (L a i) (R a d i-L a i)
    rwa [Nat.add_sub_of_le (LR a d i)] at this
  have ex : ∃ s, ∀ i, ¬ InB s (wd a d i) := ⟨_,cap⟩
  have spec := Nat.find_spec ex
  cases q : Nat.find ex with
  | zero =>
    rw [q] at spec
    obtain ⟨N,hN⟩ := C.grow 3
    have := hN N le_rfl
    have := Llt ha (show N < N+1 by omega)
    exact (spec N (Place.mixed (by omega))).elim
  | succ s =>
    rw [q] at spec
    have := Nat.find_min ex (show s < Nat.find ex by omega)
    push Not at this
    exact ⟨s,this,spec⟩

lemma phs_two (h : phs 2 x = phs 2 y) : x.bodd = y.bodd ∧ (P x).bodd = (P y).bodd := by
  rw [phs_succ,phs_succ,phs_succ,phs_succ,List.cons.injEq,List.cons.injEq] at h
  exact ⟨h.1,h.2.1⟩

/-- Two pairs of equal bands with independent mark differences raise the rank. -/
theorem raise_two (K : Cons a d) (C : Chain a d) (h : InB s (wd a d i)) (h' : InB s (wd a d j))
    (f : Fit a d 0 i m D) (f' : Fit a d 0 j n F)
    (o : (L a i).bodd ≠ (L a i+D).bodd) (e : (L a j).bodd = (L a j+F).bodd)
    (e' : (P (L a j)).bodd ≠ (P (L a j+F)).bodd) : ∃ v, InB (s+1) (wd a d v) := by
  obtain ⟨v,_,hv⟩ := K.list C 2 0 [i,m,j,n]
  obtain ⟨A,k1⟩ := hv i (by simp)
  obtain ⟨B,k2⟩ := hv m (by simp)
  obtain ⟨A',k3⟩ := hv j (by simp)
  obtain ⟨B',k4⟩ := hv n (by simp)
  have o1 := LR a d i
  have o2 := LR a d j
  have g1 := f.lo
  have g2 := f.hi
  have g3 := f'.lo
  have g4 := f'.hi
  have t2 := k2.sh.inner g1 (by omega) g2
  have t4 := k4.sh.inner g3 (by omega) g4
  have b1 := phs_two k1.sh.bits
  have b2 := phs_two t2.bits
  have b3 := phs_two k3.sh.bits
  have b4 := phs_two t4.bits
  have r1 := k1.lo
  have r2 := k1.hi
  have r3 := k2.lo
  have r4 := k2.hi
  have r5 := k3.lo
  have r6 := k3.hi
  have r7 := k4.lo
  have r8 := k4.hi
  have w1 := k1.sh.word
  have w2 := f.sh.word.trans t2.word
  have w3 := k3.sh.word
  have w4 := f'.sh.word.trans t4.word
  rw [b1.1,b2.1] at o
  rw [b3.1,b4.1] at e
  rw [b3.2,b4.2] at e'
  obtain ⟨p,q,pq,u1,u2,u3,-⟩ := Place.ret (A := L a v) (B := R a d v) (n := R a d i-L a i) (U := wd a d i)
    (fun c => o (by rw [c])) r1 (show L a v ≤ L a i+D+B by omega) (by omega) (by omega)
    (by rw [show L a i+A+(R a d i-L a i) = R a d i+A by omega]; exact w1.symm)
    (by rw [show L a i+D+B+(R a d i-L a i) = R a d i+D+B by omega]; exact w2.symm)
  obtain ⟨p',q',pq',v1,v2,v3,v4⟩ := Place.ret (A := L a v) (B := R a d v) (n := R a d j-L a j) (U := wd a d j)
    (fun c => e' (by rw [c])) r5 (show L a v ≤ L a j+F+B' by omega) (by omega) (by omega)
    (by rw [show L a j+A'+(R a d j-L a j) = R a d j+A' by omega]; exact w3.symm)
    (by rw [show L a j+F+B'+(R a d j-L a j) = R a d j+F+B' by omega]; exact w4.symm)
  refine ⟨v,_,p,q,_,p',q',pq,pq',h,h',u1,u2,v1,v2,?_⟩
  rw [e] at v3
  unfold indep
  unfold wd at *
  revert o e' u3 v3 v4
  cases (L a i+A).bodd <;> cases (L a i+D+B).bodd <;> cases (P (L a j+A')).bodd <;>
    cases (P (L a j+F+B')).bodd <;>
    rcases dv (slice (seg (L a v) (R a d v)) p q) with ⟨_|_,_|_⟩ <;>
    rcases dv (slice (seg (L a v) (R a d v)) p' q') with ⟨_|_,_|_⟩ <;> simp

/-- A late split places band `t` with odd displacement, and band `t-1` with even
displacement and odd difference of prefix sums. -/
lemma split_fits (C : Chain a d) : ∃ T, ∀ t ≥ T, Ht a d t →
    (∃ n D, Fit a d 0 t n D ∧ (L a t).bodd ≠ (L a t+D).bodd) ∧
    ∃ n D, Fit a d 0 (t-1) n D ∧ (L a (t-1)).bodd = (L a (t-1)+D).bodd ∧
      (P (L a (t-1))).bodd ≠ (P (L a (t-1)+D)).bodd := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨N,hN⟩ := cover ha C.grow d
  obtain ⟨T,hT⟩ := split_late a N
  refine ⟨T+1,fun t ht ⟨D,_,w,sp⟩ => ?_⟩
  obtain ⟨i,l,r⟩ := hN (a+D) ((hT t (by omega) D sp).trans (Nat.le_add_left _ _))
  have pl {p : ℕ} (h : p ≤ t) : Pl a d p i (a+D) :=
    ⟨l,r,by rw [w,show a+d+D = a+D+d by omega],truncBits h sp.1⟩
  obtain ⟨E,s,e,l1,r1⟩ := place (q := 0) (i := t) ha (pl (by omega))
  obtain ⟨E',s',e',l2,r2⟩ := place (q := 0) (i := t-1) ha (pl (by omega))
  refine ⟨⟨_,E,⟨s,l1,r1⟩,?_⟩,_,E',⟨s',l2,r2⟩,?_⟩
  · rw [e]
    exact Strips.diff (padSplits ha (by omega) (by rw [Nat.zero_add]; exact sp))
  · have h := padSplits (n := t-1) (m := 1) ha (show 3 ≤ a+D by omega)
      (by rw [show 1+(t-1) = t by omega]; exact sp)
    rw [e']
    exact ⟨(Strips.dropBit h).1,Strips.diff (Strips.dropBit h).2⟩

/-- The same offset at every late split: always `t` is low, or always `t-1`. -/
theorem offset (K : Cons a d) (C : Chain a d) (mx : ∀ i, ¬ InB (s+1) (wd a d i)) :
    ∃ T, (∀ t ≥ T, Ht a d t → ¬ InB s (wd a d t)) ∨
      ∀ t ≥ T, Ht a d t → ¬ InB s (wd a d (t-1)) := by
  obtain ⟨T,h⟩ := split_fits C
  refine ⟨T,?_⟩
  by_contra! c
  obtain ⟨⟨t,ht,e,r⟩,u,hu,e',r'⟩ := c
  obtain ⟨⟨m,D,f,o⟩,-⟩ := h t ht e
  obtain ⟨-,n,F,f',b,b'⟩ := h u hu e'
  obtain ⟨v,hv⟩ := raise_two K C r r' f f' o b b'
  exact mx v hv

/-- Arbitrarily late, arbitrarily long runs of ages of the greatest rank. -/
theorem runs (K : Cons a d) (C : Chain a d) (h : ∃ i, InB s (wd a d i)) (n N : ℕ) :
    ∃ t ≥ N, ∀ i ≤ n, InB s (wd a d (t+i)) := by
  have ha : 3 ≤ a := by have := C.lo; omega
  have up {t n : ℕ} (h : ∀ i ≤ n, InB s (wd a d (t+i))) {p k : ℕ} (A : Age a d p k)
      (e : t+n ≤ p) : ∀ i ≤ n, InB s (wd a d (t+k+i)) := fun i hi => by
    have := rise ha A (show t+i ≤ p by omega) (h i hi)
    rwa [show t+i+k = t+k+i by omega] at this
  have some : ∃ t, ∀ i ≤ n, InB s (wd a d (t+i)) := by
    induction n with
    | zero =>
      obtain ⟨t,r⟩ := h
      exact ⟨t,fun i hi => by rwa [show t+i = t by omega]⟩
    | succ n ih =>
      obtain ⟨t,r⟩ := ih
      obtain ⟨k,A,B⟩ := K (t+n)
      refine ⟨t+k,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | lt
      · have := up r B le_rfl n le_rfl
        rwa [show t+(k+1)+n = t+k+(n+1) by omega] at this
      · exact up r A le_rfl i (by omega)
  obtain ⟨t,r⟩ := some
  obtain ⟨k,hk,A⟩ := C.far (t+n) N
  exact ⟨t+k,by omega,up r A le_rfl⟩

/-- Unbounded splits give arbitrarily late low ages. -/
theorem lows (K : Cons a d) (C : Chain a d) (mx : ∀ i, ¬ InB (s+1) (wd a d i))
    (unb : ∀ N, ∃ t ≥ N, Ht a d t) (N : ℕ) : ∃ t ≥ N, ¬ InB s (wd a d t) := by
  obtain ⟨T,h | h⟩ := offset K C mx
  · obtain ⟨t,l,e⟩ := unb (T+N)
    exact ⟨t,by omega,h t (by omega) e⟩
  · obtain ⟨t,l,e⟩ := unb (T+N+1)
    exact ⟨t-1,by omega,h t (by omega) e⟩

/-- With bounded splits every precise enough placement is exact. -/
theorem bounded (C : Chain a d) (no : ∀ t ≥ N, ¬ Ht a d t) :
    (∀ i y, Pl a d N i y → ∀ n, phs n a = phs n y) ∧ ∃ k > 0, HasAge a d k := by
  classical
  have ha : 3 ≤ a := by have := C.lo; omega
  have all (i y : ℕ) (h : Pl a d N i y) (n : ℕ) : phs n a = phs n y := by
    by_contra ne
    have ex : ∃ n, phs n a ≠ phs n y := ⟨n,ne⟩
    have big : N < Nat.find ex := by
      by_contra! c
      exact Nat.find_spec ex (truncBits c h.bits)
    have ay : a ≤ y := (Lmono ha (Nat.zero_le i)).trans h.lo
    have ny : a ≠ y := fun e => ne (by rw [e])
    refine no (Nat.find ex-1) (by omega) ⟨y-a,by omega,?_,?_,?_⟩
    · rw [show a+(y-a) = y by omega,show a+d+(y-a) = y+d by omega]; exact h.word
    · rw [show a+(y-a) = y by omega]
      exact not_not.mp (Nat.find_min ex (by omega))
    · rw [show a+(y-a) = y by omega,Nat.sub_add_cancel (by omega)]
      exact Nat.find_spec ex
  refine ⟨all,?_⟩
  obtain ⟨k,hk,y,h⟩ := C.far N 1
  exact ⟨k,hk,y,h.lo,h.hi,h.word,all k y h⟩

/-- Exact or unbounded. -/
theorem alternatives (K : Cons a d) (C : Chain a d) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) :
    ((∃ k > 0, HasAge a d k) ∧ ∃ N, ∀ i y, Pl a d N i y → ∀ n, phs n a = phs n y) ∨
    ((¬ ∃ k > 0, HasAge a d k) ∧ ∀ N, ∃ t ≥ N, Ht a d t) := by
  have ha : 3 ≤ a := by have := C.lo; omega
  by_cases unb : ∀ N, ∃ t ≥ N, Ht a d t
  · refine .inr ⟨fun ⟨k,k0,h⟩ => ?_,unb⟩
    obtain ⟨s,ex,mx⟩ := band_top C sm om
    obtain ⟨t,_,r⟩ := runs K C ex k 0
    have tail (n : ℕ) : InB s (wd a d (t+n)) := by
      induction n using Nat.strongRec with
      | ind n ih =>
        rcases Nat.lt_or_ge n k with e | e
        · exact r n e.le
        · have := rise ha (ofHas h (t+(n-k))) le_rfl (ih (n-k) (by omega))
          rwa [show t+(n-k)+k = t+n by omega] at this
    obtain ⟨u,hu,lo⟩ := lows K C mx unb t
    have := tail (u-t)
    rw [Nat.add_sub_of_le hu] at this
    exact lo this
  · push Not at unb
    obtain ⟨N,no⟩ := unb
    have := bounded C no
    exact .inl ⟨this.2,N,this.1⟩

/-- `m(p)`: the least positive age at precision `p`. -/
noncomputable def first (a d p : ℕ) := sInf {k | 0 < k ∧ Age a d p k}

/-- `s_G(p)`: the least positive age with another at distance at most `G` above it. -/
noncomputable def close (a d G p : ℕ) :=
  sInf {k | 0 < k ∧ ∃ e, 1 ≤ e ∧ e ≤ G ∧ Age a d p k ∧ Age a d p (k+e)}

lemma first_spec (C : Chain a d) (p : ℕ) : 0 < first a d p ∧ Age a d p (first a d p) := by
  obtain ⟨k,hk,h⟩ := C.far p 1
  exact Nat.sInf_mem (s := {k | 0 < k ∧ Age a d p k}) ⟨k,hk,h⟩

lemma close_spec (K : Cons a d) (C : Chain a d) (hG : 1 ≤ G) (p : ℕ) : 0 < close a d G p ∧
    ∃ e, 1 ≤ e ∧ e ≤ G ∧ Age a d p (close a d G p) ∧ Age a d p (close a d G p+e) := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨n,h,h'⟩ := K p
  obtain ⟨k,hk,A⟩ := C.far (p+(n+1)) 1
  exact Nat.sInf_mem
    (s := {k | 0 < k ∧ ∃ e, 1 ≤ e ∧ e ≤ G ∧ Age a d p k ∧ Age a d p (k+e)})
    ⟨n+k,by omega,1,le_rfl,hG,h.add ha (A.down (by omega)),by
      have := h'.add ha A
      rwa [show n+1+k = n+k+1 by omega] at this⟩

lemma first_le (h : 0 < i) (A : Age a d p i) : first a d p ≤ i := Nat.sInf_le ⟨h,A⟩

lemma close_le (h : 0 < i) (e1 : 1 ≤ m) (e2 : m ≤ G) (A : Age a d p i)
    (B : Age a d p (i+m)) : close a d G p ≤ i := Nat.sInf_le ⟨h,m,e1,e2,A,B⟩

lemma first_mono (C : Chain a d) (h : p ≤ q) : first a d p ≤ first a d q :=
  first_le (first_spec C q).1 ((first_spec C q).2.down h)

lemma first_le_close (K : Cons a d) (C : Chain a d) (hG : 1 ≤ G) (p : ℕ) :
    first a d p ≤ close a d G p := by
  obtain ⟨h,_,_,_,A,_⟩ := close_spec K C hG p
  exact first_le h A

lemma close_mono (K : Cons a d) (C : Chain a d) (hG : 1 ≤ G) (h : p ≤ q) :
    close a d G p ≤ close a d G q := by
  obtain ⟨h0,e,e1,e2,A,B⟩ := close_spec K C hG q
  exact close_le h0 e1 e2 (A.down h) (B.down h)

/-- A finite band has finitely many starts, so an age at all precisions is exact. -/
lemma exact_of_all (h : ∀ p, Age a d p i) : HasAge a d i := by
  classical
  by_contra no
  have ch (y : ℕ) : ∃ p, ¬ Pl a d p i y := by
    by_contra! c
    exact no ⟨y,(c 0).lo,(c 0).hi,(c 0).word,fun n => (c n).bits⟩
  choose f hf using ch
  obtain ⟨y,s⟩ := h ((Finset.range (R a d i+1)).sup f)
  have := s.hi
  exact hf y ⟨s.lo,s.hi,s.word,truncBits (Finset.le_sup (f := f)
    (Finset.mem_range.mpr (by omega))) s.bits⟩

lemma first_top (C : Chain a d) (no : ¬ ∃ k > 0, HasAge a d k) (N : ℕ) :
    ∃ p, N < first a d p := by
  classical
  have ch (k : ℕ) : ∃ p, 0 < k → ¬ Age a d p k := by
    by_contra! c
    exact no ⟨k,(c 0).1,exact_of_all fun p => (c p).2⟩
  choose f hf using ch
  refine ⟨(Finset.range (N+1)).sup f,?_⟩
  by_contra! c
  obtain ⟨h,A⟩ := first_spec C ((Finset.range (N+1)).sup f)
  exact hf _ h (A.down (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))))

/-- A strict increase of the first close pair needs a split. -/
theorem increase (K : Cons a d) (C : Chain a d) (hG : 1 ≤ G)
    (h : close a d G p < close a d G (p+1)) : Ht a d p := by
  have ha : 3 ≤ a := by have := C.lo; omega
  by_contra no
  have up {i : ℕ} (A : Age a d p i) : Age a d (p+1) i := by
    obtain ⟨y,s⟩ := A
    refine ⟨y,s.lo,s.hi,s.word,?_⟩
    by_contra ne
    have ay : a ≤ y := (Lmono ha (Nat.zero_le i)).trans s.lo
    have ny : a ≠ y := fun e => ne (by rw [e])
    exact no ⟨y-a,by omega,by rw [show a+(y-a) = y by omega,
      show a+d+(y-a) = y+d by omega]; exact s.word,by
      rw [show a+(y-a) = y by omega]; exact ⟨s.bits,ne⟩⟩
  obtain ⟨h0,e,e1,e2,A,B⟩ := close_spec K C hG p
  have := close_le h0 e1 e2 (up A) (up B)
  omega

/-- A sequence with infinitely many positive values has arbitrarily late places
that no value since a fixed place exceeds. -/
lemma records (f : ℕ → ℕ) (inf : ∀ N, ∃ t ≥ N, 0 < f t) :
    ∃ A, ∀ N, ∃ t ≥ N, 0 < f t ∧ ∀ u ≥ A, u < t → f u ≤ f t := by
  classical
  by_cases b : ∃ B A, ∀ t ≥ A, f t ≤ B
  · have spec := Nat.find_spec b
    obtain ⟨A,hA⟩ := spec
    cases e : Nat.find b with
    | zero =>
      obtain ⟨t,ht,p⟩ := inf A
      have := hA t ht
      omega
    | succ B =>
      rw [e] at hA
      have mn := Nat.find_min b (show B < Nat.find b by omega)
      push Not at mn
      refine ⟨A,fun N => ?_⟩
      obtain ⟨t,ht,p⟩ := mn (A+N)
      exact ⟨t,by omega,by omega,fun u hu _ => by have := hA u hu; omega⟩
  · push Not at b
    refine ⟨0,fun N => ?_⟩
    have ex : ∃ t, (Finset.range N).sup f < f t := by
      obtain ⟨t,_,h⟩ := b ((Finset.range N).sup f) 0
      exact ⟨t,h⟩
    have spec := Nat.find_spec ex
    refine ⟨Nat.find ex,?_,by omega,fun u _ hu => ?_⟩
    · by_contra! c
      have := Finset.le_sup (f := f) (Finset.mem_range.mpr c)
      omega
    · have := Nat.find_min ex hu
      omega

/-- `[t,u]` starts and ends low and has no block of `G` high ages. -/
structure Clus (H : ℕ → Prop) (G t u : ℕ) : Prop where
  le : t ≤ u
  lo : ¬ H t
  hi : ¬ H u
  gap : ∀ x ≥ t, x+G ≤ u+1 → ∃ y ≥ x, y < x+G ∧ ¬ H y

/-- The clusters needed below: none since the block start `A` is longer. -/
lemma clusters {H : ℕ → Prop} (low : ∀ N, ∃ t ≥ N, ¬ H t)
    (run : ∀ n N, ∃ t ≥ N, ∀ i ≤ n, H (t+i)) {G : ℕ} (hG : 1 ≤ G) :
    ∃ A, (∀ i < G, H (A+i)) ∧ ∀ N, ∃ t ≥ N, ∃ u, Clus H G t u ∧
      ∀ t' u', A ≤ t' → t' < t → Clus H G t' u' → u'-t' ≤ u-t := by
  classical
  have bd (t : ℕ) : ∃ B, ∀ u, Clus H G t u → u ≤ B := by
    obtain ⟨r,hr,h⟩ := run G t
    refine ⟨r+G,fun u c => ?_⟩
    by_contra! g
    obtain ⟨y,h1,h2,h3⟩ := c.gap r hr (by omega)
    have := h (y-r) (by omega)
    rw [Nat.add_sub_of_le h1] at this
    exact h3 this
  choose B hB using bd
  let f (t : ℕ) := ((Finset.range (B t+1)).filter (Clus H G t)).sup fun u => u-t+1
  have le {t u : ℕ} (c : Clus H G t u) : u-t+1 ≤ f t :=
    Finset.le_sup (f := fun u => u-t+1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hB t u c; omega),c⟩)
  have one {t : ℕ} (h : ¬ H t) : Clus H G t t :=
    ⟨le_rfl,h,h,fun x hx hx' => ⟨x,le_rfl,by omega,by rwa [show x = t by omega]⟩⟩
  obtain ⟨A,hA⟩ := records f fun N => by
    obtain ⟨t,ht,h⟩ := low N
    have := le (one h)
    exact ⟨t,ht,by omega⟩
  obtain ⟨A',l,run'⟩ := run G A
  refine ⟨A',fun i hi => run' i hi.le,fun N => ?_⟩
  obtain ⟨t,ht,p,h⟩ := hA N
  have ne : ((Finset.range (B t+1)).filter (Clus H G t)).Nonempty := by
    by_contra c
    rw [Finset.not_nonempty_iff_eq_empty] at c
    have : f t = 0 := by change Finset.sup _ _ = 0; rw [c]; rfl
    omega
  obtain ⟨u,hu,e⟩ := Finset.exists_mem_eq_sup _ ne fun u => u-t+1
  refine ⟨t,ht,u,(Finset.mem_filter.mp hu).2,fun t' u' h1 h2 c => ?_⟩
  have k1 := le c
  have k2 := h t' (by omega) h2
  have k3 : f t = u-t+1 := e
  omega

/-- The jumps: the first close pair of occupied ages moves by almost `p`. -/
theorem jumps (K : Cons a d) (C : Chain a d) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) (unb : ∀ N, ∃ t ≥ N, Ht a d t) (hG : 1 ≤ G) :
    ∃ A, ∀ N, ∃ p ≥ N, close a d G p+(p+1) ≤ close a d G (p+1)+A := by
  classical
  have ha : 3 ≤ a := by have := C.lo; omega
  have no : ¬ ∃ k > 0, HasAge a d k := by
    rcases alternatives K C sm om with ⟨-,M,h⟩ | h
    · obtain ⟨T,hT⟩ := cover ha C.grow d
      obtain ⟨T',hT'⟩ := split_late a T
      obtain ⟨t,ht,D,_,w,sp⟩ := unb (M+T')
      obtain ⟨i,l,r⟩ := hT (a+D) ((hT' t (by omega) D sp).trans (Nat.le_add_left _ _))
      exact (sp.2 (h i (a+D) ⟨l,r,by rw [w,show a+d+D = a+D+d by omega],
        truncBits (show M ≤ t by omega) sp.1⟩ _)).elim
    · exact h.1
  obtain ⟨s,ex,mx⟩ := band_top C sm om
  obtain ⟨A,block,cl⟩ := clusters (H := fun i => InB s (wd a d i)) (lows K C mx unb)
    (runs K C ex) hG
  refine ⟨A,fun N => ?_⟩
  obtain ⟨t,ht,u,c,mxc⟩ := cl (A+G+close a d G (N+A+G))
  have top : ∃ p, t-A-G < close a d G p := by
    obtain ⟨p,h⟩ := first_top C no (t-A-G)
    exact ⟨p,h.trans_le (first_le_close K C hG p)⟩
  have big : N+A+G < Nat.find top := by
    by_contra! h
    have := close_mono K C hG h
    have := Nat.find_spec top
    omega
  obtain ⟨p,hp⟩ : ∃ p, Nat.find top = p+1 := ⟨Nat.find top-1,by omega⟩
  have hi := Nat.find_spec top
  have lo := Nat.find_min top (show p < Nat.find top by omega)
  rw [hp] at hi big
  push Not at lo
  refine ⟨p,by omega,?_⟩
  obtain ⟨_,_,_,_,a1,_⟩ := close_spec K C hG (p+1)
  obtain ⟨_,e,e1,e2,b1,b2⟩ := close_spec K C hG p
  generalize close a d G (p+1) = z at *
  generalize close a d G p = b at *
  have far : u < A+z := by
    by_contra! le
    have high (i : ℕ) (h1 : A+z ≤ i) (h2 : i < A+z+G) : InB s (wd a d i) := by
      have := rise ha a1 (show i-z ≤ p+1 by omega) (by
        have := block (i-z-A) (by omega)
        rwa [show A+(i-z-A) = i-z by omega] at this)
      rwa [show i-z+z = i by omega] at this
    rcases le_or_gt (A+z) t with h | h
    · exact c.lo (high t h (by omega))
    · rcases Nat.lt_or_ge u (A+z+G) with h' | h'
      · exact c.hi (high u le h')
      · obtain ⟨y,y1,y2,y3⟩ := c.gap (A+z) h.le (by omega)
        exact y3 (high y y1 y2)
  have tu := c.le
  have near : p+b < u := by
    by_contra! le
    have pull {i k : ℕ} (h : ¬ InB s (wd a d i)) (A : Age a d p k) (ki : k ≤ i)
        (ip : i ≤ p+k) : ¬ InB s (wd a d (i-k)) := fun r => by
      have := rise ha A (show i-k ≤ p by omega) r
      rw [Nat.sub_add_cancel ki] at this
      exact h this
    have new : Clus (fun i => InB s (wd a d i)) G (t-(b+e)) (u-b) := by
      refine ⟨by omega,pull c.lo b2 (by omega) (by omega),pull c.hi b1 (by omega) (by omega),
        fun x hx hx' => ?_⟩
      have use {i k : ℕ} (h : ¬ InB s (wd a d i)) (B : Age a d p k) (ip : i ≤ p+k)
          (h1 : x+k ≤ i) (h2 : i < x+k+G) :
          ∃ y ≥ x, y < x+G ∧ ¬ InB s (wd a d y) :=
        ⟨i-k,by omega,by omega,pull h B (by omega) ip⟩
      by_cases g1 : x+(b+e)+G ≤ u+1
      · obtain ⟨y,y1,y2,y3⟩ := c.gap (x+(b+e)) (by omega) g1
        exact use y3 b2 (by omega) y1 y2
      by_cases g2 : t ≤ x+b
      · obtain ⟨y,y1,y2,y3⟩ := c.gap (x+b) g2 (by omega)
        exact use y3 b1 (by omega) y1 y2
      by_cases g3 : t < x+b+G
      · exact use c.lo b1 (by omega) (by omega) g3
      · exact use c.hi b2 (by omega) (by omega) (by omega)
    have := mxc _ _ (by omega) (by omega) new
    omega
  omega

#print axioms jumps
#print axioms alternatives
#print axioms increase
end Kol.Band
