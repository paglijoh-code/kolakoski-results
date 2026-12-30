import BandReverse
import KolakoskiCore.DZCentre

/-! Reversing a seed with at most one exact placement per band
(results/returns/sparse-reversal). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
variable {a b c d e g h i j k m n p p₀ q r s t u v x y z A B U V D : ℕ} {W Z : List Bool}

/-- The hypotheses of the note, without the exclusion at cut 3 (`Cut3`): a seed
`[a,a+d]`, growing overlaps, every later placement at precision `p₀` exact, some
positive exact age, at most one exact placement in each band. -/
structure Sparse (a d p₀ : ℕ) : Prop where
  lo : 4 ≤ a
  short : d ≤ 1
  grow : Growing a d
  prec : 1 ≤ p₀
  exact : ∀ x > a, seg a (a+d) = seg x (x+d) → phs p₀ a = phs p₀ x → ∀ p, phs p a = phs p x
  some : ∃ k > 0, HasAge a d k
  uni : Unique a d

/-- The recurrent language is closed under reversal. -/
def RevClosed := ∀ W, Rec W → Rec W.reverse

lemma place_iff : Place a d i y ↔ Ex a d i y :=
  ⟨fun h p => ⟨h.lo,h.hi,h.word,h.bits p⟩,fun h => ⟨(h 0).lo,(h 0).hi,(h 0).word,fun p => (h p).bits⟩⟩

lemma cut3_iff' : Cut3 ↔ ¬ Supply 3 3 := by
  constructor
  · rintro ⟨p,h⟩ s
    obtain ⟨D,t⟩ := s p
    exact h (3+D) (by have := t.pos; omega) t.bits.symm
  · intro h
    unfold Supply at h
    push Not at h
    obtain ⟨p,h⟩ := h
    refine ⟨p,fun y hy e => h ⟨y-3,by omega,by rw [seg_self,seg_self],?_⟩⟩
    rw [show 3+(y-3) = y by omega,e]

variable (S : Sparse a d p₀)
include S

lemma Sparse.three : 3 ≤ a := by have := S.lo; omega

/-- The gcd of the positive exact ages; every multiple of it is an exact age. -/
theorem Sparse.ages (G : AgeGcd a d g) : 0 < g ∧ ∀ i, HasAge a d i ↔ g ∣ i := by
  obtain ⟨h,_,e⟩ := allAges S.three S.uni S.grow S.some G
  exact ⟨h,e⟩

lemma Sparse.up (h : Pl a d p₀ k x) : Place a d k x := by
  have := LL S.three k
  have := h.lo
  refine ⟨h.lo,h.hi,h.word,?_⟩
  rcases Nat.eq_or_lt_of_le (show a ≤ x by omega) with e | lt
  · subst e; exact fun _ => rfl
  · exact S.exact x lt h.word h.bits

theorem Sparse.chain : Chain a d := by
  refine ⟨S.lo,S.short,fun q N => ?_,S.grow⟩
  obtain ⟨k,hk,A⟩ := S.some
  obtain ⟨n,hn,x,h⟩ := Ages.late S.three hk A (N+1)
  have := LL S.three n
  have := h.lo
  have e : a+(x-a) = x := by omega
  refine ⟨x-a,by omega,by omega,?_,?_⟩
  · rw [e,show a+d+(x-a) = x+d by omega]; exact h.word
  · rw [e]; exact h.bits q

/-- Bands of one class: the earlier one moves into the later one, exactly. -/
lemma Sparse.move (G : AgeGcd a d g) (le : n ≤ m) (e : n ≡ m [MOD g]) :
    ∃ D, ∀ q, Fit a d q n m D := by
  obtain ⟨y,h⟩ := ((S.ages G).2 (m-n)).mpr ((Nat.modEq_iff_dvd' le).mp e)
  obtain ⟨D,_,f⟩ := (place_iff.mp h).move S.three n
  rw [Nat.add_sub_of_le le] at f
  exact ⟨D,f⟩

lemma Sparse.cls (G : AgeGcd a d g) : Cls a d g := by
  refine ⟨(S.ages G).1,⟨p₀,fun i ⟨y,h⟩ => ((S.ages G).2 i).mp ⟨y,S.up h⟩⟩,fun q i j e => ?_⟩
  have st (n : ℕ) : Fit a d q n n 0 :=
    ⟨.zero _ _ _,Nat.le_refl _,Nat.le_refl _⟩
  rcases le_total i j with le | le
  · obtain ⟨D,f⟩ := S.move G le e
    exact ⟨j,D,0,f q,st j⟩
  · obtain ⟨D,f⟩ := S.move G le e.symm
    exact ⟨i,0,D,st i,f q⟩

/-- A high band occurs in another band only in its own class. -/
lemma Sparse.mark (G : AgeGcd a d g) (hi : p₀ ≤ i) (h : In a d n (wd a d i)) :
    i ≤ n ∧ n ≡ i [MOD g] := by
  obtain ⟨c,l,r,w⟩ := h
  rw [Band.wd,length_seg] at r w
  obtain ⟨le,D,_,f⟩ := occ S.three l r w
  obtain ⟨k,rfl,y,s,_⟩ := f.age S.three
  have := ((S.ages G).2 k).mp ⟨y,S.up ⟨s.lo,s.hi,s.word,truncBits (by omega) s.bits⟩⟩
  exact ⟨le,((Nat.modEq_zero_iff_dvd).mpr this).add_left i⟩

/-- A high band occurs at most once in any band. -/
lemma Sparse.once (hi : p₀ ≤ i) (l : L a n ≤ c) (r : c+(R a d i-L a i) ≤ R a d n)
    (w : seg c (c+(R a d i-L a i)) = wd a d i) (l' : L a n ≤ e)
    (r' : e+(R a d i-L a i) ≤ R a d n) (w' : seg e (e+(R a d i-L a i)) = wd a d i) : c = e := by
  obtain ⟨_,D,hc,f⟩ := occ S.three l r w
  obtain ⟨_,E,he,f'⟩ := occ S.three l' r' w'
  obtain ⟨k,h1,y,s,hy⟩ := f.age S.three
  obtain ⟨k',h2,z,t,hz⟩ := f'.age S.three
  obtain rfl : k = k' := by omega
  have := S.uni (S.up ⟨s.lo,s.hi,s.word,truncBits (by omega) s.bits⟩)
    (S.up ⟨t.lo,t.hi,t.word,truncBits (by omega) t.bits⟩)
  subst this
  omega

lemma Sparse.rel (R : RevClosed) (i : ℕ) : ∃ n, Rel a d i n :=
  (rec_in S.chain).mp (R _ ((rec_in S.chain).mpr ⟨i,self_in a d i⟩))

omit S in
lemma Rel.le (ha : 4 ≤ a) (h : Rel a d i n) : i ≤ n := by
  obtain ⟨k,_,e,_⟩ := h.decode ha
  omega

omit S in
lemma Rel.flip (h : Rel a d i n) : wd a d i <:+: (wd a d n).reverse := by
  have := List.reverse_infix.mpr h.infix
  rwa [List.reverse_reverse] at this

/-- Reversal acts on the classes of high bands. -/
lemma Sparse.act (G : AgeGcd a d g) (R : RevClosed) (hi : p₀ ≤ i) (hj : p₀ ≤ j)
    (e : i ≡ j [MOD g]) (h : Rel a d i n) (h' : Rel a d j m) : n ≡ m [MOD g] := by
  have a4 := S.lo
  obtain ⟨q,hq⟩ := S.rel R n
  obtain ⟨q',hq'⟩ := S.rel R m
  have e1 := (S.mark G hi (hq.sub h.flip)).2
  have e2 := (S.mark G hj (hq'.sub h'.flip)).2
  obtain ⟨I,hI,eI⟩ := high (S.ages G).1 i (q+q')
  obtain ⟨z,hz⟩ := S.rel R I
  obtain ⟨D,f⟩ := S.move G (show q ≤ I by omega) (e1.trans eI)
  obtain ⟨D',f'⟩ := S.move G (show q' ≤ I by omega) ((e2.trans e.symm).trans eI)
  have k (t : ℕ) (w : In a d I (wd a d t).reverse) : In a d z (wd a d t) := by
    have := List.reverse_infix.mpr w.infix
    rw [List.reverse_reverse] at this
    exact hz.sub this
  have a1 := (S.mark G (hi.trans (h.le a4)) (k n (hq.fit (f 0)))).2
  have a2 := (S.mark G (hj.trans (h'.le a4)) (k m (hq'.fit (f' 0)))).2
  exact a1.symm.trans a2

/-- Reversal adds a constant `h` with `2h ≡ 0` to every high class. -/
lemma Sparse.const (G : AgeGcd a d g) (R : RevClosed) : ∃ h, h+h ≡ 0 [MOD g] ∧
    (∀ k u, InR a d p₀ k u → k ≡ h [MOD g]) ∧
    ∀ i ≥ p₀, ∀ n, Rel a d i n → n ≡ i+h [MOD g] := by
  have a4 := S.lo
  obtain ⟨n,hn⟩ := S.rel R p₀
  obtain ⟨h,_,rfl,_⟩ := hn.decode a4
  have c1 (k u : ℕ) (H : InR a d p₀ k u) : k ≡ h [MOD g] :=
    Nat.ModEq.add_left_cancel' p₀ (S.act G R le_rfl le_rfl rfl (H.rel S.three) hn)
  have c2 (i : ℕ) (hi : i ≥ p₀) (n : ℕ) (H : Rel a d i n) : n ≡ i+h [MOD g] := by
    obtain ⟨k,u,rfl,s⟩ := H.decode a4
    exact (c1 k u (s.down hi)).add_left i
  refine ⟨h,?_,c1,c2⟩
  obtain ⟨q,hq⟩ := S.rel R (p₀+h)
  have e1 := (S.mark G le_rfl (hq.sub hn.flip)).2
  have e2 := c2 _ (by omega) _ hq
  apply Nat.ModEq.add_left_cancel' p₀
  rw [← Nat.add_assoc]
  exact e2.symm.trans e1

/-- A band reversed into a band of its own class gives a palindrome around it. -/
lemma Sparse.palin (hi : p₀ ≤ i) (h : In a d n (wd a d i)) (h1 : Rel a d i n)
    (h2 : In a d m (wd a d n)) (h3 : Rel a d n m) :
    ∃ W, In a d m W ∧ i ≤ W.length ∧ W.reverse = W := by
  have o := LR a d n
  have oi := LR a d i
  have wi : i ≤ R a d i-L a i := by
    clear hi h h1 h2 h3 oi
    induction i with
    | zero => omega
    | succ i ih => have := width (d := d) S.three i; omega
  obtain ⟨c,l,r,w⟩ := h
  obtain ⟨c',l',r',w'⟩ := h1
  obtain ⟨A,lA,rA,wA⟩ := h2
  obtain ⟨e,le,re,we⟩ := h3
  rw [List.length_reverse,Band.wd,length_seg] at r' w'
  rw [Band.wd,length_seg] at r w
  rw [List.length_reverse,Band.wd,length_seg] at re we
  rw [Band.wd,length_seg] at rA wA
  set l0 := R a d i-L a i with hl0
  set n0 := R a d n-L a n with hn0
  change _ = (seg (L a n) (R a d n)).reverse at we
  change _ = seg (L a n) (R a d n) at wA
  -- the shift of band `n`
  have sh : Sh 0 (L a n) (R a d n) (A-L a n+0) ∨ A < L a n := by
    rcases Nat.lt_or_ge A (L a n) with c | c
    · exact .inr c
    · refine .inl ⟨?_,rfl⟩
      rw [show L a n+(A-L a n+0) = A by omega,show R a d n+(A-L a n+0) = A+n0 by omega,wA]
  have hA : L a n ≤ A := by
    have := (occ S.three lA rA wA).2
    obtain ⟨D,h,_⟩ := this
    omega
  have sh : Sh 0 (L a n) (R a d n) (A-L a n) := sh.resolve_right (by omega)
  have p1 := (sh.inner l (Nat.le_add_right c l0) r).word
  rw [w] at p1
  have p2 := mirror_part we (Nat.le_add_right e n0) l' (Nat.le_add_right c' l0) r'
  rw [w',List.reverse_reverse] at p2
  have eq : c+(A-L a n) = e+R a d n-(c'+l0) := by
    apply S.once hi (n := m) (by omega)
    · rw [← hl0]; omega
    · rw [← hl0,show c+(A-L a n)+l0 = c+l0+(A-L a n) by omega]; exact p1.symm
    · omega
    · rw [← hl0]; omega
    · rw [← hl0,show e+R a d n-(c'+l0)+l0 = e+R a d n-c' by omega]; exact p2
  -- the reflected copy read against the shifted copy
  have we' : seg e (e+n0) = (seg A (A+n0)).reverse := by rw [we,wA]
  have key := mirror_part we' (Nat.le_add_right e n0) (x := max A e)
    (y := e+(A+n0)-max A e) (le_max_left _ _) (by omega) (by omega)
  rw [show e+(A+n0)-(e+(A+n0)-max A e) = max A e by omega] at key
  have len : max A e+(seg (max A e) (e+(A+n0)-max A e)).length = e+(A+n0)-max A e := by
    rw [length_seg]; omega
  refine ⟨seg (max A e) (e+(A+n0)-max A e),⟨max A e,by omega,by rw [len]; omega,by rw [len]⟩,?_,
    key.symm⟩
  rw [length_seg]
  omega

/-- Palindromes of every length make every prefix of `K` recur, against `Cut3`. -/
lemma Sparse.no_pal (G : AgeGcd a d g)
    (pal : ∀ N, ∃ W, Lang a d g 3 W ∧ N ≤ W.length ∧ W.reverse = W) : ¬ Cut3 := by
  have C := S.chain
  have H := S.cls G
  have T1 (r : ℕ) : DZ.T (Ys C H (r+1)) = Ys C H r := by
    apply Subtype.ext
    have e : (DZ.T (Ys C H (r+1))).1 = OM.DA (Y a d g (r+1)) :=
      FS.image_eq_DA (Ys C H (r+1)).2.noTri (Ys C H (r+1)).2.inv
    exact e.trans (reads C H r)
  have T3 : DZ.T^[3] (Ys C H 3) = Ys C H 0 := by
    simp only [Function.iterate_succ_apply,Function.iterate_zero,id]
    rw [T1,T1,T1]
  have kz := DZ.Ray.Kz_mem_T3 (Z := Ys C H 3) (.inl fun N => by
    obtain ⟨W,h1,h2,h3⟩ := pal N
    exact ⟨W,(lang_Y C H).mpr h1,h2,h3⟩)
  rw [T3] at kz
  have rc := Y_sub C kz
  rw [cut3_iff',not_not]
  intro p
  suffices h : Late p 3 3 by
    obtain ⟨D,_,s⟩ := h 0
    exact ⟨D,s⟩
  have o := iter_order (le_refl 3) p
  have h0 : Late 0 (left^[p] 3) (right^[p] 3) := by
    intro N
    have w := rc (left^[p] 3) (right^[p] 3-left^[p] 3) (N+left^[p] 3+1)
    obtain ⟨c,hc,w⟩ := w
    have e : TT.wd FG.Kz (left^[p] 3) (right^[p] 3-left^[p] 3) =
        seg (left^[p] 3) (right^[p] 3) := by
      rw [show right^[p] 3 = left^[p] 3+(right^[p] 3-left^[p] 3) by omega,← TT.ofFn_k,TT.wd,
        Nat.add_sub_cancel_left]
      congr 1
    rw [TT.length_wd,e] at w
    have e1 : left^[p] 3+(c-left^[p] 3) = c := by omega
    exact ⟨c-left^[p] 3,by omega,by omega,by
      rw [e1,show right^[p] 3+(c-left^[p] 3) = c+(right^[p] 3-left^[p] 3) by omega]
      exact w.symm,rfl⟩
  have down (n : ℕ) : ∀ q, Late q (left^[n] 3) (right^[n] 3) → Late (q+n) 3 3 := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro q h
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
      have := grows (le_refl 3) n
      have := ih (q+1) (h.decodeAt (by omega) (iter_order le_rfl n)
        (by
          change P (left^[n] 3)-1 < _
          have := le_P (left^[n] 3)
          omega) (Nat.lt_succ_self _))
      rwa [show q+(n+1) = q+1+n by omega]
  have := down p 0 h0
  rwa [Nat.zero_add] at this

#print axioms Sparse.no_pal
end Kol.Band
