import BandSparse
import BandSplit

/-! The sparse reversal theorem and its finite witness
(results/returns/sparse-reversal). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
variable {a b c d e g h i j k m n p p₀ q r s t u v x y z A B U V D : ℕ} {W Z : List Bool}

lemma InR.fit (h : InR a d p k u) (f : ∀ q, Fit a d q k n D) :
    InR a d p n (u+D) ∧ ∀ q, phs q (u+D+d) = phs q (u+d) := by
  have h1 := h.lo
  have h2 := h.hi
  have f1 := (f 0).lo
  have f2 := (f 0).hi
  have b (q : ℕ) : phs q (u+D+d) = phs q (u+d) := by
    have := ((f q).sh.inner (show L a k ≤ u+d by omega) le_rfl h.hi).bits
    rw [show u+D+d = u+d+D by omega]
    exact this.symm
  obtain ⟨w,m⟩ := rev_iff.mp h.rev
  refine ⟨⟨by omega,by omega,rev_iff.mpr ⟨?_,by rw [b,m]⟩⟩,b⟩
  rw [← w,show u+D+d = u+d+D by omega]
  exact ((f 0).sh.inner h1 (Nat.le_add_right u d) h2).word.symm

variable (S : Sparse a d p₀)
include S

/-- The added constant is not zero. -/
lemma Sparse.shift_ne (G : AgeGcd a d g) (K : Cut3) (R : RevClosed)
    (c : ∀ i ≥ p₀, ∀ n, Rel a d i n → n ≡ i+h [MOD g]) : ¬ g ∣ h := by
  intro gh
  have c' (i : ℕ) (hi : i ≥ p₀) (n : ℕ) (H : Rel a d i n) : i ≡ n [MOD g] :=
    ((c i hi n H).trans (((Nat.modEq_zero_iff_dvd).mpr gh).add_left i)).symm
  refine S.no_pal G (fun N => ?_) K
  obtain ⟨i,hi,e⟩ := high (S.ages G).1 3 (N+p₀)
  obtain ⟨n,hn⟩ := S.rel R i
  obtain ⟨m,hm⟩ := S.rel R n
  have e1 := c' i (by omega) n hn
  have ln := hn.le S.lo
  have e2 := c' n (by omega) m hm
  obtain ⟨D,f⟩ := S.move G ln e1
  obtain ⟨D',f'⟩ := S.move G (hm.le S.lo) e2
  obtain ⟨W,w1,w2,w3⟩ := S.palin (by omega) ((self_in a d i).fit (f 0)) hn
    ((self_in a d n).fit (f' 0)) hm
  exact ⟨W,lang_in.mpr ⟨m,((e.trans e1).trans e2).symm,w1⟩,by omega,w3⟩

/-- At most one precise reverse placement lies in a band. -/
lemma Sparse.once_rev (R : RevClosed) (h : InR a d p₀ k u) (h' : InR a d p₀ k v) : u = v := by
  have ha := S.three
  have key {u : ℕ} (h : InR a d p₀ k u) : L a (p₀+k) ≤ left^[p₀] u ∧
      left^[p₀] u+(Ages.R a d p₀-L a p₀) ≤ Ages.R a d (p₀+k) ∧
      seg (left^[p₀] u) (left^[p₀] u+(Ages.R a d p₀-L a p₀)) = (Band.wd a d p₀).reverse := by
    have h0 := h
    rw [← Nat.zero_add p₀] at h0
    obtain ⟨h1,h2,h3⟩ := h0.up ha
    have := rev_len h1
    have o := iter_order (Nat.le_add_right u d) p₀
    have e : left^[p₀] u+(Ages.R a d p₀-L a p₀) = right^[p₀] (u+d) := by omega
    exact ⟨h2,by rw [e]; exact h3,by rw [e]; exact h1.word⟩
  obtain ⟨l,r,w⟩ := key h
  obtain ⟨l',r',w'⟩ := key h'
  obtain ⟨n,c,lc,rc,wc⟩ := S.rel R (p₀+k)
  have o := LR a d (p₀+k)
  rw [List.length_reverse,Band.wd,length_seg] at rc wc
  have p1 := mirror_part wc (Nat.le_add_right c _) l (Nat.le_add_right _ _) r
  have p2 := mirror_part wc (Nat.le_add_right c _) l' (Nat.le_add_right _ _) r'
  rw [w,List.reverse_reverse] at p1
  rw [w',List.reverse_reverse] at p2
  have eq := S.once le_rfl (n := n)
    (c := c+Ages.R a d (p₀+k)-(left^[p₀] u+(Ages.R a d p₀-L a p₀)))
    (e := c+Ages.R a d (p₀+k)-(left^[p₀] v+(Ages.R a d p₀-L a p₀)))
    (by omega) (by omega)
    (by rw [show c+Ages.R a d (p₀+k)-(left^[p₀] u+(Ages.R a d p₀-L a p₀))+(Ages.R a d p₀-L a p₀) =
          c+Ages.R a d (p₀+k)-left^[p₀] u by omega]; exact p1)
    (by omega) (by omega)
    (by rw [show c+Ages.R a d (p₀+k)-(left^[p₀] v+(Ages.R a d p₀-L a p₀))+(Ages.R a d p₀-L a p₀) =
          c+Ages.R a d (p₀+k)-left^[p₀] v by omega]; exact p2)
  have eq : left^[p₀] u = left^[p₀] v := by omega
  have lk := LL ha k
  have := h.lo
  have := h'.lo
  exact (leL (n := p₀) (by omega) eq.le).antisymm (leL (n := p₀) (by omega) eq.ge)

/-- Under closure a precise reverse placement inside a band is exact. -/
lemma Sparse.exact_rev (G : AgeGcd a d g) (R : RevClosed) (h : InR a d p₀ k u) (p : ℕ) :
    InR a d p k u := by
  obtain ⟨c,_,c1,_⟩ := S.const G R
  obtain ⟨n,hn⟩ := S.rel R (p+p₀)
  obtain ⟨l,v,_,H⟩ := hn.decode S.lo
  have e1 := c1 _ _ h
  have e2 := c1 _ _ (H.down (by omega))
  obtain ⟨M,hM,eM⟩ := high (S.ages G).1 k (k+l)
  obtain ⟨D,f⟩ := S.move G (show k ≤ M by omega) eM
  obtain ⟨E,f'⟩ := S.move G (show l ≤ M by omega) ((e2.trans e1.symm).trans eM)
  obtain ⟨a1,a2⟩ := h.fit f
  obtain ⟨b1,b2⟩ := (H.down (show p₀ ≤ p+p₀ by omega)).fit f'
  have eq := S.once_rev R a1 b1
  obtain ⟨_,m⟩ := rev_iff.mp (H.down (show p ≤ p+p₀ by omega)).rev
  refine ⟨h.lo,h.hi,rev_iff.mpr ⟨(rev_iff.mp h.rev).1,?_⟩⟩
  rw [← a2 p,eq,b2 p,m]

/-- Closure is the same as arbitrarily precise reverse placements after the seed. -/
theorem Sparse.closed_iff (G : AgeGcd a d g) :
    RevClosed ↔ ∀ p, ∃ u > a, Rev a d p u := by
  have ha := S.three
  constructor
  · intro R p
    have w := R _ ((rec_in S.chain).mpr ⟨p,self_in a d p⟩)
    obtain ⟨M,hM⟩ := cover ha S.grow (Ages.R a d p-L a p)
    obtain ⟨c,hc,w⟩ := w (M+L a p+1)
    rw [List.length_reverse,Band.wd,length_seg] at w
    obtain ⟨n,l,r⟩ := hM c (by omega)
    obtain ⟨k,u,_,e,h⟩ := rev_at S.lo l r w
    refine ⟨u,?_,h.rev⟩
    by_contra! ua
    have : left^[p] u ≤ left^[p] a := lm.iterate p ua
    change left^[p] u ≤ L a p at this
    omega
  · intro h W w
    obtain ⟨j,hj⟩ := (rec_in S.chain).mp w
    intro N
    obtain ⟨t,ht,et⟩ := high (S.ages G).1 j (N+j)
    obtain ⟨D,f⟩ := S.move G (show j ≤ t by omega) et
    have ht' := hj.fit (f 0)
    obtain ⟨u,ua,s⟩ := h t
    unfold Rev at s
    rw [← Nat.zero_add t] at s
    have s1 := (climb ha (Nat.le_add_right a d) (by omega) (Nat.le_add_right u d)).mp s
    have g1 := grows (show 3 ≤ u by omega) t
    have sub := List.reverse_infix.mpr ht'.infix
    have wo : seg (left^[t] u) (right^[t] (u+d)) = (wd a d t).reverse := s1.word
    have o := iter_order (Nat.le_add_right u d) t
    have len := congrArg List.length wo
    rw [length_seg] at len
    obtain ⟨e,h1,_,h3⟩ := sub_at (c := left^[t] u) (W := (wd a d t).reverse) (by
      rw [← len,Nat.add_sub_of_le o]; exact wo) sub
    exact ⟨e,by omega,h3⟩

/-- **The sparse reversal theorem.** `g` is the gcd of the positive exact ages.
Bounded precision of the reverse placements after the seed means that the reversal of
some recurrent word is not recurrent. Otherwise `g` is even, precise reverse
placements after the seed are exact, and in bands they have ages congruent to `g/2`,
at most one per band and exactly one in every high band of that class. -/
theorem sparse_reversal (K : Cut3) (G : AgeGcd a d g) :
    ((∃ p, ∀ u > a, ¬ Rev a d p u) ↔ ∃ W, Rec W ∧ ¬ Rec W.reverse) ∧
    (RevClosed → 2 ∣ g ∧
      (∃ p, ∀ u > a, Rev a d p u → ∀ q, Rev a d q u) ∧
      (∀ k u, InR a d p₀ k u → k ≡ g/2 [MOD g]) ∧
      (∀ k u v, InR a d p₀ k u → InR a d p₀ k v → u = v) ∧
      ∃ N, ∀ k ≥ N, k ≡ g/2 [MOD g] → ∃! u, ∀ q, InR a d q k u) := by
  classical
  constructor
  · have := S.closed_iff G
    rw [← not_iff_not]
    unfold RevClosed at this
    push Not
    exact this.symm
  intro R
  obtain ⟨h,h2,c1,c2⟩ := S.const G R
  have ne := S.shift_ne G K R c2
  have g0 := (S.ages G).1
  obtain ⟨t,ht⟩ := (Nat.modEq_zero_iff_dvd).mp h2
  have r0 : 0 < h%g := Nat.pos_of_ne_zero fun z => ne (Nat.dvd_of_mod_eq_zero z)
  have r1 := Nat.mod_lt h g0
  have half : g = 2*(h%g) := by
    have e : h%g+h%g ≡ 0 [MOD g] := ((Nat.mod_modEq h g).add (Nat.mod_modEq h g)).trans h2
    obtain ⟨s,hs⟩ := (Nat.modEq_zero_iff_dvd).mp e
    have : s = 1 := by
      rcases s with _ | _ | s
      · omega
      · rfl
      · have : g*(s+1+1) = g*s+2*g := by ring
        omega
    subst this
    omega
  have hh : h ≡ g/2 [MOD g] := by
    rw [show g/2 = h%g by omega]; exact (Nat.mod_modEq h g).symm
  refine ⟨⟨_,half⟩,?_,fun k u H => (c1 k u H).trans hh,fun k u v => S.once_rev R,?_⟩
  · obtain ⟨M,hM⟩ := cover S.three S.grow d
    have ch (u : ℕ) : ∃ p, Rev a d p u → ∀ q, Rev a d q u := by
      by_cases c : ∀ q, Rev a d q u
      · exact ⟨0,fun _ => c⟩
      · push Not at c
        obtain ⟨p,hp⟩ := c
        exact ⟨p,fun h => (hp h).elim⟩
    choose f hf using ch
    refine ⟨p₀+(Finset.range M).sup f,fun u ua H => ?_⟩
    rcases Nat.lt_or_ge u M with lt | ge
    · exact hf u (truncate H (((Finset.le_sup (f := f) (Finset.mem_range.mpr lt))).trans
        (Nat.le_add_left _ _)))
    · obtain ⟨i,l,r⟩ := hM u ge
      exact fun q => (S.exact_rev G R ⟨l,r,truncate H (Nat.le_add_right _ _)⟩ q).rev
  · obtain ⟨n,hn⟩ := S.rel R p₀
    obtain ⟨k₀,u,_,H⟩ := hn.decode S.lo
    refine ⟨k₀,fun k hk e => ?_⟩
    obtain ⟨D,f⟩ := S.move G hk (((c1 _ _ H).trans hh).trans e.symm)
    exact ⟨u+D,fun q => ((S.exact_rev G R H q).fit f).1,
      fun v hv => S.once_rev R (hv p₀) (H.fit f).1⟩

/-- The two cases exclude each other and one of them holds. -/
theorem sparse_cases (G : AgeGcd a d g) :
    ((∃ p, ∀ u > a, ¬ Rev a d p u) ∧ ¬ RevClosed) ∨
      (RevClosed ∧ ¬ ∃ p, ∀ u > a, ¬ Rev a d p u) := by
  have := S.closed_iff G
  by_cases R : RevClosed
  · refine .inr ⟨R,fun ⟨p,h⟩ => ?_⟩
    obtain ⟨u,hu,H⟩ := this.mp R p
    exact h u hu H
  · refine .inl ⟨?_,R⟩
    rw [this] at R
    push Not at R
    exact R

/-- An odd `g` bounds the precision of reverse placements after the seed. -/
theorem sparse_odd (K : Cut3) (G : AgeGcd a d g) (o : ¬ 2 ∣ g) :
    ∃ p, ∀ u > a, ¬ Rev a d p u := by
  rcases sparse_cases S G with h | h
  · exact h.1
  · exact (o ((sparse_reversal S K G).2 h.1).1).elim

/-- A reverse placement in band `k` through `t ≥ k+p₀` bits gains `k` bits. -/
lemma Sparse.double (hk : 0 < k) (ht : k+p₀ ≤ t) (h : InR a d t k u) : InR a d (t+k) k u := by
  have ha := S.three
  have lk := LL ha k
  have lo := h.lo
  have hi := h.hi
  have gu := grows (show 3 ≤ u by omega) k
  have h' := h
  rw [show t = t-k+k by omega] at h'
  obtain ⟨M,-,-⟩ := h'.up ha
  have o := iter_order (Nat.le_add_right u d) k
  have w : seg (left^[k] u) (right^[k] (u+d)) = (seg (L a k) (Ages.R a d k)).reverse := M.word
  obtain ⟨w1,b1⟩ := rev_iff.mp h.rev
  have m := mirror_marks w o (show L a k ≤ u+d by omega) hi
  have z := mirror_part w o lo (Nat.le_add_right u d) hi
  rw [w1,List.reverse_reverse] at z
  have ff (l : List Bool) : Seeds.flip (l.map Bool.not) = l := by
    simp [Seeds.flip,Function.comp_def]
  have b2 := (m (t-k)).mp M.hist
  have b3 : phs (t-k) (u+d) = (phs (t-k) a).map Bool.not :=
    (rev_iff.mp (h.down (show t-k ≤ t by omega)).rev).2
  rw [b3,ff] at b2
  have ex := S.exact (left^[k] u+Ages.R a d k-(u+d)) (by omega)
    (by rw [show left^[k] u+Ages.R a d k-(u+d)+d = left^[k] u+Ages.R a d k-u by omega]; exact z.symm)
    (by rw [← take_phs (show p₀ ≤ t-k by omega),← take_phs (show p₀ ≤ t-k by omega),b2]) t
  have b4 := (m t).mpr (by rw [← ex,b1,ff])
  exact ⟨lo,hi,(climb ha (Nat.le_add_right a d) (by omega) (Nat.le_add_right u d)).mpr ⟨w,b4⟩⟩

/-- **The finite witness.** The recurrent language is closed under reversal exactly
when, for some `k > 0`, the reversal of band `k+p₀` occurs inside band `2k+p₀`. -/
theorem finite_witness (G : AgeGcd a d g) :
    RevClosed ↔ ∃ k > 0, In a d (2*k+p₀) (wd a d (k+p₀)).reverse := by
  have ha := S.three
  constructor
  · intro R
    obtain ⟨n,hn⟩ := S.rel R p₀
    obtain ⟨k₀,u,_,H⟩ := hn.decode S.lo
    obtain ⟨k,hk,e⟩ := high (S.ages G).1 k₀ (k₀+1)
    obtain ⟨D,f⟩ := S.move G (show k₀ ≤ k by omega) e
    have := (S.exact_rev G R (H.fit f).1 (k+p₀)).rel ha
    exact ⟨k,by omega,by rwa [show 2*k+p₀ = k+p₀+k by omega]⟩
  · rintro ⟨k,hk,h⟩
    obtain ⟨l,u,e,H⟩ := Rel.decode S.lo h
    obtain rfl : l = k := by omega
    have all (n : ℕ) : InR a d (l+p₀+n*l) l u := by
      induction n with
      | zero => rwa [Nat.zero_mul]
      | succ n ih =>
        rw [Nat.succ_mul,← Nat.add_assoc]
        exact S.double hk (by omega) ih
    refine (S.closed_iff G).mpr fun p => ⟨u,?_,((all p).down ?_).rev⟩
    · have := LL ha l
      have := H.lo
      omega
    · have := Nat.le_mul_of_pos_right p hk
      omega

omit S in
/-- `g` exists: the gcd of the positive exact ages. -/
theorem gcd_exists (S : Sparse a d p₀) : ∃ g, AgeGcd a d g ∧ 0 < g ∧ ∀ i, HasAge a d i ↔ g ∣ i := by
  obtain ⟨g,h,_,G,e⟩ := generator S.three S.uni S.grow S.some
  exact ⟨g,G,h,e⟩

omit S in
/-- The remark in split-residues: no residue has arbitrarily large split heights. -/
theorem no_heights (S : Sparse a d p₀) (r : ℕ) : ¬ Hi a d g r := by
  intro h
  obtain ⟨t,ht,_,D,D0,w,s⟩ := h p₀
  refine s.2 (S.exact (a+D) (by omega) ?_ (truncBits ht s.1) _)
  rw [w,show a+d+D = a+D+d by omega]

#print axioms no_heights
#print axioms sparse_reversal
#print axioms sparse_cases
#print axioms sparse_odd
#print axioms finite_witness
#print axioms gcd_exists
end Kol.Band
