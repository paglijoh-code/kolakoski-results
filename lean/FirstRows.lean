import FirstDiff

/-! first-differences, sharpening to whole rows and the common subsequence. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset Filter
variable {a b c x y z r q n m N t i j k M D d h J H L : ℕ}

/-! U in terms of starting cuts, and ΔU ≤ 2ΔF. -/

def Alone (n x : ℕ) := Single x (x+n)

lemma alone_iff : Alone n x ↔ ∀ y, seg y (y+n) = seg x (x+n) → y = x := by
  constructor
  · intro h y e
    by_contra ne
    exact h y ne ⟨by rwa [Nat.add_sub_cancel_left],rfl⟩
  · intro h y ne v
    have := v.word
    rw [Nat.add_sub_cancel_left] at this
    exact ne (h y this)

lemma seg_cut (e : seg y (y+(n+1)) = seg x (x+(n+1))) : seg y (y+n) = seg x (x+n) := by
  have v : At 0 x (x+(n+1)) y := ⟨by rwa [Nat.add_sub_cancel_left],rfl⟩
  have w := (v.sub le_rfl (show x ≤ x+n by omega) (by omega)).word
  rwa [Nat.sub_self,Nat.add_zero,Nat.add_sub_cancel_left] at w

lemma seg_tail (e : seg y (y+(n+1)) = seg x (x+(n+1))) :
    seg (y+1) (y+1+n) = seg (x+1) (x+1+n) := by
  have v : At 0 x (x+(n+1)) y := ⟨by rwa [Nat.add_sub_cancel_left],rfl⟩
  have w := (v.sub (show x ≤ x+1 by omega) (show x+1 ≤ x+1+n by omega) (by omega)).word
  rwa [show x+1-x = 1 by omega,Nat.add_sub_cancel_left] at w

lemma Alone.succ (h : Alone n x) : Alone (n+1) x :=
  alone_iff.mpr fun y e => alone_iff.mp h y (seg_cut e)

lemma Alone.pred (h : Alone n (x+1)) : Alone (n+1) x :=
  alone_iff.mpr fun y e => by have := alone_iff.mp h (y+1) (seg_tail e); omega

lemma Alone.last (h : Alone n x) : LastStart n x := fun g => by
  obtain ⟨y,l,e⟩ := hit_word.mp g
  have := alone_iff.mp h y e
  omega

lemma alone_finite (n : ℕ) : {x | Alone n x}.Finite :=
  (last_finite n).subset fun _ h => Alone.last h

lemma alone_card (n : ℕ) : {x | Alone n x}.ncard = U n := by
  have inj : Set.InjOn (fun x => seg x (x+n)) {x | Alone n x} := fun x _ y hy e =>
    alone_iff.mp hy x e
  rw [← inj.ncard_image]
  unfold U
  congr 1
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,rfl,fun y e => alone_iff.mp hx y e⟩
  · rintro ⟨x,rfl,h⟩
    exact ⟨x,alone_iff.mpr h,rfl⟩

/-- Cuts whose word becomes unique at length n+1. -/
noncomputable def fresh (n : ℕ) : Finset ℕ :=
  ((alone_finite (n+1)).subset
    (show {x | Alone (n+1) x ∧ ¬ Alone n x} ⊆ {x | Alone (n+1) x} from fun _ h => h.1)).toFinset

lemma mem_fresh : x ∈ fresh n ↔ Alone (n+1) x ∧ ¬ Alone n x := by
  unfold fresh
  rw [Set.Finite.mem_toFinset]
  rfl

lemma fresh_card (n : ℕ) : U (n+1) = U n+(fresh n).card := by
  classical
  rw [← alone_card n,← alone_card (n+1),Set.ncard_eq_toFinset_card _ (alone_finite n),
    Set.ncard_eq_toFinset_card _ (alone_finite (n+1)),← card_union_of_disjoint]
  · congr 1
    ext x
    rw [mem_union,Set.Finite.mem_toFinset,Set.Finite.mem_toFinset,mem_fresh]
    show Alone (n+1) x ↔ Alone n x ∨ _
    constructor
    · intro h
      by_cases g : Alone n x
      · exact Or.inl g
      · exact Or.inr ⟨h,g⟩
    · rintro (h | h)
      · exact h.succ
      · exact h.1
  · apply disjoint_left.mpr
    intro x hx hy
    exact (mem_fresh.mp hy).2 ((alone_finite n).mem_toFinset.mp hx)

/-- A cut newly unique whose shorter word was already last comes with a new last start
of the same shorter word. -/
lemma partner (h : Alone (n+1) x) (no : ¬ Alone n x) (l : LastStart n x) :
    ∃ y, seg y (y+n) = seg x (x+n) ∧ ¬ LastStart n y ∧ LastStart (n+1) y := by
  classical
  have no : ∃ y, seg y (y+n) = seg x (x+n) ∧ y ≠ x := by
    by_contra! g
    exact no (alone_iff.mpr g)
  obtain ⟨z,ez,ne⟩ := no
  have top {y} (e : seg y (y+n) = seg x (x+n)) : y ≤ x := by
    by_contra! g
    exact l (hit_word.mpr ⟨y,g,e⟩)
  let Q (y : ℕ) := seg y (y+(n+1)) = seg z (z+(n+1))
  have zx := top ez
  have sp : Q (Nat.findGreatest Q x) := Nat.findGreatest_spec (P := Q) zx rfl
  have ey : seg (Nat.findGreatest Q x) (Nat.findGreatest Q x+n) = seg x (x+n) :=
    (seg_cut sp).trans ez
  have yx : Nat.findGreatest Q x ≠ x := by
    intro e
    have sp : seg x (x+(n+1)) = seg z (z+(n+1)) := by rw [e] at sp; exact sp
    exact ne (alone_iff.mp h z sp.symm)
  have le := top ey
  refine ⟨Nat.findGreatest Q x,ey,fun g =>
    g (hit_word.mpr ⟨x,by omega,ey.symm⟩),fun g => ?_⟩
  obtain ⟨v,vl,e⟩ := hit_word.mp g
  have e : Q v := e.trans sp
  have := Nat.le_findGreatest (P := Q) (top ((seg_cut e).trans ez)) e
  omega

/-- ΔU(n) ≤ 2ΔF(n). -/
theorem unique_growth (n : ℕ) : U (n+1)+2*F n ≤ U n+2*F (n+1) := by
  classical
  let V := (fresh n).filter fun x => ¬ LastStart n x
  let W := (fresh n).filter fun x => LastStart n x
  have hV : F n+V.card ≤ F (n+1) := new_starts V fun x hx => by
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact ⟨b,(mem_fresh.mp a).1.last⟩
  have ex (x) (hx : x ∈ W) := partner (mem_fresh.mp (mem_filter.mp hx).1).1
    (mem_fresh.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
  choose! f e no yes using ex
  have hW : F n+(W.image f).card ≤ F (n+1) := new_starts _ fun x hx => by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨no y hy,yes y hy⟩
  rw [card_image_of_injOn] at hW
  · have s : V.card+W.card = (fresh n).card := by
      rw [Nat.add_comm]; exact card_filter_add_card_filter_not _
    have := fresh_card n
    omega
  · intro x hx y hy eq
    have hx := mem_coe.mp hx
    have hy := mem_coe.mp hy
    refine (last_bij n).injOn (mem_filter.mp hx).2 (mem_filter.mp hy).2 ?_
    show seg x (x+n) = seg y (y+n)
    rw [← e x hx,← e y hy,eq]

/-! Unbounded numbers of failures on both sides. -/

def UnboundedOther := ∀ m, ∃ i S, Family NoOther (Kol.u i) (Kol.u (i+1)) S ∧ m ≤ S.card

/-- B points cannot meet B+1 disjoint blocks. -/
lemma free_block (T : Finset ℕ) (lo L B : ℕ) (h : T.card ≤ B) :
    ∃ x, lo ≤ x ∧ x+L ≤ lo+(B+1)*L ∧ ∀ d ∈ T, d ≤ x ∨ x+L < d := by
  classical
  by_contra! no
  have ex (q) (hq : q < B+1) : ∃ d ∈ T, lo+q*L < d ∧ d ≤ lo+q*L+L := by
    apply no (lo+q*L) (by omega)
    have := Nat.mul_le_mul_right L (show q+1 ≤ B+1 from hq)
    rw [Nat.succ_mul] at this
    omega
  choose! f mem lo' hi' using ex
  have := card_le_card_of_injOn (s := range (B+1)) (t := T) f
    (fun q hq => mem q (mem_range.mp hq)) (by
      have go {p q : ℕ} (hp : p < B+1) (hq : q < B+1) (l : p < q) : f p < f q := by
        have a := hi' p hp
        have b := lo' q hq
        have := Nat.mul_le_mul_right L (show p+1 ≤ q from l)
        rw [Nat.succ_mul] at this
        omega
      intro p hp q hq e
      have hp := mem_range.mp (mem_coe.mp hp)
      have hq := mem_range.mp (mem_coe.mp hq)
      rcases lt_trichotomy p q with l | l | l
      · have := go hp hq l; omega
      · exact l
      · have := go hq hp l; omega)
  rw [card_range] at this
  omega

theorem unbounded_other (u : Unbounded) (h : ∃ᶠ n in atTop, F (n+1) ≤ F n+D) :
    UnboundedOther := by
  by_contra no
  unfold UnboundedOther at no
  push Not at no
  obtain ⟨B,hB⟩ := no
  let K := 3*((B+1)*(4*4^D)+1)
  obtain ⟨N,hN⟩ := second_test u (2^(6*K+2)) D
  obtain ⟨n,hd,hn⟩ := (h.and_eventually (eventually_ge_atTop (N+3))).exists
  obtain ⟨J,hJ⟩ := least_exists n
  obtain ⟨T,S,s,ct,_,p⟩ := greedy NoOther (Kol.u (J+6*K)) (Kol.u (J+6*K+1))
  have c := hB _ S s
  obtain ⟨x,lo,hi,free⟩ := free_block T (Kol.u (J+6*K)) (4*4^D*n) B (by omega)
  have far := hJ.far (by omega) K
  have gr := P_extra (Kol.u (J+6*K))
  rw [← u_succ] at gr
  have room : (B+1)*(4*4^D*n) ≤ Kol.u (J+6*K)/3 := by
    have e : K*n = 3*((B+1)*(4*4^D*n))+3*n := by unfold K; ring
    omega
  have up := hJ.up (by omega) (6*K+1)
  rw [← Nat.add_assoc] at up
  have L0 : 0 < 4*4^D*n := by
    have : 0 < n := by omega
    positivity
  have o := p x (x+4*4^D*n) lo (by omega) (by omega) free
  rw [noOther_iff,not_not] at o
  obtain ⟨c,ne,v⟩ := o 0
  exact hN n (by omega) hd x (by
    have : 6*K+1+1 = 6*K+2 := rfl
    rw [this] at up
    omega) c ne v

/-- Every late strip contains m disjoint words occurring once. -/
theorem strip_alone (u : UnboundedOther) (m : ℕ) : ∃ A, ∀ a ≥ A, ∃ S,
    Family Single a (P a) S ∧ m ≤ S.card := by
  obtain ⟨i,S,s,c⟩ := u (7*(4*(m+1)+8)+12)
  obtain ⟨n,f,g,le,p⟩ := s.spaced
  have w := p.wide (m := m+1) (by omega)
  obtain ⟨A,hA⟩ := strip_wide (Bad := Single) w (by
    intro q hq
    obtain ⟨T,p⟩ := w.bad q hq
    have q3 : 3 ≤ f (4*q+4) := by have := w.lo q hq; omega
    refine ⟨T+1,fun t l c ne v => ?_⟩
    obtain ⟨d,_,e,g⟩ := full_at q3 (w.lt q hq).le t 0 (Or.inr (by omega)) v
    exact p d (by rintro rfl; exact ne e.symm) (g.weaken (by omega)))
  refine ⟨A,fun a ha => ?_⟩
  obtain ⟨t,S,_,s,c⟩ := hA a ha
  have := W_ge t
  exact ⟨S,⟨s.lt,s.lo,fun p hp => by have := s.hi p hp; omega,s.bad,s.apart⟩,c⟩

/-- Each of the rows I_J, …, I_{J+H} contains a start of a word of length n occurring once. -/
theorem rows_alone (u : UnboundedOther) (H : ℕ) : ∃ N, ∀ n ≥ N, ∀ J, Least n J → ∀ h ≤ H,
    ∃ x, Kol.u (J+h) ≤ x ∧ x < Kol.u (J+h+1) ∧ Alone n x := by
  obtain ⟨A,hA⟩ := strip_alone u (2^(H+2))
  refine ⟨A+1,fun n hn J hJ h hh => ?_⟩
  have g := row_mono (Nat.le_add_right J h)
  have g1 := hJ.1
  obtain ⟨S,s,c⟩ := hA (Kol.u (J+h)) (by omega)
  have up := hJ.up (by omega) (h+1)
  rw [← Nat.add_assoc,u_succ] at up
  have p2 : 2^(h+1+1) ≤ 2^(H+2) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨p,hp,l⟩ := short_member (n := n) s (le_P _) (by nlinarith)
  have lt := s.lt p hp
  have := s.hi p hp
  refine ⟨p.1,s.lo p hp,by rw [u_succ]; omega,alone_iff.mpr fun y e => ?_⟩
  by_contra ne
  have v : At 0 p.1 (p.1+n) y := ⟨by rwa [Nat.add_sub_cancel_left],rfl⟩
  have v := v.sub le_rfl lt.le l
  rw [Nat.sub_self,Nat.add_zero] at v
  exact s.bad p hp y ne v

/-- Row j has a start whose word of length n occurs more than once. -/
def Mixed (n j : ℕ) := ∃ x, Kol.u j ≤ x ∧ x < Kol.u (j+1) ∧ ¬ Alone n x

lemma alone_step (xy : x < y) (hx : ¬ Alone n x) (hy : Alone n y) :
    ∃ i ∈ fresh n, x ≤ i ∧ i < y := by
  classical
  have ex : ∃ v, x < v ∧ Alone n v := ⟨y,xy,hy⟩
  obtain ⟨p,q⟩ := Nat.find_spec ex
  have le : Nat.find ex ≤ y := Nat.find_min' ex ⟨xy,hy⟩
  have no : ¬ Alone n (Nat.find ex-1) := by
    rcases Nat.eq_or_lt_of_le (show x ≤ Nat.find ex-1 by omega) with e | e
    · rwa [← e]
    · exact fun g => Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega) ⟨e,g⟩
  refine ⟨Nat.find ex-1,mem_fresh.mpr ⟨Alone.pred ?_,no⟩,by omega,by omega⟩
  rwa [Nat.sub_add_cancel (by omega)]

/-- All but at most 2ΔU(n) ≤ 4ΔF(n) of the rows I_J, …, I_{J+H} have every n-start unique. -/
theorem few_mixed (u : UnboundedOther) (H : ℕ) : ∃ N, ∀ n ≥ N, ∀ J, Least n J →
    ∀ E ⊆ range (H+1), (∀ h ∈ E, Mixed n (J+h)) →
      E.card+2*U n ≤ 2*U (n+1) ∧ E.card+4*F n ≤ 4*F (n+1) := by
  classical
  obtain ⟨N,hN⟩ := rows_alone u (H+1)
  refine ⟨N,fun n hn J hJ E sub mix => ?_⟩
  have ex (h) (hh : h ∈ E) : ∃ i ∈ fresh n, Kol.u (J+h) ≤ i ∧ i < Kol.u (J+h+2) := by
    obtain ⟨x,a,b,no⟩ := mix h hh
    obtain ⟨y,a',b',yes⟩ := hN n hn J hJ (h+1) (by have := mem_range.mp (sub hh); omega)
    rw [← Nat.add_assoc] at a' b'
    have b' : y < Kol.u (J+h+2) := b'
    obtain ⟨i,hi,p,q⟩ := alone_step (show x < y by omega) no yes
    exact ⟨i,hi,by omega,by omega⟩
  choose! f mem lo hi using ex
  have close {h k : ℕ} (hh : h ∈ E) (hk : k ∈ E) (e : f h = f k) : h ≤ k+1 := by
    by_contra! l
    have a := lo h hh
    have b := hi k hk
    have := row_mono (show J+k+2 ≤ J+h by omega)
    omega
  have fib : ∀ v ∈ E.image f, (E.filter fun h => f h = v).card ≤ 2 := by
    intro v hv
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hv
    have ne : (E.filter fun k => f k = f h).Nonempty := ⟨h,mem_filter.mpr ⟨hh,rfl⟩⟩
    let o := (E.filter fun k => f k = f h).min' ne
    have ho := mem_filter.mp ((E.filter fun k => f k = f h).min'_mem ne)
    calc _ ≤ ({o,o+1} : Finset ℕ).card := by
          apply card_le_card
          intro k hk
          have a := (E.filter fun k => f k = f h).min'_le k hk
          have hk := mem_filter.mp hk
          have b := close hk.1 ho.1 (hk.2.trans ho.2.symm)
          rw [mem_insert,mem_singleton]
          omega
      _ ≤ 2 := card_le_two
  have c1 := card_le_mul_card_image E 2 fib
  have c2 : (E.image f).card ≤ (fresh n).card := card_le_card (by
    intro v hv
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hv
    exact mem h hh)
  have c3 := fresh_card n
  have c4 := unique_growth n
  omega

/-- The sharpening of the note, from unbounded failures for later copies. -/
theorem sharpened (u : Unbounded) (h : ∃ᶠ n in atTop, F (n+1) ≤ F n+D) (H : ℕ) :
    ∃ N, ∀ n ≥ N, F (n+1) ≤ F n+D → ∀ J, Least n J → ∀ E ⊆ range (H+1),
      (∀ h ∈ E, Mixed n (J+h)) → E.card+2*U n ≤ 2*U (n+1) ∧ E.card ≤ 4*D := by
  obtain ⟨N,g⟩ := few_mixed (unbounded_other u h) H
  refine ⟨N,fun n hn hd J hJ E sub mix => ?_⟩
  have := g n hn J hJ E sub mix
  exact ⟨this.1,by omega⟩

lemma row_at (x : ℕ) (hx : Kol.u J ≤ x) (up : x < Kol.u (J+H)) :
    ∃ h < H, Kol.u (J+h) ≤ x ∧ x < Kol.u (J+h+1) := by
  obtain ⟨t,le,a,b⟩ := row_of x J hx
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨h,?_,a,b⟩
  by_contra! w
  have := row_mono (show J+H ≤ J+h by omega)
  omega

/-- One subsequence and one R work for every upper bound M. -/
theorem common_range (u : Unbounded) (h : ∃ᶠ n in atTop, F (n+1) ≤ F n+D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, F (φ i+1) ≤ F (φ i)+D) ∧ ∃ R, ∀ M > R,
      ∀ᶠ i in atTop, ∀ x, R*φ i ≤ x+1 → x+1 ≤ M*φ i → Alone (φ i) x := by
  classical
  obtain ⟨ψ,ψm,hψ⟩ := extraction_of_frequently_atTop h
  choose J hJ using least_exists
  let e (i : ℕ) : ℕ → Bool := fun h => decide (Mixed (ψ i) (J (ψ i)+h))
  obtain ⟨l,θ,θm,lim⟩ := CompactSpace.tendsto_subseq e
  have sta (h : ℕ) : ∀ᶠ i in atTop, e (θ i) h = l h := by
    have := (tendsto_pi_nhds.mp lim) h
    rw [nhds_discrete,tendsto_pure] at this
    exact this
  have big : Tendsto (fun i => ψ (θ i)) atTop atTop := (ψm.comp θm).tendsto_atTop
  have few (T : Finset ℕ) (hT : ∀ h ∈ T, l h = true) : T.card ≤ 4*D := by
    obtain ⟨H,hH⟩ := T.exists_nat_subset_range
    obtain ⟨N,g⟩ := sharpened u h H
    have all : ∀ᶠ i in atTop, ∀ h ∈ T, e (θ i) h = l h :=
      (eventually_all_finset T).mpr fun h _ => sta h
    obtain ⟨i,hi,hn⟩ := (all.and (big.eventually_ge_atTop N)).exists
    exact (g _ hn (hψ _) _ (hJ _) T (hH.trans (range_mono (by omega))) fun h hh => by
      have := (hi h hh).trans (hT h hh)
      exact of_decide_eq_true this).2
  have fin : {h | l h = true}.Finite := by
    by_contra inf
    obtain ⟨T,sub,c⟩ := Set.Infinite.exists_subset_card_eq inf (4*D+1)
    have := few T fun h hh => sub (mem_coe.mpr hh)
    omega
  obtain ⟨q,hq⟩ := fin.bddAbove
  refine ⟨fun i => ψ (θ i),ψm.comp θm,fun i => hψ _,2^(q+2)+1,fun M _ => ?_⟩
  have all : ∀ᶠ i in atTop, ∀ h ∈ range (6*M), e (θ i) h = l h :=
    (eventually_all_finset _).mpr fun h _ => sta h
  filter_upwards [all,big.eventually_ge_atTop 3] with i hi hn x lo hi'
  by_contra no
  have L := hJ (ψ (θ i))
  have up := L.up (by omega) (q+1)
  have far := L.far hn M
  have p1 : (2^(q+2)+1)*ψ (θ i) = 2^(q+2)*ψ (θ i)+ψ (θ i) := by ring
  have p2 : q+1+1 = q+2 := rfl
  rw [p2] at up
  have base := row_mono (Nat.le_add_right (J (ψ (θ i))) (q+1))
  obtain ⟨h,hh,a,b⟩ := row_at (J := J (ψ (θ i))) (H := 6*M) x (by omega) (by omega)
  have t : l h = true := by
    rw [← hi h (mem_range.mpr hh)]
    exact decide_eq_true ⟨x,a,b,no⟩
  have := hq t
  have := row_mono (show J (ψ (θ i))+h+1 ≤ J (ψ (θ i))+(q+1) by omega)
  omega

#print axioms unique_growth
#print axioms sharpened
#print axioms common_range
end Kol.Pairs
