import SplitJump
import RankTransfer

/-! results/returns/split-return-jumps, "The entrance tests at cuts 4 and 5". A test is a pair (a,b):
(4,4) is cut 4, (4,5) is site 5 and (5,6) is site 6. D_{n+6} of the note is (L n, R n]. -/
namespace Kol.Entry
open Kol.ReturnGaps Kol.Pairs Kol.OM Kol.Jump Filter Topology
variable {a b c h i j m n q r s t u v x y z : ℕ} {p : ℕ × ℕ}

def Tests : Set (ℕ × ℕ) := {(4,4),(4,5),(5,6)}
/-- A later cut y passes the test through q bits. -/
def M (q : ℕ) (p : ℕ × ℕ) (y : ℕ) := p.1 < y ∧ At q p.1 p.2 y
/-- A qualifying finite split at height t. -/
def Sp (t : ℕ) (p : ℕ × ℕ) (y : ℕ) := M t p y ∧ phs (t+1) y ≠ phs (t+1) p.1
def e (p : ℕ × ℕ) := p.1-4
def top (p : ℕ × ℕ) := p.1+e p
def L (n : ℕ) := left^[n] 23
def R (n : ℕ) := right^[n] 34

lemma M.weaken (g : M q p y) (l : r ≤ q) : M r p y := ⟨g.1,g.2.weaken l⟩

lemma cases_test (hp : p ∈ Tests) : p = (4,4) ∨ p = (4,5) ∨ p = (5,6) := by
  simpa [Tests] using hp

lemma M.seed (hp : p ∈ Tests) (g : M q p y) : At q p.1 (top p) y := by
  obtain ⟨_,g⟩ := g
  rcases cases_test hp with rfl | rfl | rfl
  · exact g
  · exact g.sub (x := 4) (z := 4) le_rfl le_rfl (by decide)
  · exact g

/-- For precision at least five no later qualifying cut is below 23. -/
theorem small (hp : p ∈ Tests) (g : M q p y) (hq : 5 ≤ q) : 23 ≤ y := by
  obtain ⟨hy,g⟩ := g.weaken hq
  by_contra! l
  have w := g.word
  have b := g.bits
  have t4 : ∀ y < 23, 4 < y → phs 5 y ≠ phs 5 4 := by decide +kernel
  have t5 : ∀ y < 23, 5 < y → phs 5 y = phs 5 5 → seg y (y+(6-5)) ≠ seg 5 6 := by
    decide +kernel
  rcases cases_test hp with rfl | rfl | rfl
  · exact t4 y l hy b
  · exact t4 y l hy b
  · exact t5 y l hy b w

/-! ### The common intervals -/

lemma left_all (l : x ≤ y) (n : ℕ) : left^[n] x ≤ left^[n] y := by
  induction n with
  | zero => exact l
  | succ n ih =>
    rw [Function.iterate_succ_apply' left n x,Function.iterate_succ_apply' left n y]
    exact Place.left_mono ih

lemma right_all (l : x ≤ y) (n : ℕ) : right^[n] x ≤ right^[n] y := by
  induction n with
  | zero => exact l
  | succ n ih =>
    rw [Function.iterate_succ_apply' right n x,Function.iterate_succ_apply' right n y]
    exact Place.right_mono ih

lemma nest (l : left^[r] a ≤ 23) (g : 34 ≤ right^[r] b) (n : ℕ) :
    left^[n+r] a ≤ L n ∧ R n ≤ right^[n+r] b := by
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  exact ⟨left_all l n,right_all g n⟩

/-- D_i lies in both padded sources U_{i-e} and U_{i-e-1}. -/
theorem inside (hp : p ∈ Tests) (n : ℕ) :
    (left^[n+6-e p] p.1 ≤ L n ∧ R n ≤ right^[n+6-e p] (top p)) ∧
    left^[n+5-e p] p.1 ≤ L n ∧ R n ≤ right^[n+5-e p] (top p) := by
  rcases cases_test hp with rfl | rfl | rfl
  · exact ⟨nest (by decide +kernel) (by decide +kernel) n,
      nest (by decide +kernel) (by decide +kernel) n⟩
  · exact ⟨nest (by decide +kernel) (by decide +kernel) n,
      nest (by decide +kernel) (by decide +kernel) n⟩
  · exact ⟨nest (r := 5) (by decide +kernel) (by decide +kernel) n,
      nest (r := 4) (by decide +kernel) (by decide +kernel) n⟩

lemma u6 : Kol.u 6 = 23 := by decide +kernel
lemma u7 : Kol.u 7 = 34 := by decide +kernel

lemma u_mono : Monotone Kol.u := monotone_nat_of_le_succ Place.u_step

/-- D_i contains I_i. -/
lemma contains (n : ℕ) : L n ≤ Kol.u (n+6) ∧ Kol.u (n+7) ≤ R n := by
  induction n with
  | zero => exact ⟨u6.ge,u7.le⟩
  | succ n ih =>
    have a1 := Place.left_mono ih.1
    have a2 := Place.right_mono ih.2
    unfold L R at *
    rw [Function.iterate_succ_apply' left n 23,Function.iterate_succ_apply' right n 34]
    rw [show n+1+6 = n+6+1 by omega,show n+1+7 = n+7+1 by omega,Place.u_succ (n+6),
      Place.u_succ (n+7)]
    constructor
    · exact a1.trans (Nat.sub_le _ _)
    · exact (Nat.le_succ _).trans a2

lemma LR (n : ℕ) : L n+3 ≤ R n := by
  have := (contains n).1
  have := (contains n).2
  have g := SQ.P_add_ge (x := 2) (y := 2) le_rfl
  have : ∀ n, Kol.u (n+6)+3 ≤ Kol.u (n+7) := by
    intro n
    have h := u_mono (show 6 ≤ n+6 by omega)
    rw [u6] at h
    have g := P_growth (Nat.zero_le (Kol.u (n+6)))
    rw [P_zero] at g
    rw [show n+7 = n+6+1 by omega,Place.u_succ (n+6)]
    omega
  have := this n
  omega

lemma locate (hy : 23 ≤ y) : ∃ j, Kol.u (j+6) ≤ y ∧ y < Kol.u (j+7) := by
  classical
  have ex : ∃ j, y < Kol.u (j+7) := by
    refine ⟨y,?_⟩
    have g (n : ℕ) : n ≤ Kol.u n := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        rw [Place.u_succ]
        have := P_growth (Nat.zero_le (Kol.u n))
        rw [P_zero] at this
        by_cases l : n ≤ 5
        · have : ∀ n ≤ 5, n+1 ≤ P (Kol.u n) := by decide +kernel
          exact this n l
        · omega
    have := g (y+7)
    omega
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  have lo := fun m => Nat.find_min (H := ex) (m := m)
  generalize Nat.find ex = j at *
  rcases Nat.eq_zero_or_pos j with rfl | g
  · rw [Nat.zero_add,u6]; exact hy
  · have := lo (j-1) (by omega)
    rw [show j-1+7 = j+6 by omega] at this
    omega

/-! ### Translating copies -/

lemma sum_move (w : seg c (c+(b-a)) = seg a b) (ab : a ≤ b) : P (c+(b-a))+P a = P b+P c := by
  have h1 := P_eq_add (Nat.le_add_right c (b-a))
  have h2 := P_eq_add ab
  rw [w] at h1
  omega

lemma ends_move (ha : 3 ≤ a) (ab : a ≤ b) (hx : 3 ≤ x) (h : ℕ) (g : At h a b x) :
    left^[h] x+(right^[h] b-left^[h] a) = right^[h] (x+(b-a)) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have old := ih (g.weaken (Nat.le_succ h))
    have g1 : At 1 (left^[h] a) (right^[h] b) (left^[h] x) :=
      (Place.pads ha ab hx h 1).mpr (by rwa [Nat.add_comm 1 h])
    have o := Place.ends ab h
    have s := sum_move g1.word o
    have x3 := Place.left3 hx h
    have a3 := Place.left3 ha h
    have p1 := le_P (left^[h] x)
    have p2 := le_P (left^[h] a)
    have p3 := P_mono o
    rw [old] at s
    rw [Function.iterate_succ_apply' left h x,Function.iterate_succ_apply' right h b,
      Function.iterate_succ_apply' left h a,Function.iterate_succ_apply' right h (x+(b-a))]
    change P (left^[h] x)-1+(P (right^[h] b)+1-(P (left^[h] a)-1)) = P (right^[h] (x+(b-a)))+1
    omega

/-- An occurrence of (x,z] inside D_{n+6} with q equal bits. -/
def Cp (q x z n : ℕ) := ∃ c, L n ≤ c ∧ c+(z-x) ≤ R n ∧ At q x z c

lemma Cp.trans (g : Cp q x z n) (f : Cp q (L n) (R n) m) : Cp q x z m := by
  obtain ⟨c,l,r,g⟩ := g
  obtain ⟨d,l',r',f⟩ := f
  have f := f.sub l (Nat.le_add_right _ _) r
  refine ⟨d+(c-L n),by omega,by omega,?_⟩
  have := LR n
  exact g.trans f

lemma test_bounds (hp : p ∈ Tests) : 3 ≤ p.1 ∧ p.1 ≤ top p ∧ e p ≤ 1 := by
  rcases cases_test hp with rfl | rfl | rfl <;> decide

/-- A match moves an interval inside its padded source. -/
theorem move (hp : p ∈ Tests) (g : M (r+h) p y) (l : Kol.u (j+6) ≤ y) (l' : y < Kol.u (j+7))
    (hx : left^[h] p.1 ≤ x) (xz : x ≤ z) (hz : z ≤ right^[h] (top p)) :
    L (j+h) ≤ left^[h] y+(x-left^[h] p.1) ∧
    left^[h] y+(x-left^[h] p.1)+(z-x) ≤ R (j+h) ∧
    At r x z (left^[h] y+(x-left^[h] p.1)) := by
  obtain ⟨p3,pt,pe⟩ := test_bounds hp
  have s := g.seed hp
  have y3 : 3 ≤ y := by have := g.1; omega
  have full := (Place.pads p3 pt y3 h r).mpr s
  have en := ends_move p3 pt y3 h (s.weaken (Nat.le_add_left h r))
  have ct := contains j
  have h1 := left_all (ct.1.trans l) h
  have h2 := right_all (show y+(top p-p.1) ≤ R j by have : top p = p.1+e p := rfl; omega) h
  unfold L at h1
  unfold R at h2
  unfold L R
  rw [← Function.iterate_add_apply,Nat.add_comm h j] at h1 h2
  exact ⟨by omega,by omega,full.sub hx xz hz⟩

/-- Each match of index s moves every D_i, i below its precision, into D_{i+s} and D_{i+s-1}. -/
theorem round (hp : p ∈ Tests) (g : M q p y) (l : Kol.u (s+e p) ≤ y) (l' : y < Kol.u (s+e p+1))
    (hs : 6 ≤ s+e p) (hn : n+6+r ≤ q) :
    Cp r (L n) (R n) (n+s) ∧ Cp r (L n) (R n) (n+(s-1)) := by
  have b := test_bounds hp
  have i := inside hp n
  have o := LR n
  have l1 : Kol.u (s+e p-6+6) ≤ y := by rwa [Nat.sub_add_cancel hs]
  have l2 : y < Kol.u (s+e p-6+7) := by rwa [show s+e p-6+7 = s+e p+1 by omega]
  constructor
  · obtain ⟨a1,a2,a3⟩ := move hp (h := n+6-e p) (r := r) (g.weaken (by omega)) l1 l2 i.1.1
      (by omega) i.1.2
    rw [show s+e p-6+(n+6-e p) = n+s by omega] at a1 a2
    exact ⟨_,a1,a2,a3⟩
  · obtain ⟨a1,a2,a3⟩ := move hp (h := n+5-e p) (r := r) (g.weaken (by omega)) l1 l2 i.2.1
      (by omega) i.2.2
    rw [show s+e p-6+(n+5-e p) = n+(s-1) by omega] at a1 a2
    exact ⟨_,a1,a2,a3⟩

variable {S : Set (ℕ × ℕ)}
def Deep (S : Set (ℕ × ℕ)) := ∀ q, ∃ p ∈ S, ∃ y, M q p y
/-- Finite split heights in the selected tests are unbounded. -/
def Large (S : Set (ℕ × ℕ)) := ∀ N, ∃ t ≥ N, ∃ p ∈ S, ∃ y, Sp t p y

lemma Large.deep (g : Large S) : Deep S := by
  intro q
  obtain ⟨t,l,p,hp,y,h,_⟩ := g q
  exact ⟨p,hp,y,h.weaken l⟩

/-- The shift index of a match. -/
def Ix (q s : ℕ) (S : Set (ℕ × ℕ)) := ∃ p ∈ S, ∃ y, M q p y ∧ Kol.u (s+e p) ≤ y ∧
  y < Kol.u (s+e p+1)

lemma index_of (hS : S ⊆ Tests) (hp : p ∈ S) (hq : 5 ≤ q) (g : M q p y) :
    ∃ s, 6 ≤ s+e p ∧ Kol.u (s+e p) ≤ y ∧ y < Kol.u (s+e p+1) := by
  obtain ⟨j,l,l'⟩ := locate (small (hS hp) g hq)
  have := (test_bounds (hS hp)).2.2
  refine ⟨j+6-e p,by omega,?_,?_⟩
  · rwa [show j+6-e p+e p = j+6 by omega]
  · rwa [show j+6-e p+e p+1 = j+7 by omega]

lemma index_large (hS : S ⊆ Tests) (hp : p ∈ S) (hq : 5 ≤ q) (g : M q p y)
    (l' : y < Kol.u (s+e p+1)) : 6 ≤ s+e p := by
  have := small (hS hp) g hq
  by_contra! l
  have := u_mono (show s+e p+1 ≤ 6 by omega)
  rw [u6] at this
  omega

theorem rounds (hS : S ⊆ Tests) (dp : Deep S) (N q m : ℕ) :
    ∃ A, ∀ n ≤ N, ∀ j ≤ m, Cp q (L n) (R n) (n+A+j) := by
  induction m with
  | zero =>
    refine ⟨0,fun n _ j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    have := LR n
    exact ⟨L n,le_rfl,by change L n+(R n-L n) ≤ R n; omega,
      ⟨by rw [Nat.add_sub_of_le (by omega)],rfl⟩⟩
  | succ m ih =>
    obtain ⟨A,h⟩ := ih
    obtain ⟨p,hp,y,g⟩ := dp (N+A+m+6+q)
    obtain ⟨s,s6,l,l'⟩ := index_of hS hp (by omega) g
    have pe := (test_bounds (hS hp)).2.2
    refine ⟨A+(s-1),fun n hn j hj => ?_⟩
    rcases (show j ≤ m ∨ j = m+1 by omega) with g1 | rfl
    · have r := (round (hS hp) g l l' s6 (n := n+A+j) (r := q) (by omega)).2
      rw [show n+(A+(s-1))+j = n+A+j+(s-1) by omega]
      exact (h n hn j g1).trans r
    · have r := (round (hS hp) g l l' s6 (n := n+A+m) (r := q) (by omega)).1
      rw [show n+(A+(s-1))+(m+1) = n+A+m+s by omega]
      exact (h n hn m le_rfl).trans r

/-- Finitely many marked occurrences fit in one interval. -/
theorem joint (hS : S ⊆ Tests) (dp : Deep S) (q N : ℕ) :
    ∃ m, ∀ n ≤ N, Cp q (L n) (R n) m := by
  obtain ⟨A,h⟩ := rounds hS dp N q N
  refine ⟨N+A,fun n hn => ?_⟩
  have := h n hn (N-n) (by omega)
  rwa [show n+A+(N-n) = N+A by omega] at this

/-! ### Highs and lows -/

def High (R' i : ℕ) := 6 ≤ i ∧ InB R' (seg (L (i-6)) (R (i-6)))
def Max' (R' : ℕ) := (∃ i, High R' i) ∧ ∀ n, ¬InB (R'+1) (seg (L n) (R n))

/-- Under omission the two-return ranks of the intervals have a maximum. -/
theorem maximum {w : List Bool} (sm : DB.Smooth w) (om : ¬∃ a, seg a (a+w.length) = w) :
    ∃ R', Max' R' := by
  classical
  obtain ⟨h,y,ms⟩ := misses_of_omitted sm om
  have ex' : ∃ s, ∀ n, ¬InB s (seg (L n) (R n)) := by
    refine ⟨2^h-1,fun n => ?_⟩
    have := rank_le ms (L n) (R n-L n)
    rwa [Nat.add_sub_of_le (by have := LR n; omega)] at this
  have spec := Nat.find_spec ex'
  have lo := fun m => Nat.find_min (H := ex') (m := m)
  generalize Nat.find ex' = s at *
  cases s with
  | zero => exact (spec 0 (Place.mixed (LR 0))).elim
  | succ s =>
    have := lo s (by omega)
    push Not at this
    obtain ⟨n,hn⟩ := this
    exact ⟨s,⟨n+6,by omega,by rwa [Nat.add_sub_cancel]⟩,spec⟩

lemma Cp.high {R' : ℕ} (g : Cp q (L n) (R n) m) (h : InB R' (seg (L n) (R n))) :
    InB R' (seg (L m) (R m)) := by
  obtain ⟨c,l,r,g⟩ := g
  exact Place.sub_seg l (Nat.le_add_right _ _) r (by rwa [g.word])

theorem shift {R' : ℕ} (hS : S ⊆ Tests) (hq : 5 ≤ q) (g : Ix q s S) (hi : i ≤ q)
    (h : High R' i) : 5 ≤ s ∧ High R' (i+s-1) ∧ High R' (i+s) := by
  obtain ⟨p,hp,y,g,l,l'⟩ := g
  have s6 := index_large hS hp hq g l'
  have pe := (test_bounds (hS hp)).2.2
  obtain ⟨i6,h⟩ := h
  obtain ⟨a1,a2⟩ := round (hS hp) g l l' s6 (n := i-6) (r := 0) (by omega)
  refine ⟨by omega,⟨by omega,?_⟩,by omega,?_⟩
  · rw [show i+s-1-6 = i-6+(s-1) by omega]; exact a2.high h
  · rw [show i+s-6 = i-6+s by omega]; exact a1.high h

lemma split_bits (g : Sp t p y) : Strips.Split p.1 y t :=
  ⟨g.1.2.bits.symm,fun h => g.2 h.symm⟩

lemma carry (w : seg c (c+(b-a)) = seg a b) (l : a ≤ x) (r : x ≤ b) :
    P (c+(x-a))+P a = P x+P c := by
  apply sum_move _ l
  have : seg a (a+(b-a)) = seg c (c+(b-a)) := by rw [w,Nat.add_sub_of_le (l.trans r)]
  have q : At 0 a b c := ⟨w,by simp [phs]⟩
  simpa using (q.sub (x := a) (z := x) le_rfl l r).word

/-- A split at t makes the interval of index t+e low. -/
theorem low {R' : ℕ} (hS : S ⊆ Tests) (dp : Deep S) (mx : Max' R') (hp : p ∈ S) (ht : 6 ≤ t)
    (g : Sp t p y) : ¬High R' (t+e p) := by
  rintro ⟨_,hi⟩
  have hT := hS hp
  have pb := test_bounds hT
  have y3 : 3 ≤ y := by have := g.1.1; omega
  obtain ⟨j,l,l'⟩ := locate (small hT g.1 (by omega))
  set n := t+e p-6 with hn
  have ins := inside hT n
  rw [show n+6-e p = t by omega,show n+5-e p = t-1 by omega] at ins
  have o := LR n
  obtain ⟨a1,a2,a3⟩ := move hT (h := t) (r := 0) (by rw [Nat.zero_add]; exact g.1) l l' ins.1.1
    (by omega) ins.1.2
  obtain ⟨b1,b2,b3⟩ := move hT (h := t-1) (r := 0) (g.1.weaken (by omega)) l l' ins.2.1
    (by omega) ins.2.2
  have s0 := Band.padSplits (m := 0) (n := t) pb.1 y3 (by rw [Nat.zero_add]; exact split_bits g)
  have s1 := Band.padSplits (m := 1) (n := t-1) pb.1 y3
    (by rw [show 1+(t-1) = t by omega]; exact split_bits g)
  have full0 := (Place.pads pb.1 pb.2.1 y3 t 0).mpr (by rw [Nat.zero_add]; exact g.1.seed hT)
  have full1 := (Place.pads pb.1 pb.2.1 y3 (t-1) 0).mpr ((g.1.seed hT).weaken (by omega))
  have ne0 : (left^[t] p.1).bodd ≠ (left^[t] y).bodd := Strips.diff s0
  obtain ⟨eq1,d1⟩ := Strips.dropBit s1
  have ne1 := Strips.diff d1
  have c1 := carry full1.word ins.2.1 (by omega)
  set x3 := left^[t] y+(L n-left^[t] p.1)
  set x2 := left^[t-1] y+(L n-left^[t-1] p.1)
  have par3 : (L n).bodd ≠ x3.bodd := by
    have : L n = left^[t] p.1+(L n-left^[t] p.1) := by omega
    intro h
    rw [this,Nat.bodd_add] at h
    change _ = (left^[t] y+(L n-left^[t] p.1)).bodd at h
    rw [Nat.bodd_add] at h
    exact ne0 (by simpa using h)
  have par2 : (L n).bodd = x2.bodd := by
    have : L n = left^[t-1] p.1+(L n-left^[t-1] p.1) := by omega
    change _ = (left^[t-1] y+(L n-left^[t-1] p.1)).bodd
    rw [Nat.bodd_add,← eq1,← Nat.bodd_add,← this]
  have ppar : (P (L n)).bodd ≠ (P x2).bodd := by
    intro h
    have := congrArg Nat.bodd c1
    rw [Nat.bodd_add,Nat.bodd_add] at this
    change ((P x2).bodd ^^ _) = _ at this
    rw [← h] at this
    exact ne1 (by simpa using this)
  obtain ⟨m,J⟩ := joint hS dp 2 (n+j+t)
  have cp (N x : ℕ) (hN : N ≤ n+j+t) (h1 : L N ≤ x) (h2 : x+(R n-L n) ≤ R N) :
      ∃ E, L m ≤ E ∧ E+(R n-L n) ≤ R m ∧ seg E (E+(R n-L n)) = seg x (x+(R n-L n)) ∧
        x.bodd = E.bodd ∧ (P x).bodd = (P E).bodd := by
    obtain ⟨c,l1,l2,f⟩ := J N hN
    have f := f.sub h1 (Nat.le_add_right _ _) h2
    have w := f.word
    have b := f.bits.symm
    rw [Nat.add_sub_cancel_left] at w
    rw [phs_succ 1 x,phs_succ 1 (c+(x-L N)),phs_succ 0 (P x),phs_succ 0 (P (c+(x-L N))),
      List.cons.injEq,List.cons.injEq] at b
    exact ⟨_,by omega,by omega,w,b.1,b.2.1⟩
  obtain ⟨E1,p1,q1,w1,r1,t1⟩ := cp n (L n) (by omega) le_rfl (by omega)
  obtain ⟨E2,p2,q2,w2,r2,t2⟩ := cp (j+(t-1)) x2 (by omega) b1 b2
  obtain ⟨E3,p3,q3,w3,r3,t3⟩ := cp (j+t) x3 (by omega) a1 a2
  refine mx.2 m (Place.three (n := R n-L n) (U := seg (L n) (R n)) hi p1 p2 p3 q1 q2 q3
    (by rw [w1,Nat.add_sub_of_le (by omega)]) (w2.trans b3.word) (w3.trans a3.word) ?_ ?_ ?_)
  · rw [← r1,← r2]; exact par2
  · rw [← t1,← t2]; exact ppar
  · rw [← r1,← r3]; exact par3

lemma highs {R' : ℕ} (hS : S ⊆ Tests) (dp : Deep S) (mx : Max' R') (N : ℕ) :
    ∃ i ≥ N, High R' i := by
  induction N with
  | zero => obtain ⟨i,h⟩ := mx.1; exact ⟨i,Nat.zero_le _,h⟩
  | succ N ih =>
    obtain ⟨i,l,h⟩ := ih
    obtain ⟨p,hp,y,g⟩ := dp (i+5)
    obtain ⟨s,_,l1,l2⟩ := index_of hS hp (by omega) g
    obtain ⟨s5,_,h2⟩ := shift hS (by omega) ⟨p,hp,y,g,l1,l2⟩ (Nat.le_add_right i 5) h
    exact ⟨i+s,by omega,h2⟩

lemma lows {R' : ℕ} (hS : S ⊆ Tests) (g : Large S) (mx : Max' R') (N : ℕ) :
    ∃ i ≥ N, ¬High R' i := by
  obtain ⟨t,l,p,hp,y,h⟩ := g (N+6)
  exact ⟨t+e p,by omega,low hS g.deep mx hp (by omega) h⟩

lemma spread {H : ℕ → Prop} {v : ℕ} (hv : 1 ≤ v) (h0 : H i)
    (step : ∀ i, H i → H (i+v) ∧ H (i+v+1)) : ∀ n ≥ i+v*v, H n := by
  have all (n : ℕ) : ∀ r ≤ n, H (i+n*v+r) := by
    induction n with
    | zero => intro r hr; obtain rfl : r = 0 := by omega
              simpa using h0
    | succ n ih =>
      intro r hr
      rcases (show r ≤ n ∨ r = n+1 by omega) with l | rfl
      · have := (step _ (ih r l)).1
        rwa [show i+n*v+r+v = i+(n+1)*v+r by ring] at this
      · have := (step _ (ih n le_rfl)).2
        rwa [show i+n*v+n+v+1 = i+(n+1)*v+(n+1) by ring] at this
  intro n hn
  have hd := Nat.div_add_mod (n-i) v
  have hm := Nat.mod_lt (n-i) (show 0 < v by omega)
  have hq : v ≤ (n-i)/v := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have := all ((n-i)/v) ((n-i)%v) (by omega)
  rw [Nat.mul_comm] at hd
  rwa [show i+(n-i)/v*v+(n-i)%v = n by omega] at this

/-- Under the hypotheses no qualifying cut is an exact tie. -/
theorem no_tie {R' : ℕ} (hS : S ⊆ Tests) (g : Large S) (mx : Max' R') (hp : p ∈ S) :
    ¬∀ q, M q p y := by
  intro tie
  obtain ⟨s,s6,l1,l2⟩ := index_of hS hp le_rfl (tie 5)
  have pe := (test_bounds (hS hp)).2.2
  obtain ⟨i,h⟩ := mx.1
  have all := spread (H := High R') (v := s-1) (by omega) h fun i hi => by
    obtain ⟨_,a1,a2⟩ := shift hS (by omega) ⟨p,hp,y,tie (i+5),l1,l2⟩ (Nat.le_add_right i 5) hi
    refine ⟨by rwa [show i+(s-1) = i+s-1 by omega],by rwa [show i+(s-1)+1 = i+s by omega]⟩
  obtain ⟨n,hn,f⟩ := lows hS g mx (i+(s-1)*(s-1))
  exact f (all n hn)

/-! ### The jump -/

/-- The least cut passing any selected test. -/
noncomputable def d (S : Set (ℕ × ℕ)) (q : ℕ) := sInf {y | ∃ p ∈ S, M q p y}
/-- The least available shift index. -/
noncomputable def κ (S : Set (ℕ × ℕ)) (q : ℕ) := sInf {s | Ix q s S}

lemma d_spec (dp : Deep S) (q : ℕ) : ∃ p ∈ S, M q p (d S q) := by
  obtain ⟨p,hp,y,g⟩ := dp q
  exact Nat.sInf_mem (s := {y | ∃ p ∈ S, M q p y}) ⟨y,p,hp,g⟩

lemma d_le (hp : p ∈ S) (g : M q p y) : d S q ≤ y := Nat.sInf_le ⟨p,hp,g⟩

lemma κ_spec (hS : S ⊆ Tests) (dp : Deep S) (hq : 5 ≤ q) : Ix q (κ S q) S := by
  obtain ⟨p,hp,y,g⟩ := dp q
  obtain ⟨s,_,l1,l2⟩ := index_of hS hp hq g
  exact Nat.sInf_mem (s := {s | Ix q s S}) ⟨s,p,hp,y,g,l1,l2⟩

lemma κ_le (g : Ix q s S) : κ S q ≤ s := Nat.sInf_le g

lemma κ_grow (hS : S ⊆ Tests) (dp : Deep S) (nt : ∀ p ∈ S, ∀ y, ¬∀ q, M q p y) (N : ℕ) :
    ∃ q, N < κ S q := by
  classical
  have fail (p : ℕ × ℕ) (y : ℕ) : ∃ Q, p ∈ S → ¬M Q p y := by
    by_cases hp : p ∈ S
    · obtain ⟨q,h⟩ := not_forall.mp (nt p hp y); exact ⟨q,fun _ => h⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose f hf using fail
  let W := (Finset.range (Kol.u (N+2))).sup fun y => f (4,4) y+f (4,5) y+f (5,6) y
  refine ⟨W+5,?_⟩
  by_contra! l
  obtain ⟨p,hp,y,g,_,l2⟩ := κ_spec hS dp (show 5 ≤ W+5 by omega)
  have pe := (test_bounds (hS hp)).2.2
  have yl := l2.trans_le (u_mono (show κ S (W+5)+e p+1 ≤ N+2 by omega))
  have b := Finset.le_sup (f := fun y => f (4,4) y+f (4,5) y+f (5,6) y) (Finset.mem_range.mpr yl)
  apply hf p y hp
  apply g.weaken
  change f (4,4) y+f (4,5) y+f (5,6) y ≤ W at b
  rcases cases_test (hS hp) with rfl | rfl | rfl <;> omega

lemma u_growth (hi : 1 ≤ i) (r : ℕ) :
    (4/3:ℝ)^r*((Kol.u i:ℝ)-2) ≤ (Kol.u (i+r):ℝ)-2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : (4*Kol.u (i+r):ℝ) ≤ 3*Kol.u (i+r+1)+2 := by
      have g := P_growth (show 2 ≤ Kol.u (i+r) from u_mono (Nat.zero_le _))
      rw [show P 2 = 3 by decide,← Place.u_succ] at g
      have : 3 ≤ Kol.u (i+r+1) := u_mono (show 1 ≤ i+r+1 by omega)
      exact_mod_cast (show 4*Kol.u (i+r) ≤ 3*Kol.u (i+r+1)+2 by omega)
    rw [pow_succ,← Nat.add_assoc]
    nlinarith

/-- The claim for any nonempty selection of the three tests. -/
theorem jump (hS : S ⊆ Tests) (g : Large S) (o : ¬Seeds.Universal) :
    ∃ a : ℕ, ∀ N : ℕ, ∃ q : ℕ, q > N ∧ (∃ p ∈ S, ∃ y, Sp (q-1) p y) ∧
      (1/2)*(4/3:ℝ)^((q:ℤ)-a-1) ≤ (d S q:ℝ)/d S (q-1) := by
  have om : ∃ w, DB.Smooth w ∧ ¬∃ a, seg a (a+w.length) = w := by
    unfold Seeds.Universal at o
    push Not at o
    obtain ⟨w,h1,h2⟩ := o
    exact ⟨w,h1,h2⟩
  obtain ⟨w,sm,om⟩ := om
  obtain ⟨R',mx⟩ := maximum sm om
  have dp := g.deep
  have nn (i : ℕ) : ¬¬High R' i ↔ High R' i := not_not
  obtain ⟨a,_,cr⟩ := crossing (F := fun i => ¬High R' i) (κ := κ S) (h₀ := 6) (Q := 6)
    (lows hS g mx) (fun N => by simpa only [nn] using highs hS dp mx N)
    (κ_grow hS dp fun p hp y => no_tie hS g mx hp)
    (fun q hq => by
      obtain ⟨p,hp,y,h,_,l2⟩ := κ_spec hS dp (show 5 ≤ q by omega)
      have := index_large hS hp (by omega) h l2
      have := (test_bounds (hS hp)).2.2
      omega)
    (fun q hq h _ hl f => by
      rw [nn] at f ⊢
      rw [nn]
      exact (shift hS (by omega) (κ_spec hS dp (by omega)) hl.le f).2)
  refine ⟨a+1,fun N => ?_⟩
  obtain ⟨q,hq,lt,le⟩ := cr (N+a+10)
  obtain ⟨p,hp,y,h,l1,l2⟩ := κ_spec hS dp (show 5 ≤ q-1 by omega)
  refine ⟨q,by omega,⟨p,hp,y,h,fun b => ?_⟩,?_⟩
  · rw [show q-1+1 = q by omega] at b
    have := κ_le (S := S) (q := q) ⟨p,hp,y,⟨h.1,h.2.word,b⟩,l1,l2⟩
    omega
  · obtain ⟨p',hp',h'⟩ := d_spec dp q
    obtain ⟨s,_,m1,m2⟩ := index_of hS hp' (show 5 ≤ q by omega) h'
    have ks := κ_le (S := S) ⟨p',hp',_,h',m1,m2⟩
    have up := (u_mono (show κ S q ≤ s+e p' by omega)).trans m1
    have pe := (test_bounds (hS hp)).2.2
    have dn := (d_le hp h).trans (l2.le.trans (u_mono
      (show κ S (q-1)+e p+1 ≤ κ S (q-1)+2 by omega)))
    have pos : 0 < d S (q-1) := by
      obtain ⟨p,_,h⟩ := d_spec dp (q-1); have := h.1; omega
    have gr := u_growth (show 1 ≤ κ S (q-1)+2 by omega) (κ S q-(κ S (q-1)+2))
    rw [show κ S (q-1)+2+(κ S q-(κ S (q-1)+2)) = κ S q by omega] at gr
    have u4 : (4:ℝ) ≤ Kol.u (κ S (q-1)+2) := by
      have := u_mono (show 2 ≤ κ S (q-1)+2 by omega)
      have e2 : 4 ≤ Kol.u 2 := by decide +kernel
      exact_mod_cast e2.trans this
    have x : (4/3:ℝ)^((q:ℤ)-(a+1:ℕ)-1) ≤ (4/3:ℝ)^(κ S q-(κ S (q-1)+2)) := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    have up : (Kol.u (κ S q):ℝ) ≤ d S q := by exact_mod_cast up
    have dn : (d S (q-1):ℝ) ≤ Kol.u (κ S (q-1)+2) := by exact_mod_cast dn
    have pos : (0:ℝ) < d S (q-1) := by exact_mod_cast pos
    rw [le_div_iff₀ pos]
    set X := (4/3:ℝ)^((q:ℤ)-(a+1:ℕ)-1)
    set Y := (4/3:ℝ)^(κ S q-(κ S (q-1)+2))
    have X0 : 0 < X := by positivity
    calc 1/2*X*d S (q-1) ≤ X*((Kol.u (κ S (q-1)+2):ℝ)-2) := by nlinarith
      _ ≤ Y*((Kol.u (κ S (q-1)+2):ℝ)-2) := mul_le_mul_of_nonneg_right x (by linarith)
      _ ≤ _ := by linarith

/-- Existence and divergence give unbounded finite splits. -/
theorem large_of (dp : Deep S) (dv : Tendsto (d S) atTop atTop) : Large S := by
  classical
  intro N
  obtain ⟨p,hp,h⟩ := d_spec dp N
  have ex' : ∃ r, ¬M (N+r) p (d S N) := by
    by_contra! f
    obtain ⟨Q,hQ⟩ := (tendsto_atTop.mp dv (d S N+1)).exists_forall_of_atTop
    have := hQ (N+Q) (by omega)
    have := d_le hp (f Q)
    omega
  have s := Nat.find_spec ex'
  have l := fun j => Nat.find_min (H := ex') (m := j)
  generalize Nat.find ex' = r at *
  have r0 : r ≠ 0 := by rintro rfl; exact s h
  have h1 : M (N+(r-1)) p (d S N) := by
    by_contra f; exact l (r-1) (by omega) f
  refine ⟨N+(r-1),by omega,p,hp,d S N,h1,fun b => s ?_⟩
  rw [show N+(r-1)+1 = N+r by omega] at b
  exact ⟨h1.1,h1.2.word,b⟩

/-- A finite exponential rate of the diverging search forces every smooth word to occur. -/
theorem rate_full (hS : S ⊆ Tests) (dp : Deep S) (dv : Tendsto (d S) atTop atTop) {c : ℝ}
    (lim : Tendsto (fun q : ℕ => Real.log (d S q)/q) atTop (𝓝 c)) : Seeds.Universal := by
  by_contra o
  obtain ⟨a,jp⟩ := jump hS (large_of dp dv) o
  refine rate_absurd (a := a+3) (fun r => ?_) (fun N => ?_) c lim
  · obtain ⟨p,_,h⟩ := d_spec dp r; have := h.1; omega
  · obtain ⟨q,hq,_,g⟩ := jp N
    refine ⟨q,hq,lt_of_lt_of_le ?_ g⟩
    have : (4/3:ℝ)^((q:ℤ)-a-1) = (4/3:ℝ)^((q:ℤ)-(a+3:ℕ)-1)*(4/3)^3 := by
      rw [← zpow_natCast (4/3:ℝ) 3,← zpow_add₀ (by norm_num)]
      congr 1; push_cast; ring
    rw [this]
    have p : (0:ℝ) < (4/3:ℝ)^((q:ℤ)-(a+3:ℕ)-1) := by positivity
    nlinarith

#print axioms small
#print axioms inside
#print axioms jump
#print axioms rate_full
end Kol.Entry
