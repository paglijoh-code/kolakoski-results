import Roots
import SupInst
import ParityLoss
import MarkedEnds
import LossGap
import GapReach

/-! results/returns/last-crossing: the last recurrent interval without strong supply. -/
namespace Kol.Cross
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs
variable {a b c d x y z r q n m N t i j u v s : ℕ}

/-- The least number of initial bits at which only finitely many copies remain is d. -/
def Depth (d a b : ℕ) := ∀ r, Far r a b ↔ r < d

lemma far_finite : Far r a b ↔ {c | At r a b c}.Infinite := by
  constructor
  · intro h
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B,hB⟩
    obtain ⟨c,l,p⟩ := h (B+1)
    have := hB (show c ∈ {c | At r a b c} from p)
    omega
  · intro h M
    obtain ⟨c,p,l⟩ := h.exists_gt M
    exact ⟨c,l.le,p⟩

lemma one_bit {x y : ℕ} : phs 1 x = phs 1 y ↔ x.bodd = y.bodd := by
  rw [phs_succ,phs_succ]
  simp [phs]

lemma depth_of (h : Far r a b) (g : ¬ Far (r+1) a b) : Depth (r+1) a b := fun q =>
  ⟨fun f => by by_contra! l; exact g (f.weaken l),fun l => h.weaken (by omega)⟩

/-! ### Iterated pads with one more letter at either side -/

lemma near (ab : a ≤ b+1) (n : ℕ) : left^[n] a ≤ right^[n] b+1 := by
  induction n with
  | zero => exact ab
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := P_mono ih
    have := P_next (right^[n] b)
    change P (left^[n] a)-1 ≤ P (right^[n] b)+1+1
    omega

lemma outer (ha : 5 ≤ a) (ab : a ≤ b+1) (n r : ℕ) :
    Far r (left^[n] a-1) (right^[n] b+1) ↔ Far (r+n) (a-1) (b+1) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have l5 := left_iter_ge (show 3 ≤ a by omega) n
    have nr := near ab n
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',show r+(n+1) = r+1+n by omega,
      ← ih (r+1)]
    generalize left^[n] a = L at *
    generalize right^[n] b = R at *
    change Far r (P L-1-1) (P R+1+1) ↔ _
    have g1 : P (L-1) < P L := P_lt_iff.mpr (by omega)
    have g2 : P R < P (R+1) := P_lt_iff.mpr (by omega)
    have g3 := P_mono nr
    have g4 := le_P L
    have g5 := P_next R
    refine (far_reduce (by omega) (by omega) ⟨by omega,?_,by omega,fun i hi => ?_⟩).2
    · rw [show L-1+1 = L by omega]; omega
    · have := P_mono (show i ≤ R by omega)
      omega

lemma outLeft (ha : 5 ≤ a) (ab : a ≤ b) (n r : ℕ) :
    Far r (left^[n] a-1) (right^[n] b) ↔ Far (r+n) (a-1) b := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have l5 := left_iter_ge (show 3 ≤ a by omega) n
    have nr := pads_le ab n
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',show r+(n+1) = r+1+n by omega,
      ← ih (r+1)]
    generalize left^[n] a = L at *
    generalize right^[n] b = R at *
    change Far r (P L-1-1) (P R+1) ↔ _
    have g1 : P (L-1) < P L := P_lt_iff.mpr (by omega)
    have g3 := P_mono nr
    have g4 := le_P L
    refine (far_reduce (by omega) (by omega) ⟨by omega,?_,by omega,fun i hi => ?_⟩).2
    · rw [show L-1+1 = L by omega]; omega
    · have := P_lt_iff.mpr hi
      omega

lemma outRight (ha : 4 ≤ a) (ab : a ≤ b) (n r : ℕ) :
    Far r (left^[n] a) (right^[n] b+1) ↔ Far (r+n) a (b+1) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have l5 := left_iter_ge (show 3 ≤ a by omega) n
    have nr := pads_le ab n
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',show r+(n+1) = r+1+n by omega,
      ← ih (r+1)]
    generalize left^[n] a = L at *
    generalize right^[n] b = R at *
    change Far r (P L-1) (P R+1+1) ↔ _
    have g1 : P L < P (L+1) := P_lt_iff.mpr (by omega)
    have g2 : P R < P (R+1) := P_lt_iff.mpr (by omega)
    have g3 := P_mono nr
    have g4 := le_P L
    refine (far_reduce (by omega) (by omega) ⟨by omega,by omega,by omega,fun i hi => ?_⟩).2
    have := P_mono (show i ≤ R by omega)
    omega

lemma strong_iff {a b c d : ℕ} (ab : a ≤ b) (cd : c ≤ d) (n : ℕ)
    (h : ∀ r, Far r a b ↔ Far (r+n) c d) : Strong a b ↔ Strong c d := by
  rw [← far_strong ab,← far_strong cd]
  exact ⟨fun g r => ((h r).mp (g r)).weaken (by omega),fun g r => (h r).mpr (g _)⟩

lemma strong_outer (ha : 5 ≤ a) (ab : a ≤ b+1) (n : ℕ) :
    Strong (left^[n] a-1) (right^[n] b+1) ↔ Strong (a-1) (b+1) :=
  strong_iff (by have := near ab n; omega) (by omega) n (outer ha ab n)
lemma strong_outLeft (ha : 5 ≤ a) (ab : a ≤ b) (n : ℕ) :
    Strong (left^[n] a-1) (right^[n] b) ↔ Strong (a-1) b :=
  strong_iff (by have := pads_le ab n; omega) (by omega) n (outLeft ha ab n)
lemma strong_outRight (ha : 4 ≤ a) (ab : a ≤ b) (n : ℕ) :
    Strong (left^[n] a) (right^[n] b+1) ↔ Strong a (b+1) :=
  strong_iff (by have := pads_le ab n; omega) (by omega) n (outRight ha ab n)
lemma strong_full (ha : 3 ≤ a) (ab : a ≤ b) (n : ℕ) :
    Strong (left^[n] a) (right^[n] b) ↔ Strong a b :=
  strong_iff (pads_le ab n) ab n (full_far ha ab n)

/-- A strong interval starting between consecutive iterated left ends of a and a+1 which reaches
beyond the iterated right end of a makes the site a+1 strong. -/
theorem reach (ha : 4 ≤ a) (n : ℕ) : ∀ t b, left^[n] a ≤ t → t < left^[n] (a+1) →
    right^[n] a+1 ≤ b → Strong t b → Strong a (a+1) := by
  induction n with
  | zero =>
    intro t b h1 h2 h3 h
    change a ≤ t at h1
    change t < a+1 at h2
    change a+1 ≤ b at h3
    exact h.sub (by omega) (by omega) h3
  | succ n ih =>
    intro t b h1 h2 h3 h
    have l5 := left_iter_ge (show 3 ≤ a by omega) n
    have ce := cell a n
    rw [Function.iterate_succ_apply'] at h1 h2 h3
    generalize hL : left^[n] a = L at *
    generalize hM : left^[n] (a+1) = M at *
    generalize hR : right^[n] a = R at *
    change P L-1 ≤ t at h1
    change t < P M-1 at h2
    change P R+1+1 ≤ b at h3
    have g3 := P_mono ce
    have g4 := le_P L
    have g5 := P_next R
    have g6 := P_mono (show 4 ≤ L by omega)
    rw [show P 4 = 6 by decide] at g6
    have h' := h.sub le_rfl (show t ≤ P R+1+1 by omega) h3
    obtain ⟨p,q,d⟩ := decoded_ex (x := t) (z := P R+1+1) (by omega)
    have s := sup_strong.reduce t _ p q (by omega) (by omega) d h'
    have e1 : L ≤ p := by
      by_contra! l
      have := P_mono (show p+1 ≤ L by omega)
      have := d.next
      omega
    have e2 : p < M := by
      by_contra! l
      have := P_mono l
      have := d.first
      omega
    have e3 : R+1 ≤ q := by
      by_contra! l
      have := P_mono (show q ≤ R by omega)
      have := d.last
      omega
    exact ih p q e1 e2 e3 s

/-! ### Letters occur late at both parities -/

theorem both (c p : Bool) (N : ℕ) : ∃ s ≥ N, k s = c ∧ s.bodd = p := by
  by_contra! h
  have alt : ∀ s ≥ N+1, k (s+1) ≠ k s := by
    intro s hs e
    by_cases q : s.bodd = p
    · have a1 := h s (by omega)
      have a2 := h (s+2) (by omega)
      have n1 := no_111 s
      have n2 := no_222 s
      have q' : (s+2).bodd = p := by simp [q]
      have b1 : k s ≠ c := fun g => a1 g q
      have b2 : k (s+2) ≠ c := fun g => a2 g q'
      revert n1 n2 b1 b2
      rw [e]
      cases k s <;> cases k (s+2) <;> cases c <;> simp
    · have a1 := h (s-1) (by omega)
      have a2 := h (s+1) (by omega)
      have n1 := no_111 (s-1)
      have n2 := no_222 (s-1)
      rw [show s-1+1 = s by omega,show s-1+2 = s+1 by omega] at n1 n2
      have q1 : (s+1).bodd = p := by
        rw [Nat.bodd_succ]; revert q; cases s.bodd <;> cases p <;> simp
      have q0 : (s-1).bodd = p := by
        have : (s-1+1).bodd = s.bodd := by rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.bodd_succ] at this
        revert q this; cases s.bodd <;> cases (s-1).bodd <;> cases p <;> simp
      have b1 : k (s-1) ≠ c := fun g => a1 g q0
      have b2 : k (s+1) ≠ c := fun g => a2 g q1
      revert n1 n2 b1 b2
      rw [e]
      cases k s <;> cases k (s-1) <;> cases c <;> simp
  have one : ∀ j ≥ N+1, k j = false := by
    intro j hj
    by_contra g
    have := (next_double j).mp (by simpa using g)
    exact alt (P j) (hj.trans (le_P j)) this
  have := no_111 (N+1)
  rw [one (N+1) le_rfl,one (N+1+1) (by omega),one (N+1+2) (by omega)] at this
  simp at this

lemma letter_far (s : ℕ) : Far 1 s (s+1) := by
  intro M
  obtain ⟨c,l,e,p⟩ := both (k s) s.bodd M
  refine ⟨c,l,?_,one_bit.mpr p⟩
  rw [show s+1-s = 1 by omega,seg_single,seg_single,e]

/-! ### The last exception -/

/-- [x,y] is a recurrent interval without strong supply, starting at or after cut 5. Its start is
greatest and then its length is least. -/
structure Last (x y : ℕ) : Prop where
  lo : 5 ≤ x
  le : x ≤ y
  far : Far 0 x y
  bad : ¬ Strong x y
  after : ∀ u v, x < u → u ≤ v → Far 0 u v → Strong u v
  short : ∀ v, x ≤ v → v < y → Far 0 x v → Strong x v

theorem exists_last (V : ∃ n₀, ∀ n ≥ n₀, EP n = 0) (F : ¬ Strong 5 5) : ∃ x y, Last x y := by
  classical
  have fin : BadPairs.Finite := (parity_equivalence.out 4 3).mp V
  obtain ⟨N,hN⟩ := common_cutoff fin
  let T : Set ℕ := {x | 5 ≤ x ∧ ∃ y ≥ x, Far 0 x y ∧ ¬ Strong x y}
  have ne : T.Nonempty := ⟨5,le_rfl,5,le_rfl,far_self 5,F⟩
  have bd : BddAbove T := ⟨N,fun x hx => by
    obtain ⟨_,y,xy,f,no⟩ := hx
    by_contra! l
    exact no (hN x l.le y xy f)⟩
  obtain ⟨h5,ex⟩ := Nat.sSup_mem ne bd
  generalize hx : sSup T = x at *
  have hy := Nat.find_spec ex
  refine ⟨x,Nat.find ex,h5,hy.1,hy.2.1,hy.2.2,fun u v l uv f => ?_,fun v xv l f => ?_⟩
  · by_contra no
    have := le_csSup bd (show u ∈ T from ⟨by omega,v,uv,f,no⟩)
    omega
  · by_contra no
    exact Nat.find_min ex l ⟨xv,f,no⟩

/-- Recurrence at the actual parity fails, so the depth is one. -/
theorem Last.not_one (h : Last x y) : ¬ Far 1 x y := by
  intro f
  have l := left_grows (show 3 ≤ x by have := h.lo; omega)
  have o := pads_le h.le 1
  have s := h.after (left x) (right y) (by omega) o ((far_pad (by have := h.lo; omega) h.le).mpr f)
  exact h.bad (s.unpad (by have := h.lo; omega) h.le)

theorem Last.depth (h : Last x y) : Depth 1 x y := depth_of h.far h.not_one

/-- No later copy of the word is at the same parity. -/
theorem Last.opposite (h : Last x y) (l : x < c) : ¬ At 1 x y c := by
  intro p
  have q := p.weaken (Nat.zero_le 1)
  have s := h.after c (c+(y-x)) l (Nat.le_add_right _ _) ((far_word q).mp h.far)
  apply h.not_one
  intro M
  obtain ⟨d,hd,g⟩ := (far_strong (Nat.le_add_right _ _)).mpr s 1 M
  exact ⟨d,hd,p.trans g⟩

theorem Last.parity (h : Last x y) (l : x < c) (e : seg c (c+(y-x)) = seg x y) :
    c.bodd = !x.bodd := by
  by_contra g
  exact h.opposite l ⟨e,one_bit.mpr (by revert g; cases c.bodd <;> cases x.bodd <;> simp)⟩

theorem Last.two (h : Last x y) : x+2 ≤ y := by
  by_contra! l
  have := h.le
  apply h.not_one
  rcases (show y = x ∨ y = x+1 by omega) with e | e
  · rw [e]
    intro M
    exact ⟨x+2*M,by omega,by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],one_bit.mpr (by simp)⟩
  · rw [e]; exact letter_far x

theorem Last.dropRight (h : Last x y) : Strong x (y-1) :=
  have := h.two
  h.short _ (by omega) (by omega) (h.far.sub le_rfl (by omega) (by omega))

theorem Last.dropLeft (h : Last x y) : Strong (x+1) y :=
  have := h.two
  h.after _ _ (by omega) (by omega) (h.far.sub (by omega) (by omega) le_rfl)

/-- At late copies of a deletion through one bit the missing letter is changed. -/
theorem Last.changedRight (h : Last x y) (l : x < c) (p : At 1 x (y-1) c) :
    k (c+(y-1-x)) = !k (y-1) := by
  have := h.two
  by_contra g
  have q := p.right (by omega) (by revert g; cases k (c+(y-1-x)) <;> cases k (y-1) <;> simp)
  rw [show y-1+1 = y by omega] at q
  exact h.opposite l q

theorem Last.changedLeft (h : Last x y) (l : x+1 < c) (p : At 1 (x+1) y c) :
    k (c-1) = !k x := by
  have := h.two
  by_contra g
  have q := p.left (by omega) (by omega) (by omega)
    (show k (c-1) = k (x+1-1) by revert g; cases k (c-1) <;> simp)
  exact h.opposite (by omega) q

/-! ### The band at cut 5 -/

lemma lefts_shift (n : ℕ) : left^[n+1] 5 = left^[n] 6 := by
  rw [Function.iterate_succ_apply,show left 5 = 6 by decide]

/-- W lies in the band of index i, or crosses it with one further letter at either side. -/
theorem Last.alternative (h : Last x y) (F : ¬ Strong 5 5) : ∃ i ≥ 1,
    left^[i] 5 ≤ x ∧ x < left^[i+1] 5 ∧
      (y ≤ right^[i] 5 ∨ x+1 = left^[i+1] 5 ∧ y = right^[i] 5+1) := by
  classical
  have ex : ∃ i, x < left^[i] 5 := ⟨x,by have := left_iter_ge (show 3 ≤ 5 by omega) x; omega⟩
  obtain ⟨i,hi⟩ : ∃ i, Nat.find ex = i+1 := ⟨Nat.find ex-1,by
    have : Nat.find ex ≠ 0 := fun e => by
      have g := Nat.find_spec ex
      rw [e] at g
      change x < 5 at g
      have := h.lo; omega
    omega⟩
  have up := Nat.find_spec ex
  rw [hi] at up
  have lo := not_lt.mp (Nat.find_min ex (show i < Nat.find ex by omega))
  have up6 := lefts_shift i ▸ up
  have tw := h.two
  have no : ∀ t b, left^[i] 5 ≤ t → t < left^[i] 6 → Strong t b → b ≤ right^[i] 5 := by
    intro t b h1 h2 s
    by_contra! l
    exact F ((reach (by omega) i t b h1 h2 l s).sub le_rfl le_rfl (by omega))
  have a1 := no x (y-1) lo up6 h.dropRight
  have alt : y ≤ right^[i] 5 ∨ x+1 = left^[i+1] 5 ∧ y = right^[i] 5+1 := by
    by_cases g : x+1 < left^[i] 6
    · exact Or.inl (no (x+1) y (by omega) g h.dropLeft)
    · rw [lefts_shift]; omega
  refine ⟨i,?_,lo,up,alt⟩
  by_contra! g
  obtain rfl : i = 0 := by omega
  change 5 ≤ x at lo
  change y ≤ 5 ∨ x+1 = 6 ∧ y = 5+1 at alt
  omega

/-! ### The crossing case -/

structure Crossing (i x y : ℕ) : Prop where
  last : Last x y
  bad : ¬ Strong 5 5
  pos : 1 ≤ i
  start : x+1 = left^[i+1] 5
  stop : y = right^[i] 5+1

lemma change_cut (h : k z ≠ k (z+1)) : ∃ c, P c = z+1 := by
  obtain ⟨c,h1,h2⟩ := exists_run (z+1)
  by_contra no
  have ne : P c ≠ z+1 := fun e => no ⟨c,e⟩
  have := P_next c
  have e : P c = z := by omega
  have t : k c = true := by
    by_contra g
    rw [P_succ] at h2
    have : k c = false := by simpa using g
    rw [this] at h2
    simp only [val,Bool.false_eq_true,ite_false] at h2
    omega
  exact h (by have := (next_double c).mp t; rw [e] at this; exact this.symm)

/-- A late copy of site 7 gives a late copy of cut 5. -/
lemma seven_five (h : Far r 6 7) : Far r 5 5 := by
  intro M
  obtain ⟨z,l,p⟩ := h (2*M+10)
  have kz : k z = false := by
    have := p.letter le_rfl (by omega)
    rwa [Nat.sub_self,Nat.add_zero,show k 6 = false by decide] at this
  cases g : k (z-1)
  · have o : k (z+1) = true := by
      have := no_111 (z-1)
      rw [show z-1+1 = z by omega,show z-1+2 = z+1 by omega,g,kz] at this
      simpa using this
    obtain ⟨c,hc⟩ := change_cut (z := z) (by rw [kz,o]; simp)
    have b := (p.sub (show 6 ≤ 7 by omega) le_rfl le_rfl).bits
    rw [show z+(7-6) = P c by omega,show 7 = P 5 by decide] at b
    have w : phs (r+1) c = phs (r+1) 5 := by
      rw [phs_succ,phs_succ,b,← k_P,hc,o]; rfl
    have := double c
    exact ⟨c,by omega,by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],
      truncBits (Nat.le_succ r) w⟩
  · have q := p.left (by omega) (by omega) (by omega) (show k (z-1) = k (6-1) by rw [g]; decide)
    exact ⟨z-1,by omega,q.sub (x := 5) (z := 5) le_rfl le_rfl (by omega)⟩

section
variable (h : Crossing i x y)
include h

lemma Crossing.start' : x = left^[i] 6-1 := by have := h.start; rw [lefts_shift] at this; omega

lemma Crossing.site (r : ℕ) : Far r x y ↔ Far (r+i) 5 6 := by
  rw [h.start',h.stop]
  exact outer (by omega) (by omega) i r

/-- s₆ = i+1. -/
theorem Crossing.six : Depth (i+1) 5 6 := by
  apply depth_of
  · have := (h.site 0).mp h.last.far
    rwa [Nat.zero_add] at this
  · intro f
    exact h.last.not_one ((h.site 1).mpr (by rwa [Nat.add_comm 1 i]))

lemma Crossing.seven_bad : ¬ Strong 6 7 := by
  intro s
  exact h.bad ((far_strong le_rfl).mp fun r => seven_five ((far_strong (by omega)).mpr s r))

lemma Crossing.seven_upper : ¬ Far i 6 7 := by
  intro f
  have g := (full_far (show 3 ≤ 6 by omega) (show 6 ≤ 7 by omega) i 0).mpr (by rwa [Nat.zero_add])
  have := h.start'
  have := left_iter_ge (show 3 ≤ 6 by omega) i
  have s := h.last.after _ _ (by omega) (pads_le (by omega) i) g
  exact h.seven_bad ((strong_full (by omega) (by omega) i).mp s)

/-- d₅ = i+1. -/
theorem Crossing.five : Depth (i+1) 5 5 := by
  apply depth_of (((h.six i).mpr (Nat.lt_succ_self i)).sub le_rfl le_rfl (by omega))
  intro f
  have g := (far_pad (by omega) le_rfl).mpr f
  rw [show left 5 = 6 by decide,show right 5 = 8 by decide] at g
  exact h.seven_upper (g.sub le_rfl (by omega) (by omega))

/-- s₇ = i. -/
theorem Crossing.seven : Depth i 6 7 := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by have := h.pos; omega⟩
  apply depth_of _ h.seven_upper
  have g := (far_pad (by omega) le_rfl).mpr ((h.five (j+1)).mpr (Nat.lt_succ_self _))
  rw [show left 5 = 6 by decide,show right 5 = 8 by decide] at g
  exact g.sub le_rfl (by omega) (by omega)

/-- d₃ = i+2. -/
theorem Crossing.three : Depth (i+2) 3 3 := by
  apply depth_of
  · intro M
    have no := h.seven_upper
    unfold Far at no
    push Not at no
    obtain ⟨A,hA⟩ := no
    obtain ⟨c,l,p⟩ := (h.six i).mpr (Nat.lt_succ_self i) (2*M+A+10)
    have kc : k c = true := by
      have := p.letter le_rfl (by omega)
      rwa [Nat.sub_self,Nat.add_zero,show k 5 = true by decide] at this
    have k1 : k (c+1) = true := by
      by_contra g
      have q := p.right (by omega) (show k (c+(6-5)) = k 6 by
        rw [show 6-5 = 1 by omega,show k 6 = false by decide]; simpa using g)
      exact hA _ (by omega) (q.sub (x := 6) (z := 7) (by omega) (by omega) (by omega))
    have k0 : k (c-1) = false := by
      have := no_222 (c-1)
      rw [show c-1+1 = c by omega,show c-1+2 = c+1 by omega,kc,k1] at this
      simpa using this
    obtain ⟨e,he⟩ := change_cut (z := c-1) (by rw [show c-1+1 = c by omega,k0,kc]; simp)
    rw [show c-1+1 = c by omega] at he
    have := double e
    refine ⟨e,by omega,by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],?_⟩
    rw [phs_succ,phs_succ,he,← k_P,he,kc,show P 3 = 5 by decide,p.bits]; rfl
  · intro f
    have no := mt (h.five (i+1)).mp (lt_irrefl _)
    apply no
    intro M
    obtain ⟨e,l,p⟩ := f M
    have b := p.bits
    rw [phs_succ (i+1),phs_succ (i+1)] at b
    exact ⟨P e,l.trans (le_P e),by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],
      (List.cons.inj b).2⟩

/-! ### The two families -/

theorem Crossing.strongSix : Strong 6 6 := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1,by have := h.pos; omega⟩
  have g := (full_far le_rfl le_rfl (n+1+1) 0).mpr
    (by rw [Nat.zero_add]; exact (h.three (n+1+1)).mpr (Nat.lt_succ_self _))
  have e1 : left^[n+1+1] 3 = left^[n] 5 := by
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]; rfl
  have e2 : right^[n+1+1] 3 = right^[n] 10 := by
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]; rfl
  have e3 : left^[n+1] 6 = left^[n] 8 := by rw [Function.iterate_succ_apply]; rfl
  rw [e1,e2] at g
  have st := h.start'
  rw [e3] at st
  have := left_iter_ge (show 3 ≤ 8 by omega) n
  have m := left_iter_mono (show 3 ≤ 5 by omega) (show 5 < 8 by omega) n
  have le := pads_le (show 8 ≤ 10 by omega) n
  have s := h.last.after _ _ (show x < left^[n] 8 by omega) le (g.sub m.le le le_rfl)
  have s' := (strong_full (by omega) (by omega) n).mp s
  exact Strong.unpad (a := 6) (b := 6) s' (by omega) le_rfl

theorem Crossing.strongSeven : Strong 7 8 := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1,by have := h.pos; omega⟩
  have s := h.last.dropRight
  rw [h.start',h.stop,Nat.add_sub_cancel] at s
  have e3 : left^[n+1] 6 = left^[n] 8 := by rw [Function.iterate_succ_apply]; rfl
  have e4 : right^[n+1] 5 = right^[n] 8 := by rw [Function.iterate_succ_apply]; rfl
  rw [e3,e4] at s
  exact (strong_outLeft (by omega) le_rfl n).mp s

end

/-- An interval of one of the two families. -/
def Listed (a b : ℕ) := ∃ t, (a = left^[t] 6 ∧ b = right^[t] 6) ∨ (a = left^[t] 7 ∧ b = right^[t] 8)

lemma mx_pad (ha : 5 ≤ a) (ab : a ≤ b) (s : Strong a b) (n1 : ¬ Strong (a-1) b)
    (n2 : ¬ Strong a (b+1)) (t : ℕ) : Mx Strong (left^[t] a) (right^[t] b) := by
  have l := left_iter_ge (show 3 ≤ a by omega) t
  have o := pads_le ab t
  refine ⟨by omega,o,(strong_full (by omega) ab t).mpr s,fun u v _ hu hv g => ⟨?_,?_⟩⟩
  · by_contra ne
    exact n1 ((strong_outLeft ha ab t).mp (g.sub (by omega) (by omega) hv))
  · by_contra ne
    exact n2 ((strong_outRight (by omega) ab t).mp (g.sub hu (by omega) (by omega)))

/-- The iterated pads of [6,6] and [7,8] cover all sites from site 9 on. -/
lemma covered (t : ℕ) : ∀ a, 8 ≤ a → a < right^[t+1] 6 → ∃ c d, Listed c d ∧ c ≤ a ∧ a+1 ≤ d := by
  induction t with
  | zero =>
    intro a h1 h2
    exact ⟨8,10,⟨1,Or.inl ⟨rfl,rfl⟩⟩,h1,by change a < 10 at h2; omega⟩
  | succ t ih =>
    intro a h1 h2
    by_cases g : a < right^[t+1] 6
    · exact ih a h1 g
    have e1 : left^[t+1] 7 = left^[t] 9 := by rw [Function.iterate_succ_apply]; rfl
    have e2 : right^[t+1] 6 = right^[t] 10 := by rw [Function.iterate_succ_apply]; rfl
    have e3 : right^[t+1] 8 = right^[t] 13 := by rw [Function.iterate_succ_apply]; rfl
    have e4 : left^[t+1+1] 6 = left^[t] 11 := by
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply]; rfl
    have o1 := pads_le (show 9 ≤ 10 by omega) t
    have o2 := pads_le (show 11 ≤ 13 by omega) t
    by_cases f : a < right^[t+1] 8
    · exact ⟨_,_,⟨t+1,Or.inr ⟨rfl,rfl⟩⟩,by omega,f⟩
    · exact ⟨_,_,⟨t+1+1,Or.inl ⟨rfl,rfl⟩⟩,by omega,h2⟩

/-- The maximal strong intervals with starts at least four in the crossing case. -/
theorem Crossing.maximal (h : Crossing i x y) (a b : ℕ) : Mx Strong a b ↔ Listed a b := by
  have n5 : ∀ {u v}, u ≤ 5 → 5 ≤ v → ¬ Strong u v := fun hu hv s =>
    h.bad (s.sub hu le_rfl hv)
  have n7 : ∀ {u v}, u ≤ 6 → 7 ≤ v → ¬ Strong u v := fun hu hv s =>
    h.seven_bad (s.sub hu (by omega) hv)
  have n9 : ¬ Strong 7 9 := by
    intro s
    have := (strong_outer (a := 6) (b := 5) (by omega) (by omega) 1).mp s
    exact n5 le_rfl (by omega) this
  have mem : ∀ c d, Listed c d → Mx Strong c d := by
    rintro c d ⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact mx_pad (by omega) le_rfl h.strongSix (n5 (by omega) (by omega))
        (n7 le_rfl (by omega)) t
    · exact mx_pad (by omega) (by omega) h.strongSeven (n7 (by omega) (by omega)) n9 t
  refine ⟨?_,mem a b⟩
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    intro m
    obtain ⟨a4,ab,s,mx⟩ := m
    rcases (show a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ 8 ≤ a by omega) with rfl | rfl | rfl | rfl | a8
    · have p := s.pad (by omega) ab
      rw [show left 4 = 5 by decide] at p
      have := le_P b
      exact (n5 le_rfl (by unfold right; omega) p).elim
    · exact (n5 le_rfl ab s).elim
    · have : b = 6 := by by_contra ne; exact n7 le_rfl (by omega) s
      exact ⟨0,Or.inl ⟨rfl,this⟩⟩
    · have : b < 9 := by by_contra! l; exact n9 (s.sub le_rfl (by omega) l)
      have := (mx 7 (max b 8) (by omega) le_rfl (le_max_left _ _) (by
        rw [max_eq_right (by omega)]; exact h.strongSeven)).2
      exact ⟨0,Or.inr ⟨rfl,by change b = 8; omega⟩⟩
    by_cases w : b ≤ a+1
    · obtain ⟨c,d,l,ca,ad⟩ := covered a a a8 (by have := right_ge 6 (a+1); have := left_iter_ge (show 3 ≤ 6 by omega) (a+1); have := pads_le (le_refl 6) (a+1); omega)
      have g := mem c d l
      obtain ⟨rfl,rfl⟩ := mx c d g.1 ca (by omega) g.2.2.1
      exact l
    obtain ⟨u,v,de⟩ := decoded_ex (x := a) (z := b) (by omega)
    have uv := (far_reduce (r := 0) (by omega) (by omega) de).1
    have su := sup_strong.reduce a b u v a4 (by omega) de s
    have u5 : 5 ≤ u := by
      by_contra! l
      have := P_mono (show u+1 ≤ 5 by omega)
      rw [show P 5 = 7 by decide] at this
      have := de.next; omega
    have pu := le_P u
    have hf := de.first
    have hl := de.last
    obtain ⟨e1,e2⟩ := mx (left u) (right v) (by have := left_grows (show 3 ≤ u by omega); omega)
      (by unfold left; omega) (by unfold right; omega) (su.pad (by omega) uv)
    have lg := left_grows (show 3 ≤ u by omega)
    have mu : Mx Strong u v := by
      refine ⟨by omega,uv,su,fun p q p4 hp hq g => ?_⟩
      have m1 := P_mono hp
      have m2 := P_mono hq
      obtain ⟨f1,f2⟩ := mx (left p) (right q) (by have := left_grows (show 3 ≤ p by omega); omega)
        (by rw [← e1]; unfold left; omega) (by rw [← e2]; unfold right; omega)
        (g.pad (by omega) (by omega))
      exact ⟨left_inj (by omega) (by omega) (by rw [f1,e1]),
        P_strictMono.injective (by unfold right at f2 e2; omega)⟩
    obtain ⟨t,⟨g1,g2⟩ | ⟨g1,g2⟩⟩ := ih u (by omega) v mu
    · exact ⟨t+1,Or.inl ⟨by rw [Function.iterate_succ_apply',← g1,e1],
        by rw [Function.iterate_succ_apply',← g2,e2]⟩⟩
    · exact ⟨t+1,Or.inr ⟨by rw [Function.iterate_succ_apply',← g1,e1],
        by rw [Function.iterate_succ_apply',← g2,e2]⟩⟩

#print axioms exists_last
#print axioms Last.alternative
#print axioms Crossing.maximal
#print axioms Crossing.three
#print axioms Crossing.seven
end Kol.Cross
