import MarkedEnds
import RestartParse

/-! cut-three-marked-defects: a band around cut 3 without a later copy, traced to a short middle
whose two flanks return separately but not together. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Filter
variable {a b c x y z r q n m N t u v d j J : ℕ}

/-- A later marked copy of the middle (x,z] with its left flank. The mark is at x. -/
def CopyL (r x z : ℕ) := ∃ y > x, phs r y = phs r x ∧ seg (y-1) (y+(z-x)) = seg (x-1) z
/-- A later marked copy of the middle (x,z] with its right flank. -/
def CopyR (r x z : ℕ) := ∃ y > x, phs r y = phs r x ∧ seg y (y+(z-x)+1) = seg x (z+1)
/-- A later marked copy of the middle (x,z] with both flanks. -/
def CopyLR (r x z : ℕ) :=
  ∃ y > x, phs r y = phs r x ∧ seg (y-1) (y+(z-x)+1) = seg (x-1) (z+1)

/-- A middle of length zero or one that is a defect at precision r. -/
structure Defect (r x z : ℕ) : Prop where
  pos : 1 ≤ x
  lo : x ≤ z
  hi : z ≤ x+1
  left : CopyL r x z
  right : CopyR r x z
  both : ¬ CopyLR r x z

lemma mark_back (hx : 1 ≤ x) (xv : x ≤ v) (n : ℕ) (e : v = x+n) :
    (∃ y > x, phs r y = phs r x ∧ seg (y-1) (y+n) = seg (x-1) v) ↔ Hit r (x-1) v := by
  constructor
  · rintro ⟨y,l,h,w⟩
    refine ⟨y-1,by omega,by rw [← w]; congr 1; omega,?_⟩
    rw [seg_cons (show y-1 < y+n by omega),seg_cons (show x-1 < v by omega)] at w
    have := (List.cons.inj w).1
    apply (Dek.phs_step_iff this).mp
    rwa [Nat.sub_add_cancel hx,Nat.sub_add_cancel (by omega)]
  · rintro ⟨c,l,p⟩
    have q := (p.sub (x := x) (z := v) (by omega) xv le_rfl).bits
    rw [show c+(x-(x-1)) = c+1 by omega] at q
    refine ⟨c+1,by omega,q,?_⟩
    rw [← p.word]
    congr 1; omega

lemma copyL_iff (hx : 1 ≤ x) (xz : x ≤ z) : CopyL r x z ↔ Hit r (x-1) z :=
  mark_back hx xz (z-x) (by omega)

lemma copyLR_iff (hx : 1 ≤ x) (xz : x ≤ z) : CopyLR r x z ↔ Hit r (x-1) (z+1) :=
  mark_back hx (by omega) (z-x+1) (by omega)

lemma copyR_iff (xz : x ≤ z) : CopyR r x z ↔ Hit r x (z+1) := by
  constructor
  · rintro ⟨y,l,h,w⟩
    exact ⟨y,l,by rw [← w]; congr 1; omega,h⟩
  · rintro ⟨y,l,p⟩
    exact ⟨y,l,p.bits,by rw [← p.word]; congr 1; omega⟩

/-! ### Decoding -/

/-- The padded expansion of a middle, without flanks and with either flank or both: one bit of
the mark is traded in each case. -/
theorem decode_flanks (hx : 2 ≤ x) (xz : x ≤ z) (r : ℕ) :
    (Hit r (left x) (right z) ↔ Hit (r+1) x z) ∧
    (CopyL r (left x) (right z) ↔ CopyL (r+1) x z) ∧
    (CopyR r (left x) (right z) ↔ CopyR (r+1) x z) ∧
    (CopyLR r (left x) (right z) ↔ CopyLR (r+1) x z) := by
  have p := le_P x
  have p1 := P_lt_iff.mpr (show x-1 < x by omega)
  have p2 : 3 ≤ P x := by
    have := P_mono hx
    rwa [show P 2 = 3 by decide] at this
  have q := P_mono xz
  have q1 := P_lt_iff.mpr (show z < z+1 by omega)
  have l1 : 1 ≤ left x := by unfold left; omega
  have lr : left x ≤ right z := by unfold left right; omega
  have pc : P (x-1+1) = P x := by rw [Nat.sub_add_cancel (by omega)]
  have pr : ∀ i < z+1, P i ≤ P z := fun i h => P_mono (by omega)
  rw [copyL_iff l1 lr,copyR_iff lr,copyLR_iff l1 lr,copyL_iff (by omega) xz,copyR_iff xz,
    copyLR_iff (by omega) xz]
  refine ⟨hit_pad (by omega) xz,(reduce (by unfold left; omega) (by unfold left right; omega) ?_).2,
    (reduce l1 (by unfold left right; omega) ?_).2,
    (reduce (by unfold left; omega) (by unfold left right; omega) ?_).2⟩
  · refine ⟨by unfold left; omega,by unfold left; omega,
      by unfold right; omega,fun i h => ?_⟩
    have := P_lt_iff.mpr h
    unfold right; omega
  · refine ⟨by unfold left; omega,?_,by unfold right; omega,fun i h => ?_⟩
    · have := P_lt_iff.mpr (show x < x+1 by omega)
      unfold left; omega
    · have := pr i h
      unfold right; omega
  · refine ⟨by unfold left; omega,by unfold left; omega,
      by unfold right; omega,fun i h => ?_⟩
    have := pr i h
    unfold right; omega

/-- A new flank equals the adjacent pad exactly when the old flank is 2. -/
theorem flank_pad (hx : 2 ≤ x) (z : ℕ) :
    (k (left x-1) = k (left x) ↔ k (x-1) = true) ∧ (k (right z) = k (right z-1) ↔ k z = true) := by
  constructor
  · rw [prev_double x hx]
    unfold left
    rw [show P x-1-1 = P x-2 by omega]
  · unfold right
    rw [Nat.add_sub_cancel]
    exact SQ.run_len z |>.symm

/-! ### The equivalence -/

lemma left_le_iter (d : ℕ) : 3+d ≤ left^[d] 3 := grows le_rfl d

/-- The middle and both flanks lie inside the d-th interval around cut 3. -/
def Inside (d x z : ℕ) := left^[d] 3 ≤ x-1 ∧ z+1 ≤ right^[d] 3

lemma descend (n : ℕ) : ∀ d r x z, z-x = n → 1 ≤ x → x ≤ z → Inside d x z →
    CopyL r x z → CopyR r x z → ¬ CopyLR r x z →
    ∃ d' r' x' z', 1 ≤ d' ∧ d'+r' = d+r ∧ Defect r' x' z' ∧ Inside d' x' z' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d r x z len hx xz ins hl hr hb
  have g := left_le_iter d
  obtain _|d := d
  · have := ins.1
    have := ins.2
    simp only [Function.iterate_zero,id_eq] at *
    omega
  by_cases short : z ≤ x+1
  · exact ⟨d+1,r,x,z,by omega,rfl,⟨hx,xz,short,hl,hr,hb⟩,ins⟩
  have x4 : 4 ≤ x := by have := ins.1; omega
  rw [copyL_iff hx xz] at hl
  rw [copyR_iff xz] at hr
  rw [copyLR_iff hx xz] at hb
  -- the middle starts and ends with a change
  have start : k x ≠ k (x+1) := by
    intro e
    obtain ⟨y,l,p⟩ := hr
    have i := p.letter (x := x) le_rfl (by omega)
    have j := p.letter (x := x+1) (by omega) (by omega)
    rw [Nat.sub_self,Nat.add_zero] at i
    rw [Nat.add_sub_cancel_left] at j
    exact hb ⟨y-1,by omega,p.left hx (by omega) (by omega) (by
      rw [triple_start (i.trans (e.trans j.symm)) (by omega),triple_start e hx,i])⟩
  have stop : k (z-2) ≠ k (z-1) := by
    intro e
    obtain ⟨y,l,p⟩ := hl
    have i := p.letter (x := z-2) (by omega) (by omega)
    have j := p.letter (x := z-1) (by omega) (by omega)
    rw [show y+(z-1-(x-1)) = y+(z-2-(x-1))+1 by omega] at j
    have s := triple_end (i.trans (e.trans j.symm))
    have e' : k (z-2) = k (z-2+1) := by rw [e]; congr 1; omega
    have t := triple_end e'
    rw [show z-2+2 = z by omega] at t
    refine hb ⟨y,l,p.right (by omega) ?_⟩
    rw [show y+(z-(x-1)) = y+(z-2-(x-1))+2 by omega,s,i,← t]
  obtain ⟨u,hu⟩ := Restart.start (x := x+1) (by omega) (by simpa using start)
  obtain ⟨v,hv⟩ := Restart.start (x := z-1) (by omega) (by
    rw [show z-1-1 = z-2 by omega]; exact stop)
  have uv : u ≤ v := by
    by_contra! g
    have := P_lt_iff.mpr g
    omega
  have u2 : 2 ≤ u := by
    by_contra! g
    have := P_mono (show u ≤ 1 by omega)
    rw [show P 1 = 1 by decide] at this
    omega
  have ex : x = left u := by unfold left; omega
  have ez : z = right v := by unfold right; omega
  obtain ⟨_,D1,D2,D3⟩ := decode_flanks u2 uv r
  have inn : Inside d u v := by
    obtain ⟨i1,i2⟩ := ins
    rw [Function.iterate_succ_apply'] at i1 i2
    constructor
    · by_contra! g
      have := lm (show u ≤ left^[d] 3 by omega)
      omega
    · by_contra! g
      have := rm (show right^[d] 3 ≤ v by omega)
      omega
  have small : v-u < n := by
    have := RO.sub_le_P_sub u (v-u)
    rw [show u+(v-u) = v by omega] at this
    omega
  obtain ⟨d',r',x',z',h1,h2,h3⟩ := ih (v-u) small d (r+1) u v rfl (by omega) uv inn
    (D1.mp (by rw [← ex,← ez]; exact (copyL_iff hx xz).mpr hl))
    (D2.mp (by rw [← ex,← ez]; exact (copyR_iff xz).mpr hr))
    (fun h => hb ((copyLR_iff hx xz).mp (by rw [ex,ez]; exact D3.mpr h)))
  exact ⟨d',r',x',z',h1,by omega,h3⟩

lemma letter_hit (p : ℕ) : Hit 0 p (p+1) := by
  obtain ⟨q,hq,e⟩ : ∃ q > p, k q = k p := by
    cases h : k p
    · refine ⟨P (2*(p+1)),by have := le_P (2*(p+1)); omega,?_⟩
      rw [k_P]; simp
    · refine ⟨P (2*(p+1)+1),by have := le_P (2*(p+1)+1); omega,?_⟩
      rw [k_P]; simp
  refine ⟨q,hq,?_,rfl⟩
  rw [show p+1-p = 1 by omega,seg_single,seg_single,e]

lemma band_test (j : ℕ) : Hit 0 (left^[j] 3) (right^[j] 3) ↔ Hit j 3 3 := by
  have := full_test (a := 3) (b := 3) le_rfl le_rfl j 0
  rwa [Nat.zero_add] at this

/-- The band has no later copy exactly when j bits of the history of cut 3 have no later match. -/
theorem band_iff (j : ℕ) :
    (¬ ∃ y > 3, phs j y = phs j 3) ↔
      ¬ ∃ y > left^[j] 3, seg y (y+(right^[j] 3-left^[j] 3)) = seg (left^[j] 3) (right^[j] 3) := by
  have h : (∃ y > 3, phs j y = phs j 3) ↔ Hit j 3 3 :=
    ⟨fun ⟨y,l,p⟩ => ⟨y,l,by simp [seg_self],p⟩,fun ⟨y,l,p⟩ => ⟨y,l,p.bits⟩⟩
  rw [h,← band_test]
  exact not_congr ⟨fun ⟨y,l,p⟩ => ⟨y,l,p.word⟩,fun ⟨y,l,p⟩ => ⟨y,l,p,rfl⟩⟩

/-- Item 3 of the statement: a witness at d, r for the middle (x,z]. -/
structure Wit (j d r x z : ℕ) : Prop where
  one : 1 ≤ d
  sum : d+r = j
  defect : Defect r x z
  inside : Inside d x z

theorem wit_fails (h : Wit j d r x z) : ¬ Hit j 3 3 := by
  intro s
  rw [← h.sum,Nat.add_comm,← full_test le_rfl le_rfl] at s
  have := h.defect.lo
  exact h.defect.both ((copyLR_iff h.defect.pos this).mpr
    (s.sub h.inside.1 (by omega) h.inside.2))

/-- Failure at cut 3 through j bits is the same as a defect inside some earlier interval. -/
theorem defect_iff (j : ℕ) :
    (¬ ∃ y > 3, phs j y = phs j 3) ↔ ∃ d r x z, Wit j d r x z := by
  have h : (∃ y > 3, phs j y = phs j 3) ↔ Hit j 3 3 :=
    ⟨fun ⟨y,l,p⟩ => ⟨y,l,by simp [seg_self],p⟩,fun ⟨y,l,p⟩ => ⟨y,l,p.bits⟩⟩
  rw [h]
  refine ⟨fun no => ?_,fun ⟨d,r,x,z,w⟩ => wit_fails w⟩
  rw [← band_test] at no
  -- a shortest subinterval without a later copy
  have ex : ∃ n p, left^[j] 3 ≤ p ∧ p+n ≤ right^[j] 3 ∧ ¬ Hit 0 p (p+n) := by
    have := pads_le (a := 3) (b := 3) le_rfl j
    exact ⟨right^[j] 3-left^[j] 3,left^[j] 3,le_rfl,by omega,by
      rwa [show left^[j] 3+(right^[j] 3-left^[j] 3) = right^[j] 3 by omega]⟩
  classical
  obtain ⟨p,p1,p2,p3⟩ := Nat.find_spec ex
  have min := fun m h => Nat.find_min ex (m := m) h
  set n := Nat.find ex
  have n2 : 2 ≤ n := by
    by_contra! g
    obtain e|e : n = 0 ∨ n = 1 := by omega
    · rw [e] at p3; exact p3 (hit_self p)
    · rw [e] at p3; exact p3 (letter_hit p)
  have L : Hit 0 p (p+(n-1)) := by
    by_contra g
    exact min (n-1) (by omega) ⟨p,p1,by omega,g⟩
  have R : Hit 0 (p+1) (p+1+(n-1)) := by
    by_contra g
    exact min (n-1) (by omega) ⟨p+1,by omega,by omega,g⟩
  obtain ⟨d,r,x,z,h1,h2,h3,h4⟩ := descend (n-2) j 0 (p+1) (p+(n-1)) (by omega) (by omega) (by omega)
    ⟨by simpa using p1,by omega⟩ ((copyL_iff (by omega) (by omega)).mpr (by simpa using L))
    ((copyR_iff (by omega)).mpr (by
      rwa [show p+(n-1)+1 = p+1+(n-1) by omega]))
    (fun h => p3 (by
      have := (copyLR_iff (by omega) (by omega)).mp h
      rwa [Nat.add_sub_cancel,show p+(n-1)+1 = p+n by omega] at this))
  exact ⟨d,r,x,z,h1,by omega,h3,h4⟩

/-! ### Middles of length one -/

/-- A one-letter middle of a defect is a singleton run. Later matches of the marked letter occur
in both positions of a double and never as a singleton. -/
theorem singleton (h : Defect r x (x+1)) :
    k (x-1) ≠ k x ∧ k (x+1) ≠ k x ∧
    (∃ y > x, phs r y = phs r x ∧ k y = k x ∧ k (y-1) ≠ k y ∧ k (y+1) = k y) ∧
    (∃ y > x, phs r y = phs r x ∧ k y = k x ∧ k (y-1) = k y ∧ k (y+1) ≠ k y) ∧
    ∀ y > x, phs r y = phs r x → k y = k x → ¬ (k (y-1) ≠ k y ∧ k (y+1) ≠ k y) := by
  have x1 := h.pos
  have L := (copyL_iff x1 (by omega)).mp h.left
  have R := (copyR_iff (by omega)).mp h.right
  have B := fun g => h.both ((copyLR_iff x1 (by omega)).mpr g)
  obtain ⟨c,cl,p⟩ := L
  obtain ⟨y,yl,q⟩ := R
  have p0 := p.letter (x := x-1) le_rfl (by omega)
  have p1 := p.letter (x := x) (by omega) (by omega)
  have q0 := q.letter (x := x) le_rfl (by omega)
  have q1 := q.letter (x := x+1) (by omega) (by omega)
  rw [Nat.sub_self,Nat.add_zero] at p0 q0
  rw [show c+(x-(x-1)) = c+1 by omega] at p1
  rw [Nat.add_sub_cancel_left] at q1
  have pb := (p.sub (x := x) (z := x+1) (by omega) (by omega) le_rfl).bits
  rw [show c+(x-(x-1)) = c+1 by omega] at pb
  have p2 : k (c+2) ≠ k (x+1) := fun e =>
    B ⟨c,cl,p.right (by omega) (by rw [show c+(x+1-(x-1)) = c+2 by omega,e])⟩
  have q2 : k (y-1) ≠ k (x-1) := fun e => B ⟨y-1,by omega,q.left x1 (by omega) (by omega) e⟩
  have a1 : k (x-1) ≠ k x := by
    intro e
    have s := triple_end (x := c) (p0.trans (e.trans p1.symm))
    have t := triple_end (x := x-1) (by rwa [Nat.sub_add_cancel x1])
    rw [show x-1+2 = x+1 by omega] at t
    exact p2 (by rw [s,t,p0])
  have a2 : k (x+1) ≠ k x := by
    intro e
    have s := triple_start (x := y) (q0.trans (e.symm.trans q1.symm)) (by omega)
    have t := triple_start e.symm x1
    exact q2 (by rw [s,t,q0])
  have two : ∀ {i j l : Bool}, i ≠ j → j ≠ l → i = l := by decide
  refine ⟨a1,a2,⟨c+1,by omega,pb,p1,?_,?_⟩,⟨y,yl,q.bits,q0,?_,?_⟩,?_⟩
  · rw [Nat.add_sub_cancel,p0,p1]; exact a1
  · rw [p1]; exact two p2 a2
  · rw [q0]; exact two q2 a1
  · rw [q1,q0]; exact a2
  · rintro w wl hb hw ⟨w1,w2⟩
    have e1 : k (w-1) = k (x-1) := two (hw ▸ w1) a1.symm
    have e2 : k (w+1) = k (x+1) := two (hw ▸ w2) a2.symm
    have s : At r x (x+1) w := ⟨by
      rw [show x+1-x = 1 by omega,seg_single,seg_single,hw],hb⟩
    have t := s.right (by omega) (by rw [show x+1-x = 1 by omega,e2])
    exact B ⟨w-1,by omega,t.left x1 (by omega) (by omega) e1⟩

/-! ### Where the witnesses are -/

lemma CopyL.weaken (h : CopyL r x z) (le : q ≤ r) : CopyL q x z := by
  obtain ⟨y,l,p,w⟩ := h
  exact ⟨y,l,truncBits le p,w⟩
lemma CopyR.weaken (h : CopyR r x z) (le : q ≤ r) : CopyR q x z := by
  obtain ⟨y,l,p,w⟩ := h
  exact ⟨y,l,truncBits le p,w⟩
lemma CopyLR.weaken (h : CopyLR r x z) (le : q ≤ r) : CopyLR q x z := by
  obtain ⟨y,l,p,w⟩ := h
  exact ⟨y,l,truncBits le p,w⟩

/-- The j contributed by a fixed middle at a fixed d. -/
def Js (d x z : ℕ) : Set ℕ := {j | ∃ r, Wit j d r x z}

theorem interval (d x z : ℕ) : (Js d x z).OrdConnected := by
  refine ⟨fun i ⟨r,h⟩ j ⟨s,g⟩ l ⟨il,lj⟩ => ?_⟩
  have := h.sum
  have := g.sum
  have rq : r ≤ l-d := by omega
  have qs : l-d ≤ s := by omega
  exact ⟨l-d,h.one,by omega,⟨h.defect.pos,h.defect.lo,h.defect.hi,g.defect.left.weaken qs,
    g.defect.right.weaken qs,fun b => h.defect.both (b.weaken rq)⟩,h.inside⟩

lemma ray (h : ∀ N, ∃ j ≥ N, j ∈ Js d x z) : ∃ J, ∀ j ≥ J, j ∈ Js d x z := by
  obtain ⟨J,_,hJ⟩ := h 0
  refine ⟨J,fun j hj => ?_⟩
  obtain ⟨i,hi,m⟩ := h j
  exact (interval d x z).out hJ m ⟨hj,hi⟩

/-- Failure at some precision gives witnesses at every later one. -/
theorem final_ray (h : ¬ Hit J 3 3) : ∀ j ≥ J, ∃ d x z, j ∈ Js d x z := by
  intro j hj
  have g : ¬ ∃ y > 3, phs j y = phs j 3 := fun ⟨y,l,p⟩ =>
    h ⟨y,l,by simp [seg_self],truncBits hj p⟩
  obtain ⟨d,r,x,z,w⟩ := (defect_iff j).mp g
  exact ⟨d,x,z,r,w⟩

lemma defect_finite (r : ℕ) : {p : ℕ × ℕ | Defect r p.1 p.2}.Finite := by
  have fin : ({l : List Bool | l.length ≤ r} ×ˢ {l : List Bool | l.length ≤ 3}).Finite :=
    (List.finite_length_le Bool r).prod (List.finite_length_le Bool 3)
  refine Set.Finite.of_finite_image (f := fun p : ℕ × ℕ => (phs r p.1,seg (p.1-1) (p.2+1)))
    (fin.subset ?_) ?_
  · rintro _ ⟨p,h,rfl⟩
    have := h.lo
    have := h.hi
    exact ⟨by simp [length_phs],by simp only [Set.mem_ofPred_eq,length_seg]; omega⟩
  · have key : ∀ p q : ℕ × ℕ, Defect r p.1 p.2 → Defect r q.1 q.2 →
        phs r p.1 = phs r q.1 → seg (p.1-1) (p.2+1) = seg (q.1-1) (q.2+1) → ¬ p.1 < q.1 := by
      intro p q hp hq e w l
      have len := congrArg List.length w
      rw [length_seg,length_seg] at len
      have := hp.pos
      have := hp.lo
      have := hq.lo
      exact hp.both ⟨q.1,l,e.symm,by rw [w]; congr 1; omega⟩
    intro p hp q hq e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have a := key p q hp hq e1 e2
    have b := key q p hq hp e1.symm e2.symm
    have len := congrArg List.length e2
    rw [length_seg,length_seg] at len
    have := hp.pos
    have := hp.lo
    have := hq.lo
    exact Prod.ext (by omega) (by omega)

/-- Either a fixed middle at a fixed d serves all large j, or d, r and the originating cut tend to
infinity along every selection of witnesses. -/
theorem fixed_or_escape :
    (∃ d x z J, ∀ j ≥ J, j ∈ Js d x z) ∨
    ∀ (J : ℕ) (d r x z : ℕ → ℕ), (∀ j ≥ J, Wit j (d j) (r j) (x j) (z j)) →
      Tendsto d atTop atTop ∧ Tendsto r atTop atTop ∧ Tendsto x atTop atTop := by
  by_cases h : ∃ d x z J, ∀ j ≥ J, j ∈ Js d x z
  · exact .inl h
  right
  push Not at h
  intro J d r x z w
  have dx : ∀ j ≥ J, d j ≤ x j := fun j hj => by
    have := (w j hj).inside.1
    have := left_le_iter (d j)
    omega
  have dd : Tendsto d atTop atTop := by
    refine tendsto_atTop.mpr fun D => ?_
    have cover : ∃ N, ∀ d ≤ D, ∀ x ≤ right^[D] 3, ∀ z ≤ right^[D] 3, ∀ j ∈ Js d x z, j < N := by
      have one : ∀ p : ℕ × ℕ × ℕ, ∃ N, ∀ j ∈ Js p.1 p.2.1 p.2.2, j < N := by
        intro p
        by_contra! g
        obtain ⟨J,hJ⟩ := ray (d := p.1) (x := p.2.1) (z := p.2.2) fun N => by
          obtain ⟨j,m,l⟩ := g N
          exact ⟨j,l,m⟩
        obtain ⟨j,l,no⟩ := h p.1 p.2.1 p.2.2 J
        exact no (hJ j l)
      choose N hN using one
      let S := Finset.range (D+1) ×ˢ Finset.range (right^[D] 3+1) ×ˢ Finset.range (right^[D] 3+1)
      refine ⟨S.sup N,fun d hd x hx z hz j m => (hN (d,x,z) j m).trans_le ?_⟩
      exact Finset.le_sup (f := N) (by
        simp only [S,Finset.mem_product,Finset.mem_range]; omega)
    obtain ⟨N,hN⟩ := cover
    filter_upwards [eventually_ge_atTop (max J N)] with j hj
    by_contra! g
    have W := w j (by omega)
    have i := W.inside.2
    have mono : right^[d j] 3 ≤ right^[D] 3 := by
      rw [show D = (D-d j)+d j by omega,Function.iterate_add_apply]
      exact right_ge _ _
    have := W.defect.lo
    have := hN (d j) g.le (x j) (by omega) (z j) (by omega) j ⟨r j,W⟩
    omega
  refine ⟨dd,?_,?_⟩
  · refine tendsto_atTop.mpr fun R => ?_
    have fin : (⋃ q ∈ Finset.range R, {p : ℕ × ℕ | Defect q p.1 p.2}).Finite :=
      (Finset.finite_toSet _).biUnion fun q _ => defect_finite q
    obtain ⟨M,hM⟩ := (fin.image Prod.fst).bddAbove
    filter_upwards [eventually_ge_atTop (J+M+R+1)] with j hj
    by_contra! g
    have W := w j (by omega)
    have := hM ⟨(x j,z j),Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr g)) W.defect,rfl⟩
    have := dx j (by omega)
    have := W.sum
    simp only at *
    omega
  · exact tendsto_atTop_mono' _ ((eventually_ge_atTop J).mono dx) dd

/-! ### The endpoint below the threshold -/

/-- A_j, Y_j and Z_j of the note, for j ≥ 1. -/
def Aj (j : ℕ) := left^[j] 3
def Yj (j : ℕ) := right^[j-1] 4
def Zj (j : ℕ) := right^[j-1] 5

lemma Aj_eq (t : ℕ) : Aj (t+1) = left^[t] 4 ∧ Aj (t+2) = left^[t] 5 := by
  unfold Aj
  constructor
  · rw [Function.iterate_succ_apply]; rfl
  · rw [Function.iterate_succ_apply,Function.iterate_succ_apply]; rfl

lemma not_four_six (no : ¬ Supply 3 3) : ¬ Supply 4 6 := by
  rw [← hit_supply le_rfl] at no
  rw [← hit_supply (by omega)]
  exact fun h => no fun r => (hit_pad (r := r) (a := 3) (b := 3) (by omega) le_rfl).mp (h r)
    |>.weaken (by omega)

/-- Cut 4 has supply with its next letter: the endpoint is Z_j. -/
theorem endpoint_letter (no : ¬ Supply 3 3) (h : Supply 4 5) :
    ∃ J, ∀ j ≥ J, ∀ c, Aj j ≤ c → c < Aj (j+1) → E c = ((Zj j : ℕ) : ℕ∞) := by
  obtain ⟨T,hT⟩ := cells (a := 4) (b := 5) (by omega) (by omega) h (not_four_six no)
  refine ⟨T+1,fun j hj c lo hi => ?_⟩
  obtain ⟨t,rfl⟩ : ∃ t, j = t+1 := ⟨j-1,by omega⟩
  rw [(Aj_eq t).1] at lo
  rw [(Aj_eq t).2] at hi
  exact hT t (by omega) c lo hi

/-- Cut 4 has supply, but not with its next letter: the endpoint is Y_j. -/
theorem endpoint_cut (h : Supply 4 4) (no : ¬ Supply 4 5) :
    ∃ J, ∀ j ≥ J, ∀ c, Aj j ≤ c → c < Aj (j+1) → E c = ((Yj j : ℕ) : ℕ∞) := by
  obtain ⟨T,hT⟩ := cells (a := 4) (b := 4) (by omega) le_rfl h no
  refine ⟨T+1,fun j hj c lo hi => ?_⟩
  obtain ⟨t,rfl⟩ : ∃ t, j = t+1 := ⟨j-1,by omega⟩
  rw [(Aj_eq t).1] at lo
  rw [(Aj_eq t).2] at hi
  exact hT t (by omega) c lo hi

lemma band_width (t : ℕ) : left^[t+1] 5+1 ≤ right^[t+1] 4 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Function.iterate_succ_apply' left,Function.iterate_succ_apply' right]
    have := P_mono (show left^[t+1] 5 ≤ right^[t+1] 4 by omega)
    unfold left right at *
    omega

/-- A copy through Y_j from anywhere in the band matches cut 4. -/
lemma band_start (t : ℕ) : ∀ r c, left^[t] 4 ≤ c → c < left^[t] 5 → Hit r c (right^[t] 4) →
    Hit (r+t) 4 4 := by
  induction t with
  | zero =>
    intro r c lo hi h
    simp only [Function.iterate_zero,id_eq] at *
    rwa [show c = 4 by omega] at h
  | succ t ih =>
    intro r c lo hi h
    have wide := band_width t
    rw [Function.iterate_succ_apply'] at lo hi
    have big : 4 ≤ left^[t] 4 := by have := grows (a := 4) (by omega) t; omega
    have low : 5 ≤ left (left^[t] 4) := by have := lm big; have : left 4 = 5 := by decide
                                           omega
    obtain ⟨u,u1,u2⟩ := exists_run (c+1)
    have u4 : left^[t] 4 ≤ u := by
      by_contra! g
      have := P_mono (show u+1 ≤ left^[t] 4 by omega)
      have : left (left^[t] 4) = P (left^[t] 4)-1 := rfl
      omega
    have u5 : u < left^[t] 5 := by
      by_contra! g
      have := P_mono g
      have : left (left^[t] 5) = P (left^[t] 5)-1 := rfl
      omega
    have w : c+2 ≤ right^[t+1] 4 := by
      rw [Function.iterate_succ_apply' left] at wide; omega
    rw [Function.iterate_succ_apply' right] at h w
    have d : Decoded c (right (right^[t] 4)) u (right^[t] 4) := by
      refine ⟨u1,u2,by unfold right; omega,fun i hi => ?_⟩
      have := P_lt_iff.mpr hi
      rw [show right (right^[t] 4)-1 = P (right^[t] 4) by unfold right; omega]
      exact this
    have := ih (r+1) u u4 u5 ((reduce (by omega) w d).2.mp h)
    rwa [show r+1+t = r+(t+1) by omega] at this

/-- Cut 4 lacks supply: the endpoint stays below Y_j. -/
theorem endpoint_none (no : ¬ Supply 4 4) :
    ∃ J, ∀ j ≥ J, ∀ c, Aj j ≤ c → c < Aj (j+1) → E c < ((Yj j : ℕ) : ℕ∞) := by
  obtain ⟨T,hT⟩ := no_hit le_rfl no
  refine ⟨T+2,fun j hj c lo hi => ?_⟩
  obtain ⟨t,rfl⟩ : ∃ t, j = t+2 := ⟨j-2,by omega⟩
  rw [(Aj_eq (t+1)).1] at lo
  rw [(Aj_eq (t+1)).2] at hi
  by_contra! g
  have w := band_width t
  have := band_start (t+1) 0 c lo hi ((le_E (by omega)).mp g)
  exact hT (0+(t+1)) (by omega) this

/-- In the first case the pair around cut 5 is a defect at all large precisions. -/
theorem obstruction_letter (no : ¬ Supply 3 3) (h : Supply 4 5) :
    (∀ r, CopyL r 5 5 ∧ CopyR r 5 5) ∧ ∃ R, ∀ r ≥ R, Defect r 5 5 := by
  have a : ∀ r, CopyL r 5 5 := fun r =>
    (copyL_iff (by omega) le_rfl).mpr ((hit_supply (by omega)).mpr h r)
  have b : ∀ r, CopyR r 5 5 := fun r => (copyR_iff le_rfl).mpr <| by
    have s := (hit_supply (a := 4) (b := 5) (by omega)).mpr h (r+1)
    exact ((hit_pad (r := r) (a := 4) (b := 4) (by omega) le_rfl).mpr
      (s.sub le_rfl le_rfl (by omega))).sub le_rfl (by omega) (by decide)
  obtain ⟨R,hR⟩ := no_hit (a := 4) (b := 6) (by omega) (not_four_six no)
  exact ⟨fun r => ⟨a r,b r⟩,R,fun r hr => ⟨by omega,le_rfl,by omega,a r,b r,fun g =>
    hR r hr ((copyLR_iff (by omega) le_rfl).mp g)⟩⟩

/-- In the second case the singleton 1 after cut 6 is a defect at all large precisions. -/
theorem obstruction_cut (h : Supply 4 4) (no : ¬ Supply 4 5) :
    (∀ r, CopyL r 6 7 ∧ CopyR r 6 7) ∧ ∃ R, ∀ r ≥ R, Defect r 6 7 := by
  have s := (hit_supply (a := 4) (b := 4) le_rfl).mpr h
  have one : ∀ r, Hit r 5 7 := fun r =>
    (hit_pad (r := r) (a := 4) (b := 4) (by omega) le_rfl).mpr (s (r+1))
  have a : ∀ r, CopyL r 6 7 := fun r => (copyL_iff (by omega) (by omega)).mpr (one r)
  have b : ∀ r, CopyR r 6 7 := fun r => (copyR_iff (by omega)).mpr
    (((hit_pad (r := r) (a := 5) (b := 7) (by omega) (by omega)).mpr (one (r+1))).sub
      (by decide) (by omega) (by decide))
  obtain ⟨R,hR⟩ := no_hit (a := 4) (b := 5) (by omega) no
  refine ⟨fun r => ⟨a r,b r⟩,R,fun r hr => ⟨by omega,by omega,by omega,a r,b r,fun g => ?_⟩⟩
  have q := (copyLR_iff (x := 6) (z := 7) (by omega) (by omega)).mp g
  exact hR (r+1) (by omega) ((hit_pad (r := r) (a := 4) (b := 5) (by omega) (by omega)).mp q)

/-- The three alternatives together. -/
theorem endpoints (no : ¬ Supply 3 3) :
    (Supply 4 5 ∧ ∃ J, ∀ j ≥ J, ∀ c, Aj j ≤ c → c < Aj (j+1) → E c = ((Zj j : ℕ) : ℕ∞)) ∨
    (Supply 4 4 ∧ ¬ Supply 4 5 ∧
      ∃ J, ∀ j ≥ J, ∀ c, Aj j ≤ c → c < Aj (j+1) → E c = ((Yj j : ℕ) : ℕ∞)) ∨
    (¬ Supply 4 4 ∧ ∃ J, ∀ j ≥ J, ∀ c, Aj j ≤ c → c < Aj (j+1) → E c < ((Yj j : ℕ) : ℕ∞)) := by
  by_cases a : Supply 4 5
  · exact .inl ⟨a,endpoint_letter no a⟩
  by_cases b : Supply 4 4
  · exact .inr (.inl ⟨b,a,endpoint_cut b a⟩)
  · exact .inr (.inr ⟨b,endpoint_none b⟩)

end Kol.Pairs

#print axioms Kol.Pairs.decode_flanks
#print axioms Kol.Pairs.flank_pad
#print axioms Kol.Pairs.band_iff
#print axioms Kol.Pairs.defect_iff
#print axioms Kol.Pairs.singleton
#print axioms Kol.Pairs.interval
#print axioms Kol.Pairs.final_ray
#print axioms Kol.Pairs.fixed_or_escape
#print axioms Kol.Pairs.endpoints
#print axioms Kol.Pairs.obstruction_letter
#print axioms Kol.Pairs.obstruction_cut
