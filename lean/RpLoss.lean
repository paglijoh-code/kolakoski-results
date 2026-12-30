import RankTransfer

/-! split-recovery-path: the common line of mark differences and the first loss of maximal rank. -/
namespace Kol.Rp
open Kol.OM Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Ages hiding one
open Kol.RO Kol.FC Kol.MR Kol.Pairs Kol.Place Function
variable {a b c x y z i j k h q r s t d m n L N A B : ℕ} {lo hi : ℕ → ℕ}

/-- The two ends of the padded band W_i. -/
def aa (i : ℕ) := left^[i] 3
def bb (i : ℕ) := right^[i] 3

/-- An interval inside the band W_i. -/
structure Bd (i x z : ℕ) : Prop where
  lo : aa i ≤ x
  le : x ≤ z
  hi : z ≤ bb i

/-- s+1 is the largest value of `rk` on the rows: the maximal two-return rank is s. -/
structure Top (s : ℕ) : Prop where
  hit : ∃ i, InB s (Place.row i)
  top : ∀ i, ¬ InB (s+1) (Place.row i)

/-- The interval (x,z] has maximal rank. -/
def High (s x z : ℕ) := InB s (seg x z)

lemma High.mono (h : High s x z) (l : a ≤ x) (xz : x ≤ z) (r : z ≤ b) : High s a b :=
  sub_seg l xz r h

theorem exists_top (S : Unb) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) : ∃ s, Top s := by
  obtain ⟨R,top,run,-⟩ := maximum S sm om
  have r2 : 0 < rk (Place.row 2) := lt_rk.2 (by unfold InB Place.row; decide +kernel)
  have := top 2
  obtain ⟨D,-,h⟩ := run 1 0
  have e := h 0 one_pos
  exact ⟨R-1,⟨_,lt_rk.1 (by omega : R-1 < rk (Place.row (D+0)))⟩,fun i g => by
    have := lt_rk.2 g
    have := top i
    omega⟩

lemma aa_ge (i : ℕ) : 3 ≤ aa i := left3 le_rfl i
lemma Bd.ge (h : Bd i x z) : 3 ≤ x := (aa_ge i).trans h.lo
lemma aa_succ (i : ℕ) : aa (i+1) = left (aa i) := iterate_succ_apply' _ _ _
lemma bb_succ (i : ℕ) : bb (i+1) = right (bb i) := iterate_succ_apply' _ _ _
lemma aa_bb (i : ℕ) : aa i ≤ bb i := ends le_rfl i
lemma band (i : ℕ) : Bd i (aa i) (bb i) := ⟨le_rfl,aa_bb i,le_rfl⟩
lemma bb_mono (h : i ≤ j) : bb i ≤ bb j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (band_step n).2
lemma aa_mono (h : i ≤ j) : aa i ≤ aa j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (band_step n).1

lemma at_self (h : x ≤ z) (r : ℕ) : At r x z x := ⟨by rw [Nat.add_sub_cancel' h],rfl⟩

lemma Bd.inn (h : Bd i x z) (r : ℕ) : In r x z i :=
  ⟨x,h.lo,by rw [Nat.add_sub_cancel' h.le]; exact h.hi,at_self h.le r⟩

/-- Row i lies in band i for i ≥ 2. -/
lemma row_bd (h : 2 ≤ i) : Bd i (Kol.u i) (Kol.u (i+1)) := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+2 := ⟨i-2,by omega⟩
  exact ⟨(row_in n).1,u_step _,(row_in n).2⟩

/-- s is the maximal band rank as well. -/
theorem band_top (S : Unb) (T : Top s) (h : Bd i x z) : ¬ InB (s+1) (seg x z) := by
  intro g
  obtain ⟨D,-,H⟩ := placement S 0 i 0 0
  obtain ⟨c,c1,c2,c3⟩ := H 0 le_rfl i le_rfl x z (h.inn 0) 0 le_rfl
  refine T.top (D+0) ?_
  rw [← c3.word] at g
  exact sub_seg c1 (by omega) c2 g

/-- High rows have index at least 2. -/
lemma two_le (h : InB s (Place.row i)) : 2 ≤ i := by
  by_contra! l
  have g : InB 0 (Place.row i) := h.mono (Nat.zero_le _)
  revert g
  unfold InB Place.row
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl <;> decide +kernel

/-! ### One line for all bands -/

/-- The difference of the two-bit marks of two starts. -/
def df (x y : ℕ) : Bool × Bool := (x.bodd ^^ y.bodd,(P x).bodd ^^ (P y).bodd)

/-- Equal words of maximal rank at two band occurrences. -/
structure EqH (s n x y : ℕ) : Prop where
  fst : ∃ i, Bd i x (x+n)
  snd : ∃ i, Bd i y (y+n)
  word : seg y (y+n) = seg x (x+n)
  high : High s x (x+n)

lemma df_mark (e : phs 2 x = phs 2 a) (f : phs 2 y = phs 2 b) : df x y = df a b := by
  have two : ∀ x : ℕ, phs 2 x = [x.bodd,(P x).bodd] := fun x => rfl
  rw [two,two] at e f
  simp only [List.cons.injEq,and_true] at e f
  unfold df; rw [e.1,e.2,f.1,f.2]

/-- Differences of marks of equal high band occurrences are pairwise dependent. -/
theorem dep (S : Unb) (T : Top s) (h : EqH s n x y) (g : EqH s m a b) :
    ¬ indep (df x y) (df a b) := by
  intro ind
  obtain ⟨⟨i1,b1⟩,⟨i2,b2⟩,w1,h1⟩ := h
  obtain ⟨⟨i3,b3⟩,⟨i4,b4⟩,w2,h2⟩ := g
  obtain ⟨D,-,H⟩ := placement S 2 (max (max i1 i2) (max i3 i4)) 0 0
  obtain ⟨x',l1,r1,a1⟩ := H 2 le_rfl i1 (by omega) _ _ (b1.inn 2) 0 le_rfl
  obtain ⟨y',l2,r2,a2⟩ := H 2 le_rfl i2 (by omega) _ _ (b2.inn 2) 0 le_rfl
  obtain ⟨a',l3,r3,a3⟩ := H 2 le_rfl i3 (by omega) _ _ (b3.inn 2) 0 le_rfl
  obtain ⟨b',l4,r4,a4⟩ := H 2 le_rfl i4 (by omega) _ _ (b4.inn 2) 0 le_rfl
  have v1 := a1.word
  have v2 := a2.word
  have v3 := a3.word
  have v4 := a4.word
  rw [Nat.add_sub_cancel_left] at r1 r2 r3 r4 v1 v2 v3 v4
  rw [← df_mark a1.bits a2.bits,← df_mark a3.bits a4.bits] at ind
  rw [w1] at v2
  rw [w2] at v4
  have n1 : x' ≠ y' := by rintro rfl; unfold indep df at ind; simp at ind
  have n2 : a' ≠ b' := by rintro rfl; unfold indep df at ind; simp at ind
  obtain ⟨p,q,pq,o1,o2,e1,e2⟩ := ret n1 l1 l2 r1 r2 v1 v2
  obtain ⟨p',q',pq',o3,o4,e3,e4⟩ := ret n2 l3 l4 r3 r4 v3 v4
  refine T.top (D+0) ⟨_,p,q,_,p',q',pq,pq',h1,h2,o1,o2,o3,o4,?_⟩
  change indep (dv (slice (seg (Kol.u (D+0)) (Kol.u (D+0+1))) p q))
    (dv (slice (seg (Kol.u (D+0)) (Kol.u (D+0+1))) p' q'))
  revert ind e1 e2 e3 e4
  unfold df
  generalize dv (slice (seg (Kol.u (D+0)) (Kol.u (D+0+1))) p q) = v
  generalize dv (slice (seg (Kol.u (D+0)) (Kol.u (D+0+1))) p' q') = w
  generalize (x'.bodd ^^ y'.bodd) = i
  generalize ((P x').bodd ^^ (P y').bodd) = j
  generalize (a'.bodd ^^ b'.bodd) = k
  generalize ((P a').bodd ^^ (P b').bodd) = l
  obtain ⟨v1,v2⟩ := v
  obtain ⟨w1,w2⟩ := w
  unfold indep
  dsimp only
  revert i j k l v1 v2 w1 w2
  decide

/-- **One line, shared by all bands.** -/
theorem one_line (S : Unb) (T : Top s) : ∃ D : Bool × Bool, D ≠ (false,false) ∧
    ∀ n x y, EqH s n x y → df x y = (false,false) ∨ df x y = D := by
  by_cases c : ∃ n x y, EqH s n x y ∧ df x y ≠ (false,false)
  · obtain ⟨n,x,y,h,ne⟩ := c
    refine ⟨_,ne,fun m a b g => ?_⟩
    have := dep S T h g
    revert this ne
    generalize df x y = v
    generalize df a b = w
    unfold indep
    revert v w
    decide
  · push Not at c
    exact ⟨(true,true),by decide,fun n x y h => Or.inl (c n x y h)⟩

/-- The line is vertical: the first digits of equal high words agree. -/
def Vert (s : ℕ) := ∀ n x y, EqH s n x y → x.bodd = y.bodd
/-- The line is not vertical: equal first digits force equal second digits. -/
def Flat (s : ℕ) := ∀ n x y, EqH s n x y → x.bodd = y.bodd → (P x).bodd = (P y).bodd

theorem line (S : Unb) (T : Top s) : Vert s ∨ Flat s := by
  by_contra! h
  unfold Vert Flat at h
  push Not at h
  obtain ⟨⟨n,x,y,h1,h2⟩,m,a,b,h3,h4,h5⟩ := h
  refine dep S T h1 h3 ?_
  revert h2 h4 h5
  unfold indep df
  dsimp only
  generalize x.bodd = x1
  generalize y.bodd = y1
  generalize a.bodd = a1
  generalize b.bodd = b1
  generalize (P x).bodd = x2
  generalize (P y).bodd = y2
  generalize (P a).bodd = a2
  generalize (P b).bodd = b2
  revert x1 y1 a1 b1 x2 y2 a2 b2
  decide

/-- The copy of W_i through a cut that matches 3. -/
lemma cut_copy (hy : 5 ≤ y) (e : phs (r+i) y = phs (r+i) 3) :
    At r (aa i) (bb i) (left^[i] y) ∧ ∃ I, Bd I (left^[i] y) (left^[i] y+(bb i-aa i)) := by
  have p : At r (aa i) (bb i) (left^[i] y) :=
    (pads le_rfl le_rfl (by omega) i r).2 ⟨by simp [seg_self],e⟩
  refine ⟨p,?_⟩
  obtain ⟨_,d2,_⟩ := Place.copy (q := r) (r := 0) (a := aa i) (b := bb i) (by omega : 3 < y) e
    (Nat.zero_le _) (at_self (aa_bb i) 0) le_rfl (by rw [Nat.add_sub_cancel' (aa_bb i)]; exact le_rfl)
  obtain ⟨k,k2,m1,m2⟩ := index hy
  obtain ⟨f1,f2⟩ := band_index k2 m1 m2 i
  have s := band_step (i+(k-1))
  rw [show i+(k-1)+1 = i+k by omega] at s
  change _ + (left^[i] 3-left^[i] 3)+(bb i-aa i) ≤ _ at d2
  exact ⟨i+k,f1,by omega,by change _ ≤ right^[i+k] 3; omega⟩

/-- At a finite split t ≥ 1 the bands W_t and W_{t-1} are not both of maximal rank. -/
theorem not_both (S : Unb) (T : Top s) (t1 : 1 ≤ t) (sp : Sp t y) :
    ¬ (High s (aa t) (bb t) ∧ High s (aa (t-1)) (bb (t-1))) := by
  rintro ⟨h1,h2⟩
  obtain ⟨y3,e,ne⟩ := sp
  have y5 : 5 ≤ y := by
    by_contra! l
    obtain rfl : y = 4 := by omega
    have := truncBits t1 e
    rw [one,one] at this
    exact absurd this (by decide)
  have mk {i r : ℕ} (hh : High s (aa i) (bb i)) (e : phs (r+i) y = phs (r+i) 3) :
      EqH s (bb i-aa i) (aa i) (left^[i] y) := by
    obtain ⟨p,b⟩ := cut_copy y5 e
    have q := Nat.add_sub_cancel' (aa_bb i)
    exact ⟨⟨i,by rw [q]; exact band i⟩,b,by rw [q]; exact p.word,by rw [q]; exact hh⟩
  have no {i r : ℕ} (e : phs (r+i) y ≠ phs (r+i) 3) :
      ¬ At r (aa i) (bb i) (left^[i] y) := fun g =>
    e ((pads le_rfl le_rfl y3.le i r).1 g).bits
  rcases line S T with v | f
  · have g := mk (r := 0) h1 (by rwa [zero_add])
    refine no (r := 1) (by rwa [Nat.add_comm 1 t]) ⟨(cut_copy (r := 0) y5 (by rwa [zero_add])).1.word,?_⟩
    rw [one,one,v _ _ _ g]
  · have e1 : phs (1+(t-1)) y = phs (1+(t-1)) 3 := by rwa [show 1+(t-1) = t by omega]
    have g := mk (r := 1) h2 e1
    have p := (cut_copy y5 e1).1
    have b := p.bits
    rw [one,one] at b
    have b := (List.cons.inj b).1
    refine no (i := t-1) (r := 2) (by rwa [show 2+(t-1) = t+1 by omega]) ⟨p.word,?_⟩
    have two : ∀ x : ℕ, phs 2 x = [x.bodd,(P x).bodd] := fun x => rfl
    rw [two,two,b,f _ _ _ g b.symm]

/-- Infinitely many bands do not have maximal rank. -/
theorem low_bands (S : Unb) (T : Top s) (N : ℕ) : ∃ i ≥ N, ¬ High s (aa i) (bb i) := by
  obtain ⟨t,ht,y,sp⟩ := S (N+1)
  by_contra! h
  exact not_both S T (by omega) sp ⟨h t (by omega),h (t-1) (by omega)⟩

/-- Infinitely many rows do not have maximal rank. -/
theorem low_rows (S : Unb) (T : Top s) (N : ℕ) : ∃ i ≥ N, ¬ InB s (Place.row i) := by
  obtain ⟨i,hi,h⟩ := low_bands S T (N+2)
  have b := row_bd (by omega : 2 ≤ i)
  exact ⟨i,by omega,fun g => h (High.mono g b.lo b.le b.hi)⟩

/-- Long late runs of high rows. -/
theorem high_rows (S : Unb) (T : Top s) (L N : ℕ) : ∃ a ≥ N, ∀ i < L, InB s (Place.row (a+i)) := by
  obtain ⟨i,g⟩ := T.hit
  obtain ⟨D,DN,H⟩ := placement S 0 i L N
  refine ⟨D,DN,fun j hj => ?_⟩
  obtain ⟨c,c1,c2,c3⟩ := H 0 le_rfl _ le_rfl _ _ ((row_bd (two_le g)).inn 0) j hj.le
  rw [Place.row,← c3.word] at g
  exact sub_seg c1 (by omega) c2 g

/-- Extending a run to its first loss. -/
lemma first_loss {H : ℕ → Prop} (low : ∀ N, ∃ i ≥ N, ¬ H i)
    (run : ∀ L N, ∃ a ≥ N, ∀ i < L, H (a+i)) (L N : ℕ) :
    ∃ a ≥ N, (∀ i < L, H (a+i)) ∧ ¬ H (a+L) := by
  classical
  obtain ⟨a,ha,h⟩ := run L N
  have ex : ∃ f, a ≤ f ∧ ¬ H f := by obtain ⟨f,p,q⟩ := low a; exact ⟨f,p,q⟩
  have sp := Nat.find_spec ex
  have mn := fun m => Nat.find_min (m := m) ex
  generalize Nat.find ex = f at sp mn
  have fL : a+L ≤ f := by
    by_contra! l
    have := h (f-a) (by omega)
    rw [Nat.add_sub_cancel' sp.1] at this
    exact sp.2 this
  refine ⟨f-L,by omega,fun i hi => ?_,by rw [Nat.sub_add_cancel (by omega)]; exact sp.2⟩
  by_contra g
  exact mn (f-L+i) (by omega) ⟨by omega,g⟩

/-- Runs of exactly given length followed by a loss, for rows. -/
theorem row_runs (S : Unb) (T : Top s) (L N : ℕ) :
    ∃ a ≥ N, (∀ i < L, InB s (Place.row (a+i))) ∧ ¬ InB s (Place.row (a+L)) :=
  first_loss (H := fun i => InB s (Place.row i)) (low_rows S T) (high_rows S T) L N

/-- The same for bands. -/
theorem band_runs (S : Unb) (T : Top s) (L N : ℕ) :
    ∃ a ≥ N, (∀ i < L, High s (aa (a+i)) (bb (a+i))) ∧ ¬ High s (aa (a+L)) (bb (a+L)) := by
  refine first_loss (H := fun i => High s (aa i) (bb i)) (low_bands S T) (fun L N => ?_) L N
  obtain ⟨a,ha,h⟩ := high_rows S T L N
  refine ⟨a,ha,fun i hi => ?_⟩
  have g := h i hi
  have b := row_bd (two_le g)
  exact High.mono g b.lo b.le b.hi

/-! ### Time to first loss -/

/-- The common properties of whole and padded expansion of intervals. -/
structure Ex (lo hi : ℕ → ℕ) : Prop where
  band : ∀ {i x z}, Bd i x z → Bd (i+1) (lo x) (hi z)
  copy : ∀ {r a b c}, 3 ≤ a → a ≤ b → 3 ≤ c → At (r+1) a b c →
    At r (lo a) (hi b) (lo c) ∧ lo c+(hi b-lo a) = hi (c+(b-a))
  par : ∀ {x y}, 3 ≤ x → 3 ≤ y → x.bodd = y.bodd → (P x).bodd = (P y).bodd →
    (lo x).bodd = (lo y).bodd
  low : Monotone lo
  high : Monotone hi

lemma P_at (ab : a ≤ b) (h : At (r+1) a b c) :
    At r (P a) (P b) (P c) ∧ P c+(P b-P a) = P (c+(b-a)) := by
  obtain ⟨w,e⟩ := h
  rw [phs_succ,phs_succ,List.cons.injEq] at e
  have u := P_mono ab
  have v := P_mono (show c ≤ c+(b-a) by omega)
  have g : seg (P c) (P (c+(b-a))) = seg (P a) (P b) := by
    rw [← E_seg ab,← E_seg (show c ≤ c+(b-a) by omega),e.1,w]
  have len := congrArg List.length g
  rw [length_seg,length_seg] at len
  have q : P c+(P b-P a) = P (c+(b-a)) := by omega
  exact ⟨⟨by rw [q,g],e.2⟩,q⟩

/-- Whole expansion. -/
theorem whole : Ex P P := by
  refine ⟨fun h => ⟨?_,P_mono h.le,?_⟩,fun _ ab _ h => P_at ab h,fun _ _ _ h => h,
    fun _ _ h => P_mono h,fun _ _ h => P_mono h⟩
  · rw [aa_succ]; have := P_mono h.lo; unfold left; omega
  · rw [bb_succ]; have := P_mono h.hi; unfold right; omega

/-- Padded expansion. -/
theorem padded : Ex left right := by
  refine ⟨fun h => ⟨?_,left_right h.le,?_⟩,fun {r a b c} a3 ab c3 h => ⟨pad_at (by omega) ab (by omega) h,?_⟩,
    fun {x y} x3 y3 _ h => ?_,fun _ _ h => left_mono h,fun _ _ h => right_mono h⟩
  · rw [aa_succ]; exact left_mono h.lo
  · rw [bb_succ]; exact right_mono h.hi
  · have := (P_at ab h).2
    have := P_mono ab
    have := le_P a
    have := le_P c
    unfold left right; omega
  · have hx := le_P x
    have hy := le_P y
    have e1 : P x = left x+1 := by unfold left; omega
    have e2 : P y = left y+1 := by unfold left; omega
    rw [e1,e2,Nat.bodd_succ,Nat.bodd_succ] at h
    exact Bool.not_inj h

lemma Ex.bands (E : Ex lo hi) (h : Bd i x z) (n : ℕ) : Bd (i+n) (lo^[n] x) (hi^[n] z) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply']; exact E.band ih

/-- The image at age n is high. -/
def Hi (s : ℕ) (lo hi : ℕ → ℕ) (x z n : ℕ) := High s (lo^[n] x) (hi^[n] z)

/-- While the images stay high, equal words at one start parity have equal images. -/
theorem agree (S : Unb) (T : Top s) (E : Ex lo hi) (h : Bd i x z) (h' : Bd j y (y+(z-x)))
    (e : At 1 x z y) (n : ℕ) (H : ∀ m < n, Hi s lo hi x z m) :
    At 0 (lo^[n] x) (hi^[n] z) (lo^[n] y) ∧
    lo^[n] y+(hi^[n] z-lo^[n] x) = hi^[n] (y+(z-x)) ∧
    (Hi s lo hi x z n → At 1 (lo^[n] x) (hi^[n] z) (lo^[n] y)) := by
  induction n with
  | zero => exact ⟨e.weaken (Nat.zero_le _),rfl,fun _ => e⟩
  | succ n ih =>
    obtain ⟨_,q2,q3⟩ := ih fun m hm => H m (by omega)
    have hn := H n (by omega)
    have p := q3 hn
    have g := E.bands h n
    have g' := E.bands h' n
    have eq (n : ℕ) (g : Bd (i+n) (lo^[n] x) (hi^[n] z)) (g' : Bd (j+n) (lo^[n] y) (hi^[n] (y+(z-x))))
        (w : At 0 (lo^[n] x) (hi^[n] z) (lo^[n] y))
        (l : lo^[n] y+(hi^[n] z-lo^[n] x) = hi^[n] (y+(z-x))) (H : Hi s lo hi x z n) :
        EqH s (hi^[n] z-lo^[n] x) (lo^[n] x) (lo^[n] y) := by
      have c := Nat.add_sub_cancel' g.le
      exact ⟨⟨_,by rw [c]; exact g⟩,⟨_,by rw [l]; exact g'⟩,by rw [c]; exact w.word,by rw [c]; exact H⟩
    obtain ⟨u1,u2⟩ := E.copy g.ge g.le g'.ge p
    have k1 := E.bands h (n+1)
    have k2 := E.bands h' (n+1)
    have eq1 := eq n g g' (p.weaken (Nat.zero_le _)) q2 hn
    have eq2 := eq (n+1) k1 k2
    rw [Hi,iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',iterate_succ_apply'] at *
    rw [q2] at u2
    refine ⟨u1,u2,fun hh => ⟨u1.word,?_⟩⟩
    rw [one,one]
    rcases line S T with v | f
    · rw [v _ _ _ (eq2 u1 u2 hh)]
    · have b := p.bits
      rw [one,one] at b
      have b := (List.cons.inj b).1
      rw [E.par g'.ge g.ge b (f _ _ _ eq1 b.symm).symm]

/-- The lifetime: the first image that is not high. -/
def Life (s : ℕ) (lo hi : ℕ → ℕ) (x z n : ℕ) :=
  (∀ m < n, Hi s lo hi x z m) ∧ ¬ Hi s lo hi x z n

lemma Life.unique (h : Life s lo hi x z n) (g : Life s lo hi x z m) : n = m := by
  rcases lt_trichotomy n m with l|l|l
  · exact (h.2 (g.1 n l)).elim
  · exact l
  · exact (g.2 (h.1 m l)).elim

/-- Images inside bands are low infinitely often. -/
theorem low_ages (S : Unb) (T : Top s) (E : Ex lo hi) (h : Bd i x z) (N : ℕ) :
    ∃ n ≥ N, ¬ Hi s lo hi x z n := by
  obtain ⟨j,hj,l⟩ := low_bands S T (i+N)
  have b := E.bands h (j-i)
  rw [Nat.add_sub_cancel' (by omega)] at b
  exact ⟨j-i,by omega,fun g => l (High.mono g b.lo b.le b.hi)⟩

/-- Every band occurrence has a lifetime. -/
theorem life_exists (S : Unb) (T : Top s) (E : Ex lo hi) (h : Bd i x z) :
    ∃ n, Life s lo hi x z n := by
  classical
  have ex : ∃ n, ¬ Hi s lo hi x z n := by
    obtain ⟨n,_,g⟩ := low_ages S T E h 0; exact ⟨n,g⟩
  exact ⟨Nat.find ex,fun m hm => not_not.1 (Nat.find_min ex hm),Nat.find_spec ex⟩

/-- **Equal words of one start parity have equal lifetimes.** -/
theorem life_eq (S : Unb) (T : Top s) (E : Ex lo hi) (h : Bd i x z) (h' : Bd j y (y+(z-x)))
    (e : At 1 x z y) (l : Life s lo hi x z n) : Life s lo hi y (y+(z-x)) n := by
  have w (m : ℕ) (hm : m ≤ n) : Hi s lo hi y (y+(z-x)) m ↔ Hi s lo hi x z m := by
    obtain ⟨a,b,-⟩ := agree S T E h h' e m fun u hu => l.1 u (by omega)
    unfold Hi High
    rw [← b,a.word]
  exact ⟨fun m hm => (w m hm.le).2 (l.1 m hm),fun g => l.2 ((w n le_rfl).1 g)⟩

/-- A subinterval does not outlast its container. -/
theorem life_le (E : Ex lo hi) (h : Bd i x z) (l : a ≤ x) (r : z ≤ b)
    (f : Life s lo hi x z n) (g : Life s lo hi a b m) : n ≤ m := by
  by_contra! c
  have b := E.bands h m
  exact g.2 ((f.1 m c).mono (E.low.iterate m l) b.le (E.high.iterate m r))

/-! ### Rows -/

lemma row_image (i n : ℕ) : P^[n] (Kol.u i) = Kol.u (i+n) := row_iter i n

lemma row_life (h : ∀ i < L, InB s (Place.row (a+i))) (no : ¬ InB s (Place.row (a+L))) (hi : i < L) :
    Life s P P (Kol.u (a+i)) (Kol.u (a+i+1)) (L-i) := by
  have e (m : ℕ) : Hi s P P (Kol.u (a+i)) (Kol.u (a+i+1)) m ↔ InB s (Place.row (a+(i+m))) := by
    unfold Hi High Place.row
    rw [row_image,row_image,show a+i+m = a+(i+m) by omega,show a+i+1+m = a+(i+m)+1 by omega]
  exact ⟨fun m hm => (e m).2 (h _ (by omega)),fun g => no (by
    have := (e _).1 g; rwa [show i+(L-i) = L by omega] at this)⟩

/-- **The claim for rows**: no earlier word of the run occurs in a later one at even distance. -/
theorem row_even (S : Unb) (T : Top s) (h : ∀ i < L, InB s (Place.row (a+i)))
    (no : ¬ InB s (Place.row (a+L))) (ij : i < j) (hj : j < L) (l : Kol.u (a+j) ≤ x)
    (r : x+(Kol.u (a+i+1)-Kol.u (a+i)) ≤ Kol.u (a+j+1))
    (w : seg x (x+(Kol.u (a+i+1)-Kol.u (a+i))) = Place.row (a+i)) :
    x.bodd ≠ (Kol.u (a+i)).bodd := by
  intro e
  have b1 := row_bd (two_le (h i (by omega)))
  have b2 := row_bd (two_le (h j hj))
  have b3 : Bd (a+j) x (x+(Kol.u (a+i+1)-Kol.u (a+i))) :=
    ⟨b2.lo.trans l,by omega,r.trans b2.hi⟩
  have f := life_eq S T whole b1 b3 ⟨w,by rw [one,one,e]⟩ (row_life h no (by omega))
  have := life_le whole b3 l r f (row_life h no hj)
  omega

/-- A factor occurs at some position. -/
lemma place (cd : c ≤ d) (g : seg a b <:+: seg c d) :
    ∃ x, c ≤ x ∧ x+(b-a) ≤ d ∧ seg x (x+(b-a)) = seg a b := by
  obtain ⟨U,V,e⟩ := g
  have l1 := congrArg List.length e
  simp only [List.length_append,length_seg] at l1
  refine ⟨c+U.length,by omega,by omega,?_⟩
  have d1 := seg_append (show c ≤ c+U.length by omega) (show c+U.length ≤ d by omega)
  have d2 := seg_append (show c+U.length ≤ c+U.length+(b-a) by omega)
    (show c+U.length+(b-a) ≤ d by omega)
  rw [← d1,← d2,List.append_assoc] at e
  have e := (List.append_inj e (by rw [length_seg]; omega)).2
  exact ((List.append_inj e (by rw [length_seg,length_seg]; omega)).1).symm

/-- No chain of three rows of the run under factor containment. -/
theorem no_chain (S : Unb) (T : Top s) (h : ∀ i < L, InB s (Place.row (a+i)))
    (no : ¬ InB s (Place.row (a+L))) (ij : i < j) (jk : j < k) (hk : k < L) :
    ¬ (Place.row (a+i) <:+: Place.row (a+j) ∧ Place.row (a+j) <:+: Place.row (a+k)) := by
  have pos {i j : ℕ} (g : Place.row (a+i) <:+: Place.row (a+j)) := place (u_step _) g
  rintro ⟨g1,g2⟩
  obtain ⟨x,x1,x2,x3⟩ := pos g1
  obtain ⟨y,y1,y2,y3⟩ := pos g2
  have p1 := row_even S T h no ij (by omega) x1 x2 x3
  have p2 := row_even S T h no jk hk y1 y2 y3
  have o := u_step (a+i)
  have A0 : At 0 (Kol.u (a+j)) (Kol.u (a+j+1)) y := ⟨y3,rfl⟩
  have A1 := (A0.sub x1 (Nat.le_add_right _ _) x2).word
  rw [Nat.add_sub_cancel_left,x3] at A1
  have p3 := row_even S T h no (ij.trans jk) hk
    (x := y+(x-Kol.u (a+j))) (by omega) (by omega) A1
  rw [Nat.bodd_add] at p3
  have c := congrArg Nat.bodd (Nat.add_sub_cancel' x1)
  rw [Nat.bodd_add] at c
  revert p1 p2 p3 c
  generalize x.bodd = v1
  generalize y.bodd = v2
  generalize (x-Kol.u (a+j)).bodd = v3
  generalize (Kol.u (a+j)).bodd = v4
  generalize (Kol.u (a+i)).bodd = v5
  revert v1 v2 v3 v4 v5
  decide

/-- Rows from row 2 on contain both letters. -/
lemma row_mixed (h : 2 ≤ i) : InB 0 (seg (Kol.u i) (Kol.u (i+1))) := by
  rcases Nat.lt_or_ge i 4 with l | l
  · have : i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl <;> (unfold InB; decide +kernel)
  · have m := row_mono l
    have e : Kol.u 4 = 10 := by decide +kernel
    have := P_extra (Kol.u i)
    have := u_succ i
    exact mixed (by omega)

/-- Row lengths increase from row 2 on. -/
lemma row_len (h : 2 ≤ i) (ij : i < j) : (Place.row i).length < (Place.row j).length := by
  induction j, ij using Nat.le_induction with
  | base =>
    unfold Place.row
    rw [length_seg,length_seg]
    have b := row_bd h
    have e := u_succ i
    have e' := u_succ (i+1)
    have m : Kol.u (i+1)-Kol.u i < P (Kol.u (i+1))-P (Kol.u i) := by
      have t := row_mixed h
      have v := P_eq_add (u_step i)
      rw [valsum_eq,length_seg] at v
      have := List.count_pos_iff.2 t.2
      omega
    rw [e',e]; rw [e] at m; exact m
  | succ n hn ih =>
    refine ih.trans ?_
    unfold Place.row
    rw [length_seg,length_seg]
    have e := u_succ n
    have e' := u_succ (n+1)
    have t := row_mixed (show 2 ≤ n by omega)
    have v := P_eq_add (u_step n)
    rw [valsum_eq,length_seg] at v
    have := List.count_pos_iff.2 t.2
    omega

/-- **At least half of the rows of the run are pairwise incomparable.** -/
theorem half (S : Unb) (T : Top s) (h : ∀ i < L, InB s (Place.row (a+i)))
    (no : ¬ InB s (Place.row (a+L))) : ∃ F : Finset ℕ, (∀ i ∈ F, i < L) ∧ L ≤ 2*F.card ∧
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ¬ Place.row (a+i) <:+: Place.row (a+j) := by
  classical
  have up {i j : ℕ} (hi : i < L) (ne : i ≠ j) (g : Place.row (a+i) <:+: Place.row (a+j))
      (hj : j < L) : i < j := by
    by_contra! l
    have := row_len (two_le (h j hj)) (show a+j < a+i by omega)
    have := g.length_le
    omega
  let p := fun i => ∃ j < i, Place.row (a+j) <:+: Place.row (a+i)
  have cd := Finset.card_filter_add_card_filter_not (s := Finset.range L) p
  rw [Finset.card_range] at cd
  rcases le_total ((Finset.range L).filter p).card ((Finset.range L).filter (fun i => ¬ p i)).card
    with l | l
  · refine ⟨(Finset.range L).filter (fun i => ¬ p i),fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1,by omega,?_⟩
    intro i hi j hj ne g
    obtain ⟨i1,-⟩ := Finset.mem_filter.1 hi
    obtain ⟨j1,j2⟩ := Finset.mem_filter.1 hj
    exact j2 ⟨i,up (Finset.mem_range.1 i1) ne g (Finset.mem_range.1 j1),g⟩
  · refine ⟨(Finset.range L).filter p,fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1,by omega,?_⟩
    intro i hi j hj ne g
    obtain ⟨i1,m,hm,q⟩ := Finset.mem_filter.1 hi
    obtain ⟨j1,-⟩ := Finset.mem_filter.1 hj
    have j1 := Finset.mem_range.1 j1
    exact no_chain S T h no hm (up (Finset.mem_range.1 i1) ne g j1) j1 ⟨q,g⟩

/-! ### Bands: reading the pads back -/

lemma pad_iter (i m : ℕ) : left^[m] (aa i) = aa (i+m) ∧ right^[m] (bb i) = bb (i+m) := by
  unfold aa bb
  rw [Nat.add_comm i m,iterate_add_apply,iterate_add_apply]
  exact ⟨rfl,rfl⟩

lemma band_life (h : ∀ i < L, High s (aa (a+i)) (bb (a+i))) (no : ¬ High s (aa (a+L)) (bb (a+L)))
    (hi : i < L) : Life s left right (aa (a+i)) (bb (a+i)) (L-i) := by
  have e (m : ℕ) : Hi s left right (aa (a+i)) (bb (a+i)) m ↔ High s (aa (a+(i+m))) (bb (a+(i+m))) := by
    unfold Hi
    rw [(pad_iter _ _).1,(pad_iter _ _).2,Nat.add_assoc]
  exact ⟨fun m hm => (e m).2 (h _ (by omega)),fun g => no (by
    have := (e _).1 g; rwa [show i+(L-i) = L by omega] at this)⟩

/-- **The last L-1 high bands before a loss do not occur in one another.** -/
theorem band_apart (S : Unb) (T : Top s) (h : ∀ i < L, High s (aa (a+i)) (bb (a+i)))
    (no : ¬ High s (aa (a+L)) (bb (a+L))) (i1 : 1 ≤ i) (ij : i < j) (hj : j < L) :
    ¬ seg (aa (a+i)) (bb (a+i)) <:+: seg (aa (a+j)) (bb (a+j)) := by
  intro g
  obtain ⟨x,x1,x2,x3⟩ := place (aa_bb _) g
  have b1 := band (a+i)
  have b3 : Bd (a+j) x (x+(bb (a+i)-aa (a+i))) := ⟨x1,by omega,x2⟩
  have par : x.bodd = (aa (a+i)).bodd := by
    rcases line S T with v | f
    · refine (v (bb (a+i)-aa (a+i)) (aa (a+i)) x ⟨⟨a+i,?_⟩,⟨_,b3⟩,?_,?_⟩).symm <;>
        rw [Nat.add_sub_cancel' (aa_bb _)]
      · exact b1
      · exact x3
      · exact h i (by omega)
    · obtain ⟨i,rfl⟩ : ∃ m, i = m+1 := ⟨i-1,by omega⟩
      obtain ⟨j,rfl⟩ : ∃ m, j = m+1 := ⟨j-1,by omega⟩
      simp only [← Nat.add_assoc,aa_succ,bb_succ] at x1 x2 x3 ⊢
      have g3 := aa_ge (a+i)
      obtain ⟨c,c1,c2,c3⟩ := unpad_at (r := 0) (by omega) (aa_bb (a+i)) ⟨x3,rfl⟩
      have q := (padded.copy g3 (aa_bb _) (by
        by_contra! l
        have := left_mono (show c ≤ 2 by omega)
        have := left_mono g3
        have := left_mono (aa_ge (a+j))
        have e2 : left 2 = 2 := by decide +kernel
        have e3 : left 3 = 4 := by decide +kernel
        omega) c3).2
      rw [c2] at q
      have c4 : aa (a+j) ≤ c := by
        by_contra! l
        have := P_strictMono l
        have := le_P c
        unfold left at c2 x1; omega
      have c5 : c+(bb (a+i)-aa (a+i)) ≤ bb (a+j) := by
        by_contra! l
        have := P_strictMono l
        unfold right at q x2; omega
      have b := c3.bits
      rw [one,one] at b
      have b := (List.cons.inj b).1
      have E : EqH s (bb (a+i)-aa (a+i)) (aa (a+i)) c := by
        have k := Nat.add_sub_cancel' (aa_bb (a+i))
        exact ⟨⟨_,by rw [k]; exact band _⟩,⟨_,c4,by omega,c5⟩,by rw [k]; exact c3.word,
          by rw [k]; exact h i (by omega)⟩
      rw [← c2]
      have cg := (aa_ge (a+j)).trans c4
      exact padded.par cg g3 b (f _ _ _ E b.symm).symm
  have f := life_eq S T padded b1 b3 ⟨x3,by rw [one,one,par]⟩ (band_life h no (by omega))
  have := life_le padded b3 x1 x2 f (band_life h no hj)
  omega

/-- The bands grow, so incomparability holds in both directions. -/
theorem band_incomparable (S : Unb) (T : Top s) (h : ∀ i < L, High s (aa (a+i)) (bb (a+i)))
    (no : ¬ High s (aa (a+L)) (bb (a+L))) (i1 : 1 ≤ i) (hi : i < L) (j1 : 1 ≤ j) (hj : j < L)
    (ne : i ≠ j) : ¬ seg (aa (a+i)) (bb (a+i)) <:+: seg (aa (a+j)) (bb (a+j)) := by
  rcases lt_or_gt_of_ne ne with l | l
  · exact band_apart S T h no i1 l hj
  · intro g
    have q := g.length_le
    have e := g.eq_of_length_le ?_
    · exact band_apart S T h no j1 l hi (by rw [e])
    · rw [length_seg,length_seg]
      have grow (m : ℕ) : bb m-aa m ≤ bb (m+1)-aa (m+1) := by
        rw [aa_succ,bb_succ]
        have q := sub_le_P_sub (aa m) (bb m-aa m)
        rw [Nat.add_sub_cancel' (aa_bb m)] at q
        have := P_mono (aa_bb m)
        unfold left right; omega
      have mono : ∀ n ≥ a+j, bb (a+j)-aa (a+j) ≤ bb n-aa n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact le_rfl
        | succ n _ ih => exact ih.trans (grow n)
      exact mono _ (by omega)

/-- **No early match of cut 3**: for a < i < f no y in [4, B_{f-i}] matches cut 3 through i
digits. -/
theorem no_match (S : Unb) (T : Top s) (h : ∀ i < L, High s (aa (a+i)) (bb (a+i)))
    (no : ¬ High s (aa (a+L)) (bb (a+L))) (i1 : 1 ≤ i) (hi : i < L) (y4 : 4 ≤ y)
    (yb : y ≤ bb (L-i)) : phs (a+i) y ≠ phs (a+i) 3 := by
  intro e
  classical
  have ex : ∃ k, 1 ≤ k ∧ y ≤ bb k := ⟨L-i,by omega,yb⟩
  have sp := Nat.find_spec ex
  have mn := fun m => Nat.find_min (m := m) ex
  generalize Nat.find ex = k at sp mn
  have kl : k ≤ L-i := by
    by_contra! l
    exact mn _ l ⟨by omega,yb⟩
  have ay : aa k ≤ y := by
    rcases Nat.eq_or_lt_of_le sp.1 with q | q
    · rw [← q]; exact (show aa 1 = 4 by decide +kernel).le.trans y4
    · have := mn (k-1) (by omega)
      have l : bb (k-1) < y := by
        by_contra! g
        exact this ⟨by omega,g⟩
      refine le_trans ?_ l.le
      obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
      unfold aa bb
      rw [show m+2-1 = m+1 by omega,iterate_add_apply,iterate_add_apply (f := right)]
      have a5 : left^[2] 3 = 5 := by decide +kernel
      have a6 : right^[1] 3 = 6 := by decide +kernel
      rw [a5,a6]
      exact ends (by omega) m
  have p : At 0 (aa (a+i)) (bb (a+i)) (left^[a+i] y) :=
    (pads le_rfl le_rfl (by omega) (a+i) 0).2 ⟨by simp [seg_self],by rwa [zero_add]⟩
  have q := (Place.copy (q := 0) (r := 0) (a := aa (a+i)) (b := bb (a+i)) (by omega : 3 < y)
    (by rwa [zero_add]) le_rfl (at_self (aa_bb _) 0) le_rfl
    (by rw [Nat.add_sub_cancel' (aa_bb _)]; exact le_rfl)).2.1
  change _ + (left^[a+i] 3-left^[a+i] 3)+(bb (a+i)-aa (a+i)) ≤ _ at q
  have l : aa (a+(i+k)) ≤ left^[a+i] y := by
    rw [show a+(i+k) = k+(a+i) by omega,← (pad_iter k (a+i)).1]
    exact Monotone.iterate (fun _ _ h => left_mono h) _ ay
  have r : right^[a+i] y ≤ bb (a+(i+k)) := by
    rw [show a+(i+k) = k+(a+i) by omega,← (pad_iter k (a+i)).2]
    exact Monotone.iterate (fun _ _ h => right_mono h) _ sp.2
  have hh := h i hi
  rcases Nat.lt_or_ge (i+k) L with c | c
  · refine band_apart S T h no i1 (show i < i+k by omega) c ?_
    rw [← p.word]
    exact contained l (by omega) (by omega)
  · have : i+k = L := by omega
    rw [this] at l r
    refine no (High.mono (x := left^[a+i] y) (z := left^[a+i] y+(bb (a+i)-aa (a+i))) ?_ l (by omega)
      (by omega))
    unfold High; rw [p.word]; exact hh

end Kol.Rp
