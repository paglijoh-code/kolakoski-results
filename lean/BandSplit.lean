import BandBase
import StopTurn

/-! Periodic split heights of a seed with an exact return
(results/returns/split-residues). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.OM
open Kol.Strips (Split)
variable {a b d g i j m n p q r s t x y z u v D E : ℕ}

/-- A later copy of the seed word matching exactly `t` bits. -/
def Ht (a d t : ℕ) := ∃ D > 0, seg a (a+d) = seg (a+D) (a+d+D) ∧ Split a (a+D) t

/-- `r` is the residue of arbitrarily large seed split heights: the set `B`. -/
def Hi (a d g r : ℕ) := ∀ N, ∃ t ≥ N, t ≡ r [MOD g] ∧ Ht a d t

/-- The words inside bands with ages congruent to `r`. -/
def Lang (a d g r : ℕ) (W : List Bool) :=
  ∃ j x z, j ≡ r [MOD g] ∧ Ins a d j x z ∧ seg x z = W

/-- Closed under exchange of 1 and 2. -/
def Closed (a d g r : ℕ) := ∀ W, Lang a d g r W → Lang a d g r (flip W)

lemma split_unique (h : Split x y t) (h' : Split x y s) : t = s := by
  have aux {t s : ℕ} (h : Split x y t) (h' : Split x y s) : s ≤ t := by
    by_contra! c
    exact h.2 (truncBits c h'.1)
  exact le_antisymm (aux h' h) (aux h h')

/-- High splits of the seed are late. -/
lemma split_late (a N : ℕ) : ∃ T, ∀ t ≥ T, ∀ D, Split a (a+D) t → N ≤ D := by
  induction N with
  | zero => exact ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨T,h⟩ := ih
    by_cases e : ∃ s, Split a (a+N) s
    · obtain ⟨s,hs⟩ := e
      refine ⟨max T (s+1),fun t ht D hD => ?_⟩
      have := h t (by omega) D hD
      rcases Nat.eq_or_lt_of_le this with rfl | lt
      · have := split_unique hs hD; omega
      · exact lt
    · refine ⟨T,fun t ht D hD => ?_⟩
      have := h t ht D hD
      rcases Nat.eq_or_lt_of_le this with rfl | lt
      · exact (e ⟨t,hD⟩).elim
      · exact lt

lemma left_bit (hx : 1 ≤ x) : k (left x) = !x.bodd := SQ.k_pred_P hx

lemma left_succ (hx : 1 ≤ x) : left x+1 = P x := by
  have := le_P x
  unfold left
  omega

lemma padSplit (hx : 1 ≤ x) (hy : 1 ≤ y) (h : Split x y (t+1)) : Split (left x) (left y) t := by
  obtain ⟨e,s⟩ := Strips.dropBit h
  have l : k (left x) = k (left y) := by rw [left_bit hx,left_bit hy,e]
  refine ⟨?_,fun c => s.2 ?_⟩
  · apply (Dek.phs_step_iff l).mp
    rw [left_succ hx,left_succ hy]; exact s.1
  · rw [← left_succ hx,← left_succ hy]
    exact (Dek.phs_step_iff l).mpr c

lemma padSplits (hx : 3 ≤ x) (hy : 3 ≤ y) (h : Split x y (m+n)) :
    Split (left^[n] x) (left^[n] y) m := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    have := left_grows hx
    have := left_grows hy
    exact ih (by omega) (by omega) (padSplit (by omega) (by omega) h)

lemma flip_append (u v : List Bool) : flip (u ++ v) = flip u ++ flip v := List.map_append

/-- Corresponding pieces of exchanged words are exchanged. -/
lemma flipSub {X Z : ℕ} (e : seg X Z = flip (seg x z)) (l : x ≤ u) (h : u ≤ v) (r : v ≤ z)
    (hX : X ≤ Z) : seg (X+(u-x)) (X+(v-x)) = flip (seg u v) := by
  have len := congrArg List.length e
  rw [length_seg,Seeds.flip,List.length_map,length_seg] at len
  have s1 : seg X Z = seg X (X+(u-x)) ++ (seg (X+(u-x)) (X+(v-x)) ++ seg (X+(v-x)) Z) := by
    rw [seg_append (by omega) (by omega),seg_append (by omega) (by omega)]
  have s2 : seg x z = seg x u ++ (seg u v ++ seg v z) := by
    rw [seg_append h r,seg_append l (h.trans r)]
  rw [s1,s2,flip_append,flip_append] at e
  have e1 := (List.append_inj e (by rw [length_seg,Seeds.flip,List.length_map,length_seg]; omega)).2
  exact (List.append_inj e1
    (by rw [length_seg,Seeds.flip,List.length_map,length_seg]; omega)).1

/-- Padding two copies that start at cuts of opposite parity exchanges the letters. -/
lemma flipPad (hx : 1 ≤ x) (xz : x ≤ z) (w : seg x z = seg (x+E) (z+E))
    (ne : x.bodd ≠ (x+E).bodd) :
    seg (left (x+E)) (right (z+E)) = flip (seg (left x) (right z)) := by
  have h1 : (x+E).bodd = !x.bodd := by
    revert ne; cases x.bodd <;> cases (x+E).bodd <;> decide
  have h2 : (z+E).bodd = !z.bodd := by
    rw [Nat.bodd_add] at h1 ⊢
    revert h1; cases x.bodd <;> cases E.bodd <;> cases z.bodd <;> decide
  rw [padded_word (by omega) (by omega),padded_word hx xz,flip_append,flip_append,← w,h1,h2,
    Stop.flip_E]
  rfl

/-- Reading the parent of an exchanged padded word. -/
lemma unflip {X Z : ℕ} (hx : 1 ≤ x) (xz : x ≤ z)
    (e : seg X Z = flip (seg (left x) (right z))) :
    ∃ c, seg x z = seg c (c+(z-x)) ∧ x.bodd ≠ c.bodd ∧ left c = X ∧ right (c+(z-x)) = Z := by
  have pm := P_mono xz
  have lx := left_succ hx
  have rz : right z = P z+1 := rfl
  have len := congrArg List.length e
  rw [length_seg,Seeds.flip,List.length_map,length_seg] at len
  have XZ : X ≤ Z := by omega
  have letter (u : ℕ) (l : left x ≤ u) (r : u < right z) : k (X+(u-left x)) = !k u := by
    have h := flipSub e l (Nat.le_succ u) r XZ
    rw [show X+(u+1-left x) = X+(u-left x)+1 by omega,seg_single,seg_single] at h
    exact (List.cons.inj h).1
  have a0 := letter (left x) le_rfl (by omega)
  have a1 := letter (P x) (by omega) (by omega)
  rw [Nat.sub_self,Nat.add_zero,left_bit hx] at a0
  rw [show X+(P x-left x) = X+1 by omega,k_P] at a1
  have z1 : 1 ≤ z := by omega
  have lz := left_succ z1
  have b0 := letter (left z) (by omega) (by omega)
  have b1 := letter (P z) (by omega) (by omega)
  rw [left_bit z1] at b0
  rw [k_P] at b1
  have bd1 : RO.bd (X+1) := by
    apply (RO.bd_iff (by omega)).mpr
    rw [Nat.add_sub_cancel,a0,a1]
    cases x.bodd <;> decide
  have bd2 : RO.bd (X+(P z-left x)) := by
    apply (RO.bd_iff (by omega)).mpr
    rw [show X+(P z-left x)-1 = X+(left z-left x) by omega,b0,b1]
    cases z.bodd <;> decide
  obtain ⟨c,hc⟩ := bd1
  obtain ⟨f,hf⟩ := bd2
  have cf : c ≤ f := FC.P_le_iff.mp (by omega)
  have bit : c.bodd = !x.bodd := by rw [← k_P,hc,a1]
  have w : seg x z = seg c f := by
    have h := flipSub e (show left x ≤ P x by omega) pm (show P z ≤ right z by omega) XZ
    rw [show X+(P x-left x) = P c by omega,← hf,← E_seg cf,← E_seg xz,← Stop.flip_E,bit] at h
    exact (MR.E_inj _ _ _ h).symm
  have lw := congrArg List.length w
  rw [length_seg,length_seg] at lw
  have ff : c+(z-x) = f := by omega
  have c1 : 1 ≤ c := by
    by_contra! c0
    have : c = 0 := by omega
    subst this
    have : P 0 = 0 := by decide
    omega
  have lc := left_succ c1
  refine ⟨c,by rw [ff]; exact w,by rw [bit]; cases x.bodd <;> decide,by omega,?_⟩
  rw [ff]
  unfold right
  omega

lemma Ins.sub (h : Ins a d j x z) (l : x ≤ u) (uv : u ≤ v) (r : v ≤ z) : Ins a d j u v :=
  ⟨h.lo.trans l,uv,r.trans h.hi⟩

/-- A word inside a band, moved to a high band of the same class. -/
lemma Period.word (H : Period a d g) (ha : 3 ≤ a) (h : Ins a d j x z) (q : ℕ) :
    ∃ M, ∀ m ≥ M, j ≡ m [MOD g] → ∃ D, Sh q x z D ∧ Ins a d m (x+D) (z+D) ∧
      Sh q (L a j) (R a d j) D ∧ L a m ≤ L a j+D ∧ R a d j+D ≤ R a d m := by
  obtain ⟨M,hM⟩ := H.move ha j q
  refine ⟨M,fun m hm e => ?_⟩
  obtain ⟨D,s,l,r⟩ := hM m hm e
  have := h.lo
  have := h.le
  have := h.hi
  exact ⟨D,s.inner h.lo h.le h.hi,⟨by omega,by omega,by omega⟩,s,l,r⟩

/-- Splits at a residue exchange the next class. -/
theorem closed_of (C : Chain a d) (H : Period a d g) (h : Hi a d g r) :
    Closed a d g (r+1) := by
  have ha : 3 ≤ a := by have := C.lo; omega
  rintro W ⟨j,x,z,ej,ins,rfl⟩
  obtain ⟨M,hM⟩ := H.word ha ins 0
  obtain ⟨p,hp⟩ := H.divis
  obtain ⟨N,hN⟩ := cover ha C.grow d
  obtain ⟨T,hT⟩ := split_late a N
  obtain ⟨t,ht,et,D,D0,w,sp⟩ := h (max M (max T p))
  obtain ⟨i,li,ri⟩ := hN (a+D) ((hT t (by omega) D sp).trans (Nat.le_add_left _ _))
  have pl : Pl a d (0+t) i (a+D) :=
    ⟨li,ri,by rw [w,show a+d+D = a+D+d by omega],by rw [Nat.zero_add]; exact sp.1⟩
  have gi : g ∣ i := hp i (Age.down ⟨_,pl⟩ (by omega))
  obtain ⟨E,s,le,l,r'⟩ := place ha pl
  have ne : (L a t).bodd ≠ (L a t+E).bodd := by
    rw [le]
    exact Strips.diff (padSplits ha (by omega) (by rw [Nat.zero_add]; exact sp))
  have lt := LL ha t
  have fl := flipPad (by omega) (LR a d t) s.word ne
  rw [← Ls,← Rs] at fl
  obtain ⟨F,s',i',-⟩ := hM (t+1) (by omega) (ej.trans (et.symm.add_right 1))
  have := i'.lo
  have := i'.le
  have := i'.hi
  have a1 : L a (t+i+1) ≤ left (L a t+E) := by rw [Ls]; exact lm l
  have a2 : right (R a d t+E) ≤ R a d (t+i+1) := by rw [Rs]; exact rm r'
  have len := congrArg List.length fl
  rw [length_seg,Seeds.flip,List.length_map,length_seg] at len
  have big := LR a d (t+1)
  have wide : left (L a t+E) ≤ right (R a d t+E) := by
    have := P_mono (show L a t+E ≤ R a d t+E by have := LR a d t; omega)
    unfold left right; omega
  have sub := flipSub fl i'.lo i'.le i'.hi wide
  refine ⟨t+i+1,_,_,?_,⟨?_,?_,?_⟩,by rw [sub,s'.word]⟩
  · have z : t+i ≡ r+0 [MOD g] := et.add (Nat.modEq_zero_iff_dvd.mpr gi)
    exact z.add_right 1
  · omega
  · omega
  · omega

/-- An exchange-closed class gives every band of the earlier classes an
arbitrarily late copy, inside a band of its own class, splitting where the
residues ask for it. -/
theorem splits (C : Chain a d) (H : Period a d g) (h : Closed a d g (r+1))
    (e : j+t ≡ r [MOD g]) (N : ℕ) :
    ∃ D ≥ N, 0 < D ∧ ∃ m, j ≡ m [MOD g] ∧ L a m ≤ L a j+D ∧ R a d j+D ≤ R a d m ∧
      seg (L a j) (R a d j) = seg (L a j+D) (R a d j+D) ∧ Split (L a j) (L a j+D) t := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨i,X,Z,ei,ins,w⟩ := h _ ⟨j+t+1,_,_,e.add_right 1,band a d (j+t+1),rfl⟩
  obtain ⟨M,hM⟩ := H.word ha ins 0
  obtain ⟨m,hm,em⟩ := high H.pos j (M+N+L a j+j+1)
  have ei' : i ≡ m+t+1 [MOD g] := ei.trans ((e.symm.trans (em.add_right t)).add_right 1)
  obtain ⟨F,s,i',-⟩ := hM (m+t+1) (by omega) ei'
  have big := LL ha (j+t)
  rw [s.word,Ls,Rs] at w
  obtain ⟨c,w',ne,lc,rc⟩ := unflip (by omega) (LR a d (j+t)) w
  have lo := i'.lo
  have hi := i'.hi
  rw [← lc,Ls] at lo
  rw [← rc,Rs] at hi
  have three := LL ha (m+t)
  have c3 : 3 ≤ c := by
    by_contra! c0
    have h1 := left_grows (show 3 ≤ L a (m+t) by omega)
    have h2 := lm (show c ≤ 3 by omega)
    have h3 : left 3 = 4 := by decide
    omega
  have l1 : L a (m+t) ≤ c := leL (n := 1) c3 lo
  have r1 : c+(R a d (j+t)-L a (j+t)) ≤ R a d (m+t) := leR (n := 1) hi
  have jm : L a (j+t) < L a (m+t) := Llt ha (by omega)
  have oo := LR a d (j+t)
  have sh : Sh 0 (L a (j+t)) (R a d (j+t)) (c-L a (j+t)) := by
    refine ⟨?_,rfl⟩
    rw [show L a (j+t)+(c-L a (j+t)) = c by omega,
      show R a d (j+t)+(c-L a (j+t)) = c+(R a d (j+t)-L a (j+t)) by omega]
    exact w'
  have s1 := sh.shift (by omega)
  rw [Nat.add_comm j t,Ladd,Radd] at s1
  obtain ⟨f,s2,l2,r2⟩ := pull (by have := LL ha j; omega) (LR a d j) s1
  rw [← Ladd,Nat.add_comm t j] at l2
  rw [← Radd,← Ladd,Nat.add_comm t j] at r2
  have l3 : L a m ≤ L a j+f := by
    apply leL (n := t) (by have := LL ha j; omega)
    rw [← Ladd,Nat.add_comm t m,← l2]
    omega
  have r3 : R a d j+f ≤ R a d m := by
    apply leR (n := t)
    rw [← Radd,Nat.add_comm t m,← r2]
    omega
  have lm' := LL ha m
  refine ⟨f,by omega,s2.pos,m,em,l3,r3,s2.eq,?_,fun c' => ?_⟩
  · have := s2.bits
    rwa [Nat.zero_add] at this
  · have s3 : Shift (1+t) (L a j) (R a d j) f :=
      ⟨s2.pos,s2.eq,by rw [Nat.add_comm 1 t]; exact c'⟩
    obtain ⟨f',s4,_,l4⟩ := lift (by have := LL ha j; omega) (LR a d j) s3
    have l5 := l4 _ le_rfl (LR a d j)
    have b := s4.bits
    rw [l5,← l2,← Ladd,Nat.add_comm t j,show L a (j+t)+(c-L a (j+t)) = c by omega,
      phs_succ,phs_succ,List.cons.injEq] at b
    exact ne b.1

/-- `B` against exchange closure: `r ∈ B` exactly when the class `r+1` is closed. -/
theorem residues (C : Chain a d) (H : Period a d g) (r : ℕ) :
    Hi a d g r ↔ Closed a d g (r+1) := by
  refine ⟨closed_of C H,fun h N => ?_⟩
  obtain ⟨t,ht,et⟩ := high H.pos r N
  obtain ⟨D,_,D0,_,_,_,_,w,s⟩ :=
    splits C H h (j := 0) (t := t) (by rw [Nat.zero_add]; exact et.symm) 0
  exact ⟨t,ht,et.symm,D,D0,w,s⟩

/-- Every height with residue in `B` is a seed split height, and all but
finitely many seed split heights have residue in `B`. -/
theorem heights (C : Chain a d) (H : Period a d g) :
    (∀ t, Hi a d g t → Ht a d t) ∧ ∃ T, ∀ t ≥ T, Ht a d t → Hi a d g t := by
  classical
  constructor
  · intro t h
    obtain ⟨D,_,D0,_,_,_,_,w,s⟩ :=
      splits C H ((residues C H t).mp h) (j := 0) (t := t) (by rw [Nat.zero_add]) 0
    exact ⟨D,D0,w,s⟩
  have ch (r : ℕ) : ∃ N, ¬ Hi a d g r → ∀ t ≥ N, t ≡ r [MOD g] → ¬ Ht a d t := by
    by_cases h : Hi a d g r
    · exact ⟨0,fun h' => (h' h).elim⟩
    · unfold Hi at h
      push Not at h
      obtain ⟨N,hN⟩ := h
      exact ⟨N,fun _ => hN⟩
  choose f hf using ch
  refine ⟨(Finset.range g).sup f,fun t ht h => ?_⟩
  have st : Hi a d g (t%g) := by
    by_contra c
    exact hf _ c t ((Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.mod_lt t H.pos))).trans ht)
      (Nat.mod_modEq t g).symm h
  intro N
  obtain ⟨s,hs,es,z⟩ := st N
  exact ⟨s,hs,es.trans (Nat.mod_modEq t g),z⟩

/-- Every occurrence inside band `j` has arbitrarily late copies splitting at
every `t` with `j+t` in `B`. -/
theorem occurrence (C : Chain a d) (H : Period a d g) (h : Hi a d g (j+t))
    (ins : Ins a d j x z) (N : ℕ) :
    ∃ D ≥ N, 0 < D ∧ seg x z = seg (x+D) (z+D) ∧ Split x (x+D) t := by
  obtain ⟨D,hD,D0,_,_,_,_,w,s⟩ := splits C H ((residues C H _).mp h) (Nat.ModEq.refl (j+t)) N
  have xz := ins.lo.trans ins.le
  have c := fun n => cross w ins.lo (ins.le.trans ins.hi) n
  have sh : Sh 0 (L a j) (R a d j) D := ⟨w,rfl⟩
  exact ⟨D,hD,D0,(sh.inner ins.lo ins.le ins.hi).word,(c t).mp s.1,
    fun e => s.2 ((c (t+1)).mpr e)⟩

/-- With two classes and `B` nonempty, an occurrence in two neighbouring bands
splits at every height. -/
theorem overlap (C : Chain a d) (H : Period a d 2) (h : Hi a d 2 r)
    (h0 : Ins a d j x z) (h1 : Ins a d (j+1) x z) (t N : ℕ) :
    ∃ D ≥ N, 0 < D ∧ seg x z = seg (x+D) (z+D) ∧ Split x (x+D) t := by
  have move {s : ℕ} (e : r ≡ s [MOD 2]) : Hi a d 2 s := fun N => by
    obtain ⟨t,l,m,p⟩ := h N
    exact ⟨t,l,m.trans e,p⟩
  rcases Nat.mod_two_eq_zero_or_one (r+(j+t)) with q | q
  · exact occurrence C H (move (by unfold Nat.ModEq; omega)) h0 N
  · exact occurrence C H (move (by unfold Nat.ModEq; omega)) h1 N

/-- Three marked occurrences in one class raise the two-return rank there. -/
theorem raise (C : Chain a d) (H : Period a d g) {j₁ j₂ j₃ x₁ x₂ x₃ n s : ℕ}
    (e₁ : j₁ ≡ r [MOD g]) (e₂ : j₂ ≡ r [MOD g]) (e₃ : j₃ ≡ r [MOD g])
    (h₁ : Ins a d j₁ x₁ (x₁+n)) (h₂ : Ins a d j₂ x₂ (x₂+n)) (h₃ : Ins a d j₃ x₃ (x₃+n))
    (w₂ : seg x₁ (x₁+n) = seg x₂ (x₂+n)) (w₃ : seg x₁ (x₁+n) = seg x₃ (x₃+n))
    (b : x₁.bodd = x₂.bodd) (p : (P x₁).bodd ≠ (P x₂).bodd) (o : x₁.bodd ≠ x₃.bodd)
    (rk : InB s (seg x₁ (x₁+n))) : ∃ W, Lang a d g r W ∧ InB (s+1) W := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨M₁,k₁⟩ := H.word ha h₁ 2
  obtain ⟨M₂,k₂⟩ := H.word ha h₂ 2
  obtain ⟨M₃,k₃⟩ := H.word ha h₃ 2
  obtain ⟨m,hm,em⟩ := high H.pos r (M₁+M₂+M₃)
  obtain ⟨D₁,s₁,i₁,-⟩ := k₁ m (by omega) (e₁.trans em)
  obtain ⟨D₂,s₂,i₂,-⟩ := k₂ m (by omega) (e₂.trans em)
  obtain ⟨D₃,s₃,i₃,-⟩ := k₃ m (by omega) (e₃.trans em)
  have bits {x y : ℕ} (h : phs 2 x = phs 2 y) : x.bodd = y.bodd ∧ (P x).bodd = (P y).bodd := by
    rw [phs_succ,phs_succ,phs_succ,phs_succ,List.cons.injEq,List.cons.injEq] at h
    exact ⟨h.1,h.2.1⟩
  have b₁ := bits s₁.bits
  have b₂ := bits s₂.bits
  have b₃ := bits s₃.bits
  have t₁ := s₁.word
  have t₂ := s₂.word
  have t₃ := s₃.word
  have f (x D : ℕ) : x+n+D = x+D+n := by omega
  rw [f] at t₁ t₂ t₃
  refine ⟨_,⟨m,_,_,em.symm,band a d m,rfl⟩,Place.three rk i₁.lo i₂.lo i₃.lo
    (by have := i₁.hi; omega) (by have := i₂.hi; omega) (by have := i₃.hi; omega)
    t₁.symm (by rw [← t₂,w₂]) (by rw [← t₃,w₃]) ?_ ?_ ?_⟩
  · rw [← b₁.1,← b₂.1,b]
  · rw [← b₁.2,← b₂.2]; exact p
  · rw [← b₁.1,← b₃.1]; exact o

/-- When `K` omits a smooth word each class has a greatest rank. -/
theorem top (C : Chain a d) (H : Period a d g) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) (r : ℕ) :
    ∃ s, (∃ W, Lang a d g r W ∧ InB s W) ∧ ∀ W, Lang a d g r W → ¬ InB (s+1) W := by
  classical
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨h,y,ms⟩ := misses_of_omitted sm om
  have cap (W : List Bool) (hW : Lang a d g r W) : ¬ InB (2^h-1) W := by
    obtain ⟨j,x,z,_,i,rfl⟩ := hW
    have := rank_le ms x (z-x)
    rwa [Nat.add_sub_of_le i.le] at this
  have ex : ∃ s, ∀ W, Lang a d g r W → ¬ InB s W := ⟨_,cap⟩
  have spec := Nat.find_spec ex
  cases q : Nat.find ex with
  | zero =>
    rw [q] at spec
    obtain ⟨N,hN⟩ := C.grow 3
    obtain ⟨m,hm,em⟩ := high H.pos r N
    have := hN m hm
    have := Llt ha (show m < m+1 by omega)
    exact (spec _ ⟨m,_,_,em.symm,band a d m,rfl⟩ (Place.mixed (by omega))).elim
  | succ s =>
    rw [q] at spec
    have := Nat.find_min ex (show s < Nat.find ex by omega)
    push Not at this
    exact ⟨s,this,spec⟩

/-- Under omission `B` has no two cyclically consecutive residues. -/
theorem noAdjacent (C : Chain a d) (H : Period a d g) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) (r : ℕ) : ¬ (Hi a d g r ∧ Hi a d g (r+1)) := by
  rintro ⟨h0,h1⟩
  obtain ⟨s,⟨W,⟨j,x,z,ej,ins,rfl⟩,rk⟩,mx⟩ := top C H sm om r
  have big : InB s (seg (L a j) (R a d j)) := Place.sub_seg ins.lo ins.le ins.hi rk
  obtain ⟨D,_,_,m,em,l,r1,w0,s0⟩ := splits C H (closed_of C H h0) (j := j) (t := 0) ej 0
  obtain ⟨E,_,_,n,en,l',r2,w1,s1⟩ :=
    splits C H (closed_of C H h1) (j := j) (t := 1) (ej.add_right 1) 0
  have o := LR a d j
  have f : L a j+(R a d j-L a j) = R a d j := by omega
  have f' (D : ℕ) : L a j+D+(R a d j-L a j) = R a d j+D := by omega
  obtain ⟨V,hV,rV⟩ := raise C H (n := R a d j-L a j) (s := s) ej (en.symm.trans ej)
    (em.symm.trans ej) (x₁ := L a j) (x₂ := L a j+E) (x₃ := L a j+D)
    (by rw [f]; exact band a d j) (by rw [f']; exact ⟨l',by omega,r2⟩)
    (by rw [f']; exact ⟨l,by omega,r1⟩) (by rw [f,f']; exact w1) (by rw [f,f']; exact w0)
    (Strips.dropBit s1).1 (Strips.diff (Strips.dropBit s1).2) (Strips.diff s0)
    (by rw [f]; exact big)
  exact mx V hV rV

/-- Unbounded seed disagreements beside an exact return need two classes. -/
theorem two_classes (C : Chain a d) (H : Period a d g) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) (unb : ∀ N, ∃ t ≥ N, Ht a d t) : 2 ≤ g := by
  by_contra! c
  have g1 : g = 1 := by have := H.pos; omega
  subst g1
  have all (r : ℕ) : Hi a d 1 r := fun N => by
    obtain ⟨t,l,h⟩ := unb N
    exact ⟨t,l,Nat.modEq_one,h⟩
  exact noAdjacent C H sm om 0 ⟨all 0,all 1⟩

#print axioms residues
#print axioms heights
#print axioms occurrence
#print axioms overlap
#print axioms noAdjacent
#print axioms two_classes
end Kol.Band
