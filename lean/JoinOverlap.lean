import JoinCount
import Roots

/-! # Exchanged unions of recurrent words (results/returns/joined-intervals) -/
namespace Kol.Joined
open List Function Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
open Kol.EndsTest Kol.RO Kol.FC Kol.MR

variable {q r a b c d x y z s t i n m u v L R N : ℕ}

/-- The letter exchange of the word between the cuts a and d occurs arbitrarily late. -/
def Swap (a d : ℕ) : Prop := ∀ N, ∃ p ≥ N, seg p (p+(d-a)) = Seeds.flip (seg a d)

lemma Swap.sub (h : Swap a d) (lo : a ≤ x) (xz : x ≤ y) (hi : y ≤ d) : Swap x y := by
  intro N
  obtain ⟨p,hp,e⟩ := h N
  refine ⟨p+(x-a),by omega,?_⟩
  have g := congrArg (fun w => (w.drop (x-a)).take (y-x)) e
  have i := Dek.seg_sub (S := p) (x := x-a) (y := y-a) (T := p+(d-a)) (by omega) (by omega)
  have j := Dek.seg_sub (S := a) (x := x-a) (y := y-a) (T := d) (by omega) (by omega)
  rw [show y-a-(x-a) = y-x by omega] at i j
  rw [show a+(x-a) = x by omega,show a+(y-a) = y by omega] at j
  rw [show p+(x-a)+(y-x) = p+(y-a) by omega,i,j]
  simpa [Seeds.flip,List.map_drop,List.map_take] using g

/-- Condition 2 for the pads of the cut z. -/
def Exchanged (z : ℕ) : Prop := ∀ N, ∃ h ≥ N, ∃ a b c d,
  Nb 0 a b c d ∧ left^[h] z ≤ a ∧ d ≤ right^[h] z ∧ Swap a d

/-- Condition 3 for the pads of the cut z and the precision q. -/
def Marked (q z : ℕ) : Prop := ∀ N, ∃ h ≥ N, ∃ a b c d,
  Nb (q+1) a b c d ∧ left^[h] z ≤ a ∧ d ≤ right^[h] z ∧ Far q a d

/-- The pad of an interval: one letter, the complete runs, one letter. -/
lemma pad_word (ha : 1 ≤ a) (ab : a ≤ b) :
    seg (left a) (right b) = (!a.bodd) :: (E a.bodd (seg a b) ++ [b.bodd]) := by
  have := le_P a
  have := P_mono ab
  rw [seg_cons (by rw [left_eq,right_eq]; omega),left_eq,right_eq,SQ.k_pred_P ha,
    Nat.sub_add_cancel (by omega),seg_snoc (P_mono ab),k_P,E_seg ab]

/-- A union with recurrent copies of which only finitely many match the next bit. -/
theorem swap_pad (ha : 1 ≤ a) (ab : a ≤ b) (f : Far 0 a b) (no : ¬ Far 1 a b) :
    Swap (left a) (right b) := by
  intro N
  unfold Far at no
  push Not at no
  obtain ⟨M,hM⟩ := no
  obtain ⟨y,hy,w⟩ := f (M+N+1)
  have odd : y.bodd = !a.bodd := by
    by_contra g
    refine hM y (by omega) ⟨w.word,by
      have : y.bodd = a.bodd := by revert g; cases y.bodd <;> cases a.bodd <;> simp
      rw [phs_succ,phs_succ,this]; rfl⟩
  have := le_P y
  refine ⟨left y,by rw [left_eq]; omega,?_⟩
  have p := pad_word (show 1 ≤ y by omega) (Nat.le_add_right y (b-a))
  have e : (y+(b-a)).bodd = !b.bodd := by
    have : b.bodd = (a.bodd ^^ (b-a).bodd) := by
      rw [← Nat.bodd_add,Nat.add_sub_cancel' ab]
    rw [Nat.bodd_add,odd,this]
    cases a.bodd <;> cases (b-a).bodd <;> rfl
  rw [w.word,odd,e,E_not_map] at p
  have q := pad_word ha ab
  have eq : seg (left y) (right (y+(b-a))) = Seeds.flip (seg (left a) (right b)) := by
    rw [p,q]; simp [Seeds.flip]
  have len := congrArg List.length eq
  have o : left y ≤ right (y+(b-a)) := by
    have := P_mono (Nat.le_add_right y (b-a))
    rw [left_eq,right_eq]; omega
  simp only [Seeds.flip,List.length_map,length_seg] at len
  rw [← len,Nat.add_sub_cancel' o,eq]

lemma Nb.whole (h : Nb q a b c d) : ¬ Far q a d := fun f => by
  have := (h.first.max a d h.first.four le_rfl h.right.le f).2
  have := h.right
  omega

lemma Nb.ad (h : Nb q a b c d) : a ≤ d := by
  have := h.first.le
  have := h.right
  omega

/-- A late consecutive pair is padded to a consecutive pair. -/
lemma pad_pair (A : NoCut) (q : ℕ) : ∃ S, ∀ a b c d, S ≤ a → Nb (q+1) a b c d →
    Nb q (left a) (right b) (left c) (right d) := by
  obtain ⟨S,hS⟩ := wide q 2
  obtain ⟨B,hB⟩ := ext_upto A (S+5)
  have long (x y : ℕ) (h : Mq q x y) (hx : S ≤ x) : x+2 ≤ y := by
    by_contra! w
    have := (h.max x (x+2) h.four le_rfl (by omega) (hS x hx)).2
    omega
  have img (a b : ℕ) (hB' : B < a) (h : Mq (q+1) a b) : Mq q (left a) (right b) := by
    have a4 := h.four
    have := left_grows (show 3 ≤ a by omega)
    have := le_P b
    have := h.le
    have := P_mono h.le
    have rb : a < right b := by rw [right_eq]; omega
    obtain ⟨x,y,l,r,m⟩ := cover A (q := q) (a := left a) (b := right b) (by omega)
      (by rw [left_eq,right_eq]; omega) ((far_pad (by omega) h.le).mpr h.far)
    have x5 : S+5 < x := by
      by_contra! w
      have := hB x (by have := m.four; omega) w y (m.far.weaken (Nat.zero_le q))
      omega
    obtain ⟨u,v,p,e₁,e₂⟩ := m.parent (by omega) (long x y m (by omega))
    have ua : u ≤ a := by
      by_contra! w
      have := left_lt (by omega) w
      omega
    have bv : b ≤ v := by
      by_contra! w
      have := right_lt w
      omega
    obtain ⟨rfl,rfl⟩ := h.max u v p.four ua bv p.far
    rwa [e₁,e₂]
  refine ⟨B+S+6,fun a b c d ha h => ?_⟩
  have := h.lt
  have := P_mono h.meet
  refine ⟨img a b (by omega) h.first,img c d (by omega) h.last,left_lt (by omega) h.lt,
    by rw [left_eq,right_eq]; omega,right_lt h.right,fun x y m ⟨l,g⟩ => ?_⟩
  have := left_grows (show 3 ≤ a by omega)
  obtain ⟨u,v,p,e₁,_⟩ := m.parent (by omega) (long x y m (by omega))
  refine h.next u v p ⟨?_,?_⟩
  · by_contra! w
    have := lm w
    omega
  · by_contra! w
    have := lm w
    omega

theorem marked_of_noCut (A : NoCut) (q : ℕ) (hz : 4 ≤ z) : Marked q z := placed A q hz

theorem exchanged_of_noCut (A : NoCut) (hz : 4 ≤ z) : Exchanged z := by
  intro N
  obtain ⟨S,hS⟩ := pad_pair A 0
  obtain ⟨h,hh,a,b,c,d,nb,lo,hi,f⟩ := placed A 0 hz (N+S)
  have := grows (show 3 ≤ z by omega) h
  have a4 := nb.first.four
  refine ⟨h+1,by omega,left a,right b,left c,right d,hS a b c d (by omega) nb,?_,?_,
    swap_pad (by omega) nb.ad f nb.whole⟩
  · rw [iterate_succ_apply']; exact lm lo
  · rw [iterate_succ_apply']; exact rm hi

/-- A supplied cut is incompatible with pairs of distinct members in its pads. -/
lemma no_pairs (hz : 3 ≤ z) (s : Strong z z) (h : ℕ) (nb : Nb q a b c d)
    (lo : left^[h] z ≤ a) (hi : d ≤ right^[h] z) : False :=
  nb.whole (((full_far hz le_rfl h q).mpr ((far_strong le_rfl).mpr s (q+h))).sub lo nb.ad hi)

lemma strong_four (h : Strong 3 3) : Strong 4 4 := by
  have p := h.pad (by decide) le_rfl
  rw [show left 3 = 4 by decide,show right 3 = 6 by decide] at p
  exact p.sub le_rfl le_rfl (by decide)

lemma noCut_of (h : ∀ z ≥ 4, ¬ Strong z z) : NoCut := by
  intro x hx s
  rcases hx.eq_or_lt with e | e
  · exact h 4 le_rfl (strong_four (by rwa [← e] at s))
  · exact h x e s

theorem noCut_of_exchanged (h : ∀ z ≥ 4, Exchanged z) : NoCut := noCut_of fun z hz s => by
  obtain ⟨n,_,a,b,c,d,nb,lo,hi,_⟩ := h z hz 0
  exact no_pairs (by omega) s n nb lo hi

/-- One precision suffices. -/
theorem noCut_of_marked (h : ∀ z ≥ 4, Marked q z) : NoCut := noCut_of fun z hz s => by
  obtain ⟨n,_,a,b,c,d,nb,lo,hi,_⟩ := h z hz 0
  exact no_pairs (by omega) s n nb lo hi

/-- **Theorem.** The three conditions are equivalent. -/
theorem main : [NoCut, ∀ z ≥ 4, Exchanged z, ∀ q, ∀ z ≥ 4, Marked q z].TFAE := by
  tfae_have 1 → 2 := fun A _ hz => exchanged_of_noCut A hz
  tfae_have 1 → 3 := fun A q _ hz => marked_of_noCut A q hz
  tfae_have 2 → 1 := noCut_of_exchanged
  tfae_have 3 → 1 := fun h => noCut_of_marked (h 0)
  tfae_finish

/-- The original union of condition 2 has only finitely many occurrences. -/
theorem finite_union (h : Nb 0 a b c d) :
    ∃ M, ∀ y ≥ M, seg y (y+(d-a)) ≠ seg a d := by
  have := h.whole
  unfold Far at this
  push Not at this
  obtain ⟨M,hM⟩ := this
  exact ⟨M,fun y hy e => hM y hy ⟨e,rfl⟩⟩

/-- All late joint copies matching q bits disagree at the next bit. -/
theorem next_bit (h : Nb (q+1) a b c d) :
    ∃ M, ∀ y ≥ M, At q a d y → (P^[q] y).bodd ≠ (P^[q] a).bodd := by
  have := h.whole
  unfold Far at this
  push Not at this
  obtain ⟨M,hM⟩ := this
  refine ⟨M,fun y hy w e => hM y hy ⟨w.word,?_⟩⟩
  have p := w.bits
  unfold phs at p ⊢
  rw [List.range_succ,List.map_append,List.map_append,p]
  simp [e]

/-- Each member separately has arbitrarily late copies, at its own precision, that change both
exterior letters, and all late copies do so. -/
theorem outer (h : Mq q a b) (ha : 5 ≤ a) : ∃ M, ∀ y ≥ M, At q a b y →
    k (y-1) ≠ k (a-1) ∧ k (y+(b-a)) ≠ k b := by
  have le := h.le
  have l : ¬ Far q (a-1) b := fun f => by
    have := (h.max (a-1) b (by omega) (by omega) le_rfl f).1
    omega
  have g : ¬ Far q a (b+1) := fun f => by
    have := (h.max a (b+1) h.four le_rfl (by omega) f).2
    omega
  unfold Far at l g
  push Not at l g
  obtain ⟨M,hM⟩ := l
  obtain ⟨M',hM'⟩ := g
  refine ⟨M+M'+1,fun y hy w => ⟨fun e => ?_,fun e => ?_⟩⟩
  · exact hM (y-1) (by omega) (w.left (by omega) (by omega) le e)
  · exact hM' y (by omega) (w.right le e)

theorem outer_late (h : Mq q a b) (ha : 5 ≤ a) (N : ℕ) : ∃ y ≥ N, At q a b y ∧
    k (y-1) ≠ k (a-1) ∧ k (y+(b-a)) ≠ k b := by
  obtain ⟨M,hM⟩ := outer h ha
  obtain ⟨y,hy,w⟩ := h.far (M+N)
  exact ⟨y,by omega,w,hM y (by omega) w⟩

/-- If the pairs of condition 2 are absent from all high pads of even one cut, then some cut from
3 on has strong supply. -/
theorem supplied_of_absent (hz : 4 ≤ z) (h : ¬ Exchanged z) : ∃ x ≥ 3, Strong x x := by
  by_contra! w
  exact h (exchanged_of_noCut w hz)

/-- The same for the pairs of condition 3 at one precision. -/
theorem supplied_of_unmarked (hz : 4 ≤ z) (h : ¬ Marked q z) : ∃ x ≥ 3, Strong x x := by
  by_contra! w
  exact h (marked_of_noCut w q hz)

/-- The strong row bound of signed-gaps excludes condition 1. -/
theorem not_noCut_of_rows {B : ℕ} (h : Pairs.Rows Strong B) : ¬ NoCut := by
  intro A
  have grow (i : ℕ) : i+2 ≤ Kol.u i := by
    induction i with
    | zero => decide
    | succ i ih =>
      have := PR.P_gt (show 2 ≤ Kol.u i by omega)
      rw [Kol.u_succ]; omega
  have len (n : ℕ) : ∃ i ≥ 1, Kol.u i+n ≤ Kol.u (i+1) := by
    have g := grow (3*n+1)
    refine ⟨3*n+1,by omega,?_⟩
    have t (m : ℕ) : 3*m+m ≤ P (3*m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have := SQ.P_add3 (3*m)
        rw [show 3*(m+1) = 3*m+3 by omega]; omega
    have := t n
    have := SQ.P_add_ge (show 3*n ≤ Kol.u (3*n+1) by omega)
    have e : Kol.u (3*n+1+1) = P (Kol.u (3*n+1)) := Function.iterate_succ_apply' _ _ _
    omega
  obtain ⟨i,hi,g⟩ := len (B+1)
  have u3 := grow i
  let F : Finset (ℕ × ℕ) := (Finset.range (B+1)).image fun e => (Kol.u i+e,Kol.u i+e+1)
  have card : F.card = B+1 := by
    unfold F
    rw [Finset.card_image_of_injective _ (fun e e' h => by
      have := congrArg Prod.fst h
      simp only at this
      omega),Finset.card_range]
  have mem (p : ℕ × ℕ) (hp : p ∈ F) : ∃ e < B+1, p = (Kol.u i+e,Kol.u i+e+1) := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨e,Finset.mem_range.mp he,rfl⟩
  have := h i F ⟨fun p hp => by obtain ⟨e,_,rfl⟩ := mem p hp; exact Nat.lt_succ_self _,
    fun p hp => by obtain ⟨e,_,rfl⟩ := mem p hp; exact Nat.le_add_right _ _,
    fun p hp => by obtain ⟨e,_,rfl⟩ := mem p hp; simp only; omega,
    fun p hp s => by
      obtain ⟨e,_,rfl⟩ := mem p hp
      exact A (Kol.u i+e) (by omega) (s.sub le_rfl le_rfl (Nat.le_succ _)),
    fun p hp p' hp' ne => by
      obtain ⟨e,_,rfl⟩ := mem p hp
      obtain ⟨e',_,rfl⟩ := mem p' hp'
      have : e ≠ e' := fun h => ne (by rw [h])
      simp only
      omega⟩
  omega

/-! ## What is missing at the overlap -/

/-- The overlaps grow: beyond a threshold they have at least n letters. -/
theorem overlap_grows (A : NoCut) (q n : ℕ) :
    ∃ S, ∀ a b c d, S ≤ a → Nb q a b c d → c+n ≤ b := by
  obtain ⟨S,hS⟩ := wide q (n+1)
  refine ⟨S,fun a b c d ha h => ?_⟩
  have a4 := h.first.four
  have := h.lt
  obtain ⟨x,y,hx,hy,m⟩ := cover A (by omega) (Nat.le_add_right _ _) (hS (c-1) (by omega))
  have xa : x ≤ a := by
    by_contra! g
    exact h.next x y m ⟨g,by omega⟩
  have := m.mono h.first xa
  omega

/-- The word l O r: the overlap with one letter on either side occurs only finitely often, while
both words with one letter removed recur, in the original and after exchange. The last letter
changes in all late copies of l O, the first one in all late copies of O r. -/
theorem overlap (h : Nb 0 a b c d) (w : Swap a d) :
    ¬ Far 0 (c-1) (b+1) ∧ Far 0 (c-1) b ∧ Far 0 c (b+1) ∧ Swap (c-1) (b+1) ∧
    (∀ N, ∃ y ≥ N, At 0 (c-1) b y ∧ k (y+(b-(c-1))) = !k b) ∧
    (∀ N, ∃ y ≥ N, At 0 c (b+1) (y+1) ∧ k y = !k (c-1)) := by
  have a4 := h.first.four
  have ac := h.lt
  have cb := h.meet
  have bd' := h.right
  have cl : ¬ Far 0 (c-1) (b+1) := by
    intro f
    classical
    by_cases bdd : ∃ B, ∀ y, Far 0 (c-1) y → y ≤ B
    · -- a cover beginning at the least start
      have ex : ∃ x, 4 ≤ x ∧ Far 0 x (b+1) := ⟨c-1,by omega,f⟩
      let x := Nat.find ex
      have x4 : 4 ≤ x := (Nat.find_spec ex).1
      have xf : Far 0 x (b+1) := (Nat.find_spec ex).2
      have xc : x ≤ c-1 := Nat.find_min' ex ⟨by omega,f⟩
      have ax : a < x := by
        by_contra! g
        have := (h.first.max x (b+1) x4 g (by omega) xf).2
        omega
      obtain ⟨B,hB⟩ := bdd
      let y := Nat.findGreatest (Far 0 x) B
      have bB := hB (b+1) f
      have yf : Far 0 x y := Nat.findGreatest_spec bB xf
      have bY : b+1 ≤ y := Nat.le_findGreatest bB xf
      refine h.next x y ⟨x4,by omega,yf,fun x' y' h4 l r f' => ?_⟩ ⟨ax,by omega⟩
      have e : x' = x := le_antisymm l
        (Nat.find_min' ex ⟨h4,f'.sub le_rfl (by omega) (by omega)⟩)
      rw [e] at f'
      exact ⟨e,le_antisymm (Nat.le_findGreatest
        (hB y' (f'.sub xc (by omega) le_rfl)) f') r⟩
    · push Not at bdd
      obtain ⟨y,g,l⟩ := bdd (d+1)
      have := (h.last.max (c-1) y (by omega) (by omega) (by omega) g).1
      omega
  have lo : Far 0 (c-1) b := h.first.far.sub (by omega) (by omega) le_rfl
  have ro : Far 0 c (b+1) := h.last.far.sub le_rfl (by omega) bd'
  refine ⟨cl,lo,ro,w.sub (by omega) (by omega) bd',fun N => ?_,fun N => ?_⟩
  · unfold Far at cl
    push Not at cl
    obtain ⟨M,hM⟩ := cl
    obtain ⟨y,hy,g⟩ := lo (M+N)
    refine ⟨y,by omega,g,?_⟩
    have : k (y+(b-(c-1))) ≠ k b := fun e => hM y (by omega) (g.right (by omega) e)
    revert this; cases k b <;> simp
  · unfold Far at cl
    push Not at cl
    obtain ⟨M,hM⟩ := cl
    obtain ⟨y,hy,g⟩ := ro (M+N+1)
    refine ⟨y-1,by omega,by rwa [Nat.sub_add_cancel (by omega)],?_⟩
    have : k (y-1) ≠ k (c-1) := fun e =>
      hM (y-1) (by omega) (g.left (by omega) (by omega) (by omega) e)
    revert this; cases k (c-1) <;> simp

/-- All proper factors of l O r recur, and so do their exchanges. -/
theorem proper (h : Nb 0 a b c d) (w : Swap a d) (lo : c-1 ≤ x) (xy : x ≤ y) (hi : y ≤ b+1)
    (ne : ¬ (x = c-1 ∧ y = b+1)) : Far 0 x y ∧ Swap x y := by
  obtain ⟨_,l,r,s,_⟩ := overlap h w
  refine ⟨?_,s.sub lo xy hi⟩
  by_cases e : x = c-1
  · exact l.sub lo xy (by omega)
  · exact r.sub (by omega) xy hi

/-- Under condition 1 the pads of every cut from 4 on contain such words of every length. -/
theorem long_missing (A : NoCut) (hz : 4 ≤ z) (n N : ℕ) : ∃ h ≥ N, ∃ x y, x+n ≤ y ∧
    left^[h] z ≤ x ∧ y ≤ right^[h] z ∧ ¬ Far 0 x y ∧ Swap x y ∧
    ∀ x' y', x ≤ x' → x' ≤ y' → y' ≤ y → ¬ (x' = x ∧ y' = y) → Far 0 x' y' ∧ Swap x' y' := by
  obtain ⟨S,hS⟩ := overlap_grows A 0 n
  obtain ⟨h,hh,a,b,c,d,nb,lo,hi,w⟩ := exchanged_of_noCut A hz (N+S)
  have := grows (show 3 ≤ z by omega) h
  have := hS a b c d (by omega) nb
  have := nb.lt
  have := nb.right
  obtain ⟨f,_,_,s,_⟩ := overlap nb w
  exact ⟨h,by omega,c-1,b+1,by omega,by omega,by omega,f,s,
    fun x' y' l o r ne => proper nb w l o r ne⟩

#print axioms main
#print axioms outer_late
#print axioms not_noCut_of_rows
#print axioms long_missing
end Kol.Joined
