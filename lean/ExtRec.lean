import ExtMain
import TailSmooth

/-! extension-tables: ordinary tables of padded words, and what recurrence of K₃K₄… supplies. -/
namespace Kol.Ext
open List Function Kol.Hist
variable {x y i j v m n r s t a b M N c : ℕ} {S : Set ℕ} {e f : Bool}

/-- The copies from cut b on of the word of length n at x that match s bits of the mark. -/
def Cp (s b x n : ℕ) : Set ℕ := {y | b ≤ y ∧ phs s y = phs s x ∧ Ag n x y}
/-- The copies of the word of length n at x that have a letter before them. -/
def Ord (x n : ℕ) : Set ℕ := {y | 1 ≤ y ∧ Ag n x y}
/-- The length of the r-fold pad of the word of length n at x. -/
def wid : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | r+1, x, n => W (lam^[r] x) (wid r x n)

lemma iter_ge (h : 2 ≤ x) (r : ℕ) : 2 ≤ lam^[r] x := by
  induction r with
  | zero => exact h
  | succ r ih => rw [iterate_succ_apply']; exact lam_ge ih

/-- The r-fold pad ends at the r-fold image of the end under v ↦ P(v)+1. -/
lemma pad_end (h : 2 ≤ x) (r : ℕ) : lam^[r] x+wid r x n = (fun v => P v+1)^[r] (x+n) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iterate_succ_apply',iterate_succ_apply',← ih]
    exact lam_end (iter_ge h r) (Ag.refl _ _)

lemma iter_inj (r : ℕ) : Set.InjOn lam^[r] {y | 2 ≤ y} := by
  induction r with
  | zero => exact fun _ _ _ _ h => h
  | succ r ih =>
    intro a ha b hb h
    rw [iterate_succ_apply',iterate_succ_apply'] at h
    exact ih ha hb (lam_inj (iter_ge ha r) (iter_ge hb r) h)

/-- One pad trades one bit of the mark. -/
lemma step (hx : 2 ≤ x) (hb : 1 ≤ b) (hb' : b ≤ 2) :
    Cp s b (lam x) (W x n) = lam '' Cp (s+1) 2 x n := by
  ext y
  constructor
  · rintro ⟨h1,h2,h3⟩
    obtain ⟨v,v2,rfl,p,g⟩ := of_ag hx (by omega) h3
    exact ⟨v,⟨v2,(mark_phs hx v2 p).1 h2,g⟩,rfl⟩
  · rintro ⟨v,⟨v2,h2,g⟩,rfl⟩
    exact ⟨hb'.trans (lam_ge v2),(mark_phs hx v2 (phs_bodd h2)).2 h2,to_ag hx v2 (phs_bodd h2) g⟩

lemma deep (hx : 2 ≤ x) (r : ℕ) : ∀ s,
    Cp s 2 (lam^[r] x) (wid r x n) = lam^[r] '' Cp (s+r) 2 x n ∧
    ∃ c d, ∀ y ∈ Cp (s+r) 2 x n, k (lam^[r] y-1) = (c ^^ k (y-1)) ∧
      k (lam^[r] y+wid r x n) = (d ^^ k (y+n)) := by
  induction r with
  | zero =>
    intro s
    refine ⟨(Set.image_id _).symm,false,false,fun y _ => ⟨?_,?_⟩⟩
    · rw [Bool.false_xor]; rfl
    · rw [Bool.false_xor]; rfl
  | succ r ih =>
    intro s
    obtain ⟨e,c,d,h⟩ := ih (s+1)
    rw [show s+1+r = s+(r+1) by omega] at e h
    have X := iter_ge hx r
    refine ⟨?_,(lam^[r] x).bodd ^^ c,!((lam^[r] x+wid r x n).bodd ^^ d),fun y hy => ?_⟩
    · rw [iterate_succ_apply',iterate_succ']
      change Cp s 2 (lam (lam^[r] x)) (W (lam^[r] x) (wid r x n)) = _
      rw [step X (by omega) le_rfl,e,Set.image_comp]
    · have mem : lam^[r] y ∈ Cp (s+1) 2 (lam^[r] x) (wid r x n) := by rw [e]; exact ⟨y,hy,rfl⟩
      have p := phs_bodd mem.2.1
      obtain ⟨h1,h2⟩ := h y hy
      rw [iterate_succ_apply']
      refine ⟨by rw [row mem.1,h1,p,Bool.xor_assoc],?_⟩
      change k (lam (lam^[r] y)+W (lam^[r] x) (wid r x n)) = _
      rw [col mem.1 mem.2.2,h2,add_bodd p]
      cases (lam^[r] x+wid r x n).bodd <;> cases d <;> cases k (y+n) <;> rfl

lemma ord_deep (hx : 2 ≤ x) (hr : 1 ≤ r) :
    Ord (lam^[r] x) (wid r x n) = lam^[r] '' Cp r 2 x n := by
  obtain ⟨q,rfl⟩ : ∃ q, r = q+1 := ⟨r-1,by omega⟩
  have X := iter_ge hx q
  have a := (deep (n := n) hx (q+1) 0).1
  rw [Nat.zero_add] at a
  rw [← a,iterate_succ_apply']
  change _ = Cp 0 2 (lam (lam^[q] x)) (W (lam^[q] x) (wid q x n))
  rw [step X (by omega) le_rfl,← step (b := 1) X le_rfl (by omega)]
  exact Set.ext fun y => ⟨fun h => ⟨h.1,rfl,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

/-- The count at depth r: the ordinary table of the r-fold pad is the table of the copies of the
root word that match r bits, with rows and columns permuted. The copies correspond by the r-fold
pad of their starts. -/
theorem depth_table (hx : 2 ≤ x) (hr : 1 ≤ r) (n : ℕ) : ∃ c d, ∀ e f,
    cell (Ord (lam^[r] x) (wid r x n)) (wid r x n) e f =
      lam^[r] '' cell (Cp r 2 x n) n (c ^^ e) (d ^^ f) ∧
    (cell (Ord (lam^[r] x) (wid r x n)) (wid r x n) e f).ncard =
      (cell (Cp r 2 x n) n (c ^^ e) (d ^^ f)).ncard := by
  obtain ⟨_,c,d,h⟩ := deep (n := n) hx r 0
  rw [Nat.zero_add] at h
  refine ⟨c,d,fun e f => ?_⟩
  have q := cell_image (fun y hy => (h y hy).1) (fun y hy => (h y hy).2) e f
  rw [ord_deep hx hr,q]
  have sub : cell (Cp r 2 x n) n (c ^^ e) (d ^^ f) ⊆ {y | 2 ≤ y} := fun _ h => h.1.1
  exact ⟨rfl,((iter_inj r).mono sub).ncard_image⟩

lemma depth_bad (hx : 2 ≤ x) (hr : 1 ≤ r) :
    Bad (Ord (lam^[r] x) (wid r x n)) (wid r x n) ↔ Bad (Cp r 2 x n) n := by
  obtain ⟨_,c,d,h⟩ := deep (n := n) hx r 0
  rw [Nat.zero_add] at h
  rw [ord_deep hx hr]
  have sub : Cp r 2 x n ⊆ {y | 2 ≤ y} := fun _ h => h.1
  exact bad_image ((iter_inj r).mono sub) (fun y hy => (h y hy).1) fun y hy => (h y hy).2

/-! ### Recurrence of K₃K₄… -/

lemma seg_ag (h : seg a (a+n) = seg x (x+n)) : Ag n x a := by
  rw [SQ.seg_eq_map,SQ.seg_eq_map,List.map_inj_left] at h
  exact fun i hi => h i (List.mem_range.2 hi)

lemma rec_ag (h : Seeds.TailRec) (hx : 2 ≤ x) (n B : ℕ) : ∃ y ≥ B, Ag n x y := by
  obtain ⟨u,v,hu,uv,e⟩ := h x (x+n) hx (by omega) B
  have l := congrArg List.length e
  rw [length_seg,length_seg] at l
  obtain rfl : v = u+n := by omega
  exact ⟨u,hu,seg_ag e⟩

lemma iter_mono (r : ℕ) : Monotone lam^[r] :=
  Monotone.iterate (fun _ _ h => Nat.sub_le_sub_right (P_mono h) 1) r

/-- Recurrence gives arbitrarily late copies of every root word at every finite precision. -/
theorem rec_copies (h : Seeds.TailRec) (hx : 2 ≤ x) (n r B : ℕ) :
    ∃ y ≥ B, phs r y = phs r x ∧ Ag n x y := by
  obtain ⟨y,hy,g⟩ := rec_ag h (iter_ge hx (r+1)) (wid (r+1) x n) (lam^[r+1] B+1)
  have mem : y ∈ Ord (lam^[r+1] x) (wid (r+1) x n) := ⟨by omega,g⟩
  rw [ord_deep hx (by omega)] at mem
  obtain ⟨v,hv,rfl⟩ := mem
  refine ⟨v,?_,phs_cut (Nat.le_succ r) hv.2.1,hv.2.2⟩
  by_contra! l
  have := iter_mono (r+1) l.le
  omega

/-- Recurrence gives the first hypothesis of the test, and its conclusion at every cut. -/
theorem rec_supplies (h : Seeds.TailRec) (hx : 2 ≤ x) :
    Late x ∧ ∀ r, ∃ y, y ≠ x ∧ phs r y = phs r x := by
  refine ⟨fun r B => ?_,fun r => ?_⟩
  · obtain ⟨y,a,b,_⟩ := rec_copies h hx 0 r B
    exact ⟨y,a,b⟩
  · obtain ⟨y,a,b,_⟩ := rec_copies h hx 0 r (x+1)
    exact ⟨y,by omega,b⟩

/-- Recurrence makes every ordinary table of a word from cut 2 on infinite. -/
theorem rec_ord (h : Seeds.TailRec) (hx : 2 ≤ x) (n : ℕ) : (Ord x n).Infinite ∧ ¬ Bad (Ord x n) n := by
  have inf : (Ord x n).Infinite := Set.infinite_of_not_bddAbove fun ⟨B,hB⟩ => by
    obtain ⟨y,hy,g⟩ := rec_ag h hx n (B+1)
    have := hB (show y ∈ Ord x n from ⟨by omega,g⟩)
    omega
  exact ⟨inf,fun b => inf b.1⟩

/-! ### An exact return at cut 2 -/

lemma along (h : Ag n a b) (e : Col b = Col a) : ∀ t ≤ n, Col (b+t) = Col (a+t) := by
  intro t
  induction t with
  | zero => exact fun _ => e
  | succ t ih => exact fun ht => (cross (h t (by omega))).2 (ih (by omega))

lemma exact_iff : TailTwo.ExactTwo ↔ ∃ M, 2 < M ∧ Col M = Col 2 :=
  exists_congr fun _ => and_congr_right fun _ => col_iff.symm

/-- A full match of cut 2 gives arbitrarily late copies, with full marks, of every marked word. -/
theorem exact_copies (hM : 2 < M) (h : Col M = Col 2) (hx : 2 ≤ x) (n B : ℕ) :
    ∃ y ≥ B, Col y = Col x ∧ Ag n x y := by
  have fx (r : ℕ) : lam^[r] 2 = 2 := by
    induction r with
    | zero => rfl
    | succ r ih => rw [iterate_succ_apply',ih]; decide +kernel
  have all (r : ℕ) : Col (lam^[r] M) = Col 2 ∧ Ag (wid r 2 0) 2 (lam^[r] M) ∧ r ≤ wid r 2 0 := by
    induction r with
    | zero => exact ⟨h,fun i hi => absurd hi (Nat.not_lt_zero i),le_rfl⟩
    | succ r ih =>
      obtain ⟨h1,h2,h3⟩ := ih
      have m2 := iter_ge (show 2 ≤ M by omega) r
      have l2 : lam 2 = 2 := fx 1
      have hb : (lam^[r] M).bodd = Nat.bodd 2 := congrFun h1 0
      have c := (mark_col le_rfl m2 hb).2 h1
      have g := to_ag le_rfl m2 hb h2
      have := RO.sub_le_P_sub 2 (wid r 2 0)
      rw [l2] at c g
      rw [iterate_succ_apply']
      unfold wid
      rw [fx]
      exact ⟨c,g,by unfold W; omega⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨h1,h2,h3⟩ := all (t+n+B)
  have far : M+(t+n+B) ≤ lam^[t+n+B] M := FirstStart.grows (by omega) _
  refine ⟨lam^[t+n+B] M+t,by omega,along h2 h1 t (by omega),fun i hi => ?_⟩
  rw [Nat.add_assoc _ t i,Nat.add_assoc 2 t i]
  exact h2 (t+i) (by omega)

lemma Bad.big (b : ℕ) (hb : b ≤ 3) (h : Bad S n) : ∃ y ∈ S, b ≤ y := by
  by_contra! q
  have := Set.ncard_le_ncard (s := S) (t := (Finset.range b : Set ℕ))
    (fun y hy => Finset.mem_coe.2 (Finset.mem_range.2 (q y hy))) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset,Finset.card_range] at this
  have := h.four
  omega

/-- A full match of cut 2 excludes every forbidden table of full marks. -/
theorem exact_excludes (h : TailTwo.ExactTwo) (x n : ℕ) : ¬ Bad (Fu x n) n := by
  intro b
  obtain ⟨M,hM,e⟩ := exact_iff.1 h
  obtain ⟨y,hy,y2⟩ := b.big 2 (by omega)
  obtain ⟨B,hB⟩ := b.1.bddAbove
  obtain ⟨v,hv,c,g⟩ := exact_copies hM e y2 n (B+1)
  have := hB (show v ∈ Fu x n by rw [← Fu.eq hy]; exact ⟨by omega,c,g⟩)
  omega

/-- If K₃K₄… is recurrent and a forbidden table exists, K contains every smooth word. -/
theorem forbidden_universal (h : Seeds.TailRec) (b : Bad (Fu x n) n) : Seeds.Universal :=
  (TailTwo.theoremD.1 h).elim id fun q => absurd b (exact_excludes q x n)

/-- Ordinary tables of iterated pads at arbitrarily large depths can replace the tables of full
marks. -/
theorem ordinary_test (hN : 3 ≤ N) (other : ∀ x ≥ N, ∀ r, ∃ y, y ≠ x ∧ phs r y = phs r x)
    (tables : ∀ x, 3 ≤ x → x ≤ P (P N) → ∀ n ≤ 1, ∀ R, ∃ r ≥ R,
      ¬ Bad (Ord (lam^[r] x) (wid r x n)) (wid r x n)) : ∃ z ≥ 3, Late z := by
  by_contra! g
  have A := allfin g
  have no (x : ℕ) (hx : 1 ≤ x) (hx' : x ≤ P (P N)) (n : ℕ) (hn : n ≤ 1) : ¬ Bad (Fu x n) n := by
    intro b
    obtain ⟨y,hy,y3⟩ := b.big 3 le_rfl
    rcases Nat.lt_or_ge x 3 with l|l
    · obtain rfl|rfl : x = 1 ∨ x = 2 := by omega
      · exact one_only A (by omega) hy.2.1
      · exact exact_excludes (exact_iff.2 ⟨y,by omega,hy.2.1⟩) 2 n b
    · obtain ⟨H,hH⟩ := isolate (g x l)
      obtain ⟨r,hr,q⟩ := tables x l hx' n hn (H+1)
      apply q
      rw [depth_bad (by omega) (by omega)]
      have e : Cp r 2 x n = Fu x n := Set.ext fun v =>
        ⟨fun h => ⟨by have := h.1; omega,hH v (phs_cut (by omega) h.2.1),h.2.2⟩,
          fun h => ⟨ge_two A (by omega) h.2.1,col_iff.1 h.2.1 r,h.2.2⟩⟩
      rwa [e]
  obtain ⟨z,hz,l⟩ := extension_test hN other fun x h1 h2 =>
    ⟨no x h1 h2 0 (by omega),no x h1 h2 1 le_rfl⟩
  exact g z hz l

/-- Recurrence of K₃K₄… gives the condition on ordinary tables. -/
theorem rec_tables (h : Seeds.TailRec) (hx : 2 ≤ x) (n r : ℕ) :
    ¬ Bad (Ord (lam^[r] x) (wid r x n)) (wid r x n) := (rec_ord h (iter_ge hx r) _).2

end Kol.Ext
#print axioms Kol.Ext.depth_table
#print axioms Kol.Ext.exact_copies
#print axioms Kol.Ext.forbidden_universal
#print axioms Kol.Ext.ordinary_test
#print axioms Kol.Ext.rec_supplies
#print axioms Kol.Ext.rec_tables
