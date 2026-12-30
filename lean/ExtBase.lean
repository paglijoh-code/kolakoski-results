import HistBranch

/-! extension-tables: two-sided extension tables and how they pass to the parent word. -/
namespace Kol.Ext
open List Function Kol.Hist
variable {x y i j v m n r s t a b N c : ℕ} {S : Set ℕ} {e f : Bool}

/-- The words of length n at the cuts x and y agree. -/
def Ag (n x y : ℕ) : Prop := ∀ i < n, k (y+i) = k (x+i)

lemma Ag.symm (h : Ag n x y) : Ag n y x := fun i hi => (h i hi).symm
lemma Ag.trans (h : Ag n x y) (h' : Ag n y v) : Ag n x v := fun i hi => (h' i hi).trans (h i hi)
lemma Ag.mono (h : Ag n x y) (l : m ≤ n) : Ag m x y := fun i hi => h i (by omega)
lemma Ag.refl (n x : ℕ) : Ag n x x := fun _ _ => rfl

lemma add_bodd (h : a.bodd = b.bodd) (t : ℕ) : (a+t).bodd = (b+t).bodd := by
  rw [Nat.bodd_add,Nat.bodd_add,h]

/-- Equal words with equal parity expand to equal lengths. -/
lemma walk (h : Ag m a b) : ∀ t ≤ m, P (b+t)+P a = P (a+t)+P b := by
  intro t
  induction t with
  | zero => intro _; exact Nat.add_comm _ _
  | succ t ih =>
    intro ht
    have := ih (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc,P_succ,P_succ,h t (by omega)]
    omega

lemma expand (hb : b.bodd = a.bodd) (h : Ag m a b) (hs : s ≤ P (a+m)-P a) :
    k (P b+s) = k (P a+s) := by
  have mo := P_mono (Nat.le_add_right a m)
  have wm := walk h m le_rfl
  rcases Nat.lt_or_ge s (P (a+m)-P a) with l|l
  · obtain ⟨c,l1,l2⟩ := exists_run (P a+s)
    have ac : a ≤ c := by
      by_contra! q
      have := P_mono (show c+1 ≤ a from q)
      omega
    have cm : c < a+m := by
      by_contra! q
      have := P_mono q
      omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ac
    have w := walk h t (by omega)
    have w' := walk h (t+1) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at w'
    rw [k_run l1 l2,k_run (c := b+t) (by omega) (by omega),add_bodd hb]
  · rw [show P b+s = P (b+m) by omega,show P a+s = P (a+m) by omega,k_P,k_P,add_bodd hb]

/-- The start of the pad of a cut. -/
def lam (x : ℕ) : ℕ := P x-1
/-- The length of the pad of the word of length n at x. -/
def W (x n : ℕ) : ℕ := P (x+n)-P x+2

lemma P_two' : P 2 = 3 := by decide +kernel
lemma P_ge (h : 2 ≤ x) : 3 ≤ P x := by have := P_mono h; rw [P_two'] at this; exact this
lemma lam_ge (h : 2 ≤ x) : 2 ≤ lam x := by unfold lam; have := P_ge h; omega
lemma lam_inj (h : 2 ≤ x) (h' : 2 ≤ y) (e : lam x = lam y) : x = y := by
  have := P_ge h
  have := P_ge h'
  unfold lam at e
  exact RO.P_inj (by omega)

lemma k_lam (h : 2 ≤ x) : k (lam x) = !x.bodd := by
  have a := Restart.before (c := x) (by omega)
  rw [k_P] at a
  change k (P x-1) = _
  revert a
  cases k (P x-1) <;> cases x.bodd <;> decide

/-- The letter before the pad. -/
lemma row (h : 2 ≤ x) : k (lam x-1) = (x.bodd ^^ k (x-1)) := by
  obtain ⟨d,rfl⟩ : ∃ d, x = d+1 := ⟨x-1,by omega⟩
  have g := P_ge h
  change k (P (d+1)-1-1) = _
  rw [Nat.add_sub_cancel]
  cases q : k d
  · rw [Restart.P_one q] at g ⊢
    have := k_lam (x := d) (by
      by_contra! l
      have := P_mono (show d ≤ 1 by omega)
      have : P 1 = 1 := by decide +kernel
      omega)
    rw [Nat.add_sub_cancel]
    change k (P d-1) = _ at this
    rw [this,Nat.bodd_succ]; cases d.bodd <;> rfl
  · rw [Restart.P_two q,show P d+2-1-1 = P d by omega,k_P,Nat.bodd_succ]
    cases d.bodd <;> rfl

lemma lam_end (h : 2 ≤ x) (g : Ag n i x) : lam x+W i n = P (x+n)+1 := by
  have := P_ge h
  have := walk g n le_rfl
  have := P_mono (Nat.le_add_right i n)
  unfold lam W
  omega

/-- The letter after the pad. -/
lemma col (h : 2 ≤ x) (g : Ag n i x) :
    k (lam x+W i n) = ((x+n).bodd ^^ !k (x+n)) := by
  rw [lam_end h g,Restart.second]

lemma to_ag (hi : 2 ≤ i) (hy : 2 ≤ y) (hb : y.bodd = i.bodd) (h : Ag n i y) :
    Ag (W i n) (lam i) (lam y) := by
  have := P_ge hi
  have := P_ge hy
  intro s hs
  cases s with
  | zero => rw [Nat.add_zero,Nat.add_zero,k_lam hi,k_lam hy,hb]
  | succ s =>
    unfold W at hs
    rw [show lam y+(s+1) = P y+s by unfold lam; omega,show lam i+(s+1) = P i+s by unfold lam; omega]
    exact expand hb h (by omega)

/-- Every copy of a pad is the pad of a copy. -/
lemma of_ag (hi : 2 ≤ i) (hy : 1 ≤ y) (h : Ag (W i n) (lam i) y) :
    ∃ v, 2 ≤ v ∧ lam v = y ∧ v.bodd = i.bodd ∧ Ag n i v := by
  have pi := P_ge hi
  have li : lam i+1 = P i := by unfold lam; omega
  have h0 := h 0 (by unfold W; omega)
  have h1 := h 1 (by unfold W; omega)
  rw [Nat.add_zero,Nat.add_zero] at h0
  rw [li] at h1
  obtain ⟨v,hv⟩ := Restart.start (x := y+1) (by omega) (by
    rw [Nat.add_sub_cancel,h0,h1]
    exact Restart.before (by omega))
  have v2 : 2 ≤ v := by
    by_contra! l
    have := P_mono (show v ≤ 1 by omega)
    have : P 1 = 1 := by decide +kernel
    omega
  have hb : v.bodd = i.bodd := by rw [← k_P v,← k_P i,hv,h1]
  have all : ∀ t ≤ n, Ag t i v := by
    intro t
    induction t with
    | zero => exact fun _ s hs => absurd hs (Nat.not_lt_zero s)
    | succ t ih =>
      intro ht
      have g := ih (by omega)
      intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with l|rfl
      · exact g s l
      · have w := walk g s le_rfl
        have m1 : P (i+s) < P (i+s+1) := P_lt_succ _
        have m2 := P_mono (show i+s+1 ≤ i+n by omega)
        have m3 := P_mono (Nat.le_add_right i s)
        have q := h (P (i+s)+2-P i) (by unfold W; omega)
        rw [show y+(P (i+s)+2-P i) = P (v+s)+1 by omega,
          show lam i+(P (i+s)+2-P i) = P (i+s)+1 by unfold lam; omega,
          Restart.second,Restart.second,add_bodd hb] at q
        revert q
        cases (i+s).bodd <;> cases k (v+s) <;> cases k (i+s) <;> decide
  exact ⟨v,v2,by unfold lam; omega,hb,all n le_rfl⟩

lemma lam_succ (h : 2 ≤ x) : lam x+1 = P x := by have := P_ge h; unfold lam; omega

lemma mark_phs (hx : 2 ≤ x) (hy : 2 ≤ y) (hb : y.bodd = x.bodd) :
    phs s (lam y) = phs s (lam x) ↔ phs (s+1) y = phs (s+1) x := by
  rw [← Dek.phs_step_iff (show k (lam y) = k (lam x) by rw [k_lam hx,k_lam hy,hb]),
    lam_succ hx,lam_succ hy,phs_succ,phs_succ,hb]
  exact ⟨fun h => by rw [h],fun h => (List.cons.inj h).2⟩

lemma mark_col (hx : 2 ≤ x) (hy : 2 ≤ y) (hb : y.bodd = x.bodd) :
    Col (lam y) = Col (lam x) ↔ Col y = Col x := by
  rw [← cross (show k (lam y) = k (lam x) by rw [k_lam hx,k_lam hy,hb]),lam_succ hx,lam_succ hy]
  exact ⟨fun h => (col_bs (b := y.bodd)).2 ⟨rfl,h⟩ |>.trans
    ((col_bs (b := y.bodd)).2 ⟨hb.symm,rfl⟩).symm,col_P⟩

lemma phs_bodd (h : phs (s+1) y = phs (s+1) x) : y.bodd = x.bodd := by
  rw [phs_succ,phs_succ] at h; exact (List.cons.inj h).1

/-! ### Tables -/

/-- One cell of the table of a set of starts: preceding letter e, following letter f. -/
def cell (S : Set ℕ) (n : ℕ) (e f : Bool) : Set ℕ := {y | y ∈ S ∧ k (y-1) = e ∧ k (y+n) = f}

/-- The forbidden pattern: finite total, both rows used, and in one row the two counts are one
and a positive even number. -/
def Bad (S : Set ℕ) (n : ℕ) : Prop := S.Finite ∧ (∀ e, ∃ y ∈ S, k (y-1) = e) ∧
  ∃ e f, (cell S n e f).ncard = 1 ∧ 0 < (cell S n e (!f)).ncard ∧ Even (cell S n e (!f)).ncard

lemma xor_flip {c u e : Bool} : (c ^^ u) = e ↔ u = (c ^^ e) := by
  cases c <;> cases u <;> cases e <;> decide

lemma cell_image {φ : ℕ → ℕ} {c d : Bool} (hr : ∀ y ∈ S, k (φ y-1) = (c ^^ k (y-1)))
    (hc : ∀ y ∈ S, k (φ y+n) = (d ^^ k (y+m))) (e f : Bool) :
    cell (φ '' S) n e f = φ '' cell S m (c ^^ e) (d ^^ f) := by
  ext y
  constructor
  · rintro ⟨⟨v,hv,rfl⟩,h1,h2⟩
    rw [hr v hv] at h1
    rw [hc v hv] at h2
    exact ⟨v,⟨hv,xor_flip.1 h1,xor_flip.1 h2⟩,rfl⟩
  · rintro ⟨v,⟨hv,h1,h2⟩,rfl⟩
    exact ⟨⟨v,hv,rfl⟩,by rw [hr v hv]; exact xor_flip.2 h1,by rw [hc v hv]; exact xor_flip.2 h2⟩

/-- The pattern does not change under a bijection that permutes rows and columns. -/
lemma bad_image {φ : ℕ → ℕ} {c d : Bool} (inj : Set.InjOn φ S)
    (hr : ∀ y ∈ S, k (φ y-1) = (c ^^ k (y-1)))
    (hc : ∀ y ∈ S, k (φ y+n) = (d ^^ k (y+m))) : Bad (φ '' S) n ↔ Bad S m := by
  have card (e f : Bool) : (cell (φ '' S) n e f).ncard = (cell S m (c ^^ e) (d ^^ f)).ncard := by
    rw [cell_image hr hc]
    have sub : cell S m (c ^^ e) (d ^^ f) ⊆ S := fun _ h => h.1
    exact (inj.mono sub).ncard_image
  have cc (u w : Bool) : (u ^^ (u ^^ w)) = w := by cases u <;> cases w <;> rfl
  have nn (u w : Bool) : (u ^^ !w) = !(u ^^ w) := by cases u <;> cases w <;> rfl
  unfold Bad
  rw [Set.finite_image_iff inj]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h e
      obtain ⟨_,⟨v,hv,rfl⟩,q⟩ := h (c ^^ e)
      rw [hr v hv] at q
      exact ⟨v,hv,by rw [xor_flip.1 q,cc]⟩
    · intro h e
      obtain ⟨v,hv,q⟩ := h (c ^^ e)
      exact ⟨_,⟨v,hv,rfl⟩,by rw [hr v hv,q,cc]⟩
  · constructor
    · rintro ⟨e,f,h⟩
      refine ⟨c ^^ e,d ^^ f,?_⟩
      rwa [card,card,nn] at h
    · rintro ⟨e,f,h⟩
      refine ⟨c ^^ e,d ^^ f,?_⟩
      rwa [card,card,nn,cc,cc]

/-- A forbidden table has at least four entries. -/
lemma Bad.four (h : Bad S n) : 4 ≤ S.ncard := by
  obtain ⟨fin,rows,e,f,h1,h2,h3⟩ := h
  obtain ⟨z,hz,hr⟩ := rows (!e)
  have fc (e f : Bool) : (cell S n e f).Finite := fin.subset fun _ q => q.1
  have d1 : Disjoint (cell S n e f) (cell S n e (!f)) := Set.disjoint_left.2 fun y p q => by
    have := p.2.2.symm.trans q.2.2
    revert this; cases f <;> decide
  have d2 : Disjoint (cell S n e f ∪ cell S n e (!f)) {z} := Set.disjoint_right.2 fun y p q => by
    obtain rfl : y = z := p
    have : k (y-1) = e := q.elim (fun q => q.2.1) fun q => q.2.1
    rw [hr] at this
    revert this; cases e <;> decide
  have u := Set.ncard_union_eq d2 ((fc _ _).union (fc _ _)) (Set.finite_singleton z)
  rw [Set.ncard_union_eq d1 (fc _ _) (fc _ _),Set.ncard_singleton] at u
  have le := Set.ncard_le_ncard (s := cell S n e f ∪ cell S n e (!f) ∪ {z}) (t := S) (by
    rintro y ((p|p)|p)
    · exact p.1
    · exact p.1
    · obtain rfl : y = z := p
      exact hz) fin
  obtain ⟨w,hw⟩ := h3
  omega

end Kol.Ext
#print axioms Kol.Ext.bad_image
#print axioms Kol.Ext.of_ag
