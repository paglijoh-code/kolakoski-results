import ExtBase

/-! extension-tables: the test with tables of full marks at finitely many cuts. -/
namespace Kol.Ext
open List Function Kol.Hist
variable {x y i j v m n r s t a b N c : ℕ} {S : Set ℕ} {e f : Bool}

/-- The copies at positive cuts of the marked word of length n at x. -/
def Fu (x n : ℕ) : Set ℕ := {y | 1 ≤ y ∧ Col y = Col x ∧ Ag n x y}
/-- Every finite precision of the mark at z has arbitrarily late matches. -/
def Late (z : ℕ) : Prop := ∀ r B, ∃ y ≥ B, phs r y = phs r z

lemma Fu.eq (h : y ∈ Fu x n) : Fu y n = Fu x n := by
  ext v
  exact ⟨fun q => ⟨q.1,q.2.1.trans h.2.1,h.2.2.trans q.2.2⟩,
    fun q => ⟨q.1,q.2.1.trans h.2.1.symm,h.2.2.symm.trans q.2.2⟩⟩

lemma phs_cut (l : m ≤ n) (e : phs n y = phs n x) : phs m y = phs m x :=
  (phs_iff m).2 fun j hj => (phs_iff n).1 e j (by omega)

lemma no_three (n : ℕ) : ¬ (k n = k (n+1) ∧ k (n+1) = k (n+2)) := by
  rintro ⟨h1,h2⟩
  obtain ⟨c,l1,l2⟩ := exists_run n
  have le := P_succ_le c
  have b := Restart.before (c := c+1) (by omega)
  obtain q|q : P (c+1) = n+1 ∨ P (c+1) = n+2 := by omega
  · rw [q] at b; exact b h1
  · rw [q] at b; exact b h2

/-! ### Full marks under failure -/

lemma allfin (g : ∀ z ≥ 3, ¬ Late z) : AllFin := by
  intro z
  by_contra inf
  have inf : {x | Col x = z}.Infinite := inf
  obtain ⟨x,hx,x3⟩ := Set.Infinite.exists_gt inf 2
  refine g x x3 fun r B => ?_
  obtain ⟨y,hy,yB⟩ := Set.Infinite.exists_gt inf B
  exact ⟨y,yB.le,col_iff.1 ((show Col y = z from hy).trans (show Col x = z from hx).symm) r⟩

/-- A cut without arbitrarily late matches has a precision that isolates its full matches. -/
lemma isolate (g : ¬ Late x) : ∃ H, ∀ y, phs H y = phs H x → Col y = Col x := by
  unfold Late at g
  push Not at g
  obtain ⟨h,B,no⟩ := g
  have bound : ∀ C, ∃ H, ∀ y < C, phs H y = phs H x → Col y = Col x := by
    intro C
    induction C with
    | zero => exact ⟨0,fun y hy => absurd hy (Nat.not_lt_zero _)⟩
    | succ C ih =>
      obtain ⟨H,hH⟩ := ih
      by_cases e : Col C = Col x
      · refine ⟨H,fun y hy p => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hy with l|rfl
        · exact hH y l p
        · exact e
      · rw [col_iff] at e
        push Not at e
        obtain ⟨H',hH'⟩ := e
        refine ⟨max H H',fun y hy p => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hy with l|rfl
        · exact hH y l (phs_cut (le_max_left _ _) p)
        · exact (hH' (phs_cut (le_max_right _ _) p)).elim
  obtain ⟨H,hH⟩ := bound B
  refine ⟨max h H,fun y p => hH y ?_ (phs_cut (le_max_right _ _) p)⟩
  by_contra! l
  exact no y l (phs_cut (le_max_left _ _) p)

/-! ### Short words -/

section
variable (A : AllFin) (hN : 2 ≤ N) (two : ∀ x ≥ N, ∃ y, y ≠ x ∧ Col y = Col x)
include A

lemma ge_two (hx : 2 ≤ x) (h : Col y = Col x) : 2 ≤ y := by
  by_contra! l
  obtain rfl|rfl : y = 0 ∨ y = 1 := by omega
  · exact zero_only A (by omega) h.symm
  · exact one_only A (by omega) h.symm

omit A in
lemma col_bodd (h : Col y = Col x) : y.bodd = x.bodd := congrFun h 0

include hN two

/-- Every marked letter from P(N) on occurs twice. -/
lemma letter_twice (hx : P N ≤ x) : ∃ y, y ≠ x ∧ Col y = Col x ∧ k y = k x := by
  obtain ⟨c,l1,l2⟩ := exists_run x
  have hc : N ≤ c := by
    by_contra! q
    have := P_mono (show c+1 ≤ N from q)
    omega
  rcases Nat.lt_or_ge (P c) x with l|l
  · have q : P (c+1) = x+1 := by have := P_succ_le c; omega
    have lx : lam (c+1) = x := by unfold lam; omega
    obtain ⟨v,ne,hv⟩ := two (c+1) (by omega)
    have v2 := ge_two A (by omega) hv
    have hb := col_bodd hv
    refine ⟨lam v,fun h => ne (lam_inj v2 (by omega) (h.trans lx.symm)),?_,?_⟩
    · rw [← lx]; exact (mark_col (by omega) v2 hb).2 hv
    · rw [← lx,k_lam v2,k_lam (by omega),hb]
  · obtain rfl : x = P c := by omega
    obtain ⟨v,ne,hv⟩ := two c hc
    exact ⟨P v,fun h => ne (RO.P_inj h),col_P hv,by rw [k_P,k_P,col_bodd hv]⟩

/-- Every marked word of length three from P²(N) on occurs twice. -/
lemma three_twice (hx : P (P N) ≤ x) : ∃ y, y ≠ x ∧ Col y = Col x ∧ Ag 3 x y := by
  have hP := le_P N
  have ag1 {i v : ℕ} (h : k v = k i) : Ag 1 i v := fun s hs => by
    obtain rfl : s = 0 := by omega
    exact h
  by_cases q : k x = k (x+1)
  · obtain ⟨c,l1,l2⟩ := exists_run x
    have hc : P N ≤ c := by
      by_contra! q
      have := P_mono (show c+1 ≤ P N from q)
      omega
    have le := P_succ_le c
    have e : x = P c := by
      by_contra ne
      have := Restart.before (c := c+1) (by omega)
      rw [show P (c+1) = x+1 by omega,Nat.add_sub_cancel] at this
      exact this q
    subst e
    have kc : k c = true := by
      cases h : k c
      · rw [Restart.second,k_P,h] at q
        revert q; cases c.bodd <;> decide
      · rfl
    obtain ⟨v,ne,hv,hk⟩ := letter_twice A hN two hc
    refine ⟨P v,fun h => ne (RO.P_inj h),col_P hv,fun s hs => ?_⟩
    exact expand (col_bodd hv) (ag1 hk) (by rw [Restart.P_two kc]; omega)
  · obtain ⟨i,hi⟩ := Restart.start (x := x+1) (by omega) (by rwa [Nat.add_sub_cancel])
    have hc : P N ≤ i := by
      by_contra! q
      have := P_mono q.le
      omega
    have lx : lam i = x := by unfold lam; omega
    obtain ⟨v,ne,hv,hk⟩ := letter_twice A hN two hc
    have v2 := ge_two A (by omega) hv
    have hb := col_bodd hv
    refine ⟨lam v,fun h => ne (lam_inj v2 (by omega) (h.trans lx.symm)),?_,?_⟩
    · rw [← lx]; exact (mark_col (by omega) v2 hb).2 hv
    · rw [← lx]
      refine (to_ag (by omega) v2 hb (ag1 hk)).mono ?_
      have := P_lt_succ i
      unfold W; omega
end

/-! ### An odd row -/

/-- All copies, also at cut zero. -/
def St (x n : ℕ) : Set ℕ := {y | Col y = Col x ∧ Ag n x y}
/-- The copies followed by f. -/
def Tr (x n : ℕ) (f : Bool) : Set ℕ := {y | y ∈ St x n ∧ k (y+n) = f}

lemma st_fin (A : AllFin) (x n : ℕ) : (St x n).Finite := (A (Col x)).subset fun _ h => h.1

lemma tr_next (h : y ∈ Tr x n f) : St y (n+1) = Tr x n f := by
  ext v
  constructor
  · intro q
    refine ⟨⟨q.1.trans h.1.1,h.1.2.trans (q.2.mono (by omega))⟩,?_⟩
    rw [q.2 n (by omega)]; exact h.2
  · intro q
    refine ⟨q.1.1.trans h.1.1.symm,fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l|rfl
    · exact h.1.2.symm.trans q.1.2 i l
    · exact q.2.trans h.2.symm

lemma tr_fin (A : AllFin) (x n : ℕ) (f : Bool) : (Tr x n f).Finite :=
  (st_fin A x n).subset fun _ h => h.1

lemma st_card (A : AllFin) (x n : ℕ) (f : Bool) :
    (St x n).ncard = (Tr x n f).ncard+(Tr x n (!f)).ncard := by
  rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun y p q => by
      have := p.2.symm.trans q.2
      revert this; cases f <;> decide)
    (tr_fin A x n f) (tr_fin A x n (!f))]
  congr 1
  ext y
  constructor
  · intro h
    by_cases q : k (y+n) = f
    · exact Or.inl ⟨h,q⟩
    · exact Or.inr ⟨h,by revert q; cases k (y+n) <;> cases f <;> decide⟩
  · rintro (h|h) <;> exact h.1

lemma apart (h : a ≠ b) : ∃ n, k (a+n) ≠ k (b+n) := by
  by_contra! q
  wlog l : a < b generalizing a b
  · exact this h.symm (fun n => (q n).symm) (by omega)
  refine Restart.aperiodic (b-a) (by omega) a fun i hi => ?_
  have := q (i-a)
  rw [show a+(i-a) = i by omega,show b+(i-a) = i+(b-a) by omega] at this
  exact this.symm

lemma separate {F : Set ℕ} (hF : F.Finite) : ∃ M, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ Ag M a b := by
  classical
  choose m hm using fun (a b : ℕ) (h : a ≠ b) => apart h
  obtain ⟨B,hB⟩ := ((hF.prod hF).image fun p : ℕ × ℕ =>
    if h : p.1 ≠ p.2 then m p.1 p.2 h else 0).bddAbove
  refine ⟨B+1,fun a ha b hb ne q => hm a b ne ?_⟩
  have := hB ⟨(a,b),⟨ha,hb⟩,rfl⟩
  dsimp only at this
  rw [dite_eq_left ne] at this
  exact (q _ (by omega)).symm

/-- A marked edge of odd weight all of whose traversals are late. -/
lemma odd_edge (A : AllFin) (L : ℕ) :
    ∃ x, ¬ 2 ∣ (St x 1).ncard ∧ ∀ y ∈ St x 1, L ≤ y := by
  obtain ⟨L',hL,far⟩ := escape A L
  obtain ⟨x,hx,act⟩ := active_far A (le_refl 2) (L'+1)
  have e : St x 1 = {y | Col y = Col x ∧ k y = k x} := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2 0 (by omega)⟩,fun h => ⟨h.1,fun s hs => by
      obtain rfl : s = 0 := by omega
      exact h.2⟩⟩
  refine ⟨x,by rw [e]; exact act,fun y hy => ?_⟩
  by_contra! l
  exact far x (by omega) y l.le hy.1.symm

/-- A marked word of greatest length with odd weight at least three. -/
lemma odd_row (A : AllFin) (hN : 2 ≤ N) (two : ∀ x ≥ N, ∃ y, y ≠ x ∧ Col y = Col x) :
    ∃ x n f, (Tr x n f).ncard = 1 ∧ 0 < (Tr x n (!f)).ncard ∧ Even (Tr x n (!f)).ncard ∧
      ∀ y ∈ St x n, P N ≤ y := by
  obtain ⟨x₀,odd,late⟩ := odd_edge A (P N)
  obtain ⟨M,hM⟩ := separate (st_fin A x₀ 1)
  by_contra no
  have all : ∀ n, ∃ x, 3 ≤ (St x (n+1)).ncard ∧ ¬ 2 ∣ (St x (n+1)).ncard ∧
      St x (n+1) ⊆ St x₀ 1 := by
    intro n
    induction n with
    | zero =>
      have self : x₀ ∈ St x₀ 1 := ⟨rfl,Ag.refl _ _⟩
      obtain ⟨y,ne,hy,hk⟩ := letter_twice A hN two (late x₀ self)
      have := Set.ncard_le_ncard (s := {y,x₀}) (t := St x₀ 1) (by
        rintro w (rfl|rfl)
        · exact ⟨hy,fun s hs => by
            obtain rfl : s = 0 := by omega
            exact hk⟩
        · exact self) (st_fin A _ _)
      rw [Set.ncard_pair ne] at this
      have h3 : 3 ≤ (St x₀ 1).ncard := by omega
      exact ⟨x₀,h3,odd,fun _ h => h⟩
    | succ n ih =>
      obtain ⟨x,h3,hodd,sub⟩ := ih
      obtain ⟨f,hf⟩ : ∃ f, ¬ 2 ∣ (Tr x (n+1) f).ncard := by
        by_contra! q
        have c := st_card A x (n+1) true
        exact hodd (c ▸ Nat.dvd_add (q true) (q _))
      have c := st_card A x (n+1) f
      have big : (Tr x (n+1) f).ncard ≠ 1 := fun one =>
        no ⟨x,n+1,f,one,by omega,by rw [even_iff_two_dvd]; omega,fun y hy => late y (sub hy)⟩
      obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero (s := Tr x (n+1) f) (by omega)
      refine ⟨y,?_⟩
      rw [tr_next hy]
      exact ⟨by omega,hf,fun v hv => sub hv.1⟩
  obtain ⟨x,h3,_,sub⟩ := all M
  obtain ⟨a,b,ha,hb,ne⟩ := (Set.one_lt_ncard_iff (st_fin A _ _)).1 (show 1 < (St x (M+1)).ncard by omega)
  exact hM a (sub ha) b (sub hb) ne ((ha.2.symm.trans hb.2).mono (by omega))

/-- Removing first letters leads to a forbidden table at some centre. -/
lemma strip (A : AllFin) (hN : 2 ≤ N) (two : ∀ x ≥ N, ∃ y, y ≠ x ∧ Col y = Col x) (n : ℕ) :
    ∀ x f, (Tr x n f).ncard = 1 → 0 < (Tr x n (!f)).ncard → Even (Tr x n (!f)).ncard →
      (∀ y ∈ St x n, P N ≤ y) → ∃ x' m, 1 ≤ x' ∧ Bad (Fu x' m) m := by
  induction n with
  | zero =>
    intro x f one _ _ late
    obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero (s := Tr x 0 f) (by omega)
    obtain ⟨v,ne,hv,hk⟩ := letter_twice A hN two (late y hy.1)
    obtain ⟨w,hw⟩ := Set.ncard_eq_one.1 one
    have m : v ∈ Tr x 0 f := ⟨⟨hv.trans hy.1.1,fun s hs => absurd hs (Nat.not_lt_zero s)⟩,hk.trans hy.2⟩
    rw [hw] at hy m
    exact absurd (m.trans hy.symm) ne
  | succ n ih =>
    intro x f one pos ev late
    have p1 {y : ℕ} (hy : y ∈ St (x+1) n) : 1 ≤ y := by
      by_contra! l
      obtain rfl : y = 0 := by omega
      exact zero_only A (by omega) hy.1.symm
    have back {v : ℕ} (hv : v+1 ∈ St (x+1) n) (hk : k v = k x) : v ∈ St x (n+1) := by
      refine ⟨(cross hk).1 hv.1,fun i hi => ?_⟩
      cases i with
      | zero => exact hk
      | succ i =>
        have := hv.2 i (by omega)
        rwa [show v+1+i = v+(i+1) by omega,show x+1+i = x+(i+1) by omega] at this
    have fwd {v : ℕ} (hv : v ∈ St x (n+1)) : v+1 ∈ St (x+1) n ∧ k v = k x := by
      have h0 : k v = k x := hv.2 0 (by omega)
      refine ⟨⟨(cross h0).2 hv.1,fun i hi => ?_⟩,h0⟩
      have := hv.2 (i+1) (by omega)
      rwa [show v+(i+1) = v+1+i by omega,show x+(i+1) = x+1+i by omega] at this
    have im (f : Bool) : {y | y ∈ Tr (x+1) n f ∧ k (y-1) = k x} = (·+1) '' Tr x (n+1) f := by
      ext y
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩
        obtain ⟨v,rfl⟩ : ∃ v, y = v+1 := ⟨y-1,by have := p1 h1; omega⟩
        exact ⟨v,⟨back h1 h3,by rw [show v+(n+1) = v+1+n by omega]; exact h2⟩,rfl⟩
      · rintro ⟨v,⟨h1,h2⟩,rfl⟩
        exact ⟨⟨(fwd h1).1,by rw [show v+1+n = v+(n+1) by omega]; exact h2⟩,(fwd h1).2⟩
    have card (f : Bool) : {y | y ∈ Tr (x+1) n f ∧ k (y-1) = k x}.ncard = (Tr x (n+1) f).ncard := by
      rw [im]; exact Set.InjOn.ncard_image fun _ _ _ _ h => Nat.succ.inj h
    by_cases q : ∃ y ∈ St (x+1) n, k (y-1) ≠ k x
    · obtain ⟨y,hy,hk⟩ := q
      have ce (f : Bool) : cell (Fu (x+1) n) n (k x) f = {y | y ∈ Tr (x+1) n f ∧ k (y-1) = k x} := by
        ext v
        exact ⟨fun h => ⟨⟨h.1.2,h.2.2⟩,h.2.1⟩,fun h => ⟨⟨p1 h.1.1,h.1.1⟩,h.2,h.1.2⟩⟩
      refine ⟨x+1,n,by omega,(st_fin A (x+1) n).subset fun _ h => h.2,fun e => ?_,k x,f,?_⟩
      · by_cases he : k x = e
        · exact ⟨x+1,⟨by omega,rfl,Ag.refl _ _⟩,he⟩
        · refine ⟨y,⟨p1 hy,hy⟩,?_⟩
          revert hk he; cases k (y-1) <;> cases k x <;> cases e <;> decide
      · rw [ce,ce,card,card]; exact ⟨one,pos,ev⟩
    · push Not at q
      have tr (f : Bool) : {y | y ∈ Tr (x+1) n f ∧ k (y-1) = k x} = Tr (x+1) n f :=
        Set.ext fun y => ⟨fun h => h.1,fun h => ⟨h,q y h.1⟩⟩
      refine ih (x+1) f ?_ ?_ ?_ fun y hy => ?_
      · rw [← tr,card]; exact one
      · rw [← tr,card]; exact pos
      · rw [← tr,card]; exact ev
      · obtain ⟨v,rfl⟩ : ∃ v, y = v+1 := ⟨y-1,by have := p1 hy; omega⟩
        have := late v (back hy (q _ hy))
        omega

/-- Carrying a forbidden table back to a centre of length zero or one. -/
lemma carry (A : AllFin) (n : ℕ) : ∀ x, 1 ≤ x → Bad (Fu x n) n →
    ∃ y m, 1 ≤ y ∧ m ≤ 1 ∧ Bad (Fu y m) m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx bad
  rcases Nat.lt_or_ge n 2 with l|l
  · exact ⟨x,n,hx,by omega,bad⟩
  have first : k x ≠ k (x+1) := by
    intro q
    obtain ⟨y,hy,hk⟩ := bad.2.1 (k x)
    have h0 : k y = k x := hy.2.2 0 (by omega)
    have h1 := hy.2.2 1 (by omega)
    have := hy.1
    refine no_three (y-1) ?_
    rw [show y-1+1 = y by omega,show y-1+2 = y+1 by omega,hk,h0,h1]
    exact ⟨rfl,q⟩
  have last : k (x+(n-2)) ≠ k (x+(n-1)) := by
    intro q
    obtain ⟨e,f,one,pos,_⟩ := bad.2.2
    obtain ⟨y,hy,hk⟩ : ∃ y ∈ Fu x n, k (y+n) = k (x+(n-1)) := by
      by_cases hf : f = k (x+(n-1))
      · obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero (s := cell (Fu x n) n e f) (by omega)
        exact ⟨y,hy.1,hy.2.2.trans hf⟩
      · obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero (s := cell (Fu x n) n e (!f)) (by omega)
        refine ⟨y,hy.1,hy.2.2.trans ?_⟩
        revert hf; cases f <;> cases k (x+(n-1)) <;> decide
    have h0 := hy.2.2 (n-2) (by omega)
    have h1 := hy.2.2 (n-1) (by omega)
    refine no_three (y+(n-2)) ?_
    rw [show y+(n-2)+1 = y+(n-1) by omega,show y+(n-2)+2 = y+n by omega,hk,h0,h1]
    exact ⟨q,rfl⟩
  obtain ⟨i,hi⟩ := Restart.start (x := x+1) (by omega) (by rwa [Nat.add_sub_cancel])
  obtain ⟨j,hj⟩ := Restart.start (x := x+(n-1)) (by omega) (by
    rwa [show x+(n-1)-1 = x+(n-2) by omega])
  have i2 : 2 ≤ i := by
    by_contra! q
    have := P_mono (show i ≤ 1 by omega)
    have : P 1 = 1 := by decide +kernel
    omega
  have ij : i ≤ j := by
    by_contra! q
    have := RO.P_lt_iff.2 q
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ij
  have hW : W i m = n := by unfold W; omega
  have hl : lam i = x := by unfold lam; omega
  have ge {y : ℕ} (hy : y ∈ Fu i m) : 2 ≤ y := ge_two A i2 hy.2.1
  have img : Fu x n = lam '' Fu i m := by
    rw [← hW,← hl]
    ext y
    constructor
    · rintro ⟨h1,h2,h3⟩
      obtain ⟨v,v2,rfl,hb,g⟩ := of_ag i2 h1 h3
      exact ⟨v,⟨by omega,(mark_col i2 v2 hb).1 h2,g⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      have hb := col_bodd hv.2.1
      exact ⟨by have := lam_ge (ge hv); omega,(mark_col i2 (ge hv) hb).2 hv.2.1,
        to_ag i2 (ge hv) hb hv.2.2⟩
  rw [img,bad_image (m := m) (c := i.bodd) (d := !(i+m).bodd)
    (fun a ha b hb e => lam_inj (ge ha) (ge hb) e)
    (fun y hy => by rw [row (ge hy),col_bodd hy.2.1])
    (fun y hy => by
      rw [← hW,col (ge hy) hy.2.2,add_bodd (col_bodd hy.2.1)]
      cases (i+m).bodd <;> cases k (y+m) <;> rfl)] at bad
  have := RO.sub_le_P_sub i m
  exact ih m (by unfold W at hW; omega) i (by omega) bad

/-- The claim: the test at finitely many reference cuts. -/
theorem extension_test (hN : 3 ≤ N) (other : ∀ x ≥ N, ∀ r, ∃ y, y ≠ x ∧ phs r y = phs r x)
    (tables : ∀ x, 1 ≤ x → x ≤ P (P N) → ¬ Bad (Fu x 0) 0 ∧ ¬ Bad (Fu x 1) 1) :
    ∃ z ≥ 3, Late z := by
  by_contra! g
  have A := allfin g
  have two : ∀ x ≥ N, ∃ y, y ≠ x ∧ Col y = Col x := fun x hx => by
    obtain ⟨H,hH⟩ := isolate (g x (by omega))
    obtain ⟨y,ne,e⟩ := other x hx H
    exact ⟨y,ne,hH y e⟩
  obtain ⟨x,n,f,h1,h2,h3,h4⟩ := odd_row A (by omega) two
  obtain ⟨x',m',hx',bad'⟩ := strip A (by omega) two n x f h1 h2 h3 h4
  obtain ⟨w,m,hw,hm,bad⟩ := carry A m' x' hx' bad'
  obtain ⟨_,_,e,f,one,_⟩ := id bad
  obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero (s := cell (Fu w m) m e f) (by omega)
  have y1 := hy.1.1
  have small : y ≤ P (P N) := by
    by_contra! l
    obtain ⟨v,ne,hv,ag⟩ := three_twice A (by omega) two (x := y-1) (by omega)
    have h0 := ag 0 (by omega)
    have sh (i : ℕ) (hi : i+1 < 3) : k (v+1+i) = k (y+i) := by
      have := ag (i+1) hi
      rwa [show v+(i+1) = v+1+i by omega,show y-1+(i+1) = y+i by omega] at this
    have cr := (cross h0).2 hv
    rw [show y-1+1 = y by omega] at cr
    have mem : v+1 ∈ cell (Fu w m) m e f :=
      ⟨⟨by omega,cr.trans hy.1.2.1,hy.1.2.2.trans fun i hi => sh i (by omega)⟩,h0.trans hy.2.1,
        (sh m (by omega)).trans hy.2.2⟩
    obtain ⟨u,hu⟩ := Set.ncard_eq_one.1 one
    rw [hu] at hy mem
    have : v+1 = y := mem.trans hy.symm
    omega
  have t := tables y y1 small
  rw [← Fu.eq hy.1] at bad
  obtain rfl|rfl : m = 0 ∨ m = 1 := by omega
  · exact t.1 bad
  · exact t.2 bad

lemma Late.big (h : Late x) (hx : 2 ≤ x) (A : ℕ) : ∃ z ≥ A, Late z := by
  refine ⟨P^[A] x,(iter_big hx A).trans' (by omega),fun r B => ?_⟩
  obtain ⟨y,hy,e⟩ := h (r+A) (B+2)
  refine ⟨P^[A] y,(iter_big (by omega) A).trans' (by omega),(phs_iff r).2 fun j hj => ?_⟩
  have := (phs_iff (r+A)).1 e (j+A) (by omega)
  unfold Col at this ⊢
  rwa [iterate_add_apply,iterate_add_apply] at this

/-- The fixed cut can be taken arbitrarily large. -/
theorem extension_test_large (hN : 3 ≤ N)
    (other : ∀ x ≥ N, ∀ r, ∃ y, y ≠ x ∧ phs r y = phs r x)
    (tables : ∀ x, 1 ≤ x → x ≤ P (P N) → ¬ Bad (Fu x 0) 0 ∧ ¬ Bad (Fu x 1) 1) (A : ℕ) :
    ∃ z ≥ A, Late z := by
  obtain ⟨z,hz,l⟩ := extension_test hN other tables
  exact l.big (by omega) A

end Kol.Ext
#print axioms Kol.Ext.extension_test_large
