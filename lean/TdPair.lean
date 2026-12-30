import RunsLimit
import LlHand
import OmSix
import TdBase

/-!
# `structure/two-decays`, Section 7: components of pairs of cuts and their children

A component is a segment of a diagonal. It is counted at its right end z, which may lie at the border, and
`bk` is the number of equal letters before z. `contract` is the inequality 3.44·G_t(N) ≤ G_{t-1}(P(N)) +
Q_{t-1}(P(N)) + O(N).
-/
namespace Kol.Td
open Kol Finset
open Kol.Runs (Et R mem_Et mem_R Qt)
variable {a b c i j m n t x y N : ℕ}

/-! ### The number of equal letters before two cuts -/

/-- The number of equal letters before the cuts x and y. -/
def bk : ℕ → ℕ → ℕ
  | x+1, y+1 => if Kol.k x = Kol.k y then bk x y+1 else 0
  | 0, _ => 0
  | _+1, 0 => 0

lemma bk_le : ∀ x y : ℕ, bk x y ≤ x ∧ bk x y ≤ y
  | 0, _ => by simp [bk]
  | _+1, 0 => by simp [bk]
  | x+1, y+1 => by
    have := bk_le x y
    unfold bk; split_ifs <;> omega

lemma bk_zero (x : ℕ) : bk x 0 = 0 := by cases x <;> rfl

lemma bk_word : ∀ x y : ℕ, seg (x-bk x y) x = seg (y-bk x y) y
  | 0, y => by simp [bk,seg_self]
  | x+1, 0 => by simp [bk,seg_self]
  | x+1, y+1 => by
    have h := bk_le x y
    unfold bk
    split_ifs with e
    · rw [Nat.add_sub_add_right,Nat.add_sub_add_right,seg_snoc (by omega),seg_snoc (by omega),bk_word x y,e]
    · simp [seg_self]

lemma bk_stop : ∀ x y : ℕ, bk x y < x → bk x y < y → Kol.k (x-bk x y-1) ≠ Kol.k (y-bk x y-1)
  | 0, _ => by simp
  | _+1, 0 => by simp
  | x+1, y+1 => by
    unfold bk
    split_ifs with e
    · intro h1 h2
      have := bk_stop x y (by omega) (by omega)
      rwa [Nat.add_sub_add_right,Nat.add_sub_add_right]
    · intro _ _; exact e

lemma bk_add (x y : ℕ) : ∀ i, (∀ j < i, Kol.k (x+j) = Kol.k (y+j)) → bk (x+i) (y+i) = bk x y+i
  | 0, _ => rfl
  | i+1, h => by
    have := bk_add x y i fun j hj => h j (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc,bk,ite_eq_left (h i (by omega)),this]; ring

lemma seg_letters (h : seg x (x+n) = seg y (y+n)) : ∀ j < n, Kol.k (x+j) = Kol.k (y+j) := by
  rw [SQ.seg_eq_map,SQ.seg_eq_map,List.map_inj_left] at h
  exact fun j hj => h j (List.mem_range.2 hj)

/-! ### The common word has 3#1 - 4#2 ≤ 4 -/

/-- 3#1-4#2 over the first x letters. -/
def hh (x : ℕ) : ℤ := 3*x-7*(seg 0 x).count true
/-- The part of run i. -/
def sg (i : ℕ) : ℤ := if i.bodd then -4*val (Kol.k i) else 3*val (Kol.k i)
/-- The part of a run of one letter. -/
def on (i : ℕ) : ℤ := if i.bodd then -4 else 3

lemma hh_succ (x : ℕ) : hh (x+1) = hh x+(if Kol.k x then -4 else 3) := by
  unfold hh
  rw [seg_snoc (Nat.zero_le x),List.count_append,List.count_singleton]
  cases Kol.k x <;> simp <;> ring

lemma hh_word (h : x ≤ y) : hh y-hh x = 3*((y:ℤ)-x)-7*(seg x y).count true := by
  unfold hh
  rw [← seg_append (Nat.zero_le x) h,List.count_append]; push_cast; ring

lemma hh_first (i : ℕ) : hh (P i+1) = hh (P i)+on i := by rw [hh_succ,k_P]; rfl

lemma hh_run (i : ℕ) : hh (P (i+1)) = hh (P i)+sg i := by
  rw [P_succ]
  cases e : Kol.k i
  · rw [show val false = 1 from rfl,hh_first,sg,e]; simp [on,val]
  · have h2 : Kol.k (P i+1) = i.bodd := by rw [Restart.second,e]; simp
    rw [show val true = 2 from rfl,show P i+2 = P i+1+1 from rfl,hh_succ,hh_first,h2,sg,e]
    unfold on
    cases i.bodd <;> simp [val] <;> ring

lemma bodd_step (i j : ℕ) : (i+(j+2)).bodd = (i+j).bodd := by simp [Nat.bodd_add]

lemma sg_six (i : ℕ) : sg i+sg (i+1)+sg (i+2)+sg (i+3)+sg (i+4)+sg (i+5) ≤ -1 := by
  have h1 := Ll.three i
  have h2 := Ll.three (i+1)
  rw [show i+1+2 = i+3 by ring,show i+1+4 = i+5 by ring] at h2
  have b (n : ℕ) : (n+1).bodd = !n.bodd := Nat.bodd_succ n
  unfold sg
  rw [b (i+4),b (i+3),b (i+2),b (i+1),b i]
  cases i.bodd <;> simp <;> omega

lemma on_even (h : i.bodd = j.bodd) : on i = on j := by unfold on; rw [h]

/-- A run of one letter, j inner runs, and a run of one letter. -/
lemma inner : ∀ j c, on c+(hh (P (c+1+j))-hh (P (c+1)))+on (c+1+j) ≤ 4
  | 0, c => by
    have b : (c+1).bodd = !c.bodd := Nat.bodd_succ c
    simp only [Nat.add_zero,on,b]; cases c.bodd <;> simp
  | 1, c => by
    have b (n : ℕ) : (n+1).bodd = !n.bodd := Nat.bodd_succ n
    have v1 := val_pos (Kol.k (c+1))
    have v2 := val_le_two (Kol.k (c+1))
    rw [hh_run]
    simp only [on,sg,b]; cases c.bodd <;> simp <;> omega
  | 2, c => by
    have b (n : ℕ) : (n+1).bodd = !n.bodd := Nat.bodd_succ n
    have v1 := val_pos (Kol.k (c+1))
    have v2 := val_le_two (Kol.k (c+1))
    have w1 := val_pos (Kol.k (c+2))
    have w2 := val_le_two (Kol.k (c+2))
    rw [show c+1+2 = c+1+1+1 by ring,hh_run,hh_run]
    simp only [on,sg,b]; cases c.bodd <;> simp <;> omega
  | 3, c => by
    have b (n : ℕ) : (n+1).bodd = !n.bodd := Nat.bodd_succ n
    have v1 := val_pos (Kol.k (c+1))
    have v2 := val_le_two (Kol.k (c+1))
    have w1 := val_pos (Kol.k (c+2))
    have w2 := val_le_two (Kol.k (c+2))
    have u1 := val_pos (Kol.k (c+3))
    have u2 := val_le_two (Kol.k (c+3))
    rw [show c+1+3 = c+1+1+1+1 by ring,hh_run,hh_run,hh_run]
    simp only [on,sg,b]; cases c.bodd <;> simp <;> omega
  | 4, c => by
    have b (n : ℕ) : (n+1).bodd = !n.bodd := Nat.bodd_succ n
    have v1 := val_pos (Kol.k (c+1))
    have v2 := val_le_two (Kol.k (c+1))
    have w1 := val_pos (Kol.k (c+2))
    have w2 := val_le_two (Kol.k (c+2))
    have u1 := val_pos (Kol.k (c+3))
    have u2 := val_le_two (Kol.k (c+3))
    have z1 := val_pos (Kol.k (c+4))
    have z2 := val_le_two (Kol.k (c+4))
    rw [show c+1+4 = c+1+1+1+1+1 by ring,hh_run,hh_run,hh_run,hh_run]
    simp only [on,sg,b]; cases c.bodd <;> simp <;> omega
  | 5, c => by
    have b (n : ℕ) : (n+1).bodd = !n.bodd := Nat.bodd_succ n
    have h1 := Ll.three (c+1)
    rw [show c+1+2 = c+3 by ring,show c+1+4 = c+5 by ring] at h1
    have w1 := val_pos (Kol.k (c+2))
    have w2 := val_le_two (Kol.k (c+2))
    have z1 := val_pos (Kol.k (c+4))
    have z2 := val_le_two (Kol.k (c+4))
    rw [show c+1+5 = c+1+1+1+1+1+1 by ring,hh_run,hh_run,hh_run,hh_run,hh_run]
    simp only [on,sg,b]; cases c.bodd <;> simp <;> omega
  | j+6, c => by
    have h := inner j c
    have s := sg_six (c+1+j)
    have e : on (c+1+(j+6)) = on (c+1+j) := on_even (by simp [Nat.bodd_add])
    have r : hh (P (c+1+(j+6))) = hh (P (c+1+j))+(sg (c+1+j)+sg (c+1+j+1)+sg (c+1+j+2)+sg (c+1+j+3)+sg (c+1+j+4)+
        sg (c+1+j+5)) := by
      rw [show c+1+(j+6) = c+1+j+5+1 by ring,hh_run,show c+1+j+5 = c+1+j+4+1 by ring,hh_run,
        show c+1+j+4 = c+1+j+3+1 by ring,hh_run,show c+1+j+3 = c+1+j+2+1 by ring,hh_run,
        show c+1+j+2 = c+1+j+1+1 by ring,hh_run,hh_run]; ring
    rw [e,r]; linarith

lemma no_three (a : ℕ) (h1 : Kol.k a = Kol.k (a+1)) (h2 : Kol.k (a+1) = Kol.k (a+2)) : False := by
  have x1 := no_111 a
  have x2 := FC.no_222 a
  rw [← h2,← h1] at x1 x2
  cases e : Kol.k a <;> simp [e] at x1 x2

lemma val_two {b : Bool} (h : 2 ≤ val b) : b = true := by
  cases b
  · exact absurd h (by decide)
  · rfl

/-- 3#1-4#2 ≤ 4 for a word between different letters on both sides, starting at a place after another letter. -/
lemma four_one_side (ha : 1 ≤ a) (hb : 1 ≤ b) (hw : seg a (a+n) = seg b (b+n)) (hn : 1 ≤ n)
    (h0 : Kol.k (a-1) ≠ Kol.k a) (h0' : Kol.k (b-1) = Kol.k b)
    (h1 : Kol.k (a+n) ≠ Kol.k (b+n)) : 3*n ≤ 7*(seg a (a+n)).count true+4 := by
  have l := seg_letters hw
  -- a starts a run
  obtain ⟨c,c1,c2⟩ := exists_run a
  have ec : P c = a := by
    by_contra hne
    rw [P_succ] at c2
    have v := val_le_two (Kol.k c)
    have : a = P c+1 := by omega
    have t : Kol.k c = true := val_two (by omega)
    apply h0
    rw [this,Nat.add_sub_cancel,k_P,Restart.second,t]; simp
  obtain ⟨d,d1,d2⟩ := exists_run (a+n-1)
  have cd : c ≤ d := by
    by_contra h
    have : P (d+1) ≤ P c := P_mono (by omega)
    omega
  rcases Nat.lt_or_ge n 2 with n1 | n2
  · have : n = 1 := by omega
    omega
  -- the last run has one letter
  have ed : P d = a+n-1 := by
    by_contra hne
    rw [P_succ] at d2
    have v := val_le_two (Kol.k d)
    have q : a+n-1 = P d+1 := by omega
    have t : Kol.k d = true := val_two (by omega)
    have pc : a ≤ P d := ec ▸ P_mono cd
    have k1 : Kol.k (a+(n-2)) = Kol.k (a+(n-1)) := by
      rw [show a+(n-2) = P d by omega,show a+(n-1) = P d+1 by omega,k_P,Restart.second,t]; simp
    have k2 : Kol.k (b+(n-2)) = Kol.k (b+(n-1)) := by rw [← l _ (by omega),← l _ (by omega),k1]
    have k3 := l (n-1) (by omega)
    have a3 : Kol.k (a+(n-1)) ≠ Kol.k (a+n) := fun h => no_three (a+(n-2))
      (by rw [show a+(n-2)+1 = a+(n-1) by omega]; exact k1)
      (by rw [show a+(n-2)+1 = a+(n-1) by omega,show a+(n-2)+2 = a+n by omega]; exact h)
    have b3 : Kol.k (b+(n-1)) ≠ Kol.k (b+n) := fun h => no_three (b+(n-2))
      (by rw [show b+(n-2)+1 = b+(n-1) by omega]; exact k2)
      (by rw [show b+(n-2)+1 = b+(n-1) by omega,show b+(n-2)+2 = b+n by omega]; exact h)
    rw [← k3] at b3
    revert a3 b3 h1
    cases Kol.k (a+(n-1)) <;> cases Kol.k (a+n) <;> cases Kol.k (b+n) <;> simp
  -- the first run has one letter
  have kc : Kol.k c = false := by
    by_contra h
    have t : Kol.k c = true := by simpa using h
    have k1 : Kol.k (a+0) = Kol.k (a+1) := by rw [Nat.add_zero,← ec,k_P,Restart.second,t]; simp
    have k2 : Kol.k b = Kol.k (b+1) := by
      have q0 := l 0 (by omega)
      have q1 := l 1 (by omega)
      rw [Nat.add_zero,Nat.add_zero] at q0
      rw [Nat.add_zero] at k1
      rw [← q1,← k1]; exact q0.symm
    exact no_three (b-1) (by rw [Nat.sub_add_cancel hb]; exact h0')
      (by rw [Nat.sub_add_cancel hb,show b-1+2 = b+1 by omega]; exact k2)
  have cd' : c+1 ≤ d := by
    rcases cd.eq_or_lt with e | e
    · subst e; omega
    · exact e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le cd'
  have h := inner j c
  have e1 := hh_run c
  have e2 : sg c = on c := by unfold sg on; rw [kc]; simp [val]
  have e3 := hh_first (c+1+j)
  have e4 := hh_word (show a ≤ a+n by omega)
  rw [show P (c+1+j)+1 = a+n by omega] at e3
  rw [ec] at e1
  push_cast at e4
  omega

/-- A common word between different letters on both sides has 3#1-4#2 ≤ 4. -/
theorem word_four (ha : 1 ≤ a) (hb : 1 ≤ b) (hw : seg a (a+n) = seg b (b+n)) (h0 : Kol.k (a-1) ≠ Kol.k (b-1))
    (h1 : Kol.k (a+n) ≠ Kol.k (b+n)) : 3*n ≤ 7*(seg a (a+n)).count true+4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  have l := seg_letters hw 0 hn
  simp only [Nat.add_zero] at l
  by_cases h : Kol.k (a-1) = Kol.k a
  · have h' : Kol.k (b-1) ≠ Kol.k b := by rw [← l,← h]; exact h0.symm
    rw [hw]
    exact four_one_side hb ha hw.symm hn h' h h1.symm
  · refine four_one_side ha hb hw hn h ?_ h1
    rw [← l]
    revert h h0
    cases Kol.k (a-1) <;> cases Kol.k a <;> cases Kol.k (b-1) <;> simp

/-! ### Right ends -/

/-- The right ends of the components below N; the last cuts below N count as ends. -/
def En (t N : ℕ) : Finset (ℕ × ℕ) :=
  (Et t N).filter fun z => Kol.k z.1 ≠ Kol.k z.2 ∨ z.1+1 = N ∨ z.2+1 = N

lemma mem_En {z : ℕ × ℕ} : z ∈ En t N ↔ z ∈ Et t N ∧ (Kol.k z.1 ≠ Kol.k z.2 ∨ z.1+1 = N ∨ z.2+1 = N) := by
  unfold En; rw [mem_filter]

/-- The components have as many cuts as there are pairs. -/
theorem size (t N : ℕ) : ∑ z ∈ En t N, (bk z.1 z.2+1) = (Et t N).card := by
  have h1 := sum_filter_add_sum_filter_not (Et t N) (fun z => Kol.k z.1 ≠ Kol.k z.2 ∨ z.1+1 = N ∨ z.2+1 = N)
    fun z => bk z.1 z.2+1
  have h2 : ∑ z ∈ (Et t N).filter (fun z => ¬(Kol.k z.1 ≠ Kol.k z.2 ∨ z.1+1 = N ∨ z.2+1 = N)), (bk z.1 z.2+1) =
      ∑ z ∈ Et t N, bk z.1 z.2 := by
    have inj : Function.Injective fun z : ℕ × ℕ => (z.1+1,z.2+1) := fun u v h => by
      have := Prod.mk.inj h
      exact Prod.ext (by omega) (by omega)
    refine Eq.trans ?_ (sum_subset (s₁ := ((Et t N).filter (fun z => ¬(Kol.k z.1 ≠ Kol.k z.2 ∨ z.1+1 = N ∨ z.2+1 = N))).image
      fun z => (z.1+1,z.2+1)) (s₂ := Et t N) (f := fun z => bk z.1 z.2) ?_ ?_)
    · rw [sum_image inj.injOn]
      refine sum_congr rfl fun z hz => ?_
      have := (mem_filter.1 hz).2
      push Not at this
      change _ = bk (z.1+1) (z.2+1)
      rw [bk,ite_eq_left this.1]
    · intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_image.1 hw
      obtain ⟨h3,h4⟩ := mem_filter.1 hz
      push Not at h4
      obtain ⟨h5,h6⟩ := mem_Et.1 h3
      exact mem_Et.2 ⟨⟨by omega,by omega⟩,(Dek.phs_step_iff h4.1).2 h6⟩
    · rintro ⟨x,y⟩ hw hn
      by_contra h3
      obtain ⟨⟨h5,h6⟩,h7⟩ := mem_Et.1 hw
      dsimp only at h3 h5 h6 h7
      cases x with
      | zero => exact h3 rfl
      | succ x =>
        cases y with
        | zero => exact h3 rfl
        | succ y =>
          have e : Kol.k x = Kol.k y := by
            by_contra e
            exact h3 (by rw [bk,ite_eq_right e])
          refine hn (mem_image.2 ⟨(x,y),mem_filter.2 ⟨mem_Et.2 ⟨⟨by dsimp only; omega,by dsimp only; omega⟩,
            (Dek.phs_step_iff e).1 h7⟩,?_⟩,rfl⟩)
          push Not
          exact ⟨e,by dsimp only; omega,by dsimp only; omega⟩
  have h3 : ∑ z ∈ Et t N, (bk z.1 z.2+1) = ∑ z ∈ Et t N, bk z.1 z.2+(Et t N).card := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  rw [h2,h3] at h1
  change ∑ z ∈ (Et t N).filter (fun z => Kol.k z.1 ≠ Kol.k z.2 ∨ z.1+1 = N ∨ z.2+1 = N), (bk z.1 z.2+1) = _
  omega

lemma En_anti (t N : ℕ) : En (t+1) N ⊆ En t N :=
  filter_subset_filter _ (Runs.Et_anti (Nat.le_succ t) N)

/-- The right end of the component of a pair. -/
lemma scan : ∀ (r : ℕ) {z : ℕ × ℕ}, z ∈ Et t N → N ≤ z.1+r → ∃ i, (∀ j < i, Kol.k (z.1+j) = Kol.k (z.2+j)) ∧
    (z.1+i,z.2+i) ∈ En t N
  | 0, z, hz, h => by have := (mem_Et.1 hz).1.1; omega
  | r+1, z, hz, h => by
    by_cases e : Kol.k z.1 ≠ Kol.k z.2 ∨ z.1+1 = N ∨ z.2+1 = N
    · exact ⟨0,by simp,mem_En.2 ⟨hz,e⟩⟩
    · push Not at e
      obtain ⟨h5,h6⟩ := mem_Et.1 hz
      have hz' : (z.1+1,z.2+1) ∈ Et t N :=
        mem_Et.2 ⟨⟨by dsimp only; omega,by dsimp only; omega⟩,(Dek.phs_step_iff e.1).2 h6⟩
      obtain ⟨i,h1,h2⟩ := scan r hz' (by dsimp only; omega)
      refine ⟨i+1,fun j hj => ?_,?_⟩
      · cases j with
        | zero => exact e.1
        | succ j =>
          have := h1 j (by omega)
          dsimp only at this
          rwa [show z.1+(j+1) = z.1+1+j by ring,show z.2+(j+1) = z.2+1+j by ring]
      · dsimp only at h2
        rwa [show z.1+(i+1) = z.1+1+i by ring,show z.2+(i+1) = z.2+1+i by ring]

/-- The ends at the border, or with a component that starts at the border. -/
def Bad (N : ℕ) (z : ℕ × ℕ) : Prop := z.1+1 = N ∨ z.2+1 = N ∨ bk z.1 z.2 = z.1 ∨ bk z.1 z.2 = z.2
instance (N : ℕ) : DecidablePred (Bad N) := fun _ => by unfold Bad; infer_instance

/-- An end with an equal word that reaches back to an earlier end is that end. -/
lemma end_unique {z z' : ℕ × ℕ} (hz : z ∈ En t N) (hz' : z' ∈ En t N) (h1 : z.1 ≤ z'.1) (h2 : z.2+(z'.1-z.1) = z'.2)
    (h : ∀ j < z'.1-z.1, Kol.k (z.1+j) = Kol.k (z.2+j)) : z = z' := by
  have b := (mem_Et.1 (mem_En.1 hz').1).1
  rcases h1.eq_or_lt with e | e
  · exact Prod.ext e (by omega)
  · have := h 0 (by omega)
    rcases (mem_En.1 hz).2 with q | q | q
    · exact absurd this q
    · omega
    · omega

lemma border_card (t N : ℕ) : ((En t N).filter (Bad N)).card ≤ 4*N := by
  have mE {z : ℕ × ℕ} (h : z ∈ En t N) := (mem_Et.1 (mem_En.1 h).1).1
  have one (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (h1 : ∀ z ∈ S, f z < N) (h2 : Set.InjOn f S) : S.card ≤ N := by
    have := card_le_card_of_injOn (t := range N) f (fun z hz => mem_coe.2 (mem_range.2 (h1 z hz))) h2
    rwa [card_range] at this
  have c1 := one ((En t N).filter fun z => z.1+1 = N) (fun z => z.2) (fun z hz => (mE (mem_filter.1 hz).1).2)
    fun z hz z' hz' e => by
      have a := (mem_filter.1 (mem_coe.1 hz)).2
      have b := (mem_filter.1 (mem_coe.1 hz')).2
      exact Prod.ext (by omega) e
  have c2 := one ((En t N).filter fun z => z.2+1 = N) (fun z => z.1) (fun z hz => (mE (mem_filter.1 hz).1).1)
    fun z hz z' hz' e => by
      have a := (mem_filter.1 (mem_coe.1 hz)).2
      have b := (mem_filter.1 (mem_coe.1 hz')).2
      exact Prod.ext e (by omega)
  have w (z : ℕ × ℕ) : ∀ j < bk z.1 z.2, Kol.k (z.1-bk z.1 z.2+j) = Kol.k (z.2-bk z.1 z.2+j) := by
    have l := bk_le z.1 z.2
    refine seg_letters ?_
    rw [Nat.sub_add_cancel l.1,Nat.sub_add_cancel l.2]; exact bk_word _ _
  have c3 := one ((En t N).filter fun z => bk z.1 z.2 = z.1) (fun z => z.2-z.1)
    (fun z hz => by have := (mE (mem_filter.1 hz).1).2; omega)
    fun z hz z' hz' e => by
      obtain ⟨a1,a2⟩ := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨b1,b2⟩ := mem_filter.1 (mem_coe.1 hz')
      have l := (bk_le z.1 z.2).2
      have l' := (bk_le z'.1 z'.2).2
      dsimp only at e
      rcases le_total z.1 z'.1 with g | g
      · refine end_unique a1 b1 g (by omega) fun j hj => ?_
        have := w z' (z.1+j) (by omega)
        rwa [b2,Nat.sub_self,Nat.zero_add,show z'.2-z'.1+(z.1+j) = z.2+j by omega] at this
      · refine (end_unique b1 a1 g (by omega) fun j hj => ?_).symm
        have := w z (z'.1+j) (by omega)
        rwa [a2,Nat.sub_self,Nat.zero_add,show z.2-z.1+(z'.1+j) = z'.2+j by omega] at this
  have c4 := one ((En t N).filter fun z => bk z.1 z.2 = z.2) (fun z => z.1-z.2)
    (fun z hz => by have := (mE (mem_filter.1 hz).1).1; omega)
    fun z hz z' hz' e => by
      obtain ⟨a1,a2⟩ := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨b1,b2⟩ := mem_filter.1 (mem_coe.1 hz')
      have l := (bk_le z.1 z.2).1
      have l' := (bk_le z'.1 z'.2).1
      dsimp only at e
      rcases le_total z.1 z'.1 with g | g
      · refine end_unique a1 b1 g (by omega) fun j hj => ?_
        have := w z' (z.2+j) (by omega)
        rwa [b2,Nat.sub_self,Nat.zero_add,show z'.1-z'.2+(z.2+j) = z.1+j by omega] at this
      · refine (end_unique b1 a1 g (by omega) fun j hj => ?_).symm
        have := w z (z'.2+j) (by omega)
        rwa [a2,Nat.sub_self,Nat.zero_add,show z.1-z.2+(z'.2+j) = z'.1+j by omega] at this
  have s : (En t N).filter (Bad N) ⊆ ((En t N).filter fun z => z.1+1 = N) ∪ (((En t N).filter fun z => z.2+1 = N) ∪
      (((En t N).filter fun z => bk z.1 z.2 = z.1) ∪ ((En t N).filter fun z => bk z.1 z.2 = z.2))) := fun z hz => by
    obtain ⟨h1,h2⟩ := mem_filter.1 hz
    simp only [mem_union,mem_filter]
    unfold Bad at h2
    tauto
  have := card_le_card s
  have := card_union_le ((En t N).filter fun z => z.1+1 = N) (((En t N).filter fun z => z.2+1 = N) ∪
      (((En t N).filter fun z => bk z.1 z.2 = z.1) ∪ ((En t N).filter fun z => bk z.1 z.2 = z.2)))
  have := card_union_le ((En t N).filter fun z => z.2+1 = N)
      (((En t N).filter fun z => bk z.1 z.2 = z.1) ∪ ((En t N).filter fun z => bk z.1 z.2 = z.2))
  have := card_union_le ((En t N).filter fun z => bk z.1 z.2 = z.1) ((En t N).filter fun z => bk z.1 z.2 = z.2)
  omega

/-! ### Children -/

/-- The word before z. -/
def wd (z : ℕ × ℕ) : List Bool := seg (z.1-bk z.1 z.2) z.1
/-- The number of letters 2 before z. -/
def tw (z : ℕ × ℕ) : ℕ := (wd z).count true

/-- The first pair of the child, and the number of equal letters before it. -/
lemma child_back {z : ℕ × ℕ} (e : z.1.bodd = z.2.bodd) : bk z.1 z.2+tw z ≤ bk (P z.1) (P z.2) ∧
    (bk z.1 z.2 < z.1 → bk z.1 z.2 < z.2 → bk z.1 z.2+tw z+1 ≤ bk (P z.1) (P z.2)) := by
  obtain ⟨l1,l2⟩ := bk_le z.1 z.2
  set n := bk z.1 z.2 with en
  have hw := bk_word z.1 z.2
  rw [← en] at hw
  have q : (z.1-n).bodd = (z.2-n).bodd := by
    have e1 : (z.1-n+n).bodd = z.1.bodd := by rw [Nat.sub_add_cancel l1]
    have e2 : (z.2-n+n).bodd = z.2.bodd := by rw [Nat.sub_add_cancel l2]
    rw [Nat.bodd_add] at e1 e2
    rw [← e1,← e2] at e
    revert e
    cases (z.1-n).bodd <;> cases (z.2-n).bodd <;> cases n.bodd <;> simp
  have p1 := P_eq_add (Nat.sub_le z.1 n)
  have p2 := P_eq_add (Nat.sub_le z.2 n)
  rw [← hw] at p2
  have v : valsum (seg (z.1-n) z.1) = n+tw z := by
    rw [valsum_eq,length_seg,tw,wd,← en]; omega
  rw [v] at p1 p2
  have s : seg (P (z.1-n)) (P (z.1-n)+(n+tw z)) = seg (P (z.2-n)) (P (z.2-n)+(n+tw z)) := by
    rw [← p1,← p2,← E_seg (Nat.sub_le _ _),← E_seg (Nat.sub_le _ _),q,hw]
  have h := bk_add _ _ _ (seg_letters s)
  rw [← p1,← p2] at h
  refine ⟨by omega,fun h1 h2 => ?_⟩
  have g1 : 1 ≤ P (z.1-n) := le_trans (by omega) (le_P _)
  have g2 : 1 ≤ P (z.2-n) := le_trans (by omega) (le_P _)
  have g : 1 ≤ bk (P (z.1-n)) (P (z.2-n)) := by
    have k1 := SQ.k_pred_P (i := z.1-n) (by omega)
    have k2 := SQ.k_pred_P (i := z.2-n) (by omega)
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le' g1
    obtain ⟨u',hu'⟩ := Nat.exists_eq_add_of_le' g2
    rw [hu,Nat.add_sub_cancel] at k1
    rw [hu',Nat.add_sub_cancel] at k2
    rw [hu,hu',bk,ite_eq_left (by rw [k1,k2,q])]; omega
  omega

lemma child_mem {z : ℕ × ℕ} (hz : z ∈ Et (t+1) N) : z.1.bodd = z.2.bodd ∧ (P z.1,P z.2) ∈ Et t (P N) := by
  obtain ⟨⟨l1,l2⟩,e⟩ := mem_Et.1 hz
  rw [phs_succ,phs_succ,List.cons.injEq] at e
  exact ⟨e.1,mem_Et.2 ⟨⟨RO.P_strictMono l1,RO.P_strictMono l2⟩,e.2⟩⟩

/-- The end of the child. -/
theorem child (t N : ℕ) : ∃ c : ℕ × ℕ → ℕ × ℕ, (∀ z ∈ En (t+1) N, c z ∈ En t (P N)) ∧ Set.InjOn c (En (t+1) N) ∧
    (∀ z ∈ En (t+1) N, bk z.1 z.2+tw z ≤ bk (c z).1 (c z).2) ∧
    ∀ z ∈ En (t+1) N, ¬Bad N z → bk z.1 z.2+tw z+2 ≤ bk (c z).1 (c z).2 := by
  have h (z : ℕ × ℕ) : ∃ i, z ∈ En (t+1) N → (∀ j < i, Kol.k (P z.1+j) = Kol.k (P z.2+j)) ∧ (P z.1+i,P z.2+i) ∈ En t (P N) := by
    by_cases hz : z ∈ En (t+1) N
    · obtain ⟨i,h1⟩ := scan (P N) (child_mem (mem_En.1 hz).1).2 (Nat.le_add_left _ _)
      exact ⟨i,fun _ => h1⟩
    · exact ⟨0,fun h => absurd h hz⟩
  choose i hi using h
  have back (z) (hz : z ∈ En (t+1) N) : bk (P z.1+i z) (P z.2+i z) = bk (P z.1) (P z.2)+i z := bk_add _ _ _ (hi z hz).1
  refine ⟨fun z => (P z.1+i z,P z.2+i z),fun z hz => (hi z hz).2,?_,fun z hz => ?_,fun z hz hb => ?_⟩
  · have key : ∀ z ∈ En (t+1) N, ∀ z' ∈ En (t+1) N, z.1 ≤ z'.1 → P z.1+i z = P z'.1+i z' → P z.2+i z = P z'.2+i z' →
        z = z' := by
      intro z hz z' hz' g e1 e2
      have b := (child_mem (mem_En.1 hz).1).1
      have b' := (child_mem (mem_En.1 hz').1).1
      have m1 := P_mono g
      have g2 : z.2 ≤ z'.2 := by
        by_contra g2
        have := RO.P_strictMono (show z'.2 < z.2 by omega)
        omega
      set r := P z'.1-P z.1 with er
      have s : seg (P z.1) (P z.1+r) = seg (P z.2) (P z.2+r) := by
        rw [SQ.seg_eq_map,SQ.seg_eq_map,List.map_inj_left]
        exact fun j hj => (hi z hz).1 j (by have := List.mem_range.1 hj; omega)
      rw [show P z.1+r = P z'.1 by omega,show P z.2+r = P z'.2 by omega,← E_seg g,← E_seg g2,b] at s
      have s' := Om.E_same _ _ _ s
      have l := congrArg List.length s'
      rw [length_seg,length_seg] at l
      refine end_unique hz hz' g (by omega) (seg_letters ?_)
      rw [show z.1+(z'.1-z.1) = z'.1 by omega,show z.2+(z'.1-z.1) = z'.2 by omega]; exact s'
    intro z hz z' hz' e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    rcases le_total z.1 z'.1 with g | g
    · exact key z hz z' hz' g e1 e2
    · exact (key z' hz' z hz g e1.symm e2.symm).symm
  · have := (child_back (child_mem (mem_En.1 hz).1).1).1
    dsimp only; rw [back z hz]; omega
  · unfold Bad at hb
    push Not at hb
    obtain ⟨h1,h2,h3,h4⟩ := hb
    obtain ⟨l1,l2⟩ := bk_le z.1 z.2
    obtain ⟨b,-⟩ := child_mem (mem_En.1 hz).1
    have := (child_back b).2 (by omega) (by omega)
    obtain ⟨n1,n2⟩ := (mem_Et.1 (mem_En.1 hz).1).1
    have i1 : 1 ≤ i z := by
      by_contra h0
      have h0 : i z = 0 := by omega
      have h5 := (mem_En.1 (hi z hz).2).2
      rw [h0] at h5
      dsimp only [Nat.add_zero] at h5
      rcases h5 with h5 | h5 | h5
      · rw [k_P,k_P,b] at h5; exact h5 rfl
      · have a1 := RO.P_strictMono (show z.1 < z.1+1 by omega)
        have a2 := RO.P_strictMono (show z.1+1 < N by omega)
        omega
      · have a1 := RO.P_strictMono (show z.2 < z.2+1 by omega)
        have a2 := RO.P_strictMono (show z.2+1 < N by omega)
        omega
    dsimp only; rw [back z hz]; omega

/-- Away from the border the child has at least ⌈10(n+1)/7⌉ equal letters. -/
lemma good_size {z : ℕ × ℕ} (hz : z ∈ En t N) (hb : ¬Bad N z) : 10*(bk z.1 z.2+1) ≤ 7*(bk z.1 z.2+tw z+2) := by
  unfold Bad at hb
  push Not at hb
  obtain ⟨h1,h2,h3,h4⟩ := hb
  obtain ⟨l1,l2⟩ := bk_le z.1 z.2
  have hk : Kol.k z.1 ≠ Kol.k z.2 := by have := (mem_En.1 hz).2; tauto
  have h := word_four (a := z.1-bk z.1 z.2) (b := z.2-bk z.1 z.2) (n := bk z.1 z.2) (by omega) (by omega)
    (by rw [Nat.sub_add_cancel l1,Nat.sub_add_cancel l2]; exact bk_word _ _) (bk_stop _ _ (by omega) (by omega))
    (by rw [Nat.sub_add_cancel l1,Nat.sub_add_cancel l2]; exact hk)
  rw [Nat.sub_add_cancel l1] at h
  unfold tw wd
  omega

/-- For every component, up to a constant. -/
lemma any_size (z : ℕ × ℕ) : 10*bk z.1 z.2 ≤ 7*(bk z.1 z.2+tw z)+280 := by
  obtain ⟨l1,-⟩ := bk_le z.1 z.2
  have h := dd_ninth (Nat.sub_le z.1 (bk z.1 z.2))
  rw [Tr.dd_seg (Nat.sub_le _ _)] at h
  have h1 := (abs_le.1 h).1
  have c := List.count_true_add_count_false (seg (z.1-bk z.1 z.2) z.1)
  rw [length_seg,Nat.sub_sub_self l1] at c
  have e : (d (seg (z.1-bk z.1 z.2) z.1):ℝ) = 2*tw z-bk z.1 z.2 := by
    have : (d (seg (z.1-bk z.1 z.2) z.1)) = 2*(tw z:ℤ)-bk z.1 z.2 := by unfold d tw wd; omega
    rw [this]; push_cast; ring
  rw [e,Nat.cast_sub l1] at h1
  have : (10*bk z.1 z.2:ℝ) ≤ 7*(bk z.1 z.2+tw z)+280 := by linarith
  exact_mod_cast this

/-! ### The weight -/

/-- The weight T of the note. -/
noncomputable def T (n : ℕ) : ℝ := if n = 0 then 0 else if n = 2 then 3.44 else if n = 3 then 4.82 else if n = 5 then 8.4 else
  if n = 9 then 15.14 else if n = 10 then 16.86 else if n = 16 then 27.05 else if n = 20 then 33.72 else 1.7*n-0.3
/-- G(n) = T(n)-n+1. -/
noncomputable def G (n : ℕ) : ℝ := T n-n+1

lemma T_low (n : ℕ) : 1.7*n-0.3 ≤ T n := by
  unfold T; split_ifs <;> first | (subst n; norm_num) | exact le_rfl
lemma T_high (n : ℕ) : T n ≤ 1.7*n+0.2 := by
  unfold T; split_ifs <;> first | (subst n; norm_num) | linarith
lemma T_nonneg (n : ℕ) : 0 ≤ T n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [T]
  · have := T_low n
    have : (1:ℝ) ≤ n := by exact_mod_cast h
    linarith

lemma T_mono : Monotone T := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h1 := T_low (n+1)
  have h2 := T_high n
  push_cast at h1
  linarith

lemma G_low (n : ℕ) : 0.7*((n:ℝ)+1) ≤ G n := by
  unfold G
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [T]; norm_num
  · have := T_low n
    linarith

/-- The key inequality: T(m) ≥ 3.44·G(n) if 7m ≥ 10(n+1). -/
theorem key (h : 10*(n+1) ≤ 7*m) : 3.44*G n ≤ T m := by
  rcases Nat.lt_or_ge 20 n with hn | hn
  · have h1 := T_low m
    have h2 : (10*(n+1):ℝ) ≤ 7*m := by exact_mod_cast h
    have h3 : G n = 0.7*n+0.7 := by
      unfold G T
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]; ring
    have h4 : (20:ℝ) ≤ n := by exact_mod_cast hn.le
    rw [h3]; linarith
  · refine le_trans ?_ (T_mono (show (10*(n+1)+6)/7 ≤ m by omega))
    interval_cases n <;> norm_num [G,T]

/-- The sum of the weights G over the components. -/
noncomputable def GG (t N : ℕ) : ℝ := ∑ z ∈ En t N, G (bk z.1 z.2)

lemma GG_anti (t N : ℕ) : GG (t+1) N ≤ GG t N :=
  sum_le_sum_of_subset_of_nonneg (En_anti t N) fun z _ _ => le_trans (by positivity) (G_low _)

lemma GG_low (t N : ℕ) : 0.7*((Et t N).card:ℝ) ≤ GG t N := by
  rw [← size,GG]; push_cast; rw [mul_sum]
  exact sum_le_sum fun z _ => G_low _

lemma GG_high (t N : ℕ) : GG t N ≤ 2*((Et t N).card:ℝ) := by
  rw [← size,GG]; push_cast; rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have := T_high (bk z.1 z.2)
  have : (0:ℝ) ≤ bk z.1 z.2 := Nat.cast_nonneg _
  unfold G; linarith

lemma T_sum (t N : ℕ) : ∑ z ∈ En t N, T (bk z.1 z.2) ≤ GG t N+Qt t N := by
  have h1 : (R t N).card ≤ (En t N).card := card_le_card fun z hz => by
    obtain ⟨a,b⟩ := mem_filter.1 hz
    exact mem_En.2 ⟨a,.inl b⟩
  have h2 : ∑ z ∈ En t N, T (bk z.1 z.2) = GG t N+(∑ z ∈ En t N, ((bk z.1 z.2+1:ℕ):ℝ)-2*(En t N).card) := by
    have e : (2:ℝ)*(En t N).card = ∑ _z ∈ En t N, 2 := by rw [sum_const,nsmul_eq_mul]; ring
    rw [GG,e,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold G; push_cast; ring
  rw [h2,← Nat.cast_sum,size,Qt]
  have : ((R t N).card:ℝ) ≤ (En t N).card := by exact_mod_cast h1
  push_cast; linarith

/-- The contraction: 3.44·G_{t+1}(N) ≤ G_t(P(N))+Q_t(P(N))+O(N). -/
theorem contract (t N : ℕ) : 3.44*GG (t+1) N ≤ GG t (P N)+Qt t (P N)+320*N := by
  obtain ⟨c,c1,c2,c3,c4⟩ := child t N
  have h1 : ∀ z ∈ En (t+1) N, 3.44*G (bk z.1 z.2)-(if Bad N z then 80 else 0) ≤ T (bk (c z).1 (c z).2) := by
    intro z hz
    split_ifs with hb
    · have a1 := c3 z hz
      have a2 := any_size z
      have a3 : 10*bk z.1 z.2 ≤ 7*bk (c z).1 (c z).2+280 := by omega
      have a4 : (10*bk z.1 z.2:ℝ) ≤ 7*bk (c z).1 (c z).2+280 := by exact_mod_cast a3
      have a5 := T_low (bk (c z).1 (c z).2)
      have a6 := T_high (bk z.1 z.2)
      have a7 : (0:ℝ) ≤ bk z.1 z.2 := Nat.cast_nonneg _
      unfold G; linarith
    · rw [sub_zero]
      have a1 := c4 z hz hb
      have a2 := good_size hz hb
      exact key (by omega)
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at h2
  have h3 : ∑ z ∈ En (t+1) N, T (bk (c z).1 (c z).2) ≤ ∑ z ∈ En t (P N), T (bk z.1 z.2) := by
    rw [← sum_image (f := fun z => T (bk z.1 z.2)) c2]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 c1) fun z _ _ => T_nonneg _
  have h4 := T_sum t (P N)
  have h5 : (((En (t+1) N).filter (Bad N)).card:ℝ) ≤ 4*N := by exact_mod_cast border_card (t+1) N
  unfold GG at h4 ⊢
  linarith

end Kol.Td
