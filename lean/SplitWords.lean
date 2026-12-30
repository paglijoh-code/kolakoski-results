import FinCycle
import PairBase

/-! split-measures, section 1: the two words at consecutive levels. An ordinary split of cut 3 at
height t copies the padded word W_t at an odd distance. -/
namespace Kol.Split
open List Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Pairs Kol.FS
variable {a b c p q t x y z r n : ℕ}

/-- Ordinary finite splits at cut 3 of unbounded height: C(y) and C(3) agree in exactly t bits. -/
def Splits := ∀ N, ∃ t ≥ N, ∃ y > 3, phs t y = phs t 3 ∧ phs (t+1) y ≠ phs (t+1) 3

/-- The word on (x,y] has a copy at the opposite parity. -/
def Odd (x y : ℕ) := ∃ z, seg z (z+(y-x)) = seg x y ∧ z.bodd = !x.bodd

abbrev F := Tgt.IsFactor

lemma ref_step (ha : 1 ≤ a) (hc : 1 ≤ c) (h : At r a b c) (l : a ≤ p) (u : p ≤ b)
    (e : q+a = c+p) : P q+left a = left c+P p := by
  have w := (h.sub (le_refl a) l u).word
  rw [Nat.sub_self,Nat.add_zero,show c+(p-a) = q by omega] at w
  have f := P_eq_add (show c ≤ q by omega)
  have g := P_eq_add l
  rw [w] at f
  have := le_P a
  have := le_P c
  unfold left; omega

lemma ref (hc : 3 ≤ c) : ∀ t r, At (t+r) 3 3 c →
    At r (left^[t] 3) (right^[t] 3) (left^[t] c) ∧
    P^[t] c+left^[t] 3 = left^[t] c+P^[t] 3 ∧
    left^[t] 3 ≤ P^[t] 3 ∧ P^[t] 3 ≤ right^[t] 3 := by
  intro t
  induction t with
  | zero => intro r h; exact ⟨by simpa using h,rfl,le_rfl,le_rfl⟩
  | succ t ih =>
    intro r h
    obtain ⟨g,e,l,u⟩ := ih (r+1) (h.weaken (by omega))
    have a3 := grows (le_refl 3) t
    have c3 := grows hc t
    simp only [Function.iterate_succ_apply']
    refine ⟨pad_at (by omega) (l.trans u) (by omega) g,
      ref_step (by omega) (by omega) g l u e,?_,?_⟩
    · have := P_mono l; change P _-1 ≤ _; omega
    · have := P_mono u; change _ ≤ P _+1; omega

/-- W_t has a copy at an odd distance. -/
lemma odd_copy (hy : 3 < y) (h : phs t y = phs t 3) (n : phs (t+1) y ≠ phs (t+1) 3) :
    Odd (left^[t] 3) (right^[t] 3) := by
  obtain ⟨g,e,-,-⟩ := ref hy.le t 0 ⟨by simp [seg_self],h⟩
  refine ⟨_,g.word,?_⟩
  have d : (P^[t] y).bodd ≠ (P^[t] 3).bodd := by
    intro s; apply n
    unfold phs at h ⊢
    rw [List.range_succ,List.map_append,List.map_append,h]
    simp [s]
  have := congrArg Nat.bodd e
  rw [Nat.bodd_add,Nat.bodd_add] at this
  revert this d
  cases (P^[t] y).bodd <;> cases (P^[t] 3).bodd <;> cases (left^[t] 3).bodd <;>
    cases (left^[t] y).bodd <;> simp

lemma Odd.sub (h : Odd a b) (l : a ≤ x) (m : x ≤ y) (u : y ≤ b) : Odd x y := by
  obtain ⟨z,w,e⟩ := h
  have g : At 0 a b z := ⟨w,rfl⟩
  refine ⟨_,(g.sub l m u).word,?_⟩
  have : (x-a+a).bodd = x.bodd := by rw [Nat.sub_add_cancel l]
  rw [Nat.bodd_add] at this
  rw [Nat.bodd_add,e,← this]
  cases a.bodd <;> cases (x-a).bodd <;> rfl

lemma seg_F (h : a ≤ b) : F (seg a b) := ⟨a,by rw [length_seg,Nat.add_sub_of_le h]⟩

/-- Both expansions of a word with copies at both parities occur. -/
lemma Odd.both (h : Odd x y) (l : x ≤ y) (e : Bool) : F (E e (seg x y)) := by
  by_cases q : e = x.bodd
  · rw [q,E_seg l]; exact seg_F (P_mono l)
  obtain ⟨z,w,f⟩ := h
  have : e = z.bodd := by rw [f]; revert q; cases e <;> cases x.bodd <;> simp
  rw [this,← w,E_seg (Nat.le_add_right _ _)]
  exact seg_F (P_mono (Nat.le_add_right _ _))

/-- The exchange of the actual expansion occurs. -/
lemma Odd.cw (h : Odd x y) (l : x ≤ y) : F (DZ.cw (seg (P x) (P y))) := by
  have := h.both l (!x.bodd)
  rwa [E_not_map,E_seg l] at this

lemma ends (s t : ℕ) (h : left^[s] 3 ≤ right^[t] 3) (n : ℕ) :
    left^[n+s] 3 ≤ right^[n+t] 3 := by
  rw [Function.iterate_add_apply,Function.iterate_add_apply]; exact iter_order h n

/-- B_{t-1} ≥ A_{t+1} for t ≥ 2. -/
lemma order_one (n : ℕ) : left^[n+3] 3 ≤ right^[n+1] 3 := ends 3 1 (by decide) n
/-- B_{t-2} ≥ A_{t+1} for t ≥ 5. -/
lemma order_two (n : ℕ) : left^[n+6] 3 ≤ right^[n+3] 3 := ends 6 3 (by decide +kernel) n

lemma left_gap (h : 5 ≤ a) : a ≤ left a ∧ a ≤ 3*(left a-a)+5 := by
  have := PR.P_four a
  unfold left; omega

/-- Arbitrarily long words occurring with their exchange and with both expansions. -/
theorem words (s : Splits) (n : ℕ) : ∃ v, F v ∧ F (DZ.cw v) ∧ (∀ e, F (E e v)) ∧ n ≤ v.length := by
  obtain ⟨t,ht,y,hy,h,g⟩ := s (3*n+7)
  obtain ⟨m,rfl⟩ : ∃ m, t = m+2 := ⟨t-2,by omega⟩
  have o := odd_copy hy h g
  have a3 := grows (le_refl 3) (m+2)
  have ab := order_one m
  rw [show m+3 = (m+2)+1 by rfl,Function.iterate_succ_apply'] at ab
  rw [show m+2 = (m+1)+1 by rfl,Function.iterate_succ_apply' right] at o
  set a := left^[m+1+1] 3
  set b := right^[m+1] 3
  have a5 : 5 ≤ a := by change 3+(m+2) ≤ a at a3; omega
  have an : 3*n+7 ≤ a := by change 3+(m+2) ≤ a at a3; omega
  change left a ≤ b at ab
  obtain ⟨g1,g2⟩ := left_gap a5
  have l : a ≤ b := g1.trans ab
  have pb := le_P b
  have pa := le_P a
  have pm := P_mono l
  have o1 : Odd a b := o.sub le_rfl l (by unfold right; omega)
  have o2 : Odd (P a) (P b) := o.sub pa pm (by unfold right; omega)
  refine ⟨seg (P a) (P b),seg_F pm,o1.cw l,o2.both pm,?_⟩
  have := P_growth l
  rw [length_seg]; omega

#print axioms words
end Kol.Split
