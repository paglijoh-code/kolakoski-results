import InteriorTest
import LetterBand

/-! marked-endpoints (2) and (3). -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c x y z r q n m N t j p : ℕ}

lemma cell (a t : ℕ) : left^[t] (a+1) ≤ right^[t] a+1 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have u := P_mono ih
    have v := P_next (right^[t] a)
    have e : left (left^[t] (a+1)) = P (left^[t] (a+1))-1 := rfl
    have f : right (right^[t] a) = P (right^[t] a)+1 := rfl
    omega

lemma right_mono (ab : a ≤ b) (t : ℕ) : right^[t] a ≤ right^[t] b := by
  induction t with
  | zero => exact ab
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact Nat.add_le_add_right (P_mono ih) 1

lemma right_ge (b t : ℕ) : b ≤ right^[t] b := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := le_P (right^[t] b)
    have f : right (right^[t] b) = P (right^[t] b)+1 := rfl
    omega

lemma lower (ha : 3 ≤ a) (ab : a ≤ b) (h : Hit t a b) (lo : left^[t] a ≤ x)
    (hi : x < left^[t] (a+1)) : ((right^[t] b : ℕ) : ℕ∞) ≤ E x := by
  have u := cell a t
  have v := right_mono ab t
  apply (le_E (by omega)).mpr
  exact ((full_test ha ab t 0).mpr (by rwa [Nat.zero_add])).sub lo (by omega) le_rfl

lemma upper (ha : 3 ≤ a) (ab : a ≤ b) (h : ¬ Hit t a (b+1)) (hi : x < left^[t] (a+1)) :
    E x ≤ ((right^[t] b : ℕ) : ℕ∞) := by
  have g := mt (interior ha (show a < b+1 by omega) t).mp h
  unfold X Z at g
  rw [Nat.add_sub_cancel] at g
  have l : E x < ((right^[t] b+1 : ℕ) : ℕ∞) :=
    (E_mono (show x ≤ left^[t] (a+1)-1 by omega)).trans_lt (not_le.mp g)
  rw [Nat.cast_add,Nat.cast_one] at l
  exact Order.le_of_lt_add_one l

lemma no_hit (ab : a ≤ b) (h : ¬ Supply a b) : ∃ T, ∀ t ≥ T, ¬ Hit t a b := by
  rw [← hit_supply ab] at h
  push Not at h
  obtain ⟨T,h⟩ := h
  exact ⟨T,fun t l g => h (g.weaken l)⟩

/-- Formula (2). -/
theorem cells (ha : 3 ≤ a) (ab : a ≤ b) (h : Supply a b) (no : ¬ Supply a (b+1)) :
    ∃ T, ∀ t ≥ T, ∀ x, left^[t] a ≤ x → x < left^[t] (a+1) →
      E x = ((right^[t] b : ℕ) : ℕ∞) := by
  obtain ⟨T,g⟩ := no_hit (by omega) no
  exact ⟨T,fun t l x lo hi => le_antisymm (upper ha ab (g t l) hi)
    (lower ha ab ((hit_supply ab).mpr h t) lo hi)⟩

/-- Formula (2) when the supplied lengths are unbounded. -/
theorem cells_top (ha : 3 ≤ a) (h : ∀ b ≥ a, Supply a b) (t : ℕ)
    (lo : left^[t] a ≤ x) (hi : x < left^[t] (a+1)) : E x = ⊤ := by
  apply ENat.eq_top_iff_forall_ge.mpr
  intro M
  have g := lower ha (show a ≤ a+M by omega) ((hit_supply (by omega)).mpr (h _ (by omega)) t) lo hi
  have l := right_ge (a+M) t
  exact (Nat.cast_le.mpr (by omega)).trans g

/-- An unsupplied empty cut already gives the endpoint bound throughout its cell. -/
theorem cell_loss (ha : 3 ≤ a) (no : ¬ Supply a a) :
    ∃ T, ∀ t ≥ T, ∀ x < left^[t] (a+1), E x ≤ ((right^[t] a : ℕ) : ℕ∞) := by
  obtain ⟨T,g⟩ := no_hit le_rfl no
  exact ⟨T,fun t l x hi => upper ha le_rfl
    (fun h => g t l (h.sub le_rfl le_rfl (by omega))) hi⟩

/-- A last start of length n has no later occurrence of the same word. -/
def LastStart (n x : ℕ) := ¬ Hit 0 x (x+n)

/-- The words of length n with positive finite multiplicity. -/
def FinWords (n : ℕ) : Set (List Bool) :=
  {w | (∃ x, seg x (x+n) = w) ∧ ∃ M, ∀ x, seg x (x+n) = w → x ≤ M}

lemma hit_word : Hit 0 x (x+n) ↔ ∃ y > x, seg y (y+n) = seg x (x+n) := by
  constructor
  · rintro ⟨y,l,p⟩
    have := p.word
    rw [Nat.add_sub_cancel_left] at this
    exact ⟨y,l,this⟩
  · rintro ⟨y,l,p⟩
    exact ⟨y,l,by rwa [Nat.add_sub_cancel_left],rfl⟩

theorem last_bij (n : ℕ) :
    Set.BijOn (fun x => seg x (x+n)) {x | LastStart n x} (FinWords n) := by
  refine ⟨?_,?_,?_⟩
  · intro x h
    refine ⟨⟨x,rfl⟩,x,fun y e => ?_⟩
    by_contra! l
    exact h (hit_word.mpr ⟨y,l,e⟩)
  · intro x h y g e
    rcases lt_trichotomy x y with l | l | l
    · exact (h (hit_word.mpr ⟨y,l,e.symm⟩)).elim
    · exact l
    · exact (g (hit_word.mpr ⟨x,l,e⟩)).elim
  · rintro w ⟨⟨x,hx⟩,M,h⟩
    obtain ⟨z,p,q⟩ : ∃ z, seg z (z+n) = w ∧ ∀ y, seg y (y+n) = w → y ≤ z := by
      classical
      have e : ∃ z, z ≤ M ∧ seg z (z+n) = w := ⟨x,h x hx,hx⟩
      refine ⟨Nat.findGreatest (fun z => seg z (z+n) = w) M,?_,?_⟩
      · exact Nat.findGreatest_spec (P := fun z => seg z (z+n) = w) (h x hx) hx
      · intro y hy
        exact Nat.le_findGreatest (h y hy) hy
    exact ⟨z,fun g => by
      obtain ⟨y,l,e⟩ := hit_word.mp g
      have := q y (e.trans p)
      omega,p⟩

/-- The contribution of one cell to the last starts of length n. -/
theorem contribution (h : E x = ((q : ℕ) : ℕ∞)) : LastStart n x ↔ q < x+n := by
  unfold LastStart
  rw [← le_E (by omega : x ≤ x+n),h,Nat.cast_le,not_le]

#print axioms cells
#print axioms cells_top
#print axioms last_bij
end Kol.Pairs
