import StatFamily
import ExtRec
import DkCount

/-! stationary-lifts: what recurrence of K₃K₄… would give
(results/returns/stationary-lifts). -/
namespace Kol.Stat
open Function
open Kol.TT (Xs wd)
open Kol.FG (lf lf_mem)
open Kol.Band (XR)
open Kol.Hist (Col)
open Kol.Dk (smooth_extl)
variable {x n t N : ℕ} {W : List Bool} {y : ℤ → Bool}

lemma smooth_pad (h : DB.Smooth W) (N : ℕ) : ∃ U, U.length = N ∧ DB.Smooth (U++W) := by
  induction N with
  | zero => exact ⟨[],rfl,h⟩
  | succ N ih =>
    obtain ⟨U,l,s⟩ := ih
    obtain ⟨z,hz⟩ := smooth_extl s
    exact ⟨z::U,by rw [List.length_cons,l],hz⟩

/-- If every smooth word occurs in K, the hull is the set of all two-sided smooth rows. -/
theorem hull_all (h : Seeds.Universal) : XR = Xs := by
  refine Set.Subset.antisymm (fun _ => sub_Xs) fun y hy m n N => ?_
  obtain ⟨U,l,s⟩ := smooth_pad (hy m n) N
  obtain ⟨p,e⟩ := h _ s
  refine ⟨p+N,by omega,?_⟩
  rw [List.length_append,l,← Nat.add_assoc,← seg_append (b := p+N) (by omega) (by omega)] at e
  exact (List.append_inj e (by rw [length_seg,l]; omega)).2

/-- In that case every word of K has late copies splitting at every height. -/
theorem split_all (h : Seeds.Universal) (x n t : ℕ) : SplitAt x (seg x (x+n)) t := by
  intro N
  have L : (seg x (x+n)).length = n := by rw [length_seg]; omega
  have e : wd (KR x) 0 (seg x (x+n)).length = seg x (x+n) := by
    rw [L]; exact KR_wd (by omega) n
  have mem : lf (!Col x t) (tower (Col x) (KR x) t) ∈ XR := by
    rw [hull_all h]; exact (lf_mem (tower_Xs (KR_mem x) t) _).1
  obtain ⟨v,v1,v2,v3,v4⟩ := copy_split (g := Col x) (KR_mem x) le_rfl
    (Int.natCast_nonneg (seg x (x+n)).length) mem N
  refine ⟨v,v1,(from_iff e).mpr v4,v2,?_⟩
  change (P^[t] v).bodd ≠ _
  rw [v3]
  exact Bool.not_ne_self _

lemma from_ag {v : ℕ} : From v (seg x (x+n)) ↔ Ext.Ag n x v := by
  rw [From,length_seg,Nat.add_sub_cancel_left]
  constructor
  · intro h i hi
    have := congrArg (fun w : List Bool => w[i]?) h
    simpa [RO.seg_get _ _ _ hi] using this
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · rw [RO.seg_get _ _ _ hi,RO.seg_get _ _ _ hi,h i hi]
    · rw [List.getElem?_eq_none (by rw [length_seg]; omega),
        List.getElem?_eq_none (by rw [length_seg]; omega)]

/-- Recurrence of K₃K₄… gives the second test for all words after any cut `x ≥ 2`. -/
theorem tail_gives (h : Seeds.TailRec) :
    (∀ x ≥ 2, ∀ n, Exact x (seg x (x+n))) ∨ ∀ x ≥ 2, ∀ n t, SplitAt x (seg x (x+n)) t := by
  rcases TailTwo.theoremD.mp h with u | e
  · exact Or.inr fun x _ n t => split_all u x n t
  · obtain ⟨M,hM,e⟩ := Ext.exact_iff.mp e
    refine Or.inl fun x hx n N => ?_
    obtain ⟨v,h1,h2,h3⟩ := Ext.exact_copies hM e hx n N
    exact ⟨v,h1,from_ag.mpr h3,h2⟩

/-- Conversely, late copies of the prefixes at cut 2 give recurrence of K₃K₄…. -/
theorem tail_of (h : ∀ n N, ∃ v ≥ N, From v (seg 2 (2+n))) : Seeds.TailRec := by
  intro a b ha hb N
  obtain ⟨v,hv,e⟩ := h (b-2) N
  rw [from_ag] at e
  refine ⟨v+(a-2),v+(b-2),by omega,by omega,?_⟩
  have g : From (v+(a-2)) (seg a (a+(b-a))) := from_ag.mpr fun i hi => by
    have := e (a-2+i) (by omega)
    rwa [← Nat.add_assoc,← Nat.add_assoc,show 2+(a-2) = a by omega] at this
  rw [From,length_seg,show a+(b-a) = b by omega,show v+(a-2)+(b-a) = v+(b-2) by omega] at g
  exact g

/-- Recurrence of K₃K₄… is equivalent to the unrestricted conclusion of the second test. -/
theorem tail_iff : Seeds.TailRec ↔
    (∀ x ≥ 2, ∀ n, Exact x (seg x (x+n))) ∨
      ∃ B ≥ 1, ∀ x ≥ 2, ∀ n h, ∃ t, h ≤ t ∧ t < h+B ∧ SplitAt x (seg x (x+n)) t := by
  constructor
  · intro h
    exact (tail_gives h).imp id fun g => ⟨1,le_rfl,fun x hx n h => ⟨h,le_rfl,by omega,g x hx n h⟩⟩
  · rintro (h | ⟨B,_,h⟩)
    · exact tail_of fun n N => (h 2 le_rfl n N).imp fun _ g => ⟨g.1,g.2.1⟩
    · refine tail_of fun n N => ?_
      obtain ⟨t,_,_,g⟩ := h 2 le_rfl n 0
      exact (g N).imp fun _ g => ⟨g.1,g.2.1⟩

end Kol.Stat
