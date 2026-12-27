import BreakAll

/-! Near-hit-splits. Paths of fixed moves and the exact loss of first difference. -/
namespace Kol.Near
open Kol.Seeds Kol.ReturnGaps Kol.FirstStart Kol.ReturnPads Kol.FC

def EqCol (x y : ℕ) := ∀ n, phs n x = phs n y

structure Good (j : ℕ) (f : ℕ → ℕ) : Prop where
  grows : ∀ x, 2 ≤ x → x ≤ f x
  strict : ∀ x y, 2 ≤ x → x < y → f x < f y
  bits : ∀ x y, 2 ≤ x → 2 ≤ y → phs j x = phs j y → ∀ n,
    phs (n+j) x = phs (n+j) y ↔ phs n (f x) = phs n (f y)

variable {x y z j m : ℕ} {f g : ℕ → ℕ}

lemma Good.same (h : Good j f) (a : 2 ≤ x) (b : 2 ≤ y) (e : EqCol x y) :
    EqCol (f x) (f y) := fun n => (h.bits x y a b (e _) n).mp (e _)

lemma Good.comp (u : Good j f) (v : Good m g) : Good (j+m) (g ∘ f) := by
  refine ⟨fun a l => (u.grows a l).trans (v.grows _ (l.trans (u.grows _ l))),
    fun a b l t => v.strict _ _ (l.trans (u.grows _ l)) (u.strict a b l t),?_⟩
  intro a b l r e n
  have p : phs j a = phs j b := by
    simpa only [take_phs (Nat.le_add_right j m)] using congrArg (List.take j) e
  have q := (u.bits a b l r p m).mp (by rwa [Nat.add_comm])
  rw [show n+(j+m) = n+m+j by omega,u.bits a b l r p]
  exact v.bits _ _ (l.trans (u.grows _ l)) (r.trans (u.grows _ r)) q n

lemma stay : Good 0 id := ⟨fun _ _ => le_rfl,fun _ _ _ l => l,fun _ _ _ _ _ _ => Iff.rfl⟩

lemma first {a b : ℕ} (e : phs 1 a = phs 1 b) : a.bodd = b.bodd := by
  simpa [phs] using e

lemma mid : Good 1 P := by
  refine ⟨fun x _ => le_P x,fun _ _ _ l => RO.P_lt_iff.mpr l,?_⟩
  intro a b _ _ e n
  rw [phs_succ,phs_succ,first e,List.cons.injEq,eq_self,true_and]

lemma low : Good 1 left := by
  refine ⟨fun x l => Nat.le_sub_one_of_lt (PR.P_gt l),?_,?_⟩
  · intro a b l t
    unfold left
    have := le_P a
    have := RO.P_lt_iff.mpr t
    omega
  intro a b l r e n
  apply FirstStart.lift_iff (l := 1) le_rfl _ _ (first e)
  · unfold left
    rw [SQ.k_pred_P (by omega),SQ.k_pred_P (by omega),first e]
  · unfold left; have := le_P a; omega
  · unfold left; have := le_P b; omega

lemma high : Good 1 right := by
  refine ⟨fun x _ => (le_P x).trans (Nat.le_succ _),
    fun _ _ _ l => Nat.succ_lt_succ (RO.P_lt_iff.mpr l),?_⟩
  intro a b l r e n
  rw [mid.bits a b l r e]
  exact (Dek.phs_step_iff (show k (P a) = k (P b) by rw [k_P,k_P,first e])).symm

theorem route (hx : 3 ≤ x) (l : left^[j] x ≤ z) (r : z ≤ right^[j] x) :
    ∃ f, Good j f ∧ f x = z := by
  induction j generalizing z with
  | zero => exact ⟨id,stay,le_antisymm l r⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at l r
    obtain ⟨y,a,b,c⟩ := parent_in (by have := grows hx j; omega) (iter_order le_rfl j) l r
    obtain ⟨f,g,rfl⟩ := ih a b
    rcases c with h|h|h
    · exact ⟨_,g.comp mid,h.symm⟩
    · exact ⟨_,g.comp low,h.symm⟩
    · exact ⟨_,g.comp high,h.symm⟩

lemma many_hits (h : ∃ r, 3 < r ∧ EqCol r 3) (N : ℕ) : ∃ z, N ≤ z ∧ EqCol z 3 := by
  obtain ⟨r,l,e⟩ := h
  obtain ⟨i,hi,a,b⟩ := Breaks.locate (show Breaks.A 1 ≤ r by
    rw [show Breaks.A 1 = 4 by decide]; omega)
  have u := Breaks.overlap i hi
  have t := Breaks.inc (show i+1 < i+2 by omega)
  obtain ⟨f,g,ef⟩ := route (by decide : 3 ≤ 3) a (b.le.trans (t.le.trans u))
  have aux (n : ℕ) : ∃ z, n+3 ≤ z ∧ z < f z ∧ EqCol z 3 := by
    induction n with
    | zero => exact ⟨3,le_rfl,by rwa [ef],fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨z,hz,w,q⟩ := ih
      have p := g.same (by omega : 2 ≤ z) (by decide : 2 ≤ 3) q
      rw [ef] at p
      exact ⟨f z,by omega,g.strict _ _ (by omega) w,fun j => (p j).trans (e j)⟩
  obtain ⟨z,a,_,t⟩ := aux N
  exact ⟨z,by omega,t⟩

#print axioms many_hits
end Kol.Near
