import SeedTransport
import SeedTable

/-! Moving a witness inside an older pad, then cancelling the orientation. -/
namespace Kol.Seeds
open Kol.ReturnGaps Kol.ReturnPads Kol.FirstStart

variable {s : Bool} {a b u v j w l r t : ℕ}

def padWord (a b i : ℕ) := seg (left^[i] a) (right^[i] b)

lemma many (h : Match s j a b u v) (ha : 3 ≤ a) (ab : a ≤ b)
    (hu : 3 ≤ u) (uv : u ≤ v) : padWord u v j = orient s (padWord a b j) := by
  induction j generalizing a b u v with
  | zero => exact h.word
  | succ j ih =>
    have hl := grows ha 1
    have hr := grows hu 1
    simp only [Function.iterate_one] at hl hr
    exact ih (h.pad (by omega) ab (by omega) uv) (by omega) (iter_order ab 1)
      (by omega) (iter_order uv 1)

lemma contained (h : a ≤ u) (hu : u ≤ v) (hv : v ≤ b) : seg u v <:+: seg a b :=
  ⟨seg a u,seg v b,by rw [seg_append h hu,seg_append (h.trans hu) hv]⟩

lemma cover (ha : 3 ≤ a) (hw : w ≤ 1)
    (overlap : left^[j+1] a + w ≤ right^[j] (a+w)) (lo : left^[j] a ≤ u) :
    ∃ i, j ≤ i ∧ left^[i] a ≤ u ∧ u+w ≤ right^[i] (a+w) := by
  have aux (fuel : ℕ) (hf : u < a+j+fuel) :
      ∃ i, j ≤ i ∧ left^[i] a ≤ u ∧ u+w ≤ right^[i] (a+w) := by
    induction fuel generalizing j with
    | zero => have := grows ha j; omega
    | succ fuel ih =>
      by_cases hi : u+w ≤ right^[j] (a+w)
      · exact ⟨j,le_rfl,lo,hi⟩
      have overlap' : left^[j+1+1] a + w ≤ right^[j+1] (a+w) := by
        rw [Function.iterate_succ_apply' left (j+1) a,Function.iterate_succ_apply' right]
        have := P_mono (show left^[j+1] a ≤ right^[j] (a+w) by omega)
        unfold left right at *
        omega
      obtain ⟨i,h,l,r⟩ := ih overlap' (by omega) (by omega)
      exact ⟨i,by omega,l,r⟩
  exact aux (u+1) (by omega)

def Repeats (s : Bool) (a w : ℕ) :=
  ∀ n, ∃ u, a < u ∧ Match s n a (a+w) u (u+w)

lemma truncate {n m : ℕ} (h : Match s n a b u v) (le : m ≤ n) : Match s m a b u v := by
  refine ⟨h.word,?_⟩
  have eq := congrArg (List.take m) h.hist
  cases s <;> simpa [flip,← List.map_take,take_phs le] using eq

lemma place (hc : Contact a w j l r t) (ha : 3 ≤ a) (hw : w ≤ 1)
    (h : Repeats s a w) (m : ℕ) :
    ∃ i, m+j ≤ i ∧ orient s (padWord a (a+w) m) <:+: padWord a (a+w) i := by
  obtain ⟨u,au,p⟩ := h (max 12 m)
  obtain ⟨el,er,et,ov,exclude⟩ := hc
  have start : left^[j] a ≤ u := by
    change left^[j] a = l at el
    rw [el]
    by_contra! bad
    have k := (truncate p (le_max_left _ _)).hist
    cases s
    · exact (exclude u au (by omega)).1 k
    · exact (exclude (u+w) (by omega) (by omega)).2 k
  have overlap : left^[j+1] a + w ≤ right^[j] (a+w) := by
    rw [Function.iterate_succ_apply']
    change left^[j] a = l at el
    change right^[j] (a+w) = r at er
    rw [el, er,left,et]; exact ov
  obtain ⟨i,ji,lo,hi⟩ := cover ha hw overlap start
  refine ⟨m+i,by omega,?_⟩
  rw [← many (truncate p (le_max_right _ _)) ha (by omega) (by omega) (by omega)]
  unfold padWord
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  exact contained (lm.iterate m lo) (iter_order (by omega) m) (rm.iterate m hi)

theorem nest (hc : Contact a w j l r t) (ha : 3 ≤ a) (hw : w ≤ 1) (hj : 1 ≤ j)
    (h : Repeats s a w) (m N : ℕ) :
    ∃ i, m+N ≤ i ∧ padWord a (a+w) m <:+: padWord a (a+w) i := by
  induction N with
  | zero => exact ⟨m,le_rfl,⟨[],[],by simp⟩⟩
  | succ N ih =>
    obtain ⟨k,hk,p⟩ := ih
    obtain ⟨i,hi,q⟩ := place hc ha hw h k
    obtain ⟨z,hz,f⟩ := place hc ha hw h i
    refine ⟨z,by omega,p.trans ?_⟩
    cases s
    · exact q.trans f
    · simp only [orient,ite_true] at q f
      have qr := q.reverse
      rw [List.reverse_reverse] at qr
      exact qr.trans f

#print axioms nest
end Kol.Seeds
