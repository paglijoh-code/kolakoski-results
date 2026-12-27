import SeedNest

/-! Decode past a prescribed cut, retaining the lower bound at every step. -/
namespace Kol.Seeds
open Kol.ReturnGaps Kol.ReturnPads Kol.FirstStart Kol.RO Kol.FC

variable {a b j d n N w l r t : ℕ} {s : Bool}

lemma realize {x y : ℕ} (h : seg a b <:+: seg x y) (ab : a ≤ b) (ax : a < x)
    (xy : x ≤ y) : ∃ e, Shift 0 a b e ∧ x ≤ a+e ∧ b+e ≤ y := by
  obtain ⟨p,q,h⟩ := h
  have len := congrArg List.length h
  simp only [List.length_append,length_seg] at len
  let e := x+p.length-a
  have ep : a+e = x+p.length := by omega
  have eq : b+e = a+e+(seg a b).length := by rw [length_seg]; omega
  have hs : seg x y = seg x (a+e) ++ seg (a+e) (b+e) ++ seg (b+e) y := by
    rw [seg_append (by omega) (by omega), seg_append (by omega) (by omega)]
  have lenp : (seg x (a+e)).length = p.length := by rw [length_seg]; omega
  have lens : (seg (a+e) (b+e)).length = (seg a b).length := by rw [length_seg]; omega
  refine ⟨e,⟨by omega,?_,by simp [phs]⟩,by omega,by omega⟩
  rw [hs,List.append_assoc,List.append_assoc] at h
  have same := (List.append_inj h lenp.symm).2
  exact (List.append_inj same lens.symm).1

lemma unpad (ha : 3 ≤ a) (ab : a ≤ b) (hN : 3 ≤ N)
    (h : Shift n (left^[j] a) (right^[j] b) d)
    (lo : left^[j] N ≤ left^[j] a+d) :
    ∃ e, Shift (n+j) a b e ∧ N ≤ a+e := by
  induction j generalizing n d with
  | zero => exact ⟨d,h,lo⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at lo
    have high := grows ha j
    have low := grows hN j
    have pa := le_P (left^[j] a)
    have pn := le_P (left^[j] N)
    obtain ⟨e,he,pe,_⟩ := decode h (by omega) (iter_order ab j)
      (Nat.sub_lt (by omega) (by decide)) (Nat.lt_succ_self _)
    have lower : left^[j] N ≤ left^[j] a+e := by
      apply P_le_iff.mp
      rw [pe]
      change P (left^[j] N) - 1 ≤ P (left^[j] a) - 1 + d at lo
      omega
    rw [show n+j.succ = n+1+j by omega]
    exact ih he lower

def Cofinal (a w : ℕ) := ∀ n N, ∃ d, Shift n a (a+w) d ∧ N ≤ a+d

theorem cofinal (hc : Contact a w j l r t) (ha : 3 ≤ a) (hw : w ≤ 1) (hj : 1 ≤ j)
    (h : Repeats s a w) : Cofinal a w := by
  intro n N
  let M := max N (a+1)
  have big : 3 ≤ M := by unfold M; omega
  obtain ⟨i,hi,embed⟩ := nest hc ha hw hj h n (left^[n] M + left^[n] a + 1)
  have grow := grows ha i
  obtain ⟨d,h,lo,_⟩ := realize embed (iter_order (by omega) n) (by omega)
    (iter_order (by omega) i)
  obtain ⟨e,h',lower⟩ := unpad ha (by omega) big h (by omega)
  rw [Nat.zero_add] at h'
  exact ⟨e,h', (le_max_left _ _).trans lower⟩

theorem seeds_cofinal :
    (Repeats s 8 0 → Cofinal 8 0) ∧ (Repeats s 9 0 → Cofinal 9 0) ∧
    (Repeats s 10 1 → Cofinal 10 1) ∧ (Repeats s 11 1 → Cofinal 11 1) :=
  ⟨cofinal contacts.1 (by decide) (by decide) (by decide),
   cofinal contacts.2.1 (by decide) (by decide) (by decide),
   cofinal contacts.2.2.1 (by decide) (by decide) (by decide),
   cofinal contacts.2.2.2 (by decide) (by decide) (by decide)⟩

def AnySeed (Q : ℕ → ℕ → Prop) := Q 9 0 ∨ Q 10 1 ∨ Q 11 1

theorem one_iff_four : AnySeed (Repeats false) ↔ AnySeed Cofinal := by
  have f {x y : ℕ} (h : Cofinal x y) : Repeats false x y := by
    intro n
    obtain ⟨d,p,lo⟩ := h n 0
    refine ⟨x+d, Nat.lt_add_of_pos_right p.pos, ?_,p.bits.symm⟩
    change seg (x+d) (x+d+y) = seg x (x+y)
    rw [show x+d+y = x+y+d by omega,p.eq]
  have u := (seeds_cofinal (s := false)).2
  exact or_congr ⟨u.1,f⟩ (or_congr ⟨u.2.1,f⟩ ⟨u.2.2,f⟩)

#print axioms cofinal
#print axioms one_iff_four
end Kol.Seeds
