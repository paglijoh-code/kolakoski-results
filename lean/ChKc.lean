import ChDepth
import CxBan

/-! finitely-many-subsystems, section 5.4: the images of a marker in K are legal lifts. -/
namespace Kol.CH
open List Kol.ReturnGaps Kol.CX
variable {A : ℕ → Set (List Bool)} {p L i j m n r h a s : ℕ} {c e : Bool} {b t u v w z : List Bool}

/-- A cycle whose locked steps are read correctly in K: the claim of section 5.4. -/
structure KChain (A : ℕ → Set (List Bool)) (p L : ℕ) : Prop extends Chain A p L where
  late : ∀ i s e, 2 ≤ s → s+L ≤ e → seg s e ∈ A i → seg (left s) (right e) ∈ A (i+1)
  occ : ∀ i w, w ∈ A i → ∃ a, Occ w a

lemma hi_jt (z w : List Bool) (r : ℕ) : ∀ b, ∃ d : List Bool, d.length = b.length ∧
    (hi z w r b).2 = Jt w d
  | [] => ⟨[],rfl,rfl⟩
  | c :: b => by
    obtain ⟨d,l,e⟩ := hi_jt z w r b
    refine ⟨(c ^^ ((Jt z b).length-(hi z w r b).1-(hi z w r b).2.length).bodd) :: d,by simp [l],?_⟩
    change Pd _ (hi z w r b).2 = Pd _ (Jt w d)
    rw [e]

variable (H : KChain A p L)
include H

/-- The claim, applied any number of times. -/
theorem KChain.images (h : At z r w) (hr : 2 ≤ r) (mw : w ∈ A i) (l : L ≤ w.length) :
    ∀ b a, Occ (Jt z b) a → 2 ≤ a+(hi z w r b).1 ∧ (hi z w r b).2 ∈ A (i+b.length) ∧
      (Sp A i w → Sp A (i+b.length) (hi z w r b).2)
  | [], _, _ => ⟨by change 2 ≤ _+r; omega,mw,id⟩
  | c :: b, a, o => by
    obtain ⟨g,g1,e1,-,o'⟩ := unpad (e := c) (w := Jt z b) o
    obtain ⟨q,m,s⟩ := KChain.images h hr mw l b g o'
    set k := (hi z w r b).1 with hk
    set w' := (hi z w r b).2 with hw'
    have lw : L ≤ w'.length := l.trans (hi_len b)
    have A1 := hi_at h b
    have o1 : seg (g+k) (g+k+w'.length) = w' := o'.at A1
    have pl : a+(hi z w r (c :: b)).1 = left (g+k) := by
      change a+valsum ((Jt z b).take k) = _
      have t : (Jt z b).take k = seg g (g+k) := by
        have := o'
        unfold Occ at this
        rw [← this,PL.seg_take (by have := A1.le; omega)]
      have := P_eq_add (Nat.le_add_right g k)
      have := g1.trans (le_P g)
      rw [t,e1]; unfold left; omega
    have o2 := o.at (hi_at h (c :: b))
    have big : 2 ≤ left (g+k) := q.trans (left_ge q)
    have m2 : (hi z w r (c :: b)).2 ∈ A (i+b.length+1) := by
      have lt := H.late (i+b.length) (g+k) (g+k+w'.length) q (by omega) (by rwa [o1])
      have e2 : (hi z w r (c :: b)).2.length = right (g+k+w'.length)-left (g+k) := by
        change (Pd _ w').length = _
        have := P_eq_add (Nat.le_add_right (g+k) w'.length)
        rw [o1] at this
        rw [length_Pd]; unfold left right at *; omega
      have := step_le (Nat.le_add_right (g+k) w'.length)
      rw [pl] at o2
      unfold Occ at o2
      rw [e2,Nat.add_sub_of_le this] at o2
      rwa [o2] at lt
    refine ⟨by rw [pl]; exact big,m2,fun s0 => ?_⟩
    exact H.toChain.sp_lift (s s0) lw m2

open Classical in
/-- For a fixed marker the legal histories bound the number of records of each depth. -/
theorem KChain.depth (h : At (Mk v) r w) (hr : 2 ≤ r) (mw : w ∈ A i) (l : L ≤ w.length) (k : ℕ) :
    (wn {b | b ++ v ∈ RK} k).card ≤ 2^fr A i k := by
  classical
  rw [← H.toChain.histories mw l k]
  choose d ld ed using hi_jt (Mk v) w r
  refine Finset.card_le_card_of_injOn d (fun b hb => ?_) fun b _ b' _ q => ?_
  · obtain ⟨lb,a,o⟩ := mem_wn.1 hb
    refine mem_wn.2 ⟨(ld b).trans lb,?_⟩
    have := (H.images h hr mw l b a (by rwa [Jt_Mk])).2.1
    rwa [ed,lb] at this
  · exact hi_inj b b' (by rw [ed,ed,q])

end Kol.CH
#print axioms Kol.CH.KChain.images
#print axioms Kol.CH.KChain.depth
