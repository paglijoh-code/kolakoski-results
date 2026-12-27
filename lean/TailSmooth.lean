import TailTwo
import KolakoskiCore.DekkingAnchor

/-! Smooth extensions and the universal-language alternative of Theorem D. -/
namespace Kol.TailTwo
open Kol.Seeds Kol.DB Kol.Dek

/-- Left and right margins can be made arbitrarily long simultaneously. -/
theorem margins (w : Word) (h : Smooth w) (N : ℕ) :
    ∃ p q : Word, N ≤ p.length ∧ N ≤ q.length ∧ Smooth (p ++ w ++ q) := by
  induction n : w.length using Nat.strong_induction_on generalizing w N with
  | ind n ih =>
    by_cases e : w = []
    · refine ⟨pre N,seg N (N+N),by rw [length_pre],by rw [length_seg]; omega,?_⟩
      rw [e,List.append_nil,pre_append_seg (by omega)]
      exact smooth_pre _
    obtain ⟨lt,c,embed⟩ := smooth_infix_E h e
    obtain ⟨l,r,hl,hr,s⟩ := ih _ (lt.trans_eq n) (Dw w) (smooth_Dw h) (N+1) rfl
    obtain ⟨p,x,rfl⟩ : ∃ p x, l = p ++ [x] := by
      cases l using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton p x _ => exact ⟨p,x,rfl⟩
    obtain ⟨y,q,rfl⟩ : ∃ y q, r = y::q := by
      cases r with
      | nil => simp at hr
      | cons y q => exact ⟨y,q,rfl⟩
    obtain ⟨a,b,e⟩ := embed x y
    let d := c ^^ p.length.bodd
    have phase : (d ^^ p.length.bodd) = c := by simp [d]
    let m := x :: Dw w ++ [y]
    have eq : p ++ [x] ++ Dw w ++ y :: q = p ++ (m ++ q) := by simp [m,List.append_assoc]
    rw [eq] at s
    have g := DB.smooth_E s d
    rw [E_append,phase,E_append] at g
    change a ++ w ++ b = E c m at e
    rw [← e] at g
    refine ⟨E d p ++ a, b ++ E (c ^^ m.length.bodd) q,?_,?_,by simpa [List.append_assoc] using g⟩
    · rw [List.length_append,length_E]
      simp at hl
      have := length_le_valsum p
      omega
    · rw [List.length_append,length_E]
      simp at hr
      have := length_le_valsum q
      omega

theorem universal_recurrent (h : Universal) (a b : ℕ) (_ab : a ≤ b) (N : ℕ) :
    ∃ u v, N ≤ u ∧ u ≤ v ∧ seg u v = seg a b := by
  obtain ⟨p,q,hp,_,s⟩ := margins _ (smooth_seg a b) N
  obtain ⟨t,e⟩ := h _ s
  refine ⟨t+p.length,t+p.length+(b-a),by omega,by omega,?_⟩
  rw [Nat.add_assoc,seg_sub (S := t) (x := p.length) (y := p.length+(b-a))
    (T := t+(p++seg a b++q).length) (by omega) (by simp [length_seg]),e]
  simp [List.append_assoc,← length_seg a b]

def Occurs (w : Word) := ∃ a, 2 ≤ a ∧ seg a (a+w.length) = w

lemma expanded (h : TailRec) (no : ¬ ExactTwo) {v : Word} (hv : Occurs v) (c : Bool) :
    Occurs (E c v) := by
  obtain ⟨a,ha,e⟩ := hv
  obtain ⟨x,hx,p,q⟩ := opposite h no ha (Nat.le_add_right a v.length)
  rw [Nat.add_sub_cancel_left,e] at q
  obtain ⟨t,ht,bit,s⟩ : ∃ t, 2 ≤ t ∧ t.bodd = c ∧ seg t (t+v.length) = v := by
    by_cases b : a.bodd = c
    · exact ⟨a,ha,b,e⟩
    · refine ⟨x,hx,?_,q⟩
      rw [p]; revert b; cases a.bodd <;> cases c <;> decide
  have g := E_seg (Nat.le_add_right t v.length)
  rw [bit,s] at g
  refine ⟨P t,ht.trans (le_P t),?_⟩
  rw [g,length_seg,Nat.add_sub_of_le (P_mono (by omega))]

lemma all_words (h : TailRec) (no : ¬ ExactTwo) (w : Word) (hw : Smooth w) : Occurs w := by
  induction n : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases e : w = []
    · exact ⟨2,le_rfl,by simp [e,seg_self]⟩
    obtain ⟨lt,c,embed⟩ := smooth_infix_E hw e
    obtain ⟨a,ha,eq⟩ := ih _ (lt.trans_eq n) (Dw w) (smooth_Dw hw) rfl
    obtain ⟨s,t,hs,st,copy⟩ := h a _ ha (Nat.le_add_right a (Dw w).length) 3
    rw [eq] at copy
    have len := congrArg List.length copy
    rw [length_seg] at len
    have border : Occurs (k (s-1) :: Dw w ++ [k t]) := by
      refine ⟨s-1,by omega,?_⟩
      rw [show s-1+(k (s-1) :: Dw w ++ [k t]).length = t+1 by simp; omega,
        seg_cons (by omega),Nat.sub_add_cancel (by omega),seg_snoc st,copy]
      rfl
    obtain ⟨b,hb,z⟩ := expanded h no border c
    obtain ⟨u,hu,q⟩ := occ_infix z (embed _ _)
    exact ⟨u,hb.trans hu,q⟩

theorem theoremD : TailRec ↔ Universal ∨ ExactTwo := by
  constructor
  · intro h
    by_cases e : ExactTwo
    · exact Or.inr e
    left
    intro w hw
    obtain ⟨a,_,s⟩ := all_words h e w hw
    exact ⟨a,s⟩
  · rintro (u|e)
    · exact fun a b _ ab => universal_recurrent u a b ab
    · exact exact_rec e

theorem zero_test (hz : price = 0) : TailRec ↔ Universal := by
  rw [theoremD,or_iff_left (fun h => (ne_of_gt (exact_positive h)) hz)]

#print axioms margins
#print axioms theoremD
#print axioms zero_test
end Kol.TailTwo
