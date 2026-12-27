import CxRec
import ReturnGaps
import FirstStart
import KolakoskiCore.PrefixReturns
import KolakoskiCore.RangeF4
import KolakoskiCore.FCCorC

/-! complexity-exponent, Lemma 2.2: the padded words in K. A cut a of K lies before the site a+1, and
k a is the letter of this site. -/
namespace Kol.CX
open List Kol.ReturnGaps
variable {a b c g i j m n h : ℕ} {e : Bool} {p q u v w x y : List Bool}

/-- The word w starts at the cut a of K. -/
def Occ (w : List Bool) (a : ℕ) : Prop := seg a (a+w.length) = w

lemma occ_seg (h : a ≤ b) : Occ (seg a b) a := by
  rw [Occ,length_seg,Nat.add_sub_of_le h]

lemma occ_append : Occ (u ++ v) a ↔ Occ u a ∧ Occ v (a+u.length) := by
  unfold Occ
  rw [length_append,← seg_append (Nat.le_add_right a u.length)
    (show a+u.length ≤ a+(u.length+v.length) by omega),
    show a+(u.length+v.length) = a+u.length+v.length by omega]
  constructor
  · intro h; exact append_inj h (by rw [length_seg]; omega)
  · rintro ⟨h1,h2⟩; rw [h1,h2]

lemma occ_cons {z : Bool} : Occ (z :: w) a ↔ k a = z ∧ Occ w (a+1) := by
  rw [show z :: w = [z] ++ w from rfl,occ_append]
  simp only [Occ,length_singleton,seg_single]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by simpa using h1,h2⟩

lemma Occ.at (h : Occ w a) (H : At w i u) : Occ u (a+i) := by
  obtain ⟨x,y,rfl,rfl⟩ := H
  exact (occ_append.1 (occ_append.1 h).1).2

lemma Occ.infix (h : Occ w a) (s : u <:+: w) : ∃ b, Occ u b := by
  obtain ⟨x,y,rfl⟩ := s
  exact ⟨_,(occ_append.1 (occ_append.1 h).1).2⟩

/-- One step of Lemma 2.2(i). -/
lemma pad_seg (ha : 1 ≤ a) (hb : a ≤ b) :
    seg (left a) (right b) = Pd (k (P b)) (seg a b) := by
  have pa : 1 ≤ P a := ha.trans (le_P a)
  have pab := P_mono hb
  rw [left,right,seg_cons (by omega),Nat.sub_add_cancel pa,seg_snoc pab,FC.k_P_pred' ha,k_P,
    ← E_seg hb,Pd_eq,length_seg]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel,Nat.bodd_add (a+1) t]
  have : (((a+1).bodd ^^ t.bodd) ^^ t.bodd) = (a+1).bodd := by
    cases (a+1).bodd <;> cases t.bodd <;> rfl
  rw [this,Nat.bodd_succ,Bool.not_not]

lemma left_le (a : ℕ) : left a ≤ right a := by unfold left right; omega

lemma step_le (h : a ≤ b) : left a ≤ right b := by
  have := P_mono h; unfold left right; omega

lemma iter_le (g : ℕ) : ∀ j, left^[j] g ≤ right^[j] g
  | 0 => le_rfl
  | j+1 => by rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact step_le (iter_le g j)

/-- Lemma 2.2(i). -/
theorem gap_word (g : ℕ) : ∀ j, (∀ i < j, 1 ≤ left^[i] g) →
    ∃ p, p.length = j ∧ seg (left^[j] g) (right^[j] g) = Mk p
  | 0, _ => ⟨[],rfl,seg_self g⟩
  | j+1, h => by
    obtain ⟨p,l,e⟩ := gap_word g j fun i hi => h i (by omega)
    refine ⟨k (P (right^[j] g)) :: p,congrArg (·+1) l,?_⟩
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      pad_seg (h j (by omega)) (iter_le g j),e,Mk]

lemma left_ge (h : 2 ≤ a) : a ≤ left a := by
  rcases h.eq_or_lt with rfl | h
  · decide +kernel
  · have := FirstStart.left_grows h; omega

/-- For g ≥ 2 all blocks are defined. -/
lemma iter_ge (h : 2 ≤ g) : ∀ j, g ≤ left^[j] g
  | 0 => le_rfl
  | j+1 => by
    rw [Function.iterate_succ_apply']; exact (iter_ge h j).trans (left_ge (h.trans (iter_ge h j)))

/-- Reading run lengths: a word with runs w₁, w₂, … from the start of run a+1 on, followed by the
next letter, gives w at the cut a. -/
lemma decode : ∀ (w : List Bool) (a : ℕ),
    Occ (E a.bodd w ++ [a.bodd ^^ w.length.bodd]) (P a) → P (a+w.length) = P a+valsum w ∧ Occ w a
  | [], a, _ => ⟨by simp [valsum],by simp [Occ,seg_self]⟩
  | z :: w, a, h => by
    have hz : k a = z ∧ P (a+1) = P a+val z ∧ Occ (E (a+1).bodd w ++
        [(a+1).bodd ^^ w.length.bodd]) (P (a+1)) := by
      have fl : (a.bodd ^^ (z :: w).length.bodd) = ((a+1).bodd ^^ w.length.bodd) := by
        rw [length_cons,Nat.bodd_succ,Nat.bodd_succ]; cases a.bodd <;> cases w.length.bodd <;> rfl
      rw [fl,E,append_assoc,occ_append,length_replicate,← Nat.bodd_succ] at h
      obtain ⟨h1,h2⟩ := h
      have hd : k (P a+val z) = (a+1).bodd := by
        obtain ⟨r,hr⟩ : ∃ r, E (a+1).bodd w ++ [(a+1).bodd ^^ w.length.bodd] = (a+1).bodd :: r := by
          cases w with
          | nil => exact ⟨[],by simp [E]⟩
          | cons c w => obtain ⟨r,hr⟩ := DZ.Cy.E_cons_head (a+1).bodd c w; exact ⟨_,by rw [hr]; rfl⟩
        change Occ (E (a+1).bodd w ++ _) _ at h2
        rw [hr,occ_cons] at h2
        exact h2.1
      have kz : k a = z := by
        cases z with
        | true =>
          have h1 : Occ [a.bodd,a.bodd] (P a) := h1
          have h1 := (occ_cons.1 (occ_cons.1 h1).2).1
          by_contra q
          have q : k a = false := by simpa using q
          have s : P (a+1) = P a+1 := by rw [P_succ,q]; rfl
          rw [← s,k_P,Nat.bodd_succ] at h1
          cases hb : a.bodd <;> simp [hb] at h1
        | false =>
          by_contra q
          have q : k a = true := by simpa using q
          have := k_P_succ q
          rw [show P a+val false = P a+1 from rfl,this,Nat.bodd_succ] at hd
          cases hb : a.bodd <;> simp [hb] at hd
      have s : P (a+1) = P a+val z := by rw [P_succ,kz]
      exact ⟨kz,s,s ▸ h2⟩
    obtain ⟨kz,s,h⟩ := hz
    obtain ⟨r1,r2⟩ := decode w (a+1) h
    refine ⟨?_,occ_cons.2 ⟨kz,r2⟩⟩
    rw [length_cons,show a+(w.length+1) = a+1+w.length by omega,r1,s,valsum,valsum,map_cons,
      sum_cons]; omega

/-- Two different letters meet at the end of a run. -/
lemma boundary (h : k a ≠ k (a+1)) : ∃ b, 1 ≤ b ∧ P b = a+1 := by
  obtain ⟨c,h1,h2⟩ := exists_run a
  refine ⟨c+1,by omega,?_⟩
  by_contra ne
  have s := P_succ c
  have v : val (k c) ≤ 2 := by cases k c <;> decide
  have kc : k c = true := by
    by_contra q
    have q : k c = false := by simpa using q
    rw [q,show val false = 1 from rfl] at s; omega
  rw [kc,show val true = 2 from rfl] at s
  have : a = P c := by omega
  rw [this,k_P,k_P_succ kc] at h
  exact h rfl

/-- One step of Lemma 2.2(ii). -/
lemma unpad (h : Occ (Pd e w) c) : ∃ a, 1 ≤ a ∧ c = left a ∧
    c+(Pd e w).length = right (a+w.length) ∧ Occ w a := by
  have l := length_Pd e w
  have o := h
  rw [Pd_eq,occ_cons] at h
  obtain ⟨h1,h2⟩ := h
  have hd : k (c+1) = (e ^^ w.length.bodd) := by
    cases w with
    | nil =>
      have := (occ_cons.1 h2).1
      simpa [E] using this
    | cons z w =>
      obtain ⟨r,hr⟩ := DZ.Cy.E_cons_head (e ^^ (z :: w).length.bodd) z w
      rw [hr] at h2; exact (occ_cons.1 h2).1
  obtain ⟨a,a1,pa⟩ := boundary (a := c) (by rw [h1,hd]; cases (e ^^ w.length.bodd) <;> simp)
  have ab : a.bodd = (e ^^ w.length.bodd) := by rw [← hd,← pa,k_P]
  have last : e = (a.bodd ^^ w.length.bodd) := by
    rw [ab]; cases e <;> cases w.length.bodd <;> rfl
  rw [← ab,← pa] at h2
  rw [last] at h2
  obtain ⟨r1,r2⟩ := decode w a h2
  exact ⟨a,a1,by unfold left; omega,by unfold right; omega,r2⟩

/-- Lemma 2.2(ii): each occurrence of M(p) is one of the blocks I_j(g). -/
theorem occ_gap : ∀ (p : List Bool) (c : ℕ), p ≠ [] → Occ (Mk p) c →
    ∃ g, 1 ≤ g ∧ (∀ i < p.length, 1 ≤ left^[i] g) ∧ c = left^[p.length] g ∧
      c+(Mk p).length = right^[p.length] g
  | [], _, h, _ => absurd rfl h
  | e :: p, c, _, h => by
    obtain ⟨a,a1,h1,h2,o⟩ := unpad h
    rcases eq_or_ne p [] with rfl | ne
    · refine ⟨a,a1,fun i hi => ?_,h1,h2⟩
      rw [length_singleton,Nat.lt_one_iff] at hi
      rw [hi]; exact a1
    · obtain ⟨g,g1,d,l,r⟩ := occ_gap p a ne o
      refine ⟨g,g1,fun i hi => ?_,?_,?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | q
        · exact d i q
        · rw [q,← l]; exact a1
      · rw [length_cons,Function.iterate_succ_apply',← l]; exact h1
      · rw [length_cons,Function.iterate_succ_apply',← r]; exact h2

lemma left_strict (ha : 1 ≤ a) (h : a < b) : left a < left b := by
  have := RO.P_strictMono h
  have := le_P a
  unfold left; omega

/-- The gap g is unique. -/
lemma gap_unique : ∀ (j : ℕ) {g g' : ℕ}, (∀ i < j, 1 ≤ left^[i] g) → (∀ i < j, 1 ≤ left^[i] g') →
    left^[j] g = left^[j] g' → g = g'
  | 0, _, _, _, _, h => h
  | j+1, g, g', h, h', e => by
    refine gap_unique j (fun i hi => h i (by omega)) (fun i hi => h' i (by omega)) ?_
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
    rcases lt_trichotomy (left^[j] g) (left^[j] g') with q | q | q
    · have := left_strict (h j (by omega)) q; omega
    · exact q
    · have := left_strict (h' j (by omega)) q; omega

/-- Six consecutive letters of K add up to at least 8. -/
lemma P_six (a : ℕ) : P a+8 ≤ P (a+6) := by
  have h := Kol.PR.P_add3
  have := h a
  have := h (a+3)
  rw [show a+3+3 = a+6 from rfl] at this; omega

/-- Lemma 2.2(iii). -/
theorem gap_apart {g' : ℕ} (h : g+6 ≤ g') : ∀ j, right^[j] g+6 ≤ left^[j] g'
  | 0 => h
  | j+1 => by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := P_mono (gap_apart h j)
    have := P_six (right^[j] g)
    unfold left right at *; omega

end Kol.CX
#print axioms Kol.CX.gap_word
#print axioms Kol.CX.occ_gap
#print axioms Kol.CX.gap_apart
