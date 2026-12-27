import DkMass

/-! dekking-law, Lemma 2.3 and Theorems 3.1 and 3.2: the tables of the bispecial smooth words, the
odds of the next letter, and the number of minimal forbidden words. -/
namespace Kol.Dk
open List Kol.CX
variable {a b c e z : Bool} {p q u v w : List Bool} {n : ℕ}

lemma m_E (b : Bool) (s : List Bool) (h : 2 ≤ (E b s).length) :
    m (E b s) = 1/3*m (DB.Dw (E b s)) := by
  by_cases k : DB.Smooth (E b s)
  · exact m_deriv k h
  · rw [m_null k,m_null fun g => k ((smooth_E_iff b s).2 g),mul_zero]

/-- The first letter of the padded expansion which ends with e. -/
def fst (e : Bool) (u : List Bool) : Bool := !(e ^^ u.length.bodd)

lemma Pd_fst (e : Bool) (u : List Bool) : Pd e u = fst e u :: (E (!fst e u) u ++ [e]) := by
  rw [Pd_eq,fst,Bool.not_not]

/-- The word a·P(u)·b and its derivative α·u·β. -/
lemma form (a e b : Bool) (u : List Bool) : ∃ s, a :: (Pd e u ++ [b]) = E a s ∧
    DB.Dw (E a s) = (a == fst e u) :: (u ++ [b == e]) := by
  have hq : (!fst e u ^^ u.length.bodd) = e := by
    rw [fst]; cases e <;> cases u.length.bodd <;> rfl
  rw [Pd_fst]
  generalize fst e u = q at hq ⊢
  have t1 : E (!q) (u ++ [true]) = E (!q) u ++ [e,e] := by rw [E_append,hq]; rfl
  have t2 : E (!q) (u ++ [false] ++ [false]) = E (!q) u ++ [e,!e] := by
    rw [append_assoc,E_append,hq]; rfl
  obtain rfl | ha : a = q ∨ a = !q := by cases a <;> cases q <;> simp
  · obtain rfl | hb : b = e ∨ b = !e := by cases b <;> cases e <;> simp
    · refine ⟨true :: (u ++ [true]),?_,?_⟩
      · rw [E,t1]; simp [val,replicate]
      · rw [Dw_tt]; simp
    · subst hb
      refine ⟨true :: (u ++ [false] ++ [false]),?_,?_⟩
      · rw [E,t2]; simp [val,replicate]
      · rw [Dw_tf]; simp
  · subst ha
    obtain rfl | hb : b = e ∨ b = !e := by cases b <;> cases e <;> simp
    · refine ⟨false :: (false :: u ++ [true]),?_,?_⟩
      · change _ = [!q] ++ ([!!q] ++ E (!!!q) (u ++ [true]))
        rw [Bool.not_not,t1]; simp
      · rw [Dw_ft]; simp
    · subst hb
      refine ⟨false :: (false :: (u ++ [false]) ++ [false]),?_,?_⟩
      · change _ = [!q] ++ ([!!q] ++ E (!!!q) (u ++ [false] ++ [false]))
        rw [Bool.not_not,t2]; simp
      · rw [Dw_ff]; simp

/-- **Lemma 2.3(a)**: the table of P(u) is a third of the table of u, with rows and columns
permuted. -/
theorem table (a e b : Bool) (u : List Bool) :
    m (a :: (Pd e u ++ [b])) = 1/3*m ((a == fst e u) :: (u ++ [b == e])) := by
  obtain ⟨s,h,k⟩ := form a e b u
  rw [h,m_E a s (by rw [← h]; simp),k]

lemma m_two (a b : Bool) : m [a,b] = if (a ^^ b) = false then 1/6 else 1/3 := by
  obtain rfl | hb : b = a ∨ b = !a := by cases b <;> cases a <;> simp
  · have := m_E b [true] (by simp [E,val])
    have d : DB.Dw (E b [true]) = [true] := by cases b <;> decide
    rw [d,m_letter] at this
    simp only [Bool.xor_self,ite_true]
    exact this.trans (by norm_num)
  · subst hb
    have := m_E a [false,false] (by simp [E,val])
    have d : DB.Dw (E a [false,false]) = [] := by cases a <;> decide
    rw [d,m_nil] at this
    have e : (a ^^ !a) = true := by cases a <;> rfl
    rw [e]
    exact this.trans (by norm_num)

/-- **Lemma 2.3(c)**, strong words: each row and each column consists of 3⁻ᵏ/6 and 2·3⁻ᵏ/6. -/
theorem strong_table : ∀ p : List Bool, ∃ s : Bool, ∀ a b,
    m (a :: (Mk p ++ [b])) = (1/3)^p.length*(if (a ^^ b) = s then 1/6 else 1/3)
  | [] => ⟨false,fun a b => by simpa [Mk] using m_two a b⟩
  | e :: p => by
    obtain ⟨s,h⟩ := strong_table p
    refine ⟨s ^^ fst e (Mk p) ^^ e,fun a b => ?_⟩
    rw [Mk,table,h,length_cons,pow_succ]
    generalize fst e (Mk p) = q
    have : (((a == q) ^^ (b == e)) = s) ↔ ((a ^^ b) = (s ^^ q ^^ e)) := by
      cases a <;> cases b <;> cases q <;> cases e <;> cases s <;> decide
    rw [ite_congr (propext this) (fun _ => rfl) fun _ => rfl]
    ring

lemma m_three (a b c : Bool) : m [a,c,b] = if a = c ∧ b = c then 0 else 1/6 := by
  obtain rfl | ha : a = c ∨ a = !c := by cases a <;> cases c <;> simp
  · obtain rfl | hb : b = a ∨ b = !a := by cases b <;> cases a <;> simp
    · simp [m_null (no_cube b)]
    · subst hb
      have := m_E a [true,false] (by simp [E,val])
      have d : DB.Dw (E a [true,false]) = [true] := by cases a <;> decide
      rw [d,m_letter] at this
      simp only [Bool.not_eq_self,and_false,ite_false]
      exact this.trans (by norm_num)
  · subst ha
    simp only [Bool.not_eq_self,false_and,ite_false]
    obtain rfl | hb : b = c ∨ b = !c := by cases b <;> cases c <;> simp
    · have := m_E (!b) [false,true] (by simp [E,val])
      have d : DB.Dw (E (!b) [false,true]) = [true] := by cases b <;> decide
      rw [d,m_letter] at this
      have e : E (!b) [false,true] = [!b,b,b] := by cases b <;> rfl
      rw [e] at this
      exact this.trans (by norm_num)
    · subst hb
      have := m_E (!c) [false,false,false] (by simp [E,val])
      have d : DB.Dw (E (!c) [false,false,false]) = [false] := by cases c <;> decide
      rw [d,m_letter] at this
      have e : E (!c) [false,false,false] = [!c,c,!c] := by cases c <;> rfl
      rw [e] at this
      exact this.trans (by norm_num)

/-- **Lemma 2.3(c)**, neutral words: one entry is 0 and the three others are 3⁻ᵏ/6. -/
theorem neutral_table (c : Bool) : ∀ p : List Bool, ∃ a0 b0 : Bool, ∀ a b,
    m (a :: (Jt [c] p ++ [b])) = if a = a0 ∧ b = b0 then 0 else (1/3)^p.length*(1/6)
  | [] => ⟨c,c,fun a b => by simpa [Jt] using m_three a b c⟩
  | e :: p => by
    obtain ⟨a0,b0,h⟩ := neutral_table c p
    refine ⟨a0 == fst e (Jt [c] p),b0 == e,fun a b => ?_⟩
    rw [Jt,table,h,length_cons,pow_succ]
    generalize fst e (Jt [c] p) = q
    have : ((a == q) = a0 ∧ (b == e) = b0) ↔ (a = (a0 == q) ∧ b = (b0 == e)) := by
      cases a <;> cases b <;> cases q <;> cases e <;> cases a0 <;> cases b0 <;> decide
    rw [ite_congr (propext this) (fun _ => rfl) fun _ => rfl,mul_ite,mul_zero]
    congr 1
    ring

/-- v is left special among the smooth words. -/
def Ls (v : List Bool) : Prop := ∀ z, DB.Smooth (z :: v)

/-- The bispecial words. -/
def Bi (v : List Bool) : Prop := R v ∧ Ls v

/-- The strong words, the union of the sets 𝒯ₖ(ε). -/
def Str : Set (List Bool) := {v | ∃ p, Mk p = v}
/-- The neutral words, the union of the sets 𝒯ₖ(1) and 𝒯ₖ(2). -/
def Neu : Set (List Bool) := {v | ∃ c p, Jt [c] p = v}

lemma R_Pd (e : Bool) (u : List Bool) : R (Pd e u) ↔ R u := by
  rw [Pd_eq]
  have := R_single (e ^^ u.length.bodd) u
  rwa [show ((e ^^ u.length.bodd) ^^ u.length.bodd) = e by
    cases e <;> cases u.length.bodd <;> rfl] at this

lemma left_form (z e : Bool) (u : List Bool) :
    DB.Smooth (z :: Pd e u) ↔ DB.Smooth ((z == fst e u) :: u) := by
  have hq : (!fst e u ^^ u.length.bodd) = e := by
    rw [fst]; cases e <;> cases u.length.bodd <;> rfl
  rw [Pd_fst]
  generalize fst e u = q at hq ⊢
  have t : E (!q) (u ++ [false]) = E (!q) u ++ [e] := by rw [E_append,hq]; rfl
  obtain rfl | h : z = q ∨ z = !q := by cases z <;> cases q <;> simp
  · have : z :: z :: (E (!z) u ++ [e]) = E z (true :: (u ++ [false])) := by rw [E,t]; rfl
    rw [this,smooth_E_iff,Dw_tf]; simp
  · subst h
    have : (!q) :: q :: (E (!q) u ++ [e]) = E (!q) (false :: (false :: u ++ [false])) := by
      rw [E,cons_append,E,Bool.not_not,t]; rfl
    rw [this,smooth_E_iff,Dw_ff]; simp

lemma Ls_Pd (e : Bool) (u : List Bool) : Ls (Pd e u) ↔ Ls u := by
  constructor
  · intro h z
    have := (left_form (z == fst e u) e u).1 (h _)
    rwa [show ((z == fst e u) == fst e u) = z by cases z <;> cases fst e u <;> rfl] at this
  · exact fun h z => (left_form z e u).2 (h _)

lemma Bi_Pd (e : Bool) (u : List Bool) : Bi (Pd e u) ↔ Bi u := and_congr (R_Pd e u) (Ls_Pd e u)

lemma Ls_nil : Ls [] := fun z => by
  cases z <;> exact DB.smooth_of_iter 1 (by decide) (by decide)

lemma Ls_one (c : Bool) : Ls [c] := fun z => R_one z c

lemma Bi_Jt {t : List Bool} (h : Bi t) : ∀ p, Bi (Jt t p)
  | [] => h
  | e :: p => (Bi_Pd e _).2 (Bi_Jt h p)

lemma Jt_nil : ∀ p, Jt [] p = Mk p
  | [] => rfl
  | e :: p => by rw [Jt,Mk,Jt_nil p]

lemma Bi_Mk (p : List Bool) : Bi (Mk p) := Jt_nil p ▸ Bi_Jt ⟨R_nil,Ls_nil⟩ p
lemma Bi_Jone (c : Bool) (p : List Bool) : Bi (Jt [c] p) := Bi_Jt ⟨R_one c,Ls_one c⟩ p

/-- Undoing one padded expansion. -/
lemma undo (h : Bi v) : v = [] ∨ (∃ c, v = [c]) ∨ ∃ e u, v = Pd e u := by
  rcases eq_or_ne v [] with h0 | hv
  · exact Or.inl h0
  right
  have sv : DB.Smooth v := DB.smooth_prefix (prefix_append v _) (h.1 true)
  obtain ⟨x,w,c,e,hx⟩ := split_runs v hv (smooth_nt v sv) fun r z e => by
    have := h.1; rw [e] at this; exact not_R_cc z this
  rcases hx with rfl | ⟨rfl,rfl | ⟨w',rfl⟩⟩
  · refine Or.inr ⟨c ^^ w.length.bodd,w,?_⟩
    rw [Pd_eq,show ((c ^^ w.length.bodd) ^^ w.length.bodd) = c by
      cases c <;> cases w.length.bodd <;> rfl,e]; simp
  · exact Or.inl ⟨c,by rw [e]; simp [E]⟩
  · have := h.2 c
    rw [e] at this
    exact absurd this (triple_left c _)

/-- **Lemma 2.3(b)**: the bispecial words are the strong and the neutral ones. -/
theorem bispecial : ∀ (N : ℕ) (v : List Bool), v.length ≤ N → (Bi v ↔ v ∈ Str ∪ Neu)
  | N,v,hN => by
    constructor
    · intro h
      rcases undo h with rfl | ⟨c,rfl⟩ | ⟨e,u,rfl⟩
      · exact Or.inl ⟨[],rfl⟩
      · exact Or.inr ⟨c,[],rfl⟩
      · have lu := length_Pd e u
        have := length_le_valsum u
        match N with
        | 0 => omega
        | N+1 =>
          rcases (bispecial N u (by omega)).1 ((Bi_Pd e u).1 h) with ⟨p,rfl⟩ | ⟨c,p,rfl⟩
          · exact Or.inl ⟨e :: p,rfl⟩
          · exact Or.inr ⟨c,e :: p,rfl⟩
    · rintro (⟨p,rfl⟩ | ⟨c,p,rfl⟩)
      · exact Bi_Mk p
      · exact Bi_Jone c p

lemma bi_iff : Bi v ↔ v ∈ Str ∨ v ∈ Neu := bispecial _ v le_rfl

/-- The union in Lemma 2.3(b) is disjoint and each word has one description, so the set 𝒯ₖ(t) has
2ᵏ elements. -/
theorem Jt_inj : ∀ {s t : List Bool}, s.length ≤ 1 → t.length ≤ 1 → ∀ p q : List Bool,
    Jt s p = Jt t q → s = t ∧ p = q
  | _,_,_,_,[],[],h => ⟨h,rfl⟩
  | s,t,hs,_,[],e :: q,h => by
    have := congrArg length h
    simp only [Jt,length_Pd] at this; omega
  | s,t,_,ht,e :: p,[],h => by
    have := congrArg length h
    simp only [Jt,length_Pd] at this; omega
  | s,t,hs,ht,e :: p,f :: q,h => by
    obtain ⟨rfl,k⟩ := Pd_inj h
    obtain ⟨h1,rfl⟩ := Jt_inj hs ht p q k
    exact ⟨h1,rfl⟩

lemma card_level (t : List Bool) (ht : t.length ≤ 1) (k : ℕ) :
    (Jt t '' {p | p.length = k}).ncard = 2^k := by
  rw [Set.ncard_image_of_injective _ fun p q h => (Jt_inj ht ht p q h).2]
  have : {p : List Bool | p.length = k} = Set.range (fun f : Fin k → Bool => ofFn f) := by
    ext p
    constructor
    · rintro rfl; exact ⟨p.get,ofFn_get p⟩
    · rintro ⟨f,rfl⟩; exact length_ofFn
  rw [this,← Set.image_univ,Set.ncard_image_of_injective _ ofFn_injective,Set.ncard_univ]
  simp

/-- Both next letters have the same mass. -/
def Fair (v : List Bool) : Prop := m (v ++ [true]) = m (v ++ [false])
/-- The odds of the next letter are ⅔, ⅓. -/
def Odd12 (v : List Bool) : Prop := ∃ z, m (v ++ [z]) = 2*m (v ++ [!z])

lemma R_pos (h : R v) (z : Bool) : 0 < m (v ++ [z]) := m_pos (h z)

lemma not_both (h : R v) (f : Fair v) (g : Odd12 v) : False := by
  obtain ⟨z,g⟩ := g
  have a := R_pos h true
  unfold Fair at f
  cases z
  · change m (v ++ [false]) = 2*m (v ++ [true]) at g; linarith
  · change m (v ++ [true]) = 2*m (v ++ [false]) at g; linarith

lemma strong_fair (p : List Bool) : Fair (Mk p) := by
  obtain ⟨s,h⟩ := strong_table p
  rw [Fair,m_left,m_left (Mk p ++ [false]),h,h,h,h]
  cases s <;> simp <;> ring

lemma neutral_odd (c : Bool) (p : List Bool) : Odd12 (Jt [c] p) := by
  obtain ⟨a0,b0,h⟩ := neutral_table c p
  refine ⟨!b0,?_⟩
  rw [m_left,m_left (Jt [c] p ++ [!!b0]),h,h,h,h]
  cases a0 <;> cases b0 <;> simp <;> ring

lemma after_strong (a : Bool) (p : List Bool) : Odd12 (a :: Mk p) := by
  obtain ⟨s,h⟩ := strong_table p
  refine ⟨!(a ^^ s),?_⟩
  rw [cons_append,cons_append,h,h]
  cases a <;> cases s <;> simp <;> ring

lemma after_neutral {c : Bool} {p : List Bool} (r : R (a :: Jt [c] p)) : Fair (a :: Jt [c] p) := by
  obtain ⟨a0,b0,h⟩ := neutral_table c p
  have k := R_pos r b0
  rw [cons_append,h] at k
  have : a ≠ a0 := fun e => by simp [e] at k
  rw [Fair,cons_append,cons_append,h,h]
  simp [this]

lemma after_plain (r : R (a :: v)) (h : ¬ Ls v) (z : Bool) :
    m (a :: v ++ [z]) = m (v ++ [z]) := by
  have s : ¬ DB.Smooth ((!a) :: v) := fun k => h fun x => by
    have : DB.Smooth (a :: v) := DB.smooth_prefix (prefix_append _ _) (r true)
    obtain rfl | hx : x = a ∨ x = !a := by cases x <;> cases a <;> simp
    · exact this
    · exact hx ▸ k
  have o : m ((!a) :: (v ++ [z])) = 0 :=
    m_null fun k => s (DB.smooth_prefix (prefix_append ((!a) :: v) [z]) k)
  rw [m_left (v ++ [z])]
  cases a
  · change m (true :: (v ++ [z])) = 0 at o; rw [o,zero_add]; rfl
  · change m (false :: (v ++ [z])) = 0 at o; rw [o,add_zero]; rfl

open Classical in
/-- The number of bispecial proper suffixes. -/
noncomputable def nb : List Bool → ℕ
  | [] => 0
  | _ :: v => nb v+if Bi v then 1 else 0

/-- **Theorem 3.2(1), (3)**: the next letter of a right-special word has odds ½, ½ or ⅓, ⅔, and the
first case holds if and only if the number of bispecial proper suffixes is even. -/
theorem odds : ∀ v, R v → (Even (nb v) → Fair v) ∧ (¬ Even (nb v) → Odd12 v)
  | [],_ => ⟨fun _ => strong_fair [],fun h => absurd (by simp [nb]) h⟩
  | a :: v,r => by
    obtain ⟨i,j⟩ := odds v (R_tail r)
    by_cases b : Bi v
    · have e : Even (nb (a :: v)) ↔ ¬ Even (nb v) := by
        rw [nb,ite_eq_left b,Nat.even_add_one]
      rw [e,not_not]
      rcases bi_iff.1 b with ⟨p,rfl⟩ | ⟨c,p,rfl⟩
      · refine ⟨fun k => (not_both (R_tail r) (strong_fair p) (j k)).elim,fun _ => after_strong a p⟩
      · exact ⟨fun _ => after_neutral r,fun k => (not_both (R_tail r) (i k) (neutral_odd c p)).elim⟩
    · have e : nb (a :: v) = nb v := by rw [nb,ite_eq_right b,add_zero]
      have l : ¬ Ls v := fun l => b ⟨R_tail r,l⟩
      rw [e]
      refine ⟨fun k => ?_,fun k => ?_⟩
      · rw [Fair,after_plain r l,after_plain r l]; exact i k
      · obtain ⟨z,h⟩ := j k
        exact ⟨z,by rw [after_plain r l,after_plain r l]; exact h⟩

theorem fair_iff (h : R v) : Fair v ↔ Even (nb v) :=
  ⟨fun f => by by_contra k; exact not_both h f ((odds v h).2 k),(odds v h).1⟩

/-- **Theorem 3.2(2)**: the i-th bispecial suffix (from 0, by length) is strong for even i and
neutral for odd i. -/
theorem alternate (h : Bi v) : (v ∈ Str ↔ Even (nb v)) ∧ (v ∈ Neu ↔ ¬ Even (nb v)) := by
  rw [← fair_iff h.1]
  have s : v ∈ Str → Fair v := by rintro ⟨p,rfl⟩; exact strong_fair p
  have t : v ∈ Neu → ¬ Fair v := by
    rintro ⟨c,p,rfl⟩ f; exact not_both h.1 f (neutral_odd c p)
  have := bi_iff.1 h
  tauto

#print axioms table
#print axioms strong_table
#print axioms neutral_table
#print axioms bispecial
#print axioms card_level
#print axioms odds
#print axioms alternate
end Kol.Dk
