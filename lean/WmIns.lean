import WmLev

/-!
# structure/self-reading-model, Section 3: the boundaries of the next level (Lemma 2)

`fill`: a set of even numbers with gaps ≥ m can be completed to gaps between m and 2m. `next_F`: the
boundaries of the next level; at the end of a round all targets of the round are captured.
-/

namespace Kol.Wm

/-- Fill the gaps by pieces of the even length m. -/
lemma fill {F0 : ℕ → Prop} {N M m : ℕ} (hN : F0 N) (hM : F0 M) (m0 : 0 < m) (me : m.bodd = false)
    (ev : ∀ b, F0 b → N ≤ b → b ≤ M → b.bodd = false)
    (gap : ∀ b b', Nx F0 b b' → N ≤ b → b' ≤ M → b+m ≤ b') :
    ∃ F : ℕ → Prop, (∀ b, F0 b → F b) ∧ (∀ b, F b → N ≤ b → b ≤ M → b.bodd = false) ∧
      ∀ b b', Nx F b b' → N ≤ b → b' ≤ M → b+m ≤ b' ∧ b' ≤ b+2*m := by
  set F : ℕ → Prop := fun y => F0 y ∨ ∃ c c' i, Nx F0 c c' ∧ y = c+i*m ∧ y+m ≤ c' with f
  have me' : ∀ i, (i*m).bodd = false := fun i => by rw [Nat.bodd_mul,me,Bool.and_false]
  refine ⟨F,fun b hb => Or.inl hb,?_,?_⟩
  · rintro b (hb | ⟨c,c',i,h,rfl,h'⟩) h1 h2
    · exact ev b hb h1 h2
    · by_cases k : N ≤ c
      · rw [Nat.bodd_add,me',ev c h.1 k (by omega)]; rfl
      · exact absurd hN (h.2.2.2 N (by omega) (by omega))
  · intro b b' h h1 h2
    obtain ⟨c,c',k,k1,k2,k3,k4⟩ := exists_nx hN hM h1 (show b < M by have := h.2.2.1; omega)
    -- b is c + i m
    obtain ⟨i,hi,hi'⟩ : ∃ i, b = c+i*m ∧ b+m ≤ c' := by
      rcases h.1 with hb | ⟨d,d',i,g,rfl,g'⟩
      · have : b = c := by
          by_contra e
          exact k.2.2.2 b (by omega) k3 hb
        exact ⟨0,by omega,by rw [this]; exact gap c c' k k1 k4⟩
      · obtain ⟨rfl,rfl⟩ := g.unique k (z := d+i*m) (by omega) (by omega) k2 k3
        exact ⟨i,rfl,g'⟩
    have hle : b' ≤ c' := by
      by_contra n
      exact h.2.2.2 c' k3 (by omega) (Or.inl k.2.1)
    have lower : b+m ≤ b' := by
      rcases h.2.1 with hb | ⟨d,d',e,g,e1,e2⟩
      · have : b' = c' := by
          by_contra n
          exact k.2.2.2 b' (by have := h.2.2.1; omega) (by omega) hb
        omega
      · have hlt := h.2.2.1
        rcases hle.eq_or_lt with ee | ee
        · rw [ee]; exact hi'
        obtain ⟨rfl,rfl⟩ := g.unique k (z := b') (by omega) (by omega) (by omega) (by omega)
        have : i < e := by
          by_contra n
          have := Nat.mul_le_mul_right m (show e ≤ i by omega)
          omega
        have := Nat.mul_le_mul_right m (show i+1 ≤ e by omega)
        rw [Nat.add_mul,one_mul] at this
        omega
    refine ⟨lower,?_⟩
    by_contra n
    refine h.2.2.2 (b+m) (by omega) (by omega) (Or.inr ⟨c,c',i+1,k,?_,by omega⟩)
    rw [Nat.add_mul,one_mul]; omega

variable {p : Par} {X : St} {n : ℕ}

lemma mm_even (q : ℕ) : (mm p q).bodd = false := by simp [mm]

lemma hh_ge (q : ℕ) : 3 ≤ hh p q := by
  have : 1 ≤ Nat.clog 2 (4*mm p (q+1)) := Nat.clog_pos (by norm_num) (by have := mm_ge (p := p) (q+1); omega)
  unfold hh; omega

lemma hh_grow (q : ℕ) : 3^(hh p q-2)*(4*mm p (q+1)) ≤ 4^(hh p q-2) := by
  have : hh p q-2 = 3*Nat.clog 2 (4*mm p (q+1)) := by unfold hh; omega
  rw [this,pow_mul,pow_mul]
  set c := Nat.clog 2 (4*mm p (q+1))
  have h := Nat.le_pow_clog (b := 2) (by norm_num) (4*mm p (q+1))
  calc (3^3)^c*(4*mm p (q+1)) ≤ (3^3)^c*2^c := Nat.mul_le_mul_left _ h
    _ = (3^3*2)^c := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by norm_num) c

section
variable (h : Pre p X n)
include h

/-- The sizes of the blocks of level j. -/
lemma Pre.size {j b b' : ℕ} (hj : j ≤ n) (k : Nx X.B b b') (h1 : A X.W j ≤ b) (h2 : b' ≤ A X.W (j+1)) :
    b+mm p (rd p j) ≤ b' ∧ b' ≤ b+2*mm p (rd p j)*2^(j-J p (rd p j)) := by
  rcases j with _ | j
  · rw [zero_add,h.1.A1] at h2
    have h1 : 256 ≤ b := h1
    have e : rd p 0 = 0 := rfl
    have l := k.2.2.1
    have : b = 256 ∧ b' = 384 := by
      have a := (h.1.b b (by omega)).1 k.1
      have c := (h.1.b b' (by omega)).1 k.2.1
      omega
    rw [this.1,this.2,e]
    have m : mm p 0 = 128 := by simp [mm]
    rw [m]; norm_num [J]
  · exact (h.2 j (by omega)).sz b b' k h1 h2

/-- Inside a round all boundaries are images of the boundaries of its first level. -/
lemma Pre.anc {a : ℕ} (i : ℕ) (hi : a+i ≤ n) (no : ∀ j, a < j → j ≤ a+i → J p (rd p j) ≠ j) {b : ℕ}
    (hb : X.B b) (h1 : A X.W (a+i) ≤ b) (h2 : b ≤ A X.W (a+i+1)) :
    ∃ c, X.B c ∧ A X.W a ≤ c ∧ c ≤ A X.W (a+1) ∧ it X.W i c = b := by
  induction i generalizing b with
  | zero => exact ⟨b,hb,h1,h2,rfl⟩
  | succ i ih =>
    obtain ⟨c,c1,c2,c3,c4⟩ := (h.2 (a+i) (by omega)).ni (no _ (by omega) (by omega)) b hb h1 h2
    obtain ⟨e,e1,e2,e3,e4⟩ := ih (by omega) (fun j j1 j2 => no j j1 (by omega)) c1 c2 c3
    exact ⟨e,e1,e2,e3,by rw [it_succ,e4,c4]⟩

/-- The points of a round: the boundaries, and the targets that are not captured. -/
def Pts (X : St) (T : ℕ → Prop) (u : ℕ) : Prop := X.B u ∨ T u ∧ ¬ Cpt X.B u

/-- The first two steps bring all distances to at least 3. -/
lemma Pre.two_steps {a u u' : ℕ} {T : ℕ → Prop} (ha : a+2 ≤ n)
    (T3 : ∀ x y, T x → T y → x < y → x+3 ≤ y) (hu : Pts X T u) (hu' : Pts X T u')
    (r1 : A X.W a ≤ u) (r2 : u' ≤ A X.W (a+1)) (l : u < u') : it X.W 2 u+3 ≤ it X.W 2 u' := by
  have m1 := A_mono X.W (show a+1 ≤ n+1 by omega)
  have g := A_ge X.W a
  have fin : PW X.W u+3 ≤ PW X.W u' → it X.W 2 u+3 ≤ it X.W 2 u' := fun k => by
    have := (PW_grow (W := X.W) (show PW X.W u ≤ PW X.W u' by omega)).1
    change PW X.W (PW X.W u)+3 ≤ PW X.W (PW X.W u'); omega
  rcases hu with hb | ⟨hT,nc⟩
  · -- a boundary on the left
    have o := h.even hb (by omega)
    have l2 : u+2 ≤ u' := by
      by_contra f
      have e : u' = u+1 := by omega
      rcases hu' with hb' | ⟨_,nc'⟩
      · have := h.even hb' (by omega)
        rw [e,Nat.bodd_succ,o] at this; simp at this
      · exact nc' (Or.inr ⟨u,hb,e⟩)
    apply fin
    obtain ⟨w1,w2⟩ := h.after hb (by omega)
    have e : PW X.W (u+2) = PW X.W u+3 := by
      rw [show u+2 = u+1+1 by ring,PW_succ,PW_succ,w1,w2]; rfl
    rw [← e]; exact PW_strict.monotone l2
  · rcases hu' with hb' | ⟨hT',-⟩
    · -- a boundary on the right
      obtain ⟨w1,w2⟩ := h.before hb' (by omega) (by omega)
      have e1 : PW X.W u' = PW X.W (u'-1)+2 := by
        conv_lhs => rw [show u' = u'-1+1 by omega]
        rw [PW_succ,w1]; rfl
      have s1 : PW X.W u+2 ≤ PW X.W u' := by
        rw [e1]; have := PW_strict.monotone (f := PW X.W) (show u ≤ u'-1 by omega); omega
      have B' := (h.2 a (by omega)).im u' hb' (by omega) r2
      have r3 : PW X.W u' ≤ A X.W (a+2) := by
        rw [A_succ]; exact PW_strict.monotone r2
      have m2 := A_mono X.W (show a+2 ≤ n+1 by omega)
      have := le_PW (W := X.W) u'
      obtain ⟨v1,v2⟩ := h.before B' (by omega) (by omega)
      change PW X.W (PW X.W u)+3 ≤ PW X.W (PW X.W u')
      set w := PW X.W u'
      have e2 : PW X.W w = PW X.W (w-2)+4 := by
        conv_lhs => rw [show w = w-2+1+1 by omega]
        rw [PW_succ,PW_succ,show w-2+1 = w-1 by omega,v1,v2]; rfl
      rw [e2]; have := PW_strict.monotone (f := PW X.W) (show PW X.W u ≤ w-2 by omega); omega
    · apply fin
      have := T3 u u' hT hT' l
      have := (PW_grow (W := X.W) (show u ≤ u' by omega)).1
      omega

/-- After a round the distances are at least 4m+2. -/
lemma Pre.spread {q a u u' : ℕ} {T : ℕ → Prop} (ha : a+hh p q = n+1)
    (T3 : ∀ x y, T x → T y → x < y → x+3 ≤ y) (hu : Pts X T u) (hu' : Pts X T u')
    (r1 : A X.W a ≤ u) (r2 : u' ≤ A X.W (a+1)) (l : u < u') :
    it X.W (hh p q) u+(4*mm p (q+1)+2) ≤ it X.W (hh p q) u' := by
  have h3 := hh_ge (p := p) q
  have s := h.two_steps (by omega) T3 hu hu' r1 r2 l
  have g := grow_it h.noTr (p := it X.W 2 u) (q := it X.W 2 u') (g := 1) (by omega) (hh p q-2)
    (fun j hj => by
      rw [← it_add]
      refine ((it_strict _).monotone r2).trans ?_
      rw [← A_add]; exact A_mono _ (by omega))
  rw [← it_add,← it_add,show hh p q-2+2 = hh p q by omega] at g
  have k := hh_grow (p := p) q
  have : 3^(hh p q-2)*(4*mm p (q+1)+2) ≤ 3^(hh p q-2)*(it X.W (hh p q) u'-it X.W (hh p q) u) := by
    rw [Nat.mul_add]; omega
  have := Nat.le_of_mul_le_mul_left this (by positivity)
  have := it_strict (W := X.W) (hh p q) l
  omega

/-- Section 3, Lemma 2: the boundaries of the next level. -/
theorem Pre.next_F : ∃ F : ℕ → Prop, F (A X.W (n+1)) ∧ F (A X.W (n+2)) ∧
    (∀ b, F b → A X.W (n+1) ≤ b → b ≤ A X.W (n+2) → b.bodd = false) ∧
    (∀ b, X.B b → A X.W n ≤ b → b ≤ A X.W (n+1) → F (PW X.W b)) ∧
    (∀ b b', Nx F b b' → A X.W (n+1) ≤ b → b' ≤ A X.W (n+2) → b+mm p (rd p (n+1)) ≤ b' ∧
      b' ≤ b+2*mm p (rd p (n+1))*2^(n+1-J p (rd p (n+1)))) ∧
    (J p (rd p (n+1)) ≠ n+1 → ∀ b, F b → A X.W (n+1) ≤ b → b ≤ A X.W (n+2) →
      ∃ a, X.B a ∧ A X.W n ≤ a ∧ a ≤ A X.W (n+1) ∧ PW X.W a = b) ∧
    ∀ q, n+1 = J p (q+1) → ∀ x, A X.W (J p (3*(q/3))) ≤ x → x < A X.W (J p (3*(q/3))+1) →
      x%3 = q%3 → Cpt F (it X.W (n+1-J p (3*(q/3))) x) := by
  by_cases c : J p (rd p (n+1)) = n+1
  swap
  · -- inside a round
    obtain ⟨r1,r2⟩ := rd_spec p (n+1)
    have re : rd p n = rd p (n+1) := rd_unique p (by omega) (by omega)
    refine ⟨fun b => ∃ a, X.B a ∧ A X.W n ≤ a ∧ a ≤ A X.W (n+1) ∧ PW X.W a = b,?_,?_,?_,?_,?_,?_,?_⟩
    · exact ⟨_,h.bA (by omega),le_rfl,A_mono _ (by omega),(A_succ _ _).symm⟩
    · exact ⟨_,h.bA (by omega),A_mono _ (by omega),le_rfl,(A_succ _ _).symm⟩
    · rintro b ⟨a,a1,a2,a3,rfl⟩ - -
      exact h.sum_even a1 a3
    · exact fun b b1 b2 b3 => ⟨b,b1,b2,b3,rfl⟩
    · rintro _ _ ⟨⟨a,a1,a2,a3,rfl⟩,⟨a',b1,b2,b3,rfl⟩,k1,k2⟩ - -
      have l := PW_strict.lt_iff_lt.1 k1
      have k : Nx X.B a a' := ⟨a1,b1,l,fun d d1 d2 hd =>
        k2 _ (PW_strict d1) (PW_strict d2) ⟨d,hd,by omega,by omega,rfl⟩⟩
      have s := h.size le_rfl k a2 b3
      rw [re] at s
      have g := PW_grow (W := X.W) l.le
      rw [show n+1-J p (rd p (n+1)) = n-J p (rd p (n+1))+1 by omega,pow_succ]
      generalize 2^(n-J p (rd p (n+1))) = t at s
      have : 2*mm p (rd p (n+1))*(t*2) = 2*(2*mm p (rd p (n+1))*t) := by ring
      rw [this]; omega
    · exact fun _ b hb _ _ => hb
    · intro q hq
      exact absurd (by rw [rd_unique p (q := q+1) hq.symm.le (by rw [hq]; exact J_lt p _),hq]) c
  · -- the end of the round q
    obtain ⟨q,hq⟩ : ∃ q, rd p (n+1) = q+1 := by
      rcases e : rd p (n+1) with _ | q
      · rw [e] at c; simp [J] at c
      · exact ⟨q,rfl⟩
    rw [hq] at c ⊢
    have ha : J p q+hh p q = n+1 := c
    have h3 := hh_ge (p := p) q
    set a := J p q with adef
    set s := J p (3*(q/3)) with sdef
    have sa : s ≤ a := (J_strict p).monotone (by omega)
    set T : ℕ → Prop := fun u => ∃ x, A X.W s ≤ x ∧ x < A X.W (s+1) ∧ x%3 = q%3 ∧ u = it X.W (a-s) x with tdef
    have T3 : ∀ x y, T x → T y → x < y → x+3 ≤ y := by
      rintro _ _ ⟨x,x1,x2,x3,rfl⟩ ⟨y,y1,y2,y3,rfl⟩ l
      have l := (it_strict _).lt_iff_lt.1 l
      have := (it_dist (W := X.W) l.le (a-s)).1
      omega
    set Q : ℕ → Prop := fun u => Pts X T u ∧ A X.W a ≤ u ∧ u ≤ A X.W (a+1) with qdef
    set F0 : ℕ → Prop := fun z => ∃ u, Q u ∧ z = 2*(it X.W (hh p q) u/2) with fdef
    have ib : ∀ u, X.B u → A X.W a ≤ u → u ≤ A X.W (a+1) → F0 (it X.W (hh p q) u) := fun u hu u1 u2 => by
      refine ⟨u,⟨Or.inl hu,u1,u2⟩,?_⟩
      have : (it X.W (hh p q) u).bodd = false := by
        rw [show hh p q = hh p q-1+1 by omega,it_succ]
        have e : ∀ i, a+i ≤ n → X.B (it X.W i u) ∧ A X.W (a+i) ≤ it X.W i u ∧ it X.W i u ≤ A X.W (a+i+1) := by
          intro i
          induction i with
          | zero => intro _; exact ⟨hu,u1,u2⟩
          | succ i ih =>
            intro hi
            obtain ⟨b1,b2,b3⟩ := ih (by omega)
            rw [it_succ]
            refine ⟨(h.2 (a+i) (by omega)).im _ b1 b2 b3,?_,?_⟩
            · rw [← add_assoc,A_succ]; exact PW_strict.monotone b2
            · rw [show a+(i+1)+1 = a+i+1+1 by ring,A_succ _ (a+i+1)]; exact PW_strict.monotone b3
        obtain ⟨b1,b2,b3⟩ := e (hh p q-1) (by omega)
        exact h.sum_even b1 (b3.trans (A_mono _ (by omega)))
      have := Nat.mod_two_of_bodd (it X.W (hh p q) u)
      rw [‹(it X.W (hh p q) u).bodd = false›] at this
      have : it X.W (hh p q) u%2 = 0 := this
      omega
    have F0N : F0 (A X.W (n+1)) := by
      rw [← ha,add_comm,A_add]; exact ib _ (h.bA (by omega)) le_rfl (A_mono _ (by omega))
    have F0M : F0 (A X.W (n+2)) := by
      rw [show n+2 = hh p q+(a+1) by omega,A_add]
      exact ib _ (h.bA (by omega)) (A_mono _ (by omega)) le_rfl
    have m0 := mm_ge (p := p) (q+1)
    obtain ⟨F,f1,f2,f3⟩ := fill (m := mm p (q+1)) F0N F0M (by omega) (mm_even _)
      (by rintro b ⟨u,-,rfl⟩ - -; simp)
      (by
        rintro _ _ ⟨⟨u,⟨u1,u2,u3⟩,rfl⟩,⟨v,⟨v1,v2,v3⟩,rfl⟩,k,-⟩ - -
        have l : u < v := by
          by_contra f
          have := (it_strict (W := X.W) (hh p q)).monotone (show v ≤ u by omega)
          omega
        have := h.spread ha T3 u1 v1 u2 v3 l
        omega)
    have im : ∀ b, X.B b → A X.W n ≤ b → b ≤ A X.W (n+1) → F (PW X.W b) := by
      intro b hb b1 b2
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show a ≤ n by omega)
      obtain ⟨c,c1,c2,c3,c4⟩ := h.anc (a := a) i hi.symm.le (fun j j1 j2 e => by
        have hj : rd p j = q := rd_unique p j1.le (by change j < a+hh p q; omega)
        rw [hj] at e; omega) hb (by rw [← hi]; exact b1) (by rw [← hi]; exact b2)
      apply f1
      rw [← c4,← it_succ,show i+1 = hh p q by omega]
      exact ib c c1 c2 c3
    refine ⟨F,f1 _ F0N,f1 _ F0M,f2,im,?_,?_,?_⟩
    · intro b b' k b1 b2
      have := f3 b b' k b1 b2
      rw [show n+1-J p (q+1) = 0 by omega,pow_zero,mul_one]; exact this
    · intro f; exact absurd c f
    · intro q' hq' x x1 x2 x3
      have : q' = q := by
        have := (J_strict p).injective (show J p (q'+1) = J p (q+1) by omega)
        omega
      subst this
      change Cpt F (it X.W (n+1-s) x)
      obtain ⟨g1,g2⟩ := it_range x1 x2 (a-s)
      rw [show s+(a-s) = a by omega] at g1 g2
      by_cases cc : Cpt X.B (it X.W (a-s) x)
      · have e := h.cpt_it g1 g2 cc (hh p q'-1) (by omega)
        obtain ⟨g3,g4⟩ := it_range g1 g2 (hh p q'-1)
        rw [show a+(hh p q'-1) = n by omega] at g3 g4
        have := h.cpt_step' le_rfl im g3 g4 e
        rwa [← it_succ,← it_add,show hh p q'-1+1+(a-s) = n+1-s by omega] at this
      · have : F0 (2*(it X.W (n+1-s) x/2)) :=
          ⟨it X.W (a-s) x,⟨Or.inr ⟨⟨x,x1,x2,x3,rfl⟩,cc⟩,g1,g2.le⟩,by
            rw [← it_add,show hh p q'+(a-s) = n+1-s by omega]⟩
        have := f1 _ this
        rcases Nat.mod_two_eq_zero_or_one (it X.W (n+1-s) x) with o | o
        · exact Or.inl (by rwa [show 2*(it X.W (n+1-s) x/2) = it X.W (n+1-s) x by omega] at this)
        · exact Or.inr ⟨_,this,by omega⟩

end

end Kol.Wm
