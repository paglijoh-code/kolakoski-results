import FcCode

/-! results/structure/finite-covers, Lemma 2: if q = p+1, then the extension graphs of all words of
X_{p,q} are connected. A word is given by a window [a,b) of a member of X. -/
namespace Kol.Fc
open Kol.Oa (vl vl_pos)

variable {p q : ℕ} {s s' : ℤ → ℤ} {c c' : Bool} {x x' y y' : Row} {i j k t a b m : ℤ}

section
variable (hp : 1 ≤ p) (hq : p < q)
include hp hq

/-- Members of X have expansions with every colour and every place of a run start. -/
lemma mk_exp (hy : y ∈ X p q) (c : Bool) (t : ℤ) : ∃ x ∈ X p q, ∃ s, s 0 = t ∧ Dat p q s c y x := by
  have h := (dat_lf hp hq c 0 y).move (-t)
  exact ⟨_,X_exp hy ⟨_,_,h⟩,_,by rw [st_zero]; simp,h⟩

lemma X_at (c : Bool) (t : ℤ) : ∃ y ∈ X p q, y t = c := by
  obtain ⟨⟨y,hy⟩⟩ := X_nonempty hp hq
  obtain ⟨r,hr⟩ := X_both hp hq hy c
  exact ⟨sh (r-t) y,X_sh hy _,by simp only [sh]; rwa [add_sub_cancel]⟩

/-- A constant stretch lies in one run. -/
lemma Dat.stretch (h : Dat p q s c y x) (_ : a < b) (e : ∀ t, a ≤ t → t < b → x t = x a) :
    ∃ i, s i ≤ a ∧ b ≤ s (i+1) := by
  obtain ⟨i,h1,h2⟩ := locate (h.step hp hq) a
  refine ⟨i,h1,?_⟩
  by_contra g
  refine h.cut hp hq (i+1) ?_
  rw [e (s (i+1)) (by omega) (by omega),e (s (i+1)-1) (by omega) (by omega)]

omit hp in
lemma vl_le (b : Bool) : vl p q b ≤ q := by cases b <;> simp [vl]; omega

lemma stretch_le (hx : x ∈ X p q) (l : a < b) (e : ∀ t, a ≤ t → t < b → x t = x a) : b-a ≤ q := by
  obtain ⟨y,-,s,c,h⟩ := hx 1
  obtain ⟨i,h1,h2⟩ := h.stretch hp hq l e
  have := h.1 i
  have := vl_le hq (y i)
  omega

/-- The length of a complete run is a letter. -/
lemma full_run (hx : x ∈ X p q) (l : a < b) (e : ∀ t, a ≤ t → t < b → x t = x a)
    (h1 : x (a-1) ≠ x a) (h2 : x b ≠ x a) : b-a = p ∨ b-a = q := by
  obtain ⟨y,-,s,c,h⟩ := hx 1
  obtain ⟨i,i1,i2⟩ := h.stretch hp hq l e
  obtain ⟨j,hj⟩ := h.exists_cut hp hq h1
  have a1 : s i = a := by
    rcases i1.lt_or_eq with g | g
    · exact absurd (h.mid g (by omega)) h1
    · exact g
  have a2 : s (i+1) = b := by
    rcases i2.lt_or_eq with g | g
    · have := h.2 i b (by omega) g
      rw [this,← a1,h.at hp hq] at h2
      exact absurd rfl h2
    · exact g.symm
  have := h.1 i
  cases g : y i <;> rw [g] at this <;> simp only [vl] at this
  · left; simp at this; omega
  · right; simp at this; omega

/-- Every stretch of length at most q occurs, with each letter. -/
lemma exists_stretch (c : Bool) (l : b ≤ a+q) : ∃ x ∈ X p q, ∀ t, a ≤ t → t < b → x t = c := by
  obtain ⟨y,hy,h0⟩ := X_at hp hq true 0
  obtain ⟨x,hx,s,e,h⟩ := mk_exp hp hq hy c a
  refine ⟨x,hx,fun t h1 h2 => ?_⟩
  have := h.1 0
  rw [h0,e] at this
  simp only [vl,ite_true] at this
  rw [h.2 0 t (by omega) (by omega)]
  simp

/-- Every complete run of length p occurs, with each letter. -/
lemma exists_run (c : Bool) (a : ℤ) : ∃ x ∈ X p q, (∀ t, a ≤ t → t < a+p → x t = c) ∧
    x (a-1) = !c ∧ x (a+p) = !c := by
  obtain ⟨y,hy,h0⟩ := X_at hp hq false 0
  obtain ⟨x,hx,s,e,h⟩ := mk_exp hp hq hy c a
  have := h.1 0
  rw [h0,e] at this
  simp only [vl,Bool.false_eq_true,ite_false,zero_add] at this
  refine ⟨x,hx,fun t h1 h2 => ?_,?_,?_⟩
  · rw [h.2 0 t (by omega) (by rw [zero_add]; omega)]; simp
  · have := h.step hp hq (-1)
    rw [show (-1:ℤ)+1 = 0 from rfl] at this
    rw [h.2 (-1) (a-1) (by omega) (by rw [show (-1:ℤ)+1 = 0 from rfl]; omega)]; simp
  · rw [← this,h.at hp hq]; simp
end

section
variable (hp : 1 ≤ p)
include hp

/-- What stands before a stretch of length p that ends at the start of run 0. -/
lemma Dat.left (h : Dat p (p+1) s c y x) :
    (∀ t, s 0-p ≤ t → t < s 0 → x t = !c) ∧ x (s 0-p-1) = (c ^^ y (-1)) := by
  have hq : p < p+1 := by omega
  have a := h.1 (-1)
  have b := h.1 (-2)
  have b' := vl_pos hp hq (y (-2))
  rw [show (-1:ℤ)+1 = 0 from rfl] at a
  rw [show (-2:ℤ)+1 = -1 from rfl] at b
  have r (t : ℤ) (h1 : s (-1) ≤ t) (h2 : t < s 0) : x t = !c := by
    rw [h.2 (-1) t h1 h2]; simp
  cases g : y (-1) <;> rw [g] at a <;> simp [vl] at a
  · refine ⟨fun t h1 h2 => r t (by omega) h2,?_⟩
    rw [h.2 (-2) _ (by omega) (by rw [show (-2:ℤ)+1 = -1 from rfl]; omega),
      show (-2:ℤ).bodd = false from rfl]
  · refine ⟨fun t h1 h2 => r t (by omega) h2,?_⟩
    rw [r _ (by omega) (by omega)]
    simp

/-- What stands behind a stretch of length p that starts with run m. -/
lemma Dat.right (h : Dat p (p+1) s c y x) (m : ℤ) :
    (∀ t, s m ≤ t → t < s m+p → x t = (c ^^ m.bodd)) ∧ x (s m+p) = !(c ^^ m.bodd ^^ y m) := by
  have hq : p < p+1 := by omega
  have a := h.1 m
  have b := h.step hp hq (m+1)
  cases g : y m <;> rw [g] at a <;> simp [vl] at a
  · refine ⟨fun t h1 h2 => h.2 m t h1 (by omega),?_⟩
    rw [h.2 (m+1) _ (by omega) (by omega),bodd_succ]
    cases c <;> cases m.bodd <;> rfl
  · refine ⟨fun t h1 h2 => h.2 m t h1 (by omega),?_⟩
    rw [h.2 m _ (by omega) (by omega)]
    cases c <;> cases m.bodd <;> rfl

/-- **Lemma 2**, the main step: if two members of X agree on a window and differ on both sides of
it, then a third one continues the window like the first on one side and like the second on the
other side. -/
theorem cross (n : ℕ) : ∀ (a b : ℤ) (x x' : Row), b = a+n → x ∈ X p (p+1) → x' ∈ X p (p+1) →
    (∀ t, a ≤ t → t < b → x t = x' t) → x (a-1) ≠ x' (a-1) → x b ≠ x' b →
    ∃ z ∈ X p (p+1), (∀ t, a ≤ t → t < b → z t = x t) ∧
      (z (a-1) = x (a-1) ∧ z b = x' b ∨ z (a-1) = x' (a-1) ∧ z b = x b) := by
  have hq : p < p+1 := by omega
  induction n using Nat.strong_induction_on with
  | ind n IH =>
  intro a b x x' hb hx hx' e d1 d2
  -- the window is empty
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · obtain rfl : b = a := by simpa using hb
    by_cases g : x (b-1) = x' b
    · obtain ⟨z,hz,h⟩ := exists_stretch hp hq (x (b-1)) (show b+1 ≤ b-1+((p+1 : ℕ) : ℤ) by push_cast; omega)
      exact ⟨z,hz,fun t _ _ => by omega,.inl ⟨h _ (by omega) (by omega),by
        rw [h _ (by omega) (by omega),g]⟩⟩
    · obtain ⟨z,hz,h1,h2,-⟩ := exists_run hp hq (x' b) b
      refine ⟨z,hz,fun t _ _ => by omega,.inl ⟨?_,h1 b le_rfl (by omega)⟩⟩
      rw [h2]; revert g; cases x (b-1) <;> cases x' b <;> simp
  by_cases C : ∀ t, a ≤ t → t < b → x t = x a
  -- the window is constant
  · have C' : ∀ t, a ≤ t → t < b → x' t = x' a := fun t h1 h2 => by
      rw [← e t h1 h2,← e a le_rfl (by omega),C t h1 h2]
    have xa := e a le_rfl (by omega)
    -- one of the two continues the stretch on both sides: impossible
    have no {x x' : Row} (hx : x ∈ X p (p+1)) (hx' : x' ∈ X p (p+1)) (xa : x a = x' a)
        (C : ∀ t, a ≤ t → t < b → x t = x a) (C' : ∀ t, a ≤ t → t < b → x' t = x' a)
        (l : x (a-1) = x a) (r : x b = x a) (l' : x' (a-1) ≠ x' a) (r' : x' b ≠ x' a) : False := by
      have h1 := stretch_le hp hq hx (a := a-1) (b := b+1) (by omega) fun t t1 t2 => by
        rcases lt_or_ge t a with g | g
        · rw [show t = a-1 by omega]
        · rcases lt_or_ge t b with g' | g'
          · rw [C t g g',l]
          · rw [show t = b by omega,r,l]
      have h2 := full_run hp hq hx' (by omega) C' l' r'
      push_cast at h1 h2
      omega
    have long {x : Row} (hx : x ∈ X p (p+1)) (C : ∀ t, a ≤ t → t < b → x t = x a)
        (h : x (a-1) = x a ∨ x b = x a) : (n : ℤ) ≤ p := by
      rcases h with l | r
      · have := stretch_le hp hq hx (a := a-1) (b := b) (by omega) fun t t1 t2 => by
          rcases lt_or_ge t a with g | g
          · rw [show t = a-1 by omega]
          · rw [C t g t2,l]
        push_cast at this; omega
      · have := stretch_le hp hq hx (a := a) (b := b+1) (by omega) fun t t1 t2 => by
          rcases lt_or_ge t b with g | g
          · rw [C t t1 g]
          · rw [show t = b by omega,r]
        push_cast at this; omega
    have np : (n : ℤ) ≤ p := by
      by_cases l : x (a-1) = x a
      · exact long hx C (.inl l)
      · refine long hx' C' (.inl ?_)
        rw [← xa]; revert d1 l; cases x (a-1) <;> cases x a <;> cases x' (a-1) <;> simp
    -- the two mixed continuations with equal letters
    have fin : ∃ z ∈ X p (p+1), (∀ t, a ≤ t → t < b → z t = x a) ∧ z (a-1) = z b := by
      rcases np.lt_or_eq with g | g
      · obtain ⟨z,hz,h⟩ := exists_stretch hp hq (x a)
          (show b+1 ≤ a-1+((p+1 : ℕ) : ℤ) by push_cast; omega)
        exact ⟨z,hz,fun t _ _ => h t (by omega) (by omega),by
          rw [h _ (by omega) (by omega),h _ (by omega) (by omega)]⟩
      · obtain ⟨z,hz,h1,h2,h3⟩ := exists_run hp hq (x a) a
        rw [← g,← hb] at h1 h3
        exact ⟨z,hz,h1,by rw [h2,h3]⟩
    obtain ⟨z,hz,h1,h2⟩ := fin
    refine ⟨z,hz,fun t t1 t2 => by rw [h1 t t1 t2,C t t1 t2],?_⟩
    have n1 := no hx hx' xa C C'
    have n2 := no hx' hx xa.symm C' C
    rw [← xa] at n1 n2
    revert n1 n2 d1 d2 h2
    generalize x (a-1) = u1; generalize x a = u2; generalize x b = u3
    generalize x' (a-1) = u4; generalize x' b = u5; generalize z (a-1) = u6; generalize z b = u7
    cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> cases u5 <;> cases u6 <;> cases u7 <;>
      simp
  -- the window contains a cut
  · push Not at C
    obtain ⟨r,r1,r2,r3⟩ := C
    -- the first and the last cut
    have cut : ∃ t, a < t ∧ t < b ∧ x (t-1) ≠ x t := by
      by_contra g
      push Not at g
      have (k : ℕ) : a+k < b → x (a+k) = x a := by
        induction k with
        | zero => simp
        | succ k ih =>
          intro h
          have := g (a+(k+1 : ℕ)) (by omega) h
          rw [← ih (by omega),← this]; congr 1; push_cast; ring
      obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r-a by omega)
      have := this k (by omega)
      rw [show a+(k:ℤ) = r by omega] at this
      exact r3 this
    obtain ⟨t0,⟨a1,a2,a3⟩,a4⟩ := Int.exists_least_of_bdd
      (P := fun t => a < t ∧ t < b ∧ x (t-1) ≠ x t) ⟨a,fun z h => h.1.le⟩ cut
    obtain ⟨t1,⟨b1,b2,b3⟩,b4⟩ := Int.exists_greatest_of_bdd
      (P := fun t => a < t ∧ t < b ∧ x (t-1) ≠ x t) ⟨b,fun z h => h.2.1.le⟩ cut
    obtain ⟨y,hy,s,c,h⟩ : ∃ y ∈ X p (p+1), ∃ s c, Dat p (p+1) s c y x := by
      obtain ⟨y,-,E⟩ := hx 1
      obtain ⟨s,c,h⟩ := E
      exact ⟨y,X_lengths hp hq hx ⟨s,c,h⟩,s,c,h⟩
    obtain ⟨y',hy',s',c',h'⟩ : ∃ y ∈ X p (p+1), ∃ s c, Dat p (p+1) s c y x' := by
      obtain ⟨y,-,E⟩ := hx' 1
      obtain ⟨s,c,h⟩ := E
      exact ⟨y,X_lengths hp hq hx' ⟨s,c,h⟩,s,c,h⟩
    -- number the runs from the first cut
    obtain ⟨k,hk⟩ := h.exists_cut hp hq a3
    obtain ⟨k',hk'⟩ := h'.exists_cut hp hq (t := t0) (by
      rw [← e _ (by omega) (by omega),← e _ (by omega) (by omega)]; exact a3)
    replace h := h.shift k; replace h' := h'.shift k'
    replace hy := X_sh hy k; replace hy' := X_sh hy' k'
    generalize sh k y = y at h hy; generalize sh k' y' = y' at h' hy'
    have S0 : (fun i => s (i+k)) 0 = t0 := by simpa using hk
    have S0' : (fun i => s' (i+k')) 0 = t0 := by simpa using hk'
    generalize (fun i => s (i+k)) = s at h S0; generalize (fun i => s' (i+k')) = s' at h' S0'
    generalize (c ^^ k.bodd) = c at h; generalize (c' ^^ k'.bodd) = c' at h'
    obtain ⟨m,hm⟩ := h.exists_cut hp hq b3
    have m0 : 0 ≤ m := by
      by_contra g
      have := gap (h.step hp hq) (show m ≤ 0 by omega)
      have := b4 t0 ⟨a1,a2,a3⟩
      omega
    obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le m0
    have mono {i j : ℤ} := gap (h.step hp hq) (i := i) (j := j)
    -- the cuts agree inside the window
    have same (i : ℕ) : i ≤ m → s' i = s i := by
      induction i with
      | zero => intro _; push_cast; rw [S0,S0']
      | succ i ih =>
        intro hi
        have ih := ih (by omega)
        have g1 := h.step hp hq i
        have g2 := h'.step hp hq i
        have g3 := mono (show ((i:ℤ)+1) ≤ m by omega)
        have g4 := mono (show (0:ℤ) ≤ i by omega)
        push_cast
        rcases lt_trichotomy (s' ((i:ℤ)+1)) (s ((i:ℤ)+1)) with l | l | l
        · refine absurd (h.mid (i := i) (by omega) l) ?_
          rw [e _ (by omega) (by omega),e _ (by omega) (by omega)]
          exact h'.cut hp hq _
        · exact l
        · refine absurd (h'.mid (i := i) (by omega) l) ?_
          rw [← e _ (by omega) (by omega),← e _ (by omega) (by omega)]
          exact h.cut hp hq _
    have cc : c = c' := by
      have g1 := h.at hp hq 0
      have g2 := h'.at hp hq 0
      rw [S0] at g1; rw [S0',← e _ (by omega) (by omega),g1] at g2
      simpa using g2
    subst cc
    have yy (i : ℤ) (i1 : 0 ≤ i) (i2 : i < m) : y i = y' i := by
      obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le i1
      have g1 := h.1 i
      have g2 := h'.1 i
      have g3 := same i (by omega)
      have g4 := same (i+1) (by omega)
      push_cast at g4
      exact Kol.Oa.vl_inj hq (by omega)
    -- the stretches at the ends have the length p
    have L {x y : Row} {s : ℤ → ℤ} (h : Dat p (p+1) s c y x) (S0 : s 0 = t0)
        (K : ∀ t, a ≤ t → t < t0 → x t = x a) :
        s (-1) ≤ a ∧ (x (a-1) ≠ x a → s (-1) = a) ∧ (x (a-1) = x a → s (-1) < a) := by
      obtain ⟨i,i1,i2⟩ := h.stretch hp hq a1 K
      have : i = -1 := by
        have g1 := idx_mono (h.step hp hq) (show s i < s 0 by omega)
        by_contra g
        have := gap (h.step hp hq) (show i+1 ≤ -1 by omega)
        have := h.step hp hq (-1)
        rw [show (-1:ℤ)+1 = 0 from rfl] at this
        omega
      subst this
      refine ⟨i1,fun g => ?_,fun g => ?_⟩
      · rcases i1.lt_or_eq with l | l
        · exact absurd (h.mid l (by omega)) g
        · exact l
      · rcases i1.lt_or_eq with l | l
        · exact l
        · exact absurd (by rw [l]; exact g) (h.cut hp hq (-1))
    have K0 (k : ℕ) : a+k < t0 → x (a+k) = x a := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro l
        rw [← ih (by omega)]
        by_contra g
        have := a4 (a+(k+1 : ℕ)) ⟨by omega,by omega,fun g' => g (by
          rw [← g']; congr 1; push_cast; ring)⟩
        omega
    have K (t : ℤ) (h1 : a ≤ t) (h2 : t < t0) : x t = x a := by
      obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t-a by omega)
      obtain rfl : t = a+(k:ℤ) := by omega
      exact K0 k h2
    have K' (t : ℤ) (h1 : a ≤ t) (h2 : t < t0) : x' t = x' a := by
      rw [← e t h1 (by omega),← e a le_rfl (by omega),K t h1 h2]
    have two (b : Bool) : vl p (p+1) b = p ∨ vl p (p+1) b = p+1 := by cases b <;> simp [vl]
    have lp : t0-a = p := by
      obtain ⟨u1,u2,u3⟩ := L h S0 K
      obtain ⟨v1,v2,v3⟩ := L h' S0' K'
      have g1 := h.1 (-1); have g2 := h'.1 (-1)
      rw [show (-1:ℤ)+1 = 0 from rfl] at g1 g2
      have w1 := two (y (-1)); have w2 := two (y' (-1))
      rw [← e a le_rfl (by omega)] at v2 v3
      by_cases l : x (a-1) = x a
      · have := u3 l
        have := v2 (by rw [← l]; exact d1.symm)
        omega
      · have := u2 l
        have := v3 (by revert d1 l; cases x (a-1) <;> cases x a <;> cases x' (a-1) <;> simp)
        omega
    have sm : s' m = s m := same m le_rfl
    have R {x y : Row} {s : ℤ → ℤ} (h : Dat p (p+1) s c y x) (hm : s m = t1)
        (K : ∀ t, t1 ≤ t → t < b → x t = x t1) :
        b ≤ s (m+1) ∧ (x b ≠ x t1 → s (m+1) = b) ∧ (x b = x t1 → b < s (m+1)) := by
      have i2 : b ≤ s (m+1) := by
        by_contra g
        have := h.step hp hq m
        refine h.cut hp hq (m+1) ?_
        rw [K (s (m+1)) (by omega) (by omega),K (s (m+1)-1) (by omega) (by omega)]
      refine ⟨i2,fun g => ?_,fun g => ?_⟩
      · rcases i2.lt_or_eq with l | l
        · refine absurd ?_ g
          rw [h.2 m b (by omega) l,← hm,h.at hp hq]
        · exact l.symm
      · rcases i2.lt_or_eq with l | l
        · exact l
        · have g1 := h.at hp hq (m+1)
          rw [← l,g,← hm,h.at hp hq,bodd_succ] at g1
          revert g1; cases c <;> cases (m:ℤ).bodd <;> simp
    have K1 (k : ℕ) : t1+k < b → x (t1+k) = x t1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro l
        rw [← ih (by omega)]
        by_contra g
        have := b4 (t1+(k+1 : ℕ)) ⟨by omega,by omega,fun g' => g (by
          rw [← g']; congr 1; push_cast; ring)⟩
        omega
    have K2 (t : ℤ) (h1 : t1 ≤ t) (h2 : t < b) : x t = x t1 := by
      obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t-t1 by omega)
      obtain rfl : t = t1+(k:ℤ) := by omega
      exact K1 k h2
    have K2' (t : ℤ) (h1 : t1 ≤ t) (h2 : t < b) : x' t = x' t1 := by
      rw [← e t (by omega) h2,← e t1 (by omega) (by omega),K2 t h1 h2]
    have rp : b-t1 = p := by
      obtain ⟨u1,u2,u3⟩ := R h hm K2
      obtain ⟨v1,v2,v3⟩ := R h' (sm.trans hm) K2'
      have g1 := h.1 m; have g2 := h'.1 m
      have w1 := two (y m); have w2 := two (y' m)
      rw [← e t1 (by omega) (by omega)] at v2 v3
      by_cases l : x b = x t1
      · have := u3 l
        have := v2 (by rw [← l]; exact d2.symm)
        omega
      · have := u2 l
        have := v3 (by revert d2 l; cases x b <;> cases x t1 <;> cases x' b <;> simp)
        omega
    -- the letters outside the window are read from the run lengths
    obtain ⟨-,l2⟩ := h.left hp; obtain ⟨-,l2'⟩ := h'.left hp
    obtain ⟨-,r2⟩ := h.right hp m; obtain ⟨-,r2'⟩ := h'.right hp m
    rw [S0,show t0-p-1 = a-1 by omega] at l2; rw [S0',show t0-p-1 = a-1 by omega] at l2'
    rw [hm,show t1+p = b by omega] at r2; rw [sm,hm,show t1+p = b by omega] at r2'
    have g := mono (show (0:ℤ) ≤ m by omega)
    obtain ⟨w,hw,w1,w2⟩ := IH m (by omega) 0 m y y' (by simp) hy hy' yy
      (fun g => d1 (by rw [l2,l2',show (-1:ℤ) = 0-1 from rfl,g]))
      (fun g => d2 (by rw [r2,r2',g]))
    obtain ⟨z,hz,σ,Z0,H⟩ := mk_exp hp hq hw c t0
    have Zs (i : ℕ) : i ≤ m → σ i = s i := by
      induction i with
      | zero => intro _; push_cast; rw [S0,Z0]
      | succ i ih =>
        intro hi
        push_cast
        rw [H.1,h.1,ih (by omega),w1 i (by omega) (by omega)]
    have Zm := Zs m le_rfl
    obtain ⟨z1,z2⟩ := H.left hp; obtain ⟨z3,z4⟩ := H.right hp m
    obtain ⟨x1,-⟩ := h.left hp; obtain ⟨x3,-⟩ := h.right hp m
    rw [Z0] at z1 z2; rw [Zm,hm] at z3 z4; rw [S0] at x1; rw [hm] at x3
    rw [show t0-p-1 = a-1 by omega] at z2; rw [show t1+p = b by omega] at z4
    refine ⟨z,hz,fun t h1 h2 => ?_,?_⟩
    · rcases lt_or_ge t t0 with g1 | g1
      · rw [z1 t (by omega) g1,x1 t (by omega) g1]
      rcases lt_or_ge t t1 with g2 | g2
      · obtain ⟨i,i1,i2⟩ := locate (h.step hp hq) t
        have j1 : 0 ≤ i := by
          have := idx_mono (h.step hp hq) (show s 0 < s (i+1) by omega); omega
        have j2 : i < m := idx_mono (h.step hp hq) (show s i < s m by omega)
        obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le j1
        have k1 := Zs i (by omega)
        have k2 := Zs (i+1) (by omega)
        push_cast at k2
        rw [h.2 i t i1 i2,H.2 i t (by omega) (by omega)]
      · rw [z3 t g2 (by omega),x3 t g2 (by omega)]
    · rw [z2,z4,l2,l2',r2,r2']
      rw [zero_sub] at w2
      rcases w2 with ⟨g1,g2⟩ | ⟨g1,g2⟩
      · left; rw [g1,g2]; exact ⟨rfl,rfl⟩
      · right; rw [g1,g2]; exact ⟨rfl,rfl⟩
end

end Kol.Fc
#print axioms Kol.Fc.cross
