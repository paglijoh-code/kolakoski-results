import PalOk

/-! parity-palindromes, §1: two rows which differ in isolated short changes differ in at most one. -/
namespace Kol.PP
open TT Set Forced

abbrev Tb := List (Wd × Wd)

/-- Every change of the list A decodes to a change of B. -/
def Dec (A B : Tb) : Prop := ∀ t ∈ A, ∀ c0 c e e2 : Bool, ok 8 (c0 :: c :: (t.1++[e,e2])) = true →
  ok 8 (c0 :: c :: (t.2++[e,e2])) = true →
    ∃ s ∈ B, E c s.1 = c :: (t.1++[e]) ∧ E c s.2 = c :: (t.2++[e])

instance (A B : Tb) : Decidable (Dec A B) := by unfold Dec; infer_instance

/-- Both words have one length, between 1 and n, and differ in the first and in the last letter. -/
def Fine (n : ℕ) (A : Tb) : Prop := ∀ t ∈ A, t.2.length = t.1.length ∧ 1 ≤ t.1.length ∧
  t.1.length ≤ n ∧ t.1[0]? ≠ t.2[0]? ∧ t.1[t.1.length-1]? ≠ t.2[t.1.length-1]?

instance (n : ℕ) (A : Tb) : Decidable (Fine n A) := by unfold Fine; infer_instance

theorem dec_TS : Dec TS TS := by decide +kernel
theorem fine_TS : Fine 5 TS := by decide

variable {x y : ℤ → Bool} {A B : Tb} {F F' : ℕ} {t s : Wd × Wd} {a a' i j b : ℤ}

/-- At a the rows x, y have the words t.1, t.2, with F equal letters on each side. -/
structure Ch (F : ℕ) (x y : ℤ → Bool) (t : Wd × Wd) (a : ℤ) : Prop where
  wx : wd x a t.1.length = t.1
  wy : wd y a t.1.length = t.2
  lft : ∀ i, a-F ≤ i → i < a → x i = y i
  rgt : ∀ i, a+t.1.length ≤ i → i < a+t.1.length+F → x i = y i

/-- All differences lie in isolated changes from A. -/
def Iso (F : ℕ) (A : Tb) (x y : ℤ → Bool) : Prop := ∀ j, x j ≠ y j →
  ∃ t ∈ A, ∃ a, a ≤ j ∧ j < a+t.1.length ∧ Ch F x y t a

lemma wd_get {n : ℕ} (h : i < n) (h0 : 0 ≤ i) : (wd x a n)[i.toNat]? = some (x (a+i)) := by
  have q : i.toNat < n := by omega
  rw [wd,List.getElem?_ofFn]
  simp [q,Int.toNat_of_nonneg h0]

lemma Ch.first (c : Ch F x y t a) (f : Fine n A) (ht : t ∈ A) : x a ≠ y a := by
  obtain ⟨-,l,-,d,-⟩ := f t ht
  intro e; apply d
  have p := wd_get (x := x) (a := a) (i := 0) (n := t.1.length) (by omega) le_rfl
  have q := wd_get (x := y) (a := a) (i := 0) (n := t.1.length) (by omega) le_rfl
  rw [c.wx] at p; rw [c.wy] at q
  simp only [Int.toNat_zero, add_zero] at p q
  rw [p,q,e]

lemma Ch.last (c : Ch F x y t a) (f : Fine n A) (ht : t ∈ A) :
    x (a+t.1.length-1) ≠ y (a+t.1.length-1) := by
  obtain ⟨-,l,-,-,d⟩ := f t ht
  intro e; apply d
  have p := wd_get (x := x) (a := a) (i := t.1.length-1) (n := t.1.length) (by omega) (by omega)
  have q := wd_get (x := y) (a := a) (i := t.1.length-1) (n := t.1.length) (by omega) (by omega)
  rw [c.wx] at p; rw [c.wy] at q
  rw [show ((t.1.length : ℤ)-1).toNat = t.1.length-1 by omega,← add_sub_assoc] at p q
  rw [p,q,e]

/-- No change covers a site next to a change. -/
lemma Ch.apart (c : Ch F x y t a) (c' : Ch F x y s a') (f : Fine (F+1) A) (hs : s ∈ A)
    (h : (a-F ≤ j ∧ j < a) ∨ (a+t.1.length ≤ j ∧ j < a+t.1.length+F)) :
    ¬ (a' ≤ j ∧ j < a'+s.1.length) := by
  rintro ⟨h1,h2⟩
  have l := (f s hs).2.2.1
  have p := c'.first f hs
  have q := c'.last f hs
  rcases h with ⟨u,v⟩ | ⟨u,v⟩
  · by_cases k : a'+s.1.length-1 < a
    · exact q (c.lft _ (by omega) k)
    · exact p (c.lft _ (by omega) (by omega))
  · by_cases k : a+t.1.length ≤ a'
    · exact p (c.rgt _ k (by omega))
    · exact q (c.rgt _ (by omega) (by omega))

lemma Ch.shift (c : Ch F x y t a) (b : ℤ) : Ch F (zsh b x) (zsh b y) t (a-b) where
  wx := by rw [wd_zsh,sub_add_cancel]; exact c.wx
  wy := by rw [wd_zsh,sub_add_cancel]; exact c.wy
  lft i h1 h2 := c.lft _ (by omega) (by omega)
  rgt i h1 h2 := c.rgt _ (by omega) (by omega)

lemma Iso.shift (h : Iso F A x y) (b : ℤ) : Iso F A (zsh b x) (zsh b y) := fun j d => by
  obtain ⟨t,ht,a,h1,h2,c⟩ := h (j+b) d
  exact ⟨t,ht,a-b,by omega,by omega,c.shift b⟩

lemma Ch.symm (c : Ch F x y t a) (e : t.2.length = t.1.length) : Ch F y x (t.2,t.1) a where
  wx := by dsimp only; rw [e]; exact c.wy
  wy := by dsimp only; rw [e]; exact c.wx
  lft i h1 h2 := (c.lft i h1 h2).symm
  rgt i h1 h2 := (c.rgt i (by simpa [e] using h1) (by simpa [e] using h2)).symm

lemma four_l : ∀ p q r s : Bool, p ≠ q → ¬ (s = r ∧ r = p) → ¬ (s = r ∧ r = q) → s ≠ r := by
  decide

lemma four_r : ∀ p q r s : Bool, p ≠ q → ¬ (p = r ∧ r = s) → ¬ (q = r ∧ r = s) → r ≠ s := by
  decide

/-- Runs start just before a change and just after the next site, in both rows. -/
lemma Ch.starts (c : Ch F x y t a) (hx : NoTri x) (hy : NoTri y) (f : Fine n A) (ht : t ∈ A)
    (F2 : 2 ≤ F) : (IsRS x (a-1) ∧ IsRS y (a-1)) ∧
      IsRS x (a+t.1.length+1) ∧ IsRS y (a+t.1.length+1) := by
  have p := c.first f ht
  have q := c.last f ht
  have l1 := c.lft (a-1) (by omega) (by omega)
  have l2 := c.lft (a-2) (by omega) (by omega)
  have r1 := c.rgt (a+t.1.length) (by omega) (by omega)
  have r2 := c.rgt (a+t.1.length+1) (by omega) (by omega)
  have x1 := hx (a-2); have y1 := hy (a-2)
  have x2 := hx (a+t.1.length-1); have y2 := hy (a+t.1.length-1)
  rw [show a-2+1 = a-1 by ring,show a-2+2 = a by ring] at x1 y1
  rw [show a+t.1.length-1+1 = a+t.1.length by ring,
    show a+t.1.length-1+2 = a+t.1.length+1 by ring] at x2 y2
  simp only [IsRS]
  rw [show a-1-1 = a-2 by ring,show a+t.1.length+1-1 = a+t.1.length by ring]
  rw [← l1,← l2] at y1
  rw [← r1,← r2] at y2
  have u := four_l _ _ _ _ p x1 y1
  have v := four_r _ _ _ _ q x2 y2
  exact ⟨⟨u,by rw [← l1,← l2]; exact u⟩,v,by rw [← r1,← r2]; exact v⟩

/-- The run before a run start. -/
lemma before (hx : NoTri x) (h0 : IsRS x 0) (j : ℤ) :
    Dz x (j-1) = decide (x (rs x j-2) = x (rs x j-1)) ∧
      rs x (j-1) = if x (rs x j-2) = x (rs x j-1) then rs x j-2 else rs x j-1 := by
  have e := rs_succ_eq hx h0 (j-1)
  rw [sub_add_cancel] at e
  have r := isRS_rs hx h0 (j-1)
  have d : Dz x (j-1) = decide (x (rs x (j-1)) = x (rs x (j-1)+1)) := rfl
  cases q : Dz x (j-1)
  · rw [q] at e d
    have e1 : rs x (j-1) = rs x j-1 := by simp [val] at e; omega
    rw [IsRS,e1,show rs x j-1-1 = rs x j-2 by ring] at r
    simp [r,e1]
  · rw [q] at e d
    have e1 : rs x (j-1) = rs x j-2 := by simp [val] at e; omega
    have := of_decide_eq_true d.symm
    rw [e1,show rs x j-2+1 = rs x j-1 by ring] at this
    simp [this,e1]

/-- One decoding step at a change. -/
lemma core (hx : x ∈ Xs) (hy : y ∈ Xs) (x0 : IsRS x 0) (y0 : IsRS y 0) (f : Fine n A)
    (D : Dec A B) (F2 : 2 ≤ F) (ht : t ∈ A) (c : Ch F x y t a) :
    ∃ s ∈ B, ∃ i i' : ℤ, rs x i = a-1 ∧ rs y i' = a-1 ∧ rs x (i+s.1.length) = a+t.1.length+1 ∧
      rs y (i'+s.2.length) = a+t.1.length+1 ∧ wd (Dz x) i s.1.length = s.1 ∧
      wd (Dz y) i' s.2.length = s.2 := by
  have Nx := noTri_of_mem_Xs hx
  have Ny := noTri_of_mem_Xs hy
  obtain ⟨⟨q1,q2⟩,q3,q4⟩ := c.starts Nx Ny f ht F2
  have w4 (z : ℤ → Bool) (u : Wd) (hu : wd z a t.1.length = u) :
      wd z (a-2) (2+(t.1.length+2)) = z (a-2) :: z (a-1) :: (u++[z (a+t.1.length),z (a+t.1.length+1)]) := by
    rw [wd_add,wd_add,show a-2+((2:ℕ):ℤ) = a by push_cast; ring,hu]
    simp [wd,List.ofFn_succ,show a-2+1 = a-1 by ring]
  have w2 (z : ℤ → Bool) (u : Wd) (hu : wd z a t.1.length = u) :
      wd z (a-1) (1+(t.1.length+1)) = z (a-1) :: (u++[z (a+t.1.length)]) := by
    rw [wd_add,wd_add,show a-1+((1:ℕ):ℤ) = a by push_cast; ring,hu]
    simp [wd,List.ofFn_succ]
  have sx := ok_of 8 (hx (a-2) (2+(t.1.length+2)))
  have sy := ok_of 8 (hy (a-2) (2+(t.1.length+2)))
  rw [w4 x _ c.wx] at sx
  rw [w4 y _ c.wy,← c.lft (a-2) (by omega) (by omega),← c.lft (a-1) (by omega) (by omega),
    ← c.rgt (a+t.1.length) (by omega) (by omega),
    ← c.rgt (a+t.1.length+1) (by omega) (by omega)] at sy
  obtain ⟨s,hs,e1,e2⟩ := D t ht _ _ _ _ sx sy
  have fin (z : ℤ → Bool) (Nz : NoTri z) (z0 : IsRS z 0) (r1 : IsRS z (a-1))
      (r2 : IsRS z (a+t.1.length+1)) (v : Wd)
      (e : E (z (a-1)) v = wd z (a-1) (1+(t.1.length+1))) :
      ∃ i, rs z i = a-1 ∧ rs z (i+v.length) = a+t.1.length+1 ∧ wd (Dz z) i v.length = v := by
    obtain ⟨i,hi⟩ := onto Nz z0 r1
    obtain ⟨j,hj⟩ := onto Nz z0 r2
    have ij : i < j := (mono Nz z0).lt_iff_lt.1 (by omega)
    have im := image Nz z0 ij.le
    rw [hi,hj,show (a+t.1.length+1-(a-1)).toNat = 1+(t.1.length+1) by omega,← e] at im
    have k := MR.E_inj _ _ _ im
    have l := congrArg List.length k
    rw [length_wd] at l
    refine ⟨i,hi,by rw [show i+(v.length:ℤ) = j by omega]; exact hj,?_⟩
    rw [l]; exact k.symm
  obtain ⟨i,i1,i2,i3⟩ := fin x Nx x0 q1 q3 s.1 (by rw [e1,w2 x _ c.wx])
  obtain ⟨i',j1,j2,j3⟩ := fin y Ny y0 q2 q4 s.2 (by
    rw [w2 y _ c.wy,← c.lft (a-1) (by omega) (by omega),
      ← c.rgt (a+t.1.length) (by omega) (by omega)]; exact e2)
  exact ⟨s,hs,i,i',i1,j1,i2,j2,i3,j3⟩

#print axioms core
end Kol.PP
