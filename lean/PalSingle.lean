import PalDecode

/-! parity-palindromes, §1: isolated short changes occur at most once. -/
namespace Kol.PP
open TT Set Forced

variable {x y : ℤ → Bool} {A B : Tb} {F n : ℕ} {t s : Wd × Wd} {a a' i j b : ℤ}

/-- No change covers j. -/
def Out (F : ℕ) (A : Tb) (x y : ℤ → Bool) (j : ℤ) : Prop :=
  ∀ t ∈ A, ∀ a, Ch F x y t a → ¬ (a ≤ j ∧ j < a+t.1.length)

lemma Iso.eq (h : Iso F A x y) (o : Out F A x y j) : x j = y j := by
  by_contra d
  obtain ⟨t,ht,a,h1,h2,c⟩ := h j d
  exact o t ht a c ⟨h1,h2⟩

/-- A site where a run starts in both rows, and no change is near on its left. -/
structure Good (F : ℕ) (A : Tb) (x y : ℤ → Bool) (j : ℤ) : Prop where
  rx : IsRS x j
  ry : IsRS y j
  o0 : Out F A x y j
  o1 : Out F A x y (j-1)

/-- The standing hypotheses. -/
structure Hyp (F : ℕ) (A B : Tb) (x y : ℤ → Bool) : Prop where
  mx : x ∈ Xs
  my : y ∈ Xs
  F2 : 2 ≤ F
  fa : Fine (F+1) A
  fb : ∀ s ∈ B, s.2.length = s.1.length ∧ 1 ≤ s.1.length
  dec : Dec A B
  iso : Iso F A x y

lemma Hyp.before (h : Hyp F A B x y) (ht : t ∈ A) (c : Ch F x y t a) : Good F A x y (a-1) := by
  have F2 := h.F2
  obtain ⟨⟨q1,q2⟩,-⟩ := c.starts (noTri_of_mem_Xs h.mx) (noTri_of_mem_Xs h.my) h.fa ht h.F2
  exact ⟨q1,q2,fun s hs b c' => c.apart c' h.fa hs (.inl ⟨by omega,by omega⟩),
    fun s hs b c' => c.apart c' h.fa hs (.inl ⟨by omega,by omega⟩)⟩

lemma Hyp.after (h : Hyp F A B x y) (ht : t ∈ A) (c : Ch F x y t a) :
    Good F A x y (a+t.1.length+1) := by
  have F2 := h.F2
  obtain ⟨-,q1,q2⟩ := c.starts (noTri_of_mem_Xs h.mx) (noTri_of_mem_Xs h.my) h.fa ht h.F2
  exact ⟨q1,q2,fun s hs b c' => c.apart c' h.fa hs (.inr ⟨by omega,by omega⟩),
    fun s hs b c' => c.apart c' h.fa hs (.inr ⟨by omega,by omega⟩)⟩

/-- Both rows have run number i at j. -/
def Same (x y : ℤ → Bool) (j : ℤ) : Prop := ∃ i, rs x i = j ∧ rs y i = j

lemma Hyp.up (h : Hyp F A B x y) (g : Good F A x y 0) : ∀ m : ℕ, ∀ j : ℤ, j = m →
    Good F A x y j → Same x y j := by
  have Nx := noTri_of_mem_Xs h.mx
  have Ny := noTri_of_mem_Xs h.my
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j jm gj
  by_cases j0 : j = 0
  · exact ⟨0,by rw [rs_zero,j0],by rw [rs_zero,j0]⟩
  obtain ⟨ix,hx⟩ := onto Nx g.rx gj.rx
  obtain ⟨iy,hy⟩ := onto Ny g.ry gj.ry
  by_cases o2 : Out F A x y (j-2)
  · have e1 := h.iso.eq gj.o1
    have e2 := h.iso.eq o2
    have bx := (Kol.PP.before Nx g.rx ix).2
    have by' := (Kol.PP.before Ny g.ry iy).2
    rw [hx] at bx; rw [hy,← e1,← e2] at by'
    have rx := isRS_rs Nx g.rx (ix-1)
    have ry := isRS_rs Ny g.ry (iy-1)
    have key : ∃ p, 0 ≤ p ∧ p < j ∧ rs x (ix-1) = p ∧ rs y (iy-1) = p ∧ Good F A x y p := by
      by_cases q : x (j-2) = x (j-1)
      · rw [ite_eq_left q] at bx by'
        rw [bx] at rx; rw [by'] at ry
        have j1 : j ≠ 1 := by
          rintro rfl
          apply g.rx
          simpa using q
        refine ⟨j-2,by omega,by omega,bx,by',rx,ry,o2,?_⟩
        intro s hs b c ⟨u,v⟩
        have w : j-2 = b+s.1.length := by
          by_contra w
          exact o2 s hs b c ⟨by omega,by omega⟩
        have r := (h.after hs c).rx
        rw [← w,IsRS,show j-2+1-1 = j-2 by ring,show j-2+1 = j-1 by ring] at r
        exact r q
      · rw [ite_eq_right q] at bx by'
        rw [bx] at rx; rw [by'] at ry
        exact ⟨j-1,by omega,by omega,bx,by',rx,ry,gj.o1,by rw [show j-1-1 = j-2 by ring]; exact o2⟩
    obtain ⟨p,p0,pj,px,py,gp⟩ := key
    obtain ⟨i,i1,i2⟩ := ih p.toNat (by omega) p (by omega) gp
    have u := (mono Nx g.rx).injective (i1.trans px.symm)
    have v := (mono Ny g.ry).injective (i2.trans py.symm)
    exact ⟨ix,hx,by rw [show ix = iy by omega]; exact hy⟩
  · rw [Out] at o2
    push Not at o2
    obtain ⟨t,ht,a,c,u,v⟩ := o2
    have w : j = a+t.1.length+1 := by
      by_contra w
      exact gj.o1 t ht a c ⟨by omega,by omega⟩
    have a0 : 0 ≤ a-1 := by
      by_contra a0
      by_cases z : 0 < a+(t.1.length:ℤ)
      · exact g.o0 t ht a c ⟨by omega,z⟩
      · exact g.o1 t ht a c ⟨by omega,by omega⟩
    obtain ⟨i,i1,i2⟩ := ih (a-1).toNat (by omega) (a-1) (by omega) (h.before ht c)
    obtain ⟨s,hs,k,k',k1,k2,k3,k4,-⟩ := core h.mx h.my g.rx g.ry h.fa h.dec h.F2 ht c
    have p := (mono Nx g.rx).injective (i1.trans k1.symm)
    have q := (mono Ny g.ry).injective (i2.trans k2.symm)
    rw [(h.fb s hs).1] at k4
    exact ⟨k+s.1.length,by rw [w]; exact k3,by rw [w,← p,q]; exact k4⟩

lemma Hyp.down (h : Hyp F A B x y) (g : Good F A x y 0) : ∀ m : ℕ, ∀ j : ℤ, j = -m →
    Good F A x y j → Same x y j := by
  have Nx := noTri_of_mem_Xs h.mx
  have Ny := noTri_of_mem_Xs h.my
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j jm gj
  by_cases j0 : j = 0
  · exact ⟨0,by rw [rs_zero,j0],by rw [rs_zero,j0]⟩
  obtain ⟨ix,hx⟩ := onto Nx g.rx gj.rx
  obtain ⟨iy,hy⟩ := onto Ny g.ry gj.ry
  by_cases o2 : Out F A x y (j+1)
  · have e1 := h.iso.eq gj.o0
    have e2 := h.iso.eq o2
    have bx := rs_succ_eq Nx g.rx ix
    have by' := rs_succ_eq Ny g.ry iy
    rw [Dz,hx] at bx; rw [Dz,hy,← e1,← e2] at by'
    have rx := isRS_rs Nx g.rx (ix+1)
    have ry := isRS_rs Ny g.ry (iy+1)
    have key : ∃ p, p ≤ 0 ∧ j < p ∧ rs x (ix+1) = p ∧ rs y (iy+1) = p ∧ Good F A x y p := by
      by_cases q : x j = x (j+1)
      · have bx : rs x (ix+1) = j+2 := by simpa [q,val] using bx
        have by' : rs y (iy+1) = j+2 := by simpa [q,val] using by'
        rw [bx] at rx; rw [by'] at ry
        have j1 : j ≠ -1 := by
          rintro rfl
          apply g.rx
          simpa using q
        refine ⟨j+2,by omega,by omega,bx,by',rx,ry,?_,by rw [show j+2-1 = j+1 by ring]; exact o2⟩
        intro s hs b c ⟨u,v⟩
        have w : j+2 = b := by
          by_contra w
          exact o2 s hs b c ⟨by omega,by omega⟩
        have r := (h.before hs c).rx
        rw [← w,IsRS,show j+2-1-1 = j by ring,show j+2-1 = j+1 by ring] at r
        exact r q
      · have bx : rs x (ix+1) = j+1 := by simpa [q,val] using bx
        have by' : rs y (iy+1) = j+1 := by simpa [q,val] using by'
        rw [bx] at rx; rw [by'] at ry
        exact ⟨j+1,by omega,by omega,bx,by',rx,ry,o2,by rw [add_sub_cancel_right]; exact gj.o0⟩
    obtain ⟨p,p0,pj,px,py,gp⟩ := key
    obtain ⟨i,i1,i2⟩ := ih (-p).toNat (by omega) p (by omega) gp
    have u := (mono Nx g.rx).injective (i1.trans px.symm)
    have v := (mono Ny g.ry).injective (i2.trans py.symm)
    exact ⟨ix,hx,by rw [show ix = iy by omega]; exact hy⟩
  · rw [Out] at o2
    push Not at o2
    obtain ⟨t,ht,a,c,u,v⟩ := o2
    have w : j = a-1 := by
      by_contra w
      exact gj.o0 t ht a c ⟨by omega,by omega⟩
    have a0 : a+t.1.length+1 ≤ 0 := by
      by_contra a0
      by_cases z : a ≤ -1
      · exact g.o1 t ht a c ⟨by omega,by omega⟩
      · exact g.o0 t ht a c ⟨by omega,by omega⟩
    obtain ⟨i,i1,i2⟩ := ih (-(a+t.1.length+1)).toNat (by omega) (a+t.1.length+1) (by omega)
      (h.after ht c)
    obtain ⟨s,hs,k,k',k1,k2,k3,k4,-⟩ := core h.mx h.my g.rx g.ry h.fa h.dec h.F2 ht c
    rw [(h.fb s hs).1] at k4
    have p := (mono Nx g.rx).injective (i1.trans k3.symm)
    have q := (mono Ny g.ry).injective (i2.trans k4.symm)
    exact ⟨k,by rw [w]; exact k1,by rw [w,show k = k' by omega]; exact k2⟩

lemma Hyp.same (h : Hyp F A B x y) (g : Good F A x y 0) (gj : Good F A x y j) : Same x y j := by
  rcases le_total 0 j with q | q
  · exact h.up g j.toNat j (by omega) gj
  · exact h.down g (-j).toNat j (by omega) gj

/-- A change gives a change of the derivatives. -/
theorem Hyp.down_one (h : Hyp 11 A B x y) (g : Good 11 A x y 0) (ht : t ∈ A)
    (c : Ch 11 x y t a) : ∃ s ∈ B, ∃ i, Ch 5 (Dz x) (Dz y) s i ∧ rs x i = a-1 ∧ rs y i = a-1 ∧
      rs x (i+s.1.length) = a+t.1.length+1 := by
  have Nx := noTri_of_mem_Xs h.mx
  have Ny := noTri_of_mem_Xs h.my
  obtain ⟨s,hs,i,i',k1,k2,k3,k4,k5,k6⟩ := core h.mx h.my g.rx g.ry h.fa h.dec h.F2 ht c
  obtain ⟨m,m1,m2⟩ := h.same g (h.before ht c)
  have p := (mono Nx g.rx).injective (m1.trans k1.symm)
  have q := (mono Ny g.ry).injective (m2.trans k2.symm)
  obtain rfl : i' = i := by omega
  rw [(h.fb s hs).1] at k4 k6
  have L : ∀ m : ℕ, m ≤ 5 → rs x (i'-m) = rs y (i'-m) ∧ a-1-2*m ≤ rs x (i'-m) ∧ rs x (i'-m) < a ∧
      (1 ≤ m → Dz x (i'-m) = Dz y (i'-m)) := by
    intro m
    induction m with
    | zero => intro _; simp [k1,k2]
    | succ m ih =>
      intro hm
      obtain ⟨e,l,u,-⟩ := ih (by omega)
      have bx := Kol.PP.before Nx g.rx (i'-m)
      have by' := Kol.PP.before Ny g.ry (i'-m)
      rw [← e,← c.lft _ (by push_cast; omega) (by omega),
        ← c.lft (rs x (i'-m)-1) (by push_cast; omega) (by omega)] at by'
      rw [show i'-((m+1:ℕ):ℤ) = i'-m-1 by push_cast; ring]
      refine ⟨by rw [bx.2,by'.2],?_,?_,fun _ => by rw [bx.1,by'.1]⟩ <;>
        (rw [bx.2]; push_cast; split_ifs <;> omega)
  have R : ∀ m : ℕ, m ≤ 4 → rs x (i'+s.1.length+m) = rs y (i'+s.1.length+m) ∧
      a+t.1.length+1 ≤ rs x (i'+s.1.length+m) ∧ rs x (i'+s.1.length+m) ≤ a+t.1.length+1+2*m ∧
        Dz x (i'+s.1.length+m) = Dz y (i'+s.1.length+m) := by
    have D (j : ℤ) (e : rs x j = rs y j) (l : a+t.1.length+1 ≤ rs x j)
        (u : rs x j ≤ a+t.1.length+9) : Dz x j = Dz y j := by
      rw [Dz,Dz,← e,c.rgt _ (by omega) (by push_cast; omega),
        c.rgt (rs x j+1) (by omega) (by push_cast; omega)]
    intro m
    induction m with
    | zero =>
      intro _
      have e : rs x (i'+s.1.length) = rs y (i'+s.1.length) := k3.trans k4.symm
      simp only [Nat.cast_zero, add_zero]
      exact ⟨e,by omega,by omega,D _ e (by omega) (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨e,l,u,d⟩ := ih (by omega)
      have bx := rs_succ_eq Nx g.rx (i'+s.1.length+m)
      have by' := rs_succ_eq Ny g.ry (i'+s.1.length+m)
      have v := val_le (Dz x (i'+s.1.length+m))
      rw [show i'+s.1.length+((m+1:ℕ):ℤ) = i'+s.1.length+m+1 by push_cast; ring]
      have e' : rs x (i'+s.1.length+m+1) = rs y (i'+s.1.length+m+1) := by rw [bx,by',e,d]
      refine ⟨e',by omega,by push_cast; omega,D _ e' (by omega) (by omega)⟩
  refine ⟨s,hs,i',⟨k5,k6,fun j j1 j2 => ?_,fun j j1 j2 => ?_⟩,k1,k2,k3⟩
  · have := (L (i'-j).toNat (by omega)).2.2.2 (by omega)
    rwa [show i'-((i'-j).toNat:ℤ) = j by omega] at this
  · have := (R (j-(i'+s.1.length)).toNat (by omega)).2.2.2
    rwa [show i'+s.1.length+((j-(i'+s.1.length)).toNat:ℤ) = j by omega] at this

/-- The derivatives differ in isolated changes too. -/
theorem Hyp.iso_one (h : Hyp 11 A B x y) (g : Good 11 A x y 0) : Iso 5 B (Dz x) (Dz y) := by
  have Nx := noTri_of_mem_Xs h.mx
  intro j d
  have near : ∃ t ∈ A, ∃ a, Ch 11 x y t a ∧ a-1 ≤ rs x j ∧ rs x j ≤ a+t.1.length := by
    by_contra no
    push Not at no
    have o (q : ℤ) (q1 : rs x j-1 ≤ q) (q2 : q ≤ rs x j+1) : Out 11 A x y q :=
      fun t ht a c ⟨u,v⟩ => by have := no t ht a c (by omega); omega
    have e0 := h.iso.eq (o (rs x j) (by omega) (by omega))
    have e1 := h.iso.eq (o (rs x j-1) (by omega) (by omega))
    have e2 := h.iso.eq (o (rs x j+1) (by omega) (by omega))
    have rx := isRS_rs Nx g.rx j
    obtain ⟨i,i1,i2⟩ := h.same g ⟨rx,by rw [IsRS,← e0,← e1]; exact rx,o _ (by omega) (by omega),
      o _ (by omega) (by omega)⟩
    obtain rfl := (mono Nx g.rx).injective i1
    apply d
    rw [Dz,Dz,i2,e0,e2]
  obtain ⟨t,ht,a,c,u,v⟩ := near
  obtain ⟨s,hs,i,c',k1,-,k3⟩ := h.down_one g ht c
  exact ⟨s,hs,i,(mono Nx g.rx).le_iff_le.1 (by omega),(mono Nx g.rx).lt_iff_lt.1 (by omega),c'⟩

lemma wd_congr {a : ℤ} {n : ℕ} (h : ∀ i, a ≤ i → i < a+n → x i = y i) : wd x a n = wd y a n := by
  rw [wd,wd]
  congr 1
  funext i
  exact h _ (by omega) (by have := i.2; omega)

/-- Two changes at distance 5 to 10 do not occur. -/
lemma close (hx : x ∈ Xs) (hy : y ∈ Xs) (ht : t ∈ TS) (hs : s ∈ TS) (c : Ch 5 x y t a)
    (d : Ch 5 x y s a') (l : a+t.1.length+5 ≤ a') (u : a' ≤ a+t.1.length+10)
    (e : ∀ i, a+t.1.length ≤ i → i < a' → x i = y i) : False := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, a' = a+t.1.length+m := ⟨(a'-(a+t.1.length)).toNat,by omega⟩
  have w (z : ℤ → Bool) : wd z (a-5) (5+t.1.length+m+s.1.length+5) =
      wd z (a-5) 5++wd z a t.1.length++wd z (a+t.1.length) m++wd z a' s.1.length++
        wd z (a'+s.1.length) 5 := by
    rw [wd_add,wd_add,wd_add,wd_add,hm]
    congr 2
    · congr 2
      · congr 2; push_cast; ring
      · push_cast; ring
    · congr 1; push_cast; ring
    · push_cast; ring
  have X := hx (a-5) (5+t.1.length+m+s.1.length+5)
  have Y := hy (a-5) (5+t.1.length+m+s.1.length+5)
  rw [w,c.wx,d.wx] at X
  rw [w,c.wy,d.wy,← wd_congr fun i i1 i2 => c.lft i (by push_cast; omega) (by push_cast at i2; omega),
    ← wd_congr fun i i1 i2 => e i i1 (by omega),
    ← wd_congr fun i i1 i2 => d.rgt i i1 (by push_cast at i2 ⊢; omega)] at Y
  exact excl_spec ht hs (length_wd _ _ _) (by rw [length_wd]; omega) (by rw [length_wd]; omega)
    (length_wd _ _ _) X Y

/-- Changes with 5 equal letters on each side have 11. -/
theorem widen (hx : x ∈ Xs) (hy : y ∈ Xs) (h : Iso 5 TS x y) : Iso 11 TS x y := by
  intro j d
  obtain ⟨t,ht,a,h1,h2,c⟩ := h j d
  refine ⟨t,ht,a,h1,h2,c.wx,c.wy,?_,?_⟩
  · by_contra no
    push Not at no
    obtain ⟨i,i1,i2,i3⟩ := no
    obtain ⟨m,⟨m1,m2⟩,mm⟩ := Int.exists_greatest_of_bdd (P := fun i => i < a ∧ x i ≠ y i)
      ⟨a,fun z hz => hz.1.le⟩ ⟨i,i2,i3⟩
    have mi := mm i ⟨i2,i3⟩
    have m5 : m < a-5 := by by_contra q; exact m2 (c.lft m (by push_cast; omega) m1)
    obtain ⟨s,hs,b,b1,b2,e⟩ := h m m2
    have l := (fine_TS s hs).2.2.1
    have := mm _ ⟨by omega,e.last fine_TS hs⟩
    exact close hx hy hs ht e c (by omega) (by push_cast at i1; omega) fun q q1 q2 => by
      by_contra r; have := mm q ⟨q2,r⟩; omega
  · by_contra no
    push Not at no
    obtain ⟨i,i1,i2,i3⟩ := no
    obtain ⟨m,⟨m1,m2⟩,mm⟩ := Int.exists_least_of_bdd (P := fun i => a+t.1.length ≤ i ∧ x i ≠ y i)
      ⟨a+t.1.length,fun z hz => hz.1⟩ ⟨i,i1,i3⟩
    have mi := mm i ⟨i1,i3⟩
    have m5 : a+t.1.length+5 ≤ m := by by_contra q; exact m2 (c.rgt m m1 (by push_cast; omega))
    obtain ⟨s,hs,b,b1,b2,e⟩ := h m m2
    have l := (fine_TS s hs).2.2.1
    have := mm _ ⟨by omega,e.first fine_TS hs⟩
    exact close hx hy ht hs c e (by omega) (by push_cast at i2; omega) fun q q1 q2 => by
      by_contra r; have := mm q ⟨q1,r⟩; omega

lemma Fine.mono (f : Fine n A) {m : ℕ} (h : n ≤ m) : Fine m A := fun t ht => by
  obtain ⟨a,b,c,d⟩ := f t ht; exact ⟨a,b,c.trans h,d⟩

lemma Hyp.shift (h : Hyp F A B x y) (b : ℤ) : Hyp F A B (zsh b x) (zsh b y) :=
  ⟨zsh_mem_Xs h.mx b,zsh_mem_Xs h.my b,h.F2,h.fa,h.fb,h.dec,h.iso.shift b⟩

lemma Out.shift (o : Out F A x y b) : Out F A (zsh b x) (zsh b y) 0 := fun t ht a c ⟨u,v⟩ => by
  have := c.shift (-b)
  rw [zsh_zsh,zsh_zsh,neg_add_cancel,zsh_zero,zsh_zero] at this
  exact o t ht _ this ⟨by omega,by omega⟩

lemma Good.shift (g : Good F A x y b) : Good F A (zsh b x) (zsh b y) 0 where
  rx := by rw [isRS_zsh,zero_add]; exact g.rx
  ry := by rw [isRS_zsh,zero_add]; exact g.ry
  o0 := g.o0.shift
  o1 := fun t ht a c ⟨u,v⟩ => by
    have := c.shift (-b)
    rw [zsh_zsh,zsh_zsh,neg_add_cancel,zsh_zero,zsh_zero] at this
    exact g.o1 t ht _ this ⟨by omega,by omega⟩

/-- Two changes give two changes of suitable derivatives, closer together. -/
lemma Hyp.pair (h : Hyp 11 A B x y) (ht : t ∈ A) (hs : s ∈ A) (c : Ch 11 x y t a)
    (d : Ch 11 x y s a') (l : a < a') : ∃ x' ∈ Xs, ∃ y' ∈ Xs, Iso 5 B x' y' ∧
      ∃ t' ∈ B, ∃ s' ∈ B, ∃ i i', Ch 5 x' y' t' i ∧ Ch 5 x' y' s' i' ∧ i < i' ∧
        (x' i ≠ y' i → i'-i < a'-a) := by
  have g := (h.before ht c).shift
  have H := h.shift (a-1)
  have Nx := noTri_of_mem_Xs H.mx
  have Ny := noTri_of_mem_Xs H.my
  obtain ⟨t',ht',i,c',i1,i2,-⟩ := H.down_one g ht (c.shift _)
  obtain ⟨s',hs',i',d',j1,j2,-⟩ := H.down_one g hs (d.shift _)
  have ii : i < i' := (mono Nx g.rx).lt_iff_lt.1 (by omega)
  refine ⟨_,Dz_mem_Xs H.mx g.rx,_,Dz_mem_Xs H.my g.ry,H.iso_one g,t',ht',s',hs',i,i',c',d',ii,?_⟩
  intro ne
  have ax := adv Nx g.rx (show i+1 ≤ i' by omega)
  have ay := adv Ny g.ry (show i+1 ≤ i' by omega)
  have bx := rs_succ_eq Nx g.rx i
  have by' := rs_succ_eq Ny g.ry i
  revert ne bx by'
  generalize Dz (zsh (a-1) x) i = p, Dz (zsh (a-1) y) i = q
  cases p <;> cases q <;> simp only [val] <;> intro ne bx by' <;>
    first | exact absurd rfl ne | (simp at bx by'; omega)

lemma hyp_TS (hx : x ∈ Xs) (hy : y ∈ Xs) (h : Iso 5 TS x y) : Hyp 11 TS TS x y :=
  ⟨hx,hy,by omega,fine_TS.mono (by omega),fun s hs => ⟨(fine_TS s hs).1,(fine_TS s hs).2.1⟩,
    dec_TS,widen hx hy h⟩

lemma unique_TS : ∀ m : ℕ, ∀ {x y : ℤ → Bool}, x ∈ Xs → y ∈ Xs → Iso 5 TS x y →
    ∀ {t s : Wd × Wd} {a a' : ℤ}, t ∈ TS → s ∈ TS → Ch 5 x y t a → Ch 5 x y s a' → a < a' →
      a'-a = m → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x y hx hy I t s a a' ht hs c d l e
  have H := hyp_TS hx hy I
  have wide {t : Wd × Wd} {a : ℤ} (ht : t ∈ TS) (c : Ch 5 x y t a) : Ch 11 x y t a := by
    obtain ⟨u,hu,b,b1,b2,k⟩ := H.iso a (c.first fine_TS ht)
    have l1 := (fine_TS t ht).2; have l2 := (fine_TS u hu).2
    have z : b = a := by
      by_contra z
      exact k.first fine_TS hu (c.lft b (by push_cast; omega) (by omega))
    subst z
    have z : u.1.length = t.1.length := by
      rcases lt_trichotomy u.1.length t.1.length with q | q | q
      · exact absurd (k.rgt _ (by omega) (by push_cast; omega)) (c.last fine_TS ht)
      · exact q
      · exact absurd (c.rgt _ (by omega) (by push_cast; omega)) (k.last fine_TS hu)
    have p1 := k.wx; have p2 := k.wy
    rw [z,c.wx] at p1; rw [z,c.wy] at p2
    rwa [show t = u from Prod.ext p1 p2]
  obtain ⟨x',hx',y',hy',I',t',ht',s',hs',i,i',c',d',l',k⟩ := H.pair ht hs (wide ht c) (wide hs d) l
  have k := k (c'.first fine_TS ht')
  exact ih (i'-i).toNat (by omega) hx' hy' I' ht' hs' c' d' l' (by omega)

/-- **Rows of X which differ in isolated changes, decoded into TS, differ in one change at most.** -/
theorem single (h : Hyp 11 A TS x y) (ht : t ∈ A) (hs : s ∈ A) (c : Ch 11 x y t a)
    (d : Ch 11 x y s a') : a = a' := by
  by_contra ne
  wlog l : a < a' generalizing t s a a'
  · exact this hs ht d c (fun e => ne e.symm) (by omega)
  obtain ⟨x',hx',y',hy',I',t',ht',s',hs',i,i',c',d',l',-⟩ := h.pair ht hs c d l
  exact unique_TS (i'-i).toNat hx' hy' I' ht' hs' c' d' l' (by omega)

#print axioms single
end Kol.PP
