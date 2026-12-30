import BandJump

/-! Common placement of bands in one residue class, from a difference of ages that
persists at every precision (results/returns/occupied-ages). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
variable {a b d c g i j l m n p q r s t x y z u v D E F G N : ℕ}

/-- The positive difference `D` occurs between two ages at every precision. -/
def Pers (a d D : ℕ) := 0 < D ∧ ∀ p, ∃ i, Age a d p i ∧ Age a d p (i+D)

lemma cons_iff : Cons a d ↔ Pers a d 1 := ⟨fun h => ⟨one_pos,h⟩,fun h => h.2⟩

lemma width (ha : 3 ≤ a) (i : ℕ) : R a d i-L a i+2 ≤ R a d (i+1)-L a (i+1) := by
  have h := LL ha i
  have o := LR a d i
  have e1 : L a (i+1) = P (L a i)-1 := Function.iterate_succ_apply' left i a
  have e2 : R a d (i+1) = P (R a d i)+1 := Function.iterate_succ_apply' right i (a+d)
  have := SQ.P_add_ge o
  have := le_P (L a i)
  omega

lemma widthLt (ha : 3 ≤ a) (h : i < j) : R a d i-L a i < R a d j-L a j := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_lt h
  clear h
  induction e with
  | zero => have := width (d := d) ha i; simp only [Nat.add_zero]; omega
  | succ e ih =>
    have := width (d := d) ha (i+e+1)
    rw [show i+(e+1)+1 = i+e+1+1 by omega]
    omega

/-- An ordinary occurrence of one band word in another is a placement. -/
lemma occ (ha : 3 ≤ a) (l : L a j ≤ c) (r : c+(R a d i-L a i) ≤ R a d j)
    (w : seg c (c+(R a d i-L a i)) = wd a d i) : i ≤ j ∧ ∃ D, L a i+D = c ∧ Fit a d 0 i j D := by
  have o := LR a d i
  have ij : i ≤ j := by
    by_contra! h
    have := widthLt (d := d) ha h
    omega
  have := Lmono ha ij
  refine ⟨ij,c-L a i,by omega,⟨?_,rfl⟩,by omega,by omega⟩
  rw [show L a i+(c-L a i) = c by omega,
    show R a d i+(c-L a i) = c+(R a d i-L a i) by omega]
  exact w.symm

lemma Fit.age (ha : 3 ≤ a) (f : Fit a d q i n D) :
    ∃ k, n = i+k ∧ ∃ y, Pl a d (q+i) k y ∧ L a i+D = left^[i] y := by
  have o := LR a d i
  have h1 := f.lo
  have h2 := f.hi
  have le : i ≤ n := by
    by_contra! h
    have := widthLt (d := d) ha h
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨k,rfl,decodeBand' ha f.sh h1 h2⟩

lemma Fit.down (f : Fit a d q i n D) (h : p ≤ q) : Fit a d p i n D :=
  ⟨⟨f.sh.word,truncBits h f.sh.bits⟩,f.lo,f.hi⟩

/-- `g` divides all precise ages, and bands with congruent ages meet. -/
structure Cls (a d g : ℕ) : Prop where
  pos : 0 < g
  divis : ∃ p, ∀ i, Age a d p i → g ∣ i
  pair : ∀ q i j, i ≡ j [MOD g] → ∃ n D F, Fit a d q i n D ∧ Fit a d q j n F

lemma align (ha : 3 ≤ a) (h : Pers a d D) (q : ℕ) (e : ℕ) : ∀ i,
    ∃ n A B, Fit a d q i n A ∧ Fit a d q (i+D*e) n B := by
  induction e with
  | zero => exact fun i => ⟨i,0,0,⟨.zero _ _ _,le_rfl,le_rfl⟩,⟨.zero _ _ _,le_rfl,le_rfl⟩⟩
  | succ e ih =>
    intro i
    obtain ⟨s,h1,h2⟩ := h.2 (q+(i+D*(e+1)))
    obtain ⟨A,f⟩ := (h2.down (show q+i ≤ _ by omega)).fit ha
    obtain ⟨B,f'⟩ := h1.fit ha
    obtain ⟨m,A',B',k,k'⟩ := ih (i+(s+D))
    rw [show i+(s+D)+D*e = i+D*(e+1)+s by rw [Nat.mul_succ]; omega] at k'
    exact ⟨m,_,_,f.trans k,f'.trans k'⟩

/-- The residues modulo a persistent difference stabilise to the multiples of `g`. -/
theorem classes (ha : 3 ≤ a) (h : Pers a d D) : ∃ g, g ∣ D ∧ Cls a d g ∧
    ∃ p₀, ∀ p ≥ p₀, ∀ r, (∃ i, Age a d p i ∧ i ≡ r [MOD D]) ↔ g ∣ r := by
  classical
  obtain ⟨g,g0,gD,e⟩ := stable (d := d) ha h.1
  have ch (r : ℕ) : ∃ p, ¬ Stab a d D r → ∀ i, Age a d p i → ¬ i ≡ r [MOD D] := by
    by_cases h : Stab a d D r
    · exact ⟨0,fun h' => (h' h).elim⟩
    · unfold Stab at h
      push Not at h
      obtain ⟨p,hp⟩ := h
      exact ⟨p,fun _ => hp⟩
  choose f hf using ch
  let p₀ := (Finset.range D).sup f
  have dv (i : ℕ) (hi : Age a d p₀ i) : g ∣ i := by
    have st : Stab a d D (i%D) := by
      by_contra c
      exact hf _ c i (hi.down (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.mod_lt i h.1))))
        (Nat.mod_modEq i D).symm
    exact (e i).mp (st.congr (Nat.mod_modEq i D))
  refine ⟨g,gD,⟨g0,⟨p₀,dv⟩,fun q i j ij => ?_⟩,p₀,fun p hp r => ⟨?_,fun gr => (e r).mpr gr p⟩⟩
  · have w : i+(j+(D-1)*i) = j+D*i := by
      obtain ⟨c,rfl⟩ : ∃ c, D = c+1 := ⟨D-1,by have := h.1; omega⟩
      rw [Nat.add_sub_cancel,Nat.succ_mul]
      omega
    have gk : g ∣ j+(D-1)*i := by
      apply (Nat.modEq_zero_iff_dvd).mp
      apply Nat.ModEq.add_left_cancel' i
      rw [w]
      have : D*i ≡ 0 [MOD g] := (Nat.modEq_zero_iff_dvd).mpr (gD.mul_right i)
      exact (this.add_left j).trans ij.symm
    obtain ⟨s,A,sk⟩ := (e _).mpr gk (q+i)
    obtain ⟨B,f1⟩ := A.fit ha
    have cj : i+s ≡ j [MOD D] := by
      have := sk.add_left i
      rw [w] at this
      exact this.trans (by simp [Nat.ModEq])
    have two : ∃ n A B, Fit a d q (i+s) n A ∧ Fit a d q j n B := by
      rcases le_total (i+s) j with le | le
      · obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' le).mp cj
        obtain ⟨n,A,B,k,k'⟩ := align ha h q c (i+s)
        rw [← hc,Nat.add_sub_of_le le] at k'
        exact ⟨n,A,B,k,k'⟩
      · obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' le).mp cj.symm
        obtain ⟨n,A,B,k,k'⟩ := align ha h q c j
        rw [← hc,Nat.add_sub_of_le le] at k'
        exact ⟨n,B,A,k',k⟩
    obtain ⟨n,A',B',k,k'⟩ := two
    exact ⟨n,_,_,f1.trans k,k'⟩
  · rintro ⟨i,A,ir⟩
    exact ((ir.of_dvd gD).dvd_iff dvd_rfl).mp (dv i (A.down hp))

/-- Any finite list of bands of one class moves into one high band of that class,
keeping any number of mark bits. -/
theorem Cls.list (H : Cls a d g) (C : Chain a d) (q N r : ℕ) (l : List ℕ)
    (hl : ∀ i ∈ l, i ≡ r [MOD g]) :
    ∃ n ≥ N, n ≡ r [MOD g] ∧ ∀ i ∈ l, ∃ D, Fit a d q i n D := by
  have ha : 3 ≤ a := by have := C.lo; omega
  obtain ⟨p₀,dv⟩ := H.divis
  have cg {i n D : ℕ} (f : Fit a d (q+p₀) i n D) : n ≡ i [MOD g] := by
    obtain ⟨k,rfl,y,s,_⟩ := f.age ha
    have := dv k (Age.down ⟨y,s⟩ (by omega))
    exact (((Nat.modEq_zero_iff_dvd).mpr this).add_left i)
  suffices ∃ n ≥ N, n ≡ r [MOD g] ∧ ∀ i ∈ l, ∃ D, Fit a d (q+p₀) i n D by
    obtain ⟨n,h1,h2,h3⟩ := this
    exact ⟨n,h1,h2,fun i hi => (h3 i hi).imp fun _ f => f.down (by omega)⟩
  induction l with
  | nil =>
    obtain ⟨m,h,e⟩ := high H.pos r N
    exact ⟨m,h,e.symm,by simp⟩
  | cons i l ih =>
    obtain ⟨n,_,nr,h⟩ := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
    obtain ⟨m,D,F,f,f'⟩ := H.pair (q+p₀) i n ((hl i (by simp)).trans nr.symm)
    obtain ⟨k,hk,A⟩ := C.far (q+p₀+m) N
    obtain ⟨E,e⟩ := A.fit ha
    refine ⟨m+k,by omega,(cg e).trans ((cg f).trans (hl i (by simp))),fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_,f.trans e⟩
    · obtain ⟨T,t⟩ := h j hj
      exact ⟨_,(t.trans f').trans e⟩

/-- Two bands with precise enough ages inside one band have congruent ages. -/
theorem Cls.marker (H : Cls a d g) (ha : 3 ≤ a) : ∃ p₀, ∀ i ≥ p₀, ∀ n D,
    Fit a d 0 i n D → n ≡ i [MOD g] := by
  obtain ⟨p₀,dv⟩ := H.divis
  refine ⟨p₀,fun i hi n D f => ?_⟩
  obtain ⟨k,rfl,y,s,_⟩ := f.age ha
  have := dv k (Age.down ⟨y,s⟩ (by omega))
  exact ((Nat.modEq_zero_iff_dvd).mpr this).add_left i

/-- Without a persistent difference, long blocks of bands never meet. -/
theorem apart (ha : 3 ≤ a) (no : ∀ D, ¬ Pers a d D) (m : ℕ) :
    ∃ p, ∀ s ≤ m, ∀ t ≤ m, ∀ n D F, Fit a d 0 (p+s) n D → Fit a d 0 (p+t) n F → s = t := by
  classical
  have ch (D : ℕ) : ∃ p, 0 < D → ∀ i, Age a d p i → ¬ Age a d p (i+D) := by
    have := no D
    unfold Pers at this
    push Not at this
    by_cases h : 0 < D
    · obtain ⟨p,hp⟩ := this h
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using ch
  let p := (Finset.range (m+1)).sup f
  have key {s t n D F : ℕ} (tm : t ≤ m) (st : s < t) (f1 : Fit a d 0 (p+s) n D)
      (f2 : Fit a d 0 (p+t) n F) : False := by
    obtain ⟨k,e,y,h,_⟩ := f1.age ha
    obtain ⟨k',e',y',h',_⟩ := f2.age ha
    have le : f (t-s) ≤ p := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
    refine hf (t-s) (by omega) k' (Age.down ⟨y',h'⟩ (by omega)) ?_
    rw [show k'+(t-s) = k by omega]
    exact Age.down ⟨y,h⟩ (by omega)
  refine ⟨p,fun s hs t ht n D F f1 f2 => ?_⟩
  rcases Nat.lt_trichotomy s t with h | h | h
  · exact (key ht h f1 f2).elim
  · exact h
  · exact (key hs h f2 f1).elim

/-- Consecutive ages at every precision amount to a persistent difference with
no common divisor. -/
theorem cons_gcd (ha : 3 ≤ a) : Cons a d ↔ (∃ D, Pers a d D) ∧
    ∀ p g, (∀ i, Age a d p i → g ∣ i) → g = 1 := by
  constructor
  · refine fun h => ⟨⟨1,cons_iff.mp h⟩,fun p g hg => ?_⟩
    obtain ⟨i,h1,h2⟩ := h p
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (hg i h1)).mp (hg _ h2))
  · rintro ⟨⟨D,h⟩,co⟩ p
    obtain ⟨g,_,H,_⟩ := classes ha h
    obtain ⟨p₀,dv⟩ := H.divis
    obtain rfl := co p₀ g dv
    obtain ⟨n,A,B,f,f'⟩ := H.pair 0 p (p+1) (by simp [Nat.ModEq,Nat.mod_one])
    obtain ⟨k,e,y,s,_⟩ := f.age ha
    obtain ⟨k',e',y',s',_⟩ := f'.age ha
    refine ⟨k',Age.down ⟨y',s'⟩ (by omega),?_⟩
    rw [show k'+1 = k by omega]
    exact Age.down ⟨y,s⟩ (by omega)

#print axioms classes
#print axioms Cls.list
#print axioms Cls.marker
#print axioms apart
#print axioms cons_gcd
end Kol.Band
