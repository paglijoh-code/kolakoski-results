import PalEvents

/-! parity-palindromes, §1: two rows with one parity record differ in one short word at most. -/
namespace Kol.PP
open TT Set Forced

/-- The three trimmed changes, in both orders. -/
def T0 : Tb :=
  let a := false; let b := true
  [([a,a,b],[b,a,a]), ([b,a,a],[a,a,b]),
   ([a,a,b,a,b],[b,a,b,a,a]), ([b,a,b,a,a],[a,a,b,a,b]),
   ([a,a,b,a,a,b],[b,a,a,b,a,a]), ([b,a,a,b,a,a],[a,a,b,a,a,b])]

theorem dec_T0 : Dec T0 TS := by decide +kernel
theorem fine_T0 : Fine 6 T0 := by decide

variable {x y : ℤ → Bool} {p q : ℤ → ℤ} {i j k e e' D : ℤ} {m m' n : ℕ} {t s : Wd × Wd}

/-- Event i lies strictly inside a change. -/
def In (p q : ℤ → ℤ) (i : ℤ) : Prop := ∃ e, ∃ m : ℕ, Blk (cc p q) e m ∧ e < i ∧ i ≤ e+m

lemma Blk.ne (B : Blk (cc p q) e m) : gp p e ≠ gp q e ∧ gp p (e+m) ≠ gp q (e+m) := by
  have a := B.fst; have b := B.lst
  simp only [cc, Prod.mk.injEq] at a b; omega

lemma Blk.out (B : Blk (cc p q) e m) : ¬ In p q e := by
  rintro ⟨e',m',B',h1,h2⟩
  have := B'.m12; have := B.m12
  exact B'.ne.1 (B.far e' (by omega) (by omega) (by omega) (by omega))

lemma Blk.gaps (B : Blk (cc p q) e m) (h : Rec x y p q) :
    p (e+m+1)-p e = q (e+m+1)-q e := by
  have a := B.fst; have b := B.lst
  have u := h.ex.gp_eq e; have v := h.ey.gp_eq e
  have u' := h.ex.gp_eq (e+m); have v' := h.ey.gp_eq (e+m)
  simp only [cc, Prod.mk.injEq] at a b
  rcases B.m12 with rfl | rfl
  · push_cast at *; omega
  · have w := h.ex.gp_eq (e+1); have w' := h.ey.gp_eq (e+1)
    have d := B.mid rfl
    simp only [cc, Prod.mk.injEq] at d
    rw [add_assoc,one_add_one_eq_two] at w w'
    push_cast at *; omega

lemma Rec.const (h : Rec x y p q) (hi : ¬ In p q i) : ∀ n : ℕ, ¬ In p q (i+n) →
    p (i+n)-q (i+n) = p i-q i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases n with _ | n
  · simp
  have z : i+((n+1:ℕ):ℤ) = i+n+1 := by push_cast; ring
  rw [z] at hn ⊢
  by_cases o : In p q (i+n)
  · obtain ⟨e,m,B,h1,h2⟩ := o
    have w : i+(n:ℤ) = e+m := by
      by_contra w; exact hn ⟨e,m,B,by omega,by omega⟩
    have l : i ≤ e := by
      by_contra l; exact hi ⟨e,m,B,by omega,by omega⟩
    have := ih (e-i).toNat (by omega) (by
      rw [show i+((e-i).toNat:ℤ) = e by omega]; exact B.out)
    rw [show i+((e-i).toNat:ℤ) = e by omega] at this
    have := B.gaps h
    rw [w]; omega
  · have g : gp p (i+n) = gp q (i+n) := by
      by_contra g
      obtain ⟨e,m,B,E⟩ := h.blk g
      have := B.m12
      rcases E with E | E
      · exact hn ⟨e,m,B,by omega,by omega⟩
      · exact o ⟨e,m,B,by omega,by omega⟩
    have := ih n (by omega) o
    have := h.ex.gp_eq (i+n); have := h.ey.gp_eq (i+n)
    omega

/-- One shift registers all events outside the changes. -/
lemma Rec.reg (h : Rec x y p q) : ∃ D, ∀ i, ¬ In p q i → p i = q i+D := by
  obtain ⟨b,hb⟩ : ∃ b, ¬ In p q b := by
    by_cases o : In p q 0
    · obtain ⟨e,m,B,-⟩ := o; exact ⟨e,B.out⟩
    · exact ⟨0,o⟩
  refine ⟨p b-q b,fun i hi => ?_⟩
  rcases le_total b i with l | l
  · have := h.const hb (i-b).toNat (by rwa [show b+((i-b).toNat:ℤ) = i by omega])
    rw [show b+((i-b).toNat:ℤ) = i by omega] at this; omega
  · have := h.const hi (b-i).toNat (by rwa [show i+((b-i).toNat:ℤ) = b by omega])
    rw [show i+((b-i).toNat:ℤ) = b by omega] at this; omega

/-- Letters agree between two common events. -/
lemma agree (h : Ev x p) (h' : Ev y q) (e0 : p i = q i) (e1 : p (i+1) = q (i+1)) (h1 : p i ≤ j)
    (h2 : j ≤ p (i+1)) : x j = y j := by
  rcases h1.eq_or_lt with z | z
  · rw [← z,h.mem,e0,h'.mem]
  rcases h2.eq_or_lt with w | w
  · rw [w,h.mem,e1,h'.mem]
  · rw [h.no z w,h'.no (e0 ▸ z) (e1 ▸ w)]

lemma Ev.far (h : Ev x p) (i : ℤ) (n : ℕ) : p i+n ≤ p (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := h.lt (i+n)
    rw [show i+((n+1:ℕ):ℤ) = i+n+1 by push_cast; ring]; push_cast; omega

/-- A block of unequal gaps is a change from T0. -/
lemma Blk.ch (B : Blk (cc p q) e m) (h : Rec x y p q) (h0 : p e = q e) :
    ∃ t ∈ T0, Ch 11 x y t (p e+1) ∧ p e+1+t.1.length = p (e+m+1) := by
  have g := B.gaps h
  have wx := h.ex.words (noTri_of_mem_Xs h.mx) e (m+1)
  have wy := h.ey.words (noTri_of_mem_Xs h.my) e (m+1)
  have z : e+((m+1:ℕ):ℤ) = e+m+1 := by push_cast; ring
  rw [z] at wx wy
  rw [← g,← h0] at wy
  have key : ∃ t ∈ T0, (true :: (G (gp p) e (m+1)).flatMap gw) = [true]++(t.1++[true]) ∧
      (true :: (G (gp q) e (m+1)).flatMap gw) = [true]++(t.2++[true]) := by
    have a := B.fst; have b := B.lst
    simp only [cc, Prod.mk.injEq] at a b
    rcases B.m12 with rfl | rfl
    · rw [G_add,G_add,G_one,G_one,G_one,G_one,b.1,b.2]
      rcases a with ⟨a1,a2⟩ | ⟨a1,a2⟩ <;> rw [a1,a2] <;> decide
    · have d := B.mid rfl
      simp only [cc, Prod.mk.injEq] at d
      have k (c : ℤ → ℕ) : G c e (2+1) = [c e,c (e+1),c (e+(2:ℕ))] := by
        rw [G_succ,show (2:ℕ) = 1+1 by rfl,G_succ,G_one]
        congr 3; push_cast; ring_nf
      rw [k,k,b.1,b.2]
      rcases a with ⟨a1,a2⟩ | ⟨a1,a2⟩ <;> rcases d with ⟨d1,d2⟩ | ⟨d1,d2⟩ <;>
        rw [a1,a2,d1,d2] <;> decide
  obtain ⟨t,ht,k1,k2⟩ := key
  rw [k1] at wx; rw [k2] at wy
  have f := (fine_T0 t ht).1
  have l := congrArg List.length wx
  simp only [length_wd, List.length_append, List.length_singleton] at l
  have l2 : p e+1+t.1.length = p (e+m+1) := by have := h.ex.mono (show e < e+m+1 by omega); omega
  have cut (v : ℤ → Bool) (u : Wd) (ul : u.length = t.1.length)
      (w : wd v (p e) (1+(p (e+m+1)-p e).toNat) = [true]++(u++[true])) :
      wd v (p e+1) t.1.length = u := by
    rw [show 1+(p (e+m+1)-p e).toNat = 1+(t.1.length+1) by omega,wd_add,wd_add] at w
    have w := (List.append_inj w (by simp)).2
    have := (List.append_inj w (by simp [ul])).1
    simpa using this
  have m12 := B.m12
  -- events agree on both sides
  have L : ∀ n : ℕ, n ≤ 19 → p (e-n) = q (e-n) := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      have := ih (by omega)
      have a := B.far (e-((n+1:ℕ):ℤ)) (by push_cast; omega) (by push_cast; omega)
        (by push_cast; omega) (by push_cast; omega)
      have u := h.ex.gp_eq (e-((n+1:ℕ):ℤ)); have v := h.ey.gp_eq (e-((n+1:ℕ):ℤ))
      simp only [cc] at a
      rw [show e-((n+1:ℕ):ℤ)+1 = e-n by push_cast; ring] at u v
      omega
  have R : ∀ n : ℕ, n ≤ 19 → p (e+m+1+n) = q (e+m+1+n) := by
    intro n
    induction n with
    | zero => intro _; simp; omega
    | succ n ih =>
      intro hn
      have := ih (by omega)
      have a := B.far (e+m+1+n) (by omega) (by omega) (by omega) (by omega)
      have u := h.ex.gp_eq (e+m+1+n); have v := h.ey.gp_eq (e+m+1+n)
      simp only [cc] at a
      rw [show e+m+1+((n+1:ℕ):ℤ) = e+m+1+n+1 by push_cast; ring]
      omega
  refine ⟨t,ht,⟨cut x _ rfl wx,cut y _ f wy,fun j j1 j2 => ?_,fun j j1 j2 => ?_⟩,l2⟩
  · obtain ⟨i,i1,i2⟩ := h.ex.floor j
    have a : i ≤ e := by
      by_contra c; have := h.ex.mono (show e < i by omega); omega
    have b : e-19 ≤ i := by
      by_contra c
      have := h.ex.far (e-19) 19
      rw [Nat.cast_ofNat,sub_add_cancel] at this
      have := h.ex.mono.monotone (show i+1 ≤ e-19 by omega)
      push_cast at j1; omega
    rcases a.eq_or_lt with z | z
    · subst z
      rw [show j = p i by omega,h.ex.mem,h0,h.ey.mem]
    have u := L (e-i).toNat (by omega)
    have v := L (e-i-1).toNat (by omega)
    rw [show e-((e-i).toNat:ℤ) = i by omega] at u
    rw [show e-((e-i-1).toNat:ℤ) = i+1 by omega] at v
    exact agree h.ex h.ey u v i1 i2.le
  · obtain ⟨i,i1,i2⟩ := h.ex.floor j
    have a : e+m+1 ≤ i := by
      by_contra c; have := h.ex.mono.monotone (show i+1 ≤ e+m+1 by omega); omega
    have b : i < e+m+1+19 := by
      by_contra c
      have := h.ex.far (e+m+1) 19
      have := h.ex.mono.monotone (show e+m+1+((19:ℕ):ℤ) ≤ i by push_cast; omega)
      push_cast at *; omega
    have u := R (i-(e+m+1)).toNat (by omega)
    have v := R (i+1-(e+m+1)).toNat (by omega)
    rw [show e+m+1+((i-(e+m+1)).toNat:ℤ) = i by omega] at u
    rw [show e+m+1+((i+1-(e+m+1)).toNat:ℤ) = i+1 by omega] at v
    exact agree h.ex h.ey u v i1 i2.le

/-- With registered events, the rows differ in isolated changes. -/
lemma Rec.iso (h : Rec x y p q) (reg : ∀ i, ¬ In p q i → p i = q i) : Iso 11 T0 x y := by
  intro j d
  obtain ⟨i,i1,i2⟩ := h.ex.floor j
  have key : ∃ e m, Blk (cc p q) e m ∧ e ≤ i ∧ i ≤ e+m := by
    by_contra c
    push Not at c
    have a : ¬ In p q i := fun ⟨e,m,B,u,v⟩ => by have := c e m B (by omega); omega
    have b : ¬ In p q (i+1) := fun ⟨e,m,B,u,v⟩ => by have := c e m B (by omega); omega
    exact d (agree h.ex h.ey (reg _ a) (reg _ b) i1 i2.le)
  obtain ⟨e,m,B,u,v⟩ := key
  have h0 := reg e B.out
  obtain ⟨t,ht,c,l⟩ := B.ch h h0
  refine ⟨t,ht,_,?_,?_,c⟩
  · have := h.ex.mono.monotone u
    by_contra w
    have z : j = p e := by omega
    apply d
    rw [z,h.ex.mem,h0,h.ey.mem]
  · rw [l]
    exact i2.trans_le (h.ex.mono.monotone (by omega))

lemma cc_shift (D : ℤ) : cc p (fun i => q i+D) = cc p q := by
  funext i; simp [cc,gp]

lemma Rec.shift (h : Rec x y p q) (D : ℤ) (hD : D % 2 = 0) :
    Rec x (zsh (-D) y) p (fun i => q i+D) :=
  ⟨h.ex,h.ey.shift D,h.mx,zsh_mem_Xs h.my _,fun i => by have := h.par i; omega⟩

/-- The registered situation. -/
lemma Rec.good (h : Rec x y p q) : ∃ D, D % 2 = 0 ∧ (∀ i, ¬ In p q i → p i = q i+D) ∧
    Hyp 11 T0 TS x (zsh (-D) y) := by
  obtain ⟨D,hD⟩ := h.reg
  have D2 : D % 2 = 0 := by
    obtain ⟨b,hb⟩ : ∃ b, ¬ In p q b := by
      by_cases o : In p q 0
      · obtain ⟨e,m,B,-⟩ := o; exact ⟨e,B.out⟩
      · exact ⟨0,o⟩
    have := hD b hb; have := h.par b; omega
  refine ⟨D,D2,hD,h.mx,zsh_mem_Xs h.my _,by omega,fine_T0.mono (by omega),
    fun s hs => ⟨(fine_TS s hs).1,(fine_TS s hs).2.1⟩,dec_T0,?_⟩
  refine (h.shift D D2).iso fun i hi => hD i ?_
  rwa [In,cc_shift] at hi

/-- **One record leaves one change at most**, in terms of the events. -/
theorem Rec.events (h : Rec x y p q) : ∃ D, (∀ i, p i = q i+D) ∨
    ∃ e, ∃ m : ℕ, Blk (cc p q) e m ∧ ∀ i, (i ≤ e ∨ e+m < i) → p i = q i+D := by
  obtain ⟨D,D2,hD,H⟩ := h.good
  refine ⟨D,?_⟩
  by_cases c : ∃ e m, Blk (cc p q) e m
  · obtain ⟨e,m,B⟩ := c
    refine .inr ⟨e,m,B,fun i hi => hD i ?_⟩
    rintro ⟨e',m',B',u,v⟩
    have S := h.shift D D2
    have C (e : ℤ) (m : ℕ) (B : Blk (cc p q) e m) : ∃ t ∈ T0, Ch 11 x (zsh (-D) y) t (p e+1) := by
      have B2 : Blk (cc p fun i => q i+D) e m := by rw [cc_shift]; exact B
      obtain ⟨t,ht,c,-⟩ := B2.ch S (hD e B.out)
      exact ⟨t,ht,c⟩
    obtain ⟨t,ht,c⟩ := C e m B
    obtain ⟨t',ht',c'⟩ := C e' m' B'
    have ee : e = e' := h.ex.mono.injective (by have := single H ht ht' c c'; omega)
    subst ee
    have := B.m12; have := B'.m12
    by_cases l : m' ≤ m
    · omega
    · exact B.ne.2 (B'.far (e+m) (by omega) (by omega) (by omega) (by omega))
  · exact .inl fun i => hD i fun ⟨e,m,B,_⟩ => c ⟨e,m,B⟩

/-- **Two marked rows of X with one parity record agree after a shift, or differ in one interval
by one of the trimmed replacements 112/211, 11212/21211, 112112/211211.** -/
theorem Rec.rows (h : Rec x y p q) : ∃ D, (∀ j, x j = y (j-D)) ∨ ∃ t ∈ T0, ∃ a,
    wd x a t.1.length = t.1 ∧ wd y (a-D) t.1.length = t.2 ∧
      ∀ j, (j < a ∨ a+t.1.length ≤ j) → x j = y (j-D) := by
  obtain ⟨D,D2,hD,H⟩ := h.good
  refine ⟨D,?_⟩
  by_cases c : ∃ j, x j ≠ zsh (-D) y j
  · obtain ⟨j,hj⟩ := c
    obtain ⟨t,ht,a,-,-,c⟩ := H.iso j hj
    refine .inr ⟨t,ht,a,c.wx,by have := c.wy; rwa [wd_zsh] at this,fun i hi => ?_⟩
    by_contra w
    obtain ⟨t',ht',a',u,v,c'⟩ := H.iso i w
    have := single H ht ht' c c'
    subst this
    rcases hi with hi | hi
    · omega
    · exact c'.last fine_T0 ht' (c.rgt _ (by
        by_contra r; exact absurd (c.last fine_T0 ht) (by
          rw [not_not]; exact c'.rgt _ (by omega) (by
            have := (fine_T0 t ht).2.2.1; have := (fine_T0 t' ht').2.1; push_cast; omega)))
        (by have := (fine_T0 t ht).2.1; have := (fine_T0 t' ht').2.2.1; push_cast; omega))
  · push Not at c
    exact .inl c

/-- **No parity record of a row of X is periodic.** -/
theorem aperiodic (hx : x ∈ Xs) (h : Ev x p) (n : ℕ) (n0 : n ≠ 0) :
    ¬ ∀ i, p (i+n) % 2 = p i % 2 := by
  intro per
  have R : Rec x x (fun i => p (i+n)) p := ⟨h.move n,h,hx,hx,per⟩
  obtain ⟨D,hD⟩ := R.events
  have : ∃ I, ∀ i, I ≤ i → p (i+n) = p i+D := by
    rcases hD with hD | ⟨e,m,-,hD⟩
    · exact ⟨0,fun i _ => hD i⟩
    · exact ⟨e+m+1,fun i hi => hD i (.inr (by omega))⟩
  obtain ⟨I,hI⟩ := this
  have D0 : 0 < D := by
    have := hI I le_rfl; have := h.mono (show I < I+n by omega); omega
  have key (j : ℤ) (hj : p I ≤ j) : x j = x (j+D) := by
    obtain ⟨i,i1,i2⟩ := h.floor j
    have a : I ≤ i := by
      by_contra c; have := h.mono.monotone (show i+1 ≤ I by omega); omega
    have u := hI i a
    have v := hI (i+1) (by omega)
    rcases i1.eq_or_lt with z | z
    · rw [← z,← u,h.mem,h.mem]
    · rw [h.no z i2,h.no (i := i+n) (by omega) (by
        rw [show i+(n:ℤ)+1 = i+1+n by ring]; omega)]
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, D = d := ⟨D.toNat,by omega⟩
  refine apart hx (n := 6*d) (p := d) (by omega) (by omega) le_rfl (p I) ?_
  rw [wd,wd]
  congr 1
  funext i
  rw [key _ (by omega)]
  congr 1; ring

#print axioms aperiodic
#print axioms Rec.events
#print axioms Rec.rows
end Kol.PP
