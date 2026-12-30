import ForcedGap

/-! forced-columns, "Two aligned occurrences" and "Forcing all bits": a word which lies inside one of
its own later images determines the whole starting column of its late occurrences. -/
namespace Kol.Forced
open List TT Set
variable {x y z : ℤ → Bool} {W v : List Bool} {M : ℕ}

/-- The images of v along a list of colours. -/
def ex : List Bool → List Bool → List Bool
  | [],v => v
  | c::cs,v => ex cs (E c v)

/-- Every image contains W. -/
def Has (W : List Bool) : List Bool → List Bool → Prop
  | [],_ => True
  | c::cs,v => W <:+: E c v ∧ Has W cs (E c v)

lemma infix_seg {x L : ℕ} {u w : List Bool} (h : u <:+: w) (e : seg x (x+L) = w) :
    ∃ t, seg (x+t) (x+t+u.length) = u := by
  obtain ⟨A,B,rfl⟩ := h
  have l := congrArg List.length e
  simp only [length_seg,length_append] at l
  have a := seg_append (show x ≤ x+A.length by omega) (show x+A.length ≤ x+L by omega)
  have b := seg_append (show x+A.length ≤ x+A.length+u.length by omega)
    (show x+A.length+u.length ≤ x+L by omega)
  rw [e,← b,List.append_assoc] at a
  have r := append_inj a.symm (by rw [length_seg]; omega)
  have r' := append_inj r.2 (by rw [length_seg]; omega)
  exact ⟨A.length,r'.1.symm⟩

lemma phs_add (m n : ℕ) : ∀ x, phs (m+n) x = phs m x ++ phs n (P^[m] x) := by
  induction m with
  | zero => intro x; rw [Nat.zero_add]; rfl
  | succ m ih =>
    intro x
    rw [show m+1+n = m+n+1 by ring,phs_succ,phs_succ,ih]; rfl

/-- The first bits are forced, since the other colour would bring back the exchange of W. -/
lemma column (late : ∀ a ≥ M, seg a (a+W.length) ≠ DZ.cw W) : ∀ (cs v : List Bool) (x : ℕ), M ≤ x →
    Has W cs v → seg x (x+v.length) = v → phs cs.length x = cs ∧
      seg (P^[cs.length] x) (P^[cs.length] x+(ex cs v).length) = ex cs v
  | [],v,x,_,_,e => ⟨by simp [phs],e⟩
  | c::cs,v,x,hx,h,e => by
    have s := E_seg (show x ≤ x+v.length by omega)
    rw [e] at s
    have pm := P_mono (show x ≤ x+v.length by omega)
    have l := congrArg List.length s
    rw [length_seg] at l
    rw [show P (x+v.length) = P x+(E x.bodd v).length by omega] at s
    have c' : x.bodd = c := by
      by_contra ne
      have b : x.bodd = !c := Bool.eq_not.2 ne
      have i : DZ.cw W <:+: E x.bodd v := by
        rw [b,E_not_map]; exact h.1.map _
      obtain ⟨t,ht⟩ := infix_seg i s.symm
      have := le_P x
      exact late (P x+t) (by omega) (by rwa [DZ.length_cw] at ht)
    rw [c'] at s
    obtain ⟨a,b⟩ := column late cs (E c v) (P x) (hx.trans (le_P x)) h.2 s.symm
    exact ⟨by rw [length_cons,phs_succ,c',a],b⟩

lemma back {p X Y t : ℕ} (e : seg X (X+t) = seg Y (Y+t)) (h : phs p (X+t) = phs p (Y+t)) :
    phs p X = phs p Y := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [show X+(t+1) = X+t+1 by ring,show Y+(t+1) = Y+t+1 by ring,seg_snoc (by omega),
      seg_snoc (by omega)] at e
    have q := append_inj e (by rw [length_seg,length_seg]; omega)
    exact ih q.1 ((Dek.phs_step_iff (List.cons.inj q.2).1).1 h)

/-- **Forcing all bits.** -/
theorem forced {cs : List Bool} (late : ∀ a ≥ M, seg a (a+W.length) ≠ DZ.cw W) (ne : cs ≠ [])
    (h : Has W cs v) (i : v <:+: ex cs v) (p : ℕ) : ∀ x y : ℕ, M ≤ x → M ≤ y →
      seg x (x+v.length) = v → seg y (y+v.length) = v → phs p x = phs p y := by
  have pos := length_pos_iff.2 ne
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro x y hx hy ex' ey
  obtain ⟨a1,a2⟩ := column late cs v x hx h ex'
  obtain ⟨b1,b2⟩ := column late cs v y hy h ey
  rcases le_or_gt p cs.length with l | l
  · rw [← take_phs l,← take_phs l,a1,b1]
  · obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_lt l
    rw [show cs.length+p+1 = cs.length+(p+1) by ring,phs_add cs.length,phs_add cs.length,a1,b1]
    congr 1
    obtain ⟨A,B,q⟩ := i
    have gen : ∀ X L : ℕ, seg X (X+L) = ex cs v → seg X (X+A.length) = A ∧
        seg (X+A.length) (X+A.length+v.length) = v := fun X L e => by
      have l := congrArg List.length e
      rw [← q] at l e
      simp only [length_seg,length_append] at l
      have a := seg_append (show X ≤ X+A.length by omega) (show X+A.length ≤ X+L by omega)
      have b := seg_append (show X+A.length ≤ X+A.length+v.length by omega)
        (show X+A.length+v.length ≤ X+L by omega)
      rw [e,← b,List.append_assoc] at a
      have r := append_inj a.symm (by rw [length_seg]; omega)
      exact ⟨r.1.symm,(append_inj r.2 (by rw [length_seg]; omega)).1.symm⟩
    obtain ⟨a3,a4⟩ := gen _ _ a2
    obtain ⟨b3,b4⟩ := gen _ _ b2
    have gx := le_P_iter cs.length x
    have gy := le_P_iter cs.length y
    exact back (a3.trans b3.symm) (ih (p+1) (by omega) _ _ (by omega) (by omega) a4 b4)

/-! ### Rows of the hull -/

/-- A whole copy of W within m of the origin. -/
def Near (W : List Bool) (m : ℤ) (y : ℤ → Bool) := ∃ a, -m ≤ a ∧ a+W.length ≤ m ∧ wd y a W.length = W

lemma sub_wd {u s w : ℤ} {n : ℕ} (us : u ≤ s) (sw : s+n ≤ w) :
    wd z s n <:+: wd z u (w-u).toNat := by
  refine ⟨wd z u (s-u).toNat,wd z (s+n) (w-(s+n)).toNat,?_⟩
  have a := wd_add z u (s-u).toNat n
  rw [show u+((s-u).toNat:ℤ) = s by omega] at a
  have b := wd_add z u ((s-u).toNat+n) (w-(s+n)).toNat
  rw [show u+(((s-u).toNat+n:ℕ):ℤ) = s+n by omega] at b
  rw [← a,← b]; congr 1; omega

/-- The image of an interval of runs. -/
lemma image (hx : NoTri z) (h0 : IsRS z 0) {u w : ℤ} (uw : u ≤ w) :
    wd z (rs z u) (rs z w-rs z u).toNat = E (z (rs z u)) (wd (Dz z) u (w-u).toNat) := by
  have hy : NoTri (zsh (rs z u) z) := hx.zsh _
  have hy0 : IsRS (zsh (rs z u) z) 0 := isRS_zsh.mpr (by simpa using isRS_rs hx h0 u)
  have := wd_rs hy hy0 (w-u).toNat
  rw [rs_shift hx h0,Dz_shift hx h0,wd_zsh,wd_zsh,zsh_apply,zero_add,zero_add,
    show u+((w-u).toNat:ℤ) = w by omega] at this
  exact this

/-- Each step enlarges a margin by about a third. -/
lemma grow (hx : NoTri z) (h0 : IsRS z 0) (hd : NoTri (Dz z)) (n : ℕ) :
    4*(n:ℤ)-2 ≤ 3*rs z n ∧ 3*rs z (-n) ≤ -(4*(n:ℤ))+2 := by
  have m : ∀ q : ℕ, 4*(q:ℤ) ≤ rs z (3*q) ∧ rs z (-(3*q)) ≤ -(4*(q:ℤ)) := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      have a := three hx h0 hd (3*q)
      have b := three hx h0 hd (-(3*(q+1)))
      rw [show -(3*((q:ℤ)+1))+3 = -(3*q) by ring] at b
      push_cast
      rw [show 3*((q:ℤ)+1) = 3*q+3 by ring] at b ⊢
      omega
  have a := m (n/3)
  have b := adv hx h0 (show 3*((n/3:ℕ):ℤ) ≤ n by omega)
  have c := adv hx h0 (show -(n:ℤ) ≤ -(3*((n/3:ℕ):ℤ)) by omega)
  omega

/-- The images of a window around the origin, d levels down. -/
theorem chain {m : ℤ} (m0 : 0 ≤ m) : ∀ (d : ℕ) (u w : ℤ), (∀ l ≤ d, Dz^[l] z ∈ Xs) →
    (∀ l < d, Dz^[l] z ∈ Bs ∧ Near W m (Dz^[l] z)) → u ≤ -m → m ≤ w →
    ∃ cs : List Bool, cs.length = d ∧ Has W cs (wd (Dz^[d] z) u (w-u).toNat) ∧ ∃ u' w',
      ex cs (wd (Dz^[d] z) u (w-u).toNat) = wd z u' (w'-u').toNat ∧ u' ≤ u ∧ w ≤ w' ∧
      (1 ≤ d → 3*u' ≤ 4*u+2 ∧ 4*w-2 ≤ 3*w')
  | 0,u,w,_,_,_,_ => ⟨[],rfl,trivial,u,w,rfl,le_rfl,le_rfl,by omega⟩
  | d+1,u,w,hz,h,hu,hw => by
    obtain ⟨hb,a,a1,a2,a3⟩ := h d (by omega)
    have T := noTri_of_mem_Xs (hz d (by omega))
    have h0 := mem_Bs_iff.1 hb
    have hd : Dz^[d+1] z = Dz (Dz^[d] z) := Function.iterate_succ_apply' _ _ _
    have TD := noTri_of_mem_Xs (hz (d+1) le_rfl)
    have ch := chain m0 d
    rw [hd] at TD ⊢
    generalize Dz^[d] z = y at *
    have g1 := (grow T h0 TD w.toNat).1
    have g2 := (grow T h0 TD (-u).toNat).2
    rw [show ((w.toNat:ℕ):ℤ) = w by omega] at g1
    rw [show (((-u).toNat:ℕ):ℤ) = -u by omega,neg_neg] at g2
    have e1 := adv T h0 (show 0 ≤ w by omega)
    have e2 := adv T h0 (show u ≤ 0 by omega)
    rw [rs_zero] at e1 e2
    have im := image T h0 (show u ≤ w by omega)
    obtain ⟨cs,l,H,u',w',e,b1,b2,_⟩ := ch (rs y u) (rs y w) (fun l hl => hz l (by omega))
      (fun l hl => h l (by omega)) (by omega) (by omega)
    refine ⟨y (rs y u)::cs,by simp [l],⟨?_,?_⟩,u',w',?_,by omega,by omega,fun _ => by omega⟩
    · rw [← im,← a3]
      exact sub_wd (by omega) (by omega)
    · rw [← im]; exact H
    · rw [ex,← im]; exact e

/-- Copies of V near the origin at the levels 0 and d force the column of V. -/
theorem two_copies (late : ∀ a ≥ M, seg a (a+W.length) ≠ DZ.cw W)
    {n d : ℕ} (hz : ∀ l ≤ d, Dz^[l] z ∈ Xs) (n1 : 60 ≤ n) (d1 : 1 ≤ d) (vn : v.length = n)
    (h : ∀ l < d, Dz^[l] z ∈ Bs ∧ Near W (n/3:ℕ) (Dz^[l] z)) {s t : ℕ} (hs : s < n/12) (ht : t < n/12)
    (es : wd z (-(n/2:ℕ)+s) n = v) (et : wd (Dz^[d] z) (-(n/2:ℕ)+t) n = v) (p x y : ℕ)
    (hx : M ≤ x) (hy : M ≤ y) (ex' : seg x (x+n) = v) (ey : seg y (y+n) = v) :
    phs p x = phs p y := by
  obtain ⟨cs,l,H,u',w',e,_,_,g⟩ := chain (by omega) d (-(n/2:ℕ)+t) (-(n/2:ℕ)+t+n) hz h
    (by omega) (by omega)
  have g := g d1
  rw [show (-((n/2:ℕ):ℤ)+t+n-(-((n/2:ℕ):ℤ)+t)).toNat = n by omega,et] at H e
  refine forced late (cs := cs) (by rintro rfl; simp at l; omega) H ?_ p x y hx hy
    (by rwa [vn]) (by rwa [vn])
  rw [e,← es]
  exact sub_wd (by omega) (by omega)

#print axioms two_copies
