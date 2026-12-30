import BandSplit

/-! Return distances when expansion keeps a parity lock: two classes of bands,
exactly one of them closed under exchange of the letters
(results/returns/two-phase-locks). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.OM
variable {a b d c g i j m n p q r s t x y z u v D X M h : ℕ} {W V U : List Bool} {β γ : Bool}

/-- The two-phase setting. `c` is the residue of the exchange-closed phase `Y`. -/
structure Ph (a d c : ℕ) : Prop where
  C : Chain a d
  H : Period a d 2
  hi : Hi a d 2 (c+1)
  cl : Closed a d 2 c

/-- `U` starts at `x` inside band `j` of the phase `Y`. -/
structure Oc (a d c j x : ℕ) (U : List Bool) : Prop where
  cls : j ≡ c [MOD 2]
  lo : L a j ≤ x
  hi : x+U.length ≤ R a d j
  word : seg x (x+U.length) = U

/-- All starts of `W` in `Y` have parity `β`. -/
def Lk (a d c : ℕ) (W : List Bool) (β : Bool) := ∀ j x, Oc a d c j x W → x.bodd = β

/-- The padded expansion of `W` from a cut of parity `β`. -/
def grown (β : Bool) (W : List Bool) := [!β] ++ E β W ++ [β ^^ W.length.bodd]

/-- The tree over `W` stays locked down to and including depth `h`: each step
takes the actual expansion in `Z`, then both expansions of that word in `Y`. -/
def TL (a d c : ℕ) : ℕ → List Bool → Prop
  | 0, W => ∃ β, Lk a d c W β
  | h+1, W => ∃ β, Lk a d c W β ∧ ∀ b, TL a d c h (grown b (grown β W))

/-- All distances between starts of `U` in one `Y` band are multiples of `M`. -/
def Dv (a d c M : ℕ) (U : List Bool) :=
  ∀ j x y, Oc a d c j x U → Oc a d c j y U → (M : ℤ) ∣ (y : ℤ)-x

/-- The common value of `β(W)+β(CW)` is `b`. -/
def Bit (a d c : ℕ) (b : Bool) := ∀ W β γ, (∃ j x, Oc a d c j x W) → Lk a d c W β →
  Lk a d c (flip W) γ → (β ^^ γ) = b

lemma flip_flip' (w : List Bool) : flip (flip w) = w := by
  unfold Seeds.flip
  rw [List.map_map]
  conv_rhs => rw [← List.map_id w]
  congr 1
  funext b
  exact Bool.not_not b

lemma flip_length (w : List Bool) : (flip w).length = w.length := List.length_map _

lemma flip_grown (b : Bool) (W : List Bool) : flip (grown b W) = grown (!b) W := by
  unfold grown
  rw [flip_append,flip_append,Stop.flip_E]
  cases b <;> cases W.length.bodd <;> rfl

lemma Hi.congr (e : r ≡ s [MOD g]) (h : Hi a d g r) : Hi a d g s := fun N => by
  obtain ⟨t,l,m,p⟩ := h N
  exact ⟨t,l,m.trans e,p⟩

lemma Closed.congr (e : r ≡ s [MOD g]) (h : Closed a d g r) : Closed a d g s := by
  rintro W ⟨j,x,z,ej,i⟩
  obtain ⟨j',x',z',ej',i'⟩ := h W ⟨j,x,z,ej.trans e.symm,i⟩
  exact ⟨j',x',z',ej'.trans e,i'⟩

/-- Exactly one phase is closed under exchange. -/
theorem phases (C : Chain a d) (H : Period a d 2) {w : List Bool} (sm : DB.Smooth w)
    (om : ¬ ∃ a, seg a (a+w.length) = w) (unb : ∀ N, ∃ t ≥ N, Ht a d t) :
    ∃ c, Ph a d c ∧ ¬ Closed a d 2 (c+1) := by
  have some : ∃ r, Hi a d 2 r := by
    obtain ⟨T,h⟩ := (heights C H).2
    obtain ⟨t,l,e⟩ := unb T
    exact ⟨t,h t l e⟩
  obtain ⟨r,hr⟩ := some
  refine ⟨r+1,⟨C,H,hr.congr (by unfold Nat.ModEq; omega),closed_of C H hr⟩,fun no => ?_⟩
  exact noAdjacent C H sm om r ⟨hr,(residues C H (r+1)).mpr no⟩

lemma Oc.lang (o : Oc a d c j x U) : Lang a d 2 c U :=
  ⟨j,x,_,o.cls,⟨o.lo,Nat.le_add_right _ _,o.hi⟩,o.word⟩

lemma ofLang (h : Lang a d 2 c U) : ∃ j x, Oc a d c j x U := by
  obtain ⟨j,x,z,e,i,rfl⟩ := h
  have := i.le
  have f : x+(seg x z).length = z := by rw [length_seg]; omega
  exact ⟨j,x,e,i.lo,by rw [f]; exact i.hi,by rw [f]⟩

lemma Oc.move (o : Oc a d c j x U) (s : Sh q (L a j) (R a d j) D) (l : L a m ≤ L a j+D)
    (r : R a d j+D ≤ R a d m) (e : m ≡ c [MOD 2]) :
    Oc a d c m (x+D) U ∧ phs q x = phs q (x+D) := by
  have := o.lo
  have := o.hi
  have t := s.inner o.lo (Nat.le_add_right x U.length) o.hi
  refine ⟨⟨e,by omega,by omega,?_⟩,t.bits⟩
  rw [show x+D+U.length = x+U.length+D by omega,← t.word]
  exact o.word

/-- Any two `Y` bands fit in one, keeping `q` bits. -/
lemma Ph.joint (Q : Ph a d c) (e : i ≡ c [MOD 2]) (f : j ≡ c [MOD 2]) (q : ℕ) :
    ∃ m, m ≡ c [MOD 2] ∧ ∃ D E,
      (Sh q (L a i) (R a d i) D ∧ L a m ≤ L a i+D ∧ R a d i+D ≤ R a d m) ∧
      (Sh q (L a j) (R a d j) E ∧ L a m ≤ L a j+E ∧ R a d j+E ≤ R a d m) := by
  have ha : 3 ≤ a := by have := Q.C.lo; omega
  obtain ⟨M,h⟩ := Q.H.move ha i q
  obtain ⟨N,k⟩ := Q.H.move ha j q
  obtain ⟨m,hm,em⟩ := high Q.H.pos c (M+N)
  obtain ⟨D,hD⟩ := h m (by omega) (e.trans em)
  obtain ⟨E,hE⟩ := k m (by omega) (f.trans em)
  exact ⟨m,em.symm,D,E,hD,hE⟩

/-- The exchange of a whole `Y` band inside a `Y` band. -/
lemma Ph.mirror (Q : Ph a d c) (e : j ≡ c [MOD 2]) : ∃ i X,
    (∀ x U, Oc a d c j x U → Oc a d c i (X+(x-L a j)) (flip U)) ∧
    ∀ u, L a j ≤ u → u < R a d j → k (X+(u-L a j)) = !k u := by
  obtain ⟨i,X,Z,ei,ins,w⟩ := Q.cl _ ⟨j,_,_,e,band a d j,rfl⟩
  have o := LR a d j
  have len := congrArg List.length w
  rw [length_seg,flip_length,length_seg] at len
  have xz := ins.le
  have h1 := ins.lo
  have h2 := ins.hi
  refine ⟨i,X,fun x U oc => ?_,fun u l r => ?_⟩
  · have := oc.lo
    have := oc.hi
    have s := flipSub w oc.lo (Nat.le_add_right x U.length) oc.hi xz
    refine ⟨ei,by omega,by rw [flip_length]; omega,?_⟩
    rw [flip_length,show X+(x-L a j)+U.length = X+(x+U.length-L a j) by omega,s,oc.word]
  · have s := flipSub w l (Nat.le_succ u) r xz
    rw [show X+(u+1-L a j) = X+(u-L a j)+1 by omega,seg_single,seg_single] at s
    exact (List.cons.inj s).1

/-- The value `β(W)+β(CW)` is the same for all locked pairs. -/
theorem constant (Q : Ph a d c) {β' γ' : Bool} (o : ∃ j x, Oc a d c j x W)
    (o' : ∃ j x, Oc a d c j x V) (h : Lk a d c W β) (h' : Lk a d c (flip W) β')
    (g : Lk a d c V γ) (g' : Lk a d c (flip V) γ') : (β ^^ β') = (γ ^^ γ') := by
  obtain ⟨i,x,o⟩ := o
  obtain ⟨j,y,o'⟩ := o'
  obtain ⟨m,em,D,E,⟨s,l,r⟩,⟨s',l',r'⟩⟩ := Q.joint o.cls o'.cls 0
  have p := (o.move s l r em).1
  have p' := (o'.move s' l' r' em).1
  obtain ⟨n,X,f,-⟩ := Q.mirror em
  have e1 := h _ _ p
  have e2 := g _ _ p'
  have e3 := h' _ _ (f _ _ p)
  have e4 := g' _ _ (f _ _ p')
  have lx := p.lo
  have ly := p'.lo
  generalize x+D = x at *
  generalize y+E = y at *
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lx
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ly
  rw [Nat.add_sub_cancel_left,Nat.bodd_add] at e3 e4
  rw [Nat.bodd_add] at e1 e2
  subst e1 e2 e3 e4
  cases (L a m).bodd <;> cases X.bodd <;> cases u.bodd <;> cases v.bodd <;> rfl

theorem bit_exists (Q : Ph a d c) : ∃ b, Bit a d c b := by
  by_cases h : ∃ W β γ, (∃ j x, Oc a d c j x W) ∧ Lk a d c W β ∧ Lk a d c (flip W) γ
  · obtain ⟨W,β,γ,o,l,l'⟩ := h
    exact ⟨β ^^ γ,fun V β' γ' o' m m' => constant Q o' o m m' l l'⟩
  · exact ⟨true,fun W β γ o l l' => (h ⟨W,β,γ,o,l,l'⟩).elim⟩

/-- Complementary displacements: two of them always cancel. -/
lemma comp {p' q' : ℕ} (Q : Ph a d c) (o : Oc a d c i p V) (o' : Oc a d c i p' (flip V))
    (w : Oc a d c j q U) (w' : Oc a d c j q' (flip U)) (h : Dv a d c M (flip V))
    (h' : Dv a d c M U) : (M : ℤ) ∣ ((p' : ℤ)-p)+((q' : ℤ)-q) := by
  obtain ⟨m,em,D,E,⟨s,l,r⟩,⟨s',l',r'⟩⟩ := Q.joint o.cls w.cls 0
  have o1 := (o.move s l r em).1
  have o2 := (o'.move s l r em).1
  have w1 := (w.move s' l' r' em).1
  have w2 := (w'.move s' l' r' em).1
  obtain ⟨n,X,f,-⟩ := Q.mirror em
  have o3 := f _ _ o1
  have w3 := f _ _ w2
  rw [flip_flip'] at w3
  obtain ⟨m',em',D',E',⟨t,k,u⟩,⟨t',k',u'⟩⟩ := Q.joint em o3.cls 0
  have a1 := h _ _ _ (o2.move t k u em').1 (o3.move t' k' u' em').1
  have a2 := h' _ _ _ (w1.move t k u em').1 (w3.move t' k' u' em').1
  have := o1.lo
  have := w2.lo
  have e := dvd_sub a2 a1
  push_cast [Nat.cast_sub o1.lo,Nat.cast_sub w2.lo] at e
  convert e using 1
  ring

lemma gStep (x : ℕ) : P (P (x+1)) = P (P x)+val (k x)*val x.bodd := by
  have h := E_seg (Nat.le_succ x)
  have p := P_succ x
  rw [seg_single] at h
  cases e : k x with
  | false =>
    rw [e] at p
    rw [p,show P x+val false = P x+1 from rfl,P_succ,k_P]
    simp [val]
  | true =>
    rw [e] at p h
    have h2 : seg (P x) (P x+2) = [k (P x),k (P x+1)] := by
      rw [seg_cons (by omega),seg_single]
    rw [show P (x+1) = P x+2 from p] at h ⊢
    rw [h2] at h
    have b := (List.cons.inj (List.cons.inj h.symm).2).1
    rw [show P x+2 = P x+1+1 by omega,P_succ,P_succ,b,k_P]
    cases x.bodd <;> simp [val]

lemma sums (n : ℕ) (h : ∀ i < n, k (y+i) = !k (x+i)) :
    P (x+n)+P (y+n) = P x+P y+3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc,P_succ,P_succ,h n (by omega)]
    cases k (x+n) <;> simp [val] <;> omega

lemma two_steps (x u : ℕ) : (x+2*u).bodd = x.bodd := by simp [Nat.bodd_add,Nat.bodd_mul]

/-- Starts of equal parity: the two second displacements add to `9u`. -/
lemma nine (u : ℕ) (b : x.bodd = y.bodd) (h : ∀ i < 2*u, k (y+i) = !k (x+i)) :
    P (P (x+2*u))+P (P (y+2*u)) = P (P x)+P (P y)+9*u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have := ih fun i hi => h i (by omega)
    have h1 := h (2*u) (by omega)
    have h2 := h (2*u+1) (by omega)
    have b1 := two_steps x u
    have b2 := two_steps y u
    rw [← b] at b2
    rw [← Nat.add_assoc,← Nat.add_assoc] at h2
    rw [show x+2*(u+1) = x+2*u+1+1 by omega,show y+2*(u+1) = y+2*u+1+1 by omega,
      gStep,gStep,gStep,gStep,h1,h2,Nat.bodd_succ,Nat.bodd_succ,b1,b2]
    cases k (x+2*u) <;> cases k (x+2*u+1) <;> cases x.bodd <;> simp [val] <;> omega

/-- Starts of opposite parity: the parity relation behind the congruence mod 4. -/
lemma parity (u : ℕ) (b : y.bodd = !x.bodd) (h : ∀ i < 2*u, k (y+i) = !k (x+i)) :
    (P (P (x+2*u))+P (P x)+P (P (y+2*u))+P (P y)+P (x+2*u)+P x+u)%2 = 0 := by
  induction u with
  | zero => simp only [Nat.mul_zero,Nat.add_zero]; omega
  | succ u ih =>
    have := ih fun i hi => h i (by omega)
    have h1 := h (2*u) (by omega)
    have h2 := h (2*u+1) (by omega)
    have b1 := two_steps x u
    have b2 := two_steps y u
    rw [b] at b2
    rw [← Nat.add_assoc,← Nat.add_assoc] at h2
    rw [show x+2*(u+1) = x+2*u+1+1 by omega,show y+2*(u+1) = y+2*u+1+1 by omega,
      gStep,gStep,gStep,gStep,h1,h2,Nat.bodd_succ,Nat.bodd_succ,b1,b2,P_succ,P_succ]
    cases k (x+2*u) <;> cases k (x+2*u+1) <;> cases x.bodd <;> simp [val] <;> omega

lemma left2 (hx : 2 ≤ x) : left (left x)+1+val (!x.bodd) = P (P x) := by
  have x1 : 1 ≤ x := by omega
  have e := left_succ x1
  have l := le_P x
  have f := left_succ (show 1 ≤ left x by omega)
  rw [← e,P_succ,left_bit x1]
  omega

lemma left_bodd (hx : 1 ≤ x) : (left x).bodd = !(P x).bodd := by
  rw [← left_succ hx,Nat.bodd_succ,Bool.not_not]

/-- Two padded expansions of an occurrence. -/
lemma Ph.up (Q : Ph a d c) (o : Oc a d c j x W) :
    Oc a d c (j+2) (left (left x)) (grown (left x).bodd (grown x.bodd W)) := by
  have x4 : 4 ≤ x := by
    have := Q.C.lo
    have := LL (show 3 ≤ a by omega) j
    have := o.lo
    omega
  have one {y : ℕ} {V : List Bool} (y1 : 1 ≤ y) (w : seg y (y+V.length) = V) :
      seg (left y) (right (y+V.length)) = grown y.bodd V := by
    rw [padded_word y1 (Nat.le_add_right _ _),w,Nat.bodd_add]; rfl
  have len {y : ℕ} {V : List Bool} (y1 : 1 ≤ y) (w : seg y (y+V.length) = V) :
      left y+(grown y.bodd V).length = right (y+V.length) := by
    have := P_mono (Nat.le_add_right y V.length)
    rw [← one y1 w,length_seg]
    unfold left right
    omega
  have g := left_grows (show 3 ≤ x by omega)
  have w1 := one (by omega) o.word
  have l1 := len (by omega) o.word
  have w1' := w1
  rw [← l1] at w1'
  have w2 := one (by omega) w1'
  have l2 := len (by omega) w1'
  refine ⟨?_,?_,?_,by rw [l2]; exact w2⟩
  · have := o.cls
    unfold Nat.ModEq at *
    omega
  · rw [Ls a (j+1),Ls a j]; exact lm (lm o.lo)
  · rw [l2,l1,Rs a d (j+1),Rs a d j]; exact rm (rm o.hi)

lemma TL.lock (h : TL a d c n W) : ∃ β, Lk a d c W β := by
  cases n with
  | zero => exact h
  | succ n => obtain ⟨β,l,_⟩ := h; exact ⟨β,l⟩

/-- If expansion keeps equal bits (`b=0`), each locked generation doubles. -/
theorem descend (Q : Ph a d c) (B : Bit a d c false) (h : ℕ) :
    ∀ W, TL a d c h W → TL a d c h (flip W) → Dv a d c (2^(h+1)) W := by
  induction h with
  | zero =>
    rintro W ⟨β,l⟩ - j x y o o'
    have e := (l _ _ o).trans (l _ _ o').symm
    have := Nat.mod_two_of_bodd x
    have := Nat.mod_two_of_bodd y
    rw [← e] at this
    rw [zero_add,pow_one]
    push_cast
    omega
  | succ h ih =>
    intro W t t'
    have key : ∀ j x y, x ≤ y → Oc a d c j x W → Oc a d c j y W →
        ((2^(h+1+1) : ℕ) : ℤ) ∣ (y : ℤ)-x := by
      intro j x y xy o o'
      obtain ⟨β,l,t⟩ := t
      obtain ⟨β',l',t'⟩ := t'
      have bb : β = β' := by
        have := B W β β' ⟨j,x,o⟩ l l'
        revert this; cases β <;> cases β' <;> decide
      subst bb
      have dv (b : Bool) : Dv a d c (2^(h+1)) (grown b (grown β W)) :=
        ih _ (t b) (by rw [flip_grown]; exact t (!b))
      have dv' (b : Bool) : Dv a d c (2^(h+1)) (grown b (grown β (flip W))) :=
        ih _ (t' b) (by rw [flip_grown]; exact t' (!b))
      have ex := l _ _ o
      have ey := l _ _ o'
      obtain ⟨u,hu⟩ : ∃ u, y = x+2*u := by
        have h1 := Nat.mod_two_of_bodd x
        have h2 := Nat.mod_two_of_bodd y
        rw [ex] at h1
        rw [ey] at h2
        exact ⟨(y-x)/2,by omega⟩
      obtain ⟨i,X,f,lt⟩ := Q.mirror o.cls
      have p := f _ _ o
      have p' := f _ _ o'
      have lx := o.lo
      have ry := o'.hi
      have a4 : 4 ≤ L a j := by
        have := Q.C.lo
        have := LL (show 3 ≤ a by omega) j
        omega
      have p4 : 4 ≤ X+(x-L a j) := by
        have := Q.C.lo
        have := LL (show 3 ≤ a by omega) i
        have := p.lo
        omega
      have hv : X+(y-L a j) = X+(x-L a j)+2*u := by omega
      have op : ∀ i < 2*u, k (X+(x-L a j)+i) = !k (x+i) := fun i hi => by
        rw [show X+(x-L a j)+i = X+(x+i-L a j) by omega]
        exact lt _ (by omega) (by omega)
      rw [hv] at p'
      subst hu
      generalize X+(x-L a j) = z at *
      have ez := l' _ _ p
      have ez' := l' _ _ p'
      have q1 := Q.up o
      have q2 := Q.up o'
      have q3 := Q.up p
      have q4 := Q.up p'
      rw [ex] at q1
      rw [ey] at q2
      rw [ez] at q3
      rw [ez'] at q4
      have s := sums (2*u) op
      have ni := nine u (ex.trans ez.symm) op
      have r1 := left2 (show 2 ≤ x by omega)
      have r2 := left2 (show 2 ≤ x+2*u by omega)
      have r3 := left2 (show 2 ≤ z by omega)
      have r4 := left2 (show 2 ≤ z+2*u by omega)
      rw [ex] at r1
      rw [ey] at r2
      rw [ez] at r3
      rw [ez'] at r4
      have b1 := left_bodd (show 1 ≤ x by omega)
      have b2 := left_bodd (show 1 ≤ x+2*u by omega)
      have b3 := left_bodd (show 1 ≤ z by omega)
      have b4 := left_bodd (show 1 ≤ z+2*u by omega)
      have sb := congrArg Nat.bodd s
      simp only [Nat.bodd_add,Nat.bodd_mul] at sb
      have par : (left x).bodd = (left (x+2*u)).bodd ↔ (left z).bodd = (left (z+2*u)).bodd := by
        rw [b1,b2,b3,b4]
        revert sb
        cases (P x).bodd <;> cases (P (x+2*u)).bodd <;> cases (P z).bodd <;>
          cases (P (z+2*u)).bodd <;> simp
      have total : ((2^(h+1) : ℕ) : ℤ) ∣ (9*u : ℕ) := by
        have g : ((9*u : ℕ) : ℤ) = ((left (left (x+2*u)) : ℕ)-(left (left x) : ℕ) : ℤ)+
            ((left (left (z+2*u)) : ℕ)-(left (left z) : ℕ) : ℤ) := by omega
        rw [g]
        by_cases same : (left x).bodd = (left (x+2*u)).bodd
        · have same' := par.mp same
          rw [← same] at q2
          rw [← same'] at q4
          exact dvd_add (dv _ _ _ _ q1 q2) (dv' _ _ _ _ q3 q4)
        · have same' := fun e => same (par.mpr e)
          have n1 : (left (x+2*u)).bodd = !(left x).bodd := by
            revert same; cases (left x).bodd <;> cases (left (x+2*u)).bodd <;> decide
          have n2 : (left (z+2*u)).bodd = !(left z).bodd := by
            revert same'; cases (left z).bodd <;> cases (left (z+2*u)).bodd <;> simp
          rw [n1,← flip_grown] at q2
          rw [n2,← flip_grown] at q4
          exact comp Q q1 q2 q3 q4 (by rw [flip_grown]; exact dv _) (dv' _)
      have tn : 2^(h+1) ∣ 9*u := by exact_mod_cast total
      obtain ⟨v,hv⟩ := (Nat.Coprime.pow_left (h+1) (by decide : Nat.Coprime 2 9)).dvd_of_dvd_mul_left tn
      refine ⟨v,?_⟩
      subst hv
      push_cast
      ring
    intro j x y o o'
    rcases le_total x y with l | l
    · exact key j x y l o o'
    · have := key j y x l o' o
      rwa [← dvd_neg,neg_sub] at this

/-- If expansion reverses the relation (`b=1`), one locked generation gives
`n ≡ 2s` modulo four. -/
theorem four (Q : Ph a d c) (B : Bit a d c true) (t : TL a d c 1 W) (t' : TL a d c 1 (flip W))
    (o : Oc a d c j x W) (o' : Oc a d c j y W) (xy : x ≤ y) :
    y-x ≡ 2*(P y-P x) [MOD 4] := by
  obtain ⟨β,l,t⟩ := t
  obtain ⟨β',l',t'⟩ := t'
  have bb : β' = !β := by
    have := B W β β' ⟨j,x,o⟩ l l'
    revert this; cases β <;> cases β' <;> decide
  subst bb
  have ex := l _ _ o
  have ey := l _ _ o'
  obtain ⟨u,hu⟩ : ∃ u, y = x+2*u := by
    have h1 := Nat.mod_two_of_bodd x
    have h2 := Nat.mod_two_of_bodd y
    rw [ex] at h1
    rw [ey] at h2
    exact ⟨(y-x)/2,by omega⟩
  obtain ⟨i,X,f,lt⟩ := Q.mirror o.cls
  have p := f _ _ o
  have p' := f _ _ o'
  have lx := o.lo
  have ry := o'.hi
  have a4 : 4 ≤ L a j := by
    have := Q.C.lo
    have := LL (show 3 ≤ a by omega) j
    omega
  have p4 : 4 ≤ X+(x-L a j) := by
    have := Q.C.lo
    have := LL (show 3 ≤ a by omega) i
    have := p.lo
    omega
  have hv : X+(y-L a j) = X+(x-L a j)+2*u := by omega
  have op : ∀ i < 2*u, k (X+(x-L a j)+i) = !k (x+i) := fun i hi => by
    rw [show X+(x-L a j)+i = X+(x+i-L a j) by omega]
    exact lt _ (by omega) (by omega)
  rw [hv] at p'
  subst hu
  generalize X+(x-L a j) = z at *
  have ez := l' _ _ p
  have ez' := l' _ _ p'
  have mv {W : List Bool} {j i x y : ℕ} {β : Bool} (x1 : 1 ≤ x) (y1 : 1 ≤ y)
      (t : ∀ b, TL a d c 0 (grown b (grown β W))) (o : Oc a d c j x W) (o' : Oc a d c i y W)
      (ex : x.bodd = β) (ey : y.bodd = β) :
      ((left (left x)).bodd ^^ (left (left y)).bodd) = ((P x).bodd ^^ (P y).bodd) := by
    have q1 := Q.up o
    have q2 := Q.up o'
    rw [ex] at q1
    rw [ey] at q2
    have b1 := left_bodd x1
    have b2 := left_bodd y1
    obtain ⟨γ,g⟩ := t (left x).bodd
    have e1 := g _ _ q1
    by_cases same : (left x).bodd = (left y).bodd
    · rw [← same] at q2
      rw [e1,g _ _ q2]
      rw [b1,b2] at same
      revert same
      cases (P x).bodd <;> cases (P y).bodd <;> cases γ <;> decide
    · have n1 : (left y).bodd = !(left x).bodd := by
        revert same; cases (left x).bodd <;> cases (left y).bodd <;> decide
      obtain ⟨γ',g'⟩ := t (!(left x).bodd)
      rw [n1] at q2
      have e2 := g' _ _ q2
      have := B _ γ γ' ⟨_,_,q1⟩ g (by rw [flip_grown]; exact g')
      rw [e1,e2,this]
      rw [b1,b2] at same
      revert same
      cases (P x).bodd <;> cases (P y).bodd <;> decide
  have m1 := mv (by omega) (by omega) t o o' ex ey
  have m2 := mv (by omega) (by omega) t' p p' ez ez'
  have pa := parity u (show z.bodd = !x.bodd by rw [ez,ex]) op
  have s := sums (2*u) op
  have r1 := left2 (show 2 ≤ x by omega)
  have r2 := left2 (show 2 ≤ x+2*u by omega)
  have r3 := left2 (show 2 ≤ z by omega)
  have r4 := left2 (show 2 ≤ z+2*u by omega)
  rw [ex] at r1
  rw [ey] at r2
  rw [ez] at r3
  rw [ez'] at r4
  have mo {a b c d : ℕ} (h : (a.bodd ^^ b.bodd) = (c.bodd ^^ d.bodd)) : (a+b+c+d)%2 = 0 := by
    have := Nat.mod_two_of_bodd (a+b+c+d)
    rw [this,Nat.bodd_add,Nat.bodd_add,Nat.bodd_add]
    revert h
    cases a.bodd <;> cases b.bodd <;> cases c.bodd <;> cases d.bodd <;> decide
  have k1 := mo m1
  have k2 := mo m2
  have := P_mono xy
  unfold Nat.ModEq
  omega

/-- Every `Y` word returns inside one `Y` band with equal start parity and
opposite prefix-sum parity. -/
theorem returns (Q : Ph a d c) (o : Oc a d c j x W) : ∃ i p q, p < q ∧
    Oc a d c i p W ∧ Oc a d c i q W ∧ p.bodd = q.bodd ∧ (P p).bodd ≠ (P q).bodd := by
  obtain ⟨D,_,_,m,em,l,r,w,s⟩ := splits Q.C Q.H (closed_of Q.C Q.H Q.hi) (j := j) (t := 1)
    (o.cls.add_right 1) 0
  have cr := fun n => cross w o.lo ((Nat.le_add_right x W.length).trans o.hi) n
  have s' : Strips.Split x (x+D) 1 := ⟨(cr 1).mp s.1,fun e => s.2 ((cr 2).mpr e)⟩
  have o1 := (o.move (q := 0) ⟨w,rfl⟩ l r (em.symm.trans o.cls)).1
  obtain ⟨n,en,E,F,⟨t,g,h⟩,⟨t',g',h'⟩⟩ := Q.joint o.cls o1.cls 2
  obtain ⟨p,b⟩ := o.move t g h en
  obtain ⟨p',b'⟩ := o1.move t' g' h' en
  have bits {x y : ℕ} (h : phs 2 x = phs 2 y) : x.bodd = y.bodd ∧ (P x).bodd = (P y).bodd := by
    rw [phs_succ,phs_succ,phs_succ,phs_succ,List.cons.injEq,List.cons.injEq] at h
    exact ⟨h.1,h.2.1⟩
  have b1 := bits b
  have b2 := bits b'
  have e1 := (Strips.dropBit s').1
  have e2 := Strips.diff (Strips.dropBit s').2
  rw [b1.1,b2.1] at e1
  rw [b1.2,b2.2] at e2
  rcases Nat.lt_trichotomy (x+E) (x+D+F) with q | q | q
  · exact ⟨n,_,_,q,p,p',e1,e2⟩
  · exact (e2 (by rw [q])).elim
  · exact ⟨n,_,_,q,p',p,e1.symm,e2.symm⟩

/-- For `b=1` some returns have length two modulo four. -/
theorem four_exact (Q : Ph a d c) (B : Bit a d c true) (t : TL a d c 1 W)
    (t' : TL a d c 1 (flip W)) (o : Oc a d c j x W) : ∃ i p q, p < q ∧
      Oc a d c i p W ∧ Oc a d c i q W ∧ q-p ≡ 2 [MOD 4] := by
  obtain ⟨i,p,q,pq,h,h',_,e⟩ := returns Q o
  refine ⟨i,p,q,pq,h,h',?_⟩
  have f := four Q B t t' h h' pq.le
  have := P_mono pq.le
  have h1 := Nat.mod_two_of_bodd (P p)
  have h2 := Nat.mod_two_of_bodd (P q)
  unfold Nat.ModEq at *
  revert h1 h2 e
  cases (P p).bodd <;> cases (P q).bodd <;> simp <;> omega

/-- For `b=0` some branch unlocks by the exponent of two in any return. -/
theorem branch (Q : Ph a d c) (B : Bit a d c false) (o : Oc a d c j x W)
    (o' : Oc a d c j y W) (xy : x < y) :
    ¬ (TL a d c (multiplicity 2 (y-x)) W ∧ TL a d c (multiplicity 2 (y-x)) (flip W)) := by
  rintro ⟨t,t'⟩
  have h := descend Q B _ W t t' j x y o o'
  rw [← Nat.cast_sub xy.le,Int.natCast_dvd_natCast] at h
  have := (multiplicity_dvd_iff_le (by omega)).mp h
  omega

lemma flip_occ (h : Occ U V p) : Occ (flip U) (flip V) p := by
  obtain ⟨A,B,rfl,rfl⟩ := h
  exact ⟨flip A,flip B,by rw [flip_append,flip_append],flip_length A⟩

lemma flip_slice (V : List Bool) (p q : ℕ) : slice (flip V) p q = flip (slice V p q) := by
  unfold slice Seeds.flip
  rw [List.map_drop,List.map_take]

lemma flip_count (V : List Bool) (b : Bool) : (flip V).count b = V.count (!b) := by
  induction V with
  | nil => rfl
  | cons x V ih =>
    change ((!x) :: flip V).count b = _
    rw [List.count_cons,List.count_cons,ih]
    cases x <;> cases b <;> rfl

lemma flip_indep (U V : List Bool) (h : indep (dv U) (dv V)) :
    indep (dv (flip U)) (dv (flip V)) := by
  unfold indep dv at *
  simp only [flip_count,Bool.not_false,Bool.not_true]
  revert h
  cases (U.count false).bodd <;> cases (U.count true).bodd <;>
    cases (V.count false).bodd <;> cases (V.count true).bodd <;> decide

/-- Exchange preserves the two-return rank. -/
lemma flip_rank (h : InB s V) : InB s (flip V) := by
  induction s generalizing V with
  | zero => exact ⟨List.mem_map.mpr ⟨true,h.2,rfl⟩,List.mem_map.mpr ⟨false,h.1,rfl⟩⟩
  | succ s ih =>
    obtain ⟨U,p,q,U',p',q',l,l',r,r',a,b,c,d,e⟩ := h
    refine ⟨flip U,p,q,flip U',p',q',l,l',ih r,ih r',flip_occ a,flip_occ b,flip_occ c,
      flip_occ d,?_⟩
    rw [flip_slice,flip_slice]
    exact flip_indep _ _ e

/-- Words of greatest rank in `Y` are locked. -/
theorem lock_top (Q : Ph a d c) (mx : ∀ W, Lang a d 2 c W → ¬ InB (s+1) W) (r : InB s W) :
    ∃ β, Lk a d c W β := by
  by_contra! no
  have n1 := no true
  have n2 := no false
  unfold Lk at n1 n2
  push Not at n1 n2
  obtain ⟨i,x,o,ex⟩ := n1
  obtain ⟨j,y,o',ey⟩ := n2
  obtain ⟨m,p,q,_,h,h',e,f⟩ := returns Q o
  have opp : ∃ i z, Oc a d c i z W ∧ p.bodd ≠ z.bodd := by
    by_cases g : p.bodd = x.bodd
    · refine ⟨j,y,o',fun g' => ?_⟩
      rw [← g] at ex
      rw [← g'] at ey
      revert ex ey; cases p.bodd <;> decide
    · exact ⟨i,x,o,g⟩
  obtain ⟨l,z,o3,g⟩ := opp
  obtain ⟨V,hV,rV⟩ := raise Q.C Q.H h.cls h'.cls o3.cls
    ⟨h.lo,Nat.le_add_right _ _,h.hi⟩ ⟨h'.lo,Nat.le_add_right _ _,h'.hi⟩
    ⟨o3.lo,Nat.le_add_right _ _,o3.hi⟩ (h.word.trans h'.word.symm) (h.word.trans o3.word.symm)
    e f g (by rw [h.word]; exact r)
  exact mx V hV rV

/-- The same tree, asking for the greatest `Y` rank at every node. -/
def TR (a d c s : ℕ) : ℕ → List Bool → Prop
  | 0, W => InB s W
  | h+1, W => InB s W ∧ ∀ β, Lk a d c W β → ∀ b, TR a d c s h (grown b (grown β W))

lemma TR.tree (Q : Ph a d c) (mx : ∀ W, Lang a d 2 c W → ¬ InB (s+1) W) (h : ℕ) :
    ∀ W, TR a d c s h W → TL a d c h W := by
  induction h with
  | zero => exact fun W r => lock_top Q mx r
  | succ h ih =>
    rintro W ⟨r,t⟩
    obtain ⟨β,l⟩ := lock_top Q mx r
    exact ⟨β,l,fun b => ih _ (t β l b)⟩

/-- For `b=0` a pair of greatest rank loses that rank along some branch. -/
theorem rank_branch (Q : Ph a d c) (B : Bit a d c false)
    (mx : ∀ W, Lang a d 2 c W → ¬ InB (s+1) W) (o : Oc a d c j x W) (o' : Oc a d c j y W)
    (xy : x < y) : ¬ (TR a d c s (multiplicity 2 (y-x)) W ∧
      TR a d c s (multiplicity 2 (y-x)) (flip W)) := fun h =>
  branch Q B o o' xy ⟨h.1.tree Q mx,h.2.tree Q mx⟩

/-- Every node of a tree is again a `Y` word. -/
theorem kids (Q : Ph a d c) (o : ∃ j x, Oc a d c j x W) (l : Lk a d c W β) (b : Bool) :
    ∃ j x, Oc a d c j x (grown b (grown β W)) := by
  obtain ⟨j,x,o⟩ := o
  have u := Q.up o
  rw [l _ _ o] at u
  by_cases e : (left x).bodd = b
  · rw [e] at u; exact ⟨_,_,u⟩
  · have f : (!(left x).bodd) = b := by revert e; cases (left x).bodd <;> cases b <;> decide
    have := Q.cl _ u.lang
    rw [flip_grown,f] at this
    exact ofLang this

lemma grown_length (b : Bool) (W : List Bool) : W.length+2 ≤ (grown b W).length := by
  have e (b : Bool) (W : List Bool) : W.length ≤ (E b W).length := by
    induction W generalizing b with
    | nil => exact Nat.zero_le _
    | cons x W ih =>
      have := ih (!b)
      rw [E_cons,List.length_append,List.length_replicate,List.length_cons]
      cases x <;> simp [val] <;> omega
  have := e b W
  unfold grown
  simp only [List.length_append,List.length_singleton]
  omega

/-- If all long `Y` words are locked, only `b=1` can occur. -/
theorem uniform (Q : Ph a d c) {N : ℕ} (all : ∀ W, (∃ j x, Oc a d c j x W) → N ≤ W.length →
    ∃ β, Lk a d c W β) : Bit a d c true ∧ ¬ Bit a d c false := by
  have ha : 3 ≤ a := by have := Q.C.lo; omega
  have tree (h : ℕ) : ∀ W, (∃ j x, Oc a d c j x W) → N ≤ W.length → TL a d c h W := by
    induction h with
    | zero => exact all
    | succ h ih =>
      intro W o n
      obtain ⟨β,l⟩ := all W o n
      refine ⟨β,l,fun b => ih _ (kids Q o l b) ?_⟩
      have := grown_length b (grown β W)
      have := grown_length β W
      omega
  have no : ¬ Bit a d c false := fun B => by
    obtain ⟨M,hM⟩ := Q.C.grow N
    obtain ⟨m,hm,em⟩ := high Q.H.pos c M
    have wide := hM m hm
    have := Llt ha (show m < m+1 by omega)
    have lang : Lang a d 2 c (seg (L a m) (R a d m)) := ⟨m,_,_,em.symm,band a d m,rfl⟩
    have len : N ≤ (seg (L a m) (R a d m)).length := by rw [length_seg]; omega
    obtain ⟨j,x,o⟩ := ofLang lang
    obtain ⟨i,p,q,pq,h,h',-,-⟩ := returns Q o
    exact branch Q B h h' pq ⟨tree _ _ ⟨j,x,o⟩ len,
      tree _ _ (ofLang (Q.cl _ lang)) (by rw [flip_length]; exact len)⟩
  refine ⟨?_,no⟩
  obtain ⟨b,B⟩ := bit_exists Q
  cases b with
  | false => exact (no B).elim
  | true => exact B

/-- Greatest rank for all long `Y` words suffices. -/
theorem uniform_rank (Q : Ph a d c) (mx : ∀ W, Lang a d 2 c W → ¬ InB (s+1) W) {N : ℕ}
    (all : ∀ W, Lang a d 2 c W → N ≤ W.length → InB s W) :
    Bit a d c true ∧ ¬ Bit a d c false :=
  uniform Q fun W ⟨_,_,o⟩ n => lock_top Q mx (all W o.lang n)

#print axioms phases
#print axioms constant
#print axioms descend
#print axioms four
#print axioms four_exact
#print axioms branch
#print axioms flip_rank
#print axioms lock_top
#print axioms rank_branch
#print axioms uniform
#print axioms uniform_rank
end Kol.Band
