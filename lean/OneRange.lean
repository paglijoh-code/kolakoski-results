import OneQuiet

/-! one-defect: events below a range of starts, and the widths of gaps and of lists of gaps in
terms of the number of events below them. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset
variable {a b c d e f g x y z w r q n m N M B t i j u v a' b' c' d' e' x' y' z' w' s lo hi : ℕ}

/-- Consecutive maximal intervals that touch or share one site. -/
def Contact (a b a' b' : ℕ) := Nx Supply a b a' b' ∧ (a' = b ∨ a'+1 = b)

/-- The events: a contact, or two quiet gaps around an empty root, by the parity of the first. -/
def Evt : Option Bool → ℕ → ℕ → Prop
  | none, lo, hi => ∃ b b', Contact lo b hi b'
  | some p, lo, hi => ∃ d r f, Ev lo d r hi f ∧ d.bodd = p

/-- At most one contact. -/
def OneContact := ∀ a b a' b' c d c' d', Contact a b a' b' → Contact c d c' d' → a = c

/-- The event at (lo,hi) lies below the range from a to a'. -/
def Und (a a' lo hi : ℕ) := ∃ t, left^[t] a ≤ lo ∧ hi ≤ left^[t] a'

def Lab (i : Option Bool) (a a' : ℕ) := ∃ lo hi, Evt i lo hi ∧ Und a a' lo hi

open Classical in
noncomputable def lab (i : Option Bool) (a a' : ℕ) : ℕ := if Lab i a a' then 1 else 0
noncomputable def cost (a a' : ℕ) : ℕ := lab none a a' + lab (some false) a a' + lab (some true) a a'

lemma lab_one {i : Option Bool} (h : Lab i a a') : lab i a a' = 1 := by
  unfold lab; exact ite_eq_left h
lemma lab_zero {i : Option Bool} (h : ¬ Lab i a a') : lab i a a' = 0 := by
  unfold lab; exact ite_eq_right h
lemma lab_le (i : Option Bool) (a a' : ℕ) : lab i a a' ≤ 1 := by
  unfold lab; split <;> omega
lemma cost_le (a a' : ℕ) : cost a a' ≤ 3 := by
  have := lab_le none a a'
  have := lab_le (some false) a a'
  have := lab_le (some true) a a'
  unfold cost; omega

lemma cost_pos {i : Option Bool} (h : Lab i a a') : 1 ≤ cost a a' := by
  have := lab_one h
  unfold cost
  rcases i with _ | _ | _ <;> omega

lemma iter_le (ha : 3 ≤ a) (ab : a ≤ b) (t : ℕ) : left^[t] a ≤ left^[t] b := by
  rcases Nat.eq_or_lt_of_le ab with rfl | l
  · exact le_rfl
  · exact (left_iter_mono ha l t).le

lemma Und.wide (h : Und a a' lo hi) (h3 : 3 ≤ x) (l : x ≤ a) (u : a' ≤ y) (h' : 3 ≤ a') :
    Und x y lo hi := by
  obtain ⟨t,p,q⟩ := h
  exact ⟨t,(iter_le h3 l t).trans p,q.trans (iter_le h' u t)⟩

lemma Und.child (h : Und (left a) (left a') lo hi) : Und a a' lo hi := by
  obtain ⟨t,p,q⟩ := h
  exact ⟨t+1,by rwa [Function.iterate_succ_apply],by rwa [Function.iterate_succ_apply]⟩

lemma lab_mono {i : Option Bool} (h : Lab i a a' → Lab i x y) : lab i a a' ≤ lab i x y := by
  by_cases p : Lab i a a'
  · rw [lab_one p,lab_one (h p)]
  · rw [lab_zero p]; omega

lemma cost_child (a a' : ℕ) : cost (left a) (left a') ≤ cost a a' := by
  have (i : Option Bool) : lab i (left a) (left a') ≤ lab i a a' :=
    lab_mono fun ⟨lo,hi,e,u⟩ => ⟨lo,hi,e,u.child⟩
  have h0 := this none
  have h1 := this (some false)
  have h2 := this (some true)
  unfold cost; omega

lemma Und.apart (ha : 3 ≤ a) (aa : a < a') (ae : a' ≤ e) (ee : e ≤ e') (el : e' ≤ left a)
    (l : lo < hi) (h : Und a a' lo hi) (g : Und e e' lo hi) : False := by
  obtain ⟨t,p,q⟩ := h
  obtain ⟨s,p',q'⟩ := g
  have st (x : ℕ) (hx : 3 ≤ x) {m n : ℕ} (h : m ≤ n) : left^[m] x ≤ left^[n] x := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm m v,Function.iterate_add_apply]
    have := left_iter_ge (a := left^[m] x) (by have := left_iter_ge hx m; omega) v
    omega
  have la := left_grows ha
  rcases Nat.lt_trichotomy t s with k | k | k
  · have h1 := iter_le (a := a') (b := left a) (by omega) (by omega) t
    change _ ≤ left^[t+1] a at h1
    have h2 := iter_le ha (show a ≤ e by omega) (t+1)
    have h3 := st e (by omega) (show t+1 ≤ s from k)
    omega
  · subst k
    have := iter_le (a := a') (b := e) (by omega) ae t
    omega
  · have h1 := iter_le (a := e') (b := left a) (by omega) el s
    change _ ≤ left^[s+1] a at h1
    have h2 := st a ha (show s+1 ≤ t from k)
    omega

/-- The two neighbours of a maximal single letter differ. -/
lemma single_sides (h : Mx Supply r (r+1)) (hr : 5 ≤ r) : k (r-1) ≠ k (r+1) := by
  intro e
  have no1 : ¬ Supply (r-1) (r+1) := fun s => by
    have := h.2.2.2 (r-1) (r+1) (by omega) (by omega) le_rfl s; omega
  have no2 : ¬ Supply r (r+2) := fun s => by
    have := h.2.2.2 r (r+2) (by omega) le_rfl (by omega) s; omega
  rw [← hit_supply (by omega)] at no1 no2
  push Not at no1 no2
  obtain ⟨q1,h1⟩ := no1
  obtain ⟨q2,h2⟩ := no2
  obtain ⟨c,rc,p⟩ := (hit_supply (by omega)).mpr h.2.2.1 (max q1 q2)
  have w := p.word
  rw [show c+(r+1-r) = c+1 by omega,seg_single,seg_single] at w
  have kc : k c = k r := (List.cons.inj w).1
  have n1 : k (c-1) ≠ k (r-1) := fun e' =>
    h1 ⟨c-1,by omega,((p.weaken (le_max_left _ _)).left (by omega) (by omega) (by omega) e')⟩
  have n2 : k (c+1) ≠ k (r+1) := fun e' =>
    h2 ⟨c,rc,(p.weaken (le_max_right _ _)).right (by omega)
      (by rw [show c+(r+1-r) = c+1 by omega]; exact e')⟩
  have t1 := no_111 (r-1)
  have t2 := no_222 (r-1)
  have t3 := no_111 (c-1)
  have t4 := no_222 (c-1)
  rw [show r-1+1 = r by omega,show r-1+2 = r+1 by omega] at t1 t2
  rw [show c-1+1 = c by omega,show c-1+2 = c+1 by omega] at t3 t4
  rw [← e] at n2 t1 t2
  rw [kc] at t3 t4
  revert n1 n2 t1 t2 t3 t4
  cases k (r-1) <;> cases k (c-1) <;> cases k (c+1) <;> cases k r <;> decide

section
variable (A : ¬ Supply 3 3) (R : Rows Supply B)
include A R

/-- A root of length one cannot stand between two quiet gaps. -/
theorem no_single (h : Quiet c d r (r+1)) (g : Quiet r (r+1) e f) (hr : 5 ≤ r) : False := by
  have s := single_sides g.nx.1 hr
  have l1 := h.lt
  have l2 := g.lt
  have fine := fine_seg (e-d) d
  rw [Nat.add_sub_of_le (by omega),← seg_append l1.le (show r ≤ e by omega),
    ← seg_append (show r ≤ r+1 by omega) l2.le,seg_single] at fine
  have len := length_seg d r
  have last : (seg d r).getLast? = some (k (r-1)) := seg_getLast l1
  have first : (seg (r+1) e).head? = some (k (r+1)) := by rw [seg_cons l2]; rfl
  have dr : r = d+(r-d) := by omega
  rw [← len] at dr
  have odd : (r+1).bodd = (d+(seg d r).length+1).bodd := by rw [← dr]
  have ne : (seg d r).getLast? ≠ (seg (r+1) e).head? := by
    rw [last,first]; exact fun q => s (Option.some.inj q)
  rcases h.step A R with p | p | p | p | p <;> rcases g.step A R with q | q | q | q | q <;>
    rw [p.1,q.1] at fine ne <;> rw [q.2.1,p.1,Nat.bodd_add,Nat.bodd_add,p.2.1] at odd <;>
    revert fine ne odd <;> cases k r <;> decide

section
variable (U : OneContact)
include U

lemma Evt.unique {i : Option Bool} (h : Evt i lo hi) (g : Evt i x y) : lo = x ∧ hi = y := by
  rcases i with _ | p
  · obtain ⟨b,b',h⟩ := h
    obtain ⟨d,d',g⟩ := g
    have e := U _ _ _ _ _ _ _ _ h g
    subst e
    exact ⟨rfl,(h.1.first g.1).2.1⟩
  · obtain ⟨d,r,f,h,e⟩ := h
    obtain ⟨d',r',f',g,e'⟩ := g
    have q := h.unique A R g (e.trans e'.symm)
    subst q
    obtain ⟨q1,q2,_⟩ := h.1.nx.first g.1.nx
    subst q2
    exact ⟨rfl,(h.2.nx.first g.2.nx).2.1⟩

omit U A R in
lemma Evt.lt {i : Option Bool} (h : Evt i lo hi) : lo < hi := by
  rcases i with _ | p
  · obtain ⟨b,b',h⟩ := h; exact h.1.2.2.1
  · obtain ⟨d,r,f,h,e⟩ := h; exact h.1.nx.2.2.1.trans h.2.nx.2.2.1

/-- Labels add up along a list. -/
theorem lab_add (ha : 3 ≤ a) (aa : a < a') (ae : a' ≤ e) (ee : e ≤ e') (el : e' ≤ left a)
    (i : Option Bool) : lab i a a' + lab i e e' ≤ lab i a e' := by
  by_cases p : Lab i a a'
  · have z : ¬ Lab i e e' := by
      rintro ⟨x,y,h,u⟩
      obtain ⟨lo,hi,h',u'⟩ := p
      obtain ⟨rfl,rfl⟩ := h'.unique A R U h
      exact u'.apart ha aa ae ee el h.lt u
    rw [lab_zero z]
    exact lab_mono fun ⟨lo,hi,h,u⟩ => ⟨lo,hi,h,u.wide ha le_rfl (by omega) (by omega)⟩
  · rw [lab_zero p,Nat.zero_add]
    exact lab_mono fun ⟨lo,hi,h,u⟩ => ⟨lo,hi,h,u.wide ha (by omega) le_rfl (by omega)⟩

theorem cost_add (ha : 3 ≤ a) (aa : a < a') (ae : a' ≤ e) (ee : e ≤ e') (el : e' ≤ left a) :
    cost a a' + cost e e' ≤ cost a e' := by
  have one := lab_add A R U ha aa ae ee el
  have h0 := one none
  have h1 := one (some false)
  have h2 := one (some true)
  unfold cost; omega

/-- An event at the front of a list is not below the rest. -/
theorem lab_front {p : Bool} (hx : 3 ≤ x) (h : Evt (some p) x hi) (xr : x < r) (hr : hi ≤ y)
    (ry : r ≤ y) : lab (some p) r y + 1 ≤ lab (some p) x y ∧ ∀ i, lab i r y ≤ lab i x y := by
  have z : lab (some p) r y = 0 := lab_zero <| by
    rintro ⟨lo,hi',g,t,l,_⟩
    obtain ⟨rfl,_⟩ := h.unique A R U g
    have := left_iter_ge (show 3 ≤ r by omega) t
    omega
  have o : lab (some p) x y = 1 := lab_one ⟨x,hi,h,0,le_rfl,hr⟩
  exact ⟨by omega,fun i =>
    lab_mono fun ⟨lo,hi,h,u⟩ => ⟨lo,hi,h,u.wide hx (by omega) le_rfl (by omega)⟩⟩

theorem cost_front {p : Bool} (hx : 3 ≤ x) (h : Evt (some p) x hi) (xr : x < r) (hr : hi ≤ y)
    (ry : r ≤ y) : cost r y + 1 ≤ cost x y := by
  obtain ⟨o,one⟩ := lab_front A R U hx h xr hr ry
  have h0 := one none
  have h1 := one (some false)
  have h2 := one (some true)
  unfold cost
  cases p <;> omega
end
end

/-- A list of maximal intervals whose interior entries are roots. -/
structure Strip (x b y b' : ℕ) : Prop where
  first : Mx Supply x b
  last : Mx Supply y b'
  lt : x < y
  near : y ≤ left x
  close : b ≤ y+1
  root : ∀ c d, Mx Supply c d → x < c → c < y → d ≤ c+1

lemma Strip.next (h : Strip x b y b') : ∃ e f, Nx Supply x b e f ∧
    ((e = y ∧ f = b') ∨ (e < y ∧ b ≤ e ∧ e ≤ f ∧ f ≤ e+1 ∧ Strip e f y b')) := by
  classical
  have ex : ∃ e, x < e ∧ ∃ f, Mx Supply e f := ⟨y,h.lt,b',h.last⟩
  obtain ⟨xe,f,m⟩ := Nat.find_spec ex
  have ey : Nat.find ex ≤ y := Nat.find_min' ex ⟨h.lt,b',h.last⟩
  refine ⟨Nat.find ex,f,⟨h.first,m,xe,fun c d g => ?_⟩,?_⟩
  · by_contra! l
    exact Nat.find_min ex l.2 ⟨l.1,d,g⟩
  generalize Nat.find ex = e at xe m ey
  rcases Nat.eq_or_lt_of_le ey with q | q
  · subst q
    exact Or.inl ⟨rfl,m.first h.last⟩
  · have r := h.root e f m xe q
    have bf := h.first.lt m xe
    have := h.near
    have := left_iter_mono (show 3 ≤ x by have := h.first.1; omega) xe 1
    exact Or.inr ⟨q,by omega,m.2.1,r,⟨m,h.last,q,by simp only [Function.iterate_one] at this; omega,
      by omega,fun c d g l l' => h.root c d g (by omega) l'⟩⟩

lemma P_extra_gap (h : x ≤ y) : P x+(y-x)+(y-x)/3 ≤ P y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  clear h
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases s : d < 3
    · have := SQ.P_add_ge (show x ≤ x+d by omega); omega
    · have := ih (d-3) (by omega)
      have p := SQ.P_add3 (x+(d-3))
      rw [show x+(d-3)+3 = x+d by omega] at p
      omega

/-- Width and cost of the gap after the interval that starts at u. -/
def GapBound (u : ℕ) := ∀ b y b', Nx Supply u b y b' → y ≤ left u → b ≤ y+1 →
  y ≤ b+39*cost u y+5 ∧ (Quiet u b y b' ∨ 1 ≤ cost u y)

section
variable (A : ¬ Supply 3 3) (R : Rows Supply B) (U : OneContact)
include A R U

theorem list_bound (hx : 5 ≤ x) (G : ∀ u ≥ x, GapBound u) (h : Strip x b y b') :
    y ≤ b+51*cost x y+5 ∧ ((∃ e f, Quiet x b e f) ∨ y+1 ≤ b+51*cost x y) ∧
      (Quiet x b y b' ∨ 1 ≤ cost x y) := by
  induction hn : y-x using Nat.strong_induction_on generalizing x b with
  | ind n ih =>
    subst hn
    obtain ⟨e,f,nx,o | ⟨ey,be,ef,fe,st⟩⟩ := h.next
    · obtain ⟨rfl,rfl⟩ := o
      obtain ⟨p,q⟩ := G x le_rfl b e f nx h.near h.close
      refine ⟨by omega,?_,q⟩
      rcases q with q | q
      · exact Or.inl ⟨_,_,q⟩
      · exact Or.inr (by omega)
    · have xe := nx.2.2.1
      have near := h.near
      obtain ⟨p,q⟩ := G x le_rfl b e f nx (by omega) (by omega)
      obtain ⟨p1,p2,p3⟩ := ih (y-e) (by omega) (by omega) (fun u hu => G u (by omega)) st rfl
      have add := cost_add A R U (show 3 ≤ x by omega) xe le_rfl ey.le near
      rcases q with q | q
      · have w := q.width A R
        rcases p2 with ⟨g,i,p2⟩ | p2
        · obtain rfl : f = e := by
            by_contra ne
            obtain rfl : f = e+1 := by omega
            exact no_single A R q p2 (by omega)
          obtain ⟨g',i',nx',o⟩ := st.next
          have gg : g = g' := (p2.nx.first nx').2.1
          have gy : g ≤ y := by rcases o with o | o <;> omega
          have ev : Evt (some b.bodd) x g := ⟨b,f,i,⟨q,p2⟩,rfl⟩
          have cf := cost_front A R U (show 3 ≤ x by omega) ev xe gy ey.le
          exact ⟨by omega,Or.inl ⟨_,_,q⟩,Or.inr (by omega)⟩
        · refine ⟨by omega,Or.inl ⟨_,_,q⟩,Or.inr ?_⟩
          rcases p3 with p3 | p3
          · have := p3.lt
            by_contra! c0
            omega
          · omega
      · exact ⟨by omega,Or.inr (by omega),Or.inr (by omega)⟩

omit R U in
/-- The children of a gap form such a list. -/
lemma child_strip (n : Nx Supply a b a' b') (near : a' ≤ left a) (pos : b < a') :
    Strip (left a) (right b) (left a') (right b') := by
  have H := sup_supply
  have a4 := n.1.1
  have aa := n.2.2.1
  have m := left_iter_mono (show 3 ≤ a by omega) aa 1
  have m2 := iter_le (show 3 ≤ a' by omega) near 1
  simp only [Function.iterate_one] at m m2
  refine ⟨n.1.pad A H,n.2.1.pad A H,m,m2,?_,fun c d h l l' => ?_⟩
  · have := SQ.P_add_ge pos.le
    unfold left right; omega
  · by_contra! lg
    obtain ⟨u,v,p,rfl,_⟩ := h.parent A H (by omega)
    have u4 := p.1
    have l1 : a < u := by
      by_contra! q
      have := iter_le (show 3 ≤ u by omega) q 1
      simp only [Function.iterate_one] at this; omega
    have l2 : u < a' := by
      by_contra! q
      have := iter_le (show 3 ≤ a' by omega) q 1
      simp only [Function.iterate_one] at this; omega
    have := n.2.2.2 u v p
    omega

omit U in
/-- Beyond the last root every gap is quiet or ends in a contact. -/
theorem far_bound (hN : ∀ a, Root Supply a → a ≤ N) (Na : N < a) : GapBound a := by
  intro b a' b' n near close
  have H := sup_supply
  have a3 : 3 ≤ a := by have := n.1.1; omega
  have it (t : ℕ) : It Supply a b a' b' t := by
    induction t with
    | zero => exact n
    | succ t ih =>
      unfold It at ih ⊢
      have := left_iter_ge a3 t
      simpa only [Function.iterate_succ_apply'] using ih.pad A H hN (by omega)
  have con (h : ¬ Quiet a b a' b') : 1 ≤ cost a a' := by
    classical
    have ex : ∃ t, left^[t] a' ≤ right^[t] b := by
      by_contra! g
      exact h fun t => ⟨it t,g t⟩
    have sp := Nat.find_spec ex
    refine cost_pos (i := none) ⟨left^[Nat.find ex] a,left^[Nat.find ex] a',
      ⟨_,_,it (Nat.find ex),?_⟩,_,le_rfl,le_rfl⟩
    rcases ht : Nat.find ex with _ | t
    · rw [ht] at sp
      simp only [Function.iterate_zero,id_eq] at sp ⊢
      omega
    · have mn := Nat.find_min ex (show t < Nat.find ex by omega)
      rw [ht] at sp
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at sp ⊢
      have := SQ.P_add_ge (show right^[t] b+1 ≤ left^[t] a' by omega)
      have := P_succ (right^[t] b)
      have := val_pos (k (right^[t] b))
      change P _ - 1 ≤ P _ + 1 at sp
      change P _ - 1 = P _ + 1 ∨ P _ - 1 + 1 = P _ + 1
      omega
  constructor
  · by_contra! w
    have grow (t : ℕ) : right^[t] b+9 ≤ left^[t] a' := by
      induction t with
      | zero =>
        by_contra! l
        simp only [Function.iterate_zero,id_eq] at l
        have : ¬ Quiet a b a' b' := fun q => by have := q.width A R; omega
        have := con this
        omega
      | succ t ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        have p1 := SQ.P_add3 (right^[t] b)
        have p2 := SQ.P_add3 (right^[t] b+3)
        have p3 := SQ.P_add3 (right^[t] b+3+3)
        have p4 := SQ.P_add_ge (show right^[t] b+3+3+3 ≤ left^[t] a' by omega)
        change P _+1+9 ≤ P _ - 1
        omega
    have q : Quiet a b a' b' := fun t => ⟨it t,by have := grow t; omega⟩
    have := q.width A R
    omega
  · by_cases q : Quiet a b a' b'
    · exact Or.inl q
    · exact Or.inr (con q)

/-- The width of a gap is at most 5, 44, 83, 122 for zero to three events below it. -/
theorem gap_bound (hN : ∀ a, Root Supply a → a ≤ N) (ha : 5 ≤ a) : GapBound a := by
  have main (n : ℕ) : ∀ a, 5 ≤ a → N < a+n → GapBound a := by
    induction n with
    | zero => exact fun a _ h => far_bound A R hN (by omega)
    | succ n ih =>
      intro a ha h b a' b' n near close
      rcases Nat.lt_or_ge b a' with pos | neg
      · have la := left_grows (show 3 ≤ a by omega)
        have st := child_strip A n near pos
        obtain ⟨p1,p2,p3⟩ := list_bound A R U (by omega) (fun u hu => ih u (by omega) (by omega)) st
        have cc := cost_child a a'
        have g := P_extra_gap pos.le
        constructor
        · unfold left right at p1; unfold left at cc; omega
        · rcases p3 with p3 | p3
          · exact Or.inl (Quiet.of_pad n pos p3)
          · exact Or.inr (by omega)
      · have : 1 ≤ cost a a' := cost_pos (i := none) ⟨a,a',⟨b,b',n,by omega⟩,0,le_rfl,le_rfl⟩
        exact ⟨by omega,Or.inr this⟩
  exact main (N+1) a ha (by omega)
end
section
variable (A : ¬ Supply 3 3) (R : Rows Supply B)
include A R

/-- Below a gap of width at most three there are no two adjacent quiet gaps. -/
theorem short_gap (n : Nx Supply a b a' b') (w : a' ≤ b+3) (p : Bool) : ¬ Lab (some p) a a' := by
  rintro ⟨lo,hi,⟨d,r,f,h,_⟩,t,l,u⟩
  have keep (t : ℕ) : left^[t] a' ≤ right^[t] b+3 := by
    induction t with
    | zero => exact w
    | succ t ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have m := P_mono ih
      have s1 := P_succ (right^[t] b)
      have s2 := P_succ (right^[t] b+1)
      have s3 := P_succ (right^[t] b+1+1)
      have q := no_222 (right^[t] b)
      change P _ - 1 ≤ P _ + 1 + 3
      rw [show right^[t] b+3 = right^[t] b+1+1+1 by omega] at m
      rw [show right^[t] b+2 = right^[t] b+1+1 by omega] at q
      revert q s1 s2 s3
      cases k (right^[t] b) <;> cases k (right^[t] b+1) <;> cases k (right^[t] b+1+1) <;>
        simp [val] <;> omega
  have m := n.1.iter A sup_supply t
  have rd : right^[t] b ≤ d := by
    rcases Nat.eq_or_lt_of_le l with e | l
    · exact (m.first (e ▸ h.1.nx.1)).le
    · exact (m.lt h.1.nx.1 l).le
  have w1 := h.1.width A R
  have w2 := h.2.width A R
  have := keep t
  omega
end

#print axioms gap_bound
#print axioms short_gap
end Kol.Pairs
