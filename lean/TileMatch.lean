import RestartParse
import KolakoskiCore.DekkingField

/-! whole-tile-matching: one greedy matching of whole tiles is optimal at every threshold. -/
namespace Kol.Tile
open Finset
variable {h i j r n d u v w x y c s t : ℕ}

/-! ### Parents, tiles and keys -/

/-- The run that contains cut x. -/
def par (x : ℕ) : ℕ := Nat.findGreatest (fun c => P c ≤ x) x

lemma par_spec (x : ℕ) : P (par x) ≤ x ∧ x < P (par x+1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun c => P c ≤ x) (Nat.zero_le x) (by rw [P_zero]; omega)
  · by_contra! g
    have := le_P (par x+1)
    have := Nat.le_findGreatest (P := fun c => P c ≤ x) (show par x+1 ≤ x by omega) g
    unfold par at *; omega

/-- The base at height h of the site u. -/
def base (h u : ℕ) : ℕ := par^[h] u

lemma base_succ (h u : ℕ) : base (h+1) u = par (base h u) := Function.iterate_succ_apply' _ _ _
lemma PP (h x : ℕ) : P^[h+1] x = P^[h] (P x) := Function.iterate_succ_apply _ _ _

lemma base_spec (h u : ℕ) : P^[h] (base h u) ≤ u ∧ u < P^[h] (base h u+1) := by
  induction h with
  | zero => exact ⟨le_rfl,Nat.lt_succ_self _⟩
  | succ h ih =>
    obtain ⟨p,q⟩ := par_spec (base h u)
    rw [base_succ,PP,PP]
    exact ⟨(P_iter_mono h p).trans ih.1,ih.2.trans_le (P_iter_mono h q)⟩

lemma base_le (l : u ≤ v) : base h u ≤ base h v := by
  by_contra! g
  have := P_iter_mono h (show base h v+1 ≤ base h u from g)
  have := (base_spec h v).2
  have := (base_spec h u).1
  omega

lemma base_eq (l : P^[h] x ≤ u) (g : u < P^[h] (x+1)) : base h u = x := by
  obtain ⟨p,q⟩ := base_spec h u
  obtain e|e|e := lt_trichotomy (base h u) x
  · have := P_iter_mono h (show base h u+1 ≤ x from e); omega
  · exact e
  · have := P_iter_mono h (show x+1 ≤ base h u from e); omega

/-- The width of the tile over x at height h. -/
def width (h x : ℕ) : ℕ := P^[h] (x+1)-P^[h] x

lemma width_spec (h x : ℕ) : P^[h] (x+1) = P^[h] x+width h x := by
  have := P_iter_mono h (show x ≤ x+1 by omega)
  unfold width; omega

lemma base_add (l : t < width h x) : base h (P^[h] x+t) = x :=
  base_eq (by omega) (by rw [width_spec]; omega)

/-- The key of a base: its letter and h parities. -/
def key (h x : ℕ) : Bool × List Bool := (k x,phs h x)

lemma phs_last (h : ℕ) : ∀ x, phs (h+1) x = phs h x++[(P^[h] x).bodd] := by
  induction h with
  | zero => intro x; rfl
  | succ h ih =>
    intro x
    rw [phs_succ,ih,phs_succ h x,PP]; rfl

lemma key_succ : key (h+1) x = key (h+1) y ↔
    key h x = key h y ∧ (P^[h] x).bodd = (P^[h] y).bodd := by
  unfold key
  rw [Prod.mk.injEq,Prod.mk.injEq,phs_last,phs_last]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨c,d⟩ := List.append_inj b (by rw [length_phs,length_phs])
    exact ⟨⟨a,c⟩,by simpa using d⟩
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,by rw [b,c]⟩

lemma child (e : key (h+1) x = key (h+1) y) : k x = k y ∧ key h (P x) = key h (P y) ∧
    (k x = true → key h (P x+1) = key h (P y+1)) := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  rw [phs_succ,phs_succ] at b
  obtain ⟨c,d⟩ := List.cons.inj b
  have e : k (P x) = k (P y) := by rw [k_P,k_P,c]
  refine ⟨a,Prod.ext e d,fun t => Prod.ext ?_ ((Dek.phs_step_iff e).mpr d)⟩
  change k (P x+1) = k (P y+1)
  rw [k_P_succ t,k_P_succ (a ▸ t),c]

lemma width_succ (h x : ℕ) :
    width (h+1) x = width h (P x)+if k x = true then width h (P x+1) else 0 := by
  have a := width_spec (h+1) x
  rw [PP,PP] at a
  have b := width_spec h (P x)
  have c := width_spec h (P x+1)
  cases e : k x
  · rw [P_succ,e] at a
    change P^[h] (P x+1) = _ at a
    rw [ite_eq_right (by decide)]; omega
  · rw [Restart.P_two e] at a
    change P^[h] (P x+1+1) = _ at a
    rw [ite_eq_left rfl]; omega

lemma width_key : ∀ {x y}, key h x = key h y → width h x = width h y := by
  induction h with
  | zero => intro x y _; simp [width]
  | succ h ih =>
    intro x y e
    obtain ⟨a,b,c⟩ := child e
    rw [width_succ,width_succ,ih b,← a]
    cases g : k x
    · rfl
    · rw [ih (c g)]

/-! ### Classes of sites and edges -/

/-- Equal keys of the bases and equal offsets. -/
def Same (h u v : ℕ) : Prop := key h (base h u) = key h (base h v) ∧
  u-P^[h] (base h u) = v-P^[h] (base h v)
/-- The earliest site of its parity in its class. -/
def First (h u : ℕ) : Prop := ∀ w < u, Same h w u → w.bodd ≠ u.bodd
/-- The edge of one class at height h, from its even to its odd site. -/
def Edge (h u v : ℕ) : Prop :=
  Same h u v ∧ u.bodd = false ∧ v.bodd = true ∧ First h u ∧ First h v

lemma Same.symm (e : Same h u v) : Same h v u := ⟨e.1.symm,e.2.symm⟩
lemma Same.trans (e : Same h u v) (f : Same h v w) : Same h u w := ⟨e.1.trans f.1,e.2.trans f.2⟩

/-- The classes at height h+1 refine those at height h. -/
lemma refine_step (e : Same (h+1) u v) : Same h u v := by
  obtain ⟨a,b⟩ := e
  rw [base_succ,base_succ] at a
  rw [base_succ,base_succ,PP,PP] at b
  obtain ⟨p1,p2⟩ := par_spec (base h u)
  obtain ⟨q1,q2⟩ := par_spec (base h v)
  obtain ⟨u1,u2⟩ := base_spec h u
  obtain ⟨v1,v2⟩ := base_spec h v
  set X := par (base h u)
  set Y := par (base h v)
  obtain ⟨c1,c2,c3⟩ := child a
  have m1 := P_iter_mono h p1
  have m2 := P_iter_mono h q1
  have w1 := width_spec h (P X)
  have w2 := width_spec h (P Y)
  have w3 := width_key c2
  by_cases g : base h u = P X
  · rw [g] at u1 u2
    have : base h v = P Y := base_eq (by omega) (by omega)
    refine ⟨by rw [g,this,c2],?_⟩
    rw [g,this]; omega
  · have two : k X = true := by
      by_contra f
      rw [P_succ,Bool.eq_false_iff.mpr f] at p2
      change _ < P X+1 at p2; omega
    have x1 : base h u = P X+1 := by
      rw [Restart.P_two two] at p2; omega
    have w4 := width_spec h (P X+1)
    have w5 := width_spec h (P Y+1)
    have w6 := width_key (c3 two)
    rw [x1] at u1 u2
    have : base h v = P Y+1 := base_eq (by omega) (by omega)
    refine ⟨by rw [x1,this,c3 two],?_⟩
    rw [x1,this]; omega

lemma refine_le (l : i ≤ h) (e : Same h u v) : Same i u v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  induction d with
  | zero => exact e
  | succ d ih => exact ih (by omega) (refine_step e)

lemma First.up (l : i ≤ h) (e : First i u) : First h u := fun w hw s => e w hw (refine_le l s)

lemma parity (e : Same h u v) :
    u.bodd = v.bodd ↔ (P^[h] (base h u)).bodd = (P^[h] (base h v)).bodd := by
  have a := (base_spec h u).1
  have b := (base_spec h v).1
  have p : u = P^[h] (base h u)+(u-P^[h] (base h u)) := by omega
  have q : v = P^[h] (base h v)+(u-P^[h] (base h u)) := by rw [e.2]; omega
  have p' := congrArg Nat.bodd p
  have q' := congrArg Nat.bodd q
  rw [Nat.bodd_add] at p' q'
  rw [p',q']
  exact Bool.xor_left_inj

/-- The earliest base with its key at height h and its start parity. -/
def Lead (h x : ℕ) : Prop := ∀ y < x, key (h+1) y ≠ key (h+1) x

lemma first_iff (h u : ℕ) : First h u ↔ Lead h (base h u) := by
  obtain ⟨u1,u2⟩ := base_spec h u
  constructor
  · intro f y l e
    obtain ⟨e1,e2⟩ := key_succ.mp e
    have w := width_key e1
    have w1 := width_spec h (base h u)
    have w2 := width_spec h y
    have m := P_iter_mono h (show y+1 ≤ base h u from l)
    have b : base h (P^[h] y+(u-P^[h] (base h u))) = y := base_add (by omega)
    have s : Same h (P^[h] y+(u-P^[h] (base h u))) u := by
      refine ⟨by rw [b,e1],?_⟩
      rw [b]; omega
    exact f _ (by omega) s ((parity s).mpr (by rw [b,e2]))
  · intro f w l s e
    have le := base_le (h := h) l.le
    have w1 := (base_spec h w).1
    obtain g|g : base h w = base h u ∨ base h w < base h u := by omega
    · have := s.2
      rw [g] at this w1; omega
    · exact f _ g (key_succ.mpr ⟨s.1,(parity s).mp e⟩)

/-- Of two edges that meet a third at its two ends, one is the third. -/
lemma no_square (e : Edge h u v) (hi : i ≤ h) (hj : j ≤ h) (a : Edge i u w) (b : Edge j x v) :
    w = v ∨ x = u := by
  have uniq : ∀ {l p q}, Same l p q → First l p → First l q → p.bodd = q.bodd → p = q := by
    intro l p q s f g c
    obtain o|o|o := lt_trichotomy p q
    · exact absurd c (g p o s)
    · exact o
    · exact absurd c.symm (f q o s.symm)
  obtain o|o := le_total i j
  · right
    exact uniq (b.1.trans (refine_le hj e.1).symm) b.2.2.2.1 (a.2.2.2.1.up o)
      (b.2.1.trans e.2.1.symm)
  · left
    exact uniq (a.1.symm.trans (refine_le hi e.1)) a.2.2.2.2 (b.2.2.2.2.up o)
      (a.2.2.1.trans e.2.2.1.symm)

/-! ### The algorithm -/

/-- Step 1: x is live, leads its class, and so does a live base of the other start parity. -/
def Paired (h : ℕ) (L : ℕ → Prop) (x : ℕ) : Prop := L x ∧ Lead h x ∧
  ∃ y, L y ∧ Lead h y ∧ key h y = key h x ∧ (P^[h] y).bodd ≠ (P^[h] x).bodd
/-- Step 2: the remaining live bases that lead stay. -/
def Stay (h : ℕ) (L : ℕ → Prop) (x : ℕ) : Prop := L x ∧ ¬ Paired h L x ∧ Lead h x
/-- Step 2: the other remaining live bases are discarded. -/
def Drop (h : ℕ) (L : ℕ → Prop) (x : ℕ) : Prop := L x ∧ ¬ Paired h L x ∧ ¬ Lead h x
/-- The live bases of row d, that is at height n-d. Step 3: those whose parent stays. -/
def Live (n : ℕ) : ℕ → ℕ → Prop
  | 0 => fun x => x < 2
  | d+1 => fun x => Stay (n-d) (Live n d) (par x)

/-- The length a_n of the prefix. -/
def a (n : ℕ) : ℕ := P^[n] 2

lemma a_split (l : d ≤ n) : P^[n-d] (a d) = a n := by
  unfold a
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]

lemma live_lt : ∀ d x, Live n d x → x < a d := by
  intro d
  induction d with
  | zero => exact fun x h => h
  | succ d ih =>
    intro x h
    have := ih _ h.1
    have m := P_mono (show par x+1 ≤ a d from this)
    have := (par_spec x).2
    have e : a (d+1) = P (a d) := Function.iterate_succ_apply' _ _ _
    omega

open Classical in
/-- The bases discarded in row d. -/
noncomputable def dropped (n d : ℕ) : Finset ℕ :=
  (range (a d)).filter (Drop (n-d) (Live n d))
open Classical in
/-- The bases left at the end. -/
noncomputable def left_ (n : ℕ) : Finset ℕ := (range (a n)).filter (Stay 0 (Live n n))
open Classical in
/-- The matching: tiles of live leading pairs, joined at equal offsets, even site first. -/
noncomputable def greedy (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (a n) ×ˢ range (a n)).filter fun e => ∃ d ≤ n, ∃ x y t,
    Live n d x ∧ Live n d y ∧ Lead (n-d) x ∧ Lead (n-d) y ∧ key (n-d) x = key (n-d) y ∧
    t < width (n-d) x ∧ e.1 = P^[n-d] x+t ∧ e.2 = P^[n-d] y+t ∧
    e.1.bodd = false ∧ e.2.bodd = true

lemma mem_greedy : (u,v) ∈ greedy n ↔ u < a n ∧ v < a n ∧ ∃ d ≤ n, Edge (n-d) u v ∧
    Live n d (base (n-d) u) ∧ Live n d (base (n-d) v) := by
  unfold greedy
  simp only [mem_filter,mem_product,mem_range]
  constructor
  · rintro ⟨⟨h1,h2⟩,d,hd,x,y,t,lx,ly,fx,fy,e,ht,eu,ev,pu,pv⟩
    have bu : base (n-d) u = x := by rw [eu]; exact base_add ht
    have bv : base (n-d) v = y := by rw [ev]; exact base_add (by rw [← width_key e]; exact ht)
    refine ⟨h1,h2,d,hd,⟨⟨by rw [bu,bv,e],?_⟩,pu,pv,?_,?_⟩,by rwa [bu],by rwa [bv]⟩
    · rw [bu,bv]; omega
    · rw [first_iff,bu]; exact fx
    · rw [first_iff,bv]; exact fy
  · rintro ⟨h1,h2,d,hd,⟨s,pu,pv,fu,fv⟩,lu,lv⟩
    have a := base_spec (n-d) u
    have b := base_spec (n-d) v
    have c := width_spec (n-d) (base (n-d) u)
    have := s.2
    exact ⟨⟨h1,h2⟩,d,hd,_,_,u-P^[n-d] (base (n-d) u),lu,lv,(first_iff _ _).mp fu,
      (first_iff _ _).mp fv,s.1,by omega,by omega,by omega,pu,pv⟩

/-- Site u is matched at height n-d. -/
def At_ (n d u : ℕ) : Prop := Paired (n-d) (Live n d) (base (n-d) u)

lemma base_step (l : d+1 ≤ n) (u : ℕ) : par (base (n-(d+1)) u) = base (n-d) u := by
  rw [← base_succ]; congr 1; omega

lemma live_back (l : d < i) (m : i ≤ n) (h : Live n i (base (n-i) u)) :
    Stay (n-d) (Live n d) (base (n-d) u) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_lt l
  induction c with
  | zero =>
    have := h
    change Stay _ _ (par _) at this
    rwa [base_step m] at this
  | succ c ih =>
    have := h
    change Stay _ _ (par _) at this
    rw [show n-(d+(c+1)+1) = n-(d+c+1+1) by omega,base_step (by omega)] at this
    exact ih (by omega) (by omega) this.1

lemma fate (hu : u < a n) (hi : i ≤ n) : Live n i (base (n-i) u) ∨
    ∃ d < i, At_ n d u ∨ Drop (n-d) (Live n d) (base (n-d) u) := by
  induction i with
  | zero =>
    left
    change base n u < 2
    by_contra! g
    have := P_iter_mono n g
    have := (base_spec n u).1
    unfold a at hu; omega
  | succ i ih =>
    obtain g|⟨d,l,g⟩ := ih (by omega)
    · by_cases p : At_ n i u
      · exact .inr ⟨i,by omega,.inl p⟩
      by_cases f : Lead (n-i) (base (n-i) u)
      · left
        change Stay _ _ (par _)
        rw [base_step hi]
        exact ⟨g,p,f⟩
      · exact .inr ⟨i,by omega,.inr ⟨g,p,f⟩⟩
    · exact .inr ⟨d,by omega,g⟩

/-- A site is matched at some height at most once, and then it has an edge of the matching. -/
lemma at_edge (hu : u < a n) (hd : d ≤ n) (h : At_ n d u) :
    ∃ e ∈ greedy n, (u = e.1 ∨ u = e.2) ∧ Edge (n-d) e.1 e.2 := by
  obtain ⟨lu,fu,y,ly,fy,ek,ep⟩ := h
  have b := base_spec (n-d) u
  have w := width_spec (n-d) (base (n-d) u)
  have w' := width_spec (n-d) y
  have wk := width_key ek
  have by_ : base (n-d) (P^[n-d] y+(u-P^[n-d] (base (n-d) u))) = y := base_add (by omega)
  have hv : P^[n-d] y+(u-P^[n-d] (base (n-d) u)) < a n := by
    have := P_iter_mono (n-d) (show y+1 ≤ a d from live_lt d y ly)
    rw [a_split hd] at this; omega
  set v := P^[n-d] y+(u-P^[n-d] (base (n-d) u)) with ev
  have s : Same (n-d) u v := ⟨by rw [by_,ek],by rw [by_]; omega⟩
  have p : u.bodd ≠ v.bodd := fun g => ep (by have := (parity s).mp g; rw [by_] at this; exact this.symm)
  have f1 : First (n-d) u := (first_iff _ _).mpr fu
  have f2 : First (n-d) v := (first_iff _ _).mpr (by rwa [by_])
  cases g : u.bodd
  · have g' : v.bodd = true := by rw [g] at p; simpa using p.symm
    have e : Edge (n-d) u v := ⟨s,g,g',f1,f2⟩
    exact ⟨(u,v),mem_greedy.mpr ⟨hu,hv,d,hd,e,lu,by rwa [by_]⟩,.inl rfl,e⟩
  · have g' : v.bodd = false := by rw [g] at p; simpa using p.symm
    have e : Edge (n-d) v u := ⟨s.symm,g',g,f2,f1⟩
    exact ⟨(v,u),mem_greedy.mpr ⟨hv,hu,d,hd,e,by rwa [by_],lu⟩,.inr rfl,e⟩

lemma edge_at (e : Edge (n-d) u v) (lu : Live n d (base (n-d) u))
    (lv : Live n d (base (n-d) v)) : At_ n d u ∧ At_ n d v := by
  obtain ⟨s,pu,pv,fu,fv⟩ := e
  have ne : (P^[n-d] (base (n-d) v)).bodd ≠ (P^[n-d] (base (n-d) u)).bodd := fun g => by
    have := (parity s).mpr g.symm
    rw [pu,pv] at this; exact absurd this (by decide)
  exact ⟨⟨lu,(first_iff _ _).mp fu,_,lv,(first_iff _ _).mp fv,s.1.symm,ne⟩,
    ⟨lv,(first_iff _ _).mp fv,_,lu,(first_iff _ _).mp fu,s.1,ne.symm⟩⟩

/-- An edge at height n-d has an end matched at that height or a greater one. -/
lemma met (hu : u < a n) (hv : v < a n) (hd : d ≤ n) (e : Edge (n-d) u v) :
    ∃ i ≤ d, At_ n i u ∨ At_ n i v := by
  have good : ∀ {w}, w < a n → First (n-d) w →
      Live n d (base (n-d) w) ∨ ∃ i < d, At_ n i w := by
    intro w hw f
    obtain g|⟨i,l,g|g⟩ := fate hw hd
    · exact .inl g
    · exact .inr ⟨i,l,g⟩
    · exact absurd ((first_iff _ _).mp (f.up (by omega))) g.2.2
  obtain g|⟨i,l,g⟩ := good hu e.2.2.2.1
  · obtain g'|⟨i,l,g'⟩ := good hv e.2.2.2.2
    · exact ⟨d,le_rfl,.inl (edge_at e g g').1⟩
    · exact ⟨i,l.le,.inr g'⟩
  · exact ⟨i,l.le,.inl g⟩

/-! ### Optimality -/

/-- A matching in the graph of the edges at heights r to n on the prefix. -/
structure Matching (n r : ℕ) (N : Finset (ℕ × ℕ)) : Prop where
  edge : ∀ e ∈ N, e.1 < a n ∧ e.2 < a n ∧ ∃ h, r ≤ h ∧ h ≤ n ∧ Edge h e.1 e.2
  fst : ∀ e ∈ N, ∀ f ∈ N, e.1 = f.1 → e = f
  snd : ∀ e ∈ N, ∀ f ∈ N, e.2 = f.2 → e = f

lemma at_unique (hd : d ≤ n) (hi : i ≤ n) (p : At_ n d u) (q : At_ n i u) : d = i := by
  obtain o|o|o := lt_trichotomy d i
  · exact absurd p (live_back o hi q.1).2.1
  · exact o
  · exact absurd q (live_back o hd p.1).2.1

theorem greedy_matching (n : ℕ) : Matching n 0 (greedy n) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨u,v⟩ m
    obtain ⟨h1,h2,d,hd,e,_⟩ := mem_greedy.mp m
    exact ⟨h1,h2,n-d,by omega,by omega,e⟩
  · rintro ⟨u,v⟩ m ⟨u',v'⟩ m' (rfl : u = u')
    obtain ⟨_,_,d,hd,e,l1,l2⟩ := mem_greedy.mp m
    obtain ⟨_,_,i,hi,f,l3,l4⟩ := mem_greedy.mp m'
    obtain rfl := at_unique hd hi (edge_at e l1 l2).1 (edge_at f l3 l4).1
    obtain g|g := no_square e le_rfl le_rfl f e
    · rw [g]
    · obtain g|g := no_square f le_rfl le_rfl e f
      · rw [g]
      · have s := e.1.symm.trans f.1
        obtain o|o|o := lt_trichotomy v v'
        · exact absurd (e.2.2.1.trans f.2.2.1.symm) (f.2.2.2.2 v o s)
        · rw [o]
        · exact absurd (f.2.2.1.trans e.2.2.1.symm) (e.2.2.2.2 v' o s.symm)
  · rintro ⟨u,v⟩ m ⟨u',v'⟩ m' (rfl : v = v')
    obtain ⟨_,_,d,hd,e,l1,l2⟩ := mem_greedy.mp m
    obtain ⟨_,_,i,hi,f,l3,l4⟩ := mem_greedy.mp m'
    obtain rfl := at_unique hd hi (edge_at e l1 l2).2 (edge_at f l3 l4).2
    have s := e.1.trans f.1.symm
    obtain o|o|o := lt_trichotomy u u'
    · exact absurd (e.2.1.trans f.2.1.symm) (f.2.2.2.1 u o s)
    · rw [o]
    · exact absurd (f.2.1.trans e.2.1.symm) (e.2.2.2.1 u' o s.symm)

open Classical in
/-- The part of the greedy matching whose edges occur at a height at least r. -/
noncomputable def upper (n r : ℕ) : Finset (ℕ × ℕ) :=
  (greedy n).filter fun e => ∃ h, r ≤ h ∧ h ≤ n ∧ Edge h e.1 e.2

/-- For every r at once, the edges of greatest occurrence height at least r form a maximum
matching of the graph that uses only heights r to n. -/
theorem optimal (n r : ℕ) : Matching n r (upper n r) ∧
    ∀ N, Matching n r N → N.card ≤ (upper n r).card := by
  classical
  have G := greedy_matching n
  refine ⟨⟨fun e m => ?_,fun e m f m' => G.fst e (mem_filter.mp m).1 f (mem_filter.mp m').1,
    fun e m f m' => G.snd e (mem_filter.mp m).1 f (mem_filter.mp m').1⟩,fun N hN => ?_⟩
  · obtain ⟨m1,m2⟩ := mem_filter.mp m
    exact ⟨(G.edge e m1).1,(G.edge e m1).2.1,m2⟩
  -- each edge of N is charged to an edge of the matching through the chosen end
  let alt : ℕ × ℕ → Prop := fun e => ∃ h i w, i ≤ h ∧ h ≤ n ∧ Edge h e.1 e.2 ∧ Edge i e.1 w ∧
    w ≠ e.2 ∧ ∀ l ≤ n, Edge l e.1 e.2 → l ≤ h
  have key_ : ∀ e ∈ N, ∃ m ∈ upper n r, (alt m ∧ m.1 = e.1) ∨ (¬ alt m ∧ m.2 = e.2) := by
    rintro ⟨u,v⟩ he
    obtain ⟨hu,hv,h,rh,hn,E⟩ := hN.edge _ he
    obtain ⟨i,il,at_⟩ := met (d := n-h) hu hv (by omega) (by rwa [show n-(n-h) = h by omega])
    have hi : h ≤ n-i := by omega
    obtain g|g := at_
    · obtain ⟨⟨p,q⟩,m,o,e⟩ := at_edge hu (by omega) g
      have mu : (p,q) ∈ upper n r := mem_filter.mpr ⟨m,n-i,by omega,by omega,e⟩
      have : u = p := by
        obtain o|o := o
        · exact o
        · have a1 := E.2.1
          have a2 := e.2.2.1
          simp only at o a2
          rw [← o,a1] at a2; exact absurd a2 (by decide)
      subst this
      by_cases c : q = v
      · subst c
        by_cases A : alt (u,q)
        · exact ⟨_,mu,.inl ⟨A,rfl⟩⟩
        · exact ⟨_,mu,.inr ⟨A,rfl⟩⟩
      · refine ⟨_,mu,.inl ⟨?_,rfl⟩⟩
        obtain ⟨H,H1,H2⟩ : ∃ H, (H ≤ n ∧ Edge H u q) ∧ ∀ l ≤ n, Edge l u q → l ≤ H := by
          have ne : ((range (n+1)).filter fun l => Edge l u q).Nonempty :=
            ⟨n-i,mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩⟩
          have mm := mem_filter.mp (max'_mem _ ne)
          exact ⟨_,⟨by have := mem_range.mp mm.1; omega,mm.2⟩,fun l hl El =>
            le_max' ((range (n+1)).filter fun l => Edge l u q) l (mem_filter.mpr ⟨mem_range.mpr (by omega),El⟩)⟩
        exact ⟨H,h,v,hi.trans (H2 _ (by omega) e),H1.1,H1.2,E,fun g => c g.symm,H2⟩
    · obtain ⟨⟨p,q⟩,m,o,e⟩ := at_edge hv (by omega) g
      have mu : (p,q) ∈ upper n r := mem_filter.mpr ⟨m,n-i,by omega,by omega,e⟩
      have : v = q := by
        obtain o|o := o
        · have a1 := E.2.2.1
          have a2 := e.2.1
          simp only at o a2
          rw [← o,a1] at a2; exact absurd a2 (by decide)
        · exact o
      subst this
      by_cases c : p = u
      · subst c
        by_cases A : alt (p,v)
        · exact ⟨_,mu,.inl ⟨A,rfl⟩⟩
        · exact ⟨_,mu,.inr ⟨A,rfl⟩⟩
      · refine ⟨_,mu,.inr ⟨?_,rfl⟩⟩
        rintro ⟨H,l,w,lH,Hn,EH,El,wv,top⟩
        obtain g|g := no_square EH lH (hi.trans (top _ (by omega) e)) El E
        · exact wv g
        · exact c g.symm
  choose! f hf using key_
  refine card_le_card_of_injOn f (fun e m => (hf e m).1) fun e m e' m' q => ?_
  have p := (hf e m).2
  have p' := (hf e' m').2
  rw [← q] at p'
  obtain p|p := p <;> obtain p'|p' := p'
  · exact hN.fst e m e' m' (p.2.symm.trans p'.2)
  · exact absurd p.1 p'.1
  · exact absurd p'.1 p.1
  · exact hN.snd e m e' m' (p.2.symm.trans p'.2)

/-! ### The loss -/

lemma unmatched (hu : u < a n) : (∀ e ∈ greedy n, u ≠ e.1 ∧ u ≠ e.2) ↔
    u ∈ left_ n ∨ ∃ d ≤ n, Drop (n-d) (Live n d) (base (n-d) u) := by
  classical
  have some_ : (∀ e ∈ greedy n, u ≠ e.1 ∧ u ≠ e.2) ↔ ∀ d ≤ n, ¬ At_ n d u := by
    constructor
    · intro h d hd g
      obtain ⟨e,m,o,_⟩ := at_edge hu hd g
      exact o.elim (h e m).1 (h e m).2
    · rintro h ⟨p,q⟩ m
      obtain ⟨_,_,d,hd,e,l1,l2⟩ := mem_greedy.mp m
      have := edge_at e l1 l2
      exact ⟨fun g => h d hd (g ▸ this.1),fun g => h d hd (g ▸ this.2)⟩
  have last : u ∈ left_ n ↔ Stay 0 (Live n n) u := by
    unfold left_
    rw [mem_filter,mem_range]
    exact ⟨fun h => h.2,fun h => ⟨hu,h⟩⟩
  rw [some_,last]
  constructor
  · intro h
    obtain g|⟨d,l,g|g⟩ := fate hu (le_refl n)
    · have no := h n le_rfl
      unfold At_ at no
      rw [Nat.sub_self] at g no
      by_cases f : Lead 0 u
      · exact .inl ⟨g,no,f⟩
      · exact .inr ⟨n,le_rfl,by rw [Nat.sub_self]; exact ⟨g,no,f⟩⟩
    · exact absurd g (h d l.le)
    · exact .inr ⟨d,l.le,g⟩
  · rintro (g|⟨i,hi,g⟩) d hd p
    · obtain o|o : d = n ∨ d < n := by omega
      · subst o
        unfold At_ at p
        rw [Nat.sub_self] at p
        exact g.2.1 p
      · exact (live_back o le_rfl (by rw [Nat.sub_self]; exact g.1)).2.1 p
    · obtain o|o|o := lt_trichotomy d i
      · exact (live_back o hi g.1).2.1 p
      · subst o; exact g.2.1 p
      · exact g.2.2 (live_back o hd p.1).2.2

lemma drop_unique (hd : d ≤ n) (hi : i ≤ n) (p : Drop (n-d) (Live n d) (base (n-d) u))
    (q : Drop (n-i) (Live n i) (base (n-i) u)) : d = i := by
  obtain o|o|o := lt_trichotomy d i
  · exact absurd (live_back o hi q.1).2.2 p.2.2
  · exact o
  · exact absurd (live_back o hd p.1).2.2 q.2.2

/-- The exact loss: the discarded tiles count with their full widths, and at most four sites are
left at the end. The matching is maximum in the full graph. -/
theorem loss (n : ℕ) :
    a n = 2*(greedy n).card+(left_ n).card+
      ∑ d ∈ range (n+1), ∑ x ∈ dropped n d, width (n-d) x ∧
    (left_ n).card ≤ 4 ∧ ∀ N, Matching n 0 N → N.card ≤ (greedy n).card := by
  classical
  refine ⟨?_,?_,fun N hN => ?_⟩
  · have G := greedy_matching n
    let V := (greedy n).image Prod.fst ∪ (greedy n).image Prod.snd
    let tile := fun d x => Ico (P^[n-d] x) (P^[n-d] (x+1))
    let W := (range (n+1)).biUnion fun d => (dropped n d).biUnion (tile d)
    have memW : ∀ u, u ∈ W ↔ u < a n ∧ ∃ d ≤ n, Drop (n-d) (Live n d) (base (n-d) u) := by
      intro u
      simp only [W,tile,mem_biUnion,mem_range,mem_Ico,dropped,mem_filter]
      constructor
      · rintro ⟨d,hd,x,⟨hx,hD⟩,h1,h2⟩
        have := P_iter_mono (n-d) (show x+1 ≤ a d from hx)
        rw [a_split (by omega)] at this
        exact ⟨by omega,d,by omega,by rwa [base_eq h1 h2]⟩
      · rintro ⟨_,d,hd,hD⟩
        exact ⟨d,by omega,_,⟨live_lt d _ hD.1,hD⟩,base_spec (n-d) u⟩
    have cV : V.card = 2*(greedy n).card := by
      rw [card_union_of_disjoint,card_image_of_injOn,card_image_of_injOn]
      · ring
      · exact fun e m f m' => G.snd e m f m'
      · exact fun e m f m' => G.fst e m f m'
      · rw [disjoint_left]
        intro u p q
        obtain ⟨e,m,rfl⟩ := mem_image.mp p
        obtain ⟨f,m',g⟩ := mem_image.mp q
        obtain ⟨_,_,h,_,_,E⟩ := G.edge e m
        obtain ⟨_,_,i,_,_,F⟩ := G.edge f m'
        have a1 := E.2.1
        have a2 := F.2.2.1
        rw [g,a1] at a2; exact absurd a2 (by decide)
    have cW : W.card = ∑ d ∈ range (n+1), ∑ x ∈ dropped n d, width (n-d) x := by
      rw [card_biUnion]
      · refine sum_congr rfl fun d _ => ?_
        rw [card_biUnion]
        · exact sum_congr rfl fun x _ => by simp [tile,width]
        · intro x _ y _ ne
          change Disjoint (tile d x) (tile d y)
          rw [disjoint_left]
          intro u p q
          obtain ⟨p1,p2⟩ := mem_Ico.mp p
          obtain ⟨q1,q2⟩ := mem_Ico.mp q
          exact ne ((base_eq p1 p2).symm.trans (base_eq q1 q2))
      · intro d hd i hi ne
        change Disjoint ((dropped n d).biUnion (tile d)) ((dropped n i).biUnion (tile i))
        rw [disjoint_left]
        intro u p q
        obtain ⟨x,hx,p⟩ := mem_biUnion.mp p
        obtain ⟨y,hy,q⟩ := mem_biUnion.mp q
        obtain ⟨p1,p2⟩ := mem_Ico.mp p
        obtain ⟨q1,q2⟩ := mem_Ico.mp q
        have hx := (mem_filter.mp hx).2
        have hy := (mem_filter.mp hy).2
        rw [← base_eq p1 p2] at hx
        rw [← base_eq q1 q2] at hy
        have := mem_range.mp hd
        have := mem_range.mp hi
        exact ne (drop_unique (by omega) (by omega) hx hy)
    have all : range (a n) = V ∪ (left_ n ∪ W) := by
      ext u
      rw [mem_range,mem_union (s := V),mem_union (s := left_ n),memW]
      constructor
      · intro hu
        by_cases g : u ∈ V
        · exact .inl g
        · right
          have : ∀ e ∈ greedy n, u ≠ e.1 ∧ u ≠ e.2 := fun e m =>
            ⟨fun h => g (mem_union_left _ (mem_image.mpr ⟨e,m,h.symm⟩)),
              fun h => g (mem_union_right _ (mem_image.mpr ⟨e,m,h.symm⟩))⟩
          exact ((unmatched hu).mp this).imp_right fun h => ⟨hu,h⟩
      · rintro (h|h|h)
        · obtain h|h := mem_union.mp h
          · obtain ⟨e,m,rfl⟩ := mem_image.mp h; exact (G.edge e m).1
          · obtain ⟨e,m,rfl⟩ := mem_image.mp h; exact (G.edge e m).2.1
        · exact mem_range.mp (mem_filter.mp h).1
        · exact h.1
    have d1 : Disjoint V (left_ n ∪ W) := by
      rw [disjoint_left]
      intro u p q
      have hu : u < a n := by rw [← mem_range,all]; exact mem_union_left _ p
      have := (unmatched hu).mpr ((mem_union.mp q).imp_right fun h => ((memW u).mp h).2)
      obtain h|h := mem_union.mp p
      · obtain ⟨e,m,g⟩ := mem_image.mp h; exact (this e m).1 g.symm
      · obtain ⟨e,m,g⟩ := mem_image.mp h; exact (this e m).2 g.symm
    have d2 : Disjoint (left_ n) W := by
      rw [disjoint_left]
      intro u p q
      have p := (mem_filter.mp p).2
      obtain ⟨_,d,hd,D⟩ := (memW u).mp q
      obtain o|o : d = n ∨ d < n := by omega
      · subst o
        rw [Nat.sub_self] at D
        exact D.2.2 p.2.2
      · exact D.2.2 (live_back o le_rfl (by rw [Nat.sub_self]; exact p.1)).2.2
    have := congrArg card all
    rw [card_range,card_union_of_disjoint d1,card_union_of_disjoint d2,cV,cW] at this
    omega
  · have : (left_ n).card ≤ (univ : Finset (Bool × Bool)).card := by
      refine card_le_card_of_injOn (fun x => (k x,x.bodd)) (fun _ _ => mem_univ _) ?_
      intro x p y q e
      have p := (mem_filter.mp p).2.2.2
      have q := (mem_filter.mp q).2.2.2
      obtain ⟨e1,e2⟩ := Prod.mk.inj e
      have e : key 1 x = key 1 y := Prod.ext e1 (by
        change phs 1 x = phs 1 y
        rw [phs_succ,phs_succ,e2]; rfl)
      obtain o|o|o := lt_trichotomy x y
      · exact absurd e (q x o)
      · exact o
      · exact absurd e.symm (p y o)
    simpa using this
  · refine ((optimal n 0).2 N hN).trans (card_le_card (filter_subset _ _))

end Kol.Tile

#print axioms Kol.Tile.greedy_matching
#print axioms Kol.Tile.optimal
#print axioms Kol.Tile.loss
