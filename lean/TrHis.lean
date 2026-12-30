import TrType
import LcBase
import KolakoskiCore.BiasedTypes

/-! first-conflict, section 7: letter types, their three parents, histories and (7.1). -/
namespace Kol.Tr
open List Function Kol.Hist
open Kol.BFL (IT sh gr kidsI pref_gr pref_succ gr_rec ext_pref)
variable {a b n q x : ℕ} {s t u : IT}

/-- The letter type of K_{x+1}. -/
def lt (x : ℕ) : IT := (k x,Col x)

lemma pref_col (n x : ℕ) : Pack.pref n (Col x) = phs n x := by
  refine List.ext_getElem (by simp [Pack.pref,length_phs]) fun i h1 h2 => ?_
  simp [Pack.pref,phs,Col]

/-- c(x+1) = g_a(c(x)) for a = K_{x+1}. -/
theorem col_next (x : ℕ) : Col (x+1) = gr (k x) (Col x) := ext_pref fun n => by
  rw [pref_gr,pref_col,pref_col]; exact (B_phs n x).symm

/-- The letter types of n consecutive letters. -/
def lts (a n : ℕ) : List IT := (List.range n).map fun i => lt (a+i)

lemma lts_add (a m n : ℕ) : lts a (m+n) = lts a m ++ lts (a+m) n := by
  unfold lts; rw [List.range_add,map_append,map_map]
  congr 1; refine map_congr_left fun i _ => ?_
  change lt (a+(m+i)) = _; rw [Nat.add_assoc]

lemma kids_lt (x : ℕ) : kidsI (lt x) = lts (P x) (val (k x)) := by
  have e0 : lt (P x) = (x.bodd,sh (Col x)) := by unfold lt; rw [k_P]; rfl
  have c0 : (lt x).2 0 = x.bodd := rfl
  unfold kidsI
  rw [c0]
  cases h : k x
  · rw [show (lt x).1 = false from h]
    change [(x.bodd,sh (Col x))] = [lt (P x+0)]
    rw [Nat.add_zero,e0]
  · rw [show (lt x).1 = true from h]
    change [(x.bodd,sh (Col x)),(x.bodd,gr x.bodd (sh (Col x)))] = [lt (P x+0),lt (P x+1)]
    have e1 : k (P x+1) = x.bodd := by rw [second_eq h,k_P]
    rw [Nat.add_zero,e0]
    unfold lt
    rw [e1,col_next,k_P]
    rfl

lemma lts_kids (a n : ℕ) : (lts a n).flatMap kidsI = lts (P a) (P (a+n)-P a) := by
  induction n with
  | zero => simp [lts]
  | succ n ih =>
    have e : P (a+(n+1)) = P (a+n)+val (k (a+n)) := P_succ _
    have l : P a ≤ P (a+n) := P_mono (by omega)
    rw [lts_add,flatMap_append,ih,show P (a+(n+1))-P a = (P (a+n)-P a)+val (k (a+n)) by omega,lts_add,
      Nat.add_sub_cancel' l,← kids_lt]
    simp [lts]

/-- The letter types at depth h below the letter K_{x+1}. -/
theorem desc_lt (h x : ℕ) : BFL.desc h (lt x) = lts (P^[h] x) (P^[h] (x+1)-P^[h] x) := by
  unfold BFL.desc
  induction h with
  | zero => simp [lts]
  | succ h ih =>
    rw [iterate_succ_apply',ih,lts_kids,Nat.add_sub_cancel' ((it_le h).2 (Nat.le_succ x)),iterate_succ_apply',
      iterate_succ_apply']

/-! ### g is a bijection -/

lemma co_eta (y : ℕ → Bool) : Lc.co (y 0) (sh y) = y := by funext n; cases n <;> rfl
lemma co_inj {i j : Bool} {u v : ℕ → Bool} : Lc.co i u = Lc.co j v ↔ i = j ∧ u = v :=
  ⟨fun h => ⟨congrFun h 0,funext fun n => congrFun h (n+1)⟩,fun ⟨a,b⟩ => by rw [a,b]⟩
lemma co_congr {i : Bool} {u v : ℕ → Bool} {n : ℕ} (h : ∀ j < n, u j = v j) :
    ∀ j < n+1, Lc.co i u j = Lc.co i v j := fun j hj => by
  cases j with
  | zero => rfl
  | succ j => exact h j (by omega)

/-- g_a(iu) = (3−i)·g_i^a(u). -/
theorem gr_co (c i : Bool) (u : ℕ → Bool) : gr c (Lc.co i u) = Lc.co (!i) ((gr i)^[val c] u) := by
  have := gr_rec c (Lc.co i u)
  rw [← co_eta (gr c (Lc.co i u)),this.1,this.2]; rfl

lemma gr_g (c : Bool) (y : ℕ → Bool) : gr c y = Lc.g c y := by
  have key (n : ℕ) : ∀ c y, ∀ i < n, gr c y i = Lc.g c y i := by
    induction n with
    | zero => intro c y i hi; omega
    | succ n ih =>
      intro c y
      rw [← co_eta y,gr_co,Lc.g_co]
      generalize y 0 = b
      generalize sh y = u
      refine co_congr fun i hi => ?_
      cases c
      · exact ih b u i hi
      · change gr b (gr b u) i = Lc.g b (Lc.g b u) i
        rw [ih b _ i hi]
        exact Lc.g_congr (ih b u) i hi
  funext i
  exact key (i+1) c y i (by omega)

/-- g_a^{-1}: exchange 1 and 2 before and after g_a. -/
def gi (c : Bool) (y : ℕ → Bool) : ℕ → Bool := Lc.C (gr c (Lc.C y))
lemma gr_gi (c : Bool) (y : ℕ → Bool) : gr c (gi c y) = y := by unfold gi; rw [gr_g,gr_g]; exact Lc.g_inv c y
lemma gi_gr (c : Bool) (y : ℕ → Bool) : gi c (gr c y) = y := by unfold gi; rw [gr_g,gr_g]; exact Lc.inv_g c y
theorem gr_bij (c : Bool) : Bijective (gr c) :=
  ⟨fun x y h => by rw [← gi_gr c x,h,gi_gr],fun y => ⟨_,gr_gi c y⟩⟩
lemma gi_congr {c : Bool} {x y : ℕ → Bool} (h : ∀ i < n, x i = y i) : ∀ i < n, gi c x i = gi c y i := fun i hi => by
  unfold gi; rw [gr_g,gr_g]
  exact congrArg _ (Lc.g_congr (fun j hj => congrArg _ (h j hj)) i hi)

/-! ### Parents -/

/-- The three parents I₁, I₂, I₂′ (numbers 0, 1, 2). -/
def Par (c : Fin 3) (t : IT) : IT :=
  match c with
  | 0 => (false,Lc.co t.1 t.2)
  | 1 => (true,Lc.co t.1 t.2)
  | 2 => (true,Lc.co t.1 (gi t.1 t.2))

/-- The first is the parent of an only child, the second of a first and the third of a second child. -/
theorem kids_par (t : IT) : kidsI (Par 0 t) = [t] ∧ (kidsI (Par 1 t))[0]? = some t ∧
    (kidsI (Par 2 t))[1]? = some t := by
  refine ⟨rfl,rfl,?_⟩
  change some (t.1,gr t.1 (gi t.1 t.2)) = _
  rw [gr_gi]

lemma par_first (t u : IT) (b : Bool) : ((b,Lc.co u.1 u.2) : IT) = t ↔ b = t.1 ∧ (t.2 0,sh t.2) = u := by
  obtain ⟨a,y⟩ := t; obtain ⟨v,z⟩ := u
  rw [← co_eta y]
  simp only [Prod.mk.injEq,co_inj]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b.symm,c.symm⟩,fun ⟨a,b,c⟩ => ⟨a,b.symm,c.symm⟩⟩

lemma par_second (t u : IT) : ((true,Lc.co u.1 (gi u.1 u.2)) : IT) = t ↔
    true = t.1 ∧ (t.2 0,gr (t.2 0) (sh t.2)) = u := by
  obtain ⟨a,y⟩ := t; obtain ⟨v,z⟩ := u
  rw [← co_eta y]
  simp only [Prod.mk.injEq,co_inj]
  constructor
  · rintro ⟨a,rfl,c⟩
    refine ⟨a,rfl,?_⟩
    change gr (y 0) (sh y) = z
    rw [← c,gr_gi]
  · rintro ⟨a,b,c⟩
    change y 0 = v at b
    change gr (y 0) (sh y) = z at c
    subst b; subst c
    exact ⟨a,rfl,gi_gr _ _⟩

open Classical in
/-- Every child is counted by one parent map: (v, y) has exactly these three parents. -/
theorem count_kids (t u : IT) : (kidsI t).count u = ∑ c : Fin 3, if Par c u = t then 1 else 0 := by
  rw [Fin.sum_univ_three]
  unfold Par
  simp only [par_first,par_second]
  unfold kidsI
  cases h : t.1
  · simp [List.count_cons]
  · simp [List.count_cons,Nat.add_comm]

/-! ### Histories -/

/-- I_w: the last letter of w acts first. -/
def Iw (w : List (Fin 3)) (t : IT) : IT := w.foldr Par t

/-- The histories of length q. -/
def Hq : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | q+1 => Finset.univ.biUnion fun c => (Hq q).image fun w => w ++ [c]

lemma mem_Hq {w : List (Fin 3)} : w ∈ Hq q ↔ w.length = q := by
  induction q generalizing w with
  | zero => simp [Hq]
  | succ q ih =>
    simp only [Hq,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image,ih]
    constructor
    · rintro ⟨c,v,hv,rfl⟩; simp [hv]
    · intro h
      rcases List.eq_nil_or_concat' w with rfl | ⟨v,c,rfl⟩
      · simp at h
      · exact ⟨c,v,by simpa using h,rfl⟩

lemma Hq_count (p : List (Fin 3) → Prop) [DecidablePred p] : ((Hq (q+1)).filter p).card =
    ∑ c : Fin 3, ((Hq q).filter fun w => p (w ++ [c])).card := by
  have inj : ∀ c : Fin 3, Injective fun w : List (Fin 3) => w ++ [c] := fun c a b h => List.append_cancel_right h
  rw [Hq,Finset.filter_biUnion,Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.filter_image,Finset.card_image_of_injective _ (inj c)]
  · intro a _ b _ ne
    refine Finset.disjoint_left.2 fun w h1 h2 => ne ?_
    obtain ⟨u,-,rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h1).1
    obtain ⟨v,-,e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h2).1
    have := congrArg List.getLast? e
    simpa using this.symm

lemma card_Hq (q : ℕ) : (Hq q).card = 3^q := by
  classical
  induction q with
  | zero => rfl
  | succ q ih =>
    have := Hq_count (q := q) (fun _ => True)
    simp only [Finset.filter_true] at this
    rw [this,Finset.sum_const,ih]; simp [pow_succ,Nat.mul_comm]

open Classical in
lemma count_flat (l : List IT) (u : IT) : (l.flatMap kidsI).count u = ∑ c : Fin 3, l.count (Par c u) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [flatMap_cons,count_append,ih,count_kids,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.count_cons,Nat.add_comm]
    by_cases h : t = Par c u
    · rw [ite_eq_left h.symm,ite_eq_left (by simpa using h)]
    · rw [ite_eq_right (fun e => h e.symm),ite_eq_right (by simpa using h)]

lemma desc_succ (n : ℕ) (t : IT) : BFL.desc (n+1) t = (BFL.desc n t).flatMap kidsI := iterate_succ_apply' _ _ _

open Classical in
/-- Different histories lead to different places. -/
theorem count_desc (q : ℕ) (t u : IT) : (BFL.desc q t).count u = ((Hq q).filter fun w => Iw w u = t).card := by
  induction q generalizing u with
  | zero =>
    change [t].count u = _
    have z : ∀ w ∈ Hq 0, Iw w u = u := fun w hw => by rw [Finset.mem_singleton.1 hw]; rfl
    by_cases h : u = t
    · rw [Finset.filter_true_of_mem fun w hw => (z w hw).trans h,h]; simp [Hq]
    · rw [Finset.filter_false_of_mem fun w hw e => h ((z w hw).symm.trans e),
        List.count_eq_zero_of_not_mem (by simpa using h)]; rfl
  | succ q ih =>
    rw [desc_succ,count_flat,Finset.sum_congr rfl fun c _ => ih (Par c u)]
    refine Eq.trans ?_ (Hq_count (q := q) (fun w => Iw w u = t)).symm
    refine Finset.sum_congr rfl fun c _ => congrArg _ (Finset.filter_congr fun w _ => ?_)
    simp only [Iw,foldr_append,foldr_cons,foldr_nil]

/-! ### The fixed type of a history -/

/-- The symbols of a type: letter, then column. -/
def sy (t : IT) : ℕ → Bool := Lc.co t.1 t.2
/-- Agreement in the first n symbols. -/
def Ags (n : ℕ) (s t : IT) : Prop := ∀ i < n, sy s i = sy t i

lemma sy_inj (h : sy s = sy t) : s = t := by
  have := co_inj.1 h; exact Prod.ext this.1 this.2

/-- Each of the three maps gains one symbol. -/
theorem par_gain (h : Ags n s t) (c : Fin 3) : Ags (n+1) (Par c s) (Par c t) := by
  have g : ∀ b : Bool, ∀ i < n+1, Lc.co b (sy s) i = Lc.co b (sy t) i := fun b => co_congr h
  match c with
  | 0 => exact g false
  | 1 => exact g true
  | 2 =>
    refine co_congr fun i hi => ?_
    cases i with
    | zero => exact h 0 hi
    | succ i =>
      have h0 : s.1 = t.1 := h 0 (by omega)
      change gi s.1 s.2 i = gi t.1 t.2 i
      rw [h0]
      exact gi_congr (n := n-1) (fun j hj => h (j+1) (by omega)) i (by omega)

lemma Iw_gain (h : Ags n s t) (w : List (Fin 3)) : Ags (n+w.length) (Iw w s) (Iw w t) := by
  induction w with
  | nil => exact h
  | cons c w ih => exact par_gain ih c

lemma iter_gain {w : List (Fin 3)} (hw : w ≠ []) (s t : IT) (m : ℕ) : Ags m ((Iw w)^[m] s) ((Iw w)^[m] t) := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have := length_pos_iff.2 hw
    exact fun i hi => Iw_gain ih w i (by omega)

/-- I_w has exactly one fixed type. -/
theorem fixed {w : List (Fin 3)} (hw : w ≠ []) : ∃! t, Iw w t = t := by
  let x : ℕ → IT := fun m => (Iw w)^[m] (lt 1)
  have st : ∀ m j, Ags m (x (m+j)) (x m) := fun m j => by
    change Ags m ((Iw w)^[m+j] (lt 1)) _
    rw [iterate_add_apply]; exact iter_gain hw _ _ m
  let y : ℕ → Bool := fun i => sy (x (i+1)) i
  let T : IT := (y 0,sh y)
  have Ty : sy T = y := co_eta y
  have ag : ∀ m, Ags m T (x m) := fun m i hi => by
    rw [Ty]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ m by omega)
    exact (st (i+1) j i (by omega)).symm
  refine ⟨T,sy_inj (funext fun i => ?_),fun s hs => sy_inj (funext fun i => ?_)⟩
  · have a := Iw_gain (ag (i+1)) w i (by omega)
    have b := ag (i+1+1) i (by omega)
    rw [a,b]; change _ = sy ((Iw w)^[i+1+1] _) i
    rw [iterate_succ_apply']
  · have a := iter_gain hw s (lt 1) (i+1) i (by omega)
    rw [iterate_fixed hs] at a
    exact a.trans (ag (i+1) i (by omega)).symm

open Classical in
/-- t_w. -/
noncomputable def fx (w : List (Fin 3)) : IT := if hw : w ≠ [] then (fixed hw).choose else lt 1
lemma fx_iff {w : List (Fin 3)} (hw : w ≠ []) : Iw w t = t ↔ fx w = t := by
  have h := (fixed hw).choose_spec
  unfold fx; rw [dite_eq_left hw]
  exact ⟨fun e => (h.2 t e).symm,fun e => e ▸ h.1⟩

open Classical in
/-- r_q(t): the number of copies of t exactly q levels below t. -/
noncomputable def rq (t : IT) (q : ℕ) : ℕ := (BFL.desc q t).count t

open Classical in
/-- first-conflict, (7.1). -/
theorem seven_one (hq : 1 ≤ q) (t : IT) : rq t q = ((Hq q).filter fun w => fx w = t).card := by
  unfold rq; rw [count_desc]
  congr 1
  refine Finset.filter_congr fun w hw => fx_iff ?_
  rintro rfl
  have := mem_Hq.1 hw
  simp at this; omega

end Kol.Tr
