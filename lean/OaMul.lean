import OaBase

/-!
# relatives/odd-alphabet-complexity: the multiplicity of a word

The first half of the inequality of Cassaigne and Henry, for two letters 1 ≤ a < b of any parity.

* `mu a b w`: the number of smooth words xwy, minus the numbers of smooth words xw and wy, plus one
  if w is smooth (x and y are letters). It is 1 for strong bispecial words, −1 for weak ones and 0
  for all other words.
* `mu_Q`: the map Q preserves it. `mu_ne`: it is 0 for every word with two or more runs that is not
  in the image of Q. `mu_nil`, `mu_one`: its values for words with at most one run.
-/

namespace Kol.Oa
open List

variable {a b : ℕ}

/-! ### Runs of longer words -/

lemma rl_pos' (w : List Bool) : ∀ n ∈ DB.rl w, 1 ≤ n := by
  induction w with
  | nil => simp [DB.rl]
  | cons x w ih =>
    rw [DB.rl_cons]
    split_ifs with h
    · rcases e : DB.rl w with _ | ⟨n,r⟩
      · simp [DB.bump]
      · rw [e] at ih
        intro m hm
        rcases mem_cons.1 hm with rfl | hm
        · omega
        · exact ih m (mem_cons_of_mem _ hm)
    · intro m hm
      rcases mem_cons.1 hm with rfl | hm
      · exact le_rfl
      · exact ih m hm

lemma rl_left {w : List Bool} {x : Bool} {p : ℕ} {t : List ℕ} (h : w.head? = some x)
    (e : DB.rl w = p::t) : DB.rl (x::w) = (p+1)::t ∧ DB.rl ((!x)::w) = 1::p::t := by
  rw [DB.rl_cons,DB.rl_cons,h,e]
  cases x <;> simp [DB.bump]

lemma rl_right {w : List Bool} {y : Bool} {r : ℕ} {m : List ℕ} (h : w.getLast? = some y)
    (e : DB.rl w = m++[r]) : DB.rl (w++[y]) = m++[r+1] ∧ DB.rl (w++[!y]) = (m++[r])++[1] := by
  have h' : w.reverse.head? = some y := by rw [head?_reverse,h]
  have e' : DB.rl w.reverse = r::m.reverse := by rw [DB.rl_reverse,e]; simp
  have k := rl_left h' e'
  have c (z : Bool) : DB.rl (w++[z]) = (DB.rl (z::w.reverse)).reverse := by
    rw [← DB.rl_reverse]; simp
  rw [c,c,k.1,k.2]; simp

/-- A word is given by its first letter and its run lengths. -/
lemma wr_rl (w : List Bool) : ∀ q, w.head? = some q → wr q (DB.rl w) = w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    intro q hq
    obtain rfl : x = q := by simpa using hq
    rcases w with _ | ⟨y,w⟩
    · rfl
    · by_cases h : y = x
      · subst h
        have k := ih y rfl
        obtain ⟨n,r,e,-⟩ := DB.rl_head y w
        rw [(rl_left (w := y::w) rfl e).1,wr,replicate_succ,cons_append]
        rw [e,wr] at k
        rw [k]
      · obtain rfl : y = !x := by cases x <;> cases y <;> simp_all
        have k := ih (!x) rfl
        have := (rl_left (w := (!x)::w) rfl (DB.rl_head (!x) w).choose_spec.choose_spec.1).2
        rw [Bool.not_not,← (DB.rl_head (!x) w).choose_spec.choose_spec.1] at this
        rw [this,wr,k]; rfl

/-! ### Smoothness in terms of the run lengths -/

/-- The word with run lengths p, m, r is smooth. -/
def Tp (a b p : ℕ) (m : List ℕ) (r : ℕ) : Prop :=
  p ≤ b ∧ r ≤ b ∧ ∃ u : List Bool, m = u.map (vl a b) ∧ Sm a b (cut a p++u++cut a r)

lemma sm_two {w : List Bool} {p r : ℕ} {m : List ℕ} (e : DB.rl w = p::(m++[r])) :
    Sm a b w ↔ Tp a b p m r := by
  constructor
  · intro h
    cases h with
    | nil => simp [DB.rl] at e
    | step d s =>
      cases d with
      | nil => simp [DB.rl] at e
      | one h1 h2 => rw [e] at h1; simp at h1
      | more h1 h2 h3 =>
        rw [e] at h1
        obtain ⟨rfl,h4⟩ := cons.inj h1
        obtain ⟨rfl,h5⟩ := append_inj' h4 rfl
        obtain rfl : r = _ := by simpa using h5
        exact ⟨h2,h3,_,rfl,s⟩
  · rintro ⟨h2,h3,u,rfl,s⟩
    exact .step (.more e h2 h3) s

lemma sm_cut (hb : 1 ≤ b) (ha : 1 ≤ a) (r : ℕ) : Sm a b (cut a r) := by
  unfold cut
  split_ifs
  · exact .nil
  · have : Dv a b [true] (cut a 1) := .one rfl hb
    rw [cut,ite_eq_left ha] at this
    exact .step this .nil

lemma sm_one (hb : 1 ≤ b) (ha : 1 ≤ a) {w : List Bool} {p : ℕ} (e : DB.rl w = [p]) :
    Sm a b w ↔ p ≤ b := by
  constructor
  · intro h
    cases h with
    | nil => simp [DB.rl] at e
    | step d s =>
      cases d with
      | nil => simp [DB.rl] at e
      | one h1 h2 => rw [e] at h1; obtain rfl : p = _ := by simpa using h1
                     exact h2
      | more h1 h2 h3 => rw [e] at h1; simp at h1
  · exact fun h => .step (.one e h) (sm_cut hb ha p)

open Classical in
/-- 1 if P holds and 0 if not. -/
noncomputable def ind (P : Prop) : ℤ := if P then 1 else 0
lemma ind_congr {P R : Prop} (h : P ↔ R) : ind P = ind R := by rw [propext h]
lemma ind_not {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind,h]
lemma ind_ite {P R : Prop} [Decidable R] (h : P ↔ R) : ind P = if R then 1 else 0 := by
  rw [ind_congr h]
  by_cases k : R <;> simp [ind,k]

/-- 1 if w is smooth and 0 if not. -/
noncomputable def si (a b : ℕ) (w : List Bool) : ℤ := ind (Sm a b w)
/-- The same for the word with run lengths p, m, r. -/
noncomputable def TT (a b p : ℕ) (m : List ℕ) (r : ℕ) : ℤ := ind (Tp a b p m r)

lemma si_two {w : List Bool} {p r : ℕ} {m : List ℕ} (e : DB.rl w = p::(m++[r])) :
    si a b w = TT a b p m r := ind_congr (sm_two e)

/-- The multiplicity. -/
noncomputable def mu (a b : ℕ) (w : List Bool) : ℤ :=
  si a b (true::(w++[true]))+si a b (true::(w++[false]))+si a b (false::(w++[true]))+
    si a b (false::(w++[false]))-(si a b (true::w)+si a b (false::w))-
    (si a b (w++[true])+si a b (w++[false]))+si a b w

lemma mu_eq (x y : Bool) (w : List Bool) : mu a b w =
    si a b (x::(w++[y]))+si a b (x::(w++[!y]))+si a b ((!x)::(w++[y]))+
    si a b ((!x)::(w++[!y]))-(si a b (x::w)+si a b ((!x)::w))-
    (si a b (w++[y])+si a b (w++[!y]))+si a b w := by
  cases x <;> cases y <;> simp only [mu,Bool.not_true,Bool.not_false] <;> ring

lemma ends {w : List Bool} (h : w ≠ []) : ∃ x y, w.head? = some x ∧ w.getLast? = some y :=
  ⟨w.head h,w.getLast h,head?_eq_some_head h,getLast?_eq_some_getLast h⟩

lemma ne_nil {w : List Bool} {p : ℕ} {t : List ℕ} (e : DB.rl w = p::t) : w ≠ [] := by
  rintro rfl; simp [DB.rl] at e

/-- The multiplicity of a word with two or more runs. -/
lemma mu_two {w : List Bool} {p r : ℕ} {m : List ℕ} (e : DB.rl w = p::(m++[r])) : mu a b w =
    TT a b (p+1) m (r+1)+TT a b (p+1) (m++[r]) 1+TT a b 1 (p::m) (r+1)+TT a b 1 (p::(m++[r])) 1-
    (TT a b (p+1) m r+TT a b 1 (p::m) r)-(TT a b p m (r+1)+TT a b p (m++[r]) 1)+TT a b p m r := by
  have hw := ne_nil e
  obtain ⟨x,y,hx,hy⟩ := ends hw
  have hh (z : Bool) : (w++[z]).head? = some x := by rw [head?_append_of_ne_nil _ hw,hx]
  obtain ⟨r1,r2⟩ := rl_right (m := p::m) hy (by rw [e,cons_append])
  obtain ⟨l1,l2⟩ := rl_left hx e
  obtain ⟨a1,a2⟩ := rl_left (hh y) (by rw [r1,cons_append])
  obtain ⟨b1,b2⟩ := rl_left (hh !y) (by rw [r2,cons_append,cons_append])
  rw [mu_eq x y,si_two a1,si_two b1,si_two (m := p::m) a2,si_two (m := p::(m++[r])) b2,si_two l1,
    si_two (m := p::m) l2,si_two (p := p) (m := m) (r := r+1) r1,
    si_two (p := p) (m := m++[r]) (r := 1) r2,si_two e]

/-! ### Words that are not in the image of Q -/

lemma map_cons_iff {p : ℕ} {m : List ℕ} {u : List Bool} : p::m = u.map (vl a b) ↔
    ∃ x v, u = x::v ∧ p = vl a b x ∧ m = v.map (vl a b) := by
  rcases u with _ | ⟨x,v⟩
  · simp
  · simp

/-- If the first run has not the length a, there is just one way to extend to the left. -/
lemma left_star (ha : 1 ≤ a) (hb : a < b) {p : ℕ} (h : p ≠ a) (m : List ℕ) (r : ℕ) :
    TT a b (p+1) m r+TT a b 1 (p::m) r = TT a b p m r := by
  have c1 : cut a 1 = [] := by simp [cut,ha]
  have cb : cut a b = [true] := by simp [cut,hb]
  by_cases pb : p = b
  · subst pb
    have h0 : ¬Tp a p (p+1) m r := fun h => by have := h.1; omega
    have h1 : Tp a p 1 (p::m) r ↔ Tp a p p m r := by
      constructor
      · rintro ⟨-,h3,u,e,s⟩
        obtain ⟨x,v,rfl,hx,hm⟩ := map_cons_iff.1 e
        refine ⟨le_rfl,h3,v,hm,?_⟩
        have : x = true := by
          cases x
          · exact absurd hx h
          · rfl
        subst this
        simpa [c1,cb] using s
      · rintro ⟨-,h3,v,hm,s⟩
        refine ⟨by omega,h3,true::v,by simp [vl,hm],?_⟩
        simpa [c1,cb] using s
    rw [TT,TT,TT,ind_not h0,ind_congr h1,zero_add]
  · have h0 : ¬Tp a b 1 (p::m) r := by
      rintro ⟨-,-,u,e,-⟩
      obtain ⟨x,v,-,hx,-⟩ := map_cons_iff.1 e
      cases x <;> simp_all [vl]
    have c : cut a (p+1) = cut a p := by
      unfold cut
      by_cases q : p ≤ a
      · rw [ite_eq_left q,ite_eq_left (by omega)]
      · rw [ite_eq_right q,ite_eq_right (by omega)]
    have h1 : Tp a b (p+1) m r ↔ Tp a b p m r := by
      unfold Tp; rw [c,show p+1 ≤ b ↔ p ≤ b by omega]
    rw [TT,TT,TT,ind_not h0,ind_congr h1,add_zero]

lemma snoc_iff {p : ℕ} {m : List ℕ} {u : List Bool} : m++[p] = u.map (vl a b) ↔
    ∃ x v, u = v++[x] ∧ p = vl a b x ∧ m = v.map (vl a b) := by
  rcases u.eq_nil_or_concat with rfl | ⟨v,x,rfl⟩
  · simp
  · rw [concat_eq_append,map_append]
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := append_inj' h rfl
      exact ⟨x,v,rfl,by simpa using h2,h1⟩
    · rintro ⟨y,w,h,h1,h2⟩
      obtain ⟨rfl,h3⟩ := append_inj' h rfl
      obtain rfl : x = y := by simpa using h3
      rw [h1,h2]; rfl

/-- The same on the right. -/
lemma right_star (ha : 1 ≤ a) (hb : a < b) {r : ℕ} (h : r ≠ a) (m : List ℕ) (p : ℕ) :
    TT a b p m (r+1)+TT a b p (m++[r]) 1 = TT a b p m r := by
  have c1 : cut a 1 = [] := by simp [cut,ha]
  have cb : cut a b = [true] := by simp [cut,hb]
  by_cases pb : r = b
  · subst pb
    have h0 : ¬Tp a r p m (r+1) := fun h => by have := h.2.1; omega
    have h1 : Tp a r p (m++[r]) 1 ↔ Tp a r p m r := by
      constructor
      · rintro ⟨h3,-,u,e,s⟩
        obtain ⟨x,v,rfl,hx,hm⟩ := snoc_iff.1 e
        refine ⟨h3,le_rfl,v,hm,?_⟩
        have : x = true := by
          cases x
          · exact absurd hx h
          · rfl
        subst this
        simpa [c1,cb] using s
      · rintro ⟨h3,-,v,hm,s⟩
        refine ⟨h3,by omega,v++[true],by simp [vl,hm],?_⟩
        simpa [c1,cb] using s
    rw [TT,TT,TT,ind_not h0,ind_congr h1,zero_add]
  · have h0 : ¬Tp a b p (m++[r]) 1 := by
      rintro ⟨-,-,u,e,-⟩
      obtain ⟨x,v,-,hx,-⟩ := snoc_iff.1 e
      cases x <;> simp_all [vl]
    have c : cut a (r+1) = cut a r := by
      unfold cut
      by_cases q : r ≤ a
      · rw [ite_eq_left q,ite_eq_left (by omega)]
      · rw [ite_eq_right q,ite_eq_right (by omega)]
    have h1 : Tp a b p m (r+1) ↔ Tp a b p m r := by
      unfold Tp; rw [c,show r+1 ≤ b ↔ r ≤ b by omega]
    rw [TT,TT,TT,ind_not h0,ind_congr h1,add_zero]

/-- A word with two or more runs and multiplicity ≠ 0 is in the image of Q. -/
lemma mu_ne (ha : 1 ≤ a) (hb : a < b) {w : List Bool} {p r : ℕ} {m : List ℕ}
    (e : DB.rl w = p::(m++[r])) (h : mu a b w ≠ 0) : ∃ q u, w = Q a b q u := by
  rw [mu_two e] at h
  by_cases hp : p = a
  · by_cases hr : r = a
    · subst hp hr
      by_cases hm : ∃ u : List Bool, m = u.map (vl r b)
      · obtain ⟨u,rfl⟩ := hm
        obtain ⟨x,-,hx,-⟩ := ends (ne_nil e)
        exact ⟨x,u,by rw [Q,rr,← e,wr_rl w x hx]⟩
      · have z (p' r' : ℕ) : TT r b p' m r' = 0 := by
          refine ind_not ?_; rintro ⟨-,-,u,e,-⟩; exact hm ⟨u,e⟩
        have z1 (p' q' r' : ℕ) : TT r b p' (q'::m) r' = 0 := by
          refine ind_not ?_; rintro ⟨-,-,u,e,-⟩
          obtain ⟨x,v,-,-,e⟩ := map_cons_iff.1 e
          exact hm ⟨v,e⟩
        have z2 (p' q' r' : ℕ) : TT r b p' (m++[q']) r' = 0 := by
          refine ind_not ?_; rintro ⟨-,-,u,e,-⟩
          obtain ⟨x,v,-,-,e⟩ := snoc_iff.1 e
          exact hm ⟨v,e⟩
        have z3 (p' q' q r' : ℕ) : TT r b p' (q'::(m++[q])) r' = 0 := by
          refine ind_not ?_; rintro ⟨-,-,u,e,-⟩
          obtain ⟨x,v,-,-,e⟩ := map_cons_iff.1 e
          obtain ⟨x,v,-,-,e⟩ := snoc_iff.1 e
          exact hm ⟨v,e⟩
        simp [z,z1,z2,z3] at h
    · have h1 := right_star ha hb hr m (p+1)
      have h2 := right_star ha hb hr (p::m) 1
      have h3 := right_star ha hb hr m p
      rw [cons_append] at h2
      exact absurd (by linarith) h
  · have h1 := left_star ha hb hp m (r+1)
    have h2 := left_star ha hb hp (m++[r]) 1
    have h3 := left_star ha hb hp m r
    exact absurd (by linarith) h

/-! ### Words in the image of Q -/

lemma TT_map (hb : a < b) (p r : ℕ) (u : List Bool) (hp : p ≤ b) (hr : r ≤ b) :
    TT a b p (u.map (vl a b)) r = si a b (cut a p++u++cut a r) := by
  have : Tp a b p (u.map (vl a b)) r ↔ Sm a b (cut a p++u++cut a r) := by
    constructor
    · rintro ⟨-,-,v,e,s⟩
      rwa [(vl_inj hb).list_map e]
    · exact fun s => ⟨hp,hr,u,rfl,s⟩
  exact ind_congr this

/-- The map Q preserves the multiplicity. -/
theorem mu_Q (ha : 1 ≤ a) (hb : a < b) (q : Bool) (u : List Bool) :
    mu a b (Q a b q u) = mu a b u := by
  have e : DB.rl (Q a b q u) = a::(u.map (vl a b)++[a]) := by
    rw [Q,rl_wr _ _ (rr_pos ha hb u),rr]
  have c0 : cut a a = [] := by simp [cut]
  have c1 : cut a 1 = [] := by simp [cut,ha]
  have c2 : cut a (a+1) = [true] := by simp [cut]
  have m1 : a::u.map (vl a b) = (false::u).map (vl a b) := by simp [vl]
  have m2 : u.map (vl a b)++[a] = (u++[false]).map (vl a b) := by simp [vl]
  have m3 : a::(u++[false]).map (vl a b) = (false::(u++[false])).map (vl a b) := by simp [vl]
  rw [mu_two e,m1,m2,m3]
  have b1 : 1 ≤ b := by omega
  have b2 : a+1 ≤ b := hb
  rw [TT_map hb _ _ _ b2 b2,TT_map hb _ _ _ b2 b1,TT_map hb _ _ _ b1 b2,TT_map hb _ _ _ b1 b1,
    TT_map hb _ _ _ b2 hb.le,TT_map hb _ _ _ b1 hb.le,TT_map hb _ _ _ hb.le b2,
    TT_map hb _ _ _ hb.le b1,TT_map hb _ _ _ hb.le hb.le]
  simp only [c0,c1,c2,nil_append,append_nil,cons_append,mu]

/-! ### Words with at most one run -/

lemma si_one (ha : 1 ≤ a) (hb : a < b) {w : List Bool} {p : ℕ} (e : DB.rl w = [p]) :
    si a b w = if p ≤ b then 1 else 0 := by
  exact ind_ite (sm_one (by omega) ha e)

lemma TT_nil_left (ha : 1 ≤ a) (hb : a < b) (r : ℕ) :
    TT a b 1 [] r = if r ≤ b then 1 else 0 := by
  have : Tp a b 1 [] r ↔ r ≤ b := by
    refine ⟨fun h => h.2.1,fun h => ⟨by omega,h,[],rfl,?_⟩⟩
    have := sm_cut (b := b) (by omega) ha r
    simpa [show cut a 1 = [] by simp [cut,ha]] using this
  exact ind_ite this

lemma TT_nil_right (ha : 1 ≤ a) (hb : a < b) (r : ℕ) :
    TT a b r [] 1 = if r ≤ b then 1 else 0 := by
  have : Tp a b r [] 1 ↔ r ≤ b := by
    refine ⟨fun h => h.1,fun h => ⟨h,by omega,[],rfl,?_⟩⟩
    have := sm_cut (b := b) (by omega) ha r
    simpa [show cut a 1 = [] by simp [cut,ha]] using this
  exact ind_ite this

lemma TT_mid (ha : 1 ≤ a) (hb : a < b) (p : ℕ) :
    TT a b 1 [p] 1 = if p = a ∨ p = b then 1 else 0 := by
  have c1 : cut a 1 = [] := by simp [cut,ha]
  have : Tp a b 1 [p] 1 ↔ p = a ∨ p = b := by
    constructor
    · rintro ⟨-,-,u,e,-⟩
      obtain ⟨x,v,-,hx,-⟩ := map_cons_iff.1 e
      cases x <;> simp_all [vl]
    · rintro (h | h)
      · exact ⟨by omega,by omega,[false],by simp [vl,h],
          by simpa [c1] using (sm_one (a := a) (b := b) (by omega) ha (w := [false]) rfl).2 (by omega)⟩
      · exact ⟨by omega,by omega,[true],by simp [vl,h],
          by simpa [c1] using (sm_one (a := a) (b := b) (by omega) ha (w := [true]) rfl).2 (by omega)⟩
  exact ind_ite this

/-- The multiplicity of a word with one run. -/
theorem mu_one (ha : 1 ≤ a) (hb : a < b) {w : List Bool} {p : ℕ} (e : DB.rl w = [p]) :
    mu a b w = if p < b then (if p = a then 1 else 0)-(if p+1 = b then 1 else 0) else 0 := by
  have hw := ne_nil e
  obtain ⟨x,y,hx,hy⟩ := ends hw
  have hh (z : Bool) : (w++[z]).head? = some x := by rw [head?_append_of_ne_nil _ hw,hx]
  obtain ⟨r1,r2⟩ := rl_right (m := []) hy e
  obtain ⟨l1,l2⟩ := rl_left hx e
  obtain ⟨a1,a2⟩ := rl_left (hh y) r1
  obtain ⟨b1,b2⟩ := rl_left (hh !y) r2
  rw [mu_eq x y,si_one ha hb a1,si_two (m := []) b1,si_two (m := []) a2,si_two (m := [p]) b2,
    si_one ha hb l1,si_two (m := []) l2,si_one ha hb r1,si_two (p := p) (m := []) (r := 1) r2,
    si_one ha hb e,TT_nil_left ha hb,TT_nil_left ha hb,TT_nil_right ha hb,TT_nil_right ha hb,
    TT_mid ha hb]
  split_ifs <;> omega

lemma si_nil : si a b [] = 1 := by simp [si,ind,Sm.nil]
lemma si_letter (ha : 1 ≤ a) (hb : a < b) (x : Bool) : si a b [x] = 1 := by
  rw [si_one ha hb (p := 1) rfl,ite_eq_left (by omega)]
lemma si_pair (ha : 1 ≤ a) (hb : a < b) (x y : Bool) : si a b [x,y] = 1 := by
  have t := TT_nil_left ha hb 1
  rw [ite_eq_left (by omega)] at t
  cases x <;> cases y
  · rw [si_one ha hb (p := 2) rfl,ite_eq_left (by omega)]
  · rw [si_two (p := 1) (m := []) (r := 1) rfl,t]
  · rw [si_two (p := 1) (m := []) (r := 1) rfl,t]
  · rw [si_one ha hb (p := 2) rfl,ite_eq_left (by omega)]

/-- The empty word is strong. -/
theorem mu_nil (ha : 1 ≤ a) (hb : a < b) : mu a b [] = 1 := by
  simp only [mu,nil_append,si_pair ha hb,si_letter ha hb,si_nil]; norm_num

end Kol.Oa
#print axioms Kol.Oa.mu_Q
#print axioms Kol.Oa.mu_ne
#print axioms Kol.Oa.mu_one
#print axioms Kol.Oa.mu_nil
