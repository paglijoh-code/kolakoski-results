import CxRight
import KolakoskiCore.DZHull

/-! complexity-exponent, (In1) and (4.4): the first difference of the number of smooth words is the
number of right-special ones, and this is the number of stopped records. The proof is the
bispecial-word count of Weakley and of Cassaigne and Henry, for the letters 1 and 2. -/
namespace Kol.CX
open List
variable {a b c g i j m n h L : ℕ} {e z : Bool} {p q u v w x y : List Bool}

/-- The smooth words. -/
def LS : Set (List Bool) := {w | DB.Smooth w}

/-- p(n), the number of smooth words of length n. -/
noncomputable def ps (n : ℕ) : ℕ := (wn LS n).card

/-- v is right special among the smooth words. -/
def R (v : List Bool) : Prop := ∀ z, DB.Smooth (v ++ [z])

lemma smooth_iff (w : List Bool) :
    DB.Smooth w ↔ (∀ n ∈ DB.rl w, n ≤ 2) ∧ DB.Smooth (DB.Dw w) := by
  refine ⟨fun h => ⟨h 0,fun k => ?_⟩,fun h k => ?_⟩
  · have := h (k+1); rwa [Function.iterate_succ_apply] at this
  · cases k with
    | zero => exact h.1
    | succ k => rw [Function.iterate_succ_apply]; exact h.2 k

lemma smooth_E_iff (b : Bool) (u : List Bool) : DB.Smooth (E b u) ↔ DB.Smooth (DB.Dw (E b u)) := by
  rw [smooth_iff]
  refine and_iff_right fun n hn => ?_
  rw [DB.rl_E] at hn
  obtain ⟨y,-,rfl⟩ := mem_map.1 hn
  cases y <;> decide

lemma val_back (u : List Bool) : (u.map val).map (· == 2) = u := by
  rw [map_map]
  exact (map_congr_left fun y _ => by cases y <;> rfl).trans (map_id u)

lemma d1_cons_false (u : List Bool) : DB.d1 ((false :: u).map val) = u.map val := by
  simp [DB.d1,val]

lemma d1_cons_true (u : List Bool) : DB.d1 ((true :: u).map val) = (true :: u).map val := by
  simp [DB.d1,val]

lemma dl_snoc_false (u : List Bool) : DB.dl ((u ++ [false]).map val) = u.map val := by
  simp [DB.dl,val]

lemma dl_snoc_true (u : List Bool) : DB.dl ((u ++ [true]).map val) = (u ++ [true]).map val := by
  simp [DB.dl,val]

lemma Dw_ff (b : Bool) (u : List Bool) : DB.Dw (E b (false :: (u ++ [false]))) = u := by
  rw [DB.Dw,DB.rl_E,d1_cons_false,dl_snoc_false,val_back]

lemma Dw_ft (b : Bool) (u : List Bool) : DB.Dw (E b (false :: (u ++ [true]))) = u ++ [true] := by
  rw [DB.Dw,DB.rl_E,d1_cons_false,dl_snoc_true,val_back]

lemma Dw_tf (b : Bool) (u : List Bool) : DB.Dw (E b (true :: (u ++ [false]))) = true :: u := by
  rw [DB.Dw,DB.rl_E,d1_cons_true,← cons_append,dl_snoc_false,val_back]

lemma Dw_tt (b : Bool) (u : List Bool) :
    DB.Dw (E b (true :: (u ++ [true]))) = true :: (u ++ [true]) := by
  rw [DB.Dw,DB.rl_E,d1_cons_true,← cons_append,dl_snoc_true,val_back]

/-- The word with the complete runs u, continued by one letter. -/
lemma E_more (b : Bool) (u : List Bool) (z : Bool) : E b u ++ [b ^^ u.length.bodd] ++ [z] =
    if z = (b ^^ u.length.bodd) then E b (u ++ [true]) else E b (u ++ [false] ++ [false]) := by
  split_ifs with h
  · rw [E_append,h,append_assoc]; rfl
  · have : z = !(b ^^ u.length.bodd) := by cases z <;> cases h' : (b ^^ u.length.bodd) <;> simp_all
    rw [this,E_append,E_append,length_append,length_singleton,Nat.bodd_succ,append_assoc,
      append_assoc]
    cases b <;> cases u.length.bodd <;> rfl

/-- A right-special word and its list of complete runs, first run incomplete. -/
lemma R_single (c : Bool) (w : List Bool) :
    R ([!c] ++ E c w ++ [c ^^ w.length.bodd]) ↔ R w := by
  have e (z : Bool) : [!c] ++ E c w ++ [c ^^ w.length.bodd] ++ [z] =
      if z = (c ^^ w.length.bodd) then E (!c) (false :: (w ++ [true]))
      else E (!c) (false :: (w ++ [false] ++ [false])) := by
    rw [append_assoc [!c],append_assoc [!c],E_more]
    split_ifs <;> simp [E,val]
  constructor
  · intro h z
    cases z with
    | true =>
      have := h (c ^^ w.length.bodd)
      rwa [e,ite_eq_left rfl,smooth_E_iff,Dw_ft] at this
    | false =>
      have := h !(c ^^ w.length.bodd)
      rwa [e,ite_eq_right (by simp),smooth_E_iff,Dw_ff] at this
  · intro h z
    rw [e]
    split_ifs
    · rw [smooth_E_iff,Dw_ft]; exact h true
    · rw [smooth_E_iff,Dw_ff]; exact h false

/-- The same when the word starts with a complete run of length 2. -/
lemma R_double (c : Bool) (w : List Bool) :
    R (E c (true :: w) ++ [c ^^ (true :: w).length.bodd]) ↔ R (true :: w) := by
  constructor
  · intro h z
    cases z with
    | true =>
      have := h (c ^^ (true :: w).length.bodd)
      rwa [E_more,ite_eq_left rfl,smooth_E_iff,cons_append,Dw_tt] at this
    | false =>
      have := h !(c ^^ (true :: w).length.bodd)
      rwa [E_more,ite_eq_right (by simp),smooth_E_iff,cons_append,cons_append,Dw_tf] at this
  · intro h z
    rw [E_more]
    split_ifs
    · rw [smooth_E_iff,cons_append,Dw_tt]; exact h true
    · rw [smooth_E_iff,cons_append,cons_append,Dw_tf]; exact h false

lemma no_cube (c : Bool) : ¬ DB.Smooth [c,c,c] := fun h => by
  have := h 0 3 (by cases c <;> decide)
  omega

lemma smooth_nt : ∀ w : List Bool, DB.Smooth w → IG.NoTriple w
  | [], _ => trivial
  | [_], _ => trivial
  | [_,_], _ => trivial
  | a :: b :: c :: w, h => by
    refine ⟨?_,smooth_nt (b :: c :: w) (DB.smooth_suffix (suffix_cons _ _) h)⟩
    rintro ⟨rfl,rfl⟩
    exact no_cube a (DB.smooth_prefix ⟨w,rfl⟩ h)

lemma R_nil : R [] := fun z => by
  cases z <;> exact DB.smooth_of_iter 1 (by decide) (by decide)

lemma R_one (c : Bool) : R [c] := fun z => by
  cases c <;> cases z <;> exact DB.smooth_of_iter 2 (by decide) (by decide)

lemma R_tail (h : R (e :: v)) : R v := fun z => DB.smooth_suffix (suffix_cons e _) (h z)

lemma not_R_cc (c : Bool) (h : R (v ++ [c,c])) : False :=
  no_cube c (DB.smooth_suffix ⟨v,by simp⟩ (h c))

/-- Each right-special smooth word has a right-special extension to the left, and it has two of them
exactly if it is one of the words M(p). -/
theorem R_left : ∀ (N : ℕ) (v : List Bool), v.length = N → R v →
    (R (true :: v) ∨ R (false :: v)) ∧ (R (true :: v) ∧ R (false :: v) ↔ ∃ p, Mk p = v) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro v hN rv
  rcases eq_or_ne v [] with rfl | hv
  · exact ⟨Or.inl (R_one _),fun _ => ⟨[],rfl⟩,fun _ => ⟨R_one _,R_one _⟩⟩
  have sv : DB.Smooth v := DB.smooth_prefix (prefix_append v _) (rv true)
  obtain ⟨x,w,c,e,hx⟩ := split_runs v hv (smooth_nt v sv) fun r z e => by
    rw [e] at rv; exact not_R_cc z rv
  have one (h1 : R ((!c) :: v)) (h2 : ¬ R (c :: v)) (h3 : ∀ p, Mk p ≠ v) :
      (R (true :: v) ∨ R (false :: v)) ∧ (R (true :: v) ∧ R (false :: v) ↔ ∃ p, Mk p = v) := by
    refine ⟨?_,fun h => absurd ?_ h2,fun ⟨p,hp⟩ => absurd hp (h3 p)⟩
    · cases c
      · exact Or.inl h1
      · exact Or.inr h1
    · cases c
      · exact h.2
      · exact h.1
  rcases hx with rfl | ⟨rfl,rfl | ⟨w',rfl⟩⟩
  · -- the first run is incomplete
    have rw' : R w := by rw [e] at rv; exact (R_single c w).1 rv
    have lw : w.length < N := by
      rw [← hN,e]; simp only [length_append,length_E,length_singleton]
      have := length_le_valsum w; omega
    obtain ⟨i1,i2⟩ := ih _ lw w rfl rw'
    have same : R ((!c) :: v) ↔ R (true :: w) := by
      rw [← R_double (!c) w,e]
      have : (!c) :: ([!c] ++ E c w ++ [c ^^ w.length.bodd]) =
          E (!c) (true :: w) ++ [(!c) ^^ (true :: w).length.bodd] := by
        simp only [E,Bool.not_not,length_cons,Nat.bodd_succ]
        have : ((!c) ^^ !w.length.bodd) = (c ^^ w.length.bodd) := by
          cases c <;> cases w.length.bodd <;> rfl
        rw [this]; rfl
      rw [this]
    have other : R (c :: v) ↔ R (false :: w) := by
      rw [← R_single (!c) (false :: w),e]
      have : c :: ([!c] ++ E c w ++ [c ^^ w.length.bodd]) =
          [!!c] ++ E (!c) (false :: w) ++ [(!c) ^^ (false :: w).length.bodd] := by
        simp only [E,Bool.not_not,length_cons,Nat.bodd_succ]
        have : ((!c) ^^ !w.length.bodd) = (c ^^ w.length.bodd) := by
          cases c <;> cases w.length.bodd <;> rfl
        rw [this]; rfl
      rw [this]
    have vP : v = Pd (c ^^ w.length.bodd) w := by
      rw [Pd_eq,show ((c ^^ w.length.bodd) ^^ w.length.bodd) = c by
        cases c <;> cases w.length.bodd <;> rfl,e]; simp
    have wit : (∃ p, Mk p = v) ↔ ∃ p, Mk p = w := by
      constructor
      · rintro ⟨p,hp⟩
        cases p with
        | nil => exact absurd hp.symm hv
        | cons a p => rw [Mk,vP] at hp; exact ⟨p,(Pd_inj hp).2⟩
      · rintro ⟨p,hp⟩; exact ⟨(c ^^ w.length.bodd) :: p,by rw [Mk,hp,vP]⟩
    rw [wit,← i2,← same,← other]
    rw [← same,← other] at i1
    cases c
    · exact ⟨i1,Iff.rfl⟩
    · exact ⟨i1.symm,and_comm⟩
  · -- one letter
    have e : v = [c] := by rw [e]; simp [E]
    rw [e] at one ⊢
    refine one ?_ (fun h => not_R_cc (v := []) c h) fun p hp => ?_
    · have := (R_single c []).2 R_nil
      simpa [E] using this
    · have := congrArg length hp
      cases p with
      | nil => simp [Mk] at this
      | cons a p => rw [Mk,length_Pd] at this; simp at this
  · -- the first run has length 2
    have e' : v = c :: c :: (E (!c) w' ++ [c ^^ (true :: w').length.bodd]) := by rw [e]; rfl
    refine one ?_ ?_ fun p hp => ?_
    · have h : R (true :: w') := by rw [e] at rv; exact (R_double c w').1 rv
      rw [e]; exact (R_single c (true :: w')).2 h
    · intro h
      rw [e'] at h
      exact no_cube c (DB.smooth_prefix ⟨_,rfl⟩ (h true))
    · cases p with
      | nil => exact hv hp.symm
      | cons a p =>
        rw [Mk,Pd_eq,e'] at hp
        cases h : Mk p with
        | nil =>
          rw [h] at hp
          have := congrArg length hp
          simp [E] at this
        | cons y u =>
          rw [h] at hp
          obtain ⟨r,hr⟩ := DZ.Cy.E_cons_head (a ^^ (y :: u).length.bodd) y u
          rw [hr,cons_append,cons_eq_cons,cons_eq_cons] at hp
          rw [hp.2.1] at hp
          exact absurd hp.1 (by cases c <;> simp)

/-- M(p) is right special. -/
lemma R_Mk : ∀ p, R (Mk p)
  | [] => R_nil
  | e :: p => by
    rw [Mk,Pd_eq]
    have := (R_single (e ^^ (Mk p).length.bodd) (Mk p)).2 (R_Mk p)
    rwa [show ((e ^^ (Mk p).length.bodd) ^^ (Mk p).length.bodd) = e by
      cases e <;> cases (Mk p).length.bodd <;> rfl] at this

/-- The words of length n+1 of a set, counted by their first letter and their tail. -/
lemma card_left (A : Set (List Bool)) (n : ℕ) :
    (wn A (n+1)).card = (wn {v | true :: v ∈ A} n).card+(wn {v | false :: v ∈ A} n).card := by
  classical
  have inj (c : Bool) : Function.Injective fun v : List Bool => c :: v :=
    fun _ _ h => (cons_eq_cons.1 h).2
  rw [← Finset.card_image_of_injective (wn {v | true :: v ∈ A} n) (inj true),
    ← Finset.card_image_of_injective (wn {v | false :: v ∈ A} n) (inj false),
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext u
    simp only [Finset.mem_union,Finset.mem_image,mem_wn,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l,h⟩
      cases u with
      | nil => simp at l
      | cons c u =>
        have l' : u.length = n := by simpa using l
        cases c
        · exact Or.inr ⟨u,⟨l',h⟩,rfl⟩
        · exact Or.inl ⟨u,⟨l',h⟩,rfl⟩
    · rintro (⟨v,⟨l,h⟩,rfl⟩ | ⟨v,⟨l,h⟩,rfl⟩) <;> exact ⟨by simp [l],h⟩
  · rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨v,-,rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨w,-,h⟩ := Finset.mem_image.1 h2
    simp at h

/-- The same with the last letter. -/
lemma card_right (A : Set (List Bool)) (n : ℕ) :
    (wn A (n+1)).card = (wn {v | v ++ [true] ∈ A} n).card+(wn {v | v ++ [false] ∈ A} n).card := by
  classical
  have rev (B : Set (List Bool)) (m : ℕ) : (wn B m).card = (wn {v | v.reverse ∈ B} m).card := by
    refine Finset.card_bij (fun v _ => v.reverse) (fun v hv => ?_) (fun _ _ _ _ h =>
      reverse_injective h) fun v hv => ?_
    · obtain ⟨h1,h2⟩ := mem_wn.1 hv
      exact mem_wn.2 ⟨by simpa using h1,by simpa using h2⟩
    · obtain ⟨h1,h2⟩ := mem_wn.1 hv
      exact ⟨v.reverse,mem_wn.2 ⟨by simpa using h1,h2⟩,reverse_reverse v⟩
  rw [rev A,card_left,rev {v | v ++ [true] ∈ A},rev {v | v ++ [false] ∈ A}]
  simp only [Set.mem_ofPred_eq,reverse_cons]

lemma card_two (A B : Set (List Bool)) (n : ℕ) :
    (wn A n).card+(wn B n).card = (wn (A ∪ B) n).card+(wn (A ∩ B) n).card := by
  classical
  rw [← Finset.card_union_add_card_inter]
  congr 2 <;> ext u <;> simp only [Finset.mem_union,Finset.mem_inter,mem_wn,Set.mem_union,
    Set.mem_inter_iff] <;> tauto

/-- Every smooth word can be continued to the right. -/
lemma smooth_ext (h : DB.Smooth w) : ∃ z, DB.Smooth (w ++ [z]) := by
  obtain ⟨x,hx,a,e⟩ := DZ.mem_Lg_Xs.2 h
  refine ⟨x (a+w.length),?_⟩
  have := hx a (w.length+1)
  rwa [TT.wd_succ,e] at this

/-- p(n+1) − p(n) is the number of right-special smooth words of length n. -/
theorem ps_step (n : ℕ) : ps (n+1) = ps n+(wn {v | R v} n).card := by
  rw [ps,card_right,card_two]
  congr 2
  · congr 1; ext v
    refine ⟨fun h => ?_,fun h => ?_⟩
    · rcases h with h | h <;> exact DB.smooth_prefix (prefix_append v _) h
    · obtain ⟨z,hz⟩ := smooth_ext h
      cases z
      · exact Or.inr hz
      · exact Or.inl hz
  · congr 1; ext v
    exact ⟨fun h z => by cases z; exacts [h.2,h.1],fun h => ⟨h true,h false⟩⟩

/-- The records with |M(p)| = n. -/
noncomputable def lev (n : ℕ) : Finset (List Bool) :=
  (short Set.univ (n+1)).filter fun p => (Mk p).length = n

lemma mem_lev : p ∈ lev n ↔ (Mk p).length = n := by
  rw [lev,Finset.mem_filter,mem_short]
  exact ⟨fun h => h.2,fun h => ⟨⟨trivial,by omega⟩,h⟩⟩

/-- The number of right-special smooth words grows by the number of records with |M(p)| = n. -/
theorem R_step (n : ℕ) : (wn {v | R v} (n+1)).card = (wn {v | R v} n).card+(lev n).card := by
  classical
  rw [card_left,card_two]
  congr 1
  · congr 2; ext v
    exact ⟨fun h => h.elim R_tail R_tail,fun h => (R_left _ v rfl h).1⟩
  · rw [← Finset.card_image_of_injective (lev n) (fun p q h => Mk_inj p q h)]
    congr 1; ext v
    rw [mem_wn,Finset.mem_image]
    constructor
    · rintro ⟨l,h⟩
      obtain ⟨p,hp⟩ := (R_left _ v rfl (R_tail h.1)).2.1 h
      exact ⟨p,mem_lev.2 (by rw [hp,l]),hp⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨mem_lev.1 hp,(R_left _ _ rfl (R_Mk p)).2.2 ⟨p,rfl⟩⟩

lemma stop_succ : Stop (n+1) p ↔ (Stop n p ∧ (Mk p).length ≠ n) ∨
    ∃ e q, p = e :: q ∧ (Mk q).length = n := by
  constructor
  · rintro ⟨h1,h2⟩
    by_cases h : ∃ b v, p = b ++ v ∧ b ≠ [] ∧ n+4 ≤ Y v
    · right
      obtain ⟨b,v,rfl,hb,hv⟩ := h
      have hv' := h2 b v rfl hb
      rcases eq_nil_or_concat' b with rfl | ⟨b,e,rfl⟩
      · exact absurd rfl hb
      cases b with
      | nil => exact ⟨e,v,by simp,by unfold Y at hv hv'; omega⟩
      | cons c b =>
        have := h2 (c :: b) (e :: v) (by simp) (by simp)
        have := Y_lt e v
        omega
    · push Not at h
      left
      refine ⟨⟨by omega,fun b v e hb => h b v e hb⟩,?_⟩
      unfold Y at h1; omega
  · rintro (⟨⟨h1,h2⟩,h3⟩ | ⟨e,q,rfl,h⟩)
    · exact ⟨by unfold Y at h1 ⊢; omega,fun b v e hb => (h2 b v e hb).trans (by omega)⟩
    · have l : Y q = n+4 := by unfold Y; omega
      have := Y_lt e q
      refine ⟨by omega,fun b v r hb => ?_⟩
      cases b with
      | nil => exact absurd rfl hb
      | cons c b =>
        rw [cons_append,cons_eq_cons] at r
        have := Y_mono b v
        rw [← r.2] at this; omega

/-- The number of stopped records grows in the same way. -/
theorem stops_step (n : ℕ) :
    (stops Set.univ (n+1)).card = (stops Set.univ n).card+(lev n).card := by
  classical
  have inj (c : Bool) : Function.Injective fun v : List Bool => c :: v :=
    fun _ _ h => (cons_eq_cons.1 h).2
  have sub : lev n ⊆ stops Set.univ n := by
    intro p hp
    have l := mem_lev.1 hp
    refine mem_stops.2 ⟨trivial,by unfold Y; omega,fun b v e hb => ?_⟩
    cases b with
    | nil => exact absurd rfl hb
    | cons c b =>
      have h1 := Y_mono b v
      have h2 := Y_lt c (b ++ v)
      rw [← cons_append,← e] at h2
      unfold Y at h1 h2 ⊢; omega
  have eq : stops Set.univ (n+1) = (stops Set.univ n \ lev n) ∪
      ((lev n).image (fun v => true :: v) ∪ (lev n).image fun v => false :: v) := by
    ext p
    simp only [mem_stops,stop_succ,Finset.mem_union,Finset.mem_sdiff,Finset.mem_image,mem_lev]
    constructor
    · rintro ⟨-,h | ⟨e,q,rfl,h⟩⟩
      · exact Or.inl ⟨⟨trivial,h.1⟩,h.2⟩
      · cases e
        · exact Or.inr (Or.inr ⟨q,h,rfl⟩)
        · exact Or.inr (Or.inl ⟨q,h,rfl⟩)
    · rintro (h | ⟨q,h,rfl⟩ | ⟨q,h,rfl⟩)
      · exact ⟨trivial,Or.inl ⟨h.1.2,h.2⟩⟩
      · exact ⟨trivial,Or.inr ⟨_,q,rfl,h⟩⟩
      · exact ⟨trivial,Or.inr ⟨_,q,rfl,h⟩⟩
  rw [eq,Finset.card_union_of_disjoint,Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (inj true),Finset.card_image_of_injective _ (inj false),
    Finset.card_sdiff_of_subset sub]
  · have := Finset.card_le_card sub; omega
  · rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨v,-,rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨w,-,h⟩ := Finset.mem_image.1 h2
    simp at h
  · rw [Finset.disjoint_left]
    intro u h1 h2
    have h1 := (mem_stops.1 (Finset.mem_sdiff.1 h1).1).2.2
    have bad : ∀ (e : Bool) (q : List Bool), q ∈ lev n → u = e :: q → False := fun e q hq r => by
      have := h1 [e] q r (by simp)
      have := mem_lev.1 hq
      unfold Y at *; omega
    rcases Finset.mem_union.1 h2 with h | h
    · obtain ⟨q,hq,r⟩ := Finset.mem_image.1 h; exact bad true q hq r.symm
    · obtain ⟨q,hq,r⟩ := Finset.mem_image.1 h; exact bad false q hq r.symm

lemma short_step (n : ℕ) :
    (short Set.univ (n+1)).card = (short Set.univ n).card+(lev n).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext p
    rw [Finset.mem_union,mem_short,mem_short,mem_lev]
    simp only [Set.mem_univ,true_and]; omega
  · rw [Finset.disjoint_left]
    intro p h1 h2
    have := (mem_short.1 h1).2
    have := mem_lev.1 h2
    omega

/-- (4.4): the right-special smooth words, the records with |M(p)| < n and the stopped ones. -/
theorem counts_agree (n : ℕ) : (wn {v | R v} n).card = 1+(short Set.univ n).card ∧
    (stops Set.univ n).card = 1+(short Set.univ n).card := by
  induction n with
  | zero =>
    have s0 : short Set.univ 0 = ∅ := by ext p; simp [mem_short]
    have r0 : wn {v | R v} 0 = {[]} := by
      ext v; rw [mem_wn,Finset.mem_singleton]
      exact ⟨fun h => length_eq_zero_iff.1 h.1,by rintro rfl; exact ⟨rfl,R_nil⟩⟩
    have t0 : stops Set.univ 0 = {[]} := by
      ext v; rw [mem_stops,Finset.mem_singleton]
      constructor
      · rintro ⟨-,-,h⟩
        by_contra q
        have := h v [] (by simp) q
        have := Y_ge []
        omega
      · rintro rfl
        exact ⟨trivial,Y_ge _,fun b v e hb => absurd (append_eq_nil_iff.1 e.symm).1 hb⟩
    rw [s0,r0,t0]; simp
  | succ n ih => rw [R_step,stops_step,short_step]; omega

/-- (In1) and (4.4): p(n+1) − p(n) = 1 + #{p : |M(p)| < n} = #𝓕(n). -/
theorem first_difference (n : ℕ) : ps (n+1) = ps n+(1+(short Set.univ n).card) ∧
    ps (n+1) = ps n+(stops Set.univ n).card := by
  obtain ⟨h1,h2⟩ := counts_agree n
  have := ps_step n
  omega

end Kol.CX
#print axioms Kol.CX.first_difference
