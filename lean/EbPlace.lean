import EbBase
import EbPair
import EsBridge
import SrCross

/-! equal-types-phases, Lemma 9: the copies of an n-cell in the tile of height n+d, read off at the
places of the word n rows above. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.Sr Kol.FG Kol.FL Kol.Dk Finset
variable {x y : ℤ → Bool} {n d : ℕ}

lemma rn_unit' (a : ℤ) (x : ℤ → Bool) : rn a (a+1) x = if x a ≠ x (a+1) then 1 else 0 := by
  rw [rn,show Ico a (a+1) = {a} by ext; simp; omega,filter_singleton]
  split_ifs <;> rfl

/-- Counting runs between two sites: the difference of their places in the row above. -/
lemma rn_index (hx : x ∈ Xs) {a b p q : ℤ} (h : a ≤ b) (hp : InRun x a p) (hq : InRun x b q) :
    (rn a b x : ℤ) = q-p := by
  have hN := noTri_of_mem_Xs hx
  have sm := strictMono_rs (noTri_hd hN) (isRS_hd hN)
  have uniq {z k k' : ℤ} (u : InRun x z k) (v : InRun x z k') : k = k' := by
    obtain ⟨u1,u2⟩ := u; obtain ⟨v1,v2⟩ := v
    have := sm.lt_iff_lt.1 (show rs (hd x) k < rs (hd x) (k'+1) by omega)
    have := sm.lt_iff_lt.1 (show rs (hd x) k' < rs (hd x) (k+1) by omega)
    omega
  induction b, h using Int.leInduction generalizing q with
  | base => rw [rn_self,uniq hp hq]; simp
  | succ b h ih =>
    obtain ⟨r,hr⟩ := exists_inRun hN b
    have i := ih hr
    rw [rn_add h (by omega),rn_unit' b x]
    have l := InRun.letter hN hr
    have l' := InRun.letter hN hq
    by_cases c : b+1 < st x+rs (hd x) (r+1)
    · have e := uniq hq ⟨by have := hr.1; omega,c⟩
      rw [l,l',e]; simp [i]
    · have e : q = r+1 := uniq hq ⟨by have := hr.2; omega,by have := hr.2; have := sm (lt_add_one (r+1)); omega⟩
      rw [l,l',e,Int.bodd_add]
      push_cast
      rw [i,ite_eq_left (by cases x 0 <;> cases r.bodd <;> decide)]; ring

variable (n) in
/-- The first letters of the l-th cell. -/
noncomputable def cl (x : ℤ → Bool) (l : ℕ) : List Bool := Od.g val (wd (DD^[n] x) 0 l) (ps n x)

lemma En_self (hx : x ∈ Xs) (i : ℤ) : Dk.En n x i ≤ Dk.En n x i ∧ Dk.En n x i < Dk.En n x (i+1) :=
  ⟨le_rfl,En_mono n hx (lt_add_one i)⟩

lemma cl_len (l : ℕ) : (cl n x l).length = n := by simp [cl,length_ps]

lemma cell_kz (hx : x ∈ Xs) {s : ℤ} {i : ℕ} (hs : Dk.En n x i ≤ s ∧ s < Dk.En n x (i+1)) :
    kz n (zsh s x) = DD^[n] x i :: cl n x i := by
  obtain ⟨a,b⟩ := cross n hx hs
  rw [kz,a,b,zsh_apply,zero_add]; rfl

/-- The cell of a later place. -/
lemma cl_step {i j : ℕ} (h : i ≤ j) :
    cl n x j = Od.g val (wd (DD^[n] x) i (j-i)) (cl n x i) := by
  have := wd_add (DD^[n] x) 0 i (j-i)
  rw [Nat.add_sub_cancel' h,zero_add] at this
  rw [cl,this,Od.g_append,cl]

lemma En_len (hx : x ∈ Xs) {i j : ℕ} (h : i ≤ j) :
    Dk.En n x j-Dk.En n x i = (run (Od.X val) (wd (DD^[n] x) i (j-i)) (cl n x i)).length := by
  have e := En_self (n := n) hx i
  have w := congrArg List.length (word_cross n (zsh_mem_Xs hx (Dk.En n x i)) (j-i))
  obtain ⟨a,b⟩ := cross n hx e
  rw [length_wd,En_zsh n hx e,En_zsh n hx e,a,b,wd_zsh] at w
  rw [add_zero,sub_self,sub_zero,zero_add,Nat.cast_sub h,add_sub_cancel] at w
  have := (En_mono n hx).monotone (show (i:ℤ) ≤ j by exact_mod_cast h)
  rw [cl,← w]; omega

/-- **The number of runs** between the starts of two cells is the length of the word one row up. -/
lemma runs_between (k : ℕ) (hx : x ∈ Xs) {i j : ℕ} (h : i ≤ j) :
    rn (Dk.En (k+2) x i) (Dk.En (k+2) x j) x =
      Od.S val (dn (wd (DD^[k+2] x) i (j-i)) ((cl (k+2) x i).take k)) := by
  have hN := noTri_of_mem_Xs hx
  have sm := strictMono_rs (noTri_hd hN) (isRS_hd hN)
  have r (l : ℤ) : InRun x (Dk.En (k+1+1) x l) (Dk.En (k+1) (DD x) l) := by
    rw [En_succ]; exact ⟨le_rfl,by have := sm (lt_add_one (Dk.En (k+1) (DD x) l)); omega⟩
  have e := rn_index hx ((En_mono (k+2) hx).monotone (show (i:ℤ) ≤ j by exact_mod_cast h)) (r i) (r j)
  rw [En_len (DD_mem_Xs hx) h] at e
  have t : cl (k+1) (DD x) i = (cl (k+2) x i).take (k+1) := by
    unfold cl
    have q : FG.ps (k+2) x = FG.ps (k+1) (DD x)++[FG.ph (k+2) x] := rfl
    rw [Od.g_take,q,List.take_left' (length_ps ..)]
    rfl
  have l : k < (cl (k+2) x i).length := by rw [cl_len]; omega
  rw [t,List.take_succ_eq_append_getElem l] at e
  have u := dn_snoc (wd (DD^[k+2] x) i (j-i)) ((cl (k+2) x i).take k) ((cl (k+2) x i)[k])
  have v := congrArg List.length u
  rw [Od.length_X] at v
  rw [← v]
  exact_mod_cast e

/-- The word between two places. -/
lemma str_wd (X : ℤ → Bool) {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    Es.str (wd X 0 m) i j = wd X (min i j : ℕ) (max i j-min i j) := by
  unfold Es.str
  rw [Es.wd_take _ (max_le hi hj)]
  have := wd_add X 0 (min i j) (max i j-min i j)
  rw [Nat.add_sub_cancel' min_le_max,zero_add] at this
  rw [this,List.drop_left' (length_wd ..)]

/-- Two places have the same type exactly if they have the same letter and the word between them is
even all the way down. -/
lemma same_type (k : ℕ) {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    cl (k+2) x j = cl (k+2) x i ↔
      Bc (Es.str (wd (DD^[k+2] x) 0 m) i j) ((cl (k+2) x i).take k) := by
  have two (z : List Bool) (h : z.length = k+2) : ∃ e e', z = z.take k++[e,e'] := by
    have : (z.drop k).length = 2 := by rw [List.length_drop,h]; omega
    obtain ⟨e,e',q⟩ := List.length_eq_two.1 this
    exact ⟨e,e',by rw [← q,List.take_append_drop]⟩
  obtain ⟨e,e',q⟩ := two _ (cl_len (n := k+2) (x := x) i)
  rw [← bc_fix _ _ e e',← q,str_wd _ hi hj]
  rcases le_total i j with h | h
  · rw [min_eq_left h,max_eq_right h,← cl_step h]
  · rw [min_eq_right h,max_eq_left h]
    have s := cl_step (n := k+2) (x := x) h
    constructor
    · intro a; rw [← a,← s,a]
    · intro a; exact Od.g_inj _ (s.symm.trans a.symm)

/-- If the types agree, the number of runs is the same from either side. -/
lemma runs_type (k : ℕ) (hx : x ∈ Xs) {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (e : cl (k+2) x j = cl (k+2) x i) :
    rn (min (Dk.En (k+2) x j) (Dk.En (k+2) x i)) (max (Dk.En (k+2) x j) (Dk.En (k+2) x i)) x =
      Od.S val (dn (Es.str (wd (DD^[k+2] x) 0 m) i j) ((cl (k+2) x i).take k)) := by
  have mo := (En_mono (k+2) hx).monotone
  rw [str_wd _ hi hj]
  rcases le_total i j with h | h
  · have o := mo (show (i:ℤ) ≤ j by exact_mod_cast h)
    rw [min_eq_right o,max_eq_left o,min_eq_left h,max_eq_right h,runs_between k hx h]
  · have o := mo (show (j:ℤ) ≤ i by exact_mod_cast h)
    rw [min_eq_left o,max_eq_right o,min_eq_right h,max_eq_left h,runs_between k hx h,e]

/-- The places with the same letter. -/
def Jc (W : List Bool) (i : ℕ) : Finset ℕ :=
  (range W.length).filter fun j => W.getD j false = W.getD i false

/-- The starts of the copies are the starts of the cells at the places of the same type. -/
lemma copies_card (k d : ℕ) (hx : x ∈ Xs) (h : tl (k+2+d) x = 0) {i : ℕ}
    (hi : i < (Wty (kz d (DD^[k+2] x))).length) (R : ℤ → Prop) [DecidablePred R] :
    ((Ico (tl (k+2+d) x) (th (k+2+d) x)).filter fun z => (tl (k+2) (zsh z x) = 0 ∧
      kz (k+2) (zsh z x) = kz (k+2) (zsh (Dk.En (k+2) x i) x)) ∧ R z).card =
    ((Jc (Wty (kz d (DD^[k+2] x))) i).filter fun j =>
      Bc (Es.str (Wty (kz d (DD^[k+2] x))) i j) ((cl (k+2) x i).take k) ∧ R (Dk.En (k+2) x j)).card := by
  have hX' := Es.it_Xs' (k+2) hx
  have t0 := Es.tl_top (k+2) d hx h
  have tp := (tl_nonpos_th_pos d hX').2
  have w := wd_tile d hX'
  rw [t0,sub_zero] at w
  set m := (th d (DD^[k+2] x)).toNat with hm
  have lm : (Wty (kz d (DD^[k+2] x))).length = m := by rw [← w,length_wd]
  have mono := En_mono (k+2) hx
  have e1 : Dk.En (k+2) x (m:ℤ) = th (k+2+d) x := by
    have := En_comp (k+2) d x 1
    rw [En_one,En_one] at this
    rw [this,show (m:ℤ) = th d (DD^[k+2] x) by omega]
  have e0 : Dk.En (k+2) x ((0:ℕ):ℤ) = 0 := by
    have := En_comp (k+2) d x 0
    rw [En_zero,En_zero,h,t0] at this; exact this.symm
  rw [lm] at hi
  have ty (j : ℕ) (hj : j < m) : (Wty (kz d (DD^[k+2] x))).getD j false = DD^[k+2] x j := by
    rw [← w,Es.wd_get _ hj]
  symm
  refine card_bij (fun j _ => Dk.En (k+2) x j) ?_ ?_ ?_
  · intro j hj
    simp only [Jc,mem_filter,mem_range] at hj
    obtain ⟨⟨a,b⟩,c,r⟩ := hj
    rw [lm] at a
    rw [ty j a,ty i hi] at b
    rw [← w,← same_type k hi.le a.le] at c
    refine mem_filter.2 ⟨mem_Ico.2 ⟨?_,?_⟩,⟨?_,?_⟩,r⟩
    · rw [h,← e0]; exact mono.monotone (by push_cast; omega)
    · rw [← e1]; exact mono (by exact_mod_cast a)
    · rw [← En_zero,En_zsh _ hx (En_self hx j),add_zero,sub_self]
    · rw [cell_kz hx (En_self hx j),cell_kz hx (En_self hx i),b,c]
  · intro a _ b _ q; exact_mod_cast mono.injective q
  · intro z hz
    obtain ⟨a,⟨b,c⟩,r⟩ := mem_filter.1 hz
    have a := mem_Ico.1 a
    rw [h,← e0,← e1] at a
    obtain ⟨j,hj⟩ : ∃ j : ℕ, j < m ∧ Dk.En (k+2) x j ≤ z ∧ z < Dk.En (k+2) x (j+1) := by
      have : ∀ M : ℕ, z < Dk.En (k+2) x (M:ℤ) → ∃ j : ℕ, j < M ∧ Dk.En (k+2) x j ≤ z ∧ z < Dk.En (k+2) x (j+1) := by
        intro M
        induction M with
        | zero => intro q; omega
        | succ M ih =>
          intro q
          rcases lt_or_ge z (Dk.En (k+2) x (M:ℤ)) with g | g
          · obtain ⟨j,u,v⟩ := ih g; exact ⟨j,by omega,v⟩
          · exact ⟨M,by omega,g,by push_cast at q; exact q⟩
      exact this m a.2
    have s : Dk.En (k+2) x j = z := by
      have := En_zsh (k+2) hx hj.2 0
      rw [En_zero,b,add_zero] at this; omega
    refine ⟨j,?_,s⟩
    rw [← s,cell_kz hx (En_self hx j),cell_kz hx (En_self hx i),List.cons.injEq] at c
    simp only [Jc,mem_filter,mem_range]
    rw [lm,ty j hj.1,ty i hi,← w,← same_type k hi.le hj.1.le]
    exact ⟨⟨hj.1,c.1⟩,c.2,s ▸ r⟩

end Kol.Eb
#print axioms Kol.Eb.copies_card
#print axioms Kol.Eb.runs_type
