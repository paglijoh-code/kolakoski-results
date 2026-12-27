import MixRuns

/-! mixed-alphabets, §4: two-sided smooth sequences, cuts, phases and Lemma 2. -/
namespace Kol.MA
open Finset
variable {b k n m a d D : ℕ} {p q i j : ℤ}

/-! Words given by the first letters of their derivatives. -/

/-- The word that starts with a and has the run lengths w, with one more letter at the end. -/
def ex (b : ℕ) : ℕ → List ℕ → List ℕ
  | a, [] => [a]
  | a, n::w => List.replicate n a ++ ex b (bar b a) w

/-- The word whose derivatives start with the letters of the list. -/
def Wd (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | d::q => ex b d (Wd b q)

/-- The word L_D of the note. -/
def LL (b D : ℕ) : List ℕ := Wd b (List.replicate D 1)
/-- The word R_D of the note. -/
def RR (b D : ℕ) : List ℕ := Wd b (List.replicate D b)
/-- The word B_D of the note. -/
def BB (b D : ℕ) : List ℕ := (LL b D).reverse ++ RR b D

lemma length_ex (a : ℕ) (w : List ℕ) : (ex b a w).length = w.sum+1 := by
  induction w generalizing a with
  | nil => rfl
  | cons n w ih => unfold ex; rw [List.length_append,List.length_replicate,ih,List.sum_cons]; ring

def Let (b n : ℕ) : Prop := n = 1 ∨ n = b

lemma let_bar (n : ℕ) : Let b (bar b n) := by
  unfold bar Let; split
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma bar_bar (hb : b ≠ 1) (h : Let b n) : bar b (bar b n) = n := by
  unfold bar; rcases h with rfl | rfl <;> simp [hb]

lemma bar_ne (hb : b ≠ 1) (h : Let b n) : bar b n ≠ n := by
  unfold bar; rcases h with rfl | rfl <;> simp [hb,Ne.symm hb]

lemma eq_bar (h : Let b n) (g : Let b m) (ne : m ≠ n) : m = bar b n := by
  unfold bar
  rcases h with rfl | rfl
  · rw [ite_eq_left rfl]; exact g.resolve_left ne
  · have : m = 1 := g.resolve_right ne
    subst this
    rw [ite_eq_right (Ne.symm ne)]

lemma ex_let (h : Let b a) (w : List ℕ) : ∀ x ∈ ex b a w, Let b x := by
  induction w generalizing a with
  | nil => intro x hx; rw [List.mem_singleton.mp hx]; exact h
  | cons n w ih =>
    intro x hx
    rcases List.mem_append.mp hx with g | g
    · rw [List.eq_of_mem_replicate g]; exact h
    · exact ih (let_bar a) x g

lemma Wd_let (l : List ℕ) (h : ∀ d ∈ l, Let b d) : ∀ x ∈ Wd b l, Let b x := by
  cases l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons d l => exact ex_let (h d List.mem_cons_self) _

lemma Let.pos (hb : 0 < b) (h : Let b n) : 0 < n := by rcases h with rfl | rfl <;> omega

/-! One-sided sequences and their derivatives. -/

lemma pre_nil {α : Type*} (x : ℕ → α) : Pre [] x := fun _ h => absurd h (Nat.not_lt_zero _)

lemma pre_append {α : Type*} {l r : List α} {x : ℕ → α} :
    Pre (l ++ r) x ↔ Pre l x ∧ Pre r fun n => x (l.length+n) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_,fun i hi => ?_⟩
    · have := h i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (l.length+i) (by rw [List.length_append]; omega)
      rw [List.getElem_append_right (Nat.le_add_right _ _)] at this
      simpa only [Nat.add_sub_cancel_left] using this
  · rintro ⟨u,v⟩ i hi
    rcases Nat.lt_or_ge i l.length with g | g
    · rw [List.getElem_append_left g]; exact u i g
    · rw [List.getElem_append_right g]
      have := v (i-l.length) (by rw [List.length_append] at hi; omega)
      dsimp only at this
      rw [this,Nat.add_sub_of_le g]

lemma pre_replicate {α : Type*} {c : α} {x : ℕ → α} :
    Pre (List.replicate n c) x ↔ ∀ j < n, x j = c := by
  constructor
  · intro h j hj
    have := h j (by rwa [List.length_replicate])
    rw [List.getElem_replicate] at this
    exact this.symm
  · intro h j hj
    rw [List.length_replicate] at hj
    rw [List.getElem_replicate]; exact (h j hj).symm

lemma pre_cons {α : Type*} {c : α} {l : List α} {x : ℕ → α} :
    Pre (c::l) x ↔ x 0 = c ∧ Pre l fun n => x (n+1) := by
  constructor
  · intro h
    exact ⟨(h 0 (Nat.zero_lt_succ _)).symm,fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨u,v⟩ i hi
    cases i with
    | zero => exact u.symm
    | succ i => exact v i (Nat.lt_of_succ_lt_succ hi)

lemma ex_head {w : List ℕ} (pos : ∀ n ∈ w, 0 < n) {x : ℕ → ℕ} (h : Pre (ex b a w) x) :
    x 0 = a := by
  cases w with
  | nil => exact (pre_cons.mp h).1
  | cons n w => exact pre_replicate.mp (pre_append.mp h).1 0 (pos n List.mem_cons_self)

lemma IsD.tail {x y : ℕ → ℕ} (h : IsD x y) :
    IsD (fun n => x (y 0+n)) (fun n => y (n+1)) := fun n => by
  have e (n : ℕ) : y 0+Su (fun n => y (n+1)) n = Su y (n+1) := by
    unfold Su; rw [sum_range_succ',Nat.add_comm]
  obtain ⟨p,q,r⟩ := h (n+1)
  refine ⟨p,fun j hj => ?_,?_⟩
  · dsimp only; rw [← Nat.add_assoc,e]; exact q j hj
  · dsimp only; rw [e,e]; exact r

/-- A word stands at the beginning of x exactly when its run lengths stand at the beginning of the
derivative, and the first letter is right. -/
theorem pre_ex (hb : b ≠ 1) (w : List ℕ) (pos : ∀ n ∈ w, 0 < n) : ∀ {x y : ℕ → ℕ} {a : ℕ},
    IsD x y → (∀ n, Let b (x n)) → (Pre (ex b a w) x ↔ x 0 = a ∧ Pre w y) := by
  induction w with
  | nil =>
    intro x y a _ _
    exact pre_cons.trans (and_congr_right fun _ => iff_of_true (pre_nil _) (pre_nil _))
  | cons n w ih =>
    intro x y a h two
    have posw : ∀ n ∈ w, 0 < n := fun n hn => pos n (List.mem_cons_of_mem _ hn)
    have n0 := pos n List.mem_cons_self
    have s1 : Su y 1 = y 0 := by unfold Su; exact sum_range_one _
    obtain ⟨y0,run,ne⟩ := h 0
    rw [Nat.zero_add,s1] at ne
    change ∀ j < y 0, x (0+j) = x 0 at run
    change x (y 0) ≠ x 0 at ne
    have tl := ih posw (a := bar b a) h.tail fun n => two _
    unfold ex
    rw [pre_append,pre_replicate,List.length_replicate,pre_cons]
    constructor
    · rintro ⟨u,v⟩
      have x0 := u 0 n0
      have xn : x n = bar b a := ex_head posw v
      have la : Let b a := x0 ▸ two 0
      have e : y 0 = n := by
        rcases lt_trichotomy (y 0) n with g | g | g
        · exact absurd ((u _ g).trans x0.symm) ne
        · exact g
        · have := run n g
          rw [Nat.zero_add,xn,x0] at this
          exact absurd this (bar_ne hb la)
      rw [← e] at v
      exact ⟨x0,e,(tl.mp v).2⟩
    · rintro ⟨x0,e,v⟩
      have la : Let b a := x0 ▸ two 0
      refine ⟨fun j hj => ?_,?_⟩
      · have := run j (by omega)
        rwa [Nat.zero_add,x0] at this
      · rw [← e]
        refine tl.mpr ⟨eq_bar la (two _) ?_,v⟩
        rw [← x0]; exact ne

/-! Two-sided sequences. -/

/-- y is a derivative of the two-sided sequence z, the run number i starting at c(i). -/
structure ZD (z y : ℤ → ℕ) (c : ℤ → ℤ) : Prop where
  pos : ∀ i, 0 < y i
  suc : ∀ i, c (i+1) = c i+y i
  run : ∀ i, ∀ j < y i, z (c i+j) = z (c i)
  ne : ∀ i, z (c (i+1)) ≠ z (c i)

/-- The sequence right of a place, and the one left of it, read from right to left. -/
def rt (z : ℤ → ℕ) (p : ℤ) (n : ℕ) : ℕ := z (p+n)
def lf (z : ℤ → ℕ) (p : ℤ) (n : ℕ) : ℕ := z (p-1-n)

variable {z y : ℤ → ℕ} {c : ℤ → ℤ}

lemma ZD.sum_rt (h : ZD z y c) (i : ℤ) (n : ℕ) : c i+Su (rt y i) n = c (i+n) := by
  induction n with
  | zero => simp [Su]
  | succ n ih =>
    rw [Su_succ,Nat.cast_add,← add_assoc,ih,Nat.cast_succ,← add_assoc,h.suc]; rfl

lemma ZD.sum_lf (h : ZD z y c) (i : ℤ) (n : ℕ) : c i-Su (lf y i) n = c (i-n) := by
  induction n with
  | zero => simp [Su]
  | succ n ih =>
    have s := h.suc (i-(n+1))
    rw [show i-((n:ℤ)+1)+1 = i-n by ring,← ih] at s
    rw [Su_succ,Nat.cast_add,Nat.cast_succ]
    unfold lf at s ⊢
    rw [show i-1-(n:ℤ) = i-(n+1) by ring]
    linarith

lemma ZD.right (h : ZD z y c) (i : ℤ) : IsD (rt z (c i)) (rt y i) := fun n => by
  unfold rt
  refine ⟨h.pos _,fun j hj => ?_,?_⟩
  · have e := h.sum_rt i n
    unfold rt at e
    rw [Nat.cast_add,← add_assoc,e]
    exact h.run _ j hj
  · have e := h.sum_rt i n
    have e' := h.sum_rt i (n+1)
    unfold rt at e e'
    rw [e,e',Nat.cast_succ,← add_assoc]
    exact h.ne _

lemma ZD.last (h : ZD z y c) (i : ℤ) (hj : n < y (i-1)) : z (c i-1-n) = z (c (i-1)) := by
  have s := h.suc (i-1)
  rw [sub_add_cancel] at s
  have r := h.run (i-1) (y (i-1)-1-n) (by omega)
  rw [show c i-1-(n:ℤ) = c (i-1)+((y (i-1)-1-n : ℕ):ℤ) by omega]
  exact r

lemma ZD.left (h : ZD z y c) (i : ℤ) : IsD (lf z (c i)) (lf y i) := fun n => by
  have g (n : ℕ) (j : ℕ) (hj : j < lf y i n) :
      lf z (c i) (Su (lf y i) n+j) = z (c (i-n-1)) := by
    have e := h.sum_lf i n
    unfold lf at hj ⊢
    rw [show i-1-(n:ℤ) = i-n-1 by ring] at hj
    have := h.last (i-n) hj
    rw [← this]
    congr 1
    unfold lf at e
    push_cast
    linarith
  have p (n : ℕ) : 0 < lf y i n := h.pos _
  have g0 (n : ℕ) := g n 0 (p n)
  simp only [Nat.add_zero] at g0
  refine ⟨p n,fun j hj => by rw [g n j hj,g0],?_⟩
  rw [g0,g0]
  have := h.ne (i-n-1-1)
  rw [sub_add_cancel] at this
  rw [Nat.cast_succ,show i-((n:ℤ)+1)-1 = i-n-1-1 by ring]
  exact this.symm

lemma ZD.lt_c (h : ZD z y c) (i : ℤ) : c i < c (i+1) := by have := h.pos i; rw [h.suc]; omega

lemma ZD.mono (h : ZD z y c) : StrictMono c := strictMono_int_of_lt_succ h.lt_c

/-- Every place lies in a run. -/
lemma ZD.cover (h : ZD z y c) (p : ℤ) : ∃ i, ∃ j < y i, p = c i+j := by
  have up (n : ℕ) : c 0+n ≤ c n := by
    induction n with
    | zero => simp
    | succ n ih => have := h.lt_c n; push_cast; linarith
  have dn (n : ℕ) : c (-n) ≤ c 0-n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h.lt_c (-((n+1 : ℕ):ℤ))
      rw [show -((n+1 : ℕ):ℤ)+1 = -n by push_cast; ring] at this
      push_cast at this ⊢; linarith
  obtain ⟨i,hi,top⟩ := Int.exists_greatest_of_bdd (P := fun i => c i ≤ p)
    ⟨(p-c 0).toNat+1,fun i hi => by
      by_contra! w
      have a := h.mono w
      have b := up ((p-c 0).toNat+1)
      push_cast at b
      omega⟩
    ⟨-((c 0-p).toNat : ℕ),by have := dn (c 0-p).toNat; omega⟩
  have a : p < c (i+1) := by
    by_contra! w
    have := top _ w
    omega
  rw [h.suc] at a
  exact ⟨i,(p-c i).toNat,by omega,by omega⟩

/-- A place between two different letters is a place between two runs. -/
lemma ZD.boundary (h : ZD z y c) (ne : z (p-1) ≠ z p) : ∃ i, c i = p := by
  obtain ⟨i,j,hj,e⟩ := h.cover p
  rcases Nat.eq_zero_or_pos j with w | w
  · exact ⟨i,by rw [e,w]; simp⟩
  · refine absurd ?_ ne
    have a := h.run i j hj
    have b := h.run i (j-1) (by omega)
    rw [show c i+((j-1 : ℕ):ℤ) = p-1 by omega] at b
    rw [← e] at a
    rw [a,b]

lemma ZD.jump (h : ZD z y c) (i : ℤ) : z (c i-1) ≠ z (c i) := by
  have a := h.last i (n := 0) (h.pos _)
  have b := h.ne (i-1)
  rw [sub_add_cancel] at b
  rw [show c i-1 = c i-1-((0:ℕ):ℤ) by simp,a]
  exact b.symm

/-- A system of rows: every row is the derivative of the one before. -/
structure Rows (b : ℕ) (r : ℕ → ℤ → ℕ) (c : ℕ → ℤ → ℤ) : Prop where
  two : ∀ i n, Let b (r i n)
  der : ∀ i, ZD (r i) (r (i+1)) (c i)

lemma Rows.tail {r : ℕ → ℤ → ℕ} {c : ℕ → ℤ → ℤ} (h : Rows b r c) :
    Rows b (fun i => r (i+1)) (fun i => c (i+1)) := ⟨fun _ => h.two _,fun _ => h.der _⟩

/-- The space X of the two-sided smooth sequences over {1,b}. -/
def XX (b : ℕ) : Set (ℤ → ℕ) := {z | ∃ r c, Rows b r c ∧ r 0 = z}

/-- The place p of the lowest row is a cut whose phase, read from the lowest row upwards,
is the list. -/
def Cut : (ℕ → ℤ → ℕ) → (ℕ → ℤ → ℤ) → List ℕ → ℤ → Prop
  | _, _, [], _ => True
  | r, c, d::q, p => r 0 p = d ∧ ∃ i, c 0 i = p ∧ Cut (fun i => r (i+1)) (fun i => c (i+1)) q i

/-- Lemma 2(a), for every phase. -/
theorem cut_iff (b1 : 1 < b) (l : List ℕ) (hl : ∀ d ∈ l, Let b d) :
    ∀ {r : ℕ → ℤ → ℕ} {c : ℕ → ℤ → ℤ} {p : ℤ}, Rows b r c →
    (Cut r c l p ↔ Pre (Wd b (l.map (bar b))) (lf (r 0) p) ∧ Pre (Wd b l) (rt (r 0) p)) := by
  have hb : b ≠ 1 := by omega
  induction l with
  | nil => intro r c p _; exact iff_of_true trivial ⟨pre_nil _,pre_nil _⟩
  | cons d l ih =>
    intro r c p h
    have hd := hl d List.mem_cons_self
    have hl' : ∀ d ∈ l, Let b d := fun d g => hl d (List.mem_cons_of_mem _ g)
    have po : ∀ n ∈ Wd b l, 0 < n := fun n hn => (Wd_let l hl' n hn).pos (by omega)
    have po' : ∀ n ∈ Wd b (l.map (bar b)), 0 < n := fun n hn =>
      (Wd_let _ (fun d g => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp g; exact let_bar e) n hn).pos
        (by omega)
    have D := h.der 0
    have R i := pre_ex hb (Wd b l) po (a := d) (D.right i) fun n => h.two 0 _
    have L i := pre_ex hb (Wd b (l.map (bar b))) po' (a := bar b d) (D.left i) fun n => h.two 0 _
    have z0 : rt (r 0) p 0 = r 0 p := by unfold rt; simp
    have z1 : lf (r 0) p 0 = r 0 (p-1) := by unfold lf; simp
    rw [List.map_cons]
    show (r 0 p = d ∧ ∃ i, c 0 i = p ∧ Cut _ _ l i) ↔ Pre (ex b _ _) _ ∧ Pre (ex b _ _) _
    constructor
    · rintro ⟨e,i,rfl,g⟩
      obtain ⟨u,v⟩ := (ih hl' h.tail).mp g
      refine ⟨(L i).mpr ⟨z1.trans ?_,u⟩,(R i).mpr ⟨z0.trans e,v⟩⟩
      exact eq_bar hd (h.two 0 _) (by rw [← e]; exact D.jump i)
    · rintro ⟨u,v⟩
      have e := ex_head po v
      have f := ex_head po' u
      rw [z0] at e
      rw [z1] at f
      obtain ⟨i,rfl⟩ := D.boundary (p := p) (by rw [e,f]; exact bar_ne hb hd)
      exact ⟨e,i,rfl,(ih hl' h.tail).mpr ⟨((L i).mp u).2,((R i).mp v).2⟩⟩

/-- A word stands in z from the place p on. -/
def Occ (w : List ℕ) (z : ℤ → ℕ) (p : ℤ) : Prop := ∀ i (h : i < w.length), w[i] = z (p+i)

lemma occ_append {v w : List ℕ} : Occ (v ++ w) z p ↔ Occ v z p ∧ Occ w z (p+v.length) := by
  have := pre_append (l := v) (r := w) (x := rt z p)
  have e : (fun n => rt z p (v.length+n)) = rt z (p+v.length) := by
    funext n; unfold rt; push_cast; rw [add_assoc]
  rw [e] at this
  exact this

lemma occ_reverse {w : List ℕ} : Occ w.reverse z (p-w.length) ↔ Pre w (lf z p) := by
  unfold Occ Pre lf
  constructor
  · intro h i hi
    have := h (w.length-1-i) (by rw [List.length_reverse]; omega)
    rw [List.getElem_reverse] at this
    rw [show p-1-(i:ℤ) = p-w.length+((w.length-1-i : ℕ):ℤ) by omega,← this]
    congr 1
    omega
  · intro h i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse,h _ (by omega)]
    congr 1
    omega

lemma occ_around {v w : List ℕ} : Occ (v.reverse ++ w) z (p-v.length) ↔
    Pre v (lf z p) ∧ Pre w (rt z p) := by
  rw [occ_append,occ_reverse,List.length_reverse,sub_add_cancel]; rfl

lemma map_bar_one (D : ℕ) : (List.replicate D 1).map (bar b) = List.replicate D b := by
  rw [List.map_replicate]; rfl

lemma map_bar_b (hb : b ≠ 1) (D : ℕ) :
    (List.replicate D b).map (bar b) = List.replicate D 1 := by
  rw [List.map_replicate]; unfold bar; rw [ite_eq_right hb]

/-- Lemma 2(a). The mirror image of B_D is rev(R_D)L_D. -/
theorem lemma_two (b1 : 1 < b) {r : ℕ → ℤ → ℕ} {c : ℕ → ℤ → ℤ} (h : Rows b r c) (D : ℕ) (p : ℤ) :
    (Cut r c (List.replicate D b) p ↔ Occ (BB b D) (r 0) (p-(LL b D).length)) ∧
    (Cut r c (List.replicate D 1) p ↔ Occ (BB b D).reverse (r 0) (p-(RR b D).length)) := by
  constructor
  · rw [cut_iff b1 _ (fun d hd => Or.inr (List.eq_of_mem_replicate hd)) h,map_bar_b (by omega)]
    exact occ_around.symm
  · rw [cut_iff b1 _ (fun d hd => Or.inl (List.eq_of_mem_replicate hd)) h,map_bar_one]
    unfold BB
    rw [List.reverse_append,List.reverse_reverse]
    exact occ_around.symm

#print axioms cut_iff
#print axioms lemma_two
end Kol.MA
