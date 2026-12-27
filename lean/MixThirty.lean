import MixMirror

/-! mixed-alphabets, §3 (v), b = 8: x has 316 words of length 30, and one of them has a mirror
image that does not stand in x. -/
namespace Kol.MA
open Finset

/-- The words of length m at the first n places of a list. -/
def wins {α : Type*} (m : ℕ) (l : List α) : ℕ → List (List α)
  | 0 => []
  | n+1 => match l with
    | [] => []
    | x::l => (x::l).take m :: wins m l n

lemma mem_wins {α : Type*} {m : ℕ} (l : List α) (n : ℕ) (hn : n ≤ l.length) (w : List α) :
    w ∈ wins m l n ↔ ∃ j < n, (l.drop j).take m = w := by
  induction n generalizing l with
  | zero =>
    refine ⟨fun h => ?_,fun ⟨j,hj,_⟩ => absurd hj (Nat.not_lt_zero j)⟩
    cases l <;> exact absurd h List.not_mem_nil
  | succ n ih =>
    cases l with
    | nil => exact absurd hn (Nat.not_succ_le_zero n)
    | cons x l =>
      unfold wins
      rw [List.mem_cons,ih l (Nat.le_of_succ_le_succ hn)]
      constructor
      · rintro (h | ⟨j,hj,h⟩)
        · exact ⟨0,n.succ_pos,h.symm⟩
        · exact ⟨j+1,Nat.succ_lt_succ hj,h⟩
      · rintro ⟨j,hj,h⟩
        cases j with
        | zero => exact Or.inl h.symm
        | succ j => exact Or.inr ⟨j,Nat.lt_of_succ_lt_succ hj,h⟩

def uniq {α : Type*} [DecidableEq α] : List α → List α → List α
  | acc, [] => acc
  | acc, x::l => if x ∈ acc then uniq acc l else uniq (x::acc) l

lemma uniq_spec {α : Type*} [DecidableEq α] (l : List α) (acc : List α) (h : acc.Nodup) :
    (uniq acc l).Nodup ∧ ∀ x, x ∈ uniq acc l ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => exact ⟨h,fun x => by unfold uniq; simp⟩
  | cons y l ih =>
    unfold uniq
    split
    · rename_i w
      refine ⟨(ih acc h).1,fun x => ?_⟩
      rw [(ih acc h).2,List.mem_cons]
      constructor
      · rintro (a | a)
        · exact Or.inl a
        · exact Or.inr (Or.inr a)
      · rintro (a | rfl | a)
        · exact Or.inl a
        · exact Or.inl w
        · exact Or.inr a
    · rename_i w
      have := ih (y::acc) (List.nodup_cons.mpr ⟨w,h⟩)
      refine ⟨this.1,fun x => ?_⟩
      rw [this.2,List.mem_cons,List.mem_cons]
      tauto

/-- The start of u for b = 8 that the count uses, and its words of 30 symbols. -/
def start : List Symb := f 1 3
def base : List (List Symb) := uniq [] (wins 30 start (start.length-30))

/-- The words of 30 symbols that start in the block of the first symbol of a word. -/
def kids (w : List Symb) : List (List Symb) :=
  if (tsW 1 (w.take 1)).length+30 ≤ (tsW 1 w).length then
    wins 30 (tsW 1 w) (tsW 1 (w.take 1)).length else []

/-- Four rounds from the start give all words of 30 symbols; then their letters. -/
def grow : ℕ → List (List Symb)
  | 0 => base
  | n+1 => uniq (grow n) ((grow n).flatMap kids)
def syms : List (List Symb) := grow 4
def lets : List (List ℕ) := uniq [] (syms.map fun w => w.map (pi 1))

/-- The list is closed. -/
def closedB : Bool := syms.all fun w =>
  (wins 30 (tsW 1 w) (tsW 1 (w.take 1)).length).all fun v => decide (v ∈ syms)

def short : List ℕ :=
  [1,1,8]++List.replicate 8 1++[8,1,8,1,8,1,8,1]++List.replicate 8 8++[1,8,1]

theorem native_facts : closedB = true ∧ 31 ≤ start.length ∧
    (syms.all fun w => w.length == 30 && decide (60 ≤ (tsW 1 w).length+30 ∧
      (tsW 1 (w.take 1)).length+30 ≤ (tsW 1 w).length)) = true ∧
    lets.length = 316 ∧ short ∈ lets ∧ short.reverse ∉ lets := by native_decide

/-- The word of length 30 at the place a. -/
def win {α : Type*} (s : ℕ → α) (a : ℕ) : List α := (List.range 30).map fun j => s (a+j)

lemma win_of {α : Type*} {l : List α} {s : ℕ → α} {c j : ℕ}
    (h : ∀ i < l.length, l[i]? = some (s (c+i))) (hj : j+30 ≤ l.length) :
    (l.drop j).take 30 = win s (c+j) := by
  apply List.ext_getElem?
  intro i
  unfold win
  rw [List.getElem?_take,List.getElem?_map]
  split
  · rename_i w
    rw [List.getElem?_drop,h _ (by omega),List.getElem?_range w,Option.map_some,add_assoc]
  · rename_i w
    rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl

lemma win_at {α : Type*} {s : ℕ → α} {a : ℕ} : ∀ j < (win s a).length,
    (win s a)[j]? = some (s (a+j)) := by
  intro j hj
  unfold win at hj ⊢
  rw [List.length_map,List.length_range] at hj
  rw [List.getElem?_map,List.getElem?_range hj]; rfl

lemma base_mem {w : List Symb} : w ∈ base ↔ ∃ j < start.length-30, w = win (u 1) j := by
  unfold base
  rw [(uniq_spec _ [] List.nodup_nil).2,mem_wins _ _ (Nat.sub_le _ _)]
  have p := (pre_u (le_refl 1) 3).at
  have q (j : ℕ) (hj : j < start.length-30) : (start.drop j).take 30 = win (u 1) j := by
    have := win_of (l := start) (s := u 1) (c := 0) (j := j)
      (fun i hi => by rw [Nat.zero_add]; exact p i hi) (by omega)
    rwa [Nat.zero_add] at this
  constructor
  · rintro (h | ⟨j,hj,h⟩)
    · exact absurd h List.not_mem_nil
    · exact ⟨j,hj,by rw [← h,q j hj]⟩
  · rintro ⟨j,hj,h⟩
    exact Or.inr ⟨j,hj,by rw [h,q j hj]⟩

lemma grow_nodup : ∀ n, (grow n).Nodup
  | 0 => (uniq_spec _ [] List.nodup_nil).1
  | n+1 => (uniq_spec _ _ (grow_nodup n)).1

lemma grow_base : ∀ n, ∀ w ∈ base, w ∈ grow n
  | 0, _, h => h
  | n+1, w, h => ((uniq_spec _ _ (grow_nodup n)).2 w).mpr (Or.inl (grow_base n w h))

/-- u is the fixed point of τσ, with the places of the blocks. -/
lemma blocks : ∃ c, Perron.Par (Mx 1*Mx 1) (u 1) (u 1) (fun t => tsW 1 [t]) c := by
  obtain ⟨W,c,P,h⟩ : ∃ W c, Perron.Par (Mx 1*Mx 1) (u 1) (u 1) W c ∧ W = fun t => tsW 1 [t] := by
    have A := par_u (le_refl 1)
    have B := par_v (le_refl 1)
    refine ⟨_,_,A.comp B,?_⟩
    funext t
    simp [tsW,tauW,sigW]
  exact ⟨c,h ▸ P⟩

lemma block_win {c : ℕ → ℕ} (P : Perron.Par (Mx 1*Mx 1) (u 1) (u 1) (fun t => tsW 1 [t]) c)
    (i : ℕ) : ∀ j < (tsW 1 (win (u 1) i)).length,
      (tsW 1 (win (u 1) i))[j]? = some (u 1 (c i+j)) := by
  have F := (P.list _ _ (win_at (s := u 1) (a := i))).2
  have fl : (win (u 1) i).flatMap (fun t => tsW 1 [t]) = tsW 1 (win (u 1) i) := by
    simp [tsW,tauW,sigW,List.flatMap_assoc]
  rwa [fl] at F

/-- The words in the list stand in u. -/
lemma grow_occ : ∀ n, ∀ w ∈ grow n, ∃ i, w = win (u 1) i := by
  obtain ⟨c,P⟩ := blocks
  intro n
  induction n with
  | zero => intro w h; obtain ⟨j,-,h⟩ := base_mem.mp h; exact ⟨j,h⟩
  | succ n ih =>
    intro w h
    rcases ((uniq_spec _ _ (grow_nodup n)).2 w).mp h with h | h
    · exact ih w h
    · obtain ⟨v,hv,k⟩ := List.mem_flatMap.mp h
      obtain ⟨i,rfl⟩ := ih v hv
      unfold kids at k
      split at k
      · rename_i g
        obtain ⟨j,hj,rfl⟩ := (mem_wins _ _ (by omega) _).mp k
        exact ⟨c i+j,win_of (block_win P i) (by omega)⟩
      · exact absurd k List.not_mem_nil

/-- Every word of 30 symbols of u is in the list. -/
theorem all_syms (a : ℕ) : win (u 1) a ∈ syms := by
  obtain ⟨hc,h31,hl,-⟩ := native_facts
  obtain ⟨c,P⟩ := blocks
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  have step (i : ℕ) : c i < c (i+1) := by
    rw [P.suc]
    have := length_le_tsW (le_refl 1) [u 1 i]
    rw [List.length_singleton] at this
    omega
  have ge (i : ℕ) : i ≤ c i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i im => have := step i; omega
  obtain ⟨i,h1,h2⟩ : ∃ i, c i ≤ a ∧ a < c (i+1) := by
    have ex : ∃ i, a < c (i+1) := ⟨a,(Nat.lt_succ_self a).trans_le (ge _)⟩
    classical
    refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with w | w
    · rw [w,P.zero]; exact Nat.zero_le _
    · have := Nat.find_min ex (m := Nat.find ex-1) (by omega)
      rw [show Nat.find ex-1+1 = Nat.find ex by omega] at this
      omega
  have hi : win (u 1) i ∈ syms := by
    rcases Nat.lt_or_ge i a with w | w
    · exact ih i w
    · refine grow_base 4 _ (base_mem.mpr ⟨i,?_,rfl⟩)
      have := ge i
      rcases Nat.eq_zero_or_pos i with w' | w'
      · omega
      · exfalso
        have : 1+i ≤ c i := by
          have g (n : ℕ) : 1+(n+1) ≤ c (n+1) := by
            induction n with
            | zero =>
              rw [P.suc,P.zero,u_zero (le_refl 1)]
              have : 2 ≤ (tsW 1 [Symb.A]).length := by decide
              omega
            | succ n im => have := step (n+1); omega
          have := g (i-1)
          rwa [show i-1+1 = i by omega] at this
        omega
  have F := block_win P i
  have L := List.all_eq_true.mp hl _ hi
  have C := List.all_eq_true.mp hc _ hi
  rw [Bool.and_eq_true,decide_eq_true_iff] at L
  have t1 : (win (u 1) i).take 1 = [u 1 i] := rfl
  rw [t1] at L C
  have s := P.suc i
  have j1 : a-c i < (tsW 1 [u 1 i]).length := by omega
  have := List.all_eq_true.mp C (win (u 1) a) ((mem_wins _ _ (by omega) _).mpr
    ⟨a-c i,j1,(win_of F (by omega)).trans (by rw [Nat.add_sub_cancel' h1])⟩)
  exact of_decide_eq_true this

lemma win_pi (a : ℕ) : (win (u 1) a).map (pi 1) = win (xs 1) a := by
  unfold win; rw [List.map_map]; rfl

lemma lets_mem {w : List ℕ} : w ∈ lets ↔ ∃ a, w = win (xs 1) a := by
  unfold lets
  rw [(uniq_spec _ [] List.nodup_nil).2,List.mem_map]
  constructor
  · rintro (h | ⟨v,hv,h⟩)
    · exact absurd h List.not_mem_nil
    · obtain ⟨j,rfl⟩ := grow_occ 4 _ hv
      exact ⟨j,by rw [← h,win_pi]⟩
  · rintro ⟨a,h⟩
    exact Or.inr ⟨_,all_syms a,by rw [h,win_pi]⟩

/-- For b = 8, x has 316 words of length 30. -/
theorem count_thirty : {w : List ℕ | ∃ a, w = win (xs 1) a}.ncard = 316 := by
  have e : {w : List ℕ | ∃ a, w = win (xs 1) a} = (lets.toFinset : Set (List ℕ)) := by
    ext w; rw [Set.mem_ofPred_eq,← lets_mem]; simp
  have nd : lets.Nodup := (uniq_spec _ [] List.nodup_nil).1
  rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]
  exact native_facts.2.2.2.1

/-- The shorter example for b = 8. -/
theorem short_mirror : (∃ a, short = win (xs 1) a) ∧ ¬ ∃ a, short.reverse = win (xs 1) a :=
  ⟨lets_mem.mp native_facts.2.2.2.2.1,fun h => native_facts.2.2.2.2.2 (lets_mem.mpr h)⟩

lemma pre_map {W : List Symb} {s : ℕ → Symb} (h : Pre W s) {l : List ℕ}
    (hl : l <+: W.map (pi 1)) : Pre l fun n => pi 1 (s n) := by
  intro i hi
  have w : i < W.length := by
    have := hl.length_le
    rw [List.length_map] at this
    omega
  rw [hl.getElem hi,List.getElem_map,h i w]

/-- The first letters of x and of its derivative for b = 8, as printed in §1. -/
theorem first_letters :
    Pre ([8,1,8,1,8,1,8,1]++List.replicate 8 8++[1,8,1,8,1,8,1,8]++List.replicate 8 1++[8,1])
      (xs 1) ∧
    Pre ((List.replicate 4 (List.replicate 8 1++[8])).flatten++List.replicate 8 1++
      List.replicate 8 8) (ys 1) :=
  ⟨pre_map (pre_u (le_refl 1) 2) (by decide +kernel),
    pre_map (pre_v (le_refl 1) 2) (by decide +kernel)⟩

#print axioms first_letters
#print axioms count_thirty
#print axioms short_mirror
end Kol.MA
