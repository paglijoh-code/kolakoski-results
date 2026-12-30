import SrExact

/-! short-returns, Section 8: formal towers.

The signs are booleans (`true` = +1). The history of level m ≥ 1 is the list η₁,…,η_{m-1}; the
length `L m` reads it, and `E m` reads the history without its last sign, as (F2) says. -/
namespace Kol.Sr
open Finset Kol.Od

/-- The lengths up to the level before the history u ends are even: level `u.length+1` is reached. -/
def Reach (L : ℕ → List Bool → ℕ) (u : List Bool) : Prop :=
  2 ∣ L 0 [] ∧ ∀ i < u.length, 2 ∣ L (i+1) (u.take i)

/-- A formal tower with constant β. (F2) is in the types of L and E. After the first odd length
nothing is asked. -/
structure Formal (β : ℝ) (L E : ℕ → List Bool → ℕ) : Prop where
  start : 0 < L 0 []
  pos : ∀ u, Reach L u → 0 < L (u.length+1) u
  F1 : ∀ u c, Reach L u → 2 ∣ L (u.length+1) u →
    2*(L (u.length+2) (u++[c]) : ℤ) = 3*L (u.length+1) u+sg c*E (u.length+1) u.dropLast
  F3 : ∀ u, Reach L u → 2 ∣ L (u.length+1) u →
    (E (u.length+1) u.dropLast : ℝ) ≤ β*L (u.length+1) u

variable {β : ℝ} {L E : ℕ → List Bool → ℕ}

lemma Reach.snoc {u : List Bool} (h : Reach L u) (e : 2 ∣ L (u.length+1) u) (c : Bool) :
    Reach L (u++[c]) := by
  refine ⟨h.1,fun i hi => ?_⟩
  rw [List.length_append,List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | rfl
  · rw [List.take_append_of_le_length q.le]; exact h.2 i q
  · rw [List.take_left]; exact e

lemma Reach.of_snoc {u : List Bool} {c : Bool} (h : Reach L (u++[c])) :
    Reach L u ∧ 2 ∣ L (u.length+1) u := by
  constructor
  · refine ⟨h.1,fun i hi => ?_⟩
    have := h.2 i (by simp; omega)
    rwa [List.take_append_of_le_length hi.le] at this
  · have := h.2 u.length (by simp)
    rwa [List.take_left] at this

/-- Lemma 8 for formal towers, first part: the two values of the next length have equal parity. -/
theorem formal_parity (F : Formal β L E) {u : List Bool} (h : Reach L u)
    (e : 2 ∣ L (u.length+1) u) (c : Bool) :
    L (u.length+2) (u++[c])+L (u.length+2) (u++[!c]) = 3*L (u.length+1) u ∧
    (2 ∣ L (u.length+2) (u++[c]) ↔ 2 ∣ L (u.length+2) (u++[!c])) := by
  have a := F.F1 u c h e
  have b := F.F1 u (!c) h e
  rw [sg_flip] at b
  have s : L (u.length+2) (u++[c])+L (u.length+2) (u++[!c]) = 3*L (u.length+1) u := by
    zify; linarith
  exact ⟨s,by omega⟩

/-- Lemma 8 for formal towers, second part: reverse two signs together. -/
theorem formal_eight (F : Formal β L E) {u : List Bool} (h : Reach L u)
    (e : 2 ∣ L (u.length+1) u) (c c' : Bool) (e1 : 2 ∣ L (u.length+2) (u++[c])) :
    2*(L (u.length+3) (u++[c]++[c'])+L (u.length+3) (u++[!c]++[!c'])) =
      9*L (u.length+1) u := by
  have p := formal_parity F h e c
  have a := F.F1 (u++[c]) c' (h.snoc e c) (by simpa using e1)
  have b := F.F1 (u++[!c]) (!c') (h.snoc e (!c)) (by simpa using p.2.1 e1)
  simp only [List.length_append,List.length_singleton,List.dropLast_concat] at a b
  rw [sg_flip] at b
  have q := p.1
  zify at q ⊢
  linear_combination a+b+3*q

section three
open Classical in
/-- The length at the level of the history u; it is 1 once the tower has stopped. -/
noncomputable def fl (L : ℕ → List Bool → ℕ) (u : List Bool) : ℕ :=
  if Reach L u then L (u.length+1) u else 1

/-- The next sign is put at the end of the history. -/
def add (c : Bool) (u : List Bool) : List Bool := u++[c]

lemma run_add (u s : List Bool) : run add u s = u++s := by
  induction s generalizing u with
  | nil => simp
  | cons c s ih => rw [run_cons,ih]; simp [add]

lemma fl_even {u : List Bool} (h : 2 ∣ fl L u) : Reach L u ∧ 2 ∣ L (u.length+1) u := by
  unfold fl at h
  split_ifs at h with r
  · exact ⟨r,h⟩
  · omega

lemma fl_eq {u : List Bool} (h : Reach L u) : fl L u = L (u.length+1) u := ite_eq_left h

/-- (7.2) for formal towers. -/
lemma formal_drop (F : Formal β L E) : Drop add (fl L) := by
  intro u hu
  obtain ⟨r,e⟩ := fl_even hu
  refine ⟨true,fun c c' i hi => ?_⟩
  by_contra q
  push Not at q
  obtain ⟨⟨q1,q2⟩,q3,q4⟩ := q
  simp only [add,Bool.xor_true] at q1 q2 q3 q4
  have e1 := (fl_even q1).2
  have e3 := (fl_even q3).2
  rw [fl_eq ((r.snoc e c).snoc e1 c')] at q2
  rw [fl_eq ((r.snoc e (!c)).snoc e3 (!c'))] at q4
  simp only [List.length_append,List.length_singleton] at e1 q2 q4
  have k := formal_eight F r e c c' e1
  rw [fl_eq r] at hi
  refine hi ((Nat.Coprime.pow_left (i+2) (by decide : Nat.Coprime 2 9)).dvd_of_dvd_mul_left ?_)
  rw [← k,pow_succ' 2 (i+1)]
  exact mul_dvd_mul_left 2 (dvd_add q2 q4)

/-- The length of level m for the signs s. -/
def Lv (L : ℕ → List Bool → ℕ) (s : List Bool) (m : ℕ) : ℕ := L m (s.take (m-1))

/-- **Theorem 3 for formal towers.** -/
theorem formal_three (F : Formal β L E) {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (r : ℝ) :
    pr n (fun s => (∀ m < n, 2 ∣ Lv L s m) ∧
      r*n ≤ ((range n).filter fun m => ¬2^(a+1) ∣ Lv L s m).card) ≤
      (1-(1/2)^a : ℝ)^(r*n/(2*a)-2) := by
  obtain ⟨N,rfl⟩ : ∃ N, n = N+1 := ⟨n-1,by omega⟩
  refine le_trans ?_ (trials_real (formal_drop F) ha N ⌈r*(N+1 : ℕ)-1⌉₊ [] (Nat.le_ceil _))
  rw [Q,← pr_take N]
  refine pr_mono _ fun s hs ⟨h1,h2⟩ => ?_
  have key : ∀ i < N, fl L (run add [] ((s.take N).take i)) = Lv L s (i+1) := fun i hi => by
    have li : (s.take i).length = i := by rw [List.length_take]; omega
    rw [List.take_take,min_eq_left hi.le,run_add,List.nil_append,fl_eq,li]
    · rfl
    · refine ⟨h1 0 (by omega),fun j hj => ?_⟩
      rw [li] at hj
      rw [List.take_take,min_eq_left hj.le]
      exact h1 (j+1) (by omega)
  refine ⟨fun i hi => by rw [key i hi]; exact h1 _ (by omega),Nat.ceil_le.2 ?_⟩
  have c : ((range (N+1)).filter fun m => ¬2^(a+1) ∣ Lv L s m).card ≤
      low add (fl L) a N [] (s.take N)+1 := by
    unfold low
    rw [card_filter,card_filter,sum_range_succ']
    refine add_le_add (sum_le_sum fun i hi => ?_) (by split_ifs <;> simp)
    rw [key i (mem_range.1 hi)]
  have c' := (Nat.cast_le (α := ℝ)).2 c
  push_cast at c' h2 ⊢
  linarith
end three

/-! ### A tower over a word is a formal tower -/

/-- The letter s_m that belongs to the sign η_m, when the row above is w. -/
def lett (c : Bool) (w : List Bool) : Bool := if 0 ≤ da w then c else !c
/-- The letters that belong to a list of signs. -/
def letts : List Bool → List Bool → List Bool
  | _, [] => []
  | w, c :: h => lett c w :: letts (X val (lett c w) w) h

lemma lett_sg (c : Bool) (w : List Bool) : sg (lett c w)*da w = sg c*|da w| := by
  unfold lett
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h),sg_flip]; ring

lemma length_letts (w h : List Bool) : (letts w h).length = h.length := by
  induction h generalizing w with
  | nil => rfl
  | cons c h ih => rw [letts,List.length_cons,ih,List.length_cons]

lemma letts_take (w h : List Bool) (i : ℕ) : (letts w h).take i = letts w (h.take i) := by
  induction h generalizing w i with
  | nil => simp [letts]
  | cons c h ih => cases i with
    | zero => rfl
    | succ i => rw [letts,List.take_succ_cons,ih,List.take_succ_cons,letts]

/-- The signs are fair and independent if and only if the letters are. -/
lemma pr_letts (n : ℕ) (w : List Bool) (G : List Bool → Prop) :
    pr n (fun h => G (letts w h)) = pr n G := by
  induction n generalizing w G with
  | zero => classical rw [pr_zero,pr_zero]; rfl
  | succ n ih =>
    rw [pr_succ,pr_succ]
    simp only [letts]
    rw [ih _ fun s => G (lett false w :: s),ih _ fun s => G (lett true w :: s)]
    unfold lett
    split_ifs
    · rfl
    · simp only [Bool.not_false,Bool.not_true]; rw [add_comm]

/-- The row above level m, from the signs. -/
def Rw (V h : List Bool) : List Bool := run (X val) V (letts V h)

lemma Rw_snoc (V h : List Bool) (c : Bool) :
    Rw V (h++[c]) = X val (lett c (Rw V h)) (Rw V h) := by
  unfold Rw
  induction h generalizing V with
  | nil => rfl
  | cons b h ih => rw [List.cons_append,letts,run_cons,ih,letts,run_cons]

/-- The lengths of the tower over V, as functions of the signs. -/
def LW (V : List Bool) : ℕ → List Bool → ℕ
  | 0, _ => V.length
  | _+1, h => S val (Rw V h)
/-- The sizes of the imbalances, as functions of the signs up to two levels before. -/
def EW (V : List Bool) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | 1, _ => (da V).natAbs
  | _+2, h => (ga (Rw V h)).natAbs/2

lemma EW_eq {V u : List Bool} (h : Reach (LW V) u) :
    EW V (u.length+1) u.dropLast = (da (Rw V u)).natAbs := by
  rcases List.eq_nil_or_concat' u with rfl | ⟨u,c,rfl⟩
  · rfl
  · have e := h.of_snoc.2
    rw [List.dropLast_concat,List.length_append,List.length_singleton,Rw_snoc]
    change (ga (Rw V u)).natAbs/2 = _
    have g := two_da (lett c (Rw V u)) (Rw V u)
    rw [Nat.dvd_iff_mod_eq_zero.1 (show 2 ∣ S val (Rw V u) from e)] at g
    unfold sg at g
    split_ifs at g <;> push_cast at g <;> omega

lemma run_ne {V : List Bool} (hV : V ≠ []) (s : List Bool) : run (X val) V s ≠ [] := by
  induction s generalizing V with
  | nil => exact hV
  | cons c s ih => exact ih (X_ne val_pos' c hV)

/-- A tower over a word of even length is a formal tower, if its imbalances satisfy (F3). -/
theorem word_formal {V : List Bool} (hV : V ≠ [])
    (h3 : ∀ s, (∀ i ≤ s.length, 2 ∣ S val (run (X val) V (s.take i))) →
      (|da (run (X val) V s)| : ℝ) ≤ β*S val (run (X val) V s)) :
    Formal β (LW V) (EW V) where
  start := List.length_pos_iff.2 hV
  pos u _ := S_pos val_pos' (run_ne hV _)
  F1 u c h _ := by
    rw [EW_eq h]
    change 2*(S val (Rw V (u++[c])) : ℤ) = 3*S val (Rw V u)+_
    rw [Rw_snoc,two_S,lett_sg,Int.natCast_natAbs]
  F3 u h e := by
    rw [EW_eq h]
    change _ ≤ β*(S val (Rw V u) : ℝ)
    have := h3 (letts V u) fun i hi => by
      rw [length_letts] at hi
      rw [letts_take]
      rcases hi.lt_or_eq with q | rfl
      · have r := h.2 i q
        exact r
      · rw [List.take_length]; exact e
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact this

/-- The lengths of that formal tower are those of the word tower with the letters `letts V h`. -/
lemma LW_eq (V h : List Bool) {m : ℕ} (hm : m ≤ h.length) :
    Lv (LW V) h m = Ln val V (letts V h) m := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [Ln_succ V _ (by rw [length_letts]; omega)]
    unfold Wd
    rw [letts_take]; rfl

end Kol.Sr
