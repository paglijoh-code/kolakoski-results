import KolakoskiCore.OMRank
import RankDefs

/-! Correctness of the rank program of split-rank-drop: one level. -/
namespace Kol.RD
open List Kol.OM

/-- Length of the longest common prefix. -/
def cp : List Bool → List Bool → ℕ
  | a::u, b::v => if a == b then cp u v+1 else 0
  | _, _ => 0

lemma cp_nil (v : List Bool) : cp [] v = 0 := by cases v <;> rfl

lemma le_cp : ∀ (u v : List Bool) (d : ℕ),
    d ≤ cp u v ↔ d ≤ u.length ∧ d ≤ v.length ∧ u.take d = v.take d
  | _, _, 0 => by simp
  | [], v, d+1 => by rw [cp_nil]; simp
  | a::u, [], d+1 => by simp [cp]
  | a::u, b::v, d+1 => by
    have h := le_cp u v d
    by_cases e : a = b
    · subst e; simp [cp,h]
    · simp [cp,e]

lemma slice_eq (V : List Bool) (p t : ℕ) : slice V p t = (V.drop p).take (t-p) := by
  unfold slice; rw [drop_take]

lemma occ_iff {U V : List Bool} {p : ℕ} (h : U ≠ []) :
    Occ U V p ↔ (V.drop p).take U.length = U := by
  constructor
  · rintro ⟨A,B,rfl,rfl⟩
    rw [append_assoc,drop_left,take_left]
  · intro e
    refine ⟨V.take p,(V.drop p).drop U.length,?_,?_⟩
    · conv_lhs => rw [← take_append_drop p V,← take_append_drop U.length (V.drop p),e]
      rw [append_assoc]
    · have l := congrArg length e
      have := length_pos_iff.2 h
      simp only [length_take,length_drop] at l ⊢
      omega

/-- A word placed in a slice is placed in the whole word. -/
lemma occ_slice {U V : List Bool} {p t i : ℕ} (h : U ≠ []) :
    Occ U (slice V p t) i ↔ Occ U V (p+i) ∧ p+i+U.length ≤ t := by
  have hl := length_pos_iff.2 h
  rw [occ_iff h,occ_iff h]
  unfold slice
  rw [drop_drop,drop_take,take_take]
  constructor
  · intro e
    have l := congrArg length e
    simp only [length_take,length_drop] at l
    have m : min U.length (t-(p+i)) = U.length := by omega
    rw [m] at e
    exact ⟨e,by omega⟩
  · rintro ⟨e,l⟩
    rw [show min U.length (t-(p+i)) = U.length by omega,e]

lemma slice_slice {V : List Bool} {p t i j : ℕ} (h : p+j ≤ t) :
    slice (slice V p t) i j = slice V (p+i) (p+j) := by
  rw [slice_eq,slice_eq,slice_eq,drop_take,take_take,drop_drop]
  congr 1; omega

/-- A common word of rank at least s starts at the two sites i < j. -/
def Pair (s : ℕ) (V : List Bool) (z : ℕ × ℕ) : Prop :=
  z.1 < z.2 ∧ ∃ U, InB s U ∧ Occ U V z.1 ∧ Occ U V z.2

/-- e is the first exclusive end giving rank at least s from p. -/
def First (s : ℕ) (V : List Bool) (p e : ℕ) : Prop :=
  ∀ t ≤ V.length, p ≤ t → (InB s (slice V p t) ↔ e ≤ t)

/-- The test of the program: the common prefix is long enough. -/
def Ev (V : List Bool) (F : ℕ → ℕ) (z : ℕ × ℕ) : Prop :=
  z.1 < z.2 ∧ z.2 < V.length ∧ F z.1-z.1 ≤ cp (V.drop z.2) (V.drop z.1)

lemma InB.ne {s : ℕ} {U : List Bool} (h : InB s U) : U ≠ [] :=
  length_pos_iff.1 (by have := h.length; omega)

variable {s : ℕ} {V : List Bool} {F : ℕ → ℕ}

lemma First.lt {p e : ℕ} (h : First s V p e) (l : p ≤ V.length) : p < e := by
  by_contra! c
  have := ((h p l le_rfl).2 c).length
  rw [slice_eq] at this
  simp at this

/-- The pair with a common word inside [p,t), and the test of the program. -/
lemma pair_iff (hF : ∀ p < V.length, First s V p (F p)) {i j t : ℕ} (ht : t ≤ V.length)
    (ij : i < j) :
    (∃ U, InB s U ∧ Occ U V i ∧ Occ U V j ∧ j+U.length ≤ t) ↔
      Ev V F (i,j) ∧ j+(F i-i) ≤ t := by
  constructor
  · rintro ⟨U,hU,a,b,l⟩
    have n := InB.ne hU
    have p := length_pos_iff.2 n
    have a' := (occ_iff n).1 a
    have b' := (occ_iff n).1 b
    have f : F i ≤ i+U.length := by
      refine (hF i (by omega) (i+U.length) (by omega) (by omega)).1 ?_
      rw [slice_eq,Nat.add_sub_cancel_left,a']; exact hU
    refine ⟨⟨ij,by change j < _; omega,?_⟩,by omega⟩
    change F i-i ≤ _
    refine le_trans (by omega : F i-i ≤ U.length) ((le_cp _ _ _).2 ⟨?_,?_,b'.trans a'.symm⟩) <;>
      · rw [length_drop]; omega
  · rintro ⟨⟨-,jn,c⟩,l⟩
    change j < _ at jn
    change F i-i ≤ _ at c
    have lt := (hF i (by omega)).lt (by omega)
    obtain ⟨c1,c2,c3⟩ := (le_cp _ _ _).1 c
    rw [length_drop] at c1 c2
    have hU := (hF i (by omega) (F i) (by omega) lt.le).2 le_rfl
    have n := InB.ne hU
    have e : (slice V i (F i)).length = F i-i := by
      rw [slice_eq,length_take,length_drop]; omega
    refine ⟨_,hU,(occ_iff n).2 ?_,(occ_iff n).2 ?_,by omega⟩
    · rw [e,slice_eq]
    · rw [e,slice_eq,c3]

lemma ev_iff (hF : ∀ p < V.length, First s V p (F p)) (z : ℕ × ℕ) :
    Ev V F z ↔ Pair s V z := by
  obtain ⟨i,j⟩ := z
  constructor
  · intro h
    have c := (le_cp _ _ _).1 h.2.2
    have l := h.2.1
    change j < _ at l
    have c1 : F i-i ≤ (V.drop j).length := c.1
    rw [length_drop] at c1
    obtain ⟨U,a,b,c,-⟩ := (pair_iff hF le_rfl h.1).2 ⟨h,by dsimp only; omega⟩
    exact ⟨h.1,U,a,b,c⟩
  · rintro ⟨h,U,a,b,c⟩
    exact ((pair_iff hF le_rfl h).1 ⟨U,a,b,c,c.le⟩).1

/-- Rank at least s+1 on [p,t): two tests with independent vectors. -/
lemma level (hF : ∀ p < V.length, First s V p (F p)) {p t : ℕ} (ht : t ≤ V.length) :
    InB (s+1) (slice V p t) ↔ ∃ z z' : ℕ × ℕ, (p ≤ z.1 ∧ Ev V F z ∧ z.2+(F z.1-z.1) ≤ t) ∧
      (p ≤ z'.1 ∧ Ev V F z' ∧ z'.2+(F z'.1-z'.1) ≤ t) ∧
      indep (dv (slice V z.1 z.2)) (dv (slice V z'.1 z'.2)) := by
  constructor
  · rintro ⟨U,i,j,U',i',j',ij,ij',u,u',a,b,a',b',d⟩
    rw [occ_slice (InB.ne u)] at a b
    rw [occ_slice (InB.ne u')] at a' b'
    rw [slice_slice (by omega),slice_slice (by omega)] at d
    exact ⟨(p+i,p+j),(p+i',p+j'),⟨by simp,(pair_iff hF ht (by omega)).1 ⟨U,u,a.1,b.1,b.2⟩⟩,
      ⟨by simp,(pair_iff hF ht (by omega)).1 ⟨U',u',a'.1,b'.1,b'.2⟩⟩,d⟩
  · rintro ⟨⟨i,j⟩,⟨i',j'⟩,⟨p1,e1,l1⟩,⟨p2,e2,l2⟩,d⟩
    have q1 : i < j := e1.1
    have q2 : i' < j' := e2.1
    change p ≤ i at p1
    change p ≤ i' at p2
    obtain ⟨U,u,a,b,l⟩ := (pair_iff hF ht q1).2 ⟨e1,l1⟩
    obtain ⟨U',u',a',b',l'⟩ := (pair_iff hF ht q2).2 ⟨e2,l2⟩
    refine ⟨U,i-p,j-p,U',i'-p,j'-p,by omega,by omega,u,u',?_,?_,?_,?_,?_⟩
    · rw [occ_slice (InB.ne u),Nat.add_sub_cancel' p1]; exact ⟨a,by omega⟩
    · rw [occ_slice (InB.ne u),Nat.add_sub_cancel' (by omega)]; exact ⟨b,l⟩
    · rw [occ_slice (InB.ne u'),Nat.add_sub_cancel' p2]; exact ⟨a',by omega⟩
    · rw [occ_slice (InB.ne u'),Nat.add_sub_cancel' (by omega)]; exact ⟨b',l'⟩
    · rw [slice_slice (by omega),slice_slice (by omega),Nat.add_sub_cancel' p1,
        Nat.add_sub_cancel' p2,Nat.add_sub_cancel' (by omega : p ≤ j),
        Nat.add_sub_cancel' (by omega : p ≤ j')]
      exact d

/-! ### The state -/

/-- One pair handled by the program. -/
def step (V : List Bool) (F : ℕ → ℕ) (s : St) (z : ℕ × ℕ) : St :=
  hit s (dv (slice V z.1 z.2)).1 (dv (slice V z.1 z.2)).2 (z.2+(F z.1-z.1))

def init (n : ℕ) : St := ⟨n+1,n+1,n+1,0,0,0,0⟩

/-- The first end and the count kept for a vector. -/
def St.end' (s : St) : Bool × Bool → ℕ
  | (true,false) => s.a
  | (false,true) => s.b
  | (true,true) => s.c
  | (false,false) => 0
def St.num (s : St) : Bool × Bool → ℕ
  | (false,false) => s.n0
  | (true,false) => s.n1
  | (false,true) => s.n2
  | (true,true) => s.n3

lemma hit_end (s : St) (w v : Bool × Bool) (q t : ℕ) (h : v ≠ (false,false)) :
    (hit s w.1 w.2 q).end' v ≤ t ↔ s.end' v ≤ t ∨ (w = v ∧ q ≤ t) := by
  obtain ⟨_|_,_|_⟩ := w <;> obtain ⟨_|_,_|_⟩ := v <;> simp_all [hit,St.end']

lemma hit_num (s : St) (w v : Bool × Bool) (q : ℕ) :
    (hit s w.1 w.2 q).num v = s.num v+if w = v then 1 else 0 := by
  obtain ⟨_|_,_|_⟩ := w <;> obtain ⟨_|_,_|_⟩ := v <;> simp [hit,St.num]

lemma fold_end (l : List (ℕ × ℕ)) (s : St) (v : Bool × Bool) (t : ℕ) (h : v ≠ (false,false)) :
    (l.foldl (step V F) s).end' v ≤ t ↔ s.end' v ≤ t ∨
      ∃ z ∈ l, dv (slice V z.1 z.2) = v ∧ z.2+(F z.1-z.1) ≤ t := by
  induction l generalizing s with
  | nil => simp
  | cons z l ih =>
    rw [foldl_cons,ih,step,hit_end _ _ _ _ _ h,or_assoc]
    simp only [mem_cons,exists_eq_or_imp]

lemma fold_num (l : List (ℕ × ℕ)) (s : St) (v : Bool × Bool) :
    (l.foldl (step V F) s).num v =
      s.num v+(l.filter fun z => dv (slice V z.1 z.2) = v).length := by
  induction l generalizing s with
  | nil => simp
  | cons z l ih =>
    rw [foldl_cons,ih,step,hit_num,filter_cons]
    by_cases e : dv (slice V z.1 z.2) = v
    · simp [e]; omega
    · simp [e]

/-- The middle end: two different nonzero vectors have been met. -/
lemma mid_le (s : St) (t : ℕ) : mid s ≤ t ↔ ∃ v v' : Bool × Bool, indep v v' ∧
    v ≠ (false,false) ∧ v' ≠ (false,false) ∧ s.end' v ≤ t ∧ s.end' v' ≤ t := by
  have h : mid s ≤ t ↔ (s.a ≤ t ∧ s.b ≤ t) ∨ (s.a ≤ t ∧ s.c ≤ t) ∨ (s.b ≤ t ∧ s.c ≤ t) := by
    unfold mid; omega
  rw [h]
  constructor
  · rintro (h|h|h)
    · exact ⟨(true,false),(false,true),rfl,by decide,by decide,h.1,h.2⟩
    · exact ⟨(true,false),(true,true),rfl,by decide,by decide,h.1,h.2⟩
    · exact ⟨(false,true),(true,true),rfl,by decide,by decide,h.1,h.2⟩
  · rintro ⟨⟨_|_,_|_⟩,⟨_|_,_|_⟩,i,-,-,a,b⟩ <;> simp_all [St.end',indep]

/-- The tests passed from the start p. -/
noncomputable def row (V : List Bool) (F : ℕ → ℕ) (p j k : ℕ) : List (ℕ × ℕ) :=
  ((range' j k).filter fun j => decide (F p-p ≤ cp (V.drop j) (V.drop p))).map (Prod.mk p)

/-- The tests passed from the starts p, …, p+m-1. -/
noncomputable def rows (V : List Bool) (F : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | p, m+1 => rows V F (p+1) m ++ row V F p (p+1) (V.length-(p+1))

lemma mem_row {p j k : ℕ} {z : ℕ × ℕ} : z ∈ row V F p j k ↔
    z.1 = p ∧ j ≤ z.2 ∧ z.2 < j+k ∧ F p-p ≤ cp (V.drop z.2) (V.drop p) := by
  obtain ⟨a,b⟩ := z
  simp only [row,mem_map,mem_filter,mem_range'_1,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨x,⟨⟨h1,h2⟩,h3⟩,rfl,rfl⟩; exact ⟨rfl,h1,h2,h3⟩
  · rintro ⟨rfl,h1,h2,h3⟩; exact ⟨b,⟨⟨h1,h2⟩,h3⟩,rfl,rfl⟩

lemma mem_rows {p m : ℕ} (h : p+m = V.length) {z : ℕ × ℕ} :
    z ∈ rows V F p m ↔ p ≤ z.1 ∧ Ev V F z := by
  induction m generalizing p with
  | zero =>
    simp only [rows,not_mem_nil,false_iff,not_and]
    intro a b; have := b.1; have := b.2.1; omega
  | succ m ih =>
    rw [rows,mem_append,ih (by omega),mem_row]
    unfold Ev
    constructor
    · rintro (⟨a,b⟩|⟨a,b,c,d⟩)
      · exact ⟨by omega,b⟩
      · subst a; exact ⟨le_rfl,by omega,by omega,d⟩
    · rintro ⟨a,b,c,d⟩
      by_cases e : z.1 = p
      · subst e; exact Or.inr ⟨rfl,by omega,by omega,d⟩
      · exact Or.inl ⟨by omega,b,c,d⟩

lemma nodup_rows (p m : ℕ) : (rows V F p m).Nodup := by
  induction m generalizing p with
  | zero => exact nodup_nil
  | succ m ih =>
    rw [rows,nodup_append]
    refine ⟨ih _,((nodup_range' (step := 1)).filter _).map fun _ _ h => (Prod.mk.inj h).2,?_⟩
    rintro z hz _ hw rfl
    have a := (mem_row.1 hw).1
    have : ∀ (m p : ℕ), z ∈ rows V F p m → p ≤ z.1 := by
      intro m
      induction m with
      | zero => intro p h; simp [rows] at h
      | succ m ih =>
        intro p h
        rw [rows,mem_append,mem_row] at h
        rcases h with h|h
        · have := ih _ h; omega
        · omega
    have := this _ _ hz
    omega

/-- The state when all starts from p on have been handled. -/
noncomputable def state (V : List Bool) (F : ℕ → ℕ) (p : ℕ) : St :=
  (rows V F p (V.length-p)).foldl (step V F) (init V.length)

lemma init_end (n t : ℕ) (ht : t ≤ n) {v : Bool × Bool} (h : v ≠ (false,false)) :
    ¬ (init n).end' v ≤ t := by
  obtain ⟨_|_,_|_⟩ := v <;> simp_all [init,St.end']

/-- The next level of first ends. -/
theorem state_first (hF : ∀ p < V.length, First s V p (F p)) {p : ℕ} (hp : p ≤ V.length) :
    First (s+1) V p (mid (state V F p)) := by
  intro t ht _
  rw [level hF ht,mid_le]
  have key (v : Bool × Bool) (h : v ≠ (false,false)) : (state V F p).end' v ≤ t ↔
      ∃ z : ℕ × ℕ, (p ≤ z.1 ∧ Ev V F z ∧ z.2+(F z.1-z.1) ≤ t) ∧ dv (slice V z.1 z.2) = v := by
    rw [state,fold_end _ _ _ _ h,or_iff_right (init_end _ _ ht h)]
    refine exists_congr fun z => ?_
    rw [mem_rows (by omega)]
    tauto
  have nz : ∀ v v' : Bool × Bool, indep v v' → v ≠ (false,false) ∧ v' ≠ (false,false) := by
    unfold indep; decide
  constructor
  · rintro ⟨z,z',a,b,i⟩
    obtain ⟨n,n'⟩ := nz _ _ i
    exact ⟨_,_,i,n,n',(key _ n).2 ⟨z,a,rfl⟩,(key _ n').2 ⟨z',b,rfl⟩⟩
  · rintro ⟨v,v',i,n,n',a,b⟩
    obtain ⟨z,az,rfl⟩ := (key _ n).1 a
    obtain ⟨z',bz,rfl⟩ := (key _ n').1 b
    exact ⟨z,z',az,bz,i⟩

/-- The number of pairs of starts with a common word of rank at least s and the given vector. -/
noncomputable def count (s : ℕ) (V : List Bool) (v : Bool × Bool) : ℕ :=
  Set.ncard {z : ℕ × ℕ | Pair s V z ∧ dv (slice V z.1 z.2) = v}

theorem state_count (hF : ∀ p < V.length, First s V p (F p)) (v : Bool × Bool) :
    (state V F 0).num v = count s V v := by
  rw [state,fold_num]
  have z0 : (init V.length).num v = 0 := by obtain ⟨_|_,_|_⟩ := v <;> rfl
  rw [z0,zero_add,← toFinset_card_of_nodup ((nodup_rows _ _).filter _),count,
    ← Set.ncard_coe_finset]
  congr 1
  ext z
  simp only [coe_toFinset,mem_filter,decide_eq_true_eq,Set.mem_ofPred_eq]
  rw [mem_rows (by omega),ev_iff hF]
  simp

lemma finite_pairs (s : ℕ) (V : List Bool) (v : Bool × Bool) :
    {z : ℕ × ℕ | Pair s V z ∧ dv (slice V z.1 z.2) = v}.Finite := by
  refine ((Set.finite_Iio (V.length+1)).prod (Set.finite_Iio (V.length+1))).subset ?_
  rintro z ⟨⟨a,U,-,-,b⟩,-⟩
  have := b.le
  exact ⟨Set.mem_Iio.2 (by omega),Set.mem_Iio.2 (by omega)⟩

lemma count_zero {v : Bool × Bool} : count s V v = 0 ↔
    ∀ z, Pair s V z → dv (slice V z.1 z.2) ≠ v := by
  rw [count,Set.ncard_eq_zero (finite_pairs _ _ _),Set.eq_empty_iff_forall_notMem]
  simp

/-- With at most one nonzero return vector the next rank is not reached. -/
lemma no_next (h : (count s V (true,false) = 0 ∧ count s V (false,true) = 0) ∨
    (count s V (true,false) = 0 ∧ count s V (true,true) = 0) ∨
    (count s V (false,true) = 0 ∧ count s V (true,true) = 0)) : ¬ InB (s+1) V := by
  rintro ⟨U,i,j,U',i',j',ij,ij',u,u',a,b,a',b',d⟩
  have p : Pair s V (i,j) := ⟨ij,U,u,a,b⟩
  have p' : Pair s V (i',j') := ⟨ij',U',u',a',b'⟩
  simp only [count_zero] at h
  generalize e : dv (slice V i j) = v at d
  generalize e' : dv (slice V i' j') = v' at d
  rcases h with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩ <;>
  · have h1 := h _ p
    have h2 := h' _ p
    have h3 := h _ p'
    have h4 := h' _ p'
    simp only [e,e'] at h1 h2 h3 h4
    obtain ⟨_|_,_|_⟩ := v <;> obtain ⟨_|_,_|_⟩ := v' <;> simp_all [indep]

end Kol.RD
#print axioms Kol.RD.state_first
#print axioms Kol.RD.state_count
#print axioms Kol.RD.no_next
