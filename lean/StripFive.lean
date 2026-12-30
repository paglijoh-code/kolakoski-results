import StripOne

/-! ordinary-strip-tests: at most five roots, as many short defects as roots, and late contacts
(results/returns/ordinary-strip-tests, a bound on the number of roots). -/
namespace Kol.StripTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Pairs Kol.One
variable {a b c d p q u v w x y z r s t n m N L j i M a' b' c' d' f : ℕ}

lemma seg_nil (h : y ≤ b) : seg b y = [] :=
  List.length_eq_zero_iff.mp (by rw [length_seg]; omega)

/-- The width of the image of a strip with the given word. -/
def img (w : List Bool) : ℕ := valsum w-2

/-- The largest budget of a strip after choosing the first root in it. The flag says that the
entry before the strip is empty. -/
def best : ℕ → Bool → List Bool → ℕ
  | 0, _, w => img w
  | f+1, e, w => max (img w) ((Finset.range w.length).sup fun i =>
      max (if 1 ≤ i then img (w.take i)+1+best f true (w.drop i) else 0)
        (if e = true → 1 ≤ i then img (w.take i)+1+best f false (w.drop (i+1)) else 0))

lemma budget (w : List Bool) (h : Gap.ok w = true) (l : w.length ≤ 3) (e : Bool) :
    best 3 e w ≤ w.length ∧ img w ≤ w.length := by
  match w, l with
  | [], _ => revert h; revert e; decide +kernel
  | [a], _ => revert h; revert e a; decide +kernel
  | [a,b], _ => revert h; revert e a b; decide +kernel
  | [a,b,c], _ => revert h; revert e a b c; decide +kernel

lemma budget_four (w : List Bool) (h : Gap.ok w = true) (l : w.length = 4) : ∀ i < 4,
    (1 ≤ i → img (w.take i)+1+best 3 true (w.drop i) ≤ 4) ∧
    img (w.take i)+1+best 3 false (w.drop (i+1)) ≤ 4 := by
  match w, l with
  | [a,b,c,d], _ => revert h; revert a b c d; decide +kernel

lemma ok_word (h : a ≤ b) : Gap.ok (seg a b) = true := by
  have := ok_seg (b-a) a
  rwa [Nat.add_sub_of_le h] at this

lemma img_width (h : b ≤ y) : left y = right b+img (seg b y) ∨ (y = b ∧ left y ≤ right b) ∨
    (left y ≤ right b ∧ img (seg b y) = 0) := by
  have e := P_eq_add h
  rw [left_eq,right_eq]
  unfold img
  omega

/-- The roots strictly between the t-th images of x and y. -/
noncomputable def between (t x y : ℕ) : Finset ℕ :=
  @Finset.filter _ (fun c => Root Supply c ∧ left^[t] x < c) (Classical.decPred _)
    (Finset.range (left^[t] y))

/-- The number of roots inserted between x and y in the first n layers. -/
noncomputable def cnt (n x y : ℕ) : ℕ := ∑ t ∈ Finset.range n,(between t x y).card

lemma cnt_succ (n x y : ℕ) :
    cnt (n+1) x y = (between 0 x y).card+cnt n (left x) (left y) := by
  unfold cnt
  rw [Finset.sum_range_succ',Nat.add_comm]
  rfl

lemma mem_between : c ∈ between t x y ↔ c < left^[t] y ∧ Root Supply c ∧ left^[t] x < c := by
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (by rw [Finset.mem_range])

section
variable (A : ¬ Supply 3 3)
include A

lemma cnt_cut (h : Mx Supply c d) (n x y : ℕ) :
    cnt n x y ≤ cnt n x c+1+cnt n c y ∧
    (¬ Root Supply c → cnt n x y ≤ cnt n x c+cnt n c y) := by
  classical
  have sub (t : ℕ) (g : t = 0 → ¬ Root Supply c) :
      (between t x y).card ≤ (between t x c).card+(between t c y).card := by
    refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_union_le _ _)
    rw [Finset.mem_union,mem_between,mem_between]
    obtain ⟨h1,h2,h3⟩ := mem_between.mp hr
    rcases lt_trichotomy r (left^[t] c) with l | l | l
    · exact Or.inl ⟨l,h2,h3⟩
    · rcases Nat.eq_zero_or_pos t with z | z
      · subst z; subst l; exact (g rfl h2).elim
      · rw [l] at h2; exact (not_root A sup_supply h z h2).elim
    · exact Or.inr ⟨h1,h2,l⟩
  have zero : (between 0 x y).card ≤ (between 0 x c).card+1+(between 0 c y).card := by
    have : between 0 x y ⊆ insert c (between 0 x c) ∪ between 0 c y := fun r hr => by
      rw [Finset.mem_union,Finset.mem_insert,mem_between,mem_between]
      obtain ⟨h1,h2,h3⟩ := mem_between.mp hr
      rcases lt_trichotomy r c with l | l | l
      · exact Or.inl (Or.inr ⟨l,h2,h3⟩)
      · exact Or.inl (Or.inl l)
      · exact Or.inr ⟨h1,h2,l⟩
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have := Finset.card_insert_le c (between 0 x c)
    omega
  constructor
  · cases n with
    | zero => simp [cnt]
    | succ n =>
      unfold cnt
      rw [Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ']
      have := Finset.sum_le_sum fun t (_ : t ∈ Finset.range n) => sub (t+1) (by omega)
      rw [Finset.sum_add_distrib] at this
      omega
  · intro g
    unfold cnt
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => sub t fun _ => g

/-- The budget of all strips of width at most three in n layers. -/
def Bound (n : ℕ) := ∀ x b y b', Mx Supply x b → Mx Supply y b' → x < y → y ≤ b+3 →
  cnt n x y ≤ y-b

omit A in
lemma none_nonpos (hx : Mx Supply x b) (l : y ≤ b) : between 0 x y = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
  obtain ⟨h1,⟨d,h2,h3⟩,h4⟩ := mem_between.mp hc
  have := hx.lt h2 h4
  change c < y at h1
  omega

lemma unsplit (B : Bound n) (hx : Mx Supply x b) (hy : Mx Supply y b') (xy : x < y)
    (w : y ≤ b+3) (no : between 0 x y = ∅) : cnt (n+1) x y ≤ img (seg b y) := by
  rw [cnt_succ,no,Finset.card_empty,Nat.zero_add]
  have x4 := hx.1
  have px := hx.pad A sup_supply
  have py := hy.pad A sup_supply
  have l : left x < left y := left_iter_mono (by omega) xy 1
  rcases Nat.le_total b y with h | h
  · have g := (budget _ (ok_word h) (by rw [length_seg]; omega) true).2
    rw [length_seg] at g
    have e := img_width h
    have := B _ _ _ _ px py l (by omega)
    omega
  · have := P_mono h
    have := B _ _ _ _ px py l (by rw [left_eq,right_eq]; omega)
    have := left_eq y
    have := right_eq b
    omega

omit A in
lemma first_root (h : between 0 x y ≠ ∅) : ∃ c d, Mx Supply c d ∧ d ≤ c+1 ∧ x < c ∧ c < y ∧
    between 0 x c = ∅ := by
  obtain ⟨c,hc,m⟩ := (between 0 x y).exists_min_image id (Finset.nonempty_iff_ne_empty.mpr h)
  obtain ⟨h1,⟨d,h2,h3⟩,h4⟩ := mem_between.mp hc
  refine ⟨c,d,h2,h3,h4,h1,Finset.eq_empty_of_forall_notMem fun r hr => ?_⟩
  obtain ⟨g1,g2,g3⟩ := mem_between.mp hr
  have := m r (mem_between.mpr ⟨lt_trans g1 h1,g2,g3⟩)
  change c ≤ r at this
  change r < c at g1
  omega

omit A in
lemma cut_word (l : b ≤ c) (u : c ≤ y) :
    (seg b y).take (c-b) = seg b c ∧ (seg b y).drop (c-b) = seg c y := by
  have e : c-b = (seg b c).length := (length_seg _ _).symm
  rw [← seg_append l u,e]
  exact ⟨List.take_left,List.drop_left⟩

lemma split (B : Bound n) : ∀ f x b y b', Mx Supply x b → Mx Supply y b' → x < y → y ≤ b+3 →
    y ≤ b+f → cnt (n+1) x y ≤ best f (decide (b = x)) (seg b y) := by
  intro f
  induction f with
  | zero =>
    intro x b y b' hx hy xy w l
    exact unsplit A B hx hy xy w (none_nonpos hx l)
  | succ f ih =>
    intro x b y b' hx hy xy w l
    by_cases no : between 0 x y = ∅
    · exact (unsplit A B hx hy xy w no).trans (le_max_left _ _)
    obtain ⟨c,d,hc,dc,xc,cy,no'⟩ := first_root no
    have bd := hx.lt hc xc
    have cd := hc.2.1
    have xb := hx.2.1
    have dy := hc.lt hy cy
    have h1 := unsplit A B hx hc xc (by omega) no'
    have h2 := (cnt_cut A hc (n+1) x y).1
    have h3 := ih c d y b' hc hy cy (by omega) (by omega)
    refine le_trans ?_ (le_max_right _ _)
    have mem : c-b ∈ Finset.range (seg b y).length := by
      rw [Finset.mem_range,length_seg]; omega
    refine le_trans ?_ (Finset.le_sup (f := fun i =>
      max (if 1 ≤ i then img ((seg b y).take i)+1+best f true ((seg b y).drop i) else 0)
        (if decide (b = x) = true → 1 ≤ i then
          img ((seg b y).take i)+1+best f false ((seg b y).drop (i+1)) else 0)) mem)
    rcases (show d = c ∨ d = c+1 by omega) with rfl | rfl
    · refine le_trans ?_ (le_max_left _ _)
      rw [ite_eq_left (by omega),(cut_word bd.le cy.le).1,(cut_word bd.le cy.le).2]
      rw [show decide (d = d) = true by simp] at h3
      omega
    · refine le_trans ?_ (le_max_right _ _)
      rw [ite_eq_left (by rw [decide_eq_true_eq]; omega),(cut_word (by omega) cy.le).1,
        show c-b+1 = c+1-b by omega,(cut_word (show b ≤ c+1 by omega) cy).2]
      rw [show decide (c+1 = c) = false by simp] at h3
      omega

/-- A strip of positive width at most three admits at most that many later roots. -/
theorem bound (n : ℕ) : Bound n := by
  induction n with
  | zero => intro x b y b' _ _ _ _; simp [cnt]
  | succ n ih =>
    intro x b y b' hx hy xy w
    rcases Nat.le_total b y with l | l
    · have g := split A ih 3 x b y b' hx hy xy w w
      have := (budget _ (ok_word l) (by rw [length_seg]; omega) (decide (b = x))).1
      rw [length_seg] at this
      omega
    · have g := split A ih 0 x b y b' hx hy xy w l
      rw [seg_nil l] at g
      simp [best,img,valsum] at g
      omega

/-- A strip of width four with a root in it admits at most four later roots. -/
lemma split_four (hx : Mx Supply x b) (hy : Mx Supply y b')
    (w : y = b+4) (no : between 0 x y ≠ ∅) (n : ℕ) : cnt (n+1) x y ≤ 4 := by
  obtain ⟨c,d,hc,dc,xc,cy,no'⟩ := first_root no
  have bd := hx.lt hc xc
  have cd := hc.2.1
  have xb := hx.2.1
  have dy := hc.lt hy cy
  have h1 := unsplit A (bound A n) hx hc xc (by omega) no'
  have h2 := (cnt_cut A hc (n+1) x y).1
  have h3 := split A (bound A n) 3 c d y b' hc hy cy (by omega) (by omega)
  have g := budget_four _ (ok_word (show b ≤ y by omega)) (by rw [length_seg]; omega) (c-b)
    (by omega)
  rcases (show d = c ∨ d = c+1 by omega) with rfl | rfl
  · have g := g.1 (by omega)
    rw [(cut_word bd.le cy.le).1,(cut_word bd.le cy.le).2] at g
    rw [show decide (d = d) = true by simp] at h3
    omega
  · have g := g.2
    rw [(cut_word (by omega) cy.le).1,show c-b+1 = c+1-b by omega,
      (cut_word (show b ≤ c+1 by omega) cy).2] at g
    rw [show decide (c+1 = c) = false by simp] at h3
    omega

/-- A primary strip that keeps width four until it has width at most three admits at most four
roots. -/
lemma primary (h : Mx Supply a b) (T : ℕ) (e : left^[T] (left a) ≤ right^[T] b+3)
    (f : ∀ s < T, left^[s] (left a) = right^[s] b+4) :
    ∀ i ≤ T, ∀ n, cnt n (left^[T-i] a) (left^[T-i] (left a)) ≤ 4 := by
  have mono (s : ℕ) : left^[s] a < left^[s] (left a) :=
    left_iter_mono (by have := h.1; omega) (left_grows (by have := h.1; omega)) s
  have hp := h.pad A sup_supply
  intro i
  induction i with
  | zero =>
    intro _ n
    have := bound A n _ _ _ _ (h.iter A sup_supply T) (hp.iter A sup_supply T) (mono T) e
    rw [Nat.sub_zero]
    omega
  | succ i ih =>
    intro iT n
    cases n with
    | zero => simp [cnt]
    | succ n =>
      by_cases no : between 0 (left^[T-(i+1)] a) (left^[T-(i+1)] (left a)) = ∅
      · rw [cnt_succ,no,Finset.card_empty,Nat.zero_add]
        have := ih (by omega) n
        rw [show T-i = T-(i+1)+1 by omega] at this
        rwa [Function.iterate_succ_apply' left _ a,
          Function.iterate_succ_apply' left _ (left a)] at this
      · exact split_four A (h.iter A sup_supply _) (hp.iter A sup_supply _)
          (f _ (by omega)) no n

lemma primary_list (h : Mx Supply a b) (l : (a,b) ∈ left8) (n : ℕ) : cnt n a (left a) ≤ 4 := by
  have go (T : ℕ) (e : left^[T] (left a) ≤ right^[T] b+3)
      (f : ∀ s < T, left^[s] (left a) = right^[s] b+4) : cnt n a (left a) ≤ 4 := by
    have := primary A h T e f T le_rfl n
    rwa [Nat.sub_self] at this
  simp only [left8,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at l
  rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact go 0 (by decide +kernel) (by decide +kernel)
  · exact go 0 (by decide +kernel) (by decide +kernel)
  · exact go 0 (by decide +kernel) (by decide +kernel)
  · exact go 0 (by decide +kernel) (by decide +kernel)
  · exact go 0 (by decide +kernel) (by decide +kernel)
  · exact go 7 (by decide +kernel) (by decide +kernel)
  · exact go 0 (by decide +kernel) (by decide +kernel)
  · exact go 1 (by decide +kernel) (by decide +kernel)

omit A in
/-- Every start from a on is an iterate of a or lies strictly between two successive ones. -/
lemma layer (a4 : 4 ≤ a) (l : a ≤ r) : ∃ t ≤ r, left^[t] a ≤ r ∧ r < left^[t] (left a) := by
  have ex : ∃ t, r < left^[t+1] a := ⟨r,by
    have := left_iter_ge (show 3 ≤ a by omega) (r+1); omega⟩
  classical
  have h1 := Nat.find_spec ex
  have h2 : left^[Nat.find ex] a ≤ r := by
    rcases Nat.eq_zero_or_pos (Nat.find ex) with z | z
    · rw [z]; exact l
    · have := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
      rw [Nat.sub_add_cancel z] at this
      omega
  have := left_iter_ge (show 3 ≤ a by omega) (Nat.find ex)
  exact ⟨Nat.find ex,by omega,h2,by rwa [Function.iterate_succ_apply] at h1⟩

lemma later_roots (h : Mx Supply a b) (T : Finset ℕ)
    (hT : ∀ r ∈ T, Root Supply r ∧ a < r) : ∃ n, T.card ≤ cnt n a (left a) := by
  classical
  refine ⟨T.sup id+1,?_⟩
  refine (Finset.card_le_card (t := (Finset.range (T.sup id+1)).biUnion
    fun t => between t a (left a)) fun r hr => ?_).trans Finset.card_biUnion_le
  obtain ⟨g,l⟩ := hT r hr
  obtain ⟨t,tr,h1,h2⟩ := layer h.1 l.le
  have : r ≤ T.sup id := Finset.le_sup (f := id) hr
  rw [Finset.mem_biUnion]
  refine ⟨t,Finset.mem_range.mpr (by omega),mem_between.mpr ⟨h2,g,lt_of_le_of_ne h1 fun e => ?_⟩⟩
  rcases Nat.eq_zero_or_pos t with z | z
  · rw [z] at e; exact l.ne e
  · rw [← e] at g; exact not_root A sup_supply h z g

lemma five_of (F : ¬ Supply 5 5) (h : ∃ e ∈ left8, Mx Supply e.1 e.2) (T : Finset ℕ)
    (hT : ∀ r ∈ T, Root Supply r) : T.card ≤ 5 := by
  classical
  have ex : ∃ a, ∃ b, (a,b) ∈ left8 ∧ Mx Supply a b := by
    obtain ⟨⟨a,b⟩,m,h⟩ := h; exact ⟨a,b,m,h⟩
  obtain ⟨b,m,h⟩ := Nat.find_spec ex
  have mn := fun t => Nat.find_min (H := ex) (m := t)
  generalize Nat.find ex = a at *
  have a11 : a ≤ 11 := by
    have : ∀ e ∈ left8, e.1 ≤ 11 := by decide
    exact this _ m
  have low : ∀ r ∈ T, r < a → r = 10 ∧ a = 11 ∧ Mx Supply 10 10 := fun r hr l => by
    obtain ⟨s,g,rs⟩ := hT r hr
    have r6 := root_six F g
    have nl : (r,s) ∉ left8 := fun m => mn r l ⟨s,m,g⟩
    have sr := g.2.1
    rcases (show s = r ∨ s = r+1 by omega) with rfl | rfl
    · have : s = 10 := by
        by_contra ne
        have : s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> exact nl (by decide)
      subst this
      exact ⟨rfl,by omega,g⟩
    · have e := single_sides g (by omega)
      have : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact (e (by decide +kernel)).elim
      · exact (nl (by decide)).elim
      · exact (nl (by decide)).elim
      · exact (e (by decide +kernel)).elim
      · exact (nl (by decide)).elim
  obtain ⟨n,hn⟩ := later_roots A h (T.filter fun r => a < r) fun r hr =>
    ⟨hT r (Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2⟩
  by_cases e : ∃ r ∈ T, r < a
  · obtain ⟨r,hr,l⟩ := e
    obtain ⟨rfl,rfl,g⟩ := low r hr l
    have g' := g.pad A sup_supply
    rw [show left 10 = 14 by decide +kernel,show right 10 = 16 by decide +kernel] at g'
    have b12 : b = 12 := by
      have : ∀ e ∈ left8, e.1 = 11 → e.2 = 12 := by decide
      exact this _ m rfl
    subst b12
    have p := h.pad A sup_supply
    rw [show left 11 = 16 by decide +kernel] at p hn
    have h1 := (cnt_cut A g' n 11 16).2 fun q => by
      obtain ⟨d,q,l⟩ := q
      have := q.first g'
      omega
    have h2 := bound A n _ _ _ _ h g' (by omega) (by omega)
    have h3 := bound A n _ _ _ _ g' p (by omega) (by omega)
    have : T ⊆ insert 10 (insert 11 (T.filter fun r => 11 < r)) := fun r hr => by
      rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_filter]
      rcases lt_trichotomy r 11 with l | l | l
      · exact Or.inl (low r hr l).1
      · exact Or.inr (Or.inl l)
      · exact Or.inr (Or.inr ⟨hr,l⟩)
    have := Finset.card_le_card this
    have := Finset.card_insert_le 10 (insert 11 (T.filter fun r => 11 < r))
    have := Finset.card_insert_le 11 (T.filter fun r => 11 < r)
    omega
  · push Not at e
    have : T ⊆ insert a (T.filter fun r => a < r) := fun r hr => by
      rw [Finset.mem_insert,Finset.mem_filter]
      rcases (e r hr).eq_or_lt with l | l
      · exact Or.inl l.symm
      · exact Or.inr ⟨hr,l⟩
    have := Finset.card_le_card this
    have := Finset.card_insert_le a (T.filter fun r => a < r)
    have := primary_list A h m n
    omega

/-- The next maximal interval. -/
lemma nxt (h : Mx Supply a b) : ∃ a' b', Nx Supply a b a' b' := by
  classical
  have ex : ∃ c, a < c ∧ ∃ d, Mx Supply c d :=
    ⟨left a,left_grows (by have := h.1; omega),right b,h.pad A sup_supply⟩
  obtain ⟨h1,d,h2⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,d,h,h2,h1,fun c e g => ?_⟩
  by_contra! l
  exact Nat.find_min ex l.2 ⟨l.1,e,g⟩

/-- Overlapping neighbours have neighbouring images. -/
lemma child (h : Nx Supply a b a' b') (l : a' ≤ b) :
    Nx Supply (left a) (right b) (left a') (right b') := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have a4 := h1.1
  refine ⟨h1.pad A sup_supply,h2.pad A sup_supply,left_iter_mono (by omega) h3 1,fun c d g => ?_⟩
  by_contra! o
  have := (h1.pad A sup_supply).lt g o.1
  have := P_mono l
  have := left_eq a'
  have := right_eq b
  obtain ⟨u,v,g',rfl,rfl⟩ := g.parent A sup_supply (by omega)
  rcases h4 u v g' with e | e
  · have := left_monotone e; omega
  · have := left_monotone e; omega

/-- Neighbours overlapping by at least two have neighbouring parents. -/
lemma parent_pair (h : Nx Supply (left u) (right v) a' b') (g : Mx Supply u v)
    (l : a'+2 ≤ right v) : ∃ u' v', Nx Supply u v u' v' ∧ u' ≤ v := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have := h1.lt h2 h3
  obtain ⟨u',v',g',rfl,rfl⟩ := h2.parent A sup_supply (by omega)
  have u4 := g.1
  have uu : u < u' := by
    by_contra! o
    have := left_monotone o; omega
  refine ⟨u',v',⟨g,g',uu,fun c d q => ?_⟩,?_⟩
  · by_contra! o
    have e1 : left u < left c := left_iter_mono (by omega) o.1 1
    have e2 : left c < left u' := left_iter_mono (by omega) o.2 1
    have := h4 _ _ (q.pad A sup_supply)
    omega
  · by_contra! o
    have := SQ.P_add_ge o.le
    rw [left_eq,right_eq] at l
    omega

/-- The padded images of a root pass through a contact if late neighbours overlap. -/
lemma orbit_contact (late : ∃ N, ∀ a b a' b', Nx Supply a b a' b' → N ≤ a → a' ≤ b)
    (h : Mx Supply r s) (rs : s ≤ r+1) :
    ∃ t a' b', Contact (left^[t] r) (right^[t] s) a' b' := by
  classical
  have ex : ∃ t a' b', Nx Supply (left^[t] r) (right^[t] s) a' b' ∧ a' ≤ right^[t] s := by
    obtain ⟨N,hN⟩ := late
    obtain ⟨a',b',g⟩ := nxt A (h.iter A sup_supply N)
    refine ⟨N,a',b',g,hN _ _ _ _ g ?_⟩
    have := left_iter_ge (show 3 ≤ r by have := h.1; omega) N
    omega
  obtain ⟨a',b',g,l⟩ := Nat.find_spec ex
  have mn := fun t => Nat.find_min (H := ex) (m := t)
  generalize Nat.find ex = t at *
  refine ⟨t,a',b',g,?_⟩
  by_contra o
  cases t with
  | zero =>
    have := g.2.2.1
    change r < a' at this
    change a' ≤ s at l
    change ¬ (a' = s ∨ a'+1 = s) at o
    omega
  | succ t =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at g
    rw [Function.iterate_succ_apply'] at l o
    obtain ⟨u',v',q,w⟩ := parent_pair A g (h.iter A sup_supply t) (by omega)
    exact mn t (by omega) ⟨u',v',q,w⟩

/-- Images of a contact overlap by at least two. -/
lemma after_contact (h : Contact (left^[t] r) b a' b') (j : ℕ) :
    ∃ b a' b', Nx Supply (left^[t+1+j] r) b a' b' ∧ a'+2 ≤ b := by
  induction j with
  | zero =>
    obtain ⟨g,l⟩ := h
    have := P_mono (show a' ≤ b by omega)
    rw [Nat.add_zero,Function.iterate_succ_apply']
    exact ⟨_,_,_,child A g (by omega),by
      have := le_P a'; have := g.2.1.1; rw [left_eq,right_eq]; omega⟩
  | succ j ih =>
    obtain ⟨b,a',b',g,l⟩ := ih
    have := P_mono (show a' ≤ b by omega)
    rw [← Nat.add_assoc,Function.iterate_succ_apply']
    exact ⟨_,_,_,child A g (by omega),by
      have := le_P a'; have := g.2.1.1; rw [left_eq,right_eq]; omega⟩

lemma contact_unique (h : Contact (left^[t] r) b a' b') (g : Contact (left^[s] r) c c' d') :
    s ≤ t := by
  by_contra! l
  obtain ⟨e,f,f',q,w⟩ := after_contact A h (s-(t+1))
  rw [Nat.add_sub_of_le l] at q
  have := q.first g.1
  have := g.2
  omega

lemma root_unique (h : Root Supply r) (g : Root Supply s) (e : left^[t] r = left^[j] s) :
    r = s := by
  obtain ⟨b,h1,_⟩ := h
  obtain ⟨c,g1,_⟩ := g
  have key {r s t j b c : ℕ} (h1 : Mx Supply r b) (g1 : Mx Supply s c) (h : Root Supply r)
      (e : left^[t] r = left^[j] s) (l : t ≤ j) : r = s := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Function.iterate_add_apply] at e
    have e := left_iter_inj (by have := h1.1; omega)
      (by have := (g1.iter A sup_supply i).1; omega) e
    rcases Nat.eq_zero_or_pos i with z | z
    · rw [z] at e; exact e
    · rw [e] at h; exact (not_root A sup_supply g1 z h).elim
  rcases Nat.le_total t j with l | l
  · exact key h1 g1 ⟨b,h1,by assumption⟩ e l
  · exact (key g1 h1 ⟨c,g1,by assumption⟩ e.symm l).symm

/-- If late neighbours overlap, there are as many short defects as roots. -/
theorem defects_roots (late : ∃ N, ∀ a b a' b', Nx Supply a b a' b' → N ≤ a → a' ≤ b) :
    {r | Root Supply r}.ncard = {e : ℕ × ℕ | Short e.1 e.2}.ncard := by
  have ex (r : ℕ) (h : Root Supply r) :
      ∃ e : ℕ × ℕ, ∃ t b a' b', Contact (left^[t] r) b a' b' ∧ e = (a'-1,b+1) := by
    obtain ⟨s,h,l⟩ := h
    obtain ⟨t,a',b',g⟩ := orbit_contact A late h l
    exact ⟨_,t,_,a',b',g,rfl⟩
  choose f hf using ex
  refine Set.ncard_congr f ?_ ?_ ?_
  · intro r h
    obtain ⟨t,b,a',b',g,e⟩ := hf r h
    rw [e]
    exact g.short A
  · intro r s hr hs e
    obtain ⟨t,b,a',b',g,e1⟩ := hf r hr
    obtain ⟨j,c,c',d',q,e2⟩ := hf s hs
    rw [e1,e2,Prod.mk.injEq] at e
    have bc : b = c := by omega
    subst bc
    exact root_unique A hr hs (g.1.1.last q.1.1)
  · rintro ⟨x,z⟩ h
    obtain ⟨a,b',g⟩ := Short.contact A h
    have x4 := h.start
    have len := h.len
    obtain ⟨j,p,q,h1,h2,rfl,e⟩ := from_root A _ _ g.1.1
    refine ⟨p,⟨q,h1,h2⟩,?_⟩
    obtain ⟨t,b,a',b1,g1,e1⟩ := hf p ⟨q,h1,h2⟩
    have := contact_unique A g g1
    have := contact_unique A g1 g
    have : t = j := by omega
    subst this
    have := g1.1.first g.1
    rw [e1,Prod.mk.injEq]
    dsimp only at x4 len
    omega

/-- After a maximal interval meets its image all neighbours overlap. -/
lemma late_overlap (h : Mx Supply a b) (e : left^[i] (left a) ≤ right^[i] b) :
    ∀ c d c' d', Nx Supply c d c' d' → left^[i] a ≤ c → c' ≤ d := by
  intro c d c' d' g l
  have a4 := h.1
  have := left_iter_ge (show 3 ≤ a by omega) i
  obtain ⟨t,_,h1,h2⟩ := layer a4 (show a ≤ c by omega)
  have it : i ≤ t := by
    by_contra! o
    have : left^[t+1] a ≤ left^[i] a := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ i by omega)
      rw [Nat.add_comm (t+1) j,Function.iterate_add_apply left j (t+1) a]
      have := left_iter_ge (show 3 ≤ left^[t+1] a by
        have := left_iter_ge (show 3 ≤ a by omega) (t+1); omega) j
      omega
    rw [Function.iterate_succ_apply] at this
    omega
  have s := surplus e (t-i)
  rw [Nat.add_sub_of_le it] at s
  have p := h.iter A sup_supply t
  have pp := (h.pad A sup_supply).iter A sup_supply t
  have hd : right^[t] b ≤ d := by
    rcases h1.eq_or_lt with q | q
    · rw [q] at p; exact (p.first g.1).le
    · exact (p.lt g.1 q).le
  have := pp.1
  rcases g.2.2.2 _ _ pp with q | q <;> omega

/-- The three starts of the cut-5 case. -/
lemma five_chain (h : Supply 5 5) : ∃ p q x z, Pairs.Chain p q x z ∧ q ≤ p+1 ∧
    ∃ i, left^[i] (left p) ≤ right^[i] q := by
  rcases Pairs.five A h with ⟨_,c⟩ | ⟨_,c⟩ | ⟨_,c⟩
  · exact ⟨5,5,7,9,c,by omega,4,by decide +kernel⟩
  · exact ⟨4,4,5,8,c,by omega,4,by decide +kernel⟩
  · exact ⟨4,5,4,6,c,by omega,4,by decide +kernel⟩

/-- Some root meets its image. -/
lemma meeting_root (h : Listed) : ∃ p q i, Mx Supply p q ∧ q ≤ p+1 ∧
    left^[i] (left p) ≤ right^[i] q := by
  rcases h with s | ⟨⟨a,b⟩,m,g⟩
  · obtain ⟨p,q,x,z,c,l,i,g⟩ := five_chain A s
    exact ⟨p,q,i,(c.list p q).mpr ⟨0,rfl,rfl⟩,l,g⟩
  · obtain ⟨i,e⟩ := meet m
    have : ∀ e ∈ left8, e.2 ≤ e.1+1 := by decide
    exact ⟨a,b,i,g,this _ m,e⟩

/-- All late neighbouring maximal intervals make contact. -/
theorem late_contacts (h : Listed) :
    ∃ N, ∀ a b a' b', Nx Supply a b a' b' → N ≤ a → a' ≤ b := by
  obtain ⟨p,q,i,g,_,e⟩ := meeting_root A h
  exact ⟨left^[i] p,late_overlap A g e⟩

/-- There are at most five roots, exactly as many as short defects, and all late neighbours make
contact. -/
theorem five_roots (h : Listed) :
    {r | Root Supply r}.Finite ∧ {r | Root Supply r}.ncard ≤ 5 ∧
    {r | Root Supply r}.ncard = {e : ℕ × ℕ | Short e.1 e.2}.ncard ∧
    ∃ N, ∀ a b a' b', Nx Supply a b a' b' → N ≤ a → a' ≤ b := by
  have fin (T : Finset ℕ) (hT : ∀ r ∈ T, Root Supply r) : T.card ≤ 5 := by
    by_cases s : Supply 5 5
    · obtain ⟨p,q,x,z,c,_⟩ := five_chain A s
      have m : Mx Supply p q := (c.list p q).mpr ⟨0,rfl,rfl⟩
      have : T ⊆ {p} := fun r hr => by
        have g := hT r hr
        obtain ⟨d,g',_⟩ := g
        obtain ⟨t,rfl,_⟩ := (c.list r d).mp g'
        rcases Nat.eq_zero_or_pos t with z | z
        · rw [z]; exact Finset.mem_singleton_self _
        · exact (not_root A sup_supply m z (hT _ hr)).elim
      have := Finset.card_le_card this
      rw [Finset.card_singleton] at this
      omega
    · rcases h with s' | l
      · exact (s s').elim
      · exact five_of A s l T hT
  have f : {r | Root Supply r}.Finite := by
    by_contra o
    obtain ⟨T,sub,e⟩ := Set.Infinite.exists_subset_card_eq o 6
    have := fin T fun r hr => sub hr
    omega
  refine ⟨f,?_,defects_roots A (late_contacts A h),late_contacts A h⟩
  rw [Set.ncard_eq_toFinset_card _ f]
  exact fin _ fun r hr => (f.mem_toFinset.mp hr)

end

#print axioms five_roots
end Kol.StripTest
