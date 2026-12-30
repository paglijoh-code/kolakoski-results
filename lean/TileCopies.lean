import TileMatch

/-! whole-tile-matching, second part: families of 2^m copies whose choices are independent. -/
namespace Kol.Tile
open Finset
variable {h i j r n d u v w x y c s t m o p H A : ℕ} {ε ε' : ℕ → Bool}

/-- The full key: the letter and the parities of all iterated images. -/
def fk (x : ℕ) : Bool × (ℕ → Bool) := (k x,fun i => (P^[i] x).bodd)
/-- The full key of x has no strictly earlier occurrence. -/
def New (x : ℕ) : Prop := ∀ y < x, fk y ≠ fk x
/-- The position of a cut among the children of its parent. -/
def slot (x : ℕ) : ℕ := x-P (par x)

lemma fk_iff : fk x = fk y ↔ ∀ h, key h x = key h y := by
  constructor
  · intro e h
    obtain ⟨a,b⟩ := Prod.mk.inj e
    induction h with
    | zero => exact Prod.ext a rfl
    | succ h ih => exact key_succ.mpr ⟨ih,congrFun b h⟩
  · intro e
    exact Prod.ext (Prod.mk.inj (e 0)).1 (funext fun i => (key_succ.mp (e (i+1))).2)

lemma fk_child (e : fk x = fk y) :
    fk (P x) = fk (P y) ∧ (k x = true → fk (P x+1) = fk (P y+1)) := by
  rw [fk_iff] at e
  exact ⟨fk_iff.mpr fun h => (child (e (h+1))).2.1,fun g => fk_iff.mpr fun h => (child (e (h+1))).2.2 g⟩

lemma fk_par (e : fk x = fk y) (i : ℕ) : (P^[i] x).bodd = (P^[i] y).bodd := congrFun (Prod.mk.inj e).2 i

lemma iter_strict (h : ℕ) : StrictMono P^[h] :=
  (strictMono_nat_of_lt_succ fun x => RO.P_lt_iff.mpr (Nat.lt_succ_self x)).iterate h

lemma width_pos (h x : ℕ) : 1 ≤ width h x := by
  have := iter_strict h (show x < x+1 by omega)
  unfold width; omega

lemma kids_cases (h u : ℕ) : base h u = P (base (h+1) u) ∨
    k (base (h+1) u) = true ∧ base h u = P (base (h+1) u)+1 := by
  rw [base_succ]
  obtain ⟨p,q⟩ := par_spec (base h u)
  cases g : k (par (base h u))
  · rw [P_succ,g] at q
    change _ < _+1 at q
    left; omega
  · rw [Restart.P_two g] at q
    by_cases e : base h u = P (par (base h u))
    · exact .inl e
    · exact .inr ⟨rfl,by omega⟩

/-- Equal full keys at height h and equal offsets. -/
def Twin (h u v : ℕ) : Prop := fk (base h u) = fk (base h v) ∧
  u-P^[h] (base h u) = v-P^[h] (base h v)

lemma Twin.down (e : Twin (h+1) u v) : Twin h u v ∧ slot (base h u) = slot (base h v) := by
  have s : Same (h+1) u v := ⟨fk_iff.mp e.1 _,e.2⟩
  have s' := refine_step s
  obtain ⟨c1,c2⟩ := fk_child e.1
  have o := e.2
  have o' := s'.2
  rw [PP,PP] at o
  have u1 := (base_spec h u).1
  have v1 := (base_spec h v).1
  have key_ : (base h u = P (base (h+1) u) ∧ base h v = P (base (h+1) v)) ∨
      (k (base (h+1) u) = true ∧ base h u = P (base (h+1) u)+1 ∧
        base h v = P (base (h+1) v)+1) := by
    obtain a|⟨a0,a⟩ := kids_cases h u <;> obtain b|⟨b0,b⟩ := kids_cases h v
    · exact .inl ⟨a,b⟩
    · have := iter_strict h (show P (base (h+1) v) < P (base (h+1) v)+1 by omega)
      rw [a] at o' u1; rw [b] at o' v1; omega
    · have := iter_strict h (show P (base (h+1) u) < P (base (h+1) u)+1 by omega)
      rw [a] at o' u1; rw [b] at o' v1; omega
    · exact .inr ⟨a0,a,b⟩
  unfold slot
  rw [← base_succ,← base_succ]
  obtain ⟨a,b⟩|⟨g,a,b⟩ := key_
  · exact ⟨⟨by rw [a,b,c1],o'⟩,by omega⟩
  · exact ⟨⟨by rw [a,b,c2 g],o'⟩,by omega⟩

lemma Twin.le (e : Twin h u v) (l : i ≤ h) : Twin i u v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  induction d with
  | zero => exact e
  | succ d ih => exact ih (Twin.down (h := i+d) e).1 (by omega)

lemma Twin.mk' (e : fk x = fk y) (l : o < width h x) : Twin h (P^[h] x+o) (P^[h] y+o) := by
  have w := width_key (fk_iff.mp e h)
  unfold Twin
  rw [base_add l,base_add (w ▸ l)]
  exact ⟨e,by omega⟩

/-- Equal keys give equal keys at corresponding places of the tiles. -/
lemma fk_tile (e : fk x = fk y) (l : o < width h x) : fk (P^[h] x+o) = fk (P^[h] y+o) :=
  ((Twin.mk' e l).le (Nat.zero_le h)).1

lemma offset_eq (e : fk x = fk y) (l : o ≤ width H x) :
    P^[h] (P^[H] x+o)+P^[h] (P^[H] y) = P^[h] (P^[H] y+o)+P^[h] (P^[H] x) := by
  induction o with
  | zero => exact Nat.add_comm _ _
  | succ o ih =>
    have a := width_spec h (P^[H] x+o)
    have b := width_spec h (P^[H] y+o)
    have c := width_key (fk_iff.mp (fk_tile (h := H) e (o := o) (by omega)) h)
    have := ih (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc]; omega

/-! ### Pairing the offsets of a tile -/

/-- How often the key at offset o occurs earlier in the tile. -/
noncomputable def rk (H x o : ℕ) : ℕ := by
  classical exact ((range o).filter fun l => fk (P^[H] x+l) = fk (P^[H] x+o)).card
/-- Within each tile the first two occurrences of a key are paired, then the next two, and so on. -/
structure Pair (H x o p : ℕ) : Prop where
  lt : o < p
  le : p < width H x
  same : fk (P^[H] x+p) = fk (P^[H] x+o)
  next : ∀ l, o < l → l < p → fk (P^[H] x+l) ≠ fk (P^[H] x+o)
  even : Even (rk H x o)

lemma rk_succ (l : o < p) (e : fk (P^[H] x+p) = fk (P^[H] x+o))
    (g : ∀ l, o < l → l < p → fk (P^[H] x+l) ≠ fk (P^[H] x+o)) : rk H x p = rk H x o+1 := by
  classical
  unfold rk
  rw [← card_insert_of_notMem (s := (range o).filter fun l => fk (P^[H] x+l) = fk (P^[H] x+o))
    (a := o) (by simp)]
  congr 1
  ext q
  simp only [mem_filter,mem_range,mem_insert]
  constructor
  · rintro ⟨h1,h2⟩
    rw [e] at h2
    obtain a|a|a := lt_trichotomy q o
    · exact .inr ⟨a,h2⟩
    · exact .inl a
    · exact absurd h2 (g q a h1)
  · rintro (rfl|⟨h1,h2⟩)
    · exact ⟨l,e.symm⟩
    · exact ⟨by omega,h2.trans e.symm⟩

lemma Pair.odd (q : Pair H x o p) : ¬ Even (rk H x p) := by
  rw [rk_succ q.lt q.same q.next,Nat.even_add_one]
  exact not_not.mpr q.even

lemma Pair.unique (q : Pair H x o p) (q' : Pair H x o i) : p = i := by
  obtain a|a|a := lt_trichotomy p i
  · exact absurd q.same (q'.next p q.lt a)
  · exact a
  · exact absurd q'.same (q.next i q'.lt a)

lemma Pair.unique' (q : Pair H x o p) (q' : Pair H x i p) : o = i := by
  have s := q.same.symm.trans q'.same
  obtain a|a|a := lt_trichotomy o i
  · exact absurd s.symm (q.next i a q'.lt)
  · exact a
  · exact absurd s (q'.next o a q.lt)

lemma Pair.move (e : fk x = fk y) (q : Pair H x o p) : Pair H y o p := by
  have w := width_key (fk_iff.mp e H)
  have m := q.lt
  have m' := q.le
  have f : ∀ l ≤ p, fk (P^[H] x+l) = fk (P^[H] y+l) := fun l hl => fk_tile e (by omega)
  refine ⟨q.lt,by omega,by rw [← f p le_rfl,← f o m.le]; exact q.same,fun l h1 h2 => ?_,?_⟩
  · rw [← f l h2.le,← f o m.le]; exact q.next l h1 h2
  · have : rk H y o = rk H x o := by
      classical
      unfold rk
      congr 1
      refine filter_congr fun l hl => ?_
      have := mem_range.mp hl
      rw [f l (by omega),f o m.le]
    rw [this]; exact q.even

/-- A place that is in no pair has no later place with its key in the tile. -/
lemma single (no : ∀ q, ¬ Pair H x o q ∧ ¬ Pair H x q o) (l : o < p) (lp : p < width H x) :
    fk (P^[H] x+p) ≠ fk (P^[H] x+o) := by
  classical
  intro e
  by_cases ev : Even (rk H x o)
  · have ex : ∃ q, o < q ∧ fk (P^[H] x+q) = fk (P^[H] x+o) := ⟨p,l,e⟩
    have s := Nat.find_spec ex
    have b : Nat.find ex ≤ p := Nat.find_min' ex ⟨l,e⟩
    exact (no (Nat.find ex)).1 ⟨s.1,by omega,s.2,fun q h1 h2 g => Nat.find_min ex h2 ⟨h1,g⟩,ev⟩
  · have ne : ((range o).filter fun l => fk (P^[H] x+l) = fk (P^[H] x+o)).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro g
      apply ev
      unfold rk
      rw [g,card_empty]; exact ⟨0,rfl⟩
    have mm := mem_filter.mp (max'_mem _ ne)
    set q := ((range o).filter fun l => fk (P^[H] x+l) = fk (P^[H] x+o)).max' ne with hq
    have lq := mem_range.mp mm.1
    have nx : ∀ l, q < l → l < o → fk (P^[H] x+l) ≠ fk (P^[H] x+q) := by
      intro l h1 h2 g
      have := le_max' ((range o).filter fun l => fk (P^[H] x+l) = fk (P^[H] x+o)) l
        (mem_filter.mpr ⟨mem_range.mpr h2,g.trans mm.2⟩)
      omega
    have r := rk_succ lq mm.2.symm nx
    refine (no q).2 ⟨lq,by omega,mm.2.symm,nx,?_⟩
    rw [r,Nat.even_add_one,not_not] at ev
    exact ev

/-! ### Families -/

/-- One family of copies in row δ m, indexed by the choices ε i for i < m. -/
structure Family (δ : ℕ → ℕ) (m : ℕ) (f : (ℕ → Bool) → ℕ) : Prop where
  /-- Only the first m choices matter. -/
  dep : ∀ ε ε', (∀ i < m, ε i = ε' i) → f ε = f ε'
  lt : ∀ ε, f ε < a (δ m)
  /-- The keys at the boundary depths do not depend on the choices. -/
  ends : ∀ j ≤ m, ∀ ε ε', fk (base (δ m-δ j) (f ε)) = fk (base (δ m-δ j) (f ε'))
  /-- Changing choice i keeps the path up to depth δ i. -/
  before : ∀ i < m, ∀ ε ε', (∀ j, j ≠ i → ε j = ε' j) → ∀ d ≤ δ i,
    base (δ m-d) (f ε) = base (δ m-d) (f ε')
  /-- Changing choice i keeps the keys and the child positions from depth δ (i+1) on. -/
  after : ∀ i < m, ∀ ε ε', (∀ j, j ≠ i → ε j = ε' j) → ∀ d, δ (i+1) ≤ d → d < δ m →
    fk (base (δ m-d) (f ε)) = fk (base (δ m-d) (f ε')) ∧
    slot (base (δ m-(d+1)) (f ε)) = slot (base (δ m-(d+1)) (f ε'))
  /-- The starting cuts in row n. -/
  starts : ∀ n ≥ δ m, ∃ (z : ℕ) (g : ℕ → ℕ),
    (∀ ε, P^[n-δ m] (f ε) = z+∑ i ∈ range m, if ε i = true then g i else 0) ∧
    ∀ i < m, Even (g i) ∧ ∑ j ∈ Ico (i+1) m, g j+width (n-δ m) (f fun _ => false) ≤ g i

lemma Family.keys {δ : ℕ → ℕ} {f} (F : Family δ m f) (ε ε') : fk (f ε) = fk (f ε') := by
  have := F.ends m le_rfl ε ε'
  rwa [Nat.sub_self] at this

/-- The family one segment further. -/
def grow (H m o p : ℕ) (f : (ℕ → Bool) → ℕ) (ε : ℕ → Bool) : ℕ :=
  P^[H] (f ε)+if ε m = true then p else o

lemma base_split (i j u : ℕ) : base (i+j) u = base i (base j u) := by
  unfold base; exact Function.iterate_add_apply _ _ _ _

lemma P_split (i j u : ℕ) : P^[i+j] u = P^[i] (P^[j] u) := Function.iterate_add_apply _ _ _ _

lemma Family.grow {δ : ℕ → ℕ} (mono : StrictMono δ) {f} (F : Family δ m f)
    (q : Pair (δ (m+1)-δ m) (f fun _ => false) o p) :
    Family δ (m+1) (grow (δ (m+1)-δ m) m o p f) := by
  have st : δ m < δ (m+1) := mono (Nat.lt_succ_self m)
  set H := δ (m+1)-δ m with hH
  have Q : ∀ ε, Pair H (f ε) o p := fun ε => q.move (F.keys _ _)
  have pick : ∀ ε : ℕ → Bool, (if ε m = true then p else o) < width H (f ε) := by
    intro ε
    have := (Q ε).lt
    have := (Q ε).le
    split_ifs <;> omega
  have bH : ∀ ε, base H (Tile.grow H m o p f ε) = f ε := fun ε => base_add (pick ε)
  have up : ∀ ε, ∀ d ≤ δ m, base (δ (m+1)-d) (Tile.grow H m o p f ε) = base (δ m-d) (f ε) := by
    intro ε d hd
    rw [show δ (m+1)-d = δ m-d+H by omega,base_split,bH]
  have ek : ∀ ε, fk (Tile.grow H m o p f ε) = fk (P^[H] (f ε)+o) := by
    intro ε
    unfold Tile.grow
    split_ifs
    · exact (Q ε).same
    · rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro ε ε' e
    unfold Tile.grow
    rw [F.dep ε ε' fun i hi => e i (by omega),e m (by omega)]
  · intro ε
    have := P_iter_mono H (show f ε+1 ≤ a (δ m) from F.lt ε)
    have w := width_spec H (f ε)
    have := pick ε
    have e : P^[H] (a (δ m)) = a (δ (m+1)) := by
      have := a_split st.le
      rw [← this]
    unfold Tile.grow; omega
  · intro j hj ε ε'
    obtain g|g : j ≤ m ∨ j = m+1 := by omega
    · rw [up ε _ (mono.monotone g),up ε' _ (mono.monotone g)]
      exact F.ends j g ε ε'
    · subst g
      rw [Nat.sub_self]
      change fk (Tile.grow H m o p f ε) = fk (Tile.grow H m o p f ε')
      rw [ek,ek]
      have := q.lt
      exact fk_tile (F.keys _ _) (by have := (Q ε).le; omega)
  · intro i hi ε ε' e d hd
    have hd' : d ≤ δ m := hd.trans (mono.monotone (by omega))
    rw [up ε d hd',up ε' d hd']
    obtain g|g : i < m ∨ i = m := by omega
    · exact F.before i g ε ε' e d hd
    · subst g
      rw [F.dep ε ε' fun j hj => e j (by omega)]
  · intro i hi ε ε' e d h1 h2
    have g : i < m := by
      by_contra! g
      have := mono.monotone (show m+1 ≤ i+1 by omega)
      omega
    by_cases l : d < δ m
    · rw [up ε d l.le,up ε' d l.le,up ε (d+1) l,up ε' (d+1) l]
      exact F.after i g ε ε' e d h1 l
    · have T : Twin H (Tile.grow H m o p f ε) (Tile.grow H m o p f ε') := by
        unfold Tile.grow
        rw [← e m (by omega)]
        exact Twin.mk' (F.keys _ _) (pick ε)
      have T' := T.le (show δ (m+1)-d ≤ H by omega)
      refine ⟨T'.1,?_⟩
      rw [show δ (m+1)-d = δ (m+1)-(d+1)+1 by omega] at T'
      exact T'.down.2
  · intro n hn
    obtain ⟨z,g,z1,g1⟩ := F.starts n (by omega)
    set h := n-δ (m+1) with hh
    have nh : n-δ m = h+H := by omega
    rw [nh] at z1 g1
    set x₀ := f fun _ => false with hx
    have q1 := q.lt
    have q2 := q.le
    have top := width_spec H x₀
    have w0 := width_spec (h+H) x₀
    rw [P_split,P_split] at w0
    have A1 := (iter_strict h).monotone (show P^[H] x₀ ≤ P^[H] x₀+o by omega)
    have A2 := (iter_strict h).monotone (show P^[H] x₀+o+1 ≤ P^[H] x₀+p by omega)
    have A3 := (iter_strict h).monotone (show P^[H] x₀+p+1 ≤ P^[H] (x₀+1) by omega)
    have w1 := width_spec h (P^[H] x₀+o)
    have w2 := width_spec h (P^[H] x₀+p)
    have w3 := width_key (fk_iff.mp q.same h)
    have off : ∀ ε l, l ≤ width H x₀ →
        P^[h] (P^[H] (f ε)+l) = P^[h+H] (f ε)+(P^[h] (P^[H] x₀+l)-P^[h] (P^[H] x₀)) := by
      intro ε l hl
      have : P^[h] (P^[H] x₀+l)+P^[h] (P^[H] (f ε)) = P^[h] (P^[H] (f ε)+l)+P^[h] (P^[H] x₀) :=
        offset_eq (h := h) (F.keys (fun _ => false) ε) hl
      have := (iter_strict h).monotone (show P^[H] x₀ ≤ P^[H] x₀+l by omega)
      rw [P_split]; omega
    have start : Tile.grow H m o p f (fun _ => false) = P^[H] x₀+o := rfl
    set B := P^[h] (P^[H] x₀+p)-P^[h] (P^[H] x₀+o) with hB
    refine ⟨z+(P^[h] (P^[H] x₀+o)-P^[h] (P^[H] x₀)),fun i => if i = m then B else g i,?_,?_⟩
    · intro ε
      rw [sum_range_succ]
      dsimp only
      rw [ite_eq_left (rfl : m = m)]
      have : ∑ i ∈ range m, (if ε i = true then (if i = m then B else g i) else 0) =
          ∑ i ∈ range m, if ε i = true then g i else 0 := by
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        rw [ite_eq_right (show i ≠ m by omega)]
      rw [this]
      unfold Tile.grow
      by_cases c : ε m = true
      · rw [ite_eq_left c,ite_eq_left c,off ε p q2.le,z1 ε]; omega
      · rw [ite_eq_right c,ite_eq_right c,off ε o (by omega),z1 ε]; omega
    · intro i hi
      rw [start]
      dsimp only
      obtain l|l : i = m ∨ i < m := by omega
      · subst l
        rw [ite_eq_left (rfl : i = i),Ico_self,sum_empty]
        refine ⟨?_,by omega⟩
        have := fk_par q.same h
        have e := congrArg Nat.bodd (show P^[h] (P^[H] x₀+p) = P^[h] (P^[H] x₀+o)+B by omega)
        rw [Nat.bodd_add,this] at e
        have b : B.bodd = false := by
          cases c : B.bodd
          · rfl
          · rw [c] at e; simp at e
        rw [Nat.even_iff,Nat.mod_two_of_bodd,b]; rfl
      · have g2 := (g1 i l).2
        rw [ite_eq_right (show i ≠ m by omega),sum_Ico_succ_top (by omega),ite_eq_left (rfl : m = m)]
        have : ∑ j ∈ Ico (i+1) m, (if j = m then B else g j) = ∑ j ∈ Ico (i+1) m, g j := by
          refine sum_congr rfl fun j hj => ?_
          have := (mem_Ico.mp hj).2
          rw [ite_eq_right (show j ≠ m by omega)]
        rw [this]
        exact ⟨(g1 i l).1,by omega⟩

/-! ### Coverage -/

lemma sum_tile (h A l : ℕ) : P^[h] A+∑ x ∈ Ico A (A+l), width h x = P^[h] (A+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,sum_Ico_succ_top (by omega),width_spec]; omega

open Classical in
/-- The total width in row n of the tiles over the first occurrences of keys in row d. -/
noncomputable def newMass (n d : ℕ) : ℕ := ∑ x ∈ (range (a d)).filter New, width (n-d) x

open Classical in
/-- Bases of one tile with different keys weigh at most as much as the first occurrences. -/
lemma single_mass (h : ℕ) (S : Finset ℕ) (b : ∀ x ∈ S, x < a t)
    (inj : ∀ x ∈ S, ∀ y ∈ S, fk x = fk y → x = y) :
    ∑ x ∈ S, width h x ≤ ∑ x ∈ (range (a t)).filter New, width h x := by
  classical
  have ex : ∀ x, ∃ y, fk y = fk x := fun x => ⟨x,rfl⟩
  let g := fun x => Nat.find (ex x)
  have g1 : ∀ x, fk (g x) = fk x := fun x => Nat.find_spec (ex x)
  have g2 : ∀ x, g x ≤ x := fun x => Nat.find_min' (ex x) rfl
  calc ∑ x ∈ S, width h x = ∑ x ∈ S, width h (g x) :=
        sum_congr rfl fun x _ => width_key (fk_iff.mp (g1 x).symm h)
    _ = ∑ x ∈ S.image g, width h x := (sum_image fun x hx y hy e =>
        inj x hx y hy ((g1 x).symm.trans ((congrArg fk e).trans (g1 y)))).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset fun x hx => ?_
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      refine mem_filter.mpr ⟨mem_range.mpr ((g2 y).trans_lt (b y hy)),?_⟩
      change ∀ z < g y, fk z ≠ fk (g y)
      exact fun z hz e => Nat.find_min (ex y) hz (e.trans (g1 y))

/-- The bases of row d that lie in no family. -/
noncomputable def missed {ι : Type} (I : Finset ι) (φ : ι → (ℕ → Bool) → ℕ) (d : ℕ) : Finset ℕ := by
  classical exact (range (a d)).filter fun x => ¬ ∃ c ∈ I, ∃ ε, φ c ε = x

/-- Disjoint families of 2^m copies in row δ m, with the bound (1) for every later row n. The
choice of the families does not depend on n. -/
theorem copies {δ : ℕ → ℕ} (mono : StrictMono δ) (zero : δ 0 = 0) (m : ℕ) :
    ∃ (ι : Type) (I : Finset ι) (φ : ι → (ℕ → Bool) → ℕ),
      (∀ c ∈ I, Family δ m (φ c)) ∧
      (∀ c ∈ I, ∀ c' ∈ I, ∀ ε ε', φ c ε = φ c' ε' → c = c' ∧ ∀ i < m, ε i = ε' i) ∧
      ∀ n ≥ δ m, ∑ x ∈ missed I φ (δ m), width (n-δ m) x ≤
        ∑ i ∈ range m, a (δ i)*newMass n (δ (i+1)) := by
  classical
  induction m with
  | zero =>
    refine ⟨ℕ,range 2,fun c _ => c,?_,?_,?_⟩
    · intro c hc
      refine ⟨fun _ _ _ => rfl,fun _ => by rw [zero]; exact mem_range.mp hc,fun _ _ _ _ => rfl,
        fun i hi => by omega,fun i hi => by omega,fun n _ => ⟨P^[n-δ 0] c,fun _ => 0,?_,?_⟩⟩
      · intro ε; simp
      · intro i hi; omega
    · exact fun c _ c' _ ε ε' e => ⟨e,fun i hi => by omega⟩
    · intro n _
      have : missed (range 2) (fun c (_ : ℕ → Bool) => c) (δ 0) = ∅ := by
        unfold missed
        rw [filter_eq_empty_iff]
        intro x hx
        rw [zero] at hx
        exact not_not.mpr ⟨x,hx,fun _ => false,rfl⟩
      rw [this]; simp
  | succ m ih =>
    obtain ⟨ι,I,φ,F,inj,cov⟩ := ih
    have st : δ m < δ (m+1) := mono (Nat.lt_succ_self m)
    set H := δ (m+1)-δ m with hH
    let R := range (a (δ (m+1))+1)
    let J : Finset (ι × ℕ × ℕ) := (I ×ˢ R ×ˢ R).filter fun e =>
      Pair H (φ e.1 fun _ => false) e.2.1 e.2.2
    let ψ : ι × ℕ × ℕ → (ℕ → Bool) → ℕ := fun e => grow H m e.2.1 e.2.2 (φ e.1)
    have memJ : ∀ e, e ∈ J → e.1 ∈ I ∧ Pair H (φ e.1 fun _ => false) e.2.1 e.2.2 := by
      intro e he
      have := mem_filter.mp he
      exact ⟨(mem_product.mp this.1).1,this.2⟩
    have Pa : ∀ e ∈ J, ∀ ε, Pair H (φ e.1 ε) e.2.1 e.2.2 := fun e he ε =>
      (memJ e he).2.move ((F _ (memJ e he).1).keys _ _)
    have pick : ∀ e ∈ J, ∀ ε : ℕ → Bool, (if ε m = true then e.2.2 else e.2.1) < width H (φ e.1 ε) := by
      intro e he ε
      have := (Pa e he ε).lt
      have := (Pa e he ε).le
      split_ifs <;> omega
    have aH : P^[H] (a (δ m)) = a (δ (m+1)) := by
      unfold a
      rw [← Function.iterate_add_apply]
      congr 2; omega
    refine ⟨ι × ℕ × ℕ,J,ψ,fun e he => (F _ (memJ e he).1).grow mono (memJ e he).2,?_,?_⟩
    · intro e he e' he' ε ε' q
      have b := congrArg (base H) q
      change base H (P^[H] _+_) = base H (P^[H] _+_) at b
      rw [base_add (pick e he ε),base_add (pick e' he' ε')] at b
      obtain ⟨c1,c2⟩ := inj _ (memJ e he).1 _ (memJ e' he').1 ε ε' b
      have o : (if ε m = true then e.2.2 else e.2.1) = if ε' m = true then e'.2.2 else e'.2.1 := by
        change P^[H] _+_ = P^[H] _+_ at q
        rw [b] at q; omega
      have p1 := Pa e he ε
      have p2 := Pa e' he' ε'
      rw [b] at p1
      obtain ⟨c,o1,o2⟩ := e
      obtain ⟨c',o1',o2'⟩ := e'
      simp only at c1 o p1 p2
      subst c1
      have fin : ε m = ε' m ∧ o1 = o1' ∧ o2 = o2' := by
        cases g : ε m <;> cases g' : ε' m <;> rw [g,g'] at o <;>
          simp only [Bool.false_eq_true,ite_true,ite_false] at o <;> subst o
        · exact ⟨rfl,rfl,p1.unique p2⟩
        · exact absurd p1.even p2.odd
        · exact absurd p2.even p1.odd
        · exact ⟨rfl,p1.unique' p2,rfl⟩
      obtain ⟨f1,rfl,rfl⟩ := fin
      refine ⟨rfl,fun i hi => ?_⟩
      obtain l|l : i < m ∨ i = m := by omega
      · exact c2 i l
      · rw [l]; exact f1
    · intro n hn
      rw [sum_range_succ]
      have old := cov n (by omega)
      set h := n-δ (m+1) with hh
      have nh : n-δ m = h+H := by omega
      rw [nh] at old
      have maps : ∀ x ∈ missed J ψ (δ (m+1)), base H x ∈ range (a (δ m)) := by
        intro x hx
        have hx := mem_range.mp (mem_filter.mp hx).1
        have := (base_spec H x).1
        rw [mem_range]
        by_contra! g
        have := P_iter_mono H g
        omega
      rw [← sum_fiberwise_of_maps_to maps]
      have each : ∀ y ∈ range (a (δ m)),
          ∑ x ∈ (missed J ψ (δ (m+1))).filter (fun x => base H x = y), width h x ≤
          (if y ∈ missed I φ (δ m) then width (h+H) y else 0)+newMass n (δ (m+1)) := by
        intro y hy
        split_ifs with g
        · refine le_trans ?_ (Nat.le_add_right _ _)
          have e := sum_tile h (P^[H] y) (width H y)
          rw [← width_spec,← P_split,← P_split,width_spec (h+H)] at e
          rw [← Nat.add_left_cancel e]
          refine sum_le_sum_of_subset fun x hx => ?_
          have := (mem_filter.mp hx).2
          rw [← this,mem_Ico]
          exact base_spec H x
        · rw [Nat.zero_add]
          have yc : ∃ c ∈ I, ∃ ε, φ c ε = y := by
            by_contra q
            exact g (mem_filter.mpr ⟨hy,q⟩)
          obtain ⟨c,hc,ε,rfl⟩ := yc
          have free : ∀ x ∈ (missed J ψ (δ (m+1))).filter (fun x => base H x = φ c ε),
              ∃ o, x = P^[H] (φ c ε)+o ∧ o < width H (φ c ε) ∧
                ∀ q, ¬ Pair H (φ c ε) o q ∧ ¬ Pair H (φ c ε) q o := by
            intro x hx
            obtain ⟨h1,h2⟩ := mem_filter.mp hx
            obtain ⟨h3,h4⟩ := mem_filter.mp h1
            obtain ⟨b1,b2⟩ := base_spec H x
            rw [h2] at b1 b2
            have w := width_spec H (φ c ε)
            have big := P_iter_mono H (show φ c ε+1 ≤ a (δ m) from (F c hc).lt ε)
            rw [aH] at big
            have hit : ∀ o₁ o₂ b, Pair H (φ c ε) o₁ o₂ →
                x = P^[H] (φ c ε)+(if b = true then o₂ else o₁) → False := by
              intro o₁ o₂ b q ex
              have l1 := q.lt
              have l2 := q.le
              have b0 := (iter_strict H).le_apply (x := φ c ε)
              have l3 : o₂ < a (δ (m+1))+1 := by omega
              refine h4 ⟨(c,o₁,o₂),mem_filter.mpr ⟨mem_product.mpr ⟨hc,mem_product.mpr
                ⟨mem_range.mpr (l1.trans l3),mem_range.mpr l3⟩⟩,q.move ((F c hc).keys _ _)⟩,
                Function.update ε m b,?_⟩
              change P^[H] (φ c (Function.update ε m b))+
                (if Function.update ε m b m = true then o₂ else o₁) = x
              rw [(F c hc).dep (Function.update ε m b) ε fun i hi =>
                Function.update_of_ne (by omega) _ _,Function.update_self,ex]
            refine ⟨x-P^[H] (φ c ε),by omega,by omega,fun q => ⟨fun p => ?_,fun p => ?_⟩⟩
            · exact hit _ _ false p (by simp only [Bool.false_eq_true,ite_false]; omega)
            · exact hit _ _ true p (by simp only [ite_true]; omega)
          refine single_mass h _ (fun x hx =>
            mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1) fun x hx x' hx' e => ?_
          obtain ⟨o,rfl,o1,o2⟩ := free x hx
          obtain ⟨o',rfl,o1',o2'⟩ := free x' hx'
          obtain l|l|l := lt_trichotomy o o'
          · exact absurd e.symm (single o2 l o1')
          · rw [l]
          · exact absurd e (single o2' l o1)
      refine (sum_le_sum each).trans ?_
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
      refine Nat.add_le_add_right (le_trans (le_of_eq ?_) old) _
      rw [← sum_filter]
      congr 1
      ext y
      rw [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩

/-! ### What a family looks like -/

/-- On two tiles of a family the words of full keys agree. -/
theorem family_words {δ : ℕ → ℕ} {f} (F : Family δ m f) (h : ℕ) (ε ε') :
    width h (f ε) = width h (f ε') ∧
    ∀ o < width h (f ε), fk (P^[h] (f ε)+o) = fk (P^[h] (f ε')+o) :=
  ⟨width_key (fk_iff.mp (F.keys ε ε') h),fun _ l => fk_tile (F.keys ε ε') l⟩

/-- The starting cuts of a family in row n: distinct subset sums of positive even distances, each
larger than the sum of the later ones. -/
theorem family_starts {δ : ℕ → ℕ} {f} (F : Family δ m f) (hn : δ m ≤ n) :
    ∃ (z : ℕ) (g : ℕ → ℕ),
      (∀ ε, P^[n-δ m] (f ε) = z+∑ i ∈ range m, if ε i = true then g i else 0) ∧
      ∀ i < m, 0 < g i ∧ Even (g i) ∧ ∑ j ∈ Ico (i+1) m, g j < g i := by
  obtain ⟨z,g,h1,h2⟩ := F.starts n hn
  refine ⟨z,g,h1,fun i hi => ?_⟩
  have := (h2 i hi).2
  have := width_pos (n-δ m) (f fun _ => false)
  exact ⟨by omega,(h2 i hi).1,by omega⟩

lemma slot_cases (x : ℕ) : x = P (par x)+slot x ∧ (slot x = 0 ∨ slot x = 1 ∧ k (par x) = true) := by
  have p := (par_spec x).1
  obtain h|⟨h1,h2⟩ := kids_cases 0 x
  · change x = P (par x) at h
    unfold slot; omega
  · change x = P (par x)+1 at h2
    refine ⟨by unfold slot; omega,.inr ⟨by unfold slot; omega,h1⟩⟩

/-- Changing one choice: the two paths split at the children of a 2 inside the segment. At the last
transition where they differ they enter the same key from different parent keys. -/
theorem family_change {δ : ℕ → ℕ} (mono : StrictMono δ) {f} (F : Family δ m f)
    (inj : ∀ ε ε', f ε = f ε' → ∀ i < m, ε i = ε' i) (hi : i < m)
    (e : ∀ j, j ≠ i → ε j = ε' j) (ne : ε i ≠ ε' i) :
    (∃ d, δ i ≤ d ∧ d < δ (i+1) ∧
      base (δ m-d) (f ε) = base (δ m-d) (f ε') ∧ k (base (δ m-d) (f ε)) = true ∧
      base (δ m-(d+1)) (f ε) ≠ base (δ m-(d+1)) (f ε')) ∧
    ∃ d, δ i ≤ d ∧ d < δ (i+1) ∧
      fk (base (δ m-d) (f ε)) ≠ fk (base (δ m-d) (f ε')) ∧
      fk (base (δ m-(d+1)) (f ε)) = fk (base (δ m-(d+1)) (f ε')) ∧
      ∀ l, d < l → l < δ m → fk (base (δ m-l) (f ε)) = fk (base (δ m-l) (f ε')) ∧
        slot (base (δ m-(l+1)) (f ε)) = slot (base (δ m-(l+1)) (f ε')) := by
  classical
  have le : δ (i+1) ≤ δ m := mono.monotone hi
  have lt : δ i < δ (i+1) := mono (Nat.lt_succ_self i)
  let X := fun d => base (δ m-d) (f ε)
  let Y := fun d => base (δ m-d) (f ε')
  have pX : ∀ d < δ m, par (X (d+1)) = X d := fun d hd => by
    change par (base _ _) = base _ _
    rw [← base_succ]; congr 1; omega
  have pY : ∀ d < δ m, par (Y (d+1)) = Y d := fun d hd => by
    change par (base _ _) = base _ _
    rw [← base_succ]; congr 1; omega
  have same0 : X (δ i) = Y (δ i) := F.before i hi ε ε' e _ le_rfl
  have aft := F.after i hi ε ε' e
  have last : X (δ m) ≠ Y (δ m) := fun g => by
    change base _ _ = base _ _ at g
    rw [Nat.sub_self] at g
    exact ne (inj ε ε' g i hi)
  -- the first row where the paths differ
  have ex : ∃ d, X (δ i+(d+1)) ≠ Y (δ i+(d+1)) :=
    ⟨δ m-δ i-1,by rwa [show δ i+(δ m-δ i-1+1) = δ m by omega]⟩
  obtain ⟨d,hd,min⟩ : ∃ d, X (δ i+(d+1)) ≠ Y (δ i+(d+1)) ∧ X (δ i+d) = Y (δ i+d) := by
    refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
    rcases g : Nat.find ex with _|c
    · exact same0
    · by_contra q
      exact Nat.find_min ex (show c < Nat.find ex by omega) q
  have dm : δ i+d < δ m := by
    by_contra! g
    have z : ∀ c, δ m ≤ c → δ m-c = 0 := fun c hc => by omega
    change base (δ m-(δ i+(d+1))) _ ≠ base (δ m-(δ i+(d+1))) _ at hd
    change base (δ m-(δ i+d)) _ = base (δ m-(δ i+d)) _ at min
    rw [z _ (by omega)] at hd min
    exact hd min
  have a1 := slot_cases (X (δ i+d+1))
  have a2 := slot_cases (Y (δ i+d+1))
  rw [pX _ dm] at a1
  rw [pY _ dm] at a2
  have sl : slot (X (δ i+d+1)) ≠ slot (Y (δ i+d+1)) := fun g => hd (by
    change X (δ i+d+1) = Y (δ i+d+1)
    rw [a1.1,a2.1,g,min])
  have two : k (X (δ i+d)) = true := by
    obtain g|g := a1.2
    · obtain g'|g' := a2.2
      · exact absurd (g.trans g'.symm) sl
      · rw [min]; exact g'.2
    · exact g.2
  have din : δ i+d < δ (i+1) := by
    by_contra! g
    exact sl (aft _ g dm).2
  refine ⟨⟨δ i+d,by omega,din,min,two,hd⟩,?_⟩
  -- the last transition that differs
  let Dif := fun l => fk (X l) ≠ fk (Y l) ∨ slot (X (l+1)) ≠ slot (Y (l+1))
  have dl : ∀ l, δ (i+1) ≤ l → l < δ m → ¬ Dif l := fun l h1 h2 g =>
    g.elim (fun g => g (aft l h1 h2).1) fun g => g (aft l h1 h2).2
  have ns : ((range (δ (i+1))).filter Dif).Nonempty :=
    ⟨δ i+d,mem_filter.mpr ⟨mem_range.mpr din,.inr sl⟩⟩
  obtain ⟨c1,c2⟩ := mem_filter.mp (max'_mem _ ns)
  have top := fun l hl => le_max' ((range (δ (i+1))).filter Dif) l hl
  set c := ((range (δ (i+1))).filter Dif).max' ns
  have c1 := mem_range.mp c1
  have cd := top _ (mem_filter.mpr ⟨mem_range.mpr din,.inr sl⟩)
  have later : ∀ l, c < l → l < δ m → ¬ Dif l := by
    intro l h1 h2 g
    by_cases q : l < δ (i+1)
    · have := top l (mem_filter.mpr ⟨mem_range.mpr q,g⟩); omega
    · exact dl l (by omega) h2 g
  have later' : ∀ l, c < l → l < δ m → fk (X l) = fk (Y l) ∧ slot (X (l+1)) = slot (Y (l+1)) := by
    intro l h1 h2
    have := later l h1 h2
    simp only [Dif] at this
    push Not at this
    exact this
  have enter : fk (X (c+1)) = fk (Y (c+1)) := by
    by_cases q : c+1 < δ m
    · exact (later' _ (by omega) q).1
    · have := F.keys ε ε'
      change fk (base (δ m-(c+1)) _) = fk (base (δ m-(c+1)) _)
      rw [show δ m-(c+1) = 0 by omega]; exact this
  refine ⟨c,by omega,c1,fun g => ?_,enter,later'⟩
  -- equal parent keys would need two child positions of the same parity
  have s : slot (X (c+1)) ≠ slot (Y (c+1)) := c2.resolve_left fun q => q g
  have b1 := slot_cases (X (c+1))
  have b2 := slot_cases (Y (c+1))
  rw [pX _ (by omega)] at b1
  rw [pY _ (by omega)] at b2
  have p1 : (P (X c)).bodd = (P (Y c)).bodd := fk_par g 1
  have p2 : (X (c+1)).bodd = (Y (c+1)).bodd := fk_par enter 0
  rw [b1.1,b2.1,Nat.bodd_add,Nat.bodd_add,p1] at p2
  have p3 := Bool.xor_right_inj.mp p2
  obtain q|⟨q,_⟩ := b1.2 <;> obtain q'|⟨q',_⟩ := b2.2 <;> rw [q,q'] at s p3
  · exact s rfl
  · exact absurd p3 (by decide)
  · exact absurd p3 (by decide)
  · exact s rfl

end Kol.Tile

#print axioms Kol.Tile.copies
#print axioms Kol.Tile.family_words
#print axioms Kol.Tile.family_starts
#print axioms Kol.Tile.family_change
