import OrbPair
import KolakoskiCore.FCCorY

/-! gap-orbits: three limit rows. -/
namespace Kol.Pairs.Orb
open List Function Filter
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
variable {a b c d e x y r q n m N M B i j t s u w v : ℕ}

/-- Z = X_K ∩ J X_K. -/
def ZZ : Set (ℤ → Bool) := {x | x ∈ FC.Yh ∧ OM.cpl x ∈ FC.Yh}

/-- The row of K seen from cut c. -/
def view (c : ℕ) : ℤ → Bool := fun i => k ((c : ℤ)+i).toNat

/-- The pointwise ultralimit of a sequence of rows. -/
noncomputable def lim (f : ℕ → ℤ → Bool) : ℤ → Bool := by
  classical exact fun i => decide (∀ᶠ m in (hyperfilter ℕ : Filter ℕ), f m i = true)

lemma lim_at (f : ℕ → ℤ → Bool) (i : ℤ) :
    ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), f m i = lim f i := by
  unfold lim
  by_cases h : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), f m i = true
  · simp only [h,decide_true]
  · have g := (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 h
    filter_upwards [g] with m hm
    simp only [h,decide_false]
    exact Bool.eq_false_of_not_eq_true hm

lemma large (n : ℕ) : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), n ≤ m :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop n)

lemma lim_window (f : ℕ → ℤ → Bool) (a : ℤ) (n : ℕ) :
    ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∀ i ∈ Finset.range n, f m (a+i) = lim f (a+i) :=
  (Finset.eventually_all _).2 fun i _ => lim_at f (a+i)

lemma lim_mem {g : ℕ → ℕ} {z : ℤ → Bool} (h : ∀ (a : ℤ) (n : ℕ), ∃ m,
    0 ≤ (g m : ℤ)+a ∧ ∀ i < n, view (g m) (a+i) = z (a+i)) : z ∈ FC.Yh := by
  intro a n
  obtain ⟨m,p,e⟩ := h a n
  refine ⟨((g m : ℤ)+a).toNat,?_⟩
  rw [SQ.seg_eq_map]
  apply List.ext_getElem
  · rw [TT.length_wd,length_map,length_range]
  intro i h1 h2
  have hi : i < n := by rwa [TT.length_wd] at h1
  have w : (TT.wd z a n)[i] = z (a+i) := by simp [TT.wd]
  rw [w,getElem_map,getElem_range,← e i hi]
  unfold view
  congr 1
  omega

/-- Exchanged neighbourhoods of growing radius have both limits in the hull. -/
lemma lim_ZZ {f g : ℕ → ℕ} (h : ∀ m, Opp m (f m) (g m)) : lim (fun m => view (f m)) ∈ ZZ := by
  have big : ∀ (a : ℤ) (n : ℕ), ∃ m : ℕ, -(m : ℤ) ≤ a ∧ a+n ≤ m ∧
      ∀ i ∈ Finset.range n, view (f m) (a+i) = lim (fun m => view (f m)) (a+i) := fun a n =>
    (((large (a.natAbs+n)).and (lim_window (fun m => view (f m)) a n)).mono fun m hm =>
      ⟨by omega,by omega,hm.2⟩).exists
  constructor
  · refine lim_mem (g := f) fun a n => ?_
    obtain ⟨m,p,_,e⟩ := big a n
    have := (h m).1
    exact ⟨m,by omega,fun i hi => e i (Finset.mem_range.2 hi)⟩
  · refine lim_mem (g := g) fun a n => ?_
    obtain ⟨m,p,q,e⟩ := big a n
    obtain ⟨m1,m2,o⟩ := h m
    refine ⟨m,by omega,fun i hi => ?_⟩
    change _ = !lim (fun m => view (f m)) (a+i)
    rw [← e i (Finset.mem_range.2 hi)]
    have := o ((m : ℤ)+a+i).toNat (by omega)
    unfold view
    rwa [show g m-m+((m : ℤ)+a+i).toNat = ((g m : ℤ)+(a+i)).toNat by omega,
      show f m-m+((m : ℤ)+a+i).toNat = ((f m : ℤ)+(a+i)).toNat by omega] at this

/-- The three points: site i+1 of the note is index i here. -/
structure Triple (z p q : ℤ → Bool) : Prop where
  hz : z ∈ ZZ
  hp : p ∈ ZZ
  hq : q ∈ ZZ
  mid : z 0 = true ∧ z 1 = true ∧ z 2 = false ∧ z 3 = false
  left : ∀ i < 0, p i = z i
  right : ∀ i ≥ 4, q i = z i
  words : (p 0 = false ∧ p 1 = true ∧ p 2 = true ∧ p 3 = false ∧
      q 1 = true ∧ q 2 = false ∧ q 3 = true) ∨
    (p 0 = false ∧ p 1 = true ∧ p 2 = false ∧
      q 0 = true ∧ q 1 = false ∧ q 2 = false ∧ q 3 = true)

/-- A shift, possibly followed by exchange of the two letters. -/
def Same (x y : ℤ → Bool) := ∃ n : ℤ, (∀ i, y i = x (i+n)) ∨ ∀ i, y i = !x (i+n)

lemma view_add (c n : ℕ) : view c n = k (c+n) := by unfold view; congr 1

lemma view_sub (h : n ≤ c) : view c (-(n : ℤ)) = k (c-n) := by unfold view; congr 1; omega

/-- Levels of growing radius have a triple as limit. -/
theorem triple_of_levels {x y x₁ y₁ x₂ y₂ : ℕ → ℕ}
    (h : ∀ m, Level (m+4) (x m) (y m) (x₁ m) (y₁ m) (x₂ m) (y₂ m)) :
    Triple (lim fun m => view (x m)) (lim fun m => view (x₁ m)) (lim fun m => view (x₂ m-4)) := by
  have less : ∀ {a b m n : ℕ}, m ≤ n → Opp n a b → Opp m a b := fun {a b m n} l o =>
    ⟨by have := o.1; omega,by have := o.2.1; omega,fun i hi => by
      have := o.2.2 (n-m+i) (by omega)
      have l1 := o.1
      have l2 := o.2.1
      rwa [show b-n+(n-m+i) = b-m+i by omega,show a-n+(n-m+i) = a-m+i by omega] at this⟩
  have back4 : ∀ {a b m : ℕ}, Opp (m+4) a b → Opp m (a-4) (b-4) := fun {a b m} o =>
    ⟨by have := o.1; omega,by have := o.2.1; omega,fun i hi => by
      have := o.2.2 i (by omega)
      rwa [show b-(m+4) = b-4-m by omega,show a-(m+4) = a-4-m by omega] at this⟩
  refine ⟨lim_ZZ fun m => less (Nat.le_add_right m 4) (h m).z,
    lim_ZZ fun m => less (Nat.le_add_right m 4) (h m).p,lim_ZZ fun m => back4 (h m).q,?_,?_,?_,?_⟩
  · obtain ⟨m,e⟩ := (lim_window (fun m => view (x m)) 0 4).exists
    have g : ∀ i < 4, k (x m+i) = lim (fun m => view (x m)) i := fun i hi => by
      have := e i (Finset.mem_range.2 hi)
      rwa [Int.zero_add,view_add] at this
    have w := (h m).mid
    exact ⟨(g 0 (by decide)).symm.trans w.1,(g 1 (by decide)).symm.trans w.2.1,
      (g 2 (by decide)).symm.trans w.2.2.1,(g 3 (by decide)).symm.trans w.2.2.2⟩
  · intro i hi
    obtain ⟨m,⟨e1,e2⟩,l⟩ := (((lim_at (fun m => view (x m)) i).and
      (lim_at (fun m => view (x₁ m)) i)).and (large i.natAbs)).exists
    rw [← e1,← e2]
    have := (h m).left (i.natAbs-1) (by omega)
    have a1 := (h m).z.1
    have a2 := (h m).p.1
    rwa [show x₁ m-1-(i.natAbs-1) = ((x₁ m : ℤ)+i).toNat by omega,
      show x m-1-(i.natAbs-1) = ((x m : ℤ)+i).toNat by omega] at this
  · intro i hi
    obtain ⟨m,⟨e1,e2⟩,l⟩ := (((lim_at (fun m => view (x m)) i).and
      (lim_at (fun m => view (x₂ m-4)) i)).and (large i.natAbs)).exists
    rw [← e1,← e2]
    have := (h m).right (i.natAbs-4) (by omega)
    have a2 := (h m).q.1
    unfold view
    rwa [show x₂ m+(i.natAbs-4) = (((x₂ m-4 : ℕ) : ℤ)+i).toNat by omega,
      show x m+4+(i.natAbs-4) = ((x m : ℤ)+i).toNat by omega] at this
  · obtain ⟨m,e1,e2⟩ := ((lim_window (fun m => view (x₁ m)) 0 4).and
      (lim_window (fun m => view (x₂ m-4)) 0 4)).exists
    have g1 : ∀ i < 4, k (x₁ m+i) = lim (fun m => view (x₁ m)) i := fun i hi => by
      have := e1 i (Finset.mem_range.2 hi)
      rwa [Int.zero_add,view_add] at this
    have g2 : ∀ i < 4, k (x₂ m-4+i) = lim (fun m => view (x₂ m-4)) i := fun i hi => by
      have := e2 i (Finset.mem_range.2 hi)
      rwa [Int.zero_add,view_add] at this
    have a2 := (h m).q.1
    have u0 := g2 0 (by decide)
    have u1 := g2 1 (by decide)
    have u2 := g2 2 (by decide)
    have u3 := g2 3 (by decide)
    rw [show x₂ m-4+1 = x₂ m-3 by omega] at u1
    rw [show x₂ m-4+2 = x₂ m-2 by omega] at u2
    rw [show x₂ m-4+3 = x₂ m-1 by omega] at u3
    rcases (h m).words with ⟨a,b,c,d,e,f,g⟩ | ⟨a,b,c,d,e,f,g⟩
    · exact .inl ⟨(g1 0 (by decide)).symm.trans a,(g1 1 (by decide)).symm.trans b,
        (g1 2 (by decide)).symm.trans c,(g1 3 (by decide)).symm.trans d,
        u1.symm.trans e,u2.symm.trans f,u3.symm.trans g⟩
    · exact .inr ⟨(g1 0 (by decide)).symm.trans a,(g1 1 (by decide)).symm.trans b,
        (g1 2 (by decide)).symm.trans c,u0.symm.trans d,
        u1.symm.trans e,u2.symm.trans f,u3.symm.trans g⟩

/-- Late failing sites leave a late gap 1221. -/
lemma some_gap (A : ¬ Supply 3 3) (R : Rows Strong B) (G : Good Strong M)
    (bad : ∀ N, ∃ x ≥ N, ¬ Strong x (x+1)) (K : ℕ) : ∃ c ≥ K, V M c ∧ IsD c := by
  obtain ⟨Z,hZ⟩ := bad_inside A R G 1
  obtain ⟨Y,hY⟩ := V.at_fail G
  obtain ⟨x,lx,f⟩ := bad (Z+Y+K+4)
  obtain ⟨y,l1,_,g⟩ := hZ x (x+1) (by omega) (Nat.le_succ _) le_rfl f
  obtain ⟨e,v,i1,i2⟩ := hY y (by omega) g
  by_cases d : IsD e
  · exact ⟨e,by omega,v,d⟩
  · exact ⟨right e,by have := right_ge e 1; change e ≤ right e at this; omega,v.next G,v.other G d⟩

/-- The three points forced by arbitrarily late failing sites. -/
theorem three_points (R : Rows Strong B) (bad : ∀ N, ∃ x ≥ N, ¬ Strong x (x+1)) :
    ∃ z p q, Triple z p q := by
  have A : ¬ Supply 3 3 := fun s => by
    obtain ⟨Z,hZ⟩ := all_late s 1
    obtain ⟨x,l,f⟩ := bad Z
    exact f (hZ _ _ l (Nat.le_succ _) le_rfl)
  obtain ⟨M,G⟩ := good A sup_strong R
  obtain ⟨c,l,v,d⟩ := some_gap A R G bad 5
  choose x y x₁ y₁ x₂ y₂ h using fun m => level G A v d l (m+4)
  exact ⟨_,_,_,triple_of_levels h⟩

/-- Contrapositive: with no triple, all late sites and cuts have strong supply. -/
theorem all_sites (R : Rows Strong B) (no : ¬ ∃ z p q, Triple z p q) :
    ∃ N, ∀ x ≥ N, Strong x (x+1) ∧ Strong x x ∧ Strong (P (P x)) (P (P x)) := by
  have h : ∃ N, ∀ x ≥ N, Strong x (x+1) := by
    by_contra! bad
    exact no (three_points R bad)
  obtain ⟨N,hN⟩ := h
  have cut : ∀ x ≥ N, Strong x x := fun x l => Strong.sub (hN x l) le_rfl le_rfl (Nat.le_succ x)
  exact ⟨N,fun x l => ⟨hN x l,cut x l,cut _ (l.trans ((le_P x).trans (le_P _)))⟩⟩

section
variable {z p q : ℤ → Bool}
lemma Triple.distinct (h : Triple z p q) : z ≠ p ∧ z ≠ q ∧ p ≠ q := by
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have := h.mid.1
    rw [e] at this
    rcases h.words with w | w <;> rw [w.1] at this <;> cases this
  · have := h.mid.2.2.2
    rw [e] at this
    rcases h.words with w | w
    · rw [w.2.2.2.2.2.2] at this; cases this
    · rw [w.2.2.2.2.2.2] at this; cases this
  · subst e
    rcases h.words with w | w
    · have := w.2.2.1; rw [w.2.2.2.2.2.1] at this; cases this
    · have := w.2.1; rw [w.2.2.2.2.1] at this; cases this

/-- Agreement of a row with a moved or exchanged copy on a left half-line is trivial. -/
lemma left_tail {x : ℤ → Bool} (hx : x ∈ FC.Yh) {n : ℤ} (s : Bool) (N : ℤ)
    (h : ∀ i < N, x i = (s ^^ x (i+n))) : n = 0 ∧ s = false := by
  have X := FC.InX_of_mem_Yh hx
  have n0 : n = 0 := by
    by_contra ne
    refine FC.no_left_period X (2*n.natAbs) (by omega) (N-1-2*n.natAbs) fun i hi => ?_
    have two : ∀ i, i < N → i+n < N → x (i+n+n) = x i := fun i a b => by
      rw [h i a,h _ b]; cases s <;> cases x (i+n+n) <;> rfl
    rcases lt_or_gt_of_ne ne with l | l
    · have := two i (by omega) (by omega)
      rwa [show i+n+n = i-((2*n.natAbs : ℕ) : ℤ) by omega] at this
    · have := two (i-((2*n.natAbs : ℕ) : ℤ)) (by omega) (by omega)
      rw [show i-((2*n.natAbs : ℕ) : ℤ)+n+n = i by omega] at this
      exact this.symm
  refine ⟨n0,?_⟩
  have := h (N-1) (by omega)
  rw [n0,Int.add_zero] at this
  revert this
  cases s <;> cases x (N-1) <;> decide

lemma right_tail {x : ℤ → Bool} (hx : x ∈ FC.Yh) {n : ℤ} (s : Bool) (N : ℤ)
    (h : ∀ i ≥ N, x i = (s ^^ x (i+n))) : n = 0 ∧ s = false := by
  have X := FC.InX_of_mem_Yh hx
  have n0 : n = 0 := by
    by_contra ne
    refine FC.no_right_period (2*n.natAbs) X (by omega) (N+2*n.natAbs) fun i hi => ?_
    have two : ∀ i, N ≤ i → N ≤ i+n → x (i+n+n) = x i := fun i a b => by
      rw [h i a,h _ b]; cases s <;> cases x (i+n+n) <;> rfl
    rcases lt_or_gt_of_ne ne with l | l
    · have := two (i+((2*n.natAbs : ℕ) : ℤ)) (by omega) (by omega)
      rw [show i+((2*n.natAbs : ℕ) : ℤ)+n+n = i by omega] at this
      exact this.symm
    · have := two i (by omega) (by omega)
      rwa [show i+n+n = i+((2*n.natAbs : ℕ) : ℤ) by omega] at this
  refine ⟨n0,?_⟩
  have := h N le_rfl
  rw [n0,Int.add_zero] at this
  revert this
  cases s <;> cases x N <;> decide

/-- z is in the orbit of neither alternative, even up to exchange. -/
theorem Triple.orbits (h : Triple z p q) : ¬ Same z p ∧ ¬ Same z q := by
  obtain ⟨d1,d2,_⟩ := h.distinct
  constructor
  · rintro ⟨n,g | g⟩
    · obtain ⟨rfl,_⟩ := left_tail h.hz.1 (n := n) false 0 fun i hi => by
        rw [Bool.false_xor,← g,h.left i hi]
      exact d1 (funext fun i => by rw [g,Int.add_zero])
    · have := (left_tail h.hz.1 (n := n) true 0 fun i hi => by
        rw [Bool.true_xor,← g,h.left i hi]).2
      cases this
  · rintro ⟨n,g | g⟩
    · obtain ⟨rfl,_⟩ := right_tail h.hz.1 (n := n) false 4 fun i hi => by
        rw [Bool.false_xor,← g,h.right i hi]
      exact d2 (funext fun i => by rw [g,Int.add_zero])
    · have := (right_tail h.hz.1 (n := n) true 4 fun i hi => by
        rw [Bool.true_xor,← g,h.right i hi]).2
      cases this
end

#print axioms three_points
#print axioms all_sites
#print axioms Triple.distinct
#print axioms Triple.orbits
end Kol.Pairs.Orb
