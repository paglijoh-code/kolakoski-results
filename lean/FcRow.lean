import OaBase
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact

/-! results/structure/finite-covers, Sections 1 and 2: the space X_{p,q} of two-sided sequences
over {p,q}, for all 1 ≤ p < q, and its coding by addresses. A letter is a Boolean: `false` stands
for p and `true` for q, and `vl p q` is its value. -/
namespace Kol.Fc
open Kol.Oa (vl vl_pos)

/-- A two-sided sequence of letters. -/
abbrev Row := ℤ → Bool

variable {p q : ℕ} {s s' : ℤ → ℤ} {c c' : Bool} {x x' y y' : Row} {i j k t : ℤ}

/-- The run i of x is the interval [s i, s (i+1)), it has the length y i and the letter c or not c,
by the parity of i. -/
def Dat (p q : ℕ) (s : ℤ → ℤ) (c : Bool) (y x : Row) : Prop :=
  (∀ i, s (i+1) = s i+vl p q (y i)) ∧ ∀ i t, s i ≤ t → t < s (i+1) → x t = (c ^^ i.bodd)

/-- x is an expansion of y: its successive runs have the lengths …, y 0, y 1, …, with either
colouring and any position of the origin. -/
def Exp (p q : ℕ) (y x : Row) : Prop := ∃ s c, Dat p q s c y x

/-- The shift by k places. -/
def sh (k : ℤ) (y : Row) : Row := fun i => y (i+k)

/-- X₀ is the set of all sequences, and X_{h+1} the set of all expansions of members of X_h. -/
def XX (p q : ℕ) : ℕ → Set Row
  | 0 => Set.univ
  | h+1 => {x | ∃ y ∈ XX p q h, Exp p q y x}

/-- The space X_{p,q}, the intersection of all X_h. -/
def X (p q : ℕ) : Set Row := {x | ∀ h, x ∈ XX p q h}

lemma bodd_succ (i : ℤ) : (i+1).bodd = !i.bodd := by simp [Int.bodd_add]

lemma sh_sh (a b : ℤ) (y : Row) : sh a (sh b y) = sh (a+b) y := by
  funext i; simp only [sh]; rw [add_assoc]
lemma sh_zero (y : Row) : sh 0 y = y := by funext i; simp [sh]

/-! ### Run starts -/

lemma gap (h : ∀ i, s i+1 ≤ s (i+1)) (l : i ≤ j) : s i+(j-i) ≤ s j := by
  induction j,l using Int.leInduction with
  | base => omega
  | succ j _ ih => have := h j; omega

lemma idx_mono (h : ∀ i, s i+1 ≤ s (i+1)) (l : s i < s j) : i < j := by
  by_contra g
  have := gap h (not_lt.1 g)
  omega

lemma locate (h : ∀ i, s i+1 ≤ s (i+1)) (t : ℤ) : ∃ i, s i ≤ t ∧ t < s (i+1) := by
  obtain ⟨i,h1,h2⟩ := Int.exists_greatest_of_bdd (P := fun i => s i ≤ t)
    ⟨max 0 (t-s 0),fun i hi => by
      by_contra g
      have := gap h (show 0 ≤ i by omega)
      omega⟩
    ⟨min 0 (t-s 0),by have := gap h (show min 0 (t-s 0) ≤ 0 by omega); omega⟩
  refine ⟨i,h1,?_⟩
  by_contra g
  have := h2 (i+1) (not_lt.1 g)
  omega

lemma idx_unique (h : ∀ i, s i+1 ≤ s (i+1)) (h1 : s i ≤ t) (h2 : t < s (i+1)) (h3 : s j ≤ t)
    (h4 : t < s (j+1)) : i = j := by
  have a := idx_mono h (show s i < s (j+1) by omega)
  have b := idx_mono h (show s j < s (i+1) by omega)
  omega

section
variable (hp : 1 ≤ p) (hq : p < q)
include hp hq

lemma Dat.step (h : Dat p q s c y x) (i : ℤ) : s i+1 ≤ s (i+1) := by
  have := vl_pos hp hq (y i)
  rw [h.1]; omega

lemma Dat.at (h : Dat p q s c y x) (i : ℤ) : x (s i) = (c ^^ i.bodd) :=
  h.2 i _ le_rfl (by have := h.step hp hq i; omega)

/-- Two letters at a cut differ. -/
lemma Dat.cut (h : Dat p q s c y x) (i : ℤ) : x (s i-1) ≠ x (s i) := by
  have := h.step hp hq (i-1)
  rw [sub_add_cancel] at this
  rw [h.at hp hq,h.2 (i-1) _ (by omega) (by rw [sub_add_cancel]; omega)]
  have := bodd_succ (i-1)
  rw [sub_add_cancel] at this
  rw [this]
  cases c <;> cases (i-1).bodd <;> simp

omit hp hq in
lemma Dat.mid (h : Dat p q s c y x) (h1 : s i < t) (h2 : t < s (i+1)) : x (t-1) = x t := by
  rw [h.2 i _ (by omega) (by omega),h.2 i t (by omega) h2]

lemma Dat.exists_cut (h : Dat p q s c y x) (g : x (t-1) ≠ x t) : ∃ i, s i = t := by
  obtain ⟨i,h1,h2⟩ := locate (h.step hp hq) t
  rcases h1.lt_or_eq with l | e
  · exact absurd (h.mid l h2) g
  · exact ⟨i,e⟩

/-- The cuts of a sequence are determined up to the numbering. -/
lemma Dat.cuts (h : Dat p q s c y x) (h' : Dat p q s' c' y' x) (e : s' 0 = s k) (i : ℤ) :
    s' i = s (i+k) := by
  have fw {i j : ℤ} (e : s' i = s j) : s' (i+1) = s (j+1) := by
    have a := h.step hp hq j
    have b := h'.step hp hq i
    rcases lt_trichotomy (s' (i+1)) (s (j+1)) with l | l | l
    · exact absurd (h.mid (i := j) (by omega) l) (h'.cut hp hq _)
    · exact l
    · exact absurd (h'.mid (i := i) (by omega) l) (h.cut hp hq _)
  have bw {i j : ℤ} (e : s' (i+1) = s (j+1)) : s' i = s j := by
    have a := h.step hp hq j
    have b := h'.step hp hq i
    rcases lt_trichotomy (s' i) (s j) with l | l | l
    · exact absurd (h'.mid (i := i) l (by omega)) (h.cut hp hq _)
    · exact l
    · exact absurd (h.mid (i := j) l (by omega)) (h'.cut hp hq _)
  induction i using Int.induction_on with
  | zero => rw [e,zero_add]
  | succ i ih => rw [fw ih,add_right_comm]
  | pred i ih => exact bw (by rw [sub_add_cancel,ih]; congr 1; ring)

omit hp in
lemma Dat.lengths (h : Dat p q s c y x) (h' : Dat p q s' c' y' x') (e : ∀ i, s' i = s (i+k)) :
    y' = sh k y := by
  funext i
  have a := h.1 (i+k)
  have b := h'.1 i
  rw [e,e,add_right_comm] at b
  exact Kol.Oa.vl_inj hq (by change vl p q (y' i) = vl p q (y (i+k)); omega)

/-- **The run lengths** of a sequence are unique up to a shift. -/
theorem Exp.unique (h : Exp p q y x) (h' : Exp p q y' x) : ∃ k, y' = sh k y := by
  obtain ⟨s,c,h⟩ := h
  obtain ⟨s',c',h'⟩ := h'
  obtain ⟨k,hk⟩ := h.exists_cut hp hq (h'.cut hp hq 0)
  exact ⟨k,h.lengths hq h' (h.cuts hp hq h' hk.symm)⟩

/-- An expansion is given by its first letter, the place of the origin and the run lengths. -/
lemma Dat.ext (h : Dat p q s c y x) (h' : Dat p q s' c y x') (e : s 0 = s' 0) : x = x' := by
  have E (i : ℤ) : s i = s' i := by
    induction i using Int.induction_on with
    | zero => exact e
    | succ i ih => rw [h.1,h'.1,ih]
    | pred i ih =>
      have a := h.1 (-i-1)
      have b := h'.1 (-i-1)
      rw [sub_add_cancel] at a b
      omega
  funext t
  obtain ⟨i,h1,h2⟩ := locate (h.step hp hq) t
  rw [h.2 i t h1 h2,h'.2 i t (by rwa [← E]) (by rwa [← E])]
end

lemma Dat.shift (h : Dat p q s c y x) (k : ℤ) :
    Dat p q (fun i => s (i+k)) (c ^^ k.bodd) (sh k y) x := by
  refine ⟨fun i => ?_,fun i t h1 h2 => ?_⟩
  · simp only [sh]; rw [add_right_comm,h.1]
  · dsimp only at h1 h2
    rw [add_right_comm] at h2
    rw [h.2 _ t h1 h2,Int.bodd_add]
    cases c <;> cases i.bodd <;> cases k.bodd <;> rfl

lemma Dat.move (h : Dat p q s c y x) (k : ℤ) : Dat p q (fun i => s i-k) c y (sh k x) :=
  ⟨fun i => by dsimp only; rw [h.1]; ring,fun i t h1 h2 => h.2 i _ (by dsimp only at h1; omega) (by dsimp only at h2; omega)⟩

lemma Exp.shift (h : Exp p q y x) (k : ℤ) : Exp p q (sh k y) x := by
  obtain ⟨s,c,h⟩ := h; exact ⟨_,_,h.shift k⟩
lemma Exp.move (h : Exp p q y x) (k : ℤ) : Exp p q y (sh k x) := by
  obtain ⟨s,c,h⟩ := h; exact ⟨_,_,h.move k⟩

lemma XX_sh {h : ℕ} (hx : x ∈ XX p q h) (k : ℤ) : sh k x ∈ XX p q h := by
  cases h with
  | zero => trivial
  | succ h => obtain ⟨y,hy,e⟩ := hx; exact ⟨y,hy,e.move k⟩

/-- X is invariant under the shift. -/
theorem X_sh (hx : x ∈ X p q) (k : ℤ) : sh k x ∈ X p q := fun h => XX_sh (hx h) k

/-- Every expansion of a member of X is in X. -/
theorem X_exp (hy : y ∈ X p q) (h : Exp p q y x) : x ∈ X p q
  | 0 => trivial
  | n+1 => ⟨y,hy n,h⟩

/-- The run lengths of a member of X form a member of X. -/
theorem X_lengths (hp : 1 ≤ p) (hq : p < q) (hx : x ∈ X p q) (h : Exp p q y x) : y ∈ X p q := by
  intro n
  obtain ⟨z,hz,e⟩ := hx (n+1)
  obtain ⟨k,rfl⟩ := e.unique hp hq h
  exact XX_sh hz k

/-! ### The expansion with a given place of the origin -/

/-- The start of run i, if run 0 starts at 0. -/
def st (p q : ℕ) (y : Row) : ℤ → ℤ
  | .ofNat n => ∑ i ∈ Finset.range n, (vl p q (y i) : ℤ)
  | .negSucc n => -∑ i ∈ Finset.range (n+1), (vl p q (y (-(i+1))) : ℤ)

lemma st_zero (y : Row) : st p q y 0 = 0 := rfl
lemma st_succ (y : Row) (i : ℤ) : st p q y (i+1) = st p q y i+vl p q (y i) := by
  rcases i with n | n
  · change ∑ i ∈ Finset.range (n+1), _ = _
    rw [Finset.sum_range_succ]; rfl
  · rcases n with _ | n
    · change (0 : ℤ) = -∑ i ∈ Finset.range 1, _+_
      simp
    · change -∑ i ∈ Finset.range (n+1), _ = -∑ i ∈ Finset.range (n+1+1), _+_
      rw [Finset.sum_range_succ _ (n+1)]
      have : (-(((n+1 : ℕ) : ℤ)+1)) = Int.negSucc (n+1) := by rw [Int.negSucc_eq]
      rw [this]; ring

lemma st_step (hp : 1 ≤ p) (hq : p < q) (y : Row) (i : ℤ) : st p q y i+1 ≤ st p q y (i+1) := by
  have := vl_pos hp hq (y i)
  rw [st_succ]; omega

open Classical in
/-- The number of the run that covers the place t, if run 0 starts at 0. -/
noncomputable def ix (p q : ℕ) (y : Row) (t : ℤ) : ℤ :=
  if h : ∃ i, st p q y i ≤ t ∧ t < st p q y (i+1) then h.choose else 0

/-- The expansion of y in which the origin has the letter c and the offset j in run 0. -/
noncomputable def lf (p q : ℕ) (c : Bool) (j : ℕ) (y : Row) : Row :=
  fun t => c ^^ (ix p q y (t+j)).bodd

section
variable (hp : 1 ≤ p) (hq : p < q)
include hp hq

lemma ix_spec (y : Row) (t : ℤ) : st p q y (ix p q y t) ≤ t ∧ t < st p q y (ix p q y t+1) := by
  have h := locate (st_step hp hq y) t
  unfold ix
  rw [dite_eq_left h]
  exact h.choose_spec

lemma ix_eq (h1 : st p q y i ≤ t) (h2 : t < st p q y (i+1)) : ix p q y t = i :=
  idx_unique (st_step hp hq y) (ix_spec hp hq y t).1 (ix_spec hp hq y t).2 h1 h2

lemma dat_lf (c : Bool) (n : ℕ) (y : Row) :
    Dat p q (fun i => st p q y i-n) c y (lf p q c n y) :=
  ⟨fun i => by dsimp only; rw [st_succ]; ring,fun i t h1 h2 => by
    rw [lf,ix_eq hp hq (i := i) (by dsimp only at h1; omega) (by dsimp only at h2; omega)]⟩

lemma exp_lf (c : Bool) (n : ℕ) (y : Row) : Exp p q y (lf p q c n y) := ⟨_,_,dat_lf hp hq c n y⟩

lemma lf_zero (c : Bool) {n : ℕ} (h : n < vl p q (y 0)) : lf p q c n y 0 = c := by
  rw [lf,ix_eq hp hq (i := 0) (by rw [st_zero]; omega)
    (by rw [st_succ,st_zero]; omega)]
  simp

/-- Every expansion of y is of this form, for a shift of y. -/
lemma Exp.norm (h : Exp p q y x) :
    ∃ k, ∃ n : ℕ, n < vl p q (y k) ∧ x = lf p q (x 0) n (sh k y) := by
  obtain ⟨s,c,h⟩ := h
  obtain ⟨k,h1,h2⟩ := locate (h.step hp hq) 0
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -s k by omega)
  have a := h.1 k
  refine ⟨k,n,by omega,?_⟩
  rw [h.2 k 0 h1 h2]
  refine (h.shift k).ext hp hq (dat_lf hp hq _ n _) ?_
  rw [st_zero,zero_add]; omega

/-- The letter, the offset and the run lengths are determined. -/
lemma lf_inj {n n' : ℕ} (h : n < vl p q (y 0)) (h' : n' < vl p q (y' 0))
    (e : lf p q c n y = lf p q c' n' y') : c = c' ∧ n = n' ∧ y = y' := by
  have e0 := congrFun e 0
  rw [lf_zero hp hq c h,lf_zero hp hq c' h'] at e0
  have d := dat_lf hp hq c n y
  have d' := dat_lf hp hq c' n' y'
  rw [← e] at d'
  obtain ⟨k,hk⟩ := d.exists_cut hp hq (d'.cut hp hq 0)
  have C := d.cuts hp hq d' hk.symm
  have L := d.lengths hq d' C
  have k0 : (0:ℤ) = k := by
    refine idx_unique (d.step hp hq) (t := 0) ?_ ?_ ?_ ?_
    · rw [st_zero]; omega
    · rw [st_succ,st_zero]; omega
    · rw [hk]; rw [st_zero]; omega
    · have := C 1
      rw [add_comm k 1,← this]
      rw [show (1:ℤ) = 0+1 from rfl,st_succ,st_zero]; omega
  subst k0
  refine ⟨e0,?_,by rw [L,sh_zero]⟩
  rw [st_zero,st_zero] at hk
  omega

/-- A member of X is the expansion of a member of X. -/
theorem X_child (hx : x ∈ X p q) :
    ∃ y ∈ X p q, ∃ n : ℕ, n < vl p q (y 0) ∧ x = lf p q (x 0) n y := by
  obtain ⟨y,-,e⟩ := hx 1
  obtain ⟨k,n,h1,h2⟩ := e.norm hp hq
  exact ⟨sh k y,X_sh (X_lengths hp hq hx e) k,n,by simpa [sh] using h1,h2⟩

/-! ### Agreement near the origin -/

/-- If two sequences agree on [-h,h], then their expansions agree on [-h-1,h+1]. -/
lemma lf_agree {h : ℕ} {n : ℕ} (hn : n < vl p q (y 0))
    (e : ∀ i : ℤ, -h ≤ i → i ≤ h → y i = y' i) (h1 : -((h+1 : ℕ) : ℤ) ≤ t) (h2 : t ≤ (h+1 : ℕ)) :
    lf p q c n y t = lf p q c n y' t := by
  have up (i : ℕ) : i ≤ h+1 → st p q y i = st p q y' i := by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => intro l; push_cast; rw [st_succ,st_succ,ih (by omega),e i (by omega) (by omega)]
  have dn (i : ℕ) : i ≤ h → st p q y (-i) = st p q y' (-i) := by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro l
      have a := st_succ (p := p) (q := q) y (-((i+1 : ℕ) : ℤ))
      have b := st_succ (p := p) (q := q) y' (-((i+1 : ℕ) : ℤ))
      rw [show -((i+1 : ℕ) : ℤ)+1 = -i by push_cast; ring,ih (by omega)] at a
      rw [show -((i+1 : ℕ) : ℤ)+1 = -i by push_cast; ring] at b
      rw [e _ (by omega) (by omega)] at a
      omega
  have S (i : ℤ) (i1 : -(h:ℤ) ≤ i) (i2 : i ≤ h+1) : st p q y i = st p q y' i := by
    rcases le_total 0 i with g | g
    · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le g; exact up m (by omega)
    · obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
      obtain rfl : i = -(m:ℤ) := by omega
      exact dn m (by omega)
  have T := st_step hp hq y
  have T' := st_step hp hq y'
  have g1 := gap T (show (0+1:ℤ) ≤ h+1 by omega)
  rw [st_succ,st_zero] at g1
  have g2 := gap T (show -(h:ℤ) ≤ 0 by omega)
  rw [st_zero] at g2
  unfold lf
  obtain ⟨a1,a2⟩ := ix_spec hp hq y (t+n)
  set i := ix p q y (t+n)
  congr 1
  congr 1
  symm
  by_cases c1 : i < -(h:ℤ)
  · have := gap T (show i+1 ≤ -(h:ℤ) by omega)
    have : i = -(h:ℤ)-1 := by omega
    have b := S (-h) le_rfl (by omega)
    have b' := T' i
    rw [this,sub_add_cancel] at b'
    refine ix_eq hp hq (by rw [this]; omega) (by rw [this,sub_add_cancel]; omega)
  by_cases c2 : i ≤ h
  · exact ix_eq hp hq (by rwa [← S i (by omega) (by omega)]) (by rwa [← S _ (by omega) (by omega)])
  · have := gap T (show (h:ℤ)+1 ≤ i by omega)
    have : i = h+1 := by omega
    have b := S (h+1) (by omega) le_rfl
    have b' := T' i
    rw [this] at b'
    exact ix_eq hp hq (by rw [this]; omega) (by rw [this]; omega)
end

end Kol.Fc
#print axioms Kol.Fc.X_lengths
#print axioms Kol.Fc.X_child
#print axioms Kol.Fc.lf_agree
