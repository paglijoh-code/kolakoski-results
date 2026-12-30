import SlStrict
import FinLong
import KolakoskiCore.SwitchRate
import Mathlib.Order.LiminfLimsup

/-! structure/split-lifts, "A test on any infinite sequence of minimal lifts": actual triples,
the patches that a tame path puts into the bands, and the two exclusions. -/
namespace Kol.Sl
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Band
open Kol.FS (Ms)
open Kol.OM (Lg Fr)
open Kol.TT (Xs)
open Kol.Strips (Split)
open Filter

variable {a d : ℕ}

/-! ### The minimum length of an expanded triple on the tail -/

/-- `m_i = liminf P^i(x+3)-P^i(x)`. -/
noncomputable def mm (i : ℕ) : ℕ := liminf (fun x => P^[i] (x+3)-P^[i] x) atTop

lemma iter_le (i x n : ℕ) : P^[i] (x+n) ≤ P^[i] x+2^i*n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    have a := P_sub_le (P_iter_mono i (Nat.le_add_right x n))
    have b := P_mono (P_iter_mono i (Nat.le_add_right x n))
    have : 2*(P^[i] (x+n)-P^[i] x) ≤ 2*(2^i*n) := by omega
    have c : 2*(2^i*n) = 2^i*2*n := by ring
    omega

lemma mm_bdd (i : ℕ) : IsBoundedUnder (· ≤ ·) atTop fun x => P^[i] (x+3)-P^[i] x :=
  ⟨2^i*3,eventually_map.2 (.of_forall fun x => by have := iter_le i x 3; omega)⟩

/-- All late triples have at least this length. -/
lemma mm_late (i : ℕ) : ∃ N, ∀ x ≥ N, mm i ≤ P^[i] (x+3)-P^[i] x := by
  rcases Nat.eq_zero_or_pos (mm i) with h | h
  · exact ⟨0,fun _ _ => h ▸ Nat.zero_le _⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (eventually_lt_of_lt_liminf (show mm i-1 < mm i by omega) (isBoundedUnder_of ⟨0,fun _ => Nat.zero_le _⟩))
  exact ⟨N,fun x hx => by have := hN x hx; omega⟩

/-- The value is attained arbitrarily late. -/
lemma mm_attained (i N : ℕ) : ∃ x ≥ N, P^[i] (x+3)-P^[i] x = mm i := by
  by_contra c
  push Not at c
  obtain ⟨M,hM⟩ := mm_late i
  have : mm i+1 ≤ mm i := le_liminf_of_le (mm_bdd i).isCoboundedUnder_ge
    (eventually_atTop.2 ⟨N+M,fun x hx => by
      have := c x (by omega)
      have := hM x (by omega)
      omega⟩)
  omega

lemma mm_add (i k : ℕ) : mm (i+k) ≤ 2^k*mm i := by
  obtain ⟨N,h⟩ := mm_late (i+k)
  obtain ⟨x,hx,e⟩ := mm_attained i N
  have a := h x hx
  rw [Nat.add_comm i k,Function.iterate_add_apply,Function.iterate_add_apply] at a
  have b := iter_le k (P^[i] x) (P^[i] (x+3)-P^[i] x)
  rw [Nat.add_sub_cancel' (P_iter_mono i (Nat.le_add_right x 3)),e] at b
  rw [Nat.add_comm i k]
  omega

lemma expand (i x : ℕ) : 4*(P^[i] (x+3)-P^[i] x) ≤ 3*(P^[i+1] (x+3)-P^[i+1] x)+2 := by
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact P_growth (P_iter_mono i (Nat.le_add_right x 3))

lemma mm_step (i : ℕ) : 4*mm i ≤ 3*mm (i+1)+2 := by
  obtain ⟨N,h⟩ := mm_late i
  obtain ⟨x,hx,e⟩ := mm_attained (i+1) N
  have := h x hx
  have := expand i x
  omega

lemma mm_zero : mm 0 = 3 := by
  obtain ⟨x,-,e⟩ := mm_attained 0 0
  simpa using e.symm

/-- `m_i ≥ 2+(4/3)^i`. -/
theorem mm_ge (i : ℕ) : 2+(4/3:ℝ)^i ≤ mm i := by
  induction i with
  | zero => rw [mm_zero]; norm_num
  | succ i ih =>
    have : (4*mm i:ℝ) ≤ 3*mm (i+1)+2 := by exact_mod_cast mm_step i
    rw [pow_succ]; linarith

lemma mm_two (i : ℕ) : 2 ≤ mm i := by
  have := mm_ge i
  have p : (0:ℝ) < (4/3)^i := by positivity
  have : (2:ℝ) ≤ mm i := by linarith
  exact_mod_cast this

lemma mm_mono : Monotone mm := monotone_nat_of_le_succ fun i => by
  have := mm_step i; have := mm_two i; omega

/-! ### Copies of a band made by a split -/

/-- Equal words with equal histories have equal actual expansions. -/
lemma run (i : ℕ) : ∀ {x z x' z' : ℕ}, x ≤ z → x' ≤ z' → seg x z = seg x' z' → phs i x = phs i x' →
    seg (P^[i] x) (P^[i] z) = seg (P^[i] x') (P^[i] z') := by
  induction i with
  | zero => exact fun _ _ w _ => w
  | succ i ih =>
    intro x z x' z' h h' w b
    rw [phs_succ,phs_succ,List.cons.injEq] at b
    simp only [Function.iterate_succ_apply]
    exact ih (P_mono h) (P_mono h') (by rw [← E_seg h,← E_seg h',b.1,w]) b.2

/-- A high split moves a fixed band arbitrarily late, keeping the unspent bits. -/
theorem copy (ha : 3 ≤ a) (j N : ℕ) : ∃ T ≥ j, ∀ t ≥ T, Ht a d t →
    ∃ e ≥ N, Sh (t-j) (L a j) (R a d j) e := by
  obtain ⟨T,hT⟩ := split_late (L a j) N
  refine ⟨T+j,by omega,fun t ht h => ?_⟩
  obtain ⟨D,D0,w,s⟩ := h
  have e : t = t-j+j := by omega
  rw [e] at s
  obtain ⟨u,su,-,l⟩ := lift (m := t-j) (n := j) ha (Nat.le_add_right a d) ⟨D0,w,s.1⟩
  refine ⟨u,hT (t-j) (by omega) u ?_,Sh.ofShift su⟩
  rw [show L a j+u = left^[j] (a+D) from l a le_rfl (Nat.le_add_right a d)]
  exact padSplits ha (by omega) s

/-- The odd copy of the band at its own height, inside another band. -/
theorem odd_copy (ha : 3 ≤ a) (gr : Growing a d) : ∃ T, ∀ t ≥ T, Ht a d t → ∃ b e,
    seg (L a t) (R a d t) = seg (L a t+e) (R a d t+e) ∧ (L a t).bodd ≠ (L a t+e).bodd ∧
      L a (b+t) ≤ L a t+e ∧ R a d t+e ≤ R a d (b+t) := by
  obtain ⟨N,hN⟩ := cover ha gr d
  obtain ⟨T,hT⟩ := split_late a N
  refine ⟨T,fun t ht ⟨D,D0,w,s⟩ => ?_⟩
  obtain ⟨b,l1,r1⟩ := hN (a+D) (by have := hT t ht D s; omega)
  obtain ⟨e,se,r,l⟩ := lift (m := 0) (n := t) ha (Nat.le_add_right a d)
    ⟨D0,w,by rw [Nat.zero_add]; exact s.1⟩
  have l := l a le_rfl (Nat.le_add_right a d)
  refine ⟨b,e,se.eq,?_,?_,?_⟩
  · rw [show L a t+e = left^[t] (a+D) from l]
    exact Strips.diff (padSplits ha (by omega) (by rw [Nat.zero_add]; exact s))
  · rw [Nat.add_comm b t,Ladd,show L a t+e = left^[t] (a+D) from l]
    exact lm.iterate t l1
  · rw [Nat.add_comm b t,Radd,show R a d t+e = right^[t] (a+d+D) from r]
    exact rm.iterate t (by omega)

variable (ha : 3 ≤ a) (gr : Growing a d) (unb : ∀ N, ∃ t ≥ N, Ht a d t)
include ha unb

lemma band_rec {j : ℕ} {W : List Bool} (h : In a d j W) : Band.Rec W := fun N => by
  obtain ⟨c,l,r,w⟩ := h
  obtain ⟨T,-,hT⟩ := copy (d := d) ha j N
  obtain ⟨t,ht,s⟩ := unb T
  obtain ⟨e,he,S⟩ := hT t ht s
  refine ⟨c+e,by omega,?_⟩
  have := (S.inner l (Nat.le_add_right _ _) r).word
  rw [w] at this
  rw [show c+e+W.length = c+W.length+e by omega]
  exact this.symm

/-- Triples inside any band have the full actual length. -/
theorem triple {j x : ℕ} (l : L a j ≤ x) (r : x+3 ≤ R a d j) (i : ℕ) :
    mm i ≤ P^[i] (x+3)-P^[i] x := by
  obtain ⟨N,hN⟩ := mm_late i
  obtain ⟨T,_,hT⟩ := copy (d := d) ha j N
  obtain ⟨t,ht,s⟩ := unb (T+i)
  obtain ⟨e,he,S⟩ := hT t (by omega) s
  have S := S.inner l (Nat.le_add_right x 3) r
  have b := congrArg (List.take i) S.bits
  rw [phs_take (by omega),phs_take (by omega)] at b
  have q := congrArg List.length (run i (Nat.le_add_right x 3) (by omega) S.word b)
  rw [length_seg,length_seg] at q
  rw [q,show x+3+e = x+e+3 by omega]
  exact hN _ (by omega)

theorem triples {j x : ℕ} (n : ℕ) (l : L a j ≤ x) (r : x+3*n ≤ R a d j) (i : ℕ) :
    n*mm i ≤ P^[i] (x+3*n)-P^[i] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (by omega)
    have t := triple ha unb (j := j) (x := x+3*n) (by omega) (by omega) i
    have := P_iter_mono i (Nat.le_add_right x (3*n))
    have := P_iter_mono i (Nat.le_add_right (x+3*n) 3)
    rw [show x+3*(n+1) = x+3*n+3 by ring,Nat.succ_mul]
    omega

omit ha unb in
lemma inside {j x z : ℕ} (l : L a j ≤ x) (r : z ≤ R a d j) (i : ℕ) :
    L a (j+i) ≤ P^[i] x ∧ P^[i] z ≤ R a d (j+i) := by
  induction i with
  | zero => exact ⟨l,r⟩
  | succ i ih =>
    rw [← Nat.add_assoc,Ls,Rs,Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := P_mono ih.1
    have := P_mono ih.2
    unfold left right
    omega

omit ha unb in
/-- One of the two expansions of a word is in the lift. -/
lemma next {A : Ms FC.Yh} {u v : ℕ} (l : u ≤ v) (h : seg u v ∈ Lg (D A).1) :
    seg (P u) (P v) ∈ Lg A.1 ∨ DZ.cw (seg (P u) (P v)) ∈ Lg A.1 := by
  obtain ⟨c,hc⟩ := lg_der.1 h
  have e := DZ.Lg_infix (FS.E_in_Fr c _) hc
  rw [← E_seg l]
  by_cases p : c = u.bodd
  · exact .inl (p ▸ e)
  · right
    rw [show DZ.cw (E u.bodd (seg u v)) = E (!u.bodd) (seg u v) by rw [DZ.cw,← E_not_map]]
    rwa [show (!u.bodd) = c by revert p; cases c <;> cases u.bodd <;> simp]

/-! ### Tame paths -/

open scoped Classical in
/-- `r_h`: zero at a free index, otherwise the supremum of the lengths of words whose exchange
occurs arbitrarily late. -/
noncomputable def rr (A : Ms FC.Yh) : ℕ∞ :=
  if Self A then 0 else ⨆ W ∈ {W : List Bool | W ∈ Lg A.1 ∧ Band.Rec (DZ.cw W)}, (W.length : ℕ∞)

/-- `r_i = O(m_i)` along the path, from `h₀` on. -/
def Tame (Y : ℕ → Ms FC.Yh) (M h₀ : ℕ) := ∀ i ≥ h₀, rr (Y i) ≤ (M*mm i : ℕ)

omit ha unb in
lemma Tame.le {Y : ℕ → Ms FC.Yh} {M h₀ i : ℕ} (T : Tame Y M h₀) (hi : h₀ ≤ i)
    (s : ¬ Self (Y i)) {W : List Bool} (h : W ∈ Lg (Y i).1) (r : Band.Rec (DZ.cw W)) :
    W.length ≤ M*mm i := by
  have := T i hi
  rw [rr,ite_eq_right s] at this
  exact_mod_cast (le_iSup₂ (f := fun (W : List Bool)
    (_ : W ∈ {W : List Bool | W ∈ Lg (Y i).1 ∧ Band.Rec (DZ.cw W)}) => (W.length:ℕ∞)) W ⟨h,r⟩).trans this

/-- A word of length `n` of `Y_s` placed at `x` in the band of age `j`. -/
structure Pat (Y : ℕ → Ms FC.Yh) (a d n s j x : ℕ) : Prop where
  lo : L a j ≤ x
  hi : x+n ≤ R a d j
  mem : seg x (x+n) ∈ Lg (Y s).1

variable {Y : ℕ → Ms FC.Yh} (dY : ∀ h, D (Y (h+1)) = Y h) {M h₀ : ℕ} (T : Tame Y M h₀)
include dY T

/-- A long patch keeps its phase under every actual expansion. -/
theorem Pat.grow {n s j x : ℕ} (hs : h₀ ≤ s) (big : M*2^s < n/3) (p : Pat Y a d n s j x) (i : ℕ) :
    seg (P^[i] x) (P^[i] (x+n)) ∈ Lg (Y (s+i)).1 := by
  induction i with
  | zero => exact p.mem
  | succ i ih =>
    have le := P_iter_mono i (Nat.le_add_right x n)
    rw [← dY] at ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← Nat.add_assoc]
    refine (next le ih).elim id fun q => ?_
    by_cases f : Self (Y (s+i+1))
    · have := FS.Lg_flip.2 (show DZ.cw (DZ.cw (DZ.cw (seg (P (P^[i] x)) (P (P^[i] (x+n)))))) ∈ _ by
        rw [DZ.cw_cw]; exact q)
      rw [DZ.cw_cw,show FS.flip (Y (s+i+1)).1 = _ from f] at this
      exact this
    · exfalso
      have ins := inside p.lo p.hi (i+1)
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at ins
      have l' := P_mono le
      have r := T.le (by omega) f q (by
        rw [DZ.cw_cw]
        exact band_rec ha unb (j := j+(i+1)) ⟨_,ins.1,by rw [length_seg]; omega,
          by rw [length_seg]; congr 1; omega⟩)
      rw [DZ.length_cw,length_seg] at r
      have t := triples ha unb (n/3) p.lo (by have := p.hi; omega) (i+1)
      have m := P_iter_mono (i+1) (show x+3*(n/3) ≤ x+n by omega)
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at t m
      have b := mm_add (i+1) s
      rw [show i+1+s = s+i+1 by omega] at b
      have c : M*mm (s+i+1) ≤ M*2^s*mm (i+1) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left M b
      have e : (M*2^s)*mm (i+1) < (n/3)*mm (i+1) :=
        Nat.mul_lt_mul_of_pos_right big (by have := mm_two (i+1); omega)
      omega

include gr
/-- At every high split of the seed the target phase of a long patch is free. -/
theorem free_target : ∃ T₀, ∀ t ≥ T₀, Ht a d t → ∀ {n s j x : ℕ}, h₀ ≤ s → M*2^s < n/3 →
    Pat Y a d n s j x → j ≤ t → Self (Y (s+(t-j)+1)) := by
  obtain ⟨T₀,hT⟩ := odd_copy (d := d) ha gr
  refine ⟨T₀,fun t ht h n s j x hs big p jt => ?_⟩
  by_contra f
  obtain ⟨b,e,w,od,l,r⟩ := hT t ht h
  have g := p.grow ha unb dY T hs big (t-j+1)
  have ins := inside p.lo p.hi (t-j)
  rw [show j+(t-j) = t by omega] at ins
  have le := P_iter_mono (t-j) (Nat.le_add_right x n)
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← Nat.add_assoc] at g
  set u := P^[t-j] x with hu
  set v := P^[t-j] (x+n) with hv
  have S : Sh 0 (L a t) (R a d t) e := ⟨w,rfl⟩
  have wu := (S.inner ins.1 le ins.2).word
  have bu : (!u.bodd) = (u+e).bodd := by
    have c := (cross w ins.1 (le.trans ins.2) 1).not.1 (by simpa [phs] using od)
    have : u.bodd ≠ (u+e).bodd := by simpa [phs] using c
    revert this; cases u.bodd <;> cases (u+e).bodd <;> simp
  have cw : DZ.cw (seg (P u) (P v)) = seg (P (u+e)) (P (v+e)) := by
    rw [← E_seg le,← E_seg (by omega : u+e ≤ v+e),← wu,← bu,DZ.cw,← E_not_map]
  have in2 := inside (l.trans (Nat.add_le_add_right ins.1 e))
    ((Nat.add_le_add_right ins.2 e).trans r) 1
  simp only [Function.iterate_one] at in2
  have m2 := P_mono (by omega : u+e ≤ v+e)
  have rr := T.le (by omega) f g (by
    rw [cw]
    exact band_rec ha unb (j := b+t+1) ⟨_,in2.1,by rw [length_seg]; omega,
      by rw [length_seg]; congr 1; omega⟩)
  rw [length_seg] at rr
  have t3 := triples ha unb (n/3) p.lo (by have := p.hi; omega) (t-j+1)
  have m := P_iter_mono (t-j+1) (show x+3*(n/3) ≤ x+n by omega)
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at t3 m
  rw [← hu] at t3
  rw [← hv] at m
  have b := mm_add (t-j+1) s
  rw [show t-j+1+s = s+(t-j)+1 by omega] at b
  have c : M*mm (s+(t-j)+1) ≤ M*2^s*mm (t-j+1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left M b
  have e' : (M*2^s)*mm (t-j+1) < (n/3)*mm (t-j+1) :=
    Nat.mul_lt_mul_of_pos_right big (by have := mm_two (t-j+1); omega)
  omega

variable (o : FC.Yh ≠ Xs)
include o

/-- Neighbouring phases do not share a band. -/
theorem no_share {n s j x y : ℕ} (hs : h₀ ≤ s) (big : M*2^(s+1) < n/3)
    (p : Pat Y a d n s j x) (q : Pat Y a d n (s+1) j y) : False := by
  obtain ⟨T₀,h⟩ := free_target ha gr unb dY T
  obtain ⟨t,ht,S⟩ := unb (T₀+j)
  have b : M*2^s < n/3 := lt_of_le_of_lt
    (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) (Nat.le_succ s))) big
  have a := h t (by omega) S hs b p (by omega)
  have b := h t (by omega) S (by omega) big q (by omega)
  rw [show s+1+(t-j)+1 = s+(t-j)+1+1 by omega] at b
  exact FS.no_two o _ b
    ((congrArg (fun A : Ms FC.Yh => FS.flip A.1 = A.1) (dY (s+(t-j)+1))).mpr a)

/-- One phase does not occupy consecutive ages. -/
theorem no_consecutive {n s j x y : ℕ} (hs : h₀ ≤ s) (big : M*2^s < n/3)
    (p : Pat Y a d n s j x) (q : Pat Y a d n s (j+1) y) : False := by
  obtain ⟨T₀,h⟩ := free_target ha gr unb dY T
  obtain ⟨t,ht,S⟩ := unb (T₀+j+1)
  have a := h t (by omega) S hs big p (by omega)
  have b := h t (by omega) S hs big q (by omega)
  rw [show s+(t-j)+1 = s+(t-(j+1))+1+1 by omega] at a
  exact FS.no_two o _ a
    ((congrArg (fun A : Ms FC.Yh => FS.flip A.1 = A.1) (dY (s+(t-(j+1))+1))).mpr b)

/-- A band containing a patch is unique. -/
theorem unique_band {n s j j' x : ℕ} (hs : h₀ ≤ s) (big : M*2^s < n/3)
    (p : Pat Y a d n s j x) (q : Pat Y a d n s j' x) : j = j' := by
  have key : ∀ j j', j < j' → Pat Y a d n s j x → Pat Y a d n s j' x → False :=
    fun j j' l p q => no_consecutive ha gr unb dY T o hs big p
      (⟨(Lmono ha l).trans q.lo,p.hi.trans (Rmono a d (Nat.le_succ j)),p.mem⟩ : Pat Y a d n s (j+1) x)
  rcases lt_trichotomy j j' with l | l | l
  · exact (key _ _ l p q).elim
  · exact l
  · exact (key _ _ l q p).elim

/-- **First exclusion.** No recurrent word contains long words of two neighbouring phases. -/
theorem no_common {n s : ℕ} (hs : h₀ ≤ s) (big : M*2^(s+1) < n/3) :
    ¬ ∃ W, Band.Rec W ∧ (∃ V, V <:+: W ∧ V.length = n ∧ V ∈ Lg (Y s).1) ∧
      ∃ V, V <:+: W ∧ V.length = n ∧ V ∈ Lg (Y (s+1)).1 := by
  rintro ⟨W,rec,⟨V,f,l,m⟩,V',f',l',m'⟩
  obtain ⟨N,hN⟩ := cover ha gr W.length
  obtain ⟨c,hc,w⟩ := rec N
  obtain ⟨j,lo,hi⟩ := hN c hc
  obtain ⟨x,h1,h2,h3⟩ := sub_at w f
  obtain ⟨y,k1,k2,k3⟩ := sub_at w f'
  subst l
  refine no_share ha gr unb dY T o hs big (j := j) (x := x) (y := y)
    ⟨by omega,by omega,by rwa [h3]⟩ ⟨by omega,by omega,?_⟩
  rw [← l',k3]
  exact m'

/-- The hull is not transitive. -/
theorem not_transitive : ¬ ∀ u ∈ Lg FC.Yh, ∀ v ∈ Lg FC.Yh, ∃ w ∈ Lg FC.Yh, u <:+: w ∧ v <:+: w := by
  intro tr
  let n := 3*(M*2^(h₀+1)+1)
  have get (A : Ms FC.Yh) : ∃ V ∈ Lg A.1, V.length = n := by
    obtain ⟨x,hx⟩ := A.2.2.ne
    exact ⟨TT.wd x 0 n,⟨x,hx,0,by rw [TT.length_wd]⟩,TT.length_wd ..⟩
  obtain ⟨V,hV,l⟩ := get (Y h₀)
  obtain ⟨V',hV',l'⟩ := get (Y (h₀+1))
  have up (A : Ms FC.Yh) {V : List Bool} (h : V ∈ Lg A.1) : V ∈ Lg FC.Yh :=
    let ⟨x,hx,e⟩ := h; ⟨x,A.2.1 hx,e⟩
  obtain ⟨W,hW,f,f'⟩ := tr V (up _ hV) V' (up _ hV')
  exact no_common ha gr unb dY T o (s := h₀) (n := n) le_rfl (by omega)
    ⟨W,fun N => FS.late_word hW N,⟨V,f,l,hV⟩,V',f',l',hV'⟩

/-- **Second exclusion, first part.** Late occurrences fit exactly one band. -/
theorem unique_late {n s : ℕ} (hs : h₀ ≤ s) (big : M*2^s < n/3) :
    ∃ N, ∀ x ≥ N, seg x (x+n) ∈ Lg (Y s).1 → ∃! j, L a j ≤ x ∧ x+n ≤ R a d j := by
  obtain ⟨N,hN⟩ := cover ha gr n
  refine ⟨N,fun x hx m => ?_⟩
  obtain ⟨j,l,r⟩ := hN x hx
  exact ⟨j,⟨l,r⟩,fun i h => unique_band ha gr unb dY T o hs big ⟨h.1,h.2,m⟩ ⟨l,r,m⟩⟩

omit T in
/-- Under transitivity `r_i/m_i` is unbounded on every path. -/
theorem transitive_unbounded
    (tr : ∀ u ∈ Lg FC.Yh, ∀ v ∈ Lg FC.Yh, ∃ w ∈ Lg FC.Yh, u <:+: w ∧ v <:+: w) (M h₀ : ℕ) :
    ∃ i ≥ h₀, ((M*mm i : ℕ):ℕ∞) < rr (Y i) := by
  by_contra c
  push Not at c
  exact not_transitive ha gr unb dY (M := M) (h₀ := h₀) c o tr

end Kol.Sl
