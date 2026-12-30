import StatRow
import KolakoskiCore.DZCentre
import KolakoskiCore.DZDisc
import Mathlib.Data.ENat.Lattice

/-! stationary-lifts: paths of lifts, exchange thresholds and finite cycles of patches
(results/returns/stationary-lifts). -/
namespace Kol.Stat
open Filter Topology
open Kol.TT (zsh Xs wd IsRS Dz rs NoTri)
open Kol.FG (lf lf_mem Dz_lf lf_Dz)
open Kol.OM (cpl)
open Kol.Band (XR)
variable {a b : ℤ} {c d : Bool} {x x' m n p q r s N R i j : ℕ} {y y' u z : ℤ → Bool}
  {ω ω' : ℕ → ℤ → Bool} {V : List Bool} {W : ℕ → List Bool}

/-- `z` is a lift of `y`: its run lengths are the letters of `y`, and run 0 starts at site 0. -/
def Lift (y z : ℤ → Bool) := NoTri z ∧ IsRS z 0 ∧ Dz z = y

lemma lift_iff (hy : y ∈ Xs) : Lift y z ↔ ∃ c, z = lf c y := by
  constructor
  · rintro ⟨h1,h2,rfl⟩
    exact ⟨z 0,(lf_Dz ⟨LZ.mem_Xs_of_Dz h1 h2 hy,h2,rfl⟩).symm⟩
  · rintro ⟨c,rfl⟩
    exact ⟨lnt hy c,l0 hy c,Dz_lf hy c⟩

/-- A path: rows of the hull, each a lift of the one before. -/
def IsPath (ω : ℕ → ℤ → Bool) := (∀ i, ω i ∈ XR) ∧ ∀ i, Lift (ω i) (ω (i+1))

/-- `V` occurs somewhere in `K`. -/
def Occ (V : List Bool) := ∃ p, seg p (p+V.length) = V

/-- The patch of radius `r`: `r` sites on each side of the marked cut. -/
def patch (r : ℕ) (y : ℤ → Bool) : List Bool := wd y (-r) (2*r)

@[simp] lemma length_patch : (patch r y).length = 2*r := TT.length_wd _ _ _

/-- The least positive radius at which the exchanged patch does not occur arbitrarily late. -/
noncomputable def rX (y : ℤ → Bool) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : 1 ≤ r ∧ ¬ Band.Rec (patch r (cpl y))), (r : ℕ∞)
/-- The least positive radius at which the exchanged patch does not occur at all. -/
noncomputable def rK (y : ℤ → Bool) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : 1 ≤ r ∧ ¬ Occ (patch r (cpl y))), (r : ℕ∞)

lemma patch_sub (h : r ≤ s) : patch r y <:+: patch s y := FG.wd_infix y (by omega) (by omega)

lemma Occ.sub {U : List Bool} (h : Occ V) (f : U <:+: V) : Occ U := by
  obtain ⟨p,w⟩ := h
  obtain ⟨e,_,_,h3⟩ := Band.sub_at w f
  exact ⟨e,h3⟩

lemma occ_of_rec (h : Band.Rec V) : Occ V := by
  obtain ⟨p,_,h⟩ := h 0
  exact ⟨p,h⟩

lemma inf_le (Q : ℕ → Prop) (n : ℕ) :
    (⨅ (r : ℕ) (_ : Q r), (r : ℕ∞)) ≤ n ↔ ∃ r ≤ n, Q r := by
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top n)]
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨r,h,l⟩
    exact ⟨r,by exact_mod_cast (ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mp l,h⟩
  · rintro ⟨r,l,h⟩
    exact ⟨r,h,(ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mpr (by exact_mod_cast l)⟩

lemma rX_le (hn : 1 ≤ n) : rX y ≤ n ↔ ¬ Band.Rec (patch n (cpl y)) := by
  rw [rX,inf_le]
  exact ⟨fun ⟨_,l,_,h⟩ g => h (Band.Rec.sub g (patch_sub l)),fun h => ⟨n,le_rfl,hn,h⟩⟩
lemma rK_le (hn : 1 ≤ n) : rK y ≤ n ↔ ¬ Occ (patch n (cpl y)) := by
  rw [rK,inf_le]
  exact ⟨fun ⟨_,l,_,h⟩ g => h (g.sub (patch_sub l)),fun h => ⟨n,le_rfl,hn,h⟩⟩

theorem rX_le_rK : rX y ≤ rK y :=
  le_iInf₂ fun _ h => (rX_le h.1).mpr fun g => h.2 (occ_of_rec g)

/-- A row outside the hull has a centred patch occurring nowhere in `K`. -/
theorem absent (h : u ∉ XR) : ∃ r ≥ 3, ¬ Occ (patch r u) := by
  rw [XR_iff] at h
  push Not at h
  obtain ⟨s,N,h⟩ := h
  refine ⟨s+N+3,by omega,fun ⟨p,e⟩ => ?_⟩
  rw [length_patch,← KR_wd (x := p+(s+N+3)) (a := -((s+N+3:ℕ):ℤ)) (by push_cast; ring),patch,
    ← agr_cen] at e
  exact h _ (by omega) (e.symm.sub (by omega) (by omega))

lemma rK_fin (h : cpl y ∉ XR) : ∃ r : ℕ, 3 ≤ r ∧ rK y ≤ r := by
  obtain ⟨r,hr,e⟩ := absent h
  exact ⟨r,hr,(rK_le (by omega)).mpr e⟩

lemma rX_out (h : rX y ≤ n) : cpl y ∉ XR := by
  obtain ⟨r,_,_,h⟩ := (inf_le _ n).mp h
  exact fun g => h (g _ _)

/-! ### Growth of agreement along paths -/

/-- The guaranteed radii. -/
def rad (R : ℕ) : ℕ → ℕ
  | 0 => R
  | i+1 => rad R i+rad R i/3

lemma rad_ge (hR : 3 ≤ R) (i : ℕ) : R+i ≤ rad R i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [rad]; omega

lemma grow_cen (hy : y ∈ Xs) (hu : u ∈ Xs) (h : Agr (-(r:ℤ)) r y u) (c) :
    Agr (-((r+r/3:ℕ):ℤ)) (r+r/3:ℕ) (lf c y) (lf c u) := by
  have g := (grow hy hu (by omega) (by omega) h c).2
  have := reach hy c r
  exact g.sub (by omega) (by omega)

lemma lf_cpl (hy : y ∈ Xs) (c) : cpl (lf c y) = lf (!c) y := by
  have h := (lift_iff (z := cpl (lf c y)) hy).mp ⟨nt (FG.cpl_mem_Xs (lf_mem hy c).1),by
    have := l0 hy c
    unfold IsRS at this ⊢
    simpa [cpl] using this,by rw [OM.Dz_cpl,Dz_lf hy]⟩
  obtain ⟨d,h⟩ := h
  have e := congrFun h 0
  rw [lc hy,cpl,lc hy] at e
  rw [h,e]

/-- Two paths that agree on radius `R` stay together when the first obeys the thresholds. -/
theorem follow (h : IsPath ω) (h' : IsPath ω') (hR : 3 ≤ R) (t : ∀ i, rX (ω i) ≤ rad R i)
    (e : Agr (-(R:ℤ)) R (ω 0) (ω' 0)) (i : ℕ) : Agr (-(rad R i:ℤ)) (rad R i) (ω i) (ω' i) := by
  induction i with
  | zero => exact e
  | succ i ih =>
    have y1 := sub_Xs (h.1 i)
    have y2 := sub_Xs (h'.1 i)
    obtain ⟨c,hc⟩ := (lift_iff y1).mp (h.2 i)
    obtain ⟨d,hd⟩ := (lift_iff y2).mp (h'.2 i)
    have g := grow_cen y1 y2 ih d
    rw [← hd] at g
    by_cases o : c = d
    · subst o
      rwa [← hc] at g
    · exfalso
      have cd : d = !c := by cases c <;> cases d <;> simp_all
      have T := t (i+1)
      have ge := rad_ge hR (i+1)
      rw [rX_le (by omega),hc,lf_cpl y1,← cd] at T
      apply T
      have w := agr_cen.mp g
      change Band.Rec (wd _ _ _)
      rw [rad,w]
      exact h'.1 (i+1) _ _

/-! ### Lifts of finite patches -/

/-- The central radius-`R` part of the lift, with first colour `1+c`, of a patch of radius `R`:
the right half expands to the right from the cut and the left half to the left. -/
def liftW (R : ℕ) (c : Bool) (V : List Bool) : List Bool :=
  ((E (!c) (V.take R).reverse).take R).reverse ++ (E c (V.drop R)).take R

lemma take_wd (h : m ≤ n) : (wd y a n).take m = wd y a m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [TT.wd_add]
  exact List.take_left' (TT.length_wd _ _ _)
lemma drop_wd (h : m ≤ n) : (wd y a n).drop m = wd y (a+m) (n-m) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [TT.wd_add,Nat.add_sub_cancel_left]
  exact List.drop_left' (TT.length_wd _ _ _)

theorem patch_lift (hy : y ∈ Xs) (c) (R : ℕ) : patch R (lf c y) = liftW R c (patch R y) := by
  have hN := lnt hy c
  have h0 := l0 hy c
  have n1 := rs_nonpos hy c (a := -R) (by omega)
  have n2 := rs_nonneg hy c (b := R) (by omega)
  have right := TT.wd_rs hN h0 R
  rw [Dz_lf hy,lc hy] at right
  have left := TT.wd_rs (x := zsh (rs (lf c y) (-R)) (lf c y)) (hN.zsh _)
    (by rw [TT.isRS_zsh,zero_add]; exact TT.isRS_rs hN h0 _) R
  rw [TT.Dz_shift hN h0,Dz_lf hy,TT.wd_zsh,TT.wd_zsh,TT.zsh_apply,TT.rs_shift hN h0,neg_add_cancel,
    TT.rs_zero,zero_add,zero_add,zero_sub,TZ.letter_rsZ hN h0,lc hy] at left
  have e := congrArg List.reverse left
  rw [E_reverse,TT.length_wd] at e
  have col : ((c ^^ (-(R:ℤ)).bodd) ^^ !R.bodd) = !c := by
    rw [Int.bodd_neg,Int.bodd_coe]
    cases c <;> cases R.bodd <;> rfl
  rw [col] at e
  rw [liftW,patch,patch,take_wd (by omega),drop_wd (by omega),neg_add_cancel,
    show 2*R-R = R by omega,← e,← right,take_wd (by omega),List.take_reverse,List.reverse_reverse,
    TT.length_wd,drop_wd (by omega),two_mul,TT.wd_add,neg_add_cancel]
  congr 2 <;> omega

lemma liftW_not (R) (c) (V : List Bool) : liftW R (!c) V = (liftW R c V).map (!·) := by
  rw [liftW,liftW,DZ.Ray.E_not' c (V.drop R),DZ.Ray.E_not' (!c)]
  simp only [List.map_append,List.map_reverse,List.map_take]

lemma patch_cpl : patch r (cpl y) = (patch r y).map (!·) := OM.wd_cpl _ _ _

/-! ### Finite cycles -/

/-- A finite cycle of radius-`R` patches as in condition 4. -/
structure Cycle (R p : ℕ) (W : ℕ → List Bool) : Prop where
  big : 3 ≤ R
  pos : 1 ≤ p
  len : ∀ i, (W i).length = 2*R
  per : ∀ i, W (i+p) = W i
  occ : ∃ i, Occ (W i)
  no : ∀ i, ¬ Occ ((W i).map (!·))
  step : ∀ i, ∃ c, W (i+1) = liftW R c (W i)

/-- `W` occurs in `K` with its central cut at `x`. -/
def At (R x : ℕ) (V : List Bool) := R ≤ x ∧ seg (x-R) (x+R) = V

lemma at_iff (h : R ≤ x) : At R x V ↔ patch R (KR x) = V := by
  rw [At,patch,KR_wd (t := x-R) (by omega),show x-R+2*R = x+R by omega]
  exact ⟨fun h => h.2,fun e => ⟨h,e⟩⟩

lemma At.occ (h : At R x V) (l : V.length = 2*R) : Occ V := by
  refine ⟨x-R,?_⟩
  have := h.1
  rw [l,show x-R+2*R = x+R by omega]
  exact h.2

lemma P_gt (h : 3 ≤ x) : x+1 ≤ P x := DZ.Ray.le_P_two (by omega)

/-- The forced colour of the step from `W i`. -/
def bit (R : ℕ) (W : ℕ → List Bool) (i : ℕ) : Bool := decide (W (i+1) = liftW R true (W i))

lemma Cycle.next (C : Cycle R p W) (h : At R x (W i)) :
    x.bodd = bit R W i ∧ At R (P x) (W (i+1)) := by
  have hx := h.1
  have hP : R ≤ P x := hx.trans (le_P x)
  have e : patch R (KR (P x)) = liftW R x.bodd (W i) := by
    rw [← lf_KR,patch_lift (KR_mem x),(at_iff hx).mp h]
  have key (c : Bool) (hc : W (i+1) = liftW R c (W i)) : x.bodd = c := by
    by_contra o
    have o : x.bodd = !c := by cases c <;> cases g : x.bodd <;> simp_all
    rw [o,liftW_not,← hc] at e
    exact C.no (i+1) (((at_iff hP).mpr e).occ (by rw [List.length_map,C.len]))
  obtain ⟨c,hc⟩ := C.step i
  have k := key c hc
  refine ⟨?_,(at_iff hP).mpr (by rw [e,k,hc])⟩
  rw [bit]
  by_cases t : W (i+1) = liftW R true (W i)
  · rw [key true t,decide_eq_true t]
  · rw [decide_eq_false t,k]
    cases c
    · rfl
    · exact absurd hc t

lemma Cycle.iter (C : Cycle R p W) (h : At R x (W i)) (n : ℕ) : At R (P^[n] x) (W (i+n)) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact (C.next ih).2

/-- All occurrences of a patch of the cycle have the same whole history. -/
theorem Cycle.history (C : Cycle R p W) (h : At R x (W i)) (n : ℕ) :
    (P^[n] x).bodd = bit R W (i+n) := (C.next (C.iter h n)).1

theorem Cycle.bit_per (C : Cycle R p W) (i : ℕ) : bit R W (i+p) = bit R W i := by
  rw [bit,bit,C.per,show i+p+1 = i+1+p by ring,C.per]

lemma per_mul {α : Type*} {f : ℕ → α} (h : ∀ i, f (i+p) = f i) (i n : ℕ) : f (i+p*n) = f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

lemma iter_gt (h : 3 ≤ x) (n : ℕ) : x+n ≤ P^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := P_gt (x := P^[n] x) (by omega)
    omega

/-- Each patch of the cycle occurs arbitrarily late. -/
theorem Cycle.late (C : Cycle R p W) (i N : ℕ) : ∃ x ≥ N, At R x (W i) := by
  obtain ⟨j,t,ht⟩ := C.occ
  have h : At R (t+R) (W j) := ⟨by omega,by
    rw [C.len] at ht
    rwa [Nat.add_sub_cancel,show t+R+R = t+2*R by ring]⟩
  have pp : j+N ≤ p*(j+N) := Nat.le_mul_of_pos_left _ C.pos
  have g := C.iter h (i+p*(j+N)-j)
  rw [show j+(i+p*(j+N)-j) = i+p*(j+N) by omega,per_mul C.per] at g
  have := iter_gt (x := t+R) (by have := C.big; omega) (i+p*(j+N)-j)
  exact ⟨_,by omega,g⟩

/-! ### Periodic paths and cycles -/

/-- Condition 3: a periodic path whose exchanged rows all lie outside the hull. -/
def Periodic (p : ℕ) (ω : ℕ → ℤ → Bool) := 1 ≤ p ∧ IsPath ω ∧ ∀ i, ω (i+p) = ω i

lemma per_mod {α : Type*} {f : ℕ → α} (h : ∀ i, f (i+p) = f i) (i : ℕ) : f i = f (i%p) := by
  conv_lhs => rw [← Nat.mod_add_div i p]
  exact per_mul h _ _

/-- 3 gives 4. -/
theorem cycle_of_path (h : Periodic p ω) (o : ∀ i, cpl (ω i) ∉ XR) :
    ∃ R, Cycle R p fun i => patch R (ω i) := by
  choose r r3 hr using fun i => absent (o i)
  let R := (Finset.range p).sup r+3
  refine ⟨R,by omega,h.1,fun i => length_patch,fun i => by rw [h.2.2],⟨0,?_⟩,fun i g => ?_,
    fun i => ?_⟩
  · exact occ_of_rec (h.2.1.1 0 _ _)
  · rw [← patch_cpl,per_mod h.2.2 i] at g
    have := Finset.le_sup (f := r) (Finset.mem_range.mpr (Nat.mod_lt i h.1))
    exact hr (i%p) (g.sub (patch_sub (by omega)))
  · obtain ⟨c,hc⟩ := (lift_iff (sub_Xs (h.2.1.1 i))).mp (h.2.1.2 i)
    exact ⟨c,by rw [hc,patch_lift (sub_Xs (h.2.1.1 i))]⟩

lemma near_nhds (ω : ℕ → ℤ → Bool) (m s : ℕ) :
    {w : ℕ → ℤ → Bool | ∀ i ≤ m, Agr (-(s:ℤ)) s (ω i) (w i)} ∈ 𝓝 ω := by
  have h : ∀ i ∈ Finset.range (m+1), ∀ j ∈ Finset.Ico (-(s:ℤ)) s,
      {w : ℕ → ℤ → Bool | w i j = ω i j} ∈ 𝓝 ω := fun i _ j _ =>
    (continuous_apply_apply i j).continuousAt.preimage_mem_nhds
      ((isOpen_discrete {ω i j}).mem_nhds rfl)
  have g := (biInter_finset_mem _).mpr fun i hi => (biInter_finset_mem _).mpr (h i hi)
  refine mem_of_superset g fun w hw i hi j j1 j2 => ?_
  simp only [Set.mem_iInter] at hw
  exact (hw i (Finset.mem_range.mpr (by omega)) j (Finset.mem_Ico.mpr ⟨j1,j2⟩)).symm

/-- Occurrences of the same patch expand together. -/
lemma Cycle.together (C : Cycle R p W) (h : At R x (W i)) (h' : At R x' (W i)) (n : ℕ) :
    Agr (-(rad R n:ℤ)) (rad R n) (KR (P^[n] x)) (KR (P^[n] x')) := by
  induction n with
  | zero =>
    exact agr_cen.mpr (((at_iff h.1).mp h).trans ((at_iff h'.1).mp h').symm)
  | succ n ih =>
    have g := grow_cen (KR_mem _) (KR_mem _) ih (bit R W (i+n))
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← lf_KR,← lf_KR,C.history h,
      C.history h']
    exact g

/-- 4 gives 3, by limits of the rows of `K` along the cycle. -/
theorem path_of_cycle (C : Cycle R p W) :
    ∃ ω, Periodic p ω ∧ (∀ i, patch R (ω i) = W i) ∧ ∀ i, cpl (ω i) ∉ XR := by
  obtain ⟨x,hx,h⟩ := C.late 0 3
  let f (n : ℕ) : ℕ → ℤ → Bool := fun i => KR (P^[p*n+i] x)
  obtain ⟨ω,hω⟩ := exists_clusterPt_of_compactSpace (map f atTop)
  have near (m s N : ℕ) : ∃ n ≥ N, ∀ i ≤ m, Agr (-(s:ℤ)) s (ω i) (KR (P^[p*n+i] x)) :=
    (frequently_atTop.mp (MapClusterPt.frequently hω (near_nhds ω m s))) N
  have big (n i : ℕ) : n ≤ P^[p*n+i] x := by
    have := iter_gt hx (p*n+i)
    have := Nat.le_mul_of_pos_left n C.pos
    omega
  have hat (n i : ℕ) : At R (P^[p*n+i] x) (W i) := by
    have g := C.iter h (p*n+i)
    rwa [show 0+(p*n+i) = i+p*n by ring,per_mul C.per] at g
  have mem (i : ℕ) : ω i ∈ XR := XR_iff.mpr fun s N => by
    obtain ⟨n,hn,e⟩ := near i s N
    exact ⟨_,hn.trans (big n i),e i le_rfl⟩
  have pat (i : ℕ) : patch R (ω i) = W i := by
    obtain ⟨n,_,e⟩ := near i R 0
    rw [← (at_iff (hat n i).1).mp (hat n i)]
    exact agr_cen.mp (e i le_rfl)
  refine ⟨ω,⟨C.pos,⟨mem,fun i => ?_⟩,fun i => ?_⟩,pat,fun i g => ?_⟩
  · refine (lift_iff (sub_Xs (mem i))).mpr ⟨bit R W i,funext fun j => ?_⟩
    obtain ⟨n,_,e⟩ := near (i+1) (j.natAbs+1) 0
    have g := growK (sub_Xs (mem i)) (by omega) (by omega) (e i (by omega))
    rw [(C.next (hat n i)).1] at g
    have n1 := rs_nonpos (sub_Xs (mem i)) (bit R W i) (a := -((j.natAbs+1:ℕ):ℤ)) (by omega)
    have n2 := rs_nonneg (sub_Xs (mem i)) (bit R W i) (b := ((j.natAbs+1:ℕ):ℤ)) (by omega)
    rw [e (i+1) le_rfl j (by omega) (by omega),g j (by omega) (by omega),← Nat.add_assoc,
      Function.iterate_succ_apply']
  · funext j
    obtain ⟨n,hn,e⟩ := near (i+p) (j.natAbs+1) (j.natAbs+1)
    have h0 : At R (P^[p] x) (W 0) := by
      have := C.iter h p
      rwa [C.per] at this
    have g := C.together h h0 (p*n+i)
    have ge := rad_ge C.big (p*n+i)
    have := Nat.le_mul_of_pos_left n C.pos
    rw [← Function.iterate_add_apply] at g
    rw [e (i+p) le_rfl j (by omega) (by omega),e i (by omega) j (by omega) (by omega),
      g j (by omega) (by omega),Nat.add_assoc]
  · have := occ_of_rec (g (-(R:ℤ)) (2*R))
    change Occ (patch R (cpl (ω i))) at this
    rw [patch_cpl,pat] at this
    exact C.no i this

end Kol.Stat
