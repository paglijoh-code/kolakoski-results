import BandOrbit
import RestartParse

/-! stationary-lifts: rows, lifts and marked cuts of K (results/returns/stationary-lifts). -/
namespace Kol.Stat
open Kol.TT (zsh Xs wd IsRS Dz rs NoTri nxt prv)
open Kol.FG (lf lf_mem Dz_lf lf_Dz Kz)
open Kol.OM (cpl)
open Kol.Band (XR Rec)
variable {a b : ℤ} {c d : Bool} {x x' m n p q r s N : ℕ} {y y' u z : ℤ → Bool}

/-- Two rows agree on the sites `a ≤ i < b`. -/
def Agr (a b : ℤ) (y z : ℤ → Bool) := ∀ i, a ≤ i → i < b → y i = z i

lemma Agr.sub {a' b' : ℤ} (h : Agr a b y z) (h1 : a ≤ a') (h2 : b' ≤ b) : Agr a' b' y z :=
  fun i i1 i2 => h i (by omega) (by omega)
lemma Agr.symm (h : Agr a b y z) : Agr a b z y := fun i i1 i2 => (h i i1 i2).symm
lemma Agr.trans (h : Agr a b y z) (h' : Agr a b z u) : Agr a b y u :=
  fun i i1 i2 => (h i i1 i2).trans (h' i i1 i2)

lemma agr_iff : Agr a (a+n) y z ↔ wd y a n = wd z a n := by
  refine ⟨fun h => DZ.wd_ext h,fun h i i1 i2 => ?_⟩
  have := congrFun (List.ofFn_inj.mp h) ⟨(i-a).toNat,by omega⟩
  dsimp only at this
  rwa [show a+((i-a).toNat:ℤ) = i by omega] at this

lemma agr_cen : Agr (-(r:ℤ)) r y z ↔ wd y (-r) (2*r) = wd z (-r) (2*r) := by
  rw [← agr_iff,show -(r:ℤ)+((2*r:ℕ):ℤ) = r by push_cast; ring]

lemma nt (h : y ∈ Xs) : NoTri y := TT.noTri_of_mem_Xs h
lemma lnt (h : y ∈ Xs) (c) : NoTri (lf c y) := nt (lf_mem h c).1
lemma l0 (h : y ∈ Xs) (c) : IsRS (lf c y) 0 := (lf_mem h c).2.1
lemma lc (h : y ∈ Xs) (c) : lf c y 0 = c := (lf_mem h c).2.2

/-- The letter of a site of run `q`. -/
lemma inrun (hz : NoTri z) (h0 : IsRS z 0) {j q : ℤ} (h1 : rs z q ≤ j) (h2 : j < rs z (q+1)) :
    z j = (z 0 ^^ q.bodd) := by
  have h : TZ.InRun z j q := by
    rw [TZ.InRun,DZ.st_of_isRS h0,DZ.hd_of_isRS h0]
    exact ⟨by omega,by omega⟩
  exact h.letter hz

/-- Agreement of rows passes to equal lifts, with one more site on each side. -/
lemma grow (hy : y ∈ Xs) (hu : u ∈ Xs) (ha : a ≤ 0) (hb : 0 ≤ b) (h : Agr a b y u) (c : Bool) :
    (∀ i, a ≤ i → i ≤ b → rs (lf c y) i = rs (lf c u) i) ∧
    Agr (rs (lf c y) a-1) (rs (lf c y) b+1) (lf c y) (lf c u) := by
  have R : ∀ i, a ≤ i → i ≤ b → rs (lf c y) i = rs (lf c u) i := fun i i1 i2 =>
    TZ.rs_congr (lnt hy c) (l0 hy c) (lnt hu c) (l0 hu c) (a := a) (b := b)
      (by rw [Dz_lf hy,Dz_lf hu]; exact h) ha hb i1 i2
  refine ⟨R,fun j j1 j2 => ?_⟩
  have M := (TZ.strictMono_rs (lnt hy c) (l0 hy c)).monotone
  obtain ⟨q,q1,q2⟩ := TZ.exists_idx (TT.rs_lt_succ (lnt hy c) (l0 hy c)) j
  have qb : q ≤ b := by
    by_contra t
    have := M (show b+1 ≤ q by omega)
    have := TT.rs_lt_succ (lnt hy c) (l0 hy c) b
    omega
  rcases lt_or_ge q a with qa | qa
  · have := M (show q+1 ≤ a by omega)
    obtain rfl : j = rs (lf c y) a-1 := by omega
    have e1 := TT.isRS_rs (lnt hy c) (l0 hy c) a
    have e2 := TT.isRS_rs (lnt hu c) (l0 hu c) a
    have e3 := TZ.letter_rsZ (lnt hy c) (l0 hy c) a
    have e4 := TZ.letter_rsZ (lnt hu c) (l0 hu c) a
    rw [← R a le_rfl (by omega)] at e2 e4
    rw [lc hy] at e3
    rw [lc hu] at e4
    unfold IsRS at e1 e2
    rw [e3] at e1
    rw [e4] at e2
    exact (Bool.eq_not_of_ne e1).trans (Bool.eq_not_of_ne e2).symm
  · rcases lt_or_eq_of_le qb with t | rfl
    · rw [inrun (lnt hy c) (l0 hy c) q1 q2,inrun (lnt hu c) (l0 hu c) (q := q)
        (by rw [← R q qa qb]; exact q1) (by rw [← R (q+1) (by omega) (by omega)]; exact q2),
        lc hy,lc hu]
    · obtain rfl : j = rs (lf c y) q := by omega
      have e := TZ.letter_rsZ (lnt hu c) (l0 hu c) q
      rw [← R q qa le_rfl] at e
      rw [e,TZ.letter_rsZ (lnt hy c) (l0 hy c),lc hy,lc hu]

lemma rs_nonpos (hy : y ∈ Xs) (c) (ha : a ≤ 0) : rs (lf c y) a ≤ a := by
  have := DZ.rs_ge (lnt hy c) (l0 hy c) ha
  rw [TT.rs_zero] at this
  omega
lemma rs_nonneg (hy : y ∈ Xs) (c) (hb : 0 ≤ b) : b ≤ rs (lf c y) b := by
  have := DZ.rs_ge (lnt hy c) (l0 hy c) hb
  rw [TT.rs_zero] at this
  omega

/-- A copy of a padded lift decodes: the change at the mark, the colour and the run lengths. -/
lemma decode (hy : y ∈ Xs) (hu : u ∈ Xs) (ha : a ≤ 0) (hb : 0 ≤ b)
    (h : Agr (rs (lf c y) a-1) (rs (lf c y) b+1) (lf c y) u) :
    IsRS u 0 ∧ u 0 = c ∧ Agr a b y (Dz u) := by
  have hN := lnt hy c
  have h0 := l0 hy c
  have n1 := rs_nonpos hy c ha
  have n2 := rs_nonneg hy c hb
  have c0 : u 0 = c := by rw [← h 0 (by omega) (by omega),lc hy]
  have u0 : IsRS u 0 := by
    unfold IsRS at h0 ⊢
    rwa [← h (0-1) (by omega) (by omega),← h 0 (by omega) (by omega)]
  have hU := nt hu
  have M := (TZ.strictMono_rs hN h0).monotone
  have up (i : ℕ) : (i:ℤ) ≤ b → rs u i = rs (lf c y) i := by
    induction i with
    | zero => intro _; rw [Nat.cast_zero,TT.rs_zero,TT.rs_zero]
    | succ i ih =>
      intro hi
      push_cast at hi ⊢
      have e := ih (by omega)
      have l := TT.rs_lt_succ hN h0 i
      have l1 := M hi
      have l2 := M (show a ≤ (i:ℤ) by omega)
      rw [TT.rs_succ hU u0,e,TT.rs_succ hN h0,nxt,nxt,h _ (by omega) (by omega),
        h _ (by omega) (by omega)]
  have down (i : ℕ) : a ≤ -(i:ℤ) → rs u (-i) = rs (lf c y) (-i) := by
    induction i with
    | zero => intro _; rw [Nat.cast_zero,neg_zero,TT.rs_zero,TT.rs_zero]
    | succ i ih =>
      intro hi
      push_cast at hi ⊢
      have e := ih (by omega)
      have l := TT.rs_lt_succ hN h0 (-i-1)
      rw [sub_add_cancel] at l
      have l1 := M (show a ≤ -(i:ℤ)-1 by omega)
      have l2 := M (show -(i:ℤ) ≤ b by omega)
      rw [show -((i:ℤ)+1) = -i-1 by ring,TT.rs_pred hU u0,e,TT.rs_pred hN h0,prv,prv,
        h _ (by omega) (by omega),h _ (by omega) (by omega)]
  have R (i : ℤ) (i1 : a ≤ i) (i2 : i ≤ b) : rs u i = rs (lf c y) i := by
    rcases le_total 0 i with t | t
    · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le t
      exact up j i2
    · obtain ⟨j,e⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr t)
      obtain rfl : i = -(j:ℤ) := by omega
      exact down j i1
  refine ⟨u0,c0,fun i i1 i2 => ?_⟩
  have l := TT.rs_lt_succ hN h0 i
  have l1 := M (show i+1 ≤ b by omega)
  have l2 := M i1
  conv_lhs => rw [← Dz_lf hy c]
  rw [Dz,Dz,R i i1 i2.le,h _ (by omega) (by omega),h _ (by omega) (by omega)]

/-! ### The rows of K -/

/-- `K` as a two-sided row, marked at cut `x`; the sites before the start of K are filled by
reflection and never used below. -/
def KR (x : ℕ) : ℤ → Bool := zsh x Kz

lemma KR_mem (x) : KR x ∈ Xs := TT.zsh_mem_Xs FG.Kz_mem_Xs _

lemma KR_at {i : ℤ} {t : ℕ} (h : (t:ℤ) = i+x) : KR x i = k t := by
  rw [KR,TT.zsh_apply,← h,FG.Kz_nat]

lemma KR_wd {t : ℕ} (h : (t:ℤ) = a+x) (n) : wd (KR x) a n = seg t (t+n) := by
  rw [← TT.ofFn_k,wd]
  congr 1
  funext i
  exact KR_at (by push_cast; omega)

lemma KR_Q (x) : KR (P x) ∈ FG.Q x.bodd ∧ Dz (KR (P x)) = KR x := by
  have e := (FG.rs_Dz_nat x).1
  refine ⟨⟨KR_mem _,?_,?_⟩,?_⟩
  · rw [KR,TT.isRS_zsh,zero_add,← e]
    exact TT.isRS_rs FG.noTri_Kz FG.isRS_Kz _
  · rw [KR_at (t := P x) (by omega),k_P]
  · rw [KR,← e,TT.Dz_shift FG.noTri_Kz FG.isRS_Kz,FG.Dz_Kz,KR]

/-- Expansion about cut `x` is expansion about cut `P x`, with first colour the parity of `x`. -/
lemma lf_KR (x) : lf x.bodd (KR x) = KR (P x) := by
  have h := lf_Dz (KR_Q x).1
  rwa [(KR_Q x).2] at h

lemma growK (hy : y ∈ Xs) (ha : a ≤ 0) (hb : 0 ≤ b) (h : Agr a b y (KR x)) :
    Agr (rs (lf x.bodd y) a-1) (rs (lf x.bodd y) b+1) (lf x.bodd y) (KR (P x)) := by
  have := (grow hy (KR_mem x) ha hb h x.bodd).2
  rwa [lf_KR] at this

lemma decodeK (hy : y ∈ Xs) (ha : a ≤ 0) (hb : 0 ≤ b) (hq : 1 ≤ q)
    (h : Agr (rs (lf c y) a-1) (rs (lf c y) b+1) (lf c y) (KR q)) :
    ∃ x, P x = q ∧ x.bodd = c ∧ Agr a b y (KR x) := by
  obtain ⟨h0,h1,h2⟩ := decode hy (KR_mem q) ha hb h
  unfold IsRS at h0
  rw [KR_at (t := q-1) (by omega),KR_at (t := q) (by omega)] at h0
  obtain ⟨x,rfl⟩ := Restart.start hq h0
  rw [(KR_Q x).2] at h2
  rw [KR_at (t := P x) (by omega),k_P] at h1
  exact ⟨x,rfl,h1,h2⟩

/-! ### The hull -/

lemma XR_iff : y ∈ XR ↔ ∀ s N : ℕ, ∃ x ≥ N, Agr (-s) s y (KR x) := by
  constructor
  · intro h s N
    obtain ⟨t,ht,e⟩ := h (-s) (2*s) N
    rw [TT.length_wd] at e
    exact ⟨t+s,by omega,agr_cen.mpr (by rw [KR_wd (t := t) (by push_cast; ring),e])⟩
  · intro h m n N
    obtain ⟨x,hx,e⟩ := h (m.natAbs+n) (N+m.natAbs)
    refine ⟨(m+x).toNat,by omega,?_⟩
    rw [TT.length_wd,← KR_wd (x := x) (a := m) (by omega),← agr_iff]
    exact (e.sub (by omega) (by omega)).symm

lemma sub_Xs (h : y ∈ XR) : y ∈ Xs := Band.XR_sub h

/-- Copies about late cuts of one parity put that lift in the hull. -/
lemma lf_XR (hy : y ∈ Xs) (h : ∀ s N : ℕ, ∃ x ≥ N, x.bodd = c ∧ Agr (-s) s y (KR x)) :
    lf c y ∈ XR := XR_iff.mpr fun s N => by
  obtain ⟨x,hx,rfl,e⟩ := h s N
  have g := growK hy (by omega) (by omega) e
  have n1 := rs_nonpos hy x.bodd (a := -s) (by omega)
  have n2 := rs_nonneg hy x.bodd (b := s) (by omega)
  exact ⟨P x,hx.trans (le_P x),g.sub (by omega) (by omega)⟩

/-- Each row of the hull has an allowed bit. -/
theorem lift_XR (h : y ∈ XR) : ∃ c, lf c y ∈ XR := by
  by_contra! no
  have t (c : Bool) : ∃ s N : ℕ, ∀ x ≥ N, x.bodd = c → ¬ Agr (-s) s y (KR x) := by
    by_contra! g
    exact no c (lf_XR (sub_Xs h) g)
  choose s N g using t
  obtain ⟨x,hx,e⟩ := XR_iff.mp h (max (s true) (s false)) (max (N true) (N false))
  have := le_max_left (s true) (s false)
  have := le_max_right (s true) (s false)
  have := le_max_left (N true) (N false)
  have := le_max_right (N true) (N false)
  cases o : x.bodd
  · exact g false x (by omega) o (e.sub (by omega) (by omega))
  · exact g true x (by omega) o (e.sub (by omega) (by omega))

lemma XR_closed : IsClosed XR := FS.closed_pt _
theorem XR_compact : IsCompact XR := XR_closed.isCompact
theorem XR_shift (h : y ∈ XR) (m : ℤ) : zsh m y ∈ XR := fun a n => by
  rw [TT.wd_zsh]; exact h _ _

/-- Three consecutive letters add up to at least four. -/
lemma three (hy : y ∈ Xs) (c) (i : ℤ) : rs (lf c y) i+4 ≤ rs (lf c y) (i+3) := by
  have e (j) := TT.rs_succ_eq (lnt hy c) (l0 hy c) j
  rw [Dz_lf hy] at e
  have e1 := e i
  have e2 := e (i+1)
  have e3 := e (i+1+1)
  rw [show i+1+1+1 = i+3 by ring] at e3
  have := nt hy i
  rw [show i+2 = i+1+1 by ring] at this
  revert e1 e2 e3 this
  cases y i <;> cases y (i+1) <;> cases y (i+1+1) <;> simp [val] <;> omega

/-- A lift of radius `r` reaches radius `r+⌊r/3⌋`. -/
lemma reach (hy : y ∈ Xs) (c) (r : ℕ) :
    ((r+r/3:ℕ):ℤ) ≤ rs (lf c y) r ∧ rs (lf c y) (-r) ≤ -((r+r/3:ℕ):ℤ) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.lt_or_ge r 3 with h | h
    · have n1 := rs_nonpos hy c (a := -r) (by omega)
      have n2 := rs_nonneg hy c (b := r) (by omega)
      rw [Nat.div_eq_of_lt h]
      omega
    · obtain ⟨i1,i2⟩ := ih (r-3) (by omega)
      have t1 := three hy c ((r-3:ℕ):ℤ)
      have t2 := three hy c (-(r:ℤ))
      rw [show ((r-3:ℕ):ℤ)+3 = r by omega] at t1
      rw [show -(r:ℤ)+3 = -((r-3:ℕ):ℤ) by omega] at t2
      omega

end Kol.Stat
