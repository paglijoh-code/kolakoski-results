import LpFamily
import StatCycle
import KolakoskiCore.OMRank

/-! results/structure/lift-path-returns: finite graphs of windows, paths and their realization
in `K`, and the graph obtained from a family satisfying (F). -/
namespace Kol.Lp
open Filter Topology Function
open Kol.TT (zsh Xs wd IsRS Dz rs NoTri)
open Kol.FG (lf lf_mem Dz_lf)
open Kol.Band (XR)
open Kol.Stat
variable {c i : Bool} {m n r s j N b R x x' v q q' : ℕ} {d : ℤ} {y z u : ℤ → Bool}
  {F T V : Set (ℤ → Bool)} {W l : List Bool} {δ : List Bool → Bool → ℤ}

/-! ### One step -/

/-- The window of radius `R` whose mark is `d` sites to the right of the mark of the expansion
of `W`; the central run starts at the mark in colour `c`. -/
def image (R : ℕ) (c : Bool) (d : ℤ) (W : List Bool) : List Bool :=
  (((E (!c) (W.take R).reverse).reverse ++ E c (W.drop R)).drop
    (((E (!c) (W.take R).reverse).length:ℤ)+d-R).toNat).take (2*R)

lemma parts (hy : y ∈ Xs) (c) (R : ℕ) :
    (E (!c) ((patch R y).take R).reverse).reverse =
      wd (lf c y) (rs (lf c y) (-R)) (-rs (lf c y) (-R)).toNat ∧
    E c ((patch R y).drop R) = wd (lf c y) 0 (rs (lf c y) R).toNat := by
  have hN := lnt hy c
  have h0 := l0 hy c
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
  constructor
  · rw [patch,take_wd (by omega),← e,List.reverse_reverse]
  · rw [patch,drop_wd (by omega),neg_add_cancel,show 2*R-R = R by omega,← right]

/-- The window reached from a row, by one lift and a shift smaller than the gain in margin. -/
theorem patch_image (hy : y ∈ Xs) (c) (hb : b < R/3) (h1 : -(b:ℤ) ≤ d) (h2 : d ≤ b) :
    patch R (zsh d (lf c y)) = image R c d (patch R y) := by
  obtain ⟨g1,g2⟩ := reach hy c R
  obtain ⟨e1,e2⟩ := parts hy c R
  have ll := congrArg List.length e1
  rw [List.length_reverse,TT.length_wd] at ll
  rw [image,ll,e1,e2]
  have j := TT.wd_add (lf c y) (rs (lf c y) (-R)) (-rs (lf c y) (-R)).toNat (rs (lf c y) R).toNat
  rw [show rs (lf c y) (-R)+((-rs (lf c y) (-R)).toNat:ℤ) = 0 by omega] at j
  rw [← j,drop_wd (by omega),take_wd (by omega),patch,TT.wd_zsh]
  congr 1
  omega

lemma KR_shift (h : 0 ≤ (q:ℤ)+d) : zsh d (KR q) = KR ((q:ℤ)+d).toNat := by
  rw [KR,KR,TT.zsh_zsh]
  congr 1
  omega

/-- One step at an actual occurrence. -/
theorem step_at (hb : b < R/3) (h1 : -(b:ℤ) ≤ d) (h2 : d ≤ b) (h : At R x W) :
    x+1 ≤ ((P x:ℤ)+d).toNat ∧ (((P x:ℤ)+d).toNat:ℤ) = P x+d ∧
      At R ((P x:ℤ)+d).toNat (image R x.bodd d W) := by
  have hx := h.1
  have g := (reach (KR_mem x) x.bodd R).2
  rw [lf_KR,rs_KR x (t := x-R) (by omega)] at g
  have l := le_P (x-R)
  have p : x+1 ≤ ((P x:ℤ)+d).toNat := by omega
  refine ⟨p,by omega,(at_iff (by omega)).mpr ?_⟩
  rw [← KR_shift (by omega),← lf_KR,patch_image (KR_mem x) _ hb h1 h2,(at_iff hx).mp h]

/-! ### Crossing fixed letters -/

/-- Crossing the same letters is a bijection on histories of each length. -/
lemma cross_iff (h : Agr (-(s:ℤ)) s (KR q) (KR q')) (h1 : -(s:ℤ) ≤ d) (h2 : d ≤ s)
    (a : 0 ≤ (q:ℤ)+d) (a' : 0 ≤ (q':ℤ)+d) (n) :
    phs n ((q:ℤ)+d).toNat = phs n ((q':ℤ)+d).toNat ↔ phs n q = phs n q' := by
  rcases le_total 0 d with g | g
  · obtain ⟨e,rfl⟩ := Int.eq_ofNat_of_zero_le g
    have w := agr_iff.mp (h.sub (a' := 0) (b' := 0+(e:ℤ)) (by omega) (by omega))
    rw [KR_wd (t := q) (by omega),KR_wd (t := q') (by omega)] at w
    rw [show ((q:ℤ)+e).toNat = q+e by omega,show ((q':ℤ)+e).toNat = q'+e by omega,
      ← Bf_seg n (show q ≤ q+e by omega),← Bf_seg n (show q' ≤ q'+e by omega),w]
    exact ⟨fun k => OM.Bf_injective _ k,fun k => by rw [k]⟩
  · obtain ⟨e,he⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -d by omega)
    obtain rfl : d = -(e:ℤ) := by omega
    have w := agr_iff.mp (h.sub (a' := -(e:ℤ)) (b' := -(e:ℤ)+(e:ℤ)) (by omega) (by omega))
    rw [KR_wd (t := q-e) (by omega),KR_wd (t := q'-e) (by omega),show q-e+e = q by omega,
      show q'-e+e = q' by omega] at w
    rw [show ((q:ℤ)+-e).toNat = q-e by omega,show ((q':ℤ)+-e).toNat = q'-e by omega,
      ← Bf_seg n (show q-e ≤ q by omega),← Bf_seg n (show q'-e ≤ q' by omega),w]
    exact ⟨fun k => by rw [k],fun k => OM.Bf_injective _ k⟩

lemma at_agr (h : At R x W) (h' : At R x' W) : Agr (-(R:ℤ)) R (KR x) (KR x') :=
  agr_cen.mpr (((at_iff h.1).mp h).trans ((at_iff h'.1).mp h').symm)

lemma at_of_agr (h : At R x W) (hx : R ≤ x') (e : Agr (-(R:ℤ)) R (KR x) (KR x')) : At R x' W :=
  (at_iff hx).mpr ((agr_cen.mp e).symm.trans ((at_iff h.1).mp h))

lemma at_row (hx : R ≤ x) (e : Agr (-(R:ℤ)) R y (KR x)) : At R x (patch R y) :=
  (at_iff hx).mpr (agr_cen.mp e).symm

/-- At two occurrences of a window with the same parity, the bits at the next marks agree exactly
when the bits at the old marks do. -/
lemma step_bits (hb : b < R/3) (h1 : -(b:ℤ) ≤ d) (h2 : d ≤ b) (h : At R x W) (h' : At R x' W)
    (e : x.bodd = x'.bodd) (n) :
    phs n ((P x:ℤ)+d).toNat = phs n ((P x':ℤ)+d).toNat ↔ phs (n+1) x = phs (n+1) x' := by
  have g := lf_near (KR_mem x) (KR_mem x') (at_agr h h') x.bodd
  rw [lf_KR] at g
  rw [e,lf_KR] at g
  have := (step_at hb h1 h2 h).2.1
  have := (step_at hb h1 h2 h').2.1
  rw [cross_iff g (by omega) (by omega) (by omega) (by omega),phs_succ,phs_succ,e]
  exact ⟨fun k => by rw [k],fun k => (List.cons.inj k).2⟩

/-! ### Graphs and paths -/

/-- The centre parity `i` occurs at some occurrence of `W` in `K`. -/
def Par (R : ℕ) (W : List Bool) (i : Bool) := ∃ x, At R x W ∧ x.bodd = i

/-- The endpoint of the edge at `W` with parity `i` and shift `δ W i`. -/
def nxt (R : ℕ) (δ : List Bool → Bool → ℤ) (W : List Bool) (i : Bool) := image R i (δ W i) W

/-- A graph as in the note: a nonempty set `V` of words with `R` sites on either side of the mark,
each occurring in `K`, with one edge for each centre parity occurring there, whose shift has
absolute value at most `b < ⌊R/3⌋` and whose endpoint is again in `V`. -/
structure Gr (R b : ℕ) (V : Set (List Bool)) (δ : List Bool → Bool → ℤ) : Prop where
  ne : V.Nonempty
  mar : b < R/3
  occ : ∀ W ∈ V, ∃ x, At R x W
  lo : ∀ W ∈ V, ∀ i, Par R W i → -(b:ℤ) ≤ δ W i
  hi : ∀ W ∈ V, ∀ i, Par R W i → δ W i ≤ b
  step : ∀ W ∈ V, ∀ i, Par R W i → nxt R δ W i ∈ V

lemma _root_.Kol.Stat.At.len (h : At R x W) : W.length = 2*R := by
  have := congrArg List.length h.2
  rw [length_seg] at this
  have := h.1
  omega

/-- The vertex set is finite. -/
theorem Gr.finite {V} (G : Gr R b V δ) : V.Finite :=
  (List.finite_length_eq Bool (2*R)).subset fun W hW => (G.occ W hW).elim fun _ h => h.len

/-- The list `l` of parities is a path of the graph from `W`. -/
def Valid (R : ℕ) (δ : List Bool → Bool → ℤ) : List Bool → List Bool → Prop
  | _, [] => True
  | W, i :: l => Par R W i ∧ Valid R δ (nxt R δ W i) l

/-- The path `l` from `W` is realized from the occurrence of `W` at `x`: the cuts
`x ↦ P x + d` are followed and their parities are the prescribed ones. -/
def Real (R : ℕ) (δ : List Bool → Bool → ℤ) : List Bool → List Bool → ℕ → Prop
  | W, [], x => At R x W
  | W, i :: l, x => At R x W ∧ x.bodd = i ∧ Real R δ (nxt R δ W i) l ((P x:ℤ)+δ W i).toNat

/-- Every finite path is realized arbitrarily late in `K`. -/
def AllLate (R : ℕ) (V : Set (List Bool)) (δ : List Bool → Bool → ℤ) :=
  ∀ W ∈ V, ∀ l, Valid R δ W l → ∀ N, ∃ x ≥ N, Real R δ W l x

lemma Real.at (h : Real R δ W l x) : At R x W := by
  cases l with
  | nil => exact h
  | cons i l => exact h.1

lemma Real.valid (h : Real R δ W l x) : Valid R δ W l := by
  induction l generalizing W x with
  | nil => trivial
  | cons i l ih => exact ⟨⟨x,h.1,h.2.1⟩,ih h.2.2⟩

/-- Every actual occurrence of a vertex follows a path of any length. -/
theorem Gr.follow {V} (G : Gr R b V δ) (hW : W ∈ V) (h : At R x W) (n) :
    ∃ l, l.length = n ∧ Real R δ W l x := by
  induction n generalizing W x with
  | zero => exact ⟨[],rfl,h⟩
  | succ n ih =>
    have p : Par R W x.bodd := ⟨x,h,rfl⟩
    obtain ⟨l,hl,k⟩ := ih (G.step W hW _ p)
      (step_at G.mar (G.lo W hW _ p) (G.hi W hW _ p) h).2.2
    exact ⟨x.bodd :: l,by rw [List.length_cons,hl],h,rfl,k⟩

/-- The first bits of the history determine which paths are realized. -/
theorem Gr.congr {V} (G : Gr R b V δ) (hW : W ∈ V) (h' : At R x' W)
    (e : phs l.length x = phs l.length x') (h : Real R δ W l x) : Real R δ W l x' := by
  induction l generalizing W x x' with
  | nil => exact h'
  | cons i l ih =>
    obtain ⟨h1,h2,h3⟩ := h
    have p : Par R W i := ⟨x,h1,h2⟩
    have e' : x.bodd = x'.bodd := by
      rw [List.length_cons,phs_succ,phs_succ] at e
      exact (List.cons.inj e).1
    have lo := G.lo W hW _ p
    have hi := G.hi W hW _ p
    have a := (step_at G.mar lo hi h').2.2
    rw [← e',h2] at a
    exact ⟨h',e'.symm.trans h2,ih (G.step W hW _ p) a
      ((step_bits G.mar lo hi h1 h' e' _).mpr e) h3⟩

/-- Conversely the path determines the first bits of the history. -/
theorem Gr.bits {V} (G : Gr R b V δ) (hW : W ∈ V) (h : Real R δ W l x) (h' : Real R δ W l x') :
    phs l.length x = phs l.length x' := by
  induction l generalizing W x x' with
  | nil => rfl
  | cons i l ih =>
    have p : Par R W i := ⟨x,h.1,h.2.1⟩
    exact (step_bits G.mar (G.lo W hW _ p) (G.hi W hW _ p) h.1 h'.1 (h.2.1.trans h'.2.1.symm) _).mp
      (ih (G.step W hW _ p) h.2.2 h'.2.2)

/-! ### Decoding a reset lift -/

/-- Copies of a large window of the reset lift come from copies of the old window. -/
lemma pull (hy : y ∈ Xs) (c) (d : ℤ) (s N : ℕ) : ∃ S M : ℕ, ∀ x' ≥ M,
    Agr (-(S:ℤ)) S (zsh d (lf c y)) (KR x') →
      ∃ v ≥ N, v.bodd = c ∧ (P v:ℤ)+d = x' ∧ Agr (-(s:ℤ)) s y (KR v) := by
  let S := (rs (lf c y) (-s)).natAbs+(rs (lf c y) s).natAbs+d.natAbs+1
  refine ⟨S,P N+S+1,fun x' hx e => ?_⟩
  have n1 := rs_nonpos hy c (a := -s) (by omega)
  have n2 := rs_nonneg hy c (b := s) (by omega)
  have q0 : ((((x':ℤ)-d).toNat:ℕ):ℤ) = x'-d := by omega
  obtain ⟨v,h1,h2,h3⟩ := decodeK (q := ((x':ℤ)-d).toNat) (c := c) hy (a := -s) (b := s) (by omega)
    (by omega) (by omega) fun j j1 j2 => by
      have := e (j-d) (by omega) (by omega)
      rw [TT.zsh_apply,sub_add_cancel] at this
      rw [this,← show zsh (-d) (KR x') = KR ((x':ℤ)-d).toNat from KR_shift (by omega),
        TT.zsh_apply,sub_eq_add_neg]
  refine ⟨v,?_,h2,by omega,h3⟩
  by_contra! l
  have := P_mono l.le
  omega

/-- A legal colour occurs as the parity of arbitrarily late copies of any window. -/
lemma legal_late (hy : y ∈ Xs) (h : lf c y ∈ XR) (s N : ℕ) :
    ∃ v ≥ N, v.bodd = c ∧ Agr (-(s:ℤ)) s y (KR v) := by
  obtain ⟨S,M,k⟩ := pull hy c 0 s N
  obtain ⟨x',hx,e⟩ := XR_iff.mp h S M
  obtain ⟨v,h1,h2,-,h4⟩ := k x' hx (by rwa [TT.zsh_zero])
  exact ⟨v,h1,h2,h4⟩

/-! ### From (F) to a graph -/

/-- The window of radius `R` of a row of `F` admits only legal parities. -/
def Tested (F : Set (ℤ → Bool)) (R : ℕ) :=
  ∀ y ∈ F, ∀ x ≥ R, Agr (-(R:ℤ)) R y (KR x) → lf x.bodd y ∈ XR

theorem CondF.tested (h : CondF F b) : ∃ R₀ : ℕ, ∀ R : ℕ, R ≥ R₀ → Tested F R := by
  by_contra! g
  have g' : ∀ n : ℕ, ∃ y ∈ F, ∃ x : ℕ, x ≥ n ∧ Agr (-(n:ℤ)) n y (KR x) ∧ lf x.bodd y ∉ XR := fun n => by
    obtain ⟨R,hR,t⟩ := g n
    unfold Tested at t
    push Not at t
    obtain ⟨y,hy,x,hx,e,o⟩ := t
    exact ⟨y,hy,x,by omega,e.sub (by omega) (by omega),o⟩
  choose f hf q hq e o using g'
  obtain ⟨y,hy,cl⟩ := cluster h.cl f hf
  have Xy := sub_Xs (h.hull hy)
  obtain ⟨m,hm⟩ := h.near hy
  have bad (c : Bool) : ∃ s N : ℕ, lf c y ∉ XR → ∀ x ≥ N, x.bodd = c → ¬ Agr (-s) s y (KR x) := by
    by_cases a : lf c y ∈ XR
    · exact ⟨0,0,fun g => absurd a g⟩
    · by_contra! g
      exact a (lf_XR Xy fun s N => (g s N).2)
  choose s N g using bad
  obtain ⟨n,hn,k⟩ := cl (m+s true+s false) (m+s true+s false+N true+N false)
  have no : lf (q n).bodd y ∉ XR := by
    rw [← hm _ (hf n) (k.sub (by omega) (by omega))]
    exact o n
  have qn := hq n
  have w (c) (hc : s c ≤ s true+s false) (hN : N c ≤ N true+N false) (hb : (q n).bodd = c) :
      False := by
    subst hb
    exact g _ no (q n) (by omega) rfl
      ((k.sub (by omega) (by omega)).trans ((e n).sub (by omega) (by omega)))
  cases hb : (q n).bodd
  · exact w false (by omega) (by omega) hb
  · exact w true (by omega) (by omega) hb

theorem CondF.par_iff (h : CondF F b) (t : Tested F R) (hy : y ∈ F) :
    Par R (patch R y) i ↔ lf i y ∈ XR := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact t y hy x hx.1 (agr_cen.mpr ((at_iff hx.1).mp hx).symm)
  · intro g
    obtain ⟨v,h1,h2,h3⟩ := legal_late (sub_Xs (h.hull hy)) g R R
    exact ⟨v,at_row h1 h3,h2⟩

/-- **Histories.** Every history of an actual occurrence of the window of a row of `F` recurs
arbitrarily late along the row, at every finite precision and with any margin. -/
theorem CondF.histories (h : CondF F b) (t : Tested F R) (hb : b < R/3) (n : ℕ) :
    ∀ y ∈ F, ∀ x, At R x (patch R y) →
      ∀ s N : ℕ, ∃ v ≥ N, Agr (-(s:ℤ)) s y (KR v) ∧ phs n v = phs n x := by
  induction n with
  | zero =>
    intro y hy x _ s N
    obtain ⟨v,h1,h2⟩ := XR_iff.mp (h.hull hy) s N
    exact ⟨v,h1,h2,rfl⟩
  | succ n ih =>
    intro y hy x hx s N
    have Xy := sub_Xs (h.hull hy)
    obtain ⟨d,d1,d2,hd⟩ := h.ret y hy _ ((h.par_iff t hy).mp ⟨x,hx,rfl⟩)
    obtain ⟨-,g2,g3⟩ := step_at hb d1 d2 hx
    rw [← patch_image Xy _ hb d1 d2] at g3
    obtain ⟨S,M,k⟩ := pull Xy x.bodd d (s+R) (N+R)
    obtain ⟨x',e1,e2,e3⟩ := ih _ hd _ g3 S M
    obtain ⟨v,v1,v2,v3,v4⟩ := k x' e1 e2
    refine ⟨v,by omega,v4.sub (by omega) (by omega),?_⟩
    have av : At R v (patch R y) := at_row (by omega) (v4.sub (by omega) (by omega))
    refine (step_bits hb d1 d2 av hx v2 n).mp ?_
    rw [v3,Int.toNat_natCast,e3]

/-- **(F) gives a graph all of whose finite paths are realized arbitrarily late.** -/
theorem CondF.graph (h : CondF F b) (t : Tested F R) (hb : b < R/3) :
    ∃ δ, Gr R b (patch R '' F) δ ∧ AllLate R (patch R '' F) δ := by
  have ch : ∀ (W : List Bool) (i : Bool), ∃ d : ℤ, W ∈ patch R '' F → Par R W i →
      -(b:ℤ) ≤ d ∧ d ≤ b ∧ ∃ y ∈ F, patch R y = W ∧ zsh d (lf i y) ∈ F := fun W i => by
    by_cases w : W ∈ patch R '' F ∧ Par R W i
    · obtain ⟨⟨y,hy,rfl⟩,p⟩ := w
      obtain ⟨d,d1,d2,hd⟩ := h.ret y hy i ((h.par_iff t hy).mp p)
      exact ⟨d,fun _ _ => ⟨d1,d2,y,hy,rfl,hd⟩⟩
    · exact ⟨0,fun w1 w2 => absurd ⟨w1,w2⟩ w⟩
  choose δ hδ using ch
  have G : Gr R b (patch R '' F) δ := by
    refine ⟨h.ne.image _,hb,?_,fun W hW i p => (hδ W i hW p).1,fun W hW i p => (hδ W i hW p).2.1,
      fun W hW i p => ?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,h1,h2⟩ := XR_iff.mp (h.hull hy) R R
      exact ⟨x,at_row h1 h2⟩
    · obtain ⟨d1,d2,y,hy,rfl,hd⟩ := hδ W i hW p
      exact ⟨_,hd,patch_image (sub_Xs (h.hull hy)) _ hb d1 d2⟩
  refine ⟨δ,G,fun W hW l => ?_⟩
  induction l generalizing W with
  | nil =>
    intro _ N
    obtain ⟨y,hy,rfl⟩ := hW
    obtain ⟨x,h1,h2⟩ := XR_iff.mp (h.hull hy) R (N+R)
    exact ⟨x,by omega,at_row (by omega) h2⟩
  | cons i l ih =>
    rintro ⟨p,vl⟩ N
    obtain ⟨d1,d2,y,hy,rfl,hd⟩ := hδ W i hW p
    have Xy := sub_Xs (h.hull hy)
    have e : patch R (zsh (δ (patch R y) i) (lf i y)) = nxt R δ (patch R y) i :=
      patch_image Xy _ hb d1 d2
    have mem := G.step _ hW _ p
    obtain ⟨x0,-,r0⟩ := ih _ mem vl 0
    obtain ⟨S,M,k⟩ := pull Xy i (δ (patch R y) i) R (N+R)
    obtain ⟨x',a1,a2,a3⟩ := h.histories t hb l.length _ hd x0 (by rw [e]; exact r0.at) (S+R) (M+R)
    have r1 : Real R δ (nxt R δ (patch R y) i) l x' := G.congr mem
      (by rw [← e]; exact at_row (by omega) (a2.sub (by omega) (by omega))) a3.symm r0
    obtain ⟨v,v1,v2,v3,v4⟩ := k x' (by omega) (a2.sub (by omega) (by omega))
    refine ⟨v,by omega,at_row (by omega) v4,v2,?_⟩
    rw [v3,Int.toNat_natCast]
    exact r1

end Kol.Lp
