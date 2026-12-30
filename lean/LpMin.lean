import FinStay
import StatCycle
import StatFamily
import InteriorTest
import Mathlib.Topology.Baire.Lemmas

/-! results/structure/lift-path-returns: the test along paths of minimal systems. -/
namespace Kol.Lp
open Set Filter Topology Function
open Kol.TT (zsh wd Xs)
open Kol.TZ (DD hd)
open Kol.OM (Lg MinSub cpl Lg_mono)
open Kol.DZ (cw BY)
open Kol.FG (lf)
open Kol.FS (Ms der flip dc_base eq_of_mem)
open Kol.Stat
open Kol.ReturnGaps (left right)
open Kol.Pairs (Far)
open Kol.EndsTest (Strong)
variable {A B Z : Set (ℤ → Bool)} {Y : Ms FC.Yh} {w : List Bool} {a b c d m n s i j M k v x y : ℕ}

/-- The hull is closed under everything the derivation needs. -/
theorem hullDC : FS.DC FC.Yh := dc_base BY
lemma onto : Surjective (der hullDC) := FS.der_onto BY

/-! ### The hull and its words -/

theorem hull_eq : Band.XR = FC.Yh := by
  ext x
  rw [DZ.mem_Yh_iff]
  constructor
  · intro h a n
    obtain ⟨p,-,e⟩ := h a n 0
    exact ⟨p,e⟩
  · intro h m n N
    obtain ⟨p,e⟩ := h (m-N) (N+n)
    rw [TT.length_wd] at e ⊢
    refine ⟨p+N,by omega,?_⟩
    rw [TT.wd_add,show m-(N:ℤ)+N = m by ring,
      ← seg_append (show p ≤ p+N by omega) (show p+N ≤ p+(N+n) by omega)] at e
    have := (List.append_inj e (by rw [length_seg,TT.length_wd]; omega)).2
    rwa [← add_assoc] at this

lemma late_word (h : w ∈ Lg FC.Yh) : Band.Rec w := by
  obtain ⟨x,hx,a,e⟩ := h
  rw [← hull_eq] at hx
  rw [← e]
  exact hx a _

/-- The full expansion of a word of `DD '' Z` lies in `Z` or in its exchange. -/
lemma next_image (h : seg m n ∈ Lg (DD '' Z)) (l : m ≤ n) (hZ : Z ⊆ FC.Yh)
    (inv : ∀ x, zsh 1 x ∈ Z ↔ x ∈ Z) : seg (P m) (P n) ∈ Lg Z ∨ seg (P m) (P n) ∈ Lg (flip Z) := by
  obtain ⟨c,hc⟩ := (DZ.Lg_DD (fun x hx => hullDC.noTri x (hZ hx)) inv).1 h
  have hc := DZ.Lg_infix (FS.E_in_Fr c _) hc
  rw [← E_seg l]
  by_cases q : c = m.bodd
  · exact Or.inl (q ▸ hc)
  · right
    rw [FS.Lg_flip,cw,← E_not_map]
    rwa [show (!m.bodd) = c by revert q; cases c <;> cases m.bodd <;> simp]

/-! ### Paths of minimal systems -/

instance {W : Set (ℤ → Bool)} : TopologicalSpace (Ms W) := ⊥
instance {W : Set (ℤ → Bool)} : DiscreteTopology (Ms W) := ⟨rfl⟩

/-- The paths `Y₀ = Y`, `D Yᵢ₊₁ = Yᵢ` through the minimal subsystems of the hull, with the topology
of agreement through a finite index. -/
def Pth (Y : Ms FC.Yh) : Type :=
  {f : ℕ → Ms FC.Yh // f 0 = Y ∧ ∀ i, der hullDC (f (i+1)) = f i}

instance : TopologicalSpace (Pth Y) := inferInstanceAs (TopologicalSpace (Subtype _))

/-- **Two minimal lifts of a system are equal or exchanged.** -/
theorem children {A B : Ms FC.Yh} (h : der hullDC A = der hullDC B) :
    A = B ∨ B.1 = flip A.1 := by
  obtain ⟨x,hx⟩ := A.2.2.ne
  have e : DD '' A.1 = DD '' B.1 := congrArg Subtype.val h
  obtain ⟨y,hy,q⟩ : DD x ∈ DD '' B.1 := e ▸ mem_image_of_mem DD hx
  have sX := DZ.lf_eq_hd (OM.Yh_sub_Xs (A.2.1 hx))
  have sY := DZ.lf_eq_hd (OM.Yh_sub_Xs (B.2.1 hy))
  have hA : hd x ∈ A.1 := (OM.inv_all A.2.2.inv _ _).mpr hx
  have hB : hd y ∈ B.1 := (OM.inv_all B.2.2.inv _ _).mpr hy
  rw [q] at sY
  have dX : DD x ∈ Xs := OM.Yh_sub_Xs (hullDC.der x (A.2.1 hx))
  by_cases t : hd x 0 = hd y 0
  · left
    rw [t,← sY] at sX
    exact Subtype.ext (eq_of_mem A.2.2 B.2.2 hA (sX ▸ hB))
  · right
    have t' : hd y 0 = !hd x 0 := by revert t; cases hd x 0 <;> cases hd y 0 <;> simp
    rw [t',← lf_cpl dX,← sX] at sY
    refine eq_of_mem B.2.2 A.2.2.cpl hB ?_
    change cpl (hd y) ∈ A.1
    rw [sY,OM.cpl_cpl]
    exact hA

/-- A path may be continued through any child. -/
theorem extend (f : Pth Y) (m : ℕ) {A : Ms FC.Yh} (h : der hullDC A = f.1 m) :
    ∃ g : Pth Y, (∀ i ≤ m, g.1 i = f.1 i) ∧ g.1 (m+1) = A := by
  obtain ⟨σ,hσ⟩ := onto.hasRightInverse
  let g (i : ℕ) : Ms FC.Yh := if i ≤ m then f.1 i else σ^[i-(m+1)] A
  have lo {i} (hi : i ≤ m) : g i = f.1 i := ite_eq_left hi
  have hi {i} (h : ¬ i ≤ m) : g i = σ^[i-(m+1)] A := ite_eq_right h
  refine ⟨⟨g,by rw [lo (Nat.zero_le _)]; exact f.2.1,fun i => ?_⟩,fun i => lo,by
    change g _ = _; rw [hi (by omega),Nat.sub_self]; rfl⟩
  rcases Nat.lt_trichotomy i m with q | rfl | q
  · rw [lo (by omega),lo (by omega)]; exact f.2.2 i
  · rw [lo le_rfl,hi (by omega),Nat.sub_self]; exact h
  · rw [hi (by omega),hi (by omega),show i+1-(m+1) = i-(m+1)+1 by omega,iterate_succ_apply']
    exact hσ _

theorem paths_nonempty : Nonempty (Pth Y) := by
  obtain ⟨σ,hσ⟩ := onto.hasRightInverse
  exact ⟨⟨fun i => σ^[i] Y,rfl,fun i => by
    change der hullDC (σ^[i+1] Y) = σ^[i] Y
    rw [iterate_succ_apply']; exact hσ _⟩⟩

theorem paths_compact : CompactSpace (Pth Y) := by
  let F : ℕ → Set (Ms FC.Yh) := fun i => Nat.rec {Y} (fun _ s => der hullDC ⁻¹' s) i
  have fin (i) : (F i).Finite := by
    induction i with
    | zero => exact finite_singleton Y
    | succ i ih =>
      refine ih.preimage' fun C _ => ?_
      rcases (der hullDC ⁻¹' {C}).eq_empty_or_nonempty with e | ⟨A,hA⟩
      · rw [e]; exact finite_empty
      · refine ((finite_singleton A).union (Set.Subsingleton.finite
          (s := {B : Ms FC.Yh | B.1 = flip A.1}) fun B h C k => Subtype.ext (h.trans k.symm))).subset
            fun B hB => ?_
        rcases children ((mem_singleton_iff.mp hA).trans (mem_singleton_iff.mp hB).symm) with e | e
        · exact Or.inl e.symm
        · exact Or.inr e
  refine isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset
    (t := {f : ℕ → Ms FC.Yh | f 0 = Y ∧ ∀ i, der hullDC (f (i+1)) = f i})
    (isCompact_univ_pi fun i => (fin i).isCompact) ?_ ?_)
  · have c0 : IsClosed {f : ℕ → Ms FC.Yh | f 0 = Y} := isClosed_eq (continuous_apply 0) continuous_const
    have e : {f : ℕ → Ms FC.Yh | f 0 = Y ∧ ∀ i, der hullDC (f (i+1)) = f i} =
        {f | f 0 = Y} ∩ {f | ∀ i, der hullDC (f (i+1)) = f i} := by ext; rfl
    rw [e]
    refine c0.inter ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    have cd : Continuous (der hullDC) := continuous_of_discreteTopology
    exact isClosed_eq (cd.comp (continuous_apply (i+1))) (continuous_apply i)
  · intro f hf i _
    induction i with
    | zero => exact hf.1
    | succ i ih =>
      change der hullDC (f (i+1)) ∈ F i
      rw [hf.2]; exact ih trivial

lemma cyl_open (f : Pth Y) (m : ℕ) : IsOpen {g : Pth Y | ∀ i ≤ m, g.1 i = f.1 i} := by
  have : {g : Pth Y | ∀ i ≤ m, g.1 i = f.1 i} = ⋂ i ∈ Iic m, {g : Pth Y | g.1 i = f.1 i} := by
    ext g; simp only [mem_iInter]; rfl
  rw [this]
  refine (finite_Iic m).isOpen_biInter fun i _ => ?_
  have c : Continuous fun g : Pth Y => g.1 i := (continuous_apply i).comp continuous_subtype_val
  exact (isOpen_discrete ({f.1 i} : Set (Ms FC.Yh))).preimage c

lemma cyl_in {U : Set (Pth Y)} (hU : IsOpen U) {f : Pth Y} (hf : f ∈ U) :
    ∃ m, ∀ g : Pth Y, (∀ i ≤ m, g.1 i = f.1 i) → g ∈ U := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I,u,h1,h2⟩ := isOpen_pi_iff.mp hV f.1 hf
  refine ⟨I.sup id,fun g hg => h2 fun i hi => ?_⟩
  rw [hg i (Finset.le_sup (f := id) hi)]
  exact (h1 i hi).2

/-! ### Red levels -/

/-- The exchange of the node leaves the hull. -/
def Exposed (Z : Ms FC.Yh) := ¬ flip Z.1 ⊆ FC.Yh

/-- Level `j` of the path is red for the word `w` and the threshold `s`. -/
def Red (f : ℕ → Ms FC.Yh) (w : List Bool) (s j : ℕ) := 0 < j ∧ Exposed (f j) ∧
  ∃ x ≥ s, seg x (x+w.length) = w ∧
    (∀ i < j, seg (P^[i] x) (P^[i] (x+w.length)) ∈ Lg (f i).1) ∧
    seg (P^[j] x) (P^[j] (x+w.length)) ∉ Lg (f j).1

lemma Red.congr {f g : ℕ → Ms FC.Yh} (h : Red f w s j) (e : ∀ i ≤ j, g i = f i) : Red g w s j := by
  obtain ⟨h1,h2,x,h3,h4,h5,h6⟩ := h
  exact ⟨h1,by rw [e j le_rfl]; exact h2,x,h3,h4,fun i hi => by rw [e i hi.le]; exact h5 i hi,
    by rw [e j le_rfl]; exact h6⟩

/-- At a red level the exchanged descendant lies in the node. -/
theorem Red.exchanged {f : Pth Y} (h : Red f.1 w s j) : ∃ x ≥ s, seg x (x+w.length) = w ∧
    cw (seg (P^[j] x) (P^[j] (x+w.length))) ∈ Lg (f.1 j).1 := by
  obtain ⟨h1,-,x,h3,h4,h5,h6⟩ := h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
  refine ⟨x,h3,h4,?_⟩
  have a := h5 i (Nat.lt_succ_self i)
  rw [← f.2.2 i] at a
  have := next_image a (P_iter_mono i (Nat.le_add_right x _)) (f.1 (i+1)).2.1 (f.1 (i+1)).2.2.inv
  rw [← iterate_succ_apply' P,← iterate_succ_apply' P] at this
  exact FS.Lg_flip.mp (this.resolve_left h6)

/-! ### An actual occurrence following a prefix of a path -/

variable {g : ℕ → Bool} {z : ℤ → Bool}

lemma desc_occ (hz : z ∈ Xs) (h : Agr 0 n z (KR v)) (e : ∀ j < i, g j = (P^[j] v).bodd) :
    Agr 0 ((P^[i] (v+n):ℤ)-(P^[i] v:ℕ)) (tower g z i) (KR (P^[i] v)) := by
  induction i with
  | zero => change Agr 0 (((v+n:ℕ):ℤ)-v) _ _; rwa [show ((v+n:ℕ):ℤ)-v = n by push_cast; ring]
  | succ i ih =>
    have l := P_iter_mono i (Nat.le_add_right v n)
    have t := grow (tower_Xs (g := g) hz i) (KR_mem (P^[i] v)) le_rfl (sub_nonneg.mpr (by exact_mod_cast l))
      (ih fun j hj => e j (by omega)) (P^[i] v).bodd
    have r := t.1 _ (sub_nonneg.mpr (by exact_mod_cast l)) le_rfl
    have r0 := t.1 0 le_rfl (sub_nonneg.mpr (by exact_mod_cast l))
    have t := t.2
    rw [lf_KR] at t r r0
    rw [rs_KR (P^[i] v) (t := P^[i] (v+n)) (by ring)] at r
    rw [rs_KR (P^[i] v) (t := P^[i] v) (by ring)] at r0
    rw [tower,e i (by omega),iterate_succ_apply',iterate_succ_apply']
    exact t.sub (by omega) (by omega)

lemma desc_word (hz : z ∈ Xs) (h : Agr 0 n z (KR v)) (e : ∀ j < i, g j = (P^[j] v).bodd)
    (hA : tower g z i ∈ A) : seg (P^[i] v) (P^[i] (v+n)) ∈ Lg A := by
  have l := P_iter_mono i (Nat.le_add_right v n)
  refine ⟨_,hA,0,?_⟩
  have t := desc_occ hz h e
  rw [length_seg]
  have t := agr_iff.mp (show Agr 0 (0+((P^[i] (v+n)-P^[i] v : ℕ):ℤ)) _ _ from t.sub le_rfl (by omega))
  rw [t,KR_wd (t := P^[i] v) (by ring)]
  congr 1; omega

/-- Lifts of a row along a path. -/
lemma path_tower (f : Pth Y) (hz : z ∈ Y.1) : ∃ g : ℕ → Bool, ∀ i, tower g z i ∈ (f.1 i).1 := by
  have st (i) (y : (f.1 i).1) : ∃ c, lf c y.1 ∈ (f.1 (i+1)).1 := by
    obtain ⟨y,hy⟩ := y
    have e : DD '' (f.1 (i+1)).1 = (f.1 i).1 := congrArg Subtype.val (f.2.2 i)
    rw [← e] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    refine ⟨hd x 0,?_⟩
    change lf (hd x 0) (DD x) ∈ _
    rw [← DZ.lf_eq_hd (OM.Yh_sub_Xs ((f.1 (i+1)).2.1 hx))]
    exact (OM.inv_all (f.1 (i+1)).2.2.inv _ _).mpr hx
  choose q hq using st
  let r (i : ℕ) : (f.1 i).1 := Nat.rec ⟨z,by rw [f.2.1]; exact hz⟩ (fun i y => ⟨_,hq i y⟩) i
  refine ⟨fun i => q i (r i),fun i => ?_⟩
  have : tower (fun i => q i (r i)) z i = (r i).1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [tower,ih]
  rw [this]; exact (r i).2

lemma Lg_zero (inv : ∀ x, zsh 1 x ∈ A ↔ x ∈ A) (h : w ∈ Lg A) : ∃ z ∈ A, wd z 0 w.length = w := by
  obtain ⟨x,hx,a,e⟩ := h
  exact ⟨zsh a x,(OM.inv_all inv _ _).mpr hx,by rw [TT.wd_zsh,zero_add]; exact e⟩

/-- **Late actual occurrences of a root word follow any prescribed prefix of a path.** -/
theorem follow_prefix (f : Pth Y) (hw : w ∈ Lg Y.1) (k N : ℕ) : ∃ v ≥ N, seg v (v+w.length) = w ∧
    ∀ i ≤ k, seg (P^[i] v) (P^[i] (v+w.length)) ∈ Lg (f.1 i).1 := by
  obtain ⟨z,hz,e⟩ := Lg_zero Y.2.2.inv hw
  obtain ⟨g,hg⟩ := path_tower f hz
  have zX := OM.Yh_sub_Xs (Y.2.1 hz)
  obtain ⟨v,h1,h2,h3⟩ := copy_bits zX le_rfl (Int.natCast_nonneg w.length)
    (g := g) (t := k) (by rw [hull_eq]; exact (f.1 k).2.1 (hg k)) N
  refine ⟨v,h1,?_,fun i hi => desc_word zX h3 (fun j hj => (h2 j (by omega)).symm) (hg i)⟩
  have := agr_iff.mp (show Agr 0 (0+(w.length:ℤ)) _ _ from h3.sub le_rfl (by omega))
  rw [e,KR_wd (t := v) (by ring)] at this
  exact this.symm

/-! ### Guards -/

lemma long_grow (h : 3 ≤ n) (i : ℕ) : P^[i] v+n+i ≤ P^[i] (v+n) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have a := SQ.P_add3 (P^[i] v)
    have b := SQ.P_add_ge (show P^[i] v+3 ≤ P^[i] (v+n) by omega)
    omega

lemma guards (h1 : m+3 ≤ a) (h2 : b+3 ≤ n) (t : ℕ) :
    P^[t] m+3 ≤ left^[t] a ∧ right^[t] b+3 ≤ P^[t] n := by
  induction t with
  | zero => exact ⟨h1,h2⟩
  | succ t ih =>
    simp only [iterate_succ_apply']
    have a1 := SQ.P_add3 (P^[t] m)
    have a2 := P_mono ih.1
    have b1 := SQ.P_add3 (right^[t] b)
    have b2 := P_mono ih.2
    unfold left right
    unfold left at a2
    unfold right at b1 b2
    omega

lemma far_of_pads (t : ℕ) (l : ∀ i ≤ t, 1 ≤ left^[i] a ∧ left^[i] a ≤ right^[i] b)
    (h : Far 0 (left^[t] a) (right^[t] b)) : Far t a b := by
  have (i) (hi : i ≤ t) : Far i (left^[t-i] a) (right^[t-i] b) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      have := ih (by omega)
      rw [show t-i = t-(i+1)+1 by omega,iterate_succ_apply',iterate_succ_apply'] at this
      exact (Pairs.far_pad (l _ (by omega)).1 (l _ (by omega)).2).mp this
  have := this t le_rfl
  rwa [Nat.sub_self] at this

/-- **Recurrence of all full images of a word gives strong returns of every subword with three
letters to spare on each side.** -/
theorem strong_of_images (h1 : m+3 ≤ a) (ab : a ≤ b) (h2 : b+3 ≤ n)
    (h : ∀ t, Band.Rec (seg (P^[t] m) (P^[t] n))) : Strong a b := by
  refine (Pairs.far_strong ab).mp fun t => ?_
  have ord (i) : left^[i] a ≤ right^[i] b := by
    induction i with
    | zero => exact ab
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      have := P_mono ih
      unfold left right at *
      omega
  have g := guards h1 h2
  refine far_of_pads t (fun i _ => ⟨by have := (g i).1; omega,ord i⟩) ?_
  have big : Far 0 (P^[t] m) (P^[t] n) := by
    intro N
    obtain ⟨p,hp,e⟩ := h t N
    rw [length_seg] at e
    exact ⟨p,hp,e,rfl⟩
  exact big.sub (by have := (g t).1; omega) (ord t) (by have := (g t).2; omega)

/-! ### The test -/

/-- If the words of width `d` have no strong returns beyond some cut, every prefix of a path
can be continued to a later red level. -/
theorem red_dense (no : ∀ a ≥ M, ¬ Strong a (a+d)) (f : Pth Y) (hw : w ∈ Lg Y.1)
    (h6 : 6 ≤ w.length) (s m : ℕ) :
    ∃ g : Pth Y, (∀ i ≤ m, g.1 i = f.1 i) ∧ ∃ j > m, Red g.1 w s j := by
  let k := m+d
  obtain ⟨v,hv,e,hk⟩ := follow_prefix f hw k (s+M)
  by_contra! con
  have good (t : ℕ) : ∃ g : Pth Y, (∀ i ≤ k, g.1 i = f.1 i) ∧
      ∀ i ≤ k+t, seg (P^[i] v) (P^[i] (v+w.length)) ∈ Lg (g.1 i).1 := by
    induction t with
    | zero => exact ⟨f,fun _ _ => rfl,hk⟩
    | succ t ih =>
      obtain ⟨g,h1,h2⟩ := ih
      have a := h2 (k+t) le_rfl
      rw [← g.2.2] at a
      have nx := next_image a (P_iter_mono _ (Nat.le_add_right v _)) (g.1 (k+t+1)).2.1
        (g.1 (k+t+1)).2.2.inv
      rw [← iterate_succ_apply' P,← iterate_succ_apply' P] at nx
      by_cases q : seg (P^[k+t+1] v) (P^[k+t+1] (v+w.length)) ∈ Lg (g.1 (k+t+1)).1
      · refine ⟨g,h1,fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le hi with r | rfl
        · exact h2 i (by omega)
        · exact q
      · have ex : flip (g.1 (k+t+1)).1 ⊆ FC.Yh := by
          by_contra ex
          exact con g (fun i hi => h1 i (by omega)) (k+t+1) (by omega)
            ⟨by omega,ex,v,by omega,e,fun i hi => h2 i (by omega),q⟩
        obtain ⟨g',e1,e2⟩ := extend g (k+t) (A := FS.neg (g.1 (k+t+1)) ex)
          (by rw [FS.der_neg]; exact g.2.2 _)
        refine ⟨g',fun i hi => (e1 i (by omega)).trans (h1 i hi),fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le hi with r | rfl
        · rw [e1 i (by omega)]; exact h2 i (by omega)
        · change _ ∈ Lg (g'.1 (k+t+1)).1
          rw [e2]
          exact nx.resolve_left q
  have back (t : ℕ) : Band.Rec (seg (P^[k+t] v) (P^[k+t] (v+w.length))) := by
    obtain ⟨g,-,h⟩ := good t
    exact late_word (Lg_mono (g.1 _).2.1 (h _ le_rfl))
  have l := long_grow (v := v) (show 3 ≤ w.length by omega) k
  have lo := le_P_iter k v
  refine no (P^[k] v+3) (by omega) (strong_of_images (m := P^[k] v) (n := P^[k] (v+w.length)) le_rfl
    (by omega) (by omega) fun t => ?_)
  rw [← iterate_add_apply,← iterate_add_apply,add_comm t k]
  exact back t

/-- **In that case, on a residual set of paths every root word of length at least six has
arbitrarily late red levels for every threshold.** -/
theorem red_residual (no : ∀ a ≥ M, ¬ Strong a (a+d)) :
    {f : Pth Y | ∀ w ∈ Lg Y.1, 6 ≤ w.length → ∀ s n, ∃ j ≥ n, Red f.1 w s j} ∈ residual (Pth Y) := by
  have one (p : List Bool × ℕ × ℕ) : {f : Pth Y | p.1 ∈ Lg Y.1 → 6 ≤ p.1.length →
      ∃ j ≥ p.2.2, Red f.1 p.1 p.2.1 j} ∈ residual (Pth Y) := by
    obtain ⟨w,s,n⟩ := p
    by_cases hw : w ∈ Lg Y.1 ∧ 6 ≤ w.length
    swap
    · exact Filter.mem_of_superset Filter.univ_mem fun f _ h1 h2 => absurd ⟨h1,h2⟩ hw
    refine residual_of_dense_open ?_ ?_
    · refine isOpen_iff_mem_nhds.mpr fun f hf => ?_
      obtain ⟨j,hj,r⟩ := hf hw.1 hw.2
      exact Filter.mem_of_superset ((cyl_open f j).mem_nhds fun _ _ => rfl) fun g hg _ _ =>
        ⟨j,hj,r.congr hg⟩
    · refine dense_iff_inter_open.mpr fun U hU ⟨f,hf⟩ => ?_
      obtain ⟨m,hm⟩ := cyl_in hU hf
      obtain ⟨g,h1,j,h2,h3⟩ := red_dense no f hw.1 hw.2 s (m+n)
      exact ⟨g,hm g fun i hi => h1 i (by omega),fun _ _ => ⟨j,by change n ≤ j; omega,h3⟩⟩
  refine Filter.mem_of_superset (countable_iInter_mem.mpr one) fun f hf w h1 h2 s n => ?_
  exact mem_iInter.mp hf (w,s,n) h1 h2

/-- **The test.** If on a nonmeagre set of paths some root word of length at least six has only
finitely many red levels for some threshold, then for every width there are marked words with strong
returns at arbitrarily large cuts. -/
theorem path_test (h : ¬ IsMeagre {f : Pth Y | ∃ w ∈ Lg Y.1, 6 ≤ w.length ∧
    ∃ s, {j | Red f.1 w s j}.Finite}) (d M : ℕ) : ∃ a ≥ M, Strong a (a+d) := by
  by_contra! no
  refine h (Filter.mem_of_superset (red_residual (Y := Y) no) fun f hf => ?_)
  rintro ⟨w,h1,h2,s,fin⟩
  obtain ⟨n,hn⟩ := fin.bddAbove
  obtain ⟨j,hj,r⟩ := hf w h1 h2 s (n+1)
  have := hn r
  omega

/-- In particular some fixed cut `a ≥ 3` has arbitrarily late matches to its column at every
precision. -/
theorem path_test_cut (h : ¬ IsMeagre {f : Pth Y | ∃ w ∈ Lg Y.1, 6 ≤ w.length ∧
    ∃ s, {j | Red f.1 w s j}.Finite}) : ∃ a ≥ 3, ∀ n N, ∃ c ≥ N, phs n c = phs n a := by
  obtain ⟨a,ha,s⟩ := path_test h 0 3
  refine ⟨a,ha,fun n N => ?_⟩
  obtain ⟨c,hc,-,e⟩ := (Pairs.far_strong le_rfl).mpr s n N
  exact ⟨c,hc,e⟩

/-! ### Accumulation of the exposed nodes -/

/-- The union of the exposed nodes from level `n` on. -/
def Late (f : ℕ → Ms FC.Yh) (n : ℕ) : Set (ℤ → Bool) := {x | ∃ j ≥ n, Exposed (f j) ∧ x ∈ (f j).1}

lemma late_inv (f : ℕ → Ms FC.Yh) (n : ℕ) (m : ℤ) (h : z ∈ closure (Late f n)) :
    zsh m z ∈ closure (Late f n) :=
  map_mem_closure (OM.continuous_zsh m) h fun _ ⟨j,h1,h2,h3⟩ =>
    ⟨j,h1,h2,(OM.inv_all (f j).2.2.inv _ _).mpr h3⟩

theorem accumulate {f : Pth Y} (hf : ∀ w ∈ Lg Y.1, 6 ≤ w.length → ∀ s n, ∃ j ≥ n, Red f.1 w s j) :
    ∃ A, MinSub A ∧ flip A ⊆ FC.Yh ∧ ∀ n, A ⊆ closure (Late f.1 n) := by
  obtain ⟨w,hw,l⟩ := FS.some_word Y.2.2.ne 6
  have pt (n : ℕ) : ∃ z ∈ Late f.1 n, ∀ (i : ℤ) (m : ℕ), -(n:ℤ) ≤ i → i+m ≤ n →
      Tgt.IsFactor (wd (cpl z) i m) := by
    obtain ⟨j,hj,r⟩ := hf w hw l.ge 0 (2*n)
    obtain ⟨x,-,-,g⟩ := r.exchanged
    obtain ⟨z,hz,e⟩ := Lg_zero (f.1 j).2.2.inv g
    have big := long_grow (v := x) (show 3 ≤ w.length by omega) j
    refine ⟨zsh n z,⟨j,by omega,r.2.1,(OM.inv_all (f.1 j).2.2.inv _ _).mpr hz⟩,fun i m h1 h2 => ?_⟩
    rw [OM.cpl_zsh,TT.wd_zsh]
    have t := congrArg cw e
    rw [DZ.cw_cw,← DZ.wd_cpl',DZ.length_cw,length_seg] at t
    refine DZ.isFactor_infix (w := wd (cpl z) 0 (P^[j] (x+w.length)-P^[j] x))
      (FG.wd_infix _ (by omega) (by omega)) ?_
    rw [t]
    exact FS.factor_seg _ _ (by omega)
  choose p hp hq using pt
  obtain ⟨y,-,hy⟩ := cluster isClosed_univ p fun n => mem_univ _
  let T : Set (ℤ → Bool) := {x | cpl x ∈ FC.Yh} ∩ ⋂ n, closure (Late f.1 n)
  have yT : y ∈ T := by
    refine ⟨DZ.mem_Yh_iff.mpr fun i m => ?_,mem_iInter.mpr fun N => ?_⟩
    · obtain ⟨n,hn,e⟩ := hy (i.natAbs+m) (i.natAbs+m)
      have : wd (cpl y) i m = wd (cpl (p n)) i m := by
        rw [DZ.wd_cpl',DZ.wd_cpl',agr_iff.mp (e.sub (by omega) (by omega))]
      rw [this]
      exact hq n i m (by omega) (by omega)
    · refine closed_mem isClosed_closure fun s => ?_
      obtain ⟨n,hn,e⟩ := hy s N
      obtain ⟨j,h1,h2⟩ := hp n
      exact ⟨p n,subset_closure ⟨j,by omega,h2⟩,e⟩
  have cT : IsClosed T := (OM.isClosed_Yh.preimage OM.continuous_cpl).inter
    (isClosed_iInter fun _ => isClosed_closure)
  have iT (x) : zsh 1 x ∈ T ↔ x ∈ T := by
    refine and_congr ?_ ?_
    · change cpl (zsh 1 x) ∈ FC.Yh ↔ _
      rw [OM.cpl_zsh]; exact OM.Yh_inv _
    · simp only [mem_iInter]
      refine forall_congr' fun n => ⟨fun h => ?_,late_inv _ _ _⟩
      have := late_inv _ _ (-1) h
      rwa [TT.zsh_zsh,neg_add_cancel,TT.zsh_zero] at this
  obtain ⟨A,sub,hA⟩ := OM.exists_minSub ⟨y,yT⟩ cT iT
  refine ⟨A,hA,fun x hx => ?_,fun n x hx => mem_iInter.mp (sub hx).2 n⟩
  have := (sub hx).1
  change cpl (cpl x) ∈ FC.Yh at this
  rwa [OM.cpl_cpl] at this

/-- **If the conclusion of the test fails, then on a residual set of paths the exposed nodes
accumulate on a minimal system whose exchange lies in the hull.** -/
theorem accumulate_residual (no : ∀ a ≥ M, ¬ Strong a (a+d)) :
    {f : Pth Y | ∃ A, MinSub A ∧ flip A ⊆ FC.Yh ∧ ∀ n, A ⊆ closure (Late f.1 n)} ∈ residual (Pth Y) :=
  Filter.mem_of_superset (red_residual no) fun _ h => accumulate h

/-- **The simpler sufficient condition.** -/
theorem simple_test (h : ¬ IsMeagre {f : Pth Y | Disjoint (closure (Late f.1 0)) (flip FC.Yh)})
    (d M : ℕ) : ∃ a ≥ M, Strong a (a+d) := by
  by_contra! no
  refine h (Filter.mem_of_superset (accumulate_residual (Y := Y) no) fun f hf dis => ?_)
  obtain ⟨A,hA,s,t⟩ := hf
  obtain ⟨x,hx⟩ := hA.ne
  refine disjoint_left.mp dis (t 0 hx) (s ?_)
  change cpl (cpl x) ∈ A
  rwa [OM.cpl_cpl]

end Kol.Lp
