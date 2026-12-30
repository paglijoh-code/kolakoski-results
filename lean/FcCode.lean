import FcRow
import Mathlib.Topology.Homeomorph.Lemmas

/-! results/structure/finite-covers, Lemma 1: the addresses of the members of X_{p,q}. -/
namespace Kol.Fc
open Kol.Oa (vl vl_pos)

variable {p q : ℕ}

/-- The pairs (a,j) of a letter a and an offset j in a run of length a. -/
abbrev D (p q : ℕ) := Σ a : Bool, Fin (vl p q a)

/-- An address: the letter at the origin, and for every level the letter of the next level with the
offset of the origin in its run. -/
abbrev Ad (p q : ℕ) := Bool × (ℕ → D p q)

/-- The approximation of depth N to the sequence with a given address. -/
noncomputable def ap : ℕ → Bool → (ℕ → D p q) → Row
  | 0, a, _ => fun _ => a
  | N+1, a, w => lf p q a (w 0).2 (ap N (w 0).1 fun i => w (i+1))

/-- The sequence with a given address. -/
noncomputable def dec (a : Bool) (w : ℕ → D p q) : Row := fun t => ap t.natAbs a w t

lemma ap_congr {N : ℕ} {a : Bool} {w w' : ℕ → D p q} (h : ∀ i < N, w i = w' i) :
    ap N a w = ap N a w' := by
  induction N generalizing a w w' with
  | zero => rfl
  | succ N ih => rw [ap,ap,h 0 (by omega),ih fun i hi => h (i+1) (by omega)]

section
variable (hp : 1 ≤ p) (hq : p < q)
include hp hq

lemma ap_zero (N : ℕ) (a : Bool) (w : ℕ → D p q) : ap N a w 0 = a := by
  induction N generalizing a w with
  | zero => rfl
  | succ N ih => exact lf_zero hp hq a (by rw [ih]; exact (w 0).2.2)

lemma ap_agree {N M : ℕ} (h : N ≤ M) (a : Bool) (w : ℕ → D p q) {t : ℤ} (h1 : -(N:ℤ) ≤ t)
    (h2 : t ≤ N) : ap N a w t = ap M a w t := by
  induction N generalizing M a w t with
  | zero =>
    obtain rfl : t = 0 := by omega
    rw [ap_zero hp hq,ap_zero hp hq]
  | succ N ih =>
    obtain ⟨M,rfl⟩ : ∃ K, M = K+1 := ⟨M-1,by omega⟩
    exact lf_agree hp hq (by rw [ap_zero hp hq]; exact (w 0).2.2)
      (fun i i1 i2 => ih (by omega) _ _ i1 i2) h1 h2

lemma dec_ap (N : ℕ) (a : Bool) (w : ℕ → D p q) {t : ℤ} (h1 : -(N:ℤ) ≤ t) (h2 : t ≤ N) :
    dec a w t = ap N a w t := ap_agree hp hq (by omega) a w (by omega) (by omega)

lemma dec_zero (a : Bool) (w : ℕ → D p q) : dec a w 0 = a := ap_zero hp hq _ a w

/-- The run lengths of the sequence with the address (a; w 0, w 1, …) have the address
(a₁; w 1, …), where w 0 = (a₁,j). -/
theorem dec_succ (a : Bool) (w : ℕ → D p q) :
    dec a w = lf p q a (w 0).2 (dec (w 0).1 fun i => w (i+1)) := by
  funext t
  rw [dec_ap hp hq (t.natAbs+1) a w (by omega) (by omega)]
  have e (i : ℤ) (i1 : -(t.natAbs : ℤ) ≤ i) (i2 : i ≤ t.natAbs) :
      ap t.natAbs (w 0).1 (fun i => w (i+1)) i = dec (w 0).1 (fun i => w (i+1)) i :=
    (dec_ap hp hq t.natAbs (w 0).1 (fun i => w (i+1)) i1 i2).symm
  have b : ((w 0).2 : ℕ) < vl p q (ap t.natAbs (w 0).1 (fun i => w (i+1)) 0) := by
    rw [ap_zero hp hq]; exact (w 0).2.2
  exact lf_agree hp hq (h := t.natAbs) b e (by omega) (by omega)

lemma dec_exp (a : Bool) (w : ℕ → D p q) :
    Exp p q (dec (w 0).1 fun i => w (i+1)) (dec a w) := by
  have := exp_lf hp hq a (w 0).2 (dec (w 0).1 fun i => w (i+1))
  rwa [← dec_succ hp hq] at this

/-- **Lemma 1**: every address occurs. -/
theorem dec_mem (a : Bool) (w : ℕ → D p q) : dec a w ∈ X p q := by
  intro h
  induction h generalizing a w with
  | zero => trivial
  | succ h ih => exact ⟨_,ih (w 0).1 (fun i => w (i+1)),dec_exp hp hq a w⟩

/-- **Lemma 1**: the address is determined by the sequence. -/
theorem dec_inj {a a' : Bool} {w w' : ℕ → D p q} (h : dec a w = dec a' w') : a = a' ∧ w = w' := by
  have e0 := congrFun h 0
  rw [dec_zero hp hq,dec_zero hp hq] at e0
  refine ⟨e0,funext fun i => ?_⟩
  have key {a a' : Bool} {w w' : ℕ → D p q} (h : dec a w = dec a' w') : w 0 = w' 0 ∧
      dec (w 0).1 (fun i => w (i+1)) = dec (w' 0).1 fun i => w' (i+1) := by
    rw [dec_succ hp hq,dec_succ hp hq a'] at h
    obtain ⟨-,h2,h3⟩ := lf_inj hp hq (y := dec (w 0).1 fun i => w (i+1))
      (y' := dec (w' 0).1 fun i => w' (i+1)) (by rw [dec_zero hp hq]; exact (w 0).2.2)
      (by rw [dec_zero hp hq]; exact (w' 0).2.2) h
    have h1 := congrFun h3 0
    rw [dec_zero hp hq,dec_zero hp hq] at h1
    refine ⟨?_,h3⟩
    rcases e : w 0 with ⟨b,j⟩
    rcases e' : w' 0 with ⟨b',j'⟩
    rw [e,e'] at h1 h2
    dsimp only at h1 h2
    subst h1
    rw [Fin.ext h2]
  clear e0
  induction i generalizing a a' w w' with
  | zero => exact (key h).1
  | succ i ih => exact ih (key h).2

/-- **Lemma 1**: every member of X has an address. -/
theorem exists_dec {x : Row} (hx : x ∈ X p q) : ∃ w : ℕ → D p q, dec (x 0) w = x := by
  classical
  have ch (x : X p q) : ∃ y : X p q, ∃ n : ℕ, n < vl p q (y.1 0) ∧ x.1 = lf p q (x.1 0) n y.1 := by
    obtain ⟨y,hy,n,h1,h2⟩ := X_child hp hq x.2
    exact ⟨⟨y,hy⟩,n,h1,h2⟩
  choose f n h1 h2 using ch
  let w (x : X p q) (i : ℕ) : D p q := ⟨(f^[i+1] x).1 0,n (f^[i] x),by
    rw [Function.iterate_succ_apply']; exact h1 _⟩
  have ws (x : X p q) (i : ℕ) : w x (i+1) = w (f x) i := rfl
  have E (N : ℕ) : ∀ (x : X p q) (t : ℤ), -(N:ℤ) ≤ t → t ≤ N → ap N (x.1 0) (w x) t = x.1 t := by
    induction N with
    | zero => intro x t a b; obtain rfl : t = 0 := by omega
              rfl
    | succ N ih =>
      intro x t a b
      conv_rhs => rw [h2 x]
      exact lf_agree hp hq (by rw [ap_zero hp hq]; exact (w x 0).2.2)
        (fun i i1 i2 => ih (f x) i i1 i2) a b
  refine ⟨w ⟨x,hx⟩,funext fun t => ?_⟩
  exact E _ ⟨x,hx⟩ t (by omega) (by omega)

omit hp hq in
lemma dec_cont : Continuous fun z : Ad p q => dec z.1 z.2 := by
  refine continuous_pi fun t => continuous_iff_continuousAt.2 fun z => ?_
  refine (continuousAt_const (y := dec z.1 z.2 t)).congr ?_
  have o1 : IsOpen {z' : Ad p q | z'.1 = z.1} :=
    (isOpen_discrete ({z.1} : Set Bool)).preimage (continuous_fst : Continuous (Prod.fst : Ad p q → Bool))
  have o2 : IsOpen {z' : Ad p q | ∀ i ∈ Finset.range t.natAbs, z'.2 i = z.2 i} := by
    have : {z' : Ad p q | ∀ i ∈ Finset.range t.natAbs, z'.2 i = z.2 i} =
        ⋂ i ∈ Finset.range t.natAbs, (fun z' : Ad p q => z'.2 i)⁻¹' {z.2 i} := by
      ext; simp
    rw [this]
    exact isOpen_biInter_finset fun i _ =>
      (isOpen_discrete _).preimage ((continuous_apply i).comp continuous_snd)
  filter_upwards [o1.mem_nhds rfl,o2.mem_nhds fun _ _ => rfl] with z' h1 h2
  change ap _ _ _ t = ap _ _ _ t
  rw [h1,ap_congr fun i hi => h2 i (Finset.mem_range.2 hi)]

/-- **Lemma 1**: x ↦ address is a homeomorphism of X onto {p,q} × D^ℕ. (Here its inverse.) -/
noncomputable def adr : Ad p q ≃ₜ X p q := by
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun z : Ad p q => (⟨dec z.1 z.2,dec_mem hp hq _ _⟩ : X p q)) ⟨?_,?_⟩) ?_
  · intro z z' h
    obtain ⟨h1,h2⟩ := dec_inj hp hq (congrArg Subtype.val h)
    exact Prod.ext h1 h2
  · intro x
    obtain ⟨w,hw⟩ := exists_dec hp hq x.2
    exact ⟨(x.1 0,w),Subtype.ext hw⟩
  · exact (dec_cont).subtype_mk _

lemma adr_val (z : Ad p q) : (adr hp hq z).1 = dec z.1 z.2 := rfl

lemma X_compact : CompactSpace (X p q) := (adr hp hq).compactSpace

lemma X_nonempty : Nonempty (X p q) :=
  ⟨adr hp hq (false,fun _ => ⟨false,0,vl_pos hp hq false⟩)⟩

/-- Every member of X contains both letters. -/
lemma X_both {x : Row} (hx : x ∈ X p q) (c : Bool) : ∃ t, x t = c := by
  obtain ⟨y,-,s,a,h⟩ := hx 1
  by_cases g : a = c
  · exact ⟨s 0,by rw [h.at hp hq]; simpa using g⟩
  · refine ⟨s 1,?_⟩
    rw [h.at hp hq]
    cases a <;> cases c <;> simp_all
end

lemma sh_cont (k : ℤ) : Continuous fun x : X p q => sh k x.1 :=
  continuous_pi fun i => (continuous_apply (i+k)).comp continuous_subtype_val

/-- The shift on X. -/
def Sx (p q : ℕ) : X p q ≃ₜ X p q where
  toFun x := ⟨sh 1 x.1,X_sh x.2 1⟩
  invFun x := ⟨sh (-1) x.1,X_sh x.2 (-1)⟩
  left_inv x := Subtype.ext (by dsimp only; rw [sh_sh]; exact sh_zero _)
  right_inv x := Subtype.ext (by dsimp only; rw [sh_sh]; exact sh_zero _)
  continuous_toFun := (sh_cont 1).subtype_mk _
  continuous_invFun := (sh_cont (-1)).subtype_mk _

end Kol.Fc
#print axioms Kol.Fc.adr
