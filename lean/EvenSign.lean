import FinCycle
import FinStay

/-! even-double, "When equal parity pairs force exact returns": the sign s(Y) of a free step. -/
namespace Kol.FS
open List Set TT TZ OM FG DZ Function
variable {A B Y Z W V : Set (ℤ → Bool)} {x z w : ℤ → Bool} {m n s e : ℕ} {c : Bool}

open Classical in
/-- The starting colour of the lift of z into W: true (the letter 2) if a point of W starts a run
with 2 at the origin and has derivative z. This is the colour 1+β(z) of the note. -/
noncomputable def col (W : Set (ℤ → Bool)) (z : ℤ → Bool) : Bool :=
  decide (∃ w ∈ W, IsRS w 0 ∧ w 0 = true ∧ Dz w = z)

/-- A locked subsystem of X. -/
structure Lk (W : Set (ℤ → Bool)) : Prop where
  min : MinSub W
  sub : W ⊆ Xs
  ne : flip W ≠ W

lemma Lk.apart (h : Lk W) (hx : x ∈ W) : cpl x ∉ W := fun q =>
  h.ne (eq_of_mem h.min.cpl h.min (x := x) q hx)

/-- At a locked step the colour is well defined. -/
theorem Lk.col_eq (h : Lk W) (hw : w ∈ W) (r : IsRS w 0) : col W (Dz w) = w 0 := by
  classical
  unfold col
  cases e : w 0
  · refine decide_eq_false ?_
    rintro ⟨v,hv,rv,ev,dv⟩
    have a : v ∈ Q true := ⟨h.sub hv,rv,ev⟩
    have b : cpl w ∈ Q true := cpl_mem_Q ⟨h.sub hw,r,e⟩
    have := lift_unique a b (by rw [dv,Dz_cpl])
    exact h.apart hw (this ▸ hv)
  · exact decide_eq_true ⟨w,hw,r,e,rfl⟩

lemma lifts (inv : ∀ x, zsh 1 x ∈ W ↔ x ∈ W) (sub : W ⊆ Xs) (hz : z ∈ DD '' W) :
    ∃ w ∈ W, IsRS w 0 ∧ Dz w = z := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨hd x,(inv_all inv _ _).2 hx,isRS_hd (noTri_of_mem_Xs (sub hx)),rfl⟩

lemma next_run (inv : ∀ x, zsh 1 x ∈ W ↔ x ∈ W) (sub : W ⊆ Xs) (hw : w ∈ W) (r : IsRS w 0) :
    zsh (val (Dz w 0)) w ∈ W ∧ IsRS (zsh (val (Dz w 0)) w) 0 ∧
      zsh (val (Dz w 0)) w 0 = !w 0 ∧ Dz (zsh (val (Dz w 0)) w) = zsh 1 (Dz w) := by
  obtain ⟨a,b⟩ := next_mem_Q (x := w) (c := w 0) ⟨sub hw,r,rfl⟩
  exact ⟨(inv_all inv _ _).2 hw,a.2.1,a.2.2,b⟩

/-- The colour flips under the shift. -/
theorem Lk.col_shift (h : Lk W) (hz : z ∈ DD '' W) : col W (zsh 1 z) = !col W z := by
  obtain ⟨w,hw,r,rfl⟩ := lifts h.min.inv h.sub hz
  obtain ⟨a,b,c,d⟩ := next_run h.min.inv h.sub hw r
  rw [← d,h.col_eq a b,c,h.col_eq hw r]

/-- A function on the derivative that comes from a continuous function on W is continuous. -/
lemma down {f g : (ℤ → Bool) → Bool} (inv : ∀ x, zsh 1 x ∈ W ↔ x ∈ W) (sub : W ⊆ Xs)
    (hg : ∀ c, IsClosed {w ∈ W | g w = c})
    (h : ∀ w ∈ W, IsRS w 0 → f (Dz w) = g w) (c : Bool) : IsClosed {z ∈ DD '' W | f z = c} := by
  have e : {z ∈ DD '' W | f z = c} = Dz '' ({w ∈ W | g w = c} ∩ Bs) := by
    ext z
    constructor
    · rintro ⟨hz,q⟩
      obtain ⟨w,hw,r,rfl⟩ := lifts inv sub hz
      exact ⟨w,⟨⟨hw,by rw [← h w hw r]; exact q⟩,mem_Bs_iff.2 r⟩,rfl⟩
    · rintro ⟨w,⟨⟨hw,q⟩,r⟩,rfl⟩
      have r := mem_Bs_iff.1 r
      exact ⟨⟨w,hw,DD_of_isRS r⟩,by rw [h w hw r]; exact q⟩
  rw [e]
  exact (((hg c).inter isClopen_Bs.1).isCompact.image continuous_Dz).isClosed

/-- The colour is a continuous function on Z. -/
theorem Lk.col_closed (h : Lk W) (c : Bool) : IsClosed {z ∈ DD '' W | col W z = c} :=
  down h.min.inv h.sub
    (fun _ => h.min.closed.inter (isClosed_eq (continuous_apply (0 : ℤ)) continuous_const))
    (fun _ hw r => h.col_eq hw r) c

/-- A continuous invariant function on a minimal subsystem is constant. -/
lemma const_of_min (hZ : MinSub Z) {f : (ℤ → Bool) → Bool}
    (cl : ∀ c, IsClosed {z ∈ Z | f z = c}) (inv : ∀ z ∈ Z, f (zsh 1 z) = f z) :
    ∃ c, ∀ z ∈ Z, f z = c := by
  obtain ⟨y,hy⟩ := hZ.ne
  refine ⟨f y,fun z hz => ?_⟩
  have := hZ.min {z ∈ Z | f z = f y} (fun _ h => h.1) ⟨y,hy,rfl⟩ (cl _) fun x => by
    constructor
    · rintro ⟨a,b⟩
      have a := (hZ.inv x).1 a
      exact ⟨a,by rw [← inv x a]; exact b⟩
    · rintro ⟨a,b⟩
      exact ⟨(hZ.inv x).2 a,by rw [inv x a]; exact b⟩
  rw [← this] at hz
  exact hz.2

lemma xor_closed {f g : (ℤ → Bool) → Bool} (hf : ∀ c, IsClosed {z ∈ Z | f z = c})
    (hg : ∀ c, IsClosed {z ∈ Z | g z = c}) (c : Bool) : IsClosed {z ∈ Z | (f z ^^ g z) = c} := by
  have : {z ∈ Z | (f z ^^ g z) = c} = ({z ∈ Z | f z = false} ∩ {z ∈ Z | g z = c}) ∪
      ({z ∈ Z | f z = true} ∩ {z ∈ Z | g z = !c}) := by
    ext z
    simp only [Set.mem_ofPred_eq,mem_union,mem_inter_iff]
    cases f z <;> cases g z <;> cases c <;> simp
  rw [this]
  exact ((hf _).inter (hg _)).union ((hf _).inter (hg _))

lemma flip_closed {f : (ℤ → Bool) → Bool} (s : flip Z = Z) (hf : ∀ c, IsClosed {z ∈ Z | f z = c})
    (c : Bool) : IsClosed {z ∈ Z | f (cpl z) = c} := by
  have : {z ∈ Z | f (cpl z) = c} = cpl ⁻¹' {z ∈ Z | f z = c} := by
    ext z
    have : z ∈ Z ↔ cpl z ∈ Z := by
      conv_lhs => rw [← s]
      rfl
    exact and_congr_left fun _ => this
  rw [this]; exact (hf c).preimage continuous_cpl

/-- s(Y) = β(Jz)+β(z) does not depend on z. -/
theorem sign_const (h : Lk W) (hZ : MinSub (DD '' W)) (s : flip (DD '' W) = DD '' W) :
    ∃ c, ∀ z ∈ DD '' W, (col W (cpl z) ^^ col W z) = c := by
  refine const_of_min hZ (f := fun z => col W (cpl z) ^^ col W z)
    (xor_closed (flip_closed s h.col_closed) h.col_closed) fun z hz => ?_
  have hz' : cpl z ∈ DD '' W := by rw [← s] at hz; exact hz
  rw [cpl_zsh,h.col_shift hz,h.col_shift hz']
  cases col W (cpl z) <;> cases col W z <;> rfl

/-- The point of W above z. -/
noncomputable def above (W : Set (ℤ → Bool)) (z : ℤ → Bool) : ℤ → Bool := lf (col W z) z

lemma Lk.above_eq (h : Lk W) (hw : w ∈ W) (r : IsRS w 0) : above W (Dz w) = w := by
  have q : w ∈ Q (w 0) := ⟨h.sub hw,r,rfl⟩
  have d : Dz w ∈ Xs := Dz_mem_Xs (h.sub hw) r
  unfold above
  rw [h.col_eq hw r]
  exact lift_unique (lf_mem d _) q (Dz_lf d _)

/-- The example of the note: a free step followed by two locked steps has s = 0. -/
theorem two_locks (h : Lk W) (hV : Lk V) (e : DD '' V = W) (hZ : MinSub (DD '' W))
    (s : flip (DD '' W) = DD '' W) : ∀ z ∈ DD '' W, col W (cpl z) = col W z := by
  let f : (ℤ → Bool) → Bool := fun z => col V (above W z)
  have fe (w) (hw : w ∈ W) (r : IsRS w 0) : f (Dz w) = col V w := by
    simp only [f]; rw [h.above_eq hw r]
  have fc : ∀ c, IsClosed {z ∈ DD '' W | f z = c} :=
    down h.min.inv h.sub (fun c => by have := hV.col_closed c; rwa [e] at this) fe
  have flips (w) (hw : w ∈ W) (b : Bool) :
      col V (zsh (val b) w) = (col V w ^^ !b) := by
    have one (w) (hw : w ∈ W) : col V (zsh 1 w) = !col V w := hV.col_shift (e.symm ▸ hw)
    cases b
    · change col V (zsh 1 w) = _
      rw [one w hw]; simp
    · change col V (zsh (1+1) w) = _
      rw [← zsh_zsh,one _ ((h.min.inv w).2 hw),one w hw]; simp
  have fs (z) (hz : z ∈ DD '' W) : f (zsh 1 z) = (f z ^^ !z 0) := by
    obtain ⟨w,hw,r,rfl⟩ := lifts h.min.inv h.sub hz
    obtain ⟨a,b,-,d⟩ := next_run h.min.inv h.sub hw r
    rw [← d,fe _ a b,fe w hw r,flips w hw]
  have mem (z) (hz : z ∈ DD '' W) : cpl z ∈ DD '' W := by rw [← s] at hz; exact hz
  obtain ⟨c,hc⟩ := const_of_min hZ (f := fun z => (f (cpl z) ^^ f z) ^^ col W z)
    (xor_closed (xor_closed (flip_closed s fc) fc) h.col_closed) fun z hz => by
      have a := fs _ (mem z hz)
      rw [cpl_zsh,a,fs z hz,h.col_shift hz]
      change ((f (cpl z) ^^ !!z 0) ^^ (f z ^^ !z 0) ^^ !col W z) = _
      cases f (cpl z) <;> cases f z <;> cases z 0 <;> cases col W z <;> rfl
  intro z hz
  have a := hc z hz
  have b := hc _ (mem z hz)
  simp only [cpl_cpl] at a b
  rw [← b] at a
  revert a
  cases f (cpl z) <;> cases f z <;> cases col W z <;> cases col W (cpl z) <;> simp

lemma lk_of (Y : Ms FC.Yh) (h : flip Y.1 ≠ Y.1) : Lk Y.1 := ⟨Y.2.2,Y.2.1.trans Yh_sub_Xs,h⟩

/-- Steps in the direction of expansion: the step into Z = Y⁺ is free, the next step is locked, and
s(Y) = 0. -/
def Even (fin : Finite (Ms FC.Yh)) (Y : Ms FC.Yh) : Prop :=
  ∀ z ∈ (plus fin Y).1, col (plus fin (plus fin Y)).1 (cpl z) = col (plus fin (plus fin Y)).1 z

lemma plus_locked (fin : Finite (Ms FC.Yh)) (o : FC.Yh ≠ Xs) (Y : Ms FC.Yh)
    (f : flip Y.1 = Y.1) : flip (plus fin Y).1 ≠ (plus fin Y).1 := fun q => by
  have e : der (dc_base BY) (plus fin Y) = Y := Subtype.ext (der_plus fin Y)
  exact no_two o (plus fin Y) q (by rw [e]; exact f)

/-- s(Y) is well defined at every free step. -/
theorem sign (fin : Finite (Ms FC.Yh)) (o : FC.Yh ≠ Xs) (Y : Ms FC.Yh)
    (f : flip (plus fin Y).1 = (plus fin Y).1) : ∃ c, ∀ z ∈ (plus fin Y).1,
      (col (plus fin (plus fin Y)).1 (cpl z) ^^ col (plus fin (plus fin Y)).1 z) = c := by
  have e := der_plus fin (plus fin Y)
  have := sign_const (lk_of _ (plus_locked fin o _ f)) (by rw [e]; exact (plus fin Y).2.2)
    (by rw [e]; exact f)
  rwa [e] at this

/-- s(Y) = 0 if the free step is followed by two locked steps. -/
theorem even_of_locks (fin : Finite (Ms FC.Yh)) (o : FC.Yh ≠ Xs) (Y : Ms FC.Yh)
    (f : flip (plus fin Y).1 = (plus fin Y).1)
    (g : flip (plus fin (plus fin (plus fin Y))).1 ≠ (plus fin (plus fin (plus fin Y))).1) :
    Even fin Y := by
  have e := der_plus fin (plus fin Y)
  have := two_locks (lk_of _ (plus_locked fin o _ f)) (lk_of _ g) (der_plus fin _)
    (by rw [e]; exact (plus fin Y).2.2) (by rw [e]; exact f)
  rwa [e] at this

/-- In a long word of Z at an actual cut, the colour is the parity of the cut. -/
theorem col_cut (fin : Finite (Ms FC.Yh)) {L : ℕ} (hL : ∀ Y : Ms FC.Yh, flip Y.1 ≠ Y.1 →
      ∀ v ∈ Lg Y.1, L ≤ v.length → ¬ Tgt.IsFactor (cw v)) (Z : Ms FC.Yh)
    (k : flip (plus fin Z).1 ≠ (plus fin Z).1) (l : s+L ≤ e) (hz : z ∈ Z.1)
    (h : wd z 0 (seg s e).length = seg s e) : col (plus fin Z).1 z = s.bodd := by
  have K := lk_of _ k
  have mem : seg s e ∈ Lg Z.1 := ⟨z,hz,0,h⟩
  rw [← der_plus fin Z] at hz
  obtain ⟨w,hw,r,rfl⟩ := lifts K.min.inv K.sub hz
  rw [K.col_eq hw r]
  refine (stay_step fin hL Z l mem).2 k _ ?_
  have := (wd_Dz_iff (noTri_of_mem_Xs (K.sub hw)) r _).1 h
  exact Lg_infix (prefix_append _ _).isInfix ⟨w,hw,0,this⟩

end Kol.FS
#print axioms Kol.FS.sign
#print axioms Kol.FS.even_of_locks
#print axioms Kol.FS.col_cut
