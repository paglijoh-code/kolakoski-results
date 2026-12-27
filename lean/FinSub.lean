import KolakoskiCore.DZPhase
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Set.Card

/-! finitely-many-subsystems, sections 2.1 to 2.3: minimal subsystems of a D-closed set, the lifting
lemma and the machinery behind the criterion for finiteness. -/
namespace Kol.FS
open List Set TT TZ OM FG DZ
variable {W A B Y Z : Set (ℤ → Bool)} {x : ℤ → Bool} {m n : ℕ}

/-- D-closed: nonempty, closed, shift invariant, and closed under the derivative. -/
structure DC (W : Set (ℤ → Bool)) : Prop where
  ne : W.Nonempty
  closed : IsClosed W
  inv : ∀ x, zsh 1 x ∈ W ↔ x ∈ W
  sub : W ⊆ Xs
  der : ∀ x ∈ W, DD x ∈ W

lemma DC.noTri (h : DC W) (x) (hx : x ∈ W) : NoTri x := noTri_of_mem_Xs (h.sub hx)

lemma dc_base (B : Base) : DC B.Z :=
  ⟨B.ne,B.closed,B.inv,B.sub,fun x hx => B.der.subset ⟨x,hx,rfl⟩⟩

/-- The definition of the note reads the derivative only at points with a run start at 0. -/
lemma dc_iff (ne : W.Nonempty) (cl : IsClosed W) (inv : ∀ x, zsh 1 x ∈ W ↔ x ∈ W) (sub : W ⊆ Xs) :
    DC W ↔ ∀ x ∈ W, x (-1) ≠ x 0 → Dz x ∈ W := by
  constructor
  · intro h x hx r
    rw [← DD_of_isRS (x := x) (by simpa [IsRS] using r)]
    exact h.der x hx
  · intro h
    refine ⟨ne,cl,inv,sub,fun x hx => ?_⟩
    have r := isRS_hd (noTri_of_mem_Xs (sub hx))
    exact h _ ((inv_all inv _ _).2 hx) (by simpa [IsRS] using r)

lemma image_eq_DA (hN : ∀ x ∈ A, NoTri x) (hi : ∀ x, zsh 1 x ∈ A ↔ x ∈ A) : DD '' A = DA A := by
  ext z; constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hd x,⟨(inv_all hi _ _).2 hx,mem_Bs_iff.2 (isRS_hd (hN x hx))⟩,rfl⟩
  · rintro ⟨x,⟨hx,hB⟩,rfl⟩
    exact ⟨x,hx,DD_of_isRS (mem_Bs_iff.1 hB)⟩

/-- The minimal subsystems inside W. -/
def Ms (W : Set (ℤ → Bool)) : Type := {A : Set (ℤ → Bool) // A ⊆ W ∧ MinSub A}

/-- The derivative on the minimal subsystems of a D-closed set. -/
def der (h : DC W) (A : Ms W) : Ms W := ⟨DD '' A.1,
  by rintro _ ⟨x,hx,rfl⟩; exact h.der x (A.2.1 hx),
  by
    have hN := fun x hx => h.noTri x (A.2.1 hx)
    rw [image_eq_DA hN A.2.2.inv]; exact A.2.2.deriv hN⟩

/-- Exchange of the two letters. -/
def flip (A : Set (ℤ → Bool)) : Set (ℤ → Bool) := OM.cpl ⁻¹' A

lemma flip_flip (A : Set (ℤ → Bool)) : flip (flip A) = A := by
  ext x; simp [flip,cpl_cpl]

lemma flip_mono (h : A ⊆ B) : flip A ⊆ flip B := preimage_mono h

lemma DD_flip (A : Set (ℤ → Bool)) : DD '' flip A = DD '' A := by
  ext z; constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨cpl x,hx,DD_cpl x⟩
  · rintro ⟨x,hx,rfl⟩; exact ⟨cpl x,by simpa [flip,cpl_cpl] using hx,DD_cpl x⟩

lemma Lg_flip {w : List Bool} : w ∈ Lg (flip A) ↔ cw w ∈ Lg A := by
  have l : (cw w).length = w.length := by simp [cw]
  constructor
  · rintro ⟨x,hx,a,ha⟩
    exact ⟨cpl x,hx,a,by rw [l,wd_cpl,ha]; rfl⟩
  · rintro ⟨x,hx,a,ha⟩
    refine ⟨cpl x,by simpa [flip,cpl_cpl] using hx,a,?_⟩
    rw [l] at ha
    rw [wd_cpl,ha]
    exact cw_cw w

lemma sub_of_words (hc : IsClosed B) (hi : ∀ x, zsh 1 x ∈ B ↔ x ∈ B)
    (h : ∀ w ∈ Lg A, w ∈ Lg B) : A ⊆ B := fun _ hx =>
  mem_of_words hc hi fun _ => h _ (wd_mem_Lg hx _ _)

/-- Two minimal subsystems with a common point are equal. -/
lemma eq_of_mem (a : MinSub A) (b : MinSub B) (h : x ∈ A) (k : x ∈ B) : A = B := by
  have i : ∀ y, zsh 1 y ∈ A ∩ B ↔ y ∈ A ∩ B := fun y => and_congr (a.inv y) (b.inv y)
  have p := a.min _ inter_subset_left ⟨x,h,k⟩ (a.closed.inter b.closed) i
  have q := b.min _ inter_subset_right ⟨x,h,k⟩ (a.closed.inter b.closed) i
  exact p.symm.trans q

lemma eq_of_sub (b : MinSub B) (a : MinSub A) (h : A ⊆ B) : A = B :=
  b.min A h a.ne a.closed a.inv

/-- A factor-closed property that holds for arbitrarily long words holds for all words of some
two-sided sequence. -/
theorem limit (Q : List Bool → Prop) (fac : ∀ u v, u <:+: v → Q v → Q u)
    (long : ∀ n, ∃ v, Q v ∧ n ≤ v.length) : ∃ x : ℤ → Bool, ∀ a n, Q (wd x a n) := by
  let K : ℕ → Set (ℤ → Bool) := fun n => {x | Q (wd x (-n) (2*n))}
  have inf (x : ℤ → Bool) (a : ℤ) (m n : ℕ) (h1 : -(n : ℤ) ≤ a) (h2 : a+m ≤ n) :
      wd x a m <:+: wd x (-n) (2*n) := by
    obtain ⟨p,hp⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a+n)
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (by omega : p+m ≤ 2*n)
    refine ⟨wd x (-n) p,wd x (a+m) q,?_⟩
    rw [hq,wd_add,wd_add,show -(n : ℤ)+p = a by omega,
      show -(n : ℤ)+((p+m : ℕ) : ℤ) = a+m by push_cast; omega]
  have ne (n : ℕ) : (K n).Nonempty := by
    obtain ⟨v,hv,l⟩ := long (2*n)
    refine ⟨fun z => v.getD (z+n).toNat false,?_⟩
    have e : wd (fun z => v.getD (z+n).toNat false) (-n) (2*n) = v.take (2*n) := by
      apply List.ext_getElem (by simp [l])
      intro i h1 h2
      simp only [wd,List.getElem_ofFn]
      rw [show (-(n : ℤ)+i+n).toNat = i by omega,
        List.getD_eq_getElem _ _ (by rw [length_wd] at h1; omega),List.getElem_take]
    change Q _
    rw [e]
    exact fac _ _ (List.take_prefix _ _).isInfix hv
  have cl (n : ℕ) : IsClosed (K n) := (isClosed_wd (-n) (2*n) Q).1
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n x h => fac _ _ (inf x (-n) (2*n) (n+1) (by push_cast; omega) (by push_cast; omega)) h)
    ne (cl 0).isCompact cl
  rw [mem_iInter] at hx
  exact ⟨x,fun a n => fac _ _ (inf x a n (a.natAbs+n) (by omega) (by omega)) (hx _)⟩

/-- The points all of whose words have the property Q. -/
def Pt (Q : List Bool → Prop) : Set (ℤ → Bool) := {x | ∀ a n, Q (wd x a n)}

lemma closed_pt (Q : List Bool → Prop) : IsClosed (Pt Q) := by
  have : Pt Q = ⋂ a : ℤ, ⋂ n : ℕ, {x | Q (wd x a n)} := by ext; simp [Pt]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun n => (isClosed_wd a n Q).1

lemma pt_inv (Q : List Bool → Prop) (x : ℤ → Bool) : zsh 1 x ∈ Pt Q ↔ x ∈ Pt Q := by
  refine ⟨fun h a n => ?_,fun h a n => ?_⟩
  · have := h (a-1) n; rwa [wd_zsh,sub_add_cancel] at this
  · rw [wd_zsh]; exact h _ _

lemma pt_word {Q : List Bool → Prop} {w : List Bool} (h : w ∈ Lg (Pt Q)) : Q w := by
  obtain ⟨x,hx,a,ha⟩ := h
  rw [← ha]; exact hx _ _

theorem limit_min (Q : List Bool → Prop) (fac : ∀ u v, u <:+: v → Q v → Q u)
    (long : ∀ n, ∃ v, Q v ∧ n ≤ v.length) : ∃ A, MinSub A ∧ ∀ w ∈ Lg A, Q w := by
  obtain ⟨x,hx⟩ := limit Q fac long
  obtain ⟨A,sub,hA⟩ := exists_minSub ⟨x,hx⟩ (closed_pt Q) (pt_inv Q)
  exact ⟨A,hA,fun w hw => pt_word (Lg_mono sub hw)⟩

/-- A word of any length in a nonempty set of points. -/
lemma some_word (h : A.Nonempty) (n : ℕ) : ∃ w ∈ Lg A, w.length = n := by
  obtain ⟨x,hx⟩ := h
  exact ⟨wd x 0 n,wd_mem_Lg hx _ _,length_wd _ _ _⟩

/-- A and B have a common word of length at least n. -/
def Meet (n : ℕ) (A B : Set (ℤ → Bool)) : Prop := ∃ w ∈ Lg A, w ∈ Lg B ∧ n ≤ w.length

lemma Meet.mono (h : Meet n A B) (l : m ≤ n) : Meet m A B := by
  obtain ⟨w,a,b,c⟩ := h
  exact ⟨w,a,b,l.trans c⟩

/-- Long common words make minimal subsystems equal. -/
lemma eq_of_meet (a : MinSub A) (b : MinSub B) (h : ∀ n, ∃ k ≥ n, Meet k A B) : A = B := by
  obtain ⟨C,hC,hw⟩ := limit_min (fun w => w ∈ Lg A ∧ w ∈ Lg B)
    (fun u v i hv => ⟨Lg_infix i hv.1,Lg_infix i hv.2⟩) fun n => by
      obtain ⟨k,l,w,p,q,r⟩ := h n
      exact ⟨w,⟨p,q⟩,l.trans r⟩
  exact (eq_of_sub a hC (sub_of_words a.closed a.inv fun w q => (hw w q).1)).symm.trans
    (eq_of_sub b hC (sub_of_words b.closed b.inv fun w q => (hw w q).2))

/-- Finitely many minimal subsystems are separated by words of one length. -/
lemma separate (s : Set (Ms W)) (hs : s.Finite) :
    ∃ n, ∀ A ∈ s, ∀ B ∈ s, Meet n A.1 B.1 → A = B := by
  have one (p : Ms W × Ms W) : ∃ n, Meet n p.1.1 p.2.1 → p.1 = p.2 := by
    by_contra! h
    exact (h 0).2 (Subtype.ext (eq_of_meet p.1.2.2 p.2.2.2 fun n => ⟨n,le_rfl,(h n).1⟩))
  choose f hf using one
  obtain ⟨N,hN⟩ := ((hs.prod hs).image f).bddAbove
  exact ⟨N,fun A hA B hB h => hf (A,B) (h.mono (hN ⟨(A,B),⟨hA,hB⟩,rfl⟩))⟩

/-- Condition (2.1). -/
def Ok (W : Set (ℤ → Bool)) (m : ℕ) (Z : Set (ℤ → Bool)) : Prop :=
  flip Z = Z ∨ ∀ v ∈ Lg Z, m < v.length → cw v ∉ Lg W

lemma Ok.mono (h : Ok W m Z) (l : m ≤ n) : Ok W n Z :=
  h.imp_right fun h v hv k => h v hv (by omega)

/-- One step of the lifting lemma. -/
lemma lift_step (h : DC W) (hA : A ⊆ W) (hB : B ⊆ W) (iA : ∀ x, zsh 1 x ∈ A ↔ x ∈ A)
    (iB : ∀ x, zsh 1 x ∈ B ↔ x ∈ B) (ok : Ok W m A) (l : m ≤ n)
    (k : Meet n (DD '' A) (DD '' B)) : Meet (n+1) A B := by
  obtain ⟨w,a,b,c⟩ := k
  obtain ⟨e,ha⟩ := (Lg_DD (fun x hx => h.noTri x (hA hx)) iA).1 a
  obtain ⟨f,hb⟩ := (Lg_DD (fun x hx => h.noTri x (hB hx)) iB).1 b
  have len (e : Bool) : n+1 ≤ (Fr e w).length := by
    have := length_E_count e w
    have := length_count w
    simp only [Fr,Fx,length_cons,length_append,length_nil]
    omega
  by_cases q : e = f
  · exact ⟨_,ha,q ▸ hb,len e⟩
  · have r : cw (Fr e w) = Fr f w := by
      rw [cw_Fr]; congr 1; revert q; cases e <;> cases f <;> simp
    rcases ok with s | s
    · exact ⟨_,by rw [← s,Lg_flip,← r,cw_cw]; exact ha,hb,len f⟩
    · exact absurd (r ▸ Lg_mono hB hb) (s _ ha (by have := len e; omega))

/-- Lemma 2.3 (lifting). The hypothesis m ≥ 3 of the text is not needed. -/
theorem lifting (h : DC W) (A B : Ms W) (ok : ∀ i < n, Ok W m ((der h)^[i] A).1)
    (k : Meet m ((der h)^[n] A).1 ((der h)^[n] B).1) : Meet (m+n) A.1 B.1 := by
  induction n generalizing A B with
  | zero => exact k
  | succ n ih =>
    have := ih (der h A) (der h B) (fun i hi => ok (i+1) (by omega)) k
    exact lift_step h A.2.1 B.2.1 A.2.2.inv B.2.2.inv (ok 0 (Nat.succ_pos n)) (Nat.le_add_right m n) this

/-- "When (2.1) holds". -/
theorem ok_large (cW : IsClosed W) (iW : ∀ x, zsh 1 x ∈ W ↔ x ∈ W) (z : MinSub Z)
    (h : ¬ flip Z ⊆ W) : ∃ m, Ok W m Z := by
  by_contra! H
  refine h ?_
  obtain ⟨A,hA,hw⟩ := limit_min (fun w => w ∈ Lg Z ∧ cw w ∈ Lg W)
    (fun u v i hv => ⟨Lg_infix i hv.1,Lg_infix (cw_infix i) hv.2⟩) fun n => by
      have := H n
      unfold Ok at this
      push Not at this
      obtain ⟨v,hv,l,c⟩ := this.2
      exact ⟨v,⟨hv,c⟩,l.le⟩
  obtain rfl := eq_of_sub z hA (sub_of_words z.closed z.inv fun w q => (hw w q).1)
  exact sub_of_words cW iW fun w q => by
    have := (hw _ (Lg_flip.1 q)).2
    rwa [cw_cw] at this

lemma finite_words (n : ℕ) : {w : List Bool | w.length = n}.Finite := List.finite_length_eq Bool n

lemma few_words : {w ∈ Lg W | w.length = m}.encard < ⊤ := by
  refine Set.encard_lt_top_iff.2 ((finite_words m).subset ?_)
  rintro w ⟨-,h⟩
  exact h

/-- Lemma 2.4, first half: at most as many minimal subsystems as words of length m. -/
theorem card_le (h : DC W) (ok : ∀ Z : Ms W, Ok W m Z.1) :
    (univ : Set (Ms W)).encard ≤ {w ∈ Lg W | w.length = m}.encard := by
  have fin (s : Set (Ms W)) (hs : s.Finite) : s.encard ≤ {w ∈ Lg W | w.length = m}.encard := by
    obtain ⟨n,hn⟩ := separate s hs
    choose f hf hl using fun A : Ms W => some_word ((der h)^[n] A).2.2.ne m
    refine encard_le_encard_of_injOn (f := f)
      (fun A _ => ⟨Lg_mono ((der h)^[n] A).2.1 (hf A),hl A⟩) fun A hA B hB e => ?_
    refine hn A hA B hB (Meet.mono (n := m+n) ?_ (by omega))
    exact lifting h A B (fun i _ => ok _) ⟨f A,hf A,e ▸ hf B,(hl A).ge⟩
  by_contra! c
  obtain ⟨s,-,hs⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt c)
  have wf : {w ∈ Lg W | w.length = m}.encard < ⊤ := few_words
  have sf : s.Finite := by
    rw [← encard_lt_top_iff,hs]
    exact WithTop.add_lt_top.2 ⟨wf,ENat.one_lt_top⟩
  have := fin s sf
  rw [hs] at this
  exact absurd (ENat.add_one_le_iff wf.ne |>.1 this) (lt_irrefl _)

lemma finite_of_ok (h : DC W) (ok : ∀ Z : Ms W, Ok W m Z.1) : Finite (Ms W) := by
  have wf : {w ∈ Lg W | w.length = m}.encard < ⊤ := few_words
  exact finite_univ_iff.1 (encard_lt_top_iff.1 ((card_le h ok).trans_lt wf))

/-- Lemma 2.4, second half. -/
theorem infinite_case (h : DC W) (inf : ¬ Finite (Ms W)) :
    ∃ A : Ms W, flip A.1 ⊆ W ∧ ∀ w ∈ Lg A.1, ∃ Y : Ms W, flip Y.1 ≠ Y.1 ∧ w ∈ Lg Y.1 := by
  obtain ⟨A,hA,hw⟩ := limit_min
    (fun w => (∃ Y : Ms W, flip Y.1 ≠ Y.1 ∧ w ∈ Lg Y.1) ∧ cw w ∈ Lg W)
    (fun u v i ⟨⟨Y,p,q⟩,r⟩ => ⟨⟨Y,p,Lg_infix i q⟩,Lg_infix (cw_infix i) r⟩) fun n => by
      by_contra! H
      refine inf (finite_of_ok (m := n) h fun Z => ?_)
      by_cases s : flip Z.1 = Z.1
      · exact Or.inl s
      · exact Or.inr fun v hv l c => absurd (H v ⟨⟨Z,s,hv⟩,c⟩) (by omega)
  have sub : A ⊆ W := sub_of_words h.closed h.inv fun w q => by
    obtain ⟨Y,-,hY⟩ := (hw w q).1
    exact Lg_mono Y.2.1 hY
  exact ⟨⟨A,sub,hA⟩,sub_of_words h.closed h.inv fun w q => by
    have := (hw _ (Lg_flip.1 q)).2
    rwa [cw_cw] at this,fun w q => (hw w q).1⟩

end Kol.FS
#print axioms Kol.FS.lifting
#print axioms Kol.FS.ok_large
#print axioms Kol.FS.card_le
#print axioms Kol.FS.infinite_case
