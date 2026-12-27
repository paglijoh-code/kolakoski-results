import ChBase
import CxSmooth
import FinStay

/-! finitely-many-subsystems, section 5: the languages of a cycle of minimal subsystems have the
properties collected in `Chain`. -/
namespace Kol.CH
open List Set TT TZ OM FG DZ Function Kol.ReturnGaps Kol.CX Kol.FS
variable {W Y Z : Set (ℤ → Bool)} {p i n : ℕ} {e : Bool} {v w : List Bool} {x : ℤ → Bool}

lemma Fr_Pd (c : Bool) (v : List Bool) : Fr c v = Pd (c ^^ v.length.bodd) v := by
  rw [Pd_eq,show ((c ^^ v.length.bodd) ^^ v.length.bodd) = c by
    cases c <;> cases v.length.bodd <;> rfl]
  rfl

lemma cw_Pd (e : Bool) (v : List Bool) : cw (Pd e v) = Pd (!e) v := by
  have h := cw_Fr (e ^^ v.length.bodd) v
  rw [Fr_Pd,Fr_Pd] at h
  revert h; cases e <;> cases v.length.bodd <;> exact id

/-- A cycle of minimal subsystems of the smooth sequences; the derivative of Y(i+1) is Y(i). -/
structure Cyc (Y : ℕ → Set (ℤ → Bool)) (p : ℕ) : Prop where
  min : ∀ i, MinSub (Y i)
  sub : ∀ i, Y i ⊆ Xs
  der : ∀ i, DD '' Y (i+1) = Y i
  per : ∀ i, Y (i+p) = Y i
  pos : 0 < p

lemma lift_iff (z : MinSub Z) (s : Z ⊆ Xs) : w ∈ Lg (DD '' Z) ↔ ∃ e, Pd e w ∈ Lg Z := by
  rw [Lg_DD (fun x hx => noTri_of_mem_Xs (s hx)) z.inv]
  constructor
  · rintro ⟨c,h⟩; exact ⟨_,Fr_Pd c w ▸ h⟩
  · rintro ⟨e,h⟩
    refine ⟨e ^^ w.length.bodd,?_⟩
    rwa [Fr_Pd,show ((e ^^ w.length.bodd) ^^ w.length.bodd) = e by
      cases e <;> cases w.length.bodd <;> rfl]

/-- Step 1: at a locked step a long word does not occur with its complement. -/
lemma locked (z : MinSub Z) (h : flip Z ≠ Z) : ∃ m, ∀ v ∈ Lg Z, m < v.length → cw v ∉ Lg Z := by
  obtain ⟨m,hm⟩ := ok_large z.closed z.inv z fun s => h (s.antisymm fun x hx => by
    have := flip_mono s; rw [FS.flip_flip] at this; exact this hx)
  exact ⟨m,hm.resolve_left h⟩

/-- By minimality a word lies in every long word. -/
lemma returns (z : MinSub Z) (hw : w ∈ Lg Z) : ∃ N, ∀ v ∈ Lg Z, N ≤ v.length → w <:+: v := by
  by_contra! q
  obtain ⟨B,hB,h⟩ := limit_min (fun v => v ∈ Lg Z ∧ ¬ w <:+: v)
    (fun u v i hv => ⟨Lg_infix i hv.1,fun k => hv.2 (k.trans i)⟩) fun n => by
      obtain ⟨v,h1,h2,h3⟩ := q n
      exact ⟨v,⟨h1,h3⟩,h2⟩
  obtain rfl := eq_of_sub z hB (sub_of_words z.closed z.inv fun w q => (h w q).1)
  exact (h w hw).2 infix_rfl

/-- (In1): there are right-special words of every length. -/
lemma special (z : MinSub Z) (s : Z ⊆ Xs) (n : ℕ) :
    ∃ w, w.length = n ∧ ∀ y, w ++ [y] ∈ Lg Z := by
  by_contra! q
  obtain ⟨x,hx⟩ := z.ne
  have letter (a b : ℤ) (h : wd x a n = wd x b n) : x (a+n) = x (b+n) := by
    by_contra ne
    obtain ⟨y,hy⟩ := q (wd x a n) (length_wd _ _ _)
    have h1 : wd x a n ++ [x (a+n)] ∈ Lg Z := wd_succ x a n ▸ wd_mem_Lg hx _ _
    have h2 : wd x a n ++ [x (b+n)] ∈ Lg Z := h ▸ wd_succ x b n ▸ wd_mem_Lg hx _ _
    have : y = x (a+n) ∨ y = x (b+n) := by
      revert ne; cases y <;> cases x (a+n) <;> cases x (b+n) <;> simp
    rcases this with rfl | rfl
    · exact hy h1
    · exact hy h2
  have next (a b : ℤ) (h : wd x a n = wd x b n) : wd x (a+1) n = wd x (b+1) n := by
    have e : wd x a (n+1) = wd x b (n+1) := by rw [wd_succ,wd_succ,h,letter a b h]
    rw [Nat.add_comm n 1,wd_add,wd_add] at e
    exact append_inj_right e (by simp)
  have later (a b : ℤ) (h : wd x a n = wd x b n) (d : ℕ) : wd x (a+d) n = wd x (b+d) n := by
    induction d with
    | zero => simpa using h
    | succ d ih => push_cast; rw [← add_assoc,← add_assoc]; exact next _ _ ih
  obtain ⟨i,j,ij,e⟩ : ∃ i j : ℕ, i < j ∧ wd x i n = wd x j n := by
    obtain ⟨i,-,j,-,ne,e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun i : ℕ => wd x i n) (t := {w | w.length = n})
      (fun i _ => length_wd _ _ _) (finite_length_eq Bool n)
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i,j,h,e⟩
    · exact ⟨j,i,h,e.symm⟩
  refine FC.no_right_period (j-i) (FC.InX_of_mem_Xs (s hx)) (by omega) (i+n) fun y hy => ?_
  obtain ⟨d,rfl⟩ := Int.le.dest hy
  have := letter _ _ (later i j e d)
  rw [show (i : ℤ)+n+d+((j-i : ℕ) : ℤ) = j+d+n by rw [Nat.cast_sub ij.le]; ring,
    show (i : ℤ)+n+d = i+d+n by ring]
  exact this.symm

lemma extends_both (h : w ∈ Lg Z) :
    ∃ a b, a :: (w ++ [b]) ∈ Lg Z := by
  obtain ⟨x,hx,a,ha⟩ := h
  refine ⟨x (a-1),x (a+w.length),?_⟩
  have := wd_mem_Lg hx (a-1) (1+(w.length+1))
  rw [wd_add,wd_one,wd_succ,Nat.cast_one,sub_add_cancel,ha] at this
  exact this

lemma free_iff (z : MinSub Z) (s : Z ⊆ Xs) :
    (∀ e, ∀ w ∈ Lg (DD '' Z), Pd e w ∈ Lg Z) ↔ flip Z = Z := by
  constructor
  · intro f
    by_contra q
    obtain ⟨m,hm⟩ := locked z q
    obtain ⟨w,hw,l⟩ := some_word (z.ne.image DD) m
    refine hm _ (f true w hw) (by have := le_Pd true w; omega) ?_
    rw [cw_Pd]; exact f _ w hw
  · intro f e w hw
    obtain ⟨c,hc⟩ := (lift_iff z s).1 hw
    by_cases q : c = e
    · exact q ▸ hc
    · rw [← f,Lg_flip,cw_Pd]
      rwa [show (!e) = c by revert q; cases c <;> cases e <;> simp]

theorem Cyc.chain {Y : ℕ → Set (ℤ → Bool)} (h : Cyc Y p) :
    ∃ L, Chain (fun i => Lg (Y i)) p L := by
  have perm (i m : ℕ) : Y (i+p*m) = Y i := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ,← add_assoc,h.per,ih]
  have md (i : ℕ) : Y (i%p) = Y i := by
    conv_rhs => rw [← Nat.mod_add_div i p,perm]
  have one (i : ℕ) : ∃ m, flip (Y i) ≠ Y i → ∀ v ∈ Lg (Y i), m < v.length → cw v ∉ Lg (Y i) := by
    by_cases s : flip (Y i) = Y i
    · exact ⟨0,fun t => absurd s t⟩
    · obtain ⟨m,hm⟩ := locked (h.min i) s
      exact ⟨m,fun _ => hm⟩
  choose m hm using one
  refine ⟨∑ i ∈ Finset.range p, m i,fun i w hw => smooth_nt w (mem_Lg_Xs.1 (Lg_mono (h.sub i) hw)),
    fun i u v i hv => Lg_infix i hv,fun i w hw => extends_both hw,fun i w => ?_,
    fun i => ?_,fun i n => special (h.min i) (h.sub i) n,fun i w hw => returns (h.min i) hw,
    fun i => congrArg Lg (h.per i),h.pos⟩
  · have := lift_iff (w := w) (h.min (i+1)) (h.sub _)
    rwa [h.der] at this
  · by_cases f : flip (Y (i+1)) = Y (i+1)
    · have := (free_iff (h.min (i+1)) (h.sub _)).2 f
      rw [h.der] at this
      exact Or.inl this
    · refine Or.inr fun e w l k k' => ?_
      have e1 := md (i+1)
      have := hm ((i+1)%p) (by rwa [e1]) (Pd e w) (by rw [e1]; exact k) (by
        have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.mod_lt (i+1) h.pos))
        have := le_Pd e w; omega)
      rw [e1,cw_Pd] at this
      exact this k'

lemma Cyc.free {Y : ℕ → Set (ℤ → Bool)} (h : Cyc Y p) (i : ℕ) :
    Free (fun i => Lg (Y i)) i ↔ flip (Y (i+1)) = Y (i+1) := by
  rw [← free_iff (h.min (i+1)) (h.sub _),h.der]; rfl

/-- The cycle of a periodic member. -/
def turn (h : DC W) (A : Ms W) (p i : ℕ) : Set (ℤ → Bool) := ((der h)^[(p-1)*i] A).1

theorem turn_cyc (h : DC W) (A : Ms W) (p0 : 0 < p) (q : IsPeriodicPt (der h) p A) :
    Cyc (turn h A p) p where
  min i := ((der h)^[(p-1)*i] A).2.2
  sub i := ((der h)^[(p-1)*i] A).2.1.trans h.sub
  der i := by
    have e : der h ((der h)^[(p-1)*(i+1)] A) = (der h)^[(p-1)*i] A := by
      rw [← iterate_succ_apply' (der h),show ((p-1)*(i+1)).succ = (p-1)*i+p by
        rw [Nat.mul_succ]; omega,iterate_add_apply,q.eq]
    exact congrArg Subtype.val e
  per i := by
    unfold turn
    rw [Nat.mul_add,Nat.mul_comm (p-1) p,iterate_add_apply,(q.mul_const (p-1)).eq]
  pos := p0

end Kol.CH
#print axioms Kol.CH.Cyc.chain
#print axioms Kol.CH.turn_cyc
