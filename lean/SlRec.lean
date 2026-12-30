import SlLift
import BandOrbit
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! structure/split-lifts: minimal systems read off from bands grown from seeds whose split
heights are recorded downwards from the top. The limits are taken along an ultrafilter, so the
seed may change from one window to the next. -/
namespace Kol.Sl
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Band
open Kol.FS (Ms)
open Kol.OM (Lg Fr)
open Kol.Strips (Split)
open Filter
variable {a d t i j m n p y : ℕ} {v w W : List Bool}

/-- The seed `[a,a+d]` splits at height `t`: another copy of its word, at a cut `y ≥ 3` on
either side, matches exactly `t` bits. -/
def Sp (a d t : ℕ) := ∃ y, 3 ≤ y ∧ seg a (a+d) = seg y (y+d) ∧ Split a y t

lemma Sp.ofHt (ha : 3 ≤ a) (h : Ht a d t) : Sp a d t := by
  obtain ⟨D,-,w,s⟩ := h
  exact ⟨a+D,by omega,by rw [w,show a+d+D = a+D+d by omega],s⟩

lemma split_ne (h : Split a a t) : False := h.2 rfl

lemma split_symm {x y : ℕ} (h : Split x y t) : Split y x t := ⟨h.1.symm,fun e => h.2 e.symm⟩

lemma flip_two (u : List Bool) : Seeds.flip (Seeds.flip u) = u := by
  simp [Seeds.flip,Function.comp_def]

/-- A split at height `t` gives the exchange of the band at height `t+1`. -/
theorem flip_band (ha : 3 ≤ a) (h : Sp a d t) :
    ∃ p q, p ≤ q ∧ seg p q = Seeds.flip (wd a d (t+1)) := by
  obtain ⟨y,hy,w,s⟩ := h
  rcases lt_trichotomy a y with lt | rfl | lt
  · obtain ⟨D,s',r,l⟩ := lift (m := 0) (n := t) ha (Nat.le_add_right a d)
      (⟨by omega,by rw [w]; congr 1 <;> omega,
        by rw [show a+(y-a) = y by omega,Nat.zero_add]; exact s.1⟩ : Shift (0+t) a (a+d) (y-a))
    have l' := l a le_rfl (Nat.le_add_right a d)
    rw [show a+(y-a) = y by omega] at l'
    have ne : (L a t).bodd ≠ (L a t+D).bodd := by
      rw [show L a t+D = left^[t] y from l']
      exact Strips.diff (padSplits ha hy (by rw [Nat.zero_add]; exact s))
    have lt := LL ha t
    have fl := flipPad (by omega) (LR a d t) s'.eq ne
    rw [← Ls,← Rs] at fl
    refine ⟨_,_,?_,fl⟩
    have := P_mono (show L a t+D ≤ R a d t+D by have := LR a d t; omega)
    unfold left right; omega
  · exact (split_ne s).elim
  · obtain ⟨D,s',r,l⟩ := lift (m := 0) (n := t) hy (Nat.le_add_right y d)
      (⟨by omega,by rw [← w]; congr 1 <;> omega,
        by rw [show y+(a-y) = a by omega,Nat.zero_add]; exact s.1.symm⟩ : Shift (0+t) y (y+d) (a-y))
    have l' := l y le_rfl (Nat.le_add_right y d)
    rw [show y+(a-y) = a by omega] at l'
    rw [show y+d+(a-y) = a+d by omega] at r
    have ne : (L y t).bodd ≠ (L y t+D).bodd := by
      rw [show L y t+D = left^[t] a from l']
      exact Strips.diff (padSplits hy ha (by rw [Nat.zero_add]; exact split_symm s))
    have lt := LL hy t
    have fl := flipPad (by omega) (LR y d t) s'.eq ne
    rw [show L y t+D = L a t from l',show R y d t+D = R a d t from r,← Ls,← Rs,← Ls,← Rs] at fl
    exact ⟨_,_,LR y d (t+1),by rw [wd,fl,flip_two]⟩

/-- Every word of the band at height `t+1` has its exchange in K. -/
lemma flip_in (ha : 3 ≤ a) (h : Sp a d t) (hw : In a d (t+1) W) :
    ∃ p, seg p (p+W.length) = DZ.cw W := by
  obtain ⟨p,q,l,e⟩ := flip_band ha h
  obtain ⟨s,u,hs⟩ := hw.infix
  have f : DZ.cw W <:+: seg p q := by
    rw [e,← hs]
    exact ⟨Seeds.flip s,Seeds.flip u,by simp [Seeds.flip,DZ.cw]⟩
  have len := congrArg List.length e
  obtain ⟨c,-,-,h⟩ := sub_at (c := p) (W := seg p q)
    (by rw [length_seg,Nat.add_sub_cancel' l]) f
  exact ⟨c,by simpa [DZ.cw] using h⟩

lemma In.fac (h : In a d j W) : ∃ p, seg p (p+W.length) = W := by
  obtain ⟨c,-,-,h⟩ := h; exact ⟨c,h⟩

lemma wide (ha : 3 ≤ a) (i : ℕ) : 2*i ≤ R a d i-L a i := by
  induction i with
  | zero => simp
  | succ i ih => have := width (d := d) ha i; omega

/-- The indices `i` with a split at height `h-1-i` for most windows. -/
def Rcd (U : Ultrafilter ℕ) (a d h : ℕ → ℕ) : Set ℕ :=
  {i | ∀ᶠ n in U, Sp (a n) (d n) (h n-1-i)}

/-- The words that lie in the band at height `h-i` for most windows. -/
def Qb (U : Ultrafilter ℕ) (a d h : ℕ → ℕ) (i : ℕ) (W : List Bool) : Prop :=
  ∀ᶠ n in U, In (a n) (d n) (h n-i) W

variable {U : Ultrafilter ℕ} {a d h : ℕ → ℕ}

lemma Qb.fac (h' : Qb U a d h i W) : ∃ p, seg p (p+W.length) = W := by
  obtain ⟨n,hn⟩ := h'.exists; exact In.fac hn

lemma Qb.read (ha : ∀ n, 3 ≤ a n) (hh : Tendsto h U atTop) (c : Bool)
    (q : Qb U a d h i (Fr c v)) : Qb U a d h (i+1) v := by
  filter_upwards [q,hh.eventually_ge_atTop (i+1)] with n hn l
  rw [show h n-i = h n-(i+1)+1 by omega] at hn
  exact (read_band (ha n) v).1 ⟨c,hn⟩

lemma Qb.flip (ha : ∀ n, 3 ≤ a n) (hh : Tendsto h U atTop) (hi : i ∈ Rcd U a d h)
    (q : Qb U a d h i W) : ∃ p, seg p (p+W.length) = DZ.cw W := by
  obtain ⟨n,⟨hn,s⟩,l⟩ := ((q.and hi).and (hh.eventually_ge_atTop (i+1))).exists
  rw [show h n-i = h n-1-i+1 by omega] at hn
  exact flip_in (ha n) s hn

/-- One word of each length for most windows, by the finite number of words. -/
theorem pick (F : ℕ → List Bool → Prop) (N : ℕ)
    (hF : ∀ᶠ n in U, ∃ W : List Bool, W.length = N ∧ F n W) :
    ∃ W : List Bool, W.length = N ∧ ∀ᶠ n in U, F n W := by
  have e : ∀ᶠ n in U, ∃ W ∈ {w : List Bool | w.length = N}, F n W := by
    filter_upwards [hF] with n hn
    obtain ⟨W,a,b⟩ := hn; exact ⟨W,a,b⟩
  obtain ⟨W,a,b⟩ := (Ultrafilter.eventually_exists_mem_iff (FS.finite_words N)).1 e
  exact ⟨W,a,b⟩

/-- A minimal system below the recorded windows. -/
theorem below (ha : ∀ n, 3 ≤ a n) (hh : Tendsto h U atTop) (A : Ms FC.Yh)
    (h0 : ∀ w ∈ Lg A.1, Qb U a d h 0 w) :
    (∀ i, ∀ w ∈ Lg (D^[i] A).1, Qb U a d h i w) ∧
      ∀ i ∈ Rcd U a d h, FS.flip (D^[i] A).1 ⊆ FC.Yh := by
  have key := descend (Qb U a d h) (fun i c v q => q.read ha hh c) A h0
  exact ⟨key,fun i hi => flip_sub _ fun w hw => (key i w hw).flip ha hh hi⟩

lemma some_in (ha : 3 ≤ p) (N : ℕ) (l : N ≤ 2*i) :
    ∃ W : List Bool, W.length = N ∧ In p m i W := by
  have := wide (d := m) ha i
  have := LR p m i
  exact ⟨seg (L p i) (L p i+N),by rw [length_seg]; omega,L p i,le_rfl,
    by rw [length_seg]; omega,by rw [length_seg]; congr 1; omega⟩

/-- Every record comes from some minimal system. -/
theorem exists_below (ha : ∀ n, 3 ≤ a n) (hh : Tendsto h U atTop) :
    ∃ A : Ms FC.Yh, ∀ i ∈ Rcd U a d h, FS.flip (D^[i] A).1 ⊆ FC.Yh := by
  obtain ⟨A,hA⟩ := start (Qb U a d h 0)
    (fun u v f q => by filter_upwards [q] with n hn; exact hn.sub f)
    (fun N => by
      obtain ⟨W,l,e⟩ := pick (U := U) (fun n W => In (a n) (d n) (h n-0) W) N (by
        filter_upwards [hh.eventually_ge_atTop N] with n hn
        exact some_in (ha n) N (by omega))
      exact ⟨W,e,l.ge⟩)
    (fun v q => q.fac)
  exact ⟨A,(below ha hh A hA).2⟩

end Kol.Sl
