import SlRec

/-! structure/split-lifts, "Long windows without a positive exact placement". -/
namespace Kol.Sl
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Band
open Kol.FS (Ms)
open Kol.OM (Lg Fr)
open Kol.TT (Xs)
open Filter
variable {i j L H : ℕ} {W : List Bool}

/-- The conclusion for one minimal system `A` and one set `I` of indices. -/
structure Good (A : Ms FC.Yh) (I : Set ℕ) : Prop where
  adj : ∀ i, i ∈ I ∨ i+1 ∈ I
  sub : ∀ i ∈ I, FS.flip (D^[i] A).1 ⊆ FC.Yh
  inf : ∀ N, ∃ i ≥ N, i ∈ I ∧ Dist (D^[i] A)
  bound : ∀ j L M, (∀ i ∈ I, j ≤ i → i ≤ j+L → ¬ Dist (D^[i] A)) →
    (∀ w ∈ Lg (D^[j] A).1, w ∈ Lg (D^[j+1] A).1 → w.length ≤ M) → 5*4^L ≤ (M+4)*3^L
  equal : ∀ j, D^[j+1] A = D^[j] A → ∀ i ≥ j, i ∈ I → Dist (D^[i] A)

theorem good (o : FC.Yh ≠ Xs) (A : Ms FC.Yh) (I : Set ℕ) (adj : ∀ i, i ∈ I ∨ i+1 ∈ I)
    (sub : ∀ i ∈ I, FS.flip (D^[i] A).1 ⊆ FC.Yh) : Good A I :=
  ⟨adj,sub,infinite_dist o A I adj sub,fun _ _ _ no hH => set_bound A I adj sub no hH,
    fun _ e _ l hi => set_equal o I sub e l hi⟩

/-- The nonprincipal ultrafilter used for all limits. -/
noncomputable def U0 : Ultrafilter ℕ := hyperfilter ℕ

lemma u0_ev {p : ℕ → Prop} (N : ℕ) (h : ∀ n ≥ N, p n) : ∀ᶠ n in U0, p n :=
  Nat.hyperfilter_le_atTop (eventually_atTop.2 ⟨N,h⟩)

lemma u0_tend {h : ℕ → ℕ} (l : ∀ n, n ≤ h n) : Tendsto h U0 atTop :=
  (tendsto_atTop_mono l tendsto_id).mono_left Nat.hyperfilter_le_atTop

lemma u0_or {p q : ℕ → Prop} (h : ∀ᶠ n in U0, p n ∨ q n) :
    (∀ᶠ n in U0, p n) ∨ ∀ᶠ n in U0, q n := Ultrafilter.eventually_or.1 h

/-- Windows, with a seed that may change, and a split in each adjacent pair. -/
theorem windows_any (o : FC.Yh ≠ Xs) (a d s : ℕ → ℕ) (ha : ∀ n, 3 ≤ a n)
    (h : ∀ n t, s n ≤ t → t < s n+n → Sp (a n) (d n) t ∨ Sp (a n) (d n) (t+1)) :
    ∃ A I, Good A I := by
  have hh : Tendsto (fun n => s n+n+1) U0 atTop := u0_tend fun n => by omega
  obtain ⟨A,hA⟩ := exists_below (a := a) (d := d) ha hh
  refine ⟨A,_,good o A _ (fun i => ?_) hA⟩
  refine u0_or (u0_ev (i+1) fun n hn => ?_)
  have := h n (s n+n+1-1-(i+1)) (by omega) (by omega)
  rw [show s n+n+1-1-(i+1)+1 = s n+n+1-1-i by omega] at this
  exact this.symm

/-- **Long windows.** Arbitrarily long windows of heights of one seed with a split in each
adjacent pair. -/
theorem windows (o : FC.Yh ≠ Xs) {a d : ℕ} (ha : 3 ≤ a)
    (h : ∀ N, ∃ s, ∀ t, s ≤ t → t < s+N → Sp a d t ∨ Sp a d (t+1)) : ∃ A I, Good A I := by
  choose s hs using h
  exact windows_any o (fun _ => a) (fun _ => d) s (fun _ => ha) hs

/-- The version that starts from any given minimal system. -/
theorem windows_given (o : FC.Yh ≠ Xs) {a d s : ℕ} (ha : 3 ≤ a)
    (h : ∀ t ≥ s, Sp a d t ∨ Sp a d (t+1))
    (all : ∀ w ∈ Lg FC.Yh, ∀ N, ∃ j ≥ N, In a d j w) (A : Ms FC.Yh) : ∃ I, Good A I := by
  obtain ⟨x,hx⟩ := A.2.2.ne
  have ch (n : ℕ) := all _ (OM.wd_mem_Lg (A.2.1 hx) (-n) (2*n)) (s+n+2)
  choose h' hl hi using ch
  have hh : Tendsto h' U0 atTop := u0_tend fun n => by have := hl n; omega
  have h0 (w) (hw : w ∈ Lg A.1) : Qb U0 (fun _ => a) (fun _ => d) h' 0 w := by
    obtain ⟨b,hb⟩ := A.2.2.occurs hw hx
    refine u0_ev (b.natAbs+w.length) fun n hn => ?_
    refine In.sub (hi n) ?_
    have := FG.wd_infix x (a := b) (b := -(n:ℤ)) (n := w.length) (m := 2*n)
      (by omega) (by push_cast; omega)
    rwa [hb] at this
  refine ⟨_,good o A _ (fun i => ?_) (below (fun _ => ha) hh A h0).2⟩
  refine u0_or (u0_ev i fun n hn => ?_)
  have l := hl n
  have := h (h' n-1-(i+1)) (by omega)
  rw [show h' n-1-(i+1)+1 = h' n-1-i by omega] at this
  exact this.symm

/-- If every minimal system has unique lifts along a tail, two consecutive heights without a
split occur with bounded gaps. -/
theorem missing_pairs (o : FC.Yh ≠ Xs) (u : ∀ A : Ms FC.Yh, Uniq A) {a d : ℕ} (ha : 3 ≤ a) :
    ∃ B, ∀ s, ∃ t, s ≤ t ∧ t < s+B ∧ ¬ Sp a d t ∧ ¬ Sp a d (t+1) := by
  by_contra c
  push Not at c
  obtain ⟨A,I,G⟩ := windows (d := d) o ha fun N => by
    obtain ⟨s,hs⟩ := c N
    exact ⟨s,fun t l r => or_iff_not_imp_left.2 (hs t l r)⟩
  obtain ⟨N,hN⟩ := (u A).no
  obtain ⟨i,l,-,hi⟩ := G.inf N
  exact hN i l hi

end Kol.Sl
