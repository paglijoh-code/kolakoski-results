import SlWin
import SlDens

/-! structure/split-lifts, "Growing overlaps transfer split density to a single orbit". -/
namespace Kol.Sl
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.Band
open Kol.FS (Ms)
open Kol.OM (Lg Fr)
open Kol.TT (Xs)
open Filter

/-- Bands of one seed whose consecutive overlaps grow without bound. -/
def Over (a d : ℕ) := ∀ w, ∃ N, ∀ i ≥ N, L a (i+1)+w ≤ R a d i

lemma over_iff {a d : ℕ} : Over a d ↔ Growing a d := Iff.rfl

/-- Two neighbouring bands contain a common word of each length. -/
lemma both {a d i w : ℕ} (h : L a (i+1)+w ≤ R a d i) (ha : 3 ≤ a) :
    ∃ W : List Bool, W.length = w ∧ In a d (i+1) W ∧ In a d i W := by
  have l1 : L a i ≤ L a (i+1) := by
    have := left_grows (show 3 ≤ L a i by have := LL ha i; omega)
    rw [Ls]; omega
  have l2 : R a d i ≤ R a d (i+1) := by
    have := left_grows (show 3 ≤ R a d i by have := LL ha i; have := LR a d i; omega)
    rw [Rs]; unfold right; unfold left at this; omega
  have e : seg (L a (i+1)) (L a (i+1)+(seg (L a (i+1)) (L a (i+1)+w)).length) =
      seg (L a (i+1)) (L a (i+1)+w) := by rw [length_seg]; congr 1; omega
  refine ⟨_,by rw [length_seg]; omega,⟨_,le_rfl,?_,e⟩,⟨_,l1,?_,e⟩⟩ <;>
    · rw [length_seg]; omega

open scoped Classical in
/-- Counting: each index of `J` gives a selected index at `i` or `i+1`. -/
lemma count_pairs (J S : ℕ → Prop) (h : ∀ i, J i → S i ∨ S (i+1)) (n : ℕ) :
    win J 0 n ≤ 2*win S 0 n+1 := by
  have : win J 0 n ≤ 2*win S 0 n+if S n then 1 else 0 := by
    induction n with
    | zero => simp [win_zero]
    | succ n ih =>
      rw [win_succ,win_succ,Nat.zero_add]
      have := h n
      by_cases a : J n <;> by_cases b : S n <;> by_cases c : S (n+1) <;>
        simp only [a,b,c,ite_true,ite_false] at ih this ⊢ <;> first | omega | tauto
  split_ifs at this <;> omega

/-- The number of `i < n` with `C M_i` in X_K and different from `M_i`. -/
noncomputable def lifts (A : Ms FC.Yh) (n : ℕ) : ℕ := win (fun i => Dist (D^[i] A)) 0 n

/-- One minimal system carries half of the split density `c`. -/
theorem carry (o : FC.Yh ≠ Xs) {a d : ℕ} (ha : 3 ≤ a) (ov : Over a d) (c : ℝ) (c0 : 0 ≤ c)
    (h : ∀ e > 0, ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ s, (c-e)*N ≤ win (Sp a d) s N) :
    ∃ A : Ms FC.Yh, ∀ n, c*n ≤ 2*lifts A n+1 := by
  obtain ⟨-,t,ht,lim⟩ := limit_record (T := Unit) (fun _ => Sp a d) c c0
    fun e e0 N => ⟨(),h e e0 N⟩
  have lim := lim U0 Nat.hyperfilter_le_atTop
  have t1 : Tendsto t U0 atTop := u0_tend ht
  have t2 : Tendsto (fun n => t n+1) U0 atTop := u0_tend fun n => (ht n).trans (Nat.le_succ _)
  let a' := fun _ : ℕ => a
  let d' := fun _ : ℕ => d
  obtain ⟨A,hA⟩ := start (fun w => Qb U0 a' d' (fun n => t n+1) 0 w ∧ Qb U0 a' d' t 0 w)
    (fun u v f q => ⟨by filter_upwards [q.1] with n hn; exact hn.sub f,
      by filter_upwards [q.2] with n hn; exact hn.sub f⟩)
    (fun w => by
      obtain ⟨N,hN⟩ := ov w
      obtain ⟨W,l,e⟩ := pick (U := U0) (fun n W => In a d (t n+1) W ∧ In a d (t n) W) w
        (u0_ev N fun n hn => both (hN _ (hn.trans (ht n))) ha)
      exact ⟨W,⟨e.mono fun _ h => h.1,e.mono fun _ h => h.2⟩,l.ge⟩)
    (fun v q => q.1.fac)
  have b1 := (below (fun _ => ha) t2 A fun w hw => (hA w hw).1).2
  have b2 := (below (fun _ => ha) t1 A fun w hw => (hA w hw).2).2
  refine ⟨A,fun n => (lim n).trans ?_⟩
  refine mod_cast count_pairs _ (fun i => Dist (D^[i] A)) (fun i hi => ?_) n
  have s1 := b2 i hi
  have s2 := b1 (i+1) (by
    change ∀ᶠ n in U0, Sp a d (t n+1-1-(i+1))
    refine hi.mono fun n hn => ?_
    rwa [show t n+1-1-(i+1) = t n-1-i by omega])
  by_contra c
  push Not at c
  have e1 : Self (D^[i] A) := by by_contra q; exact c.1 ⟨s1,q⟩
  have e2 : Self (D^[i+1] A) := by by_contra q; exact c.2 ⟨s2,q⟩
  exact FS.no_two o _ e1 (by rw [it] at e2; exact e2)

/-- **Growing overlaps.** The lower density of the distinct lifts along one minimal orbit is at
least half of the upper Banach density of the split heights. -/
theorem overlap_density (o : FC.Yh ≠ Xs) {a d : ℕ} (ha : 3 ≤ a) (ov : Over a d) :
    ∃ A : Ms FC.Yh, bd (Sp a d)/2 ≤ liminf (fun n : ℕ => (lifts A n:ℝ)/n) atTop := by
  obtain ⟨A,hA⟩ := carry o ha ov (bd (Sp a d)) bd_nonneg fun e e0 N => bd_windows e0 N
  refine ⟨A,?_⟩
  have lo : Tendsto (fun n : ℕ => bd (Sp a d)/2-1/2*(1/(n:ℝ))) atTop
      (nhds (bd (Sp a d)/2-1/2*0)) :=
    tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero,sub_zero] at lo
  rw [← lo.liminf_eq]
  refine liminf_le_liminf ((eventually_gt_atTop 0).mono fun n hn => ?_) lo.isBoundedUnder_ge
    (isBoundedUnder_of ⟨1,fun n => frac_le⟩ : IsBoundedUnder (· ≤ ·) _ _).isCoboundedUnder_ge
  have p : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ p,sub_mul,mul_assoc,one_div_mul_cancel p.ne']
  linarith [hA n]

/-- Unique lifts along every tail: the split heights have zero upper Banach density. -/
theorem zero_density (o : FC.Yh ≠ Xs) (u : ∀ A : Ms FC.Yh, Uniq A) {a d : ℕ} (ha : 3 ≤ a)
    (ov : Over a d) : bd (Sp a d) = 0 := by
  obtain ⟨A,hA⟩ := carry o ha ov (bd (Sp a d)) bd_nonneg fun e e0 N => bd_windows e0 N
  obtain ⟨N,hN⟩ := (u A).no
  have le (n : ℕ) : lifts A n ≤ N := by
    classical
    unfold lifts win
    refine (Finset.card_le_card (t := Finset.range N) (fun i hi => ?_)).trans
      (Finset.card_range N).le
    have := (Finset.mem_filter.1 hi).2
    rw [Nat.zero_add] at this
    refine Finset.mem_range.2 ?_
    by_contra c
    exact hN i (by omega) this
  refine le_antisymm (le_of_forall_pos_le_add fun e e0 => ?_) bd_nonneg
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*N+1:ℝ)/e)
  have n0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have a1 := hA n
  have a2 : (lifts A n:ℝ) ≤ N := by exact_mod_cast le n
  rw [div_lt_iff₀ e0] at hn
  by_contra c
  push Not at c
  nlinarith

/-- Blocks of `k` consecutive missing heights occur with bounded gaps. -/
theorem missing_blocks (o : FC.Yh ≠ Xs) (u : ∀ A : Ms FC.Yh, Uniq A) {a d : ℕ} (ha : 3 ≤ a)
    (ov : Over a d) (k : ℕ) :
    ∃ B, ∀ s, ∃ t, s ≤ t ∧ t < s+B ∧ ∀ i < k, ¬ Sp a d (t+i) :=
  blocks (zero_density o u ha ov) k

end Kol.Sl
