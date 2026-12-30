import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! structure/split-lifts: records of density read downwards. Windows of density `c-ε` contain
long intervals all of whose upper ends have density `c-2ε`; the limit of the reversed records
has every initial density at least `c`. -/
namespace Kol.Sl
open Filter
open scoped Classical in
/-- The number of `t` with `s ≤ t < s+m` and `p t`. -/
noncomputable def win (p : ℕ → Prop) (s m : ℕ) : ℕ := ((Finset.range m).filter fun i => p (s+i)).card

variable {p : ℕ → Prop} {s m n : ℕ} {c e : ℝ}

lemma win_zero : win p s 0 = 0 := by simp [win]

open scoped Classical in
lemma win_succ : win p s (m+1) = win p s m+if p (s+m) then 1 else 0 := by
  unfold win
  rw [Finset.range_add_one,Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

open scoped Classical in
lemma win_le : win p s m ≤ m := (Finset.card_filter_le _ _).trans (Finset.card_range m).le

open scoped Classical in
/-- The same count, read downwards from the top. -/
lemma win_down (h : ℕ) (l : s+m = h) : ∀ j ≤ m,
    win p s m = win p s (m-j)+win (fun i => p (h-1-i)) 0 j := by
  intro j
  induction j with
  | zero => intro _; simp [win_zero]
  | succ j ih =>
    intro hj
    rw [ih (by omega),win_succ,show m-j = m-(j+1)+1 by omega,win_succ,
      show h-1-(0+j) = s+(m-(j+1)) by omega]
    split_ifs <;> omega

/-- One window of density at least `c-e`. -/
theorem window_suffix (ec : -1 ≤ c-2*e) (N : ℕ)
    (h : (c-e)*N ≤ win p s N) :
    ∃ m ≤ N, e*N ≤ 2*m ∧ ∀ j ≤ m, (c-2*e)*j ≤ win (fun i => p (s+m-1-i)) 0 j := by
  let f (m : ℕ) : ℝ := win p s m-(c-2*e)*m
  obtain ⟨m,hm,mx⟩ := (Finset.range (N+1)).exists_max_image f ⟨0,by simp⟩
  refine ⟨m,by have := Finset.mem_range.1 hm; omega,?_,fun j hj => ?_⟩
  · have a := mx N (by simp)
    have b : (win p s m:ℝ) ≤ m := by exact_mod_cast win_le
    have m0 : (0:ℝ) ≤ m := by positivity
    simp only [f] at a
    nlinarith [mul_le_mul_of_nonneg_right ec m0]
  · have a := mx (m-j) (Finset.mem_range.2 (by have := Finset.mem_range.1 hm; omega))
    have d := win_down (p := p) (s := s) (m := m) (s+m) rfl j hj
    simp only [f] at a
    rw [d,Nat.cast_sub hj] at a
    push_cast at a
    linarith

open scoped Classical in
/-- The reversed records and their limit: windows of density `c-ε`, arbitrarily long, for a
property that may depend on the window. -/
theorem limit_record {T : Type*} (q : T → ℕ → Prop) (c : ℝ) (c0 : 0 ≤ c)
    (h : ∀ e > 0, ∀ N₀ : ℕ, ∃ x, ∃ N ≥ N₀, ∃ s, (c-e)*N ≤ win (q x) s N) :
    ∃ (x : ℕ → T) (t : ℕ → ℕ), (∀ n, n ≤ t n) ∧ ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      ∀ m, c*m ≤ win (fun i => ∀ᶠ n in U, q (x n) (t n-1-i)) 0 m := by
  have ch (n : ℕ) : ∃ x t, n ≤ t ∧ ∀ j ≤ n, (c-2/(n+2:ℝ))*j ≤ win (fun i => q x (t-1-i)) 0 j := by
    have p2 : (0:ℝ) < n+2 := by positivity
    obtain ⟨x,N,hN,s,w⟩ := h (1/(n+2)) (by positivity) (2*n*(n+2))
    have le : 2*(1/(n+2:ℝ)) ≤ 1 := by
      rw [mul_one_div,div_le_one p2]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    obtain ⟨m,-,l,hm⟩ := window_suffix (by linarith) N w
    have nm : n ≤ m := by
      have a : (2*n*(n+2):ℝ) ≤ N := by exact_mod_cast hN
      have b : 1/(n+2:ℝ)*(2*n*(n+2)) ≤ 1/(n+2)*N := mul_le_mul_of_nonneg_left a (by positivity)
      have d : 1/(n+2:ℝ)*(2*n*(n+2)) = 2*n := by field_simp
      have : (n:ℝ) ≤ m := by linarith
      exact_mod_cast this
    refine ⟨x,s+m,by omega,fun j hj => ?_⟩
    have := hm j (hj.trans nm)
    rwa [mul_one_div] at this
  choose x t ht hw using ch
  refine ⟨x,t,ht,fun U hU m => ?_⟩
  have key : ∀ m, ∀ᶠ n in U, win (fun i => q (x n) (t n-1-i)) 0 m =
      win (fun i => ∀ᶠ n in U, q (x n) (t n-1-i)) 0 m := by
    intro m
    induction m with
    | zero => exact .of_forall fun n => by rw [win_zero,win_zero]
    | succ m ih =>
      have st : ∀ᶠ n in U, (q (x n) (t n-1-(0+m)) ↔ ∀ᶠ n in U, q (x n) (t n-1-(0+m))) := by
        by_cases z : ∀ᶠ n in U, q (x n) (t n-1-(0+m))
        · filter_upwards [z] with n hn; exact ⟨fun _ => z,fun _ => hn⟩
        · filter_upwards [Ultrafilter.eventually_not.2 z] with n hn
          exact ⟨fun w => (hn w).elim,fun w => (z w).elim⟩
      filter_upwards [ih,st] with n h1 h2
      rw [win_succ,win_succ,h1]
      exact congrArg _ (if_congr h2 rfl rfl)
  refine le_of_forall_pos_le_add fun e e0 => ?_
  have ev : ∀ᶠ n : ℕ in atTop, 2/(n+2:ℝ)*m < e := by
    have : Tendsto (fun n : ℕ => 2/(n+2:ℝ)*m) atTop (nhds (0*m)) :=
      ((tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        tendsto_natCast_atTop_atTop))).mul_const _
    rw [zero_mul] at this
    exact this.eventually_lt_const e0
  obtain ⟨n,⟨a,b⟩,l⟩ := ((key m).and (hU ev) |>.and (hU (eventually_ge_atTop m))).exists
  have := hw n m l
  rw [a] at this
  linarith

/-- The upper Banach density. -/
noncomputable def bd (p : ℕ → Prop) : ℝ := limsup (fun N : ℕ => ⨆ s, (win p s N:ℝ)/N) atTop

lemma frac_le : (win p s m:ℝ)/m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast win_le) (by positivity)

lemma frac_bdd (m : ℕ) : BddAbove (Set.range fun s => (win p s m:ℝ)/m) :=
  ⟨1,by rintro _ ⟨s,rfl⟩; exact frac_le⟩

lemma bd_bdd : IsBoundedUnder (· ≤ ·) atTop fun N : ℕ => ⨆ s, (win p s N:ℝ)/N :=
  isBoundedUnder_of ⟨1,fun _ => ciSup_le fun _ => frac_le⟩

lemma sup_nonneg (m : ℕ) : 0 ≤ ⨆ s, (win p s m:ℝ)/m :=
  Real.iSup_nonneg fun _ => by positivity

lemma bd_cobdd : IsCoboundedUnder (· ≤ ·) atTop fun N : ℕ => ⨆ s, (win p s N:ℝ)/N :=
  (isBoundedUnder_of ⟨0,fun _ => sup_nonneg _⟩ : IsBoundedUnder (· ≥ ·) _ _).isCoboundedUnder_le

lemma bd_nonneg : 0 ≤ bd p :=
  le_limsup_of_frequently_le (Frequently.of_forall fun _ => sup_nonneg _) bd_bdd

/-- Long windows of density near the upper Banach density. -/
theorem bd_windows (e0 : 0 < e) (N₀ : ℕ) : ∃ N ≥ N₀, ∃ s, (bd p-e)*N ≤ win p s N := by
  have f := frequently_lt_of_lt_limsup bd_cobdd (show bd p-e < bd p by linarith)
  obtain ⟨N,hN,h⟩ := frequently_atTop.1 f (N₀+1)
  obtain ⟨s,hs⟩ := exists_lt_of_lt_ciSup h
  refine ⟨N,by omega,s,?_⟩
  have : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact ((lt_div_iff₀ this).1 hs).le

/-- Windows of density at least `c`, arbitrarily long, bound the density from below. -/
theorem le_bd (h : ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ s, c*N ≤ win p s N) : c ≤ bd p := by
  refine le_limsup_of_frequently_le (frequently_atTop.2 fun M => ?_) bd_bdd
  obtain ⟨N,hN,s,hs⟩ := h (M+1)
  have : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact ⟨N,by omega,((le_div_iff₀ this).2 hs).trans (le_ciSup (frac_bdd N) s)⟩

open scoped Classical in
/-- Zero density: blocks of `k` missing places occur with bounded gaps. -/
theorem blocks (h : bd p = 0) (k : ℕ) : ∃ B, ∀ s, ∃ t, s ≤ t ∧ t < s+B ∧ ∀ i < k, ¬ p (t+i) := by
  by_contra c
  push Not at c
  have k0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | q
    · obtain ⟨s,hs⟩ := c 1
      obtain ⟨i,hi,-⟩ := hs s le_rfl (by omega)
      omega
    · exact q
  have cnt (s : ℕ) (B : ℕ) (hs : ∀ t, s ≤ t → t < s+B → ∃ i < k, p (t+i)) :
      ∀ m, m*k ≤ B → m ≤ win p s (m*k) := by
    intro m
    induction m with
    | zero => intro _; omega
    | succ m ih =>
      intro l
      have l' : m*k+k ≤ B := by rw [← Nat.succ_mul]; exact l
      have a := ih (by omega)
      obtain ⟨i,hi,pi⟩ := hs (s+m*k) (by omega) (by omega)
      have mono : ∀ u v, u ≤ v → win p s u ≤ win p s v := fun u v h =>
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))
      have b := mono (m*k+i+1) ((m+1)*k) (by rw [Nat.succ_mul]; omega)
      have d := mono (m*k) (m*k+i) (by omega)
      have e : win p s (m*k+i+1) = win p s (m*k+i)+1 := by
        rw [win_succ,ite_eq_left (by rwa [← Nat.add_assoc])]
      omega
  have : (1:ℝ)/k ≤ bd p := le_bd fun N => by
    obtain ⟨s,hs⟩ := c (N*k)
    refine ⟨N*k,Nat.le_mul_of_pos_right _ k0,s,?_⟩
    have := cnt s (N*k) hs N le_rfl
    have kk : (k:ℝ) ≠ 0 := by positivity
    push_cast
    rw [show 1/(k:ℝ)*(N*k) = N by field_simp]
    exact_mod_cast this
  have : (0:ℝ) < 1/k := by positivity
  linarith

end Kol.Sl
