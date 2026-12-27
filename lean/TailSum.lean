import TailDensity

/-! The remarks after D3. The paired-frequency equivalence is unconditional. -/
namespace Kol.TailTwo
open Filter
noncomputable section

def together (n : ℕ) := total A n + total B n

lemma at_boundary (r : ℕ) :
    |together (P (P r)) - (1/9:ℝ)*P (P r) - residual (1/18) r| ≤ 1/2 := by
  have z : together (P (P r)) + P r + (↑(r/2) : ℝ) = P (P r) := by
    unfold together total
    exact_mod_cast joint r
  have lo : 2*(↑(r/2) : ℝ) ≤ r := by exact_mod_cast (by omega : 2*(r/2) ≤ r)
  have hi : (r:ℝ) ≤ 2*(↑(r/2) : ℝ)+1 := by exact_mod_cast (by omega : r ≤ 2*(r/2)+1)
  rw [residual,abs_le]
  constructor <;> linarith

lemma two_delta (n : ℕ) : total [true] n - (1/2:ℝ)*n = delta (3/2) n := by
  have z : total [true] n + n = (P n : ℝ) := by unfold total; exact_mod_cast single_two n
  unfold delta
  linarith

lemma near_boundary (n : ℕ) : ∃ r, P (P r) ≤ n ∧ n ≤ P (P r) + 3 := by
  obtain ⟨s,l,u⟩ := exists_run n
  obtain ⟨r,a,b⟩ := exists_run s
  have := P_succ_le s
  have := P_succ_le r
  have := P_succ_le (P r)
  have := P_mono (show s ≤ P r + 1 by omega)
  exact ⟨r,(P_mono a).trans l,by omega⟩

lemma nearby (w : Letters) {m n : ℕ} (l : m ≤ n) (u : n ≤ m+3) :
    total w m ≤ total w n ∧ total w n ≤ total w m + 3 := by
  have p := monotone_count w l
  unfold total
  exact ⟨by exact_mod_cast p.1,by exact_mod_cast (by omega : cnt w (pre n) ≤ cnt w (pre m)+3)⟩

theorem sum_iff : Rate together (1/9) ↔ Freq [true] (1/2) := by
  constructor
  · intro h
    apply affine.mpr
    intro ε he
    obtain ⟨U,hu,p⟩ := affine.mp h (ε/8) (by positivity)
    refine ⟨4*U+6,by positivity,fun N => ?_⟩
    rw [two_delta]
    have q := residual_bound (N := N) (x := 3/2) (d := 1/18) (L := ε/8*(2*N)+U+1/2)
      (by norm_num) (by norm_num) (by constructor <;> norm_num) (by norm_num)
      (fun r t => by
        have a := p (P (P r))
        have b := at_boundary r
        have s : (P (P r) : ℝ) ≤ 2*N := by exact_mod_cast t
        rw [abs_le] at a b ⊢
        constructor <;> linarith [mul_le_mul_of_nonneg_left s he.le])
    linarith
  · intro h
    apply affine.mpr
    intro ε he
    obtain ⟨U,hu,p⟩ := affine.mp h (ε/2) (by positivity)
    refine ⟨2*U+7,by positivity,fun n => ?_⟩
    obtain ⟨r,l,u⟩ := near_boundary n
    have aux (i : ℕ) (j : i ≤ n) : |delta (3/2) i| ≤ ε/2*n + U := by
      rw [← two_delta]
      exact (p i).trans (by gcongr)
    have a := aux r ((le_P r).trans ((le_P _).trans l))
    have b := aux (P r) ((le_P _).trans l)
    have c := at_boundary r
    have t : (n:ℝ) ≤ P (P r) + (3:ℝ) := by exact_mod_cast u
    have g : (P (P r) : ℝ) ≤ n := by exact_mod_cast l
    have j := nearby A l u
    have k := nearby B l u
    unfold delta at a b
    unfold residual together at c
    unfold together
    rw [abs_le] at a b c ⊢
    constructor <;> linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)]

theorem density_rate {C N : ℕ} {d x L : ℝ} (c : Both C) (t : Root d x)
    (lo : 1 ≤ x) (hi : x ≤ 3) (hd : 2*d ≤ 1/2)
    (p : ∀ n, n ≤ 2*C*(2*N) → |total A n - d*n| ≤ L) :
    |delta x N| ≤ 16*L+54 := by
  have cp : 0 < C := by
    obtain ⟨n,h,l,_⟩ := c 1 le_rfl
    omega
  have bp := (abs_nonneg _).trans (p 0 (by omega))
  have z := max_bound (N := N) (L := 2*L+6) lo hi t hd
    (fun n hn => by
      have u := p n (hn.trans (Nat.le_mul_of_pos_left _ (by omega)))
      linarith)
    (fun n hn => by
      have u := reversal_error c A hn p
      rw [show A.reverse = B from rfl,show A.length = 4 from rfl] at u
      push_cast at u
      linarith)
  linarith

theorem density_half (e : ExactTwo) {d : ℝ} (h : Freq A d ∨ Freq B d) :
    Freq [true] (1/2) ↔ d = 1/18 := by
  obtain ⟨x,_,_,f,z⟩ := D3b_exact e h
  exact ⟨fun t => z.mp (tendsto_nhds_unique f t),fun t => by rw [← z.mpr t]; exact f⟩

#print axioms sum_iff
#print axioms density_rate
#print axioms density_half
end
end Kol.TailTwo
