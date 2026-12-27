import TailRoot

/-! Three-predecessors D3(b). Control the maximum error over all prefixes. -/
namespace Kol.TailTwo
open Kol.Seeds Filter
noncomputable section

def delta (x : ℝ) (n : ℕ) : ℝ := P n - x*n
def residual (d : ℝ) (r : ℕ) : ℝ := (1-2*d)*P (P r) - P r - (r:ℝ)/2

variable {x d L : ℝ} {N : ℕ}

lemma residual_le (r : ℕ)
    (a : |total A (P (P r)) - d*P (P r)| ≤ L)
    (b : |total B (P (P r)) - d*P (P r)| ≤ L) :
    |residual d r| ≤ 2*L+1/2 := by
  have e : total A (P (P r)) + total B (P (P r)) + P r + (↑(r/2) : ℝ) = P (P r) := by
    unfold total
    exact_mod_cast joint r
  have lo : 2*(↑(r/2) : ℝ) ≤ r := by exact_mod_cast (by omega : 2*(r/2) ≤ r)
  have hi : (r:ℝ) ≤ 2*(↑(r/2) : ℝ)+1 := by exact_mod_cast (by omega : r ≤ 2*(r/2)+1)
  unfold residual
  rw [abs_le] at a b ⊢
  constructor <;> linarith

lemma contract (t : Root d x) (hd : 2*d ≤ 1/2) (r : ℕ) :
    |delta x (P r)| ≤ |delta x r|/2 + 2*|residual d r| := by
  have xp := t.1
  have eq : (1-2*d)*delta x (P r) = residual d r - delta x r / (2*x) := by
    unfold delta residual
    field_simp
    linear_combination -(2*(P r : ℝ)) * t.2
  have c : 1 ≤ x*(1-2*d) := by
    apply le_of_mul_le_mul_left _ xp
    nlinarith [t.2]
  have q : |delta x r| / (2*x) ≤ (1-2*d)*(|delta x r|/2) := by
    rw [div_le_iff₀ (by positivity : 0 < 2*x)]
    linarith [mul_le_mul_of_nonneg_right c (abs_nonneg (delta x r))]
  apply le_of_mul_le_mul_left _ (show 0 < 1-2*d by linarith)
  have z := congrArg abs eq
  rw [abs_mul,abs_of_pos (show 0 < 1-2*d by linarith)] at z
  have u := abs_sub (residual d r) (delta x r / (2*x))
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*x)] at u
  linarith [mul_le_mul_of_nonneg_right hd (abs_nonneg (residual d r))]

lemma gap (lo : 1 ≤ x) (hi : x ≤ 3) (n : ℕ) :
    ∃ r, r ≤ n ∧ P (P r) ≤ 2*n ∧ |delta x n| ≤ |delta x (P r)| + 2 := by
  obtain ⟨r,l,u⟩ := exists_run n
  have a := P_succ_le r
  have b := PR.P_le_two (P r)
  have c := le_P r
  refine ⟨r,by omega,by omega,?_⟩
  by_cases e : n = P r
  · rw [e]; linarith
  have eq : n = P r + 1 := by omega
  rw [eq,delta,P_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one,delta,abs_le]
  have v : 1 ≤ (val (k (P r)) : ℝ) ∧ (val (k (P r)) : ℝ) ≤ 2 := by
    cases k (P r) <;> norm_num [val]
  constructor <;> linarith [le_abs_self ((P (P r) : ℝ)-x*P r),
    neg_le_abs ((P (P r) : ℝ)-x*P r)]

lemma residual_bound (lo : 1 ≤ x) (hi : x ≤ 3) (t : Root d x) (hd : 2*d ≤ 1/2)
    (err : ∀ r, P (P r) ≤ 2*N → |residual d r| ≤ L) :
    |delta x N| ≤ 4*L+4 := by
  obtain ⟨n,hn,m⟩ := Finset.exists_max_image (Finset.range (N+1))
    (fun i => |delta x i|) ⟨N,Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hn
  obtain ⟨r,u,v,z⟩ := gap lo hi n
  have p := err r (by omega)
  have q := contract t hd r
  have j := m N (Finset.mem_range.mpr (by omega))
  have k := m r (Finset.mem_range.mpr (by omega))
  linarith

theorem max_bound (lo : 1 ≤ x) (hi : x ≤ 3) (t : Root d x) (hd : 2*d ≤ 1/2)
    (a : ∀ n, n ≤ 2*N → |total A n - d*n| ≤ L)
    (b : ∀ n, n ≤ 2*N → |total B n - d*n| ≤ L) :
    |delta x N| ≤ 8*L+6 := by
  have z := residual_bound (N := N) (L := 2*L+1/2) lo hi t hd
    (fun r u => residual_le r (a _ u) (b _ u))
  linarith

theorem density (a : Freq A d) (b : Freq B d) (t : Root d x) : Freq [true] (x-1) := by
  obtain ⟨l,h⟩ := freq_range a b
  obtain ⟨y,lo,hi,u⟩ := get_root l h
  obtain rfl := unique_root t u
  apply affine.mpr
  intro ε he
  obtain ⟨U,hu,p⟩ := affine.mp a (ε/16) (by positivity)
  obtain ⟨V,hv,q⟩ := affine.mp b (ε/16) (by positivity)
  refine ⟨8*(U+V)+6,by positivity,fun N => ?_⟩
  have z := max_bound (N := N) (L := ε/16*(2*N)+(U+V)) lo hi t h
    (fun n hn => (p n).trans (by
      have nn : (n:ℝ) ≤ 2*N := by exact_mod_cast hn
      gcongr; linarith))
    (fun n hn => (q n).trans (by
      have nn : (n:ℝ) ≤ 2*N := by exact_mod_cast hn
      gcongr; linarith))
  have eq : total [true] N + N = (P N : ℝ) := by unfold total; exact_mod_cast single_two N
  rw [show total [true] N - (x-1)*N = delta x N by unfold delta; linarith]
  linarith

theorem D3b_exact (e : ExactTwo) (h : Freq A d ∨ Freq B d) :
    ∃ x, Root d x ∧ (∀ y, Root d y → y = x) ∧ Freq [true] (x-1) ∧
      (x-1 = 1/2 ↔ d = 1/18) := by
  have p : Freq A d ∧ Freq B d := by
    rcases h with a|b
    · exact ⟨a,reversal_freq e A a⟩
    · exact ⟨reversal_freq e B b,b⟩
  obtain ⟨l,u⟩ := freq_range p.1 p.2
  obtain ⟨x,_,_,r⟩ := get_root l u
  exact ⟨x,r,fun _ s => unique_root s r,density p.1 p.2 r,half_iff r⟩

theorem D3b (r : Recurrent) (o : ¬ Universal) (h : Freq A d ∨ Freq B d) :
    ∃ x, Root d x ∧ (∀ y, Root d y → y = x) ∧ Freq [true] (x-1) ∧
      (x-1 = 1/2 ↔ d = 1/18) :=
  D3b_exact ((theoremD.mp (fun a b _ => r a b)).resolve_left o) h

#print axioms max_bound
#print axioms D3b_exact
#print axioms D3b
end
end Kol.TailTwo
