import ReturnPower

/-! Second-start, directional estimates for a repeat crossing its own image. -/
namespace Kol.ReturnDirection
open Kol.PR Kol.SecondStart Kol.ReturnPower

theorem tight_prefix {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ B : ℕ, ∀ j, 1499*j ≤ 1000*P j + B ∧ 1000*P j ≤ 1501*j + B := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (DB.density_bound h₁ h₂ (show (0 : ℝ) < 1/2000 by norm_num))
  refine ⟨2000*(N+1), fun j => ?_⟩
  by_cases small : j ≤ N
  · have := P_le_two j
    omega
  have hj : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  obtain ⟨l,u⟩ := hN j (by omega)
  unfold DB.q at l u
  rw [le_div_iff₀ (by positivity)] at l
  rw [div_le_iff₀ (by positivity)] at u
  have eq := BDK.P_h j
  unfold BDK.h at eq
  have lo : 1499*j ≤ 1000*P j := by
    exact_mod_cast (show 1499*(j : ℝ) ≤ 1000*P j by linarith)
  have hi : 1000*P j ≤ 1501*j := by
    exact_mod_cast (show 1000*(P j : ℝ) ≤ 1501*j by linarith)
  omega

def Tight (B : ℕ) := ∀ j, 1499*j ≤ 1000*P j + B ∧ 1000*P j ≤ 1501*j + B

/-- A prefix placement with the indicated terminal data is short. -/
theorem placement {v L t c d B : ℕ} (hp : Tight B) (large : 1000*(B+1) ≤ v)
    (terminal : v = P^[t] c) (bound : L+4 ≤ P^[t] 7) (small : d ≤ 1)
    (agree : ∀ i < t, (P^[i] d).bodd = (P^[i] c).bodd) :
    1000*L ≤ 199*v := by
  have order : d < c := by
    by_contra! bad
    have fix : P^[t] 1 = 1 := Function.iterate_fixed (by decide +kernel : P 1 = 1) t
    have := iter_mono t (bad.trans small)
    omega
  have big := later_cut order agree terminal.le (by omega)
  have h := iter_mono t ((show P (P (P (P 7))) ≤ 41 by decide +kernel).trans big)
  have comm (a : ℕ) : P^[t] (P a) = P (P^[t] a) :=
    (Function.iterate_succ_apply P t a).symm.trans (iter_succ t a)
  rw [comm,comm,comm,comm,← terminal] at h
  have u : P (P (P (P L))) ≤ v :=
    (P_mono (P_mono (P_mono (P_mono (show L ≤ P^[t] 7 by omega))))).trans h
  have := (hp L).1
  have := (hp (P L)).1
  have := (hp (P (P L))).1
  have := (hp (P (P (P L)))).1
  omega

theorem from_arms {x n y u B : ℕ} (hp : Tight B) (large : 1000*(B+1) ≤ y)
    (cross : P u + x = u+y) (inside : x ≤ u)
    (arm₁ : 5*(u-x) ≤ u) (arm₂ : 5*(x+n-u) ≤ u) :
    1000*n < 309*y := by
  have := (hp u).1
  omega

lemma small_seed_rate {x n y B : ℕ} (hp : Tight B) (large : 1000*(B+1) ≤ y)
    (h : P (P (P (x+n))) ≤ y ∨ (x+n ≤ P (P (P x)) ∧ P (P (x+n)) ≤ y)) :
    1000*n < 315*y := by
  have := (hp (x+n)).1
  have := (hp (P (x+n))).1
  have := (hp (P (P (x+n)))).1
  have := (hp x).2
  have := (hp (P x)).2
  have := (hp (P (P x))).2
  rcases h with h | h <;> omega

/-- When the end of the first copy passes its own image the large seeds
are impossible. This argument includes starts zero and one. -/
theorem past_image {a c n B : ℕ} (hp : Tight B) (large : 1000*(B+1) ≤ c)
    (order : a < c) (same : seg a (a+n) = seg c (c+n)) (past : P a < a+n) :
    1000*n < 315*c := by
  by_cases long : 81 ≤ n
  · obtain ⟨t,x,z,y,w,hx,hy,_,later,width,_,_,ex,ez,ey,_⟩ :=
      descent41 order (by omega) same
    by_cases small : x 0 ≤ 11
    · have cases := small_seeds hx hy width later small
      rw [ex,ez,ey] at cases
      exact small_seed_rate hp large cases
    obtain ⟨_,_,hg⟩ := big_gap hx width (by omega) (by omega)
    rw [ex,ez] at hg
    omega
  omega

/-- Disjoint from the crossing range on the high side. -/
theorem beyond {a c n B : ℕ} (hp : Tight B) (large : 1000*(B+1) ≤ c)
    (order : a < c) (same : seg a (a+n) = seg c (c+n)) (high : P (a+n) < c+n) :
    1000*n < 315*c := by
  by_cases past : P a < a+n
  · exact past_image hp large order same past
  have := (hp a).2
  have := (hp (a+n)).1
  have : 100*n < 29*c := by omega
  omega

lemma crossing {a c n : ℕ} (lo : P a ≤ c) (hi : c+n ≤ P (a+n)) :
    ∃ u, a ≤ u ∧ u ≤ a+n ∧ P u + a = u+c := by
  induction n with
  | zero => simp only [Nat.add_zero] at hi; exact ⟨a,le_rfl,le_rfl,by omega⟩
  | succ n ih =>
    by_cases before : c+n ≤ P (a+n)
    · obtain ⟨u,h,l,e⟩ := ih before
      exact ⟨u,h,by omega,e⟩
    rw [← Nat.add_assoc a n 1] at hi
    have := BDK.P_step (a+n)
    exact ⟨a+n+1,by omega,by omega,by omega⟩

#print axioms placement
#print axioms beyond
end Kol.ReturnDirection
