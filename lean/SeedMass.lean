import SeedFibre

/-! Count actual path successes by destination. No independence assumption. -/
namespace Kol.Seeds
open Kol.ReturnGaps Kol.ReturnPads
open scoped Classical
noncomputable section
variable {n j x m : ℕ} {u : Word}

def cuts (j : ℕ) := Finset.Icc (left^[j] 9) (right^[j] 9)
def endsAt (n j x : ℕ) := (cube n).filter fun v => out n j x v ∈ targets n true
def level (n j : ℕ) := (cuts j).biUnion (endsAt n j)
def above (n m : ℕ) := (Finset.Ioc m n).biUnion (level n)
def mass (n : ℕ) (s : Finset Word) : ℝ := (s.card : ℝ) / 2^n
def fraction (n : ℕ) := mass n (above n 0)

theorem by_path : u ∈ above n m ↔ u.length = n ∧
    ∃ p : Path, m < p.length ∧ p.length ≤ n ∧
      (follow (phs n 9 ++ u) p).take n ∈ targets n true := by
  simp only [above,level,cuts,endsAt,Finset.mem_biUnion,Finset.mem_Ioc,Finset.mem_Icc,
    Finset.mem_filter,mem_cube]
  constructor
  · rintro ⟨j,⟨l,r⟩,x,⟨a,b⟩,e,t⟩
    obtain ⟨p,h,d⟩ := all_cuts j x a b
    exact ⟨e,p,by omega,by omega,by rw [common p n u (by omega),h,d]; exact t⟩
  · rintro ⟨e,p,l,r,t⟩
    rw [common p n u r] at t
    exact ⟨_,⟨l,r⟩,dest p,inside p,e,t⟩

lemma width_step (j : ℕ) :
    3 * (cuts (j+1)).card + 12 ≤ 5 * (cuts j).card + 20 := by
  let a := left^[j] 9
  let b := right^[j] 9
  have ab : a ≤ b := iter_order le_rfl j
  have s := FC.run_sum a (b-a)
  rw [Nat.add_sub_of_le ab] at s
  unfold cuts
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Nat.card_Icc,Nat.card_Icc]
  change 3 * (P b + 1 + 1 - (P a - 1)) + 12 ≤ 5 * (b + 1 - a) + 20
  omega

lemma width (j : ℕ) : ((cuts j).card : ℝ) + 4 ≤ 5*(5/3:ℝ)^j := by
  induction j with
  | zero => norm_num [cuts]
  | succ j ih =>
    have e : 3 * ((cuts (j+1)).card : ℝ) + 12 ≤ 5 * ((cuts j).card : ℝ) + 20 := by
      exact_mod_cast width_step j
    rw [pow_succ]
    linarith

lemma per_cut (h : j ≤ n) (x : ℕ) : (endsAt n j x).card ≤ 8 * 2^(n-j) := by
  let ts := (targets n true).toFinset
  have eq : endsAt n j x = ts.biUnion (fibre n j x) := by
    ext v
    simp [endsAt,ts,fibre,and_comm]
  have small : ts.card ≤ 8 := by
    have := List.toFinset_card_le (targets n true)
    exact this.trans (by simp [targets])
  rw [eq]
  calc
    _ ≤ ∑ t ∈ ts, (fibre n j x t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ ts, 2^(n-j) := Finset.sum_le_sum fun t _ => fibre_bound h t
    _ ≤ 8 * 2^(n-j) := by simpa using Nat.mul_le_mul_right (2^(n-j)) small

lemma per_level (h : j ≤ n) :
    (level n j).card ≤ (cuts j).card * (8 * 2^(n-j)) := by
  unfold level
  refine Finset.card_biUnion_le.trans ?_
  simpa using (Finset.sum_le_sum (s := cuts j) (fun x _ => per_cut h x))

theorem level_mass (h : j ≤ n) : mass n (level n j) ≤ 40 * (5/6:ℝ)^j := by
  have w := width j
  have size : ((level n j).card : ℝ) ≤ (cuts j).card * (8 * (2:ℝ)^(n-j)) := by
    exact_mod_cast per_level h
  have pow : (2:ℝ)^n = 2^j * 2^(n-j) := by rw [← pow_add,Nat.add_sub_of_le h]
  unfold mass
  apply (div_le_iff₀ (by positivity)).mpr
  apply size.trans
  rw [pow, ← mul_assoc, ← mul_assoc, mul_assoc (40:ℝ), ← mul_pow]
  have z : (5:ℝ)/6 * 2 = 5/3 := by norm_num
  rw [z]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem tail_sum (n m : ℕ) :
    mass n (above n m) ≤ ∑ j ∈ Finset.Ioc m n, 40 * (5/6:ℝ)^j := by
  have h : (above n m).card ≤ ∑ j ∈ Finset.Ioc m n, (level n j).card :=
    Finset.card_biUnion_le
  calc
    _ ≤ (∑ j ∈ Finset.Ioc m n, ((level n j).card : ℝ)) / 2^n :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun _ hj => level_mass (Finset.mem_Ioc.mp hj).2


theorem uniform_tail (n m : ℕ) :
    mass n (above n m) ≤ 200 * (5/6:ℝ)^m := by
  apply (tail_sum n m).trans
  by_cases h : m ≤ n
  · suffices (∑ j ∈ Finset.Ioc m n, 40 * (5/6:ℝ)^j) + 200 * (5/6:ℝ)^n =
        200 * (5/6:ℝ)^m from by
      have : 0 ≤ 200 * (5/6:ℝ)^n := by positivity
      linarith
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      rw [Finset.sum_Ioc_succ_top h,pow_succ]
      linarith
  · rw [Finset.Ioc_eq_empty_of_le (by omega),Finset.sum_empty]
    positivity

#print axioms by_path
#print axioms uniform_tail
end
end Kol.Seeds
