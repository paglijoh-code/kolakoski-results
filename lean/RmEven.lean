import MixRuns
import KolakoskiCore.ParityLock

/-! structure/rate-and-morphicity, §8: the sequence over {2,4} that starts with 2 and equals its own
run-length sequence is morphic and has density 1/2. -/
namespace Kol.Rm.Even
open Finset Filter Topology
open Kol.MA (Su Su_succ IsD)
variable {n m i j : ℕ}

/-- The letter for a truth value. -/
def vl (c : Bool) : ℕ := if c then 4 else 2

lemma vl_two (c : Bool) : 2 ≤ vl c := by cases c <;> decide
lemma vl_four (c : Bool) : vl c ≤ 4 := by cases c <;> decide

/-- The number of the run of the place n, and how many letters of this run follow. -/
def st : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => if (st n).2 = 0 then ((st n).1+1,if _h : (st n).1+1 ≤ n then vl (st ((st n).1+1)).1.bodd-1 else 0)
      else ((st n).1,(st n).2-1)
termination_by n => n
decreasing_by all_goals omega

/-- true for the letter 4. -/
def b (n : ℕ) : Bool := (st n).1.bodd
/-- The sequence. -/
def z (n : ℕ) : ℕ := vl (b n)

lemma z_eq (i : ℕ) : z i = vl (b i) := rfl

lemma ps_ge (i : ℕ) : 2*i ≤ Su z i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [Su_succ,z_eq i]; have := vl_two (b i); omega

lemma st_spec (n : ℕ) : Su z (st n).1 ≤ n ∧ n+(st n).2+1 = Su z ((st n).1+1) := by
  induction n with
  | zero =>
    have e : st 0 = (0,1) := by rw [st]
    have z0 : z 0 = 2 := by unfold z b; rw [e]; rfl
    rw [e]; exact ⟨le_rfl,by rw [Su_succ,z0]; rfl⟩
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih
    rw [st]
    by_cases c : (st n).2 = 0
    · have g := ps_ge ((st n).1+1)
      have l : (st n).1+1 ≤ n := by omega
      rw [ite_eq_left c,dite_eq_left l]
      refine ⟨by dsimp only; omega,?_⟩
      dsimp only
      have e : z ((st n).1+1) = vl (st ((st n).1+1)).1.bodd := rfl
      have := vl_two (st ((st n).1+1)).1.bodd
      rw [Su_succ z ((st n).1+1),e]; omega
    · rw [ite_eq_right c]
      exact ⟨by dsimp only; omega,by dsimp only; omega⟩

lemma ps_mono : Monotone (Su z) := monotone_nat_of_le_succ fun i => by rw [Su_succ]; exact Nat.le_add_right _ _

lemma st_run (hj : j < z i) : (st (Su z i+j)).1 = i := by
  obtain ⟨h1,h2⟩ := st_spec (Su z i+j)
  have e := Su_succ z i
  rcases lt_trichotomy (st (Su z i+j)).1 i with c | c | c
  · have := ps_mono (show (st (Su z i+j)).1+1 ≤ i from c); omega
  · exact c
  · have := ps_mono (show i+1 ≤ (st (Su z i+j)).1 from c); omega

lemma b_run (hj : j < z i) : b (Su z i+j) = i.bodd := by unfold b; rw [st_run hj]

lemma z_pos (i : ℕ) : 0 < z i := by have := vl_two (b i); unfold z; omega

lemma z_zero : z 0 = 2 := by unfold z b; rw [st]; rfl

/-- It equals its own run-length sequence. -/
theorem self : IsD z z := by
  intro n
  have p := z_pos n
  have a : b (Su z n) = n.bodd := b_run (j := 0) p
  refine ⟨p,fun j hj => ?_,?_⟩
  · rw [z_eq (Su z n+j),z_eq (Su z n),b_run hj,a]
  · have c : b (Su z (n+1)) = (n+1).bodd := b_run (j := 0) (z_pos (n+1))
    rw [z_eq (Su z (n+1)),z_eq (Su z n),a,c,Nat.bodd_succ]
    cases n.bodd <;> decide

/-- It is the only such sequence over {2,4}. -/
theorem unique {x : ℕ → ℕ} (h : IsD x x) (two : ∀ n, x n = 2 ∨ x n = 4) (h0 : x 0 = 2) : x = z := by
  have t (n : ℕ) : z n = 2 ∨ z n = 4 := by unfold z; cases b n; exacts [.inl rfl,.inr rfl]
  have e := h0.trans z_zero.symm
  exact (MA.pair_unique h h self self two t two t e e).1

lemma z_even (i : ℕ) : (z i).bodd = false := by unfold z; cases b i <;> rfl

lemma ps_even (i : ℕ) : (Su z i).bodd = false := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Su_succ,Nat.bodd_add,ih,z_even]; rfl

/-- 22 → 2244 and 44 → 22224444, with the place in the pair as a second coordinate. -/
def sub (v : Bool × Bool) : List (Bool × Bool) :=
  if v.1 then [(v.2,false),(v.2,true),(v.2,false),(v.2,true)] else [(v.2,false),(v.2,true)]

lemma sub_len (c e : Bool) : (sub (c,e)).length = vl c := by cases c <;> rfl

lemma sub_get (c e : Bool) (j : ℕ) (hj : j < (sub (c,e)).length) : (sub (c,e))[j] = (e,j.bodd) := by
  have h := hj
  rw [sub_len] at h
  cases c
  · have : j < 2 := h
    interval_cases j <;> rfl
  · have : j < 4 := h
    interval_cases j <;> rfl

/-- It is morphic. -/
theorem morphic : PL.Morphic b := by
  refine ⟨Bool × Bool,inferInstance,sub,fun i => (b i,i.bodd),Prod.fst,?_,?_,?_,fun _ => rfl⟩
  · rintro ⟨_ | _,_⟩ <;> simp [sub]
  · refine ⟨Su z,rfl,fun i => ⟨?_,fun j hj => ?_⟩⟩
    · rw [Su_succ,sub_len]; rfl
    · have hj' : j < z i := by rwa [sub_len] at hj
      rw [sub_get]
      dsimp only
      rw [b_run hj',Nat.bodd_add,ps_even,Bool.false_xor]
  · rw [sub_len]; exact vl_two _

/-- +1 for a 4, −1 for a 2. -/
def sg (c : Bool) : ℤ := if c then 1 else -1
/-- The number of 4s minus the number of 2s among the first n letters. -/
def A (n : ℕ) : ℤ := ∑ i ∈ range n, sg (b i)

lemma A_run (h : j ≤ z i) : A (Su z i+j) = A (Su z i)+j*sg i.bodd := by
  unfold A
  have e : ∑ x ∈ range j, sg (b (Su z i+x)) = ∑ _x ∈ range j, sg i.bodd :=
    sum_congr rfl fun x hx => by rw [b_run ((mem_range.1 hx).trans_le h)]
  rw [sum_range_add,e,sum_const,card_range,nsmul_eq_mul]

lemma pair (i : ℕ) : b (2*i+1) = b (2*i) := by
  obtain ⟨m,j,hj,e⟩ := MA.Su_ex (y := z) z_pos (2*i)
  have p := congrArg Nat.bodd e
  rw [Nat.bodd_add,ps_even,Bool.false_xor,Nat.bodd_mul] at p
  have p : j.bodd = false := by rw [← p]; rfl
  have q : j+1 < z m := by
    refine lt_of_le_of_ne hj fun c => ?_
    have := congrArg Nat.bodd c
    change (j+1).bodd = _ at this
    rw [Nat.bodd_succ,p,z_even] at this; cases this
  rw [e,add_assoc,b_run q,b_run hj]

lemma A_two (i : ℕ) : A (Su z (2*i)) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by ring,Su_succ,A_run le_rfl,Su_succ,A_run le_rfl,ih]
    have o : (2*i).bodd = false := by rw [Nat.bodd_mul]; rfl
    have e : z (2*i+1) = z (2*i) := by rw [z_eq (2*i+1),pair,z_eq (2*i)]
    rw [Nat.bodd_succ,o,e]; unfold sg; simp

lemma A_abs (n : ℕ) : |A n| ≤ 8 := by
  have run (i j : ℕ) (h : j ≤ z i) : |A (Su z i+j)-A (Su z i)| ≤ 4 := by
    rw [A_run h,add_sub_cancel_left,abs_mul,Nat.abs_cast]
    have : |sg i.bodd| = 1 := by cases i.bodd <;> rfl
    rw [this,mul_one]; exact_mod_cast h.trans (vl_four (b i))
  obtain ⟨m,j,hj,rfl⟩ := MA.Su_ex (y := z) z_pos n
  have r := run m j hj.le
  obtain ⟨i,c | c⟩ := Nat.even_or_odd' m
  · rw [c,A_two,sub_zero] at r; rw [c]; omega
  · have s := run (2*i) (z (2*i)) le_rfl
    rw [A_two,sub_zero,← Su_succ,← c] at s
    have := abs_sub_abs_le_abs_sub (A (Su z m+j)) (A (Su z m)); omega

/-- The letters 2 and 4 have density 1/2. -/
theorem density : Tendsto (fun n : ℕ => (((range n).filter fun i => z i = 2).card:ℝ)/n) atTop (𝓝 (1/2)) := by
  have cnt (n : ℕ) : 2*(((range n).filter fun i => z i = 2).card:ℤ) = n-A n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have a : A (n+1) = A n+sg (b n) := sum_range_succ _ _
      rw [range_add_one,filter_insert,a]
      have e : z n = vl (b n) := rfl
      cases c : b n
      · rw [c] at e
        rw [ite_eq_left (show z n = 2 from e),card_insert_of_notMem (by simp)]
        change _ = ((n+1:ℕ):ℤ)-(A n+-1); push_cast; linarith
      · rw [c] at e
        rw [ite_eq_right (by rw [e]; decide)]
        change _ = ((n+1:ℕ):ℤ)-(A n+1); push_cast; linarith
  have err : Tendsto (fun n : ℕ => (A n:ℝ)/n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => (8:ℝ)/n) (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat 8)
    rw [Real.norm_eq_abs,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast A_abs n) (Nat.cast_nonneg n)
  have lim : Tendsto (fun n : ℕ => 1/2-(A n:ℝ)/n/2) atTop (𝓝 (1/2)) := by
    have := (err.div_const 2).const_sub (1/2)
    rwa [zero_div,sub_zero] at this
  refine lim.congr' (eventually_atTop.2 ⟨1,fun n hn => ?_⟩)
  have n0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have c : 2*(((range n).filter fun i => z i = 2).card:ℝ) = n-A n := by exact_mod_cast cnt n
  field_simp; linarith

end Kol.Rm.Even
