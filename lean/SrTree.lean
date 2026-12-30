import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! short-returns, Section 7: fair letters on a binary tree and the counting argument behind
Theorem 3.

`st c u` is the state after the letter c in the state u, and `l u` is the length read in the
state u. Words and formal towers (Section 8) are two examples. -/
namespace Kol.Sr
open Finset

/-- The probability of an event for n fair letters. -/
noncomputable def pr (n : ℕ) (E : List Bool → Prop) : ℝ :=
  open Classical in ((univ.filter fun s : Fin n → Bool => E (List.ofFn s)).card : ℝ)/2^n

lemma pr_zero (E : List Bool → Prop) [Decidable (E [])] : pr 0 E = if E [] then 1 else 0 := by
  classical
  unfold pr
  by_cases h : E [] <;> simp [h]

lemma pr_succ (n : ℕ) (E : List Bool → Prop) :
    pr (n+1) E = (pr n (fun s => E (false :: s))+pr n (fun s => E (true :: s)))/2 := by
  classical
  have key : (univ.filter fun s : Fin (n+1) → Bool => E (List.ofFn s)).card =
      (univ.filter fun s : Fin n → Bool => E (false :: List.ofFn s)).card+
      (univ.filter fun s : Fin n → Bool => E (true :: List.ofFn s)).card := by
    rw [card_filter,card_filter,card_filter,← (Fin.consEquiv fun _ => Bool).sum_comp,
      Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
    simp [Fin.consEquiv]
  unfold pr
  rw [key]; push_cast; rw [pow_succ]; field_simp

/-- An event that depends on the first n letters only. -/
lemma pr_take (n : ℕ) (E : List Bool → Prop) : pr (n+1) (fun s => E (s.take n)) = pr n E := by
  induction n generalizing E with
  | zero => classical rw [pr_succ,pr_zero,pr_zero,pr_zero]; split_ifs <;> simp_all
  | succ n ih =>
    rw [pr_succ (n+1),pr_succ n E]
    simp only [List.take_succ_cons]
    rw [ih fun s => E (false :: s),ih fun s => E (true :: s)]

lemma pr_nonneg (n : ℕ) (E : List Bool → Prop) : 0 ≤ pr n E := by unfold pr; positivity

lemma pr_mono (n : ℕ) {E F : List Bool → Prop} (h : ∀ s, s.length = n → E s → F s) :
    pr n E ≤ pr n F := by
  classical
  unfold pr
  gcongr with s
  exact h _ (by simp)

lemma pr_congr (n : ℕ) {E F : List Bool → Prop} (h : ∀ s, s.length = n → (E s ↔ F s)) :
    pr n E = pr n F :=
  le_antisymm (pr_mono n fun s hs => (h s hs).1) (pr_mono n fun s hs => (h s hs).2)

lemma pr_le_one (n : ℕ) (E : List Bool → Prop) : pr n E ≤ 1 := by
  induction n generalizing E with
  | zero => classical rw [pr_zero]; split_ifs <;> norm_num
  | succ n ih => rw [pr_succ]; linarith [ih fun s => E (false :: s),ih fun s => E (true :: s)]

variable {σ : Type*} (st : Bool → σ → σ) (l : σ → ℕ)

/-- The state after the letters s. -/
def run (u : σ) (s : List Bool) : σ := s.foldl (fun x c => st c x) u

@[simp] lemma run_nil (u : σ) : run st u [] = u := rfl
@[simp] lemma run_cons (u : σ) (c : Bool) (s : List Bool) :
    run st u (c :: s) = run st (st c u) s := rfl
lemma run_append (u : σ) (s t : List Bool) : run st u (s++t) = run st (run st u s) t := by
  simp [run]

/-- The number of low levels among N levels from the state u. -/
def low (a N : ℕ) (u : σ) (s : List Bool) : ℕ :=
  ((range N).filter fun i => ¬2^(a+1) ∣ l (run st u (s.take i))).card

lemma low_le (a N : ℕ) (u : σ) (s : List Bool) : low st l a N u s ≤ N :=
  (card_filter_le _ _).trans (card_range N).le

lemma low_succ (a N : ℕ) (u : σ) (c : Bool) (s : List Bool) :
    low st l a (N+1) u (c :: s) = (if 2^(a+1) ∣ l u then 0 else 1)+low st l a N (st c u) s := by
  unfold low
  rw [card_filter,card_filter,sum_range_succ',add_comm]
  congr 1
  simp only [List.take_zero,run_nil]
  split_ifs <;> simp_all

/-- N levels from the state u have even length, and at least j of them are low. -/
def Ev (a N j : ℕ) (u : σ) (s : List Bool) : Prop :=
  (∀ i < N, 2 ∣ l (run st u (s.take i))) ∧ j ≤ low st l a N u s

lemma Ev_succ (a N j : ℕ) (u : σ) (c : Bool) (s : List Bool) :
    Ev st l a (N+1) j u (c :: s) ↔
      2 ∣ l u ∧ Ev st l a N (j-if 2^(a+1) ∣ l u then 0 else 1) (st c u) s := by
  unfold Ev
  rw [low_succ,Nat.forall_lt_succ_left]
  simp only [List.take_zero,run_nil,List.take_succ_cons,run_cons,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

/-- The probability of `Ev`. -/
noncomputable def Q (a N j : ℕ) (u : σ) : ℝ := pr N (Ev st l a N j u)

lemma Q_nonneg (a N j : ℕ) (u : σ) : 0 ≤ Q st l a N j u := pr_nonneg _ _
lemma Q_le_one (a N j : ℕ) (u : σ) : Q st l a N j u ≤ 1 := pr_le_one _ _

lemma pr_false (n : ℕ) {E : List Bool → Prop} (h : ∀ s, ¬E s) : pr n E = 0 := by
  classical
  unfold pr; simp [h]

lemma Q_big {a N j : ℕ} (h : N < j) (u : σ) : Q st l a N j u = 0 :=
  pr_false _ fun s hs => by have := low_le st l a N u s; have := hs.2; omega

lemma Q_odd {a N j : ℕ} {u : σ} (h : ¬2 ∣ l u) : Q st l a (N+1) j u = 0 :=
  pr_false _ fun s hs => h (by simpa using hs.1 0 N.succ_pos)

lemma Q_succ {a N j : ℕ} {u : σ} (h : 2 ∣ l u) : Q st l a (N+1) j u =
    (Q st l a N (j-if 2^(a+1) ∣ l u then 0 else 1) (st false u)+
      Q st l a N (j-if 2^(a+1) ∣ l u then 0 else 1) (st true u))/2 := by
  unfold Q; rw [pr_succ]; simp only [Ev_succ,h,true_and]

/-- The rule (7.2): among the four choices of two letters, at least two (one in each pair) make a
length odd or lower the exponent. For words t = false, for formal towers t = true. -/
def Drop : Prop := ∀ u, 2 ∣ l u → ∃ t : Bool, ∀ c c' i, ¬2^(i+2) ∣ l u →
  (¬2 ∣ l (st c u) ∨ ¬2^(i+1) ∣ l (st c' (st c u))) ∨
  (¬2 ∣ l (st (!c) u) ∨ ¬2^(i+1) ∣ l (st (c' ^^ t) (st (!c) u)))

variable {st l}

/-- One trial. -/
lemma trial (H : Drop st l) (a : ℕ) {M : ℝ} (hM : 0 ≤ M) (i : ℕ) :
    ∀ N j u, 2*i < j → ¬2^(i+1) ∣ l u →
      (∀ N' < N, ∀ j' u', j-2*i ≤ j' → Q st l a N' j' u' ≤ M) →
      Q st l a N j u ≤ (1-(1/2)^i)*M := by
  induction i with
  | zero =>
    intro N j u hj hu _
    cases N with
    | zero => rw [Q_big st l (by omega)]; simp
    | succ N => rw [Q_odd st l (by simpa using hu)]; simp
  | succ i ih =>
    intro N j u hj hu hN
    have r0 : (0:ℝ) ≤ 1-(1/2)^i := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
    have r1 : (0:ℝ) ≤ 1-(1/2)^(i+1) := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
    match N, hN with
    | 0, _ => rw [Q_big st l (by omega)]; positivity
    | 1, _ => rw [Q_big st l (by omega)]; positivity
    | N+2, hN =>
      by_cases e : 2 ∣ l u
      swap
      · rw [Q_odd st l e]; positivity
      obtain ⟨t,ht⟩ := H u e
      have all : ∀ c c', ∃ q, 2*i < q ∧ j-2*(i+1) ≤ q-2*i ∧ (2 ∣ l (st c u) →
          ∀ j', j' = (j-if 2^(a+1) ∣ l u then 0 else 1)-(if 2^(a+1) ∣ l (st c u) then 0 else 1) →
          Q st l a N j' (st c' (st c u)) = Q st l a N q (st c' (st c u))) := fun c c' =>
        ⟨(j-if 2^(a+1) ∣ l u then 0 else 1)-(if 2^(a+1) ∣ l (st c u) then 0 else 1),
          by split_ifs <;> omega,by split_ifs <;> omega,fun _ j' h => by rw [h]⟩
      -- the contribution of the two letters c, c'
      let z : Bool → Bool → ℝ := fun c c' => if 2 ∣ l (st c u) then
        Q st l a N ((j-if 2^(a+1) ∣ l u then 0 else 1)-(if 2^(a+1) ∣ l (st c u) then 0 else 1))
          (st c' (st c u)) else 0
      have zM : ∀ c c', z c c' ≤ M := fun c c' => by
        simp only [z]
        split_ifs <;> first | exact hM | exact hN N (by omega) _ _ (by omega)
      have zg : ∀ c c', (¬2 ∣ l (st c u) ∨ ¬2^(i+1) ∣ l (st c' (st c u))) →
          z c c' ≤ (1-(1/2)^i)*M := fun c c' h => by
        by_cases p : 2 ∣ l (st c u)
        · obtain ⟨q,q1,q2,q3⟩ := all c c'
          have : z c c' = Q st l a N q (st c' (st c u)) := by
            simp only [z,ite_eq_left p]; exact q3 p _ rfl
          rw [this]
          exact ih N q _ q1 (h.resolve_left (not_not_intro p))
            fun N' h' j' u' hj' => hN N' (by omega) j' u' (by omega)
        · simp only [z,ite_eq_right p]; positivity
      have pair : ∀ c c', z c c'+z (!c) (c' ^^ t) ≤ (1-(1/2)^i)*M+M := fun c c' => by
        rcases ht c c' i hu with h | h
        · exact add_le_add (zg _ _ h) (zM _ _)
        · rw [add_comm]; exact add_le_add (zg _ _ h) (zM _ _)
      have half : ∀ c, Q st l a (N+1) (j-if 2^(a+1) ∣ l u then 0 else 1) (st c u) =
          (z c false+z c true)/2 := fun c => by
        by_cases p : 2 ∣ l (st c u)
        · rw [Q_succ st l p]; simp only [z,ite_eq_left p]
        · rw [Q_odd st l p]; simp only [z,ite_eq_right p]; norm_num
      rw [Q_succ st l e,half,half,pow_succ]
      have p1 := pair false false
      have p2 := pair false true
      cases t <;> simp only [Bool.not_false,Bool.xor_false,Bool.xor_true,Bool.not_true] at p1 p2 <;>
        nlinarith

/-- The counting argument of Theorem 3. -/
theorem trials (H : Drop st l) {a : ℕ} (ha : 1 ≤ a) (N : ℕ) :
    ∀ j u, Q st l a N j u ≤ (1-(1/2)^a)^((j-1)/(2*a)) := by
  have r0 : (0:ℝ) ≤ 1-(1/2)^a := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have r1 : (1:ℝ)-(1/2)^a ≤ 1 := sub_le_self _ (by positivity)
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro j u
    by_cases hj : j ≤ 2*a
    · rw [Nat.div_eq_of_lt (by omega),pow_zero]; exact Q_le_one st l _ _ _ _
    by_cases hu : 2^(a+1) ∣ l u
    · cases N with
      | zero => rw [Q_big st l (by omega)]; positivity
      | succ N =>
        rw [Q_succ st l ((dvd_pow_self 2 a.succ_ne_zero).trans hu)]
        simp only [ite_eq_left hu,Nat.sub_zero]
        linarith [ih N (by omega) j (st false u),ih N (by omega) j (st true u)]
    · have e : (j-1)/(2*a) = (j-2*a-1)/(2*a)+1 := by
        rw [show j-1 = j-2*a-1+2*a by omega,Nat.add_div_right _ (by omega)]
      rw [e,pow_succ,mul_comm]
      refine trial H a (by positivity) a N j u (by omega) hu fun N' h j' u' hj' => ?_
      exact (ih N' h j' u').trans (pow_le_pow_of_le_one r0 r1 (Nat.div_le_div_right (by omega)))

/-- The form with a real number of low levels. -/
theorem trials_real (H : Drop st l) {a : ℕ} (ha : 1 ≤ a) (N j : ℕ) (u : σ) {x : ℝ}
    (hx : x-1 ≤ j) : Q st l a N j u ≤ (1-(1/2)^a : ℝ)^(x/(2*a)-2) := by
  have r0 : (0:ℝ) < 1-(1/2)^a := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have r1 : (1:ℝ)-(1/2)^a ≤ 1 := sub_le_self _ (by positivity)
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  refine (trials H ha N j u).trans ?_
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge r0 r1 ?_
  have h : j ≤ 2*a*((j-1)/(2*a))+2*a := by
    have := Nat.div_add_mod (j-1) (2*a)
    have := Nat.mod_lt (j-1) (by omega : 0 < 2*a)
    omega
  have h' : (j:ℝ) ≤ 2*a*((j-1)/(2*a) : ℕ)+2*a := by exact_mod_cast h
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  nlinarith

end Kol.Sr
