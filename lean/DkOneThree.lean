import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! dekking-law, Proposition 4.2: over the alphabet {1,3} the invariant law of Sing is its own fork walk.
A letter is a Bool, true for 3 and false for 1. The law enters through its defining recursion (`Sing`). -/
namespace Kol.Dk.OneThree

/-- The word with first letter c and run lengths rs. -/
def X (c : Bool) : List ℕ → List Bool
  | [] => []
  | n :: rs => List.replicate n c ++ X (!c) rs

/-- What an end run contributes to the derived word: 1 is deleted, 2 and 3 become 3. -/
def en (a : ℕ) : List Bool := if a = 1 then [] else [true]
/-- The derived word w* of a word with end runs a, b and interior runs m. -/
def star (a : ℕ) (m : List ℕ) (b : ℕ) : List Bool := en a ++ m.map (fun n => decide (n = 3)) ++ en b

/-- The masses of the words under a shift-invariant law over {1,3} with the recursion of [S, Theorem 3.1]. -/
structure Sing (q : List Bool → ℝ) : Prop where
  nil : q [] = 1
  right w : q w = q (w ++ [true])+q (w ++ [false])
  run c n : 1 ≤ n → n ≤ 3 → q (List.replicate n c) = (1/2)^n
  long c rs : (∃ n ∈ rs, 3 < n) → q (X c rs) = 0
  two c a m b : 2 ∈ m → q (X c (a :: m ++ [b])) = 0
  step c a m b : 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → (∀ n ∈ m, n = 1 ∨ n = 3) →
    q (X c (a :: m ++ [b])) = 1/4*q (star a m b)

lemma exists_runs : ∀ w : List Bool, w ≠ [] → ∃ c rs, w = X c rs ∧ rs ≠ [] ∧ ∀ n ∈ rs, 1 ≤ n
  | [],h => (h rfl).elim
  | [c],_ => ⟨c,[1],rfl,by simp,by simp⟩
  | c :: d :: w,_ => by
    obtain ⟨e,rs,h,h0,h1⟩ := exists_runs (d :: w) (by simp)
    obtain ⟨n,rs,rfl⟩ := List.exists_cons_of_ne_nil h0
    by_cases k : e = c
    · subst k
      refine ⟨e,(n+1) :: rs,by rw [h]; rfl,by simp,fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h1 x (List.mem_cons_of_mem _ hx)
    · have k : e = !c := by cases e <;> cases c <;> simp_all
      subst k
      refine ⟨c,1 :: n :: rs,by rw [h]; rfl,by simp,fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact h1 x hx

lemma length_X (c : Bool) (rs : List ℕ) : (X c rs).length = rs.sum := by
  induction rs generalizing c with
  | nil => rfl
  | cons n rs ih => rw [X,List.length_append,List.length_replicate,ih,List.sum_cons]

variable {q : List Bool → ℝ}

/-- Every mass is 0 or a power of 1/2. -/
theorem dyadic (h : Sing q) (w : List Bool) : q w = 0 ∨ ∃ i : ℕ, q w = (1/2)^i := by
  induction hN : w.length using Nat.strong_induction_on generalizing w with
  | _ N ih =>
    rcases eq_or_ne w [] with rfl | hw
    · exact .inr ⟨0,by rw [h.nil,pow_zero]⟩
    obtain ⟨c,rs,rfl,h0,h1⟩ := exists_runs w hw
    by_cases k : ∃ n ∈ rs, 3 < n
    · exact .inl (h.long c rs k)
    push Not at k
    obtain ⟨a,rs,rfl⟩ := List.exists_cons_of_ne_nil h0
    have a1 := h1 a (by simp)
    have a3 := k a (by simp)
    rcases List.eq_nil_or_concat' rs with rfl | ⟨m,b,rfl⟩
    · refine .inr ⟨a,?_⟩
      have := h.run c a a1 a3
      rwa [X,X,List.append_nil]
    have b1 := h1 b (by simp)
    have b3 := k b (by simp)
    rw [← List.cons_append]
    by_cases t : 2 ∈ m
    · exact .inl (h.two c a m b t)
    have M : ∀ n ∈ m, n = 1 ∨ n = 3 := fun n hn => by
      have := h1 n (by simp [hn])
      have := k n (by simp [hn])
      have : n ≠ 2 := fun e => t (e ▸ hn)
      omega
    have s : m.length ≤ m.sum := by
      have : m.length • 1 ≤ m.sum := List.length_nsmul_le_sum m 1 fun n hn => h1 n (by simp [hn])
      simpa using this
    have e1 : (en b).length ≤ 1 := by unfold en; split_ifs <;> simp
    have e2 : (en a).length < a := by unfold en; split_ifs <;> simp <;> omega
    rw [length_X] at hN
    simp only [List.sum_cons,List.sum_append,List.sum_nil] at hN
    have l : (star a m b).length < N := by
      unfold star; simp only [List.length_append,List.length_map]; omega
    rw [h.step c a m b a1 a3 b1 b3 M]
    rcases ih _ l (star a m b) rfl with z | ⟨i,z⟩
    · exact .inl (by rw [z,mul_zero])
    · exact .inr ⟨i+2,by rw [z,pow_add]; ring⟩

/-- 2^-i + 2^-j = 2^-k forces i = j. -/
lemma pow_eq {i j k : ℕ} (h : (1/2:ℝ)^i+(1/2)^j = (1/2)^k) : i = j := by
  have m (a b : ℕ) (h : a < b) : (1/2:ℝ)^b ≤ 1/2*(1/2)^a := by
    rw [← pow_succ']; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have p (a : ℕ) : 0 < (1/2:ℝ)^a := by positivity
  have key (i j : ℕ) (h : (1/2:ℝ)^i+(1/2)^j = (1/2)^k) (hij : i < j) : False := by
    rcases lt_or_ge k i with a | a
    · have := m k i a; have := m i j hij; linarith [p i,p k,p j]
    · have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) a
      linarith [p j]
  rcases lt_trichotomy i j with a | a | a
  · exact (key i j h a).elim
  · exact a
  · exact (key j i (by linarith) a).elim

/-- **Proposition 4.2**, first half: every fork is fair. -/
theorem fair (h : Sing q) (w : List Bool) (h1 : q (w ++ [true]) ≠ 0) (h2 : q (w ++ [false]) ≠ 0) :
    q (w ++ [true]) = q (w ++ [false]) := by
  obtain ⟨i,hi⟩ := (dyadic h _).resolve_left h1
  obtain ⟨j,hj⟩ := (dyadic h _).resolve_left h2
  have r := h.right w
  rcases dyadic h w with z | ⟨k,hk⟩
  · rw [z,hi,hj] at r
    have : 0 < (1/2:ℝ)^i+(1/2)^j := by positivity
    linarith
  · rw [hk,hi,hj] at r; rw [hi,hj,pow_eq r.symm]

/-- The fork walk of a law, on reversed words: a fair coin at every fork, the only way on elsewhere. -/
noncomputable def walk (q : List Bool → ℝ) : List Bool → ℝ
  | [] => 1
  | c :: v => open Classical in
    walk q v*(if q (v.reverse ++ [c]) = 0 then 0 else if q (v.reverse ++ [!c]) = 0 then 1 else 1/2)

/-- **Proposition 4.2**, first half: the law is its fork walk. -/
theorem walk_eq (h : Sing q) : ∀ v : List Bool, walk q v = q v.reverse
  | [] => h.nil.symm
  | c :: v => by
    rw [walk,walk_eq h v,List.reverse_cons]
    have r : q v.reverse = q (v.reverse ++ [c])+q (v.reverse ++ [!c]) := by
      have := h.right v.reverse
      cases c
      · rw [this]; exact add_comm _ _
      · exact this
    split_ifs with a b
    · rw [a,mul_zero]
    · rw [r,b]; ring
    · have : q (v.reverse ++ [c]) = q (v.reverse ++ [!c]) := by
        cases c
        · exact (fair h _ b a).symm
        · exact fair h _ a b
      rw [r,← this]; ring

/-- **Proposition 4.2**, second half: the letter after the first one changes with probability 2/(r+s),
and this is 1/2 only over {1,3}. -/
theorem only_one_three {r s : ℕ} (hr : 1 ≤ r) (h : r < s) : (2:ℝ)/(r+s) = 1/2 ↔ r = 1 ∧ s = 3 := by
  have p : (0:ℝ) < r+s := by exact_mod_cast (show 0 < r+s by omega)
  rw [div_eq_div_iff p.ne' (by norm_num)]
  constructor
  · intro e
    have e : r+s = 4 := by have : (r:ℝ)+s = 4 := by linarith
                           exact_mod_cast this
    omega
  · rintro ⟨rfl,rfl⟩; norm_num

end Kol.Dk.OneThree
#print axioms Kol.Dk.OneThree.walk_eq
#print axioms Kol.Dk.OneThree.fair
#print axioms Kol.Dk.OneThree.only_one_three
