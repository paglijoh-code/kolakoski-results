import BreakMove

/-! Exact-ages. Complete enumeration of binary words without three consecutive equals. -/
namespace Kol.Bridge
open Kol.Seeds Kol.Dek

def clean : Word → Bool
  | a::b::c::v => !(a == b && b == c) && clean (b::c::v)
  | _ => true

def words : ℕ → List Word
  | 0 => [[]]
  | n+1 => [] :: ((words n).flatMap fun v => [false::v,true::v]).filter clean

lemma tail_clean {a : Bool} {v : Word} (h : clean (a::v)) : clean v := by
  match v with
  | [] => rfl
  | [_] => rfl
  | _::_::_ => rw [clean] at h; exact (Bool.and_eq_true_iff.mp h).2

theorem enumerate (n : ℕ) (v : Word) : v ∈ words n ↔ v.length ≤ n ∧ clean v := by
  induction n generalizing v with
  | zero => cases v <;> simp [words,clean]
  | succ n ih =>
    cases v with
    | nil => simp [words,clean]
    | cons a v =>
      rw [words,List.mem_cons,List.mem_filter,List.mem_flatMap]
      constructor
      · rintro (h|⟨⟨w,t,p⟩,g⟩)
        · contradiction
        simp only [List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq] at p
        rcases p with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨Nat.succ_le_succ ((ih _).mp t).1,g⟩
      · rintro ⟨l,g⟩
        exact Or.inr ⟨⟨v,(ih _).mpr ⟨Nat.le_of_succ_le_succ l,tail_clean g⟩,
          by cases a <;> simp⟩,g⟩

lemma actual_clean (a b : ℕ) : clean (seg a b) := by
  induction m : b-a generalizing a with
  | zero => simp [seg,List.drop_eq_nil_of_le (by rw [length_pre]; omega : (pre b).length ≤ a),clean]
  | succ m ih =>
    rw [seg_cons (by omega)]
    have t := ih (a+1) (by omega)
    by_cases h : a+3 ≤ b
    · rw [seg_cons (by omega),seg_cons (by omega)] at t ⊢
      rw [clean,Bool.and_eq_true_iff]
      refine ⟨?_,t⟩
      have z := FC.no3 a
      simp only [Bool.not_eq_true',Bool.and_eq_false_imp,beq_iff_eq]
      grind
    · have l := length_seg (a+1) b
      generalize seg (a+1) b = v at *
      match v with
      | [] => rfl
      | [_] => rfl
      | _::_::_ => simp at l; omega

def walk (n : ℕ) : Word → Word → Word
  | [],x => x
  | c::v,x => walk n v (cr n c x)

lemma on_seg (n a b : ℕ) (l : a ≤ b) : walk n (seg a b) (phs n a) = phs n b := by
  induction m : b-a generalizing a with
  | zero => rw [show a = b by omega,seg_self]; rfl
  | succ m ih =>
    rw [seg_cons (by omega),walk,cr_phs]
    exact ih _ (by omega) (by omega)

def branches (n i : ℕ) (t : List (ℕ × Word)) : ℕ → Word → Word → Bool
  | 0,w,d => t.all fun p => d != p.2 || (decide (i ≤ p.1) && w == seg i p.1)
  | j+1,w,d =>
    (t.all fun p => d != p.2 || (decide (i ≤ p.1) && w == seg i p.1)) &&
    [false,true].all fun c =>
      let v := w ++ [c]
      !clean v || branches n i t j v (cr n c d)

lemma head_clean (v w : Word) (h : clean (v++w)) : clean v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have t := ih (tail_clean h)
    match v with
    | [] => rfl
    | [_] => rfl
    | b::c::u =>
      rw [clean,Bool.and_eq_true_iff]
      exact ⟨(Bool.and_eq_true_iff.mp (show !(a == b && b == c) && clean (b::c::(u++w)) from h)).1,t⟩

lemma visit {n i j r : ℕ} {t : List (ℕ × Word)} {v d x : Word}
    (h : branches n i t r v d) (tj : (j,x) ∈ t)
    (w : Word) (l : w.length ≤ r) (g : clean (v++w)) (e : walk n w d = x) :
    i ≤ j ∧ v++w = seg i j := by
  induction r generalizing v d w with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (by omega : w.length = 0)
    rw [branches] at h
    change d = x at e
    simpa [e] using List.all_eq_true.mp h _ tj
  | succ r ih =>
    rw [branches,Bool.and_eq_true_iff] at h
    cases w with
    | nil =>
      change d = x at e
      simpa [e] using List.all_eq_true.mp h.1 _ tj
    | cons c w =>
      have p := List.all_eq_true.mp h.2 c (by cases c <;> simp)
      have u : clean ((v++[c])++w) := by simpa using g
      have b := head_clean _ _ u
      simp only [b,Bool.not_true,Bool.false_or] at p
      simpa using ih p w (Nat.le_of_succ_le_succ l) u e

def bits (n j : ℕ) := walk n (seg 0 j) (phs n 0)

lemma bits_eq (n j : ℕ) : bits n j = phs n j := on_seg _ _ _ (Nat.zero_le _)

def test (n radius : ℕ) (i : ℕ) (targets : List ℕ) : Bool :=
  branches n i (targets.map fun j => (j,bits n j)) radius [] (bits n i)

theorem sound {n radius i j : ℕ} {targets : List ℕ} (h : test n radius i targets)
    (t : j ∈ targets) (w : Word) (l : w.length ≤ radius) (g : clean w) :
    walk n w (phs n i) = phs n j ↔ i ≤ j ∧ w = seg i j := by
  constructor
  · intro e
    unfold test at h
    simp only [bits_eq] at h
    exact visit h (j := j) (x := phs n j) (List.mem_map.mpr ⟨j,t,rfl⟩) w l g e
  · rintro ⟨o,rfl⟩
    exact on_seg n i j o

#print axioms sound
end Kol.Bridge
