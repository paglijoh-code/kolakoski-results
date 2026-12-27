import TailDistance

/-! Count all occurrences, including overlaps and the n+1 cuts for the empty word. -/
namespace Kol.TailTwo
abbrev Letters := List Bool

def cnt (w : Letters) : Letters → ℕ
  | [] => if w = [] then 1 else 0
  | a::v => cnt w v + if w <+: a::v then 1 else 0

variable {w v : Letters}

lemma take_pref (h : w <+: v) : v.take w.length = w := by
  obtain ⟨z,rfl⟩ := h
  exact List.take_left

lemma pref_back {t : Letters} (h : w <+: v ++ t) (l : w.length ≤ v.length) :
    w <+: v := by
  have e := take_pref h
  rw [List.take_append_of_le_length l] at e
  exact e ▸ List.take_prefix w.length v

lemma pref_last {x : Bool} (h : w <+: v ++ [x]) (no : ¬ w <+: v) : w = v ++ [x] := by
  have t := h.length_le
  have p : v.length < w.length := lt_of_not_ge (fun l => no (pref_back h l))
  simp at t
  have e := take_pref h
  rw [List.take_of_length_le (by simp; omega)] at e
  exact e.symm

lemma snoc_count (w v : Letters) (x : Bool) :
    cnt w (v ++ [x]) = cnt w v + if w <:+ v ++ [x] then 1 else 0 := by
  induction v with
  | nil =>
    simp only [List.nil_append,cnt]
    have q : w <+: [x] ↔ w <:+ [x] := by
      cases w with
      | nil => simp
      | cons a v =>
        have e : a::v <+: [x] ↔ a::v = [x] := ⟨fun h =>
          pref_last (v := []) h (by simp),by intro z; rw [z]⟩
        rw [e]
        constructor
        · intro z; rw [z]
        · rintro ⟨p,h⟩
          have l := congrArg List.length h
          simp at l
          obtain rfl : p = [] := List.eq_nil_of_length_eq_zero (by omega)
          exact h
    simp only [q]
  | cons a v ih =>
    rw [List.cons_append,cnt,ih,cnt]
    by_cases eq : w = a::(v++[x])
    · subst w
      have p : ¬ a::(v++[x]) <+: a::v := by intro h; simpa using h.length_le
      have q : ¬ a::(v++[x]) <:+ v++[x] := by intro h; simpa using h.length_le
      simp [p,q]
    have b : w <+: a::(v++[x]) ↔ w <+: a::v :=
      ⟨fun h => by
        by_contra no
        exact eq (pref_last (v := a::v) h no),
       fun h => h.trans (List.prefix_append (a::v) [x])⟩
    have s : w <:+ a::(v++[x]) ↔ w <:+ v++[x] := by
      constructor
      · rintro ⟨p,h⟩
        cases p with
        | nil => exact (eq h).elim
        | cons b p => exact ⟨p,(List.cons.inj h).2⟩
      · rintro ⟨p,h⟩; exact ⟨a::p,congrArg (List.cons a) h⟩
    simp only [b,s]; omega

theorem flip_count (w v : Letters) : cnt w.reverse v = cnt w v.reverse := by
  induction v with
  | nil => simp [cnt]
  | cons a v ih =>
    rw [cnt,List.reverse_cons,snoc_count,ih]
    have e := List.reverse_prefix (l₁ := w) (l₂ := (a::v).reverse)
    rw [List.reverse_reverse] at e
    simp only [List.reverse_cons] at e
    simp only [e]

theorem join (w a b : Letters) :
    cnt w a + cnt w b ≤ cnt w (a++b) + 1 ∧
    cnt w (a++b) ≤ cnt w a + cnt w b + min w.length a.length := by
  induction a with
  | nil => simp [cnt]; split <;> omega
  | cons x a ih =>
    rw [List.cons_append,cnt,cnt,List.length_cons]
    by_cases h : w <+: x::a
    · have t : w <+: x::(a++b) := h.trans (List.prefix_append (x::a) b)
      rw [ite_eq_left h,ite_eq_left t]; omega
    rw [ite_eq_right h]
    split
    · next t =>
      have lt : (x::a).length < w.length := lt_of_not_ge (fun l =>
        h (pref_back (v := x::a) t l))
      simp only [List.length_cons] at lt
      omega
    · omega

lemma extend_count (w a b : Letters) :
    cnt w b ≤ cnt w (a++b) ∧ cnt w (a++b) ≤ cnt w b + a.length := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.cons_append,cnt,List.length_cons]
    split <;> omega

lemma monotone_count (w : Letters) {a b : ℕ} (h : a ≤ b) :
    cnt w (pre a) ≤ cnt w (pre b) ∧ cnt w (pre b) ≤ cnt w (pre a) + (b-a) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih => rw [pre_succ,snoc_count]; split <;> omega

#print axioms flip_count
#print axioms join
end Kol.TailTwo
