import SeedCheck

namespace Kol.Seeds

/-- A hit at the current cut or down one of the three branches, within the budget. -/
def Hit (n : ℕ) (both : Bool) : ℕ → ℕ → Prop
  | 0, x => phs n x ∈ targets n both
  | j+1, x => Hit n both j x ∨ Hit n both j (P x) ∨
      Hit n both j (P x - 1) ∨ Hit n both j (P x + 1)

theorem avoidance (n : ℕ) (both : Bool) (j x : ℕ) (hx : 2 ≤ x)
    (h : ¬Hit n both j x) : phs (n+j) x ∈ pool n both j := by
  induction j generalizing x with
  | zero =>
    have hw := covers (phs n x)
    rw [length_phs] at hw
    simp [Hit] at h
    simp [pool, start, hw, h]
  | succ j ih =>
    rw [Hit, not_or, not_or, not_or] at h
    have hp := P_mono hx
    rw [P_two] at hp
    have hl : 2 ≤ P x - 1 := by omega
    have app : phs (n+j+1) x = phs (n+j) x ++ [(P^[n+j] x).bodd] := by
      simp [phs, List.range_succ]
    rw [← Nat.add_assoc, app, pool]
    apply survives _ _ _ _ (ih x hx h.1)
    rw [← app, actual x _ (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl|rfl|rfl)
    · exact ih _ (by omega) h.2.1
    · exact ih _ hl h.2.2.1
    · exact ih _ (by omega) h.2.2.2

lemma exhausted (n : ℕ) (both : Bool) (j : ℕ) (h : (counts n both j).2 = true) :
    (pool n both j).isEmpty = true := by
  suffices ∀ i d, (counts.go (n+i) d (pool n both i)).2 =
      (pool n both (i+d)).isEmpty by
    simpa [counts, pool] using (this 0 j).symm.trans h
  intro i d
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [counts.go]
    have t := ih (i+1)
    rw [show i+1+d = i+(d+1) by omega, ← Nat.add_assoc n i 1, pool] at t
    exact t

theorem forward_hit (x : ℕ) (hx : 2 ≤ x) : Hit 9 false 14 x :=
  Classical.byContradiction fun h => Std.HashSet.not_mem_of_isEmpty (exhausted 9 false 14
    (congrArg Prod.snd forward)) (avoidance _ _ _ _ hx h)

theorem reflected_hit (x : ℕ) (hx : 2 ≤ x) : Hit 8 true 9 x :=
  Classical.byContradiction fun h => Std.HashSet.not_mem_of_isEmpty (exhausted 8 true 9
    (congrArg Prod.snd reflected)) (avoidance _ _ _ _ hx h)
#print axioms forward_hit
#print axioms reflected_hit

/-- Independent choices may be made again at each child. -/
def Relax (n : ℕ) : ℕ → Word → Prop
  | 0, w => w ∈ start n true
  | j+1, w => w ∈ start n true ∧ ∃ b : Bool,
      ∀ v ∈ children n (w ++ [b]), Relax n j v

theorem relaxed_forever (n : ℕ) (hn : n = 7 ∨ n = 8) (j : ℕ)
    (w : Word) (hw : w.length = n) (ht : w ∉ targets n true) : Relax n j w := by
  have base : w ∈ start n true := by
    have hm := covers w
    rw [hw] at hm
    simp [start, hm, ht]
  have ok : (relaxed n).2 = true := by
    rcases hn with rfl|rfl
    · exact congrArg Prod.snd independent.1
    · exact congrArg Prod.snd independent.2
  clear hw ht
  induction j generalizing w with
  | zero => exact base
  | succ j ih =>
    simp only [relaxed, List.all_eq_true, Std.HashSet.mem_toList, List.any_eq_true] at ok
    obtain ⟨v,hv,h⟩ := ok w base
    have t : ∃ b : Bool, v = w ++ [b] := by
      simp only [extend,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with h'|h'
      · exact ⟨false,h'⟩
      · exact ⟨true,h'⟩
    obtain ⟨b,rfl⟩ := t
    rw [Relax]
    exact ⟨base,b,fun u hu => ih u (by simpa using h u hu)⟩

#print axioms relaxed_forever
end Kol.Seeds
