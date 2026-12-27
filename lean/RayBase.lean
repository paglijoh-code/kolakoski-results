import WidthLimit

/-! Prefix neighbourhoods and a finite set of isometries. -/
namespace Kol.Rays
open Kol.Strips Kol.Seeds Kol.Dek Filter
abbrev Ray := ℕ → Word
variable {x y z : Ray} {C F K : Set Ray} {m n h b : ℕ}

def Near (n : ℕ) (x y : Ray) := ∀ i ≤ n, x i = y i
def Realized (x : Ray) := ∀ n, ∃ i, Near n (mark i) x

lemma Near.refl (n : ℕ) (x : Ray) : Near n x x := fun _ _ => rfl
lemma Near.symm (p : Near n x y) : Near n y x := fun _ l => (p _ l).symm
lemma Near.trans (p : Near n x y) (q : Near n y z) : Near n x z :=
  fun _ l => (p _ l).trans (q _ l)
lemma Near.down (p : Near n x y) (l : m ≤ n) : Near m x y := fun _ h => p _ (h.trans l)

lemma separate (ne : x ≠ y) : ∃ n, ¬ Near n x y := by
  by_contra! p
  exact ne (funext fun i => p i i le_rfl)

lemma threshold {α : Type} {S : Set α} (finite : S.Finite) (p : α → ℕ → Prop)
    (t : ∀ a ∈ S, ∃ N, ∀ n ≥ N, p a n) :
    ∃ N, ∀ n ≥ N, ∀ a ∈ S, p a n := by
  classical
  choose! b h using t
  exact ⟨finite.toFinset.sup b,fun n hn a ha =>
    h a ha n ((Finset.le_sup (finite.mem_toFinset.mpr ha)).trans hn)⟩

lemma isolated (fin : K.Finite) (p : x ∉ K) :
    ∃ N, ∀ n ≥ N, ∀ y ∈ K, ¬ Near n x y := by
  apply threshold fin
  intro y hy
  obtain ⟨i,h⟩ := separate (show x ≠ y from fun e => p (e.symm ▸ hy))
  exact ⟨i,fun _ l t => h (t.down l)⟩

abbrev Dir := Bool × Bool
def move (d : Dir) (x : Ray) : Ray := fun n => act d.1 n d.2 (x n)
lemma backUndo (n : ℕ) (c : Bool) (w : Word) : cr n c (back n c w) = w := by
  induction n generalizing c w with
  | zero => rfl
  | succ n ih => cases w <;> cases c <;> simp [back,ih]

lemma inverse (d : Dir) (x : Ray) : move (!d.1,d.2) (move d x) = x := by
  funext n
  rcases d with ⟨r,c⟩
  cases r <;> simp [move,act,backUndo,undo]

lemma Near.moveEq (p : Near n x y) (d : Dir) : Near n (move d x) (move d y) :=
  fun i h => congrArg _ (p i h)

lemma forward (i : ℕ) : move (false,Kol.k i) (mark i) = mark (i+1) := by
  funext n
  exact cr_phs n i

lemma backward (i : ℕ) : move (true,Kol.k i) (mark (i+1)) = mark i := by
  rw [← forward i]
  exact inverse (false,Kol.k i) _

lemma markNear {i j : ℕ} (h : phs n i = phs n j) : Near n (mark i) (mark j) :=
  fun _ l => Ages.truncBits l h

lemma select (U : Ultrafilter ℕ) (p : ℕ → Ray) (good : ∀ i, Realized (p i)) :
    ∃ z : Ray, ∀ n, ∀ᶠ i in U, Near n (p i) z := by
  have fixed (n : ℕ) : ∃ w : Label n, ∀ᶠ i in U, p i n = w.val := by
    apply Ultrafilter.eventually_exists_iff.mp
    apply Eventually.of_forall
    intro i
    obtain ⟨x,t⟩ := good i n
    exact ⟨label n x,(t n le_rfl).symm⟩
  choose f h using fixed
  refine ⟨fun n => (f n).val,?_⟩
  intro n
  induction n with
  | zero =>
    filter_upwards [h 0] with i hi j hj
    exact (show j = 0 by omega) ▸ hi
  | succ n ih =>
    filter_upwards [ih,h (n+1)] with i l r j hj
    by_cases b : j = n+1
    · subst j; exact r
    exact l j (by omega)

#print axioms select
end Kol.Rays
