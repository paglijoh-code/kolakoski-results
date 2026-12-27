import ColMargin
namespace Kol.Columns

/-- Visit both endpoints. In particular the empty walk crosses no letter. -/
def walk (t : Word) (d : ℕ) : Word → Word → Bool
  | [], w => can t d w
  | c::cs, w => can t d w || walk t d cs (Bf [c] w)

/-- At each extension the first digit colours the expansion and is removed
from the mark. The next width-L window then starts one digit later. -/
def test (t : Word) (d : ℕ) : ℕ → Word → Word → Bool
  | 0, v, w => walk t d v w
  | r+1, v, w => walk t d v (w.take (t.length+d)) ||
    test t d r (E (w.headD false) v) w.tail

def Covers (t : Word) (d r : ℕ) (v : Word) :=
  ∀ w : Word, w.length = t.length+d+r → test t d r v w = true

variable {a h u v : ℕ}

lemma walk_real (t : Word) (d : ℕ) (s : Inside a h u v)
    (p : walk t d (seg u v) (phs (t.length+d) u) = true) : Reach a h d t := by
  suffices ∀ (w : Word) (x : ℕ), Inside a h x v → seg x v = w →
      walk t d w (phs (t.length+d) x) = true → Reach a h d t from this _ u s rfl p
  intro w
  induction w with
  | nil =>
    intro x i _ e
    exact can_real t d (i.sub le_rfl le_rfl i.le) e
  | cons c cs ih =>
    intro x i f e
    have l : x < v := by
      have b := congrArg List.length f
      rw [length_seg,List.length_cons] at b
      omega
    rw [seg_cons l,List.cons.injEq] at f
    rw [walk,Bool.or_eq_true] at e
    rcases e with z|z
    · exact can_real t d (i.sub le_rfl le_rfl i.le) z
    · rw [← f.1,HitPaths.step] at z
      exact ih (x+1) (i.sub (by omega) l le_rfl) f.2 z

lemma test_real (t : Word) (d r : ℕ) (s : Inside a h u v)
    (p : test t d r (seg u v) (phs (t.length+d+r) u) = true) : Reach a h (d+r) t := by
  induction r generalizing h u v with
  | zero => exact walk_real t d s p
  | succ r ih =>
    rw [test,Bool.or_eq_true,take_phs (by omega)] at p
    rcases p with z|z
    · obtain ⟨j,l,x,i,e⟩ := walk_real t d s z
      exact ⟨j,by omega,x,i,e⟩
    · rw [← Nat.add_assoc,phs_succ,List.headD_cons,List.tail_cons,E_seg s.le] at z
      exact (ih s.image z).later

lemma Covers.real {t : Word} {d r : ℕ} {w : Word} (f : Covers t d r w)
    (s : Inside a h u v) (e : seg u v = w) : Reach a h (d+r) t := by
  subst w
  exact test_real t d r s (f _ (length_phs _ _))

#print axioms Covers.real
end Kol.Columns
