import TwoEight
import MixRuns

/-!
# relatives/two-adic, §§1 and 2: towers, columns and types

* `D b x y`: 𝒟(y) = x, the runs of the sequence y have the lengths x. A sequence is ℕ → Bool.
* `cut b R s k`: the place in the row R_k of the cut that lies before the letter s of R₀.
  `col b R s`: its column. `cross`: crossing a letter changes the column by the map g (§1).
* `Closed b Θ`: Θ is closed under children. `Returning b Θ`: Θ is a returning set.
* `types b R`: the types in all rows of the tower R. `types_closed`: they are closed under children
  and contain a type with the letter b.
-/

namespace Kol.Tw
open List

variable {b : ℕ}

/-- 𝒟(y) = x: the runs of y have the lengths x₀, x₁, …. -/
def D (b : ℕ) (x y : ℕ → Bool) : Prop := MA.IsD y fun j => vl b (x j)

/-- The cut before the letter s of R₀, seen in the row R_k. -/
def cut (b : ℕ) (R : ℕ → ℕ → Bool) (s : ℕ) : ℕ → ℕ
  | 0 => s
  | k+1 => MA.Su (fun j => vl b (R k j)) (cut b R s k)

/-- The column of the cut before the letter s of R₀. -/
def col (b : ℕ) (R : ℕ → ℕ → Bool) (s : ℕ) : ℕ → Bool := fun k => R (k+1) (cut b R s (k+1))

/-- The tower without its first i rows. -/
def sh (i : ℕ) (R : ℕ → ℕ → Bool) : ℕ → ℕ → Bool := fun k => R (k+i)

/-- The place in the next row where the run of the letter s begins. -/
def dn (b : ℕ) (x : ℕ → Bool) (s : ℕ) : ℕ := MA.Su (fun j => vl b (x j)) s

lemma dn_succ (x : ℕ → Bool) (s : ℕ) : dn b x (s+1) = dn b x s+vl b (x s) := MA.Su_succ _ _

lemma cut_sh (R : ℕ → ℕ → Bool) (s k : ℕ) :
    cut b R s (k+1) = cut b (sh 1 R) (dn b (R 0) s) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cut,ih]; rfl

lemma col_co (R : ℕ → ℕ → Bool) (s : ℕ) :
    col b R s = co (R 1 (dn b (R 0) s)) (col b (sh 1 R) (dn b (R 0) s)) := by
  funext k
  match k with
  | 0 => rfl
  | k+1 =>
    change R (k+1+1) (cut b R s (k+1+1)) = sh 1 R (k+1) _
    rw [cut_sh]; rfl

/-- The crossing maps, for the first n digits in a tower whose first n+1 rows are given. -/
lemma cross_n (n : ℕ) : ∀ (R : ℕ → ℕ → Bool) (s : ℕ), (∀ k < n, D b (R k) (R (k+1))) →
    E n (col b R (s+1)) (G b (R 0 s) (col b R s)) := by
  induction n with
  | zero => intro R s _; rfl
  | succ n ih =>
    intro R s h
    have h0 := h 0 (by omega) s
    have hs : ∀ k < n, D b (sh 1 R k) (sh 1 R (k+1)) := fun k hk => h (k+1) (by omega)
    have walk : ∀ r ≤ vl b (R 0 s), E n (col b (sh 1 R) (dn b (R 0) s+r))
        ((G b (R 1 (dn b (R 0) s)))^[r] (col b (sh 1 R) (dn b (R 0) s))) := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ir =>
        intro hr
        have a := ih (sh 1 R) (dn b (R 0) s+r) hs
        rw [show sh 1 R 0 (dn b (R 0) s+r) = R 1 (dn b (R 0) s) from
          h0.2.1 r (show r < vl b (R 0 s) by omega)] at a
        rw [Function.iterate_succ_apply']
        exact a.trans ((ir (by omega)).g _)
    rw [col_co R (s+1),col_co R s,G,cri_co,dn_succ]
    have f : R 1 (dn b (R 0) s+vl b (R 0 s)) = !R 1 (dn b (R 0) s) := by
      have := h0.2.2
      rw [MA.Su_succ] at this
      change R 1 (dn b (R 0) s+vl b (R 0 s)) ≠ R 1 (dn b (R 0) s) at this
      revert this
      cases R 1 (dn b (R 0) s+vl b (R 0 s)) <;> cases R 1 (dn b (R 0) s) <;> simp
    rw [f]
    exact (walk _ le_rfl).co _

/-- An infinite tower: 𝒟(R_{k+1}) = R_k for all k. -/
def Tower (b : ℕ) (R : ℕ → ℕ → Bool) : Prop := ∀ k, D b (R k) (R (k+1))

lemma Tower.sh {R : ℕ → ℕ → Bool} (h : Tower b R) (i : ℕ) : Tower b (sh i R) := fun k => by
  have := h (k+i)
  unfold Tw.sh
  rwa [show k+1+i = k+i+1 by omega]

/-- §1, **the crossing maps**: the column after the letter c is g_c of the column before it. -/
theorem cross {R : ℕ → ℕ → Bool} (h : Tower b R) (s : ℕ) :
    col b R (s+1) = G b (R 0 s) (col b R s) :=
  pr_ext fun n => cross_n n R s fun k _ => h k

/-- Θ is closed under children. A type is a pair of a letter and an infinite column. -/
def Closed (b : ℕ) (Θ : Set (Bool × (ℕ → Bool))) : Prop :=
  ∀ c i u, (c,co i u) ∈ Θ → ∀ k < vl b c, (i,(G b i)^[k] u) ∈ Θ

/-- A returning set: closed under children, with a type of the letter b, and the run below each
letter b returns. -/
structure Returning (b : ℕ) (Θ : Set (Bool × (ℕ → Bool))) : Prop where
  closed : Closed b Θ
  has : ∃ y, (true,y) ∈ Θ
  ret : ∀ i u, (true,co i u) ∈ Θ → (G b i)^[b] u = u

/-- The types of the letters in all rows of a tower. -/
def types (b : ℕ) (R : ℕ → ℕ → Bool) : Set (Bool × (ℕ → Bool)) :=
  {x | ∃ i s, x = (R i s,col b (sh i R) s)}

/-- The letters below a letter have the types of its children. -/
lemma below {R : ℕ → ℕ → Bool} (h : Tower b R) (s : ℕ) {k : ℕ} (hk : k ≤ vl b (R 0 s)) :
    col b (sh 1 R) (dn b (R 0) s+k) =
      (G b (R 1 (dn b (R 0) s)))^[k] (col b (sh 1 R) (dn b (R 0) s)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc,cross (h.sh 1),ih (by omega),Function.iterate_succ_apply']
    congr 1
    exact (h 0 s).2.1 k (show k < vl b (R 0 s) by omega)

/-- The types in an infinite tower are closed under children and contain a type with the letter b. -/
theorem types_closed {R : ℕ → ℕ → Bool} (h : Tower b R) :
    Closed b (types b R) ∧ ∃ y, (true,y) ∈ types b R := by
  constructor
  · rintro c i u ⟨m,s,e⟩ k hk
    obtain ⟨rfl,e'⟩ := Prod.mk.inj e
    clear e
    rw [col_co] at e'
    obtain ⟨rfl,rfl⟩ := co_inj e'
    refine ⟨m+1,dn b (sh m R 0) s+k,?_⟩
    have hk' : k < vl b (sh m R 0 s) := by simpa [sh] using hk
    have a := below (h.sh m) s hk'.le
    have q : sh 1 (sh m R) = sh (m+1) R := by
      funext j; unfold sh; congr 1; omega
    rw [q] at a ⊢
    rw [a]
    refine Prod.ext ?_ rfl
    have := ((h.sh m) 0 s).2.1 k hk'
    have r : sh m R 1 = R (m+1) := by unfold sh; congr 1; omega
    change sh m R 1 (dn b (sh m R 0) s) = _
    rw [← r]; exact this.symm
  · have a := (h 0 0).2.2
    by_cases e : R 1 (MA.Su (fun j => vl b (R 0 j)) 0) = true
    · exact ⟨_,1,_,by rw [e]⟩
    · refine ⟨_,1,MA.Su (fun j => vl b (R 0 j)) 1,Prod.ext ?_ rfl⟩
      revert a e
      change R 1 (MA.Su _ 1) ≠ _ → _ → true = R 1 (MA.Su _ 1)
      cases R 1 (MA.Su (fun j => vl b (R 0 j)) 1) <;>
        cases R 1 (MA.Su (fun j => vl b (R 0 j)) 0) <;> simp

end Kol.Tw
