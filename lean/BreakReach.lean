import BreakMap

/-! Grow a consecutive interval of reachable heights. -/
namespace Kol.Breaks
open Kol.Seeds Kol.ReturnGaps Kol.ReturnPads Kol.FirstStart

def A (i : ℕ) := left^[i] 3
def B (i : ℕ) := right^[i] 3
def Large (s : Bool) := ∀ n, ∃ i, n ≤ i ∧ Heights s i
def Allowed (s t : Bool) := t = true → s = true

def Reach (s : Bool) (w : Word) (p : Bool) (i : ℕ) :=
  ∃ t x z, Allowed s t ∧ A i ≤ x ∧ x ≤ z ∧ z ≤ B i ∧ seg x z = orient t w ∧ mark t x z = p

variable {s t p : Bool} {w : Word} {i j k y : ℕ}

lemma inc : StrictMono A := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold A
  rw [Function.iterate_succ_apply']
  exact left_grows (by have := grows (show 3 ≤ 3 by decide) n; omega)

lemma overlap (d : ℕ) (hd : 1 ≤ d) : A (d+2) ≤ B d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d _ ih =>
    unfold A B at *
    rw [show d.succ+2 = (d+2)+1 by omega,Function.iterate_succ_apply' left (d+2),Function.iterate_succ_apply' right d]
    exact (Nat.sub_le _ _).trans ((P_mono ih).trans (Nat.le_succ _))

lemma locate (h : A j ≤ y) : ∃ k, j ≤ k ∧ A k ≤ y ∧ y < A (k+1) := by
  have ex : ∃ n, y < A (n+1) := ⟨y,by unfold A; have := grows (show 3 ≤ 3 by decide) (y+1); omega⟩
  let k := Nat.find ex
  have u : y < A (k+1) := Nat.find_spec ex
  have jk : j ≤ k := by
    by_contra! z
    exact (not_lt_of_ge ((inc.monotone (show k+1 ≤ j by omega)).trans h)) u
  refine ⟨k,jk,?_,u⟩
  by_cases e : j = k
  · rwa [← e]
  have z := Nat.find_min ex (show k-1 < k by omega)
  rw [Nat.sub_add_cancel (by omega)] at z
  exact le_of_not_gt z

lemma start {x : ℕ} (h : A (j+w.length+1) ≤ x) (e : seg x (x+w.length) = w) :
    ∃ i, j ≤ i ∧ Reach s w x.bodd i := by
  obtain ⟨i,l,a,b⟩ := locate h
  have t := surplus (show 3 ≤ 3 by decide) (show ContactAt 3 0 1 by unfold ContactAt; decide)
    (show 1 ≤ i by omega)
  change A (i+1) + 2*(i-1) ≤ B i at t
  exact ⟨i,by omega,false,x,x+w.length,by simp [Allowed],a,by omega,by omega,e,by simp [mark]⟩

lemma fits (l : A k ≤ y) (r : y ≤ B k) (i : ℕ) :
    A (i+k) ≤ left^[i] y ∧ right^[i] y ≤ B (i+k) := by
  unfold A B
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  exact ⟨lm.iterate i l,rm.iterate i r⟩

lemma twice (l : A k ≤ y) (r : y < A (k+1)) (hk : 2 ≤ k) :
    (A (k-1) ≤ y ∧ y ≤ B (k-1)) ∧ (A k ≤ y ∧ y ≤ B k) := by
  have a := overlap (k-1) (by omega)
  rw [show k-1+2 = k+1 by omega] at a
  exact ⟨⟨(inc.monotone (Nat.sub_le _ _)).trans l,by omega⟩,
    l,(r.le.trans (inc.monotone (by omega : k+1 ≤ k+2))).trans (overlap k (by omega))⟩

lemma unique (h : Split s i y) (g : Split s j y) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (h.2.2 (smaller g.2.1 l)).elim
  · exact l
  · exact (g.2.2 (smaller h.2.1 l)).elim

lemma distant (h : Large s) (n : ℕ) : ∃ y, A 2 ≤ y ∧ Hit s n y := by
  have cutoff : ∃ m, ∀ i, Split s i 4 → i ≤ m := by
    by_cases e : ∃ i, Split s i 4
    · obtain ⟨i,t⟩ := e
      exact ⟨i,fun _ p => (unique p t).le⟩
    · exact ⟨0,fun i p => (e ⟨i,p⟩).elim⟩
  obtain ⟨m,t⟩ := cutoff
  obtain ⟨i,l,y,g⟩ := h (n+m+1)
  have neq : y ≠ 4 := by rintro rfl; have := t i g; omega
  have := g.1
  exact ⟨y,by rw [show A 2 = 5 by decide]; omega,smaller g.2.1 (by omega)⟩

open scoped Classical in
lemma carry (q : Reach s w p i) (a : Allowed s t) (hy : 3 < y) (h : Hit t i y)
    (l : A k ≤ y) (r : y ≤ B k) :
    Reach s w (if Hit t (i+1) y then p else !p) (i+k) := by
  obtain ⟨u,x,z,b,g,m,n,word,rp⟩ := q
  obtain ⟨c,d,lc,cd,rd,v,e,_⟩ := move hy h g m n word
  have ok : Allowed s (t ^^ u) := by
    revert a b
    cases s <;> cases t <;> cases u <;> simp [Allowed]
  obtain ⟨lo,hi⟩ := fits l r i
  refine ⟨_,c,d,ok,lo.trans lc,cd,rd.trans hi,v,?_⟩
  rw [← rp,← e]
  cases mark (t ^^ u) c d <;> cases mark u x z <;> simp

theorem interval (h : Large s) (q : Reach s w p i) (n : ℕ) :
    ∃ a, i+n ≤ a ∧ ∀ j, a ≤ j → j ≤ a+n → Reach s w p j := by
  induction n with
  | zero => exact ⟨i,le_rfl,fun j l r => by rwa [show j = i by omega]⟩
  | succ n ih =>
    obtain ⟨a,lo,t⟩ := ih
    obtain ⟨y,hy,g⟩ := distant h (a+n+1)
    obtain ⟨k,hk,l,r⟩ := locate hy
    obtain ⟨b,c⟩ := twice l r hk
    have step (j d : ℕ) (jl : a ≤ j) (jr : j ≤ a+n) (bd : A d ≤ y ∧ y ≤ B d) :
        Reach s w p (j+d) := by
      have next := smaller g (show j+1 ≤ a+n+1 by omega)
      have u := carry (t j jl jr) (show Allowed s s from id)
        (by have := inc (by decide : 0 < 2); change 3 < A 2 at this; omega : 3 < y)
        (smaller next (Nat.le_succ j)) bd.1 bd.2
      rwa [ite_eq_left next] at u
    refine ⟨a+(k-1),by omega,fun j jl jr => ?_⟩
    by_cases e : j = a+(k-1)
    · rw [e]; exact step a _ le_rfl (by omega) b
    rw [show j = j-k+k by omega]
    exact step _ _ (by omega) (by omega) c

#print axioms interval
end Kol.Breaks
