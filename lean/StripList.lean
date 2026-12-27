import StripPower

/-! One exponent works for every finite collection, with all placements separated. -/
namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

def InBand (a l r : ℕ) := l ≤ r ∧ ∃ i, L a i ≤ l ∧ r ≤ R a 0 i

lemma contain (ha : 3 ≤ a) (hh : 0 < h) (p : Place a 0 h y)
    (lo : L a i ≤ u) (ab : u ≤ v) (hi : v ≤ R a 0 i) :
    Box u v (L a (i+h)) (R a 0 (i+h)) (delta a y i) := by
  have t := moves ha hh p i
  have l := t.lo
  have r := t.hi
  exact ⟨fun n => (t.all n).inner lo ab hi,by omega,by omega⟩

lemma commonBand (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x)
    {c : ℕ} (l r : Fin c → ℕ) (p : ∀ j, InBand a (l j) (r j)) :
    ∃ i, ∀ j, ∃ d, Box (l j) (r j) (L a i) (R a 0 i) d := by
  obtain ⟨K,q⟩ := occupied s ax tie
  choose h t using fun j => (p j).2
  let i := Finset.univ.sup h + K+1
  refine ⟨i,?_⟩
  intro j
  have b : h j ≤ Finset.univ.sup h := Finset.le_sup (Finset.mem_univ j)
  have e : h j+K < i := by unfold i; omega
  obtain ⟨y,z⟩ := q (i-h j) (by omega)
  have u := contain (by omega : 3 ≤ a) (by omega) z (t j).1 (p j).1 (t j).2
  rw [Nat.add_sub_of_le (by omega)] at u
  exact ⟨_,u⟩

def Placed {c : ℕ} (l r : Fin c → ℕ) (x N : ℕ) (f : ℕ → Fin c → ℕ) :=
  (∀ k < N, ∀ j, Box (l j) (r j) x (P x) (f k j)) ∧
  ∀ k < N, ∀ t < N, ∀ j h, k < t ∨ (k = t ∧ j < h) →
    r j+f k j+6 ≤ l h+f t h

lemma allocate {c N : ℕ} {l r : Fin c → ℕ}
    (p : ∀ j, l j ≤ r j) (q : ∀ j, ∃ d, Box (l j) (r j) (L a i) (R a 0 i) d)
    (pack : Pack a i x (N*2^c)) : ∃ f, Placed l r x N f := by
  choose d b using q
  obtain ⟨v,w,h⟩ := pack
  let idx (k : ℕ) (j : Fin c) := k*2^c+j.val
  have size : c < 2^c := Nat.lt_two_pow_self
  have step (k : ℕ) (j : Fin c) : idx k j < (k+1)*2^c := by
    unfold idx; rw [Nat.succ_mul]; omega
  have bound (k) (hk : k < N) (j) : idx k j < N*2^c :=
    (step k j).trans_le (Nat.mul_le_mul_right _ hk)
  refine ⟨fun k j => d j+v (idx k j),fun k hk j => compose (p j) (b j) (w _ (bound k hk j)),?_⟩
  intro k hk t ht j u ord
  have lt : idx k j < idx t u := by
    rcases ord with e|⟨rfl,e⟩
    · exact (step k j).trans_le ((Nat.mul_le_mul_right _ e).trans (Nat.le_add_right _ _))
    · exact Nat.add_lt_add_left e _
  have sep := h _ _ lt (bound t ht u)
  have l1 := (b j).2.2
  have l2 := (b u).2.1
  change r j + (d j+v (idx k j))+6 ≤ l u+(d u+v (idx t u))
  omega

def Lists (a m : ℕ) := ∀ (c : ℕ) (l r : Fin c → ℕ), (∀ j, InBand a (l j) (r j)) →
  ∃ B : ℕ, ∀ x ≥ B, ∃ N : ℕ, (x:ℝ)^exponent m ≤ (N:ℝ) ∧ ∃ f, Placed l r x N f

theorem lists (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) (p : Abundant a m) :
    Lists a m := by
  intro c l r inB
  obtain ⟨i,q⟩ := commonBand s ax tie l r inB
  obtain ⟨B,h⟩ := p i c
  refine ⟨B,?_⟩
  intro y hy
  obtain ⟨N,e,z⟩ := h y hy
  exact ⟨N,e,allocate (fun j => (inB j).1) q z⟩

#print axioms lists
end Kol.Strips
