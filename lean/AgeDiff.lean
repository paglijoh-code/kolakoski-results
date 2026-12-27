import AgeMargins

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}
variable {h g u v : ℕ}

lemma spread (h : x ≤ y) (pos : 0 < g) :
    y-x+(y-x)/3+P^[g] x ≤ P^[g] y := by
  cases g with
  | zero => omega
  | succ g =>
    induction g with
    | zero => exact expand h
    | succ g ih =>
      have := expand (P_iter_mono (g+1) h)
      rw [Function.iterate_succ_apply' P (g+1),Function.iterate_succ_apply' P (g+1)]
      specialize ih (by omega)
      omega

lemma outer (a d n g : ℕ) :
    L a (n+g) ≤ P^[g] (L a n) ∧ P^[g] (R a d n) ≤ R a d (n+g) := by
  induction g with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ g ih =>
    rw [← Nat.add_assoc,Ls,Rs,Function.iterate_succ_apply',Function.iterate_succ_apply']
    have l := P_mono ih.1
    have r := P_mono ih.2
    unfold left right; omega

theorem improve (ha : 3 ≤ a) (unique : Unique a d) (gr : Growing a d)
    (hi : 0 < i) (hg : 0 < g) (p : Place a d i x) (q : Place a d (i+g) y) :
    ∃ N, ∀ n ≥ N, ∀ u v, Place a d n u → Place a d (n+g) v →
      u < v ∧ L a (n+g)+u < L a n+v ∧ R a d n+v < R a d (n+g)+u := by
  obtain ⟨N,t⟩ := margins ha unique gr (3*(P^[g] x+y+1))
  refine ⟨N+1,?_⟩
  intro n hn u v s r
  obtain ⟨l,b⟩ := t n (by omega) u s
  have z := offset ha unique (by omega) hi p q s r
  have lo := spread (show L a n ≤ u by omega) hg
  have up := spread (show u ≤ R a d n by omega) hg
  obtain ⟨hl,hr⟩ := outer a d n g
  have := Lmono ha (show n ≤ n+g by omega)
  omega

lemma cancelWhole (s : Whole a b (d+e)) (t : Whole x y e)
    (ab : a ≤ b) (lo : x ≤ a+d) (hi : b+d ≤ y) (pos : 0 < d) :
    Whole a b d := by
  intro n
  have w := (t n).inner lo (show a+d ≤ b+d by omega) hi
  refine ⟨pos,?_,?_⟩
  · rw [(s n).eq,w.eq,Nat.add_assoc,Nat.add_assoc]
  · rw [(s n).bits,w.bits,Nat.add_assoc]

theorem embed (ha : 3 ≤ a) (unique : Unique a d) (hn : 0 < n) (hg : 0 < g)
    (s : Place a d n u) (r : Place a d (n+g) v)
    (uv : u < v) (l : L a (n+g)+u < L a n+v) (b : R a d n+v < R a d (n+g)+u) :
    Whole (L a n) (R a d n) (v-u) := by
  have t := plus ha (show 0 < n+g by omega) r s
  have w := plus ha hn s r
  rw [Nat.add_comm n (n+g)] at t
  have z := unique t w
  have p := (moves ha (show 0 < n+g by omega) r n).all
  rw [show delta a v n = (v-u)+delta a u (n+g) by omega] at p
  exact cancelWhole p (moves ha hn s (n+g)).all (LR a d n) (by omega) (by omega) (by omega)

lemma strictL (ha : 3 ≤ x) (lt : x < y) (n : ℕ) : left^[n] x < left^[n] y := by
  induction n with
  | zero => exact lt
  | succ n ih =>
    have l := grows (show 3 ≤ x by omega) n
    have h := RO.P_lt_iff.mpr ih
    have pos := le_P (left^[n] x)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change P _ - 1 < P _ - 1
    omega

theorem decodeBand (ha : 3 ≤ a) (s : Whole (L a n) (R a d n) e)
    (l : L a (n+g) ≤ L a n+e) (r : R a d n+e ≤ R a d (n+g)) : HasAge a d g := by
  obtain ⟨v,t,h,k⟩ := pullWhole (n := n) (a := a) (b := a+d) (by omega) (by omega) s
  refine ⟨a+v,?_,?_,?_,fun m => (t m).bits⟩
  · unfold L at l
    rw [Function.iterate_add_apply,h] at l
    by_contra! lt
    exact (strictL (by omega) lt n).not_ge l
  · unfold R at r
    rw [Function.iterate_add_apply,k] at r
    have mono : StrictMono right := fun _ _ h => Nat.succ_lt_succ (RO.P_lt_iff.mpr h)
    change a+v+d ≤ right^[g] (a+d)
    rw [show a+v+d = a+d+v by omega]
    exact (mono.iterate n).le_iff_le.mp r
  · rw [show a+v+d = a+d+v by omega,(t 0).eq]

theorem difference (ha : 3 ≤ a) (unique : Unique a d) (gr : Growing a d)
    (p : HasAge a d i) (q : HasAge a d (i+g)) : HasAge a d g := by
  by_cases hi : i = 0
  · simpa [hi] using q
  by_cases hg : g = 0
  · subst g; exact ⟨_,base _ _⟩
  obtain ⟨x,s⟩ := p
  obtain ⟨y,r⟩ := q
  obtain ⟨N,b⟩ := improve ha unique gr (by omega) (by omega) s r
  obtain ⟨k,hk,w⟩ := late ha (by omega) (show HasAge a d i from ⟨x,s⟩) N
  obtain ⟨u,t⟩ := additive ha w ⟨x,s⟩
  obtain ⟨v,z⟩ : HasAge a d (k+(i+g)) := additive ha w ⟨y,r⟩
  rw [← Nat.add_assoc] at z
  obtain ⟨uv,l,h⟩ := b (k+i) (by omega) u v t z
  exact decodeBand ha (embed ha unique (by omega) (by omega) t z uv l h) (by omega) (by omega)

#print axioms difference
end Kol.Ages
