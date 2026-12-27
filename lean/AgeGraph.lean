import AgePairs

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m : ℕ}

theorem test3 : Supply 3 3 ↔ ∀ N, ∃ n ≥ N, ∃ d e, Close n 1 d e ∧ GoodR (n+1) e := by
  constructor
  · intro h N
    obtain ⟨d,c,r⟩ := make3 (le_max_right N 17) (h _)
    exact ⟨_,le_max_left N 17,d,d,c,r⟩
  · intro h N
    obtain ⟨n,hn,d,e,c,r⟩ := h (max N 17)
    exact (recover3 (by omega) c r).weaken (by omega)

theorem test2 : Supply 2 2 ↔ ∀ N, ∃ n ≥ N, ∃ d e, Close n 2 d e := by
  constructor
  · intro h N
    obtain ⟨d,c⟩ := make2 (le_max_right N 17) (h _)
    exact ⟨_,le_max_left N 17,d,d,c⟩
  · intro h N
    obtain ⟨n,hn,d,e,c⟩ := h (max N 17)
    exact (recover2 (by omega) c).weaken (by omega)

lemma innerLetters (hn : 17 ≤ n) (c : Close n 1 d e) : GoodR n d ∧ GoodL (n+1) e := by
  obtain ⟨eq,h,_⟩ := adj hn c
  subst e
  have mono : StrictMono right := fun x y h => Nat.succ_lt_succ (RO.P_lt_iff.mpr h)
  have lm' : StrictMonoOn left (Set.Ici 3) := by
    intro x hx y hy xy
    change 3 ≤ x at hx
    have := RO.P_lt_iff.mpr xy
    have z := le_P x
    unfold left
    omega
  have lt : left^[n] 5 < left^[n] 6 := by
    clear * - lm' n
    induction n with
    | zero => decide
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have z := grows (by decide : 3 ≤ 5) i
      have w := grows (by decide : 3 ≤ 6) i
      exact lm' (by change 3 ≤ _; omega) (by change 3 ≤ _; omega) ih
  refine ⟨h.letter (iter_order le_rfl n) (mono.iterate n (by decide)),?_⟩
  change k (left^[n] 6-1) = k (left^[n] 6+d-1)
  have := iter_order (by decide : 6 ≤ 8) n
  rw [show left^[n] 6+d-1 = left^[n] 6-1+d by omega]
  exact h.letter (by omega) (by omega)

def Edge (n d m e : ℕ) :=
  (m = n+1 ∧ Close n 1 d e) ∨ (n = m+1 ∧ Close m 1 e d) ∨
  (m = n+2 ∧ Close n 2 d e) ∨ (n = m+2 ∧ Close m 2 e d)

lemma twoThree (h : Supply 2 2) : Supply 3 3 := by
  intro r
  obtain ⟨d,s⟩ := supply_pad (by decide) le_rfl h r
  exact ⟨d,s.inner (by decide) le_rfl (by decide)⟩

theorem matching (bad : ¬ Supply 3 3) :
    ∃ N, (∀ n ≥ N, ∀ d e, ¬ Close n 2 d e) ∧
      (∀ n ≥ N, ∀ d e, Close n 1 d e →
        ¬ GoodL n d ∧ GoodR n d ∧ GoodL (n+1) e ∧ ¬ GoodR (n+1) e) ∧
      ∀ n ≥ N, ∀ d i j u v, N ≤ i → N ≤ j →
        Edge n d i u → Edge n d j v → i = j ∧ u = v := by
  have bad2 : ¬ Supply 2 2 := fun h => bad (twoThree h)
  unfold Supply at bad bad2
  push Not at bad bad2
  obtain ⟨r,hr⟩ := bad
  obtain ⟨s,hs⟩ := bad2
  let N := 17+r+s
  have ban (n) (hn : N ≤ n) (d e) (c : Close n 2 d e) : False :=
    hs ((recover2 (by unfold N at hn; omega) c).weaken (by unfold N at hn; omega))
  refine ⟨N,ban,?_,?_⟩
  · intro n hn d e c
    unfold N at hn
    have h := innerLetters (by omega) c
    exact ⟨fun l => hs ((recoverLeft (by omega) c l).weaken (by omega)),h.1,h.2,
      fun r => hr ((recover3 (by omega) c r).weaken (by omega))⟩
  · intro n hn d i j u v hi hj ei ej
    have desc (a b) (ha : N ≤ a) (edge : Edge n d a b) :
        d = b ∧ (a = n+1 ∨ n = a+1) ∧ Shift 0 (left^[a] 5) (right^[a] 5) d := by
      have tn : 17 ≤ n := by unfold N at hn; omega
      have ta : 17 ≤ a := by unfold N at ha; omega
      rcases edge with ⟨rfl,c⟩|⟨q,c⟩|⟨_,c⟩|⟨_,c⟩
      · have eq := (adj tn c).1
        exact ⟨eq,Or.inl rfl,eq.symm ▸ c.2.1⟩
      · have eq := (adj ta c).1
        exact ⟨eq.symm,Or.inr q,eq ▸ c.1⟩
      · exact (ban n hn _ _ c).elim
      · exact (ban a ha _ _ c).elim
    obtain ⟨du,di,si⟩ := desc i u hi ei
    obtain ⟨dv,dj,sj⟩ := desc j v hj ej
    have no (a) (ha : N ≤ a) (x : Shift 0 (left^[a] 5) (right^[a] 5) d)
        (y : Shift 0 (left^[a+2] 5) (right^[a+2] 5) d) : False :=
      ban a ha d d (skipped.mpr (common (by unfold N at ha; omega)
        (by decide) (by decide) (by decide) x y))
    refine ⟨?_,by omega⟩
    by_contra neq
    rcases show j = i+2 ∨ i = j+2 by omega with h|h
    · exact no i hi si (h ▸ sj)
    · exact no j hj sj (h ▸ si)

#print axioms test2
#print axioms test3
#print axioms matching
end Kol.Ages
