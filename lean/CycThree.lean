import CycVal
import CycThreeRun

/-! different-means, Theorem 2: three sequences over {1,16k}. -/
namespace Kol.Cy.Three
open Dat Finset

theorem chain : ∀ x : Fin 116, (d.U x++d.T x).IsChain d.R := by decide +kernel

theorem two : ∀ i < d.c, 2 ≤ (univ.filter fun x : Fin 116 => d.ph.get x.val = i).card := by
  decide +kernel

theorem ok : Ok 116 d 15 :=
  ⟨by decide,by decide,by decide,by decide,len,letter,phase,last,chain,round,joint,alt,seed,two,
    fun u => reach_sound d u 15 sup ident all⟩

theorem ord' : (lo 89 17 (Nat.pow 2 80) Three.cp 1 V V1 ((qst (Nat.pow 2 80) Three.q)^[15] (qone Three.q)) ((qst (Nat.pow 2 80) Three.q)^[15] (qbs Three.q)) = true) ∧
    (up 89 17 (Nat.pow 2 80) Three.cp 0 V V1 ((qst (Nat.pow 2 80) Three.q)^[15] (qone Three.q)) ((qst (Nat.pow 2 80) Three.q)^[15] (qbs Three.q)) = true) ∧
    (lo 89 17 (Nat.pow 2 80) Three.cp 0 [1] [2] ((qst (Nat.pow 2 80) Three.q)^[15] (qone Three.q)) ((qst (Nat.pow 2 80) Three.q)^[15] (qbs Three.q)) = true) ∧
    up 89 17 (Nat.pow 2 80) Three.cp 2 [1] [2] ((qst (Nat.pow 2 80) Three.q)^[15] (qone Three.q)) ((qst (Nat.pow 2 80) Three.q)^[15] (qbs Three.q)) = true := by
  have h := ord
  rw [both_eq] at h
  simpa only [Bool.and_eq_true] using h

variable {u : ℕ} {f0 f1 f2 : ℝ}

/-- f₁ < f₀ < 1/2 < f₂ for all u. -/
theorem order (F0 : Fr 116 d u 15 0 f0) (F1 : Fr 116 d u 15 1 f1) (F2 : Fr 116 d u 15 2 f2) :
    f1 < f0 ∧ f0 < 1/2 ∧ 1/2 < f2 := by
  obtain ⟨a,b,c,e⟩ := ord'
  have x := ok.lo cls sml cph F1 a
  have y := ok.up cls sml cph F0 b
  have z := ok.lo cls sml cph F0 c
  have w := ok.up cls sml cph F2 e
  refine ⟨lt_of_sep x y,?_,?_⟩
  · norm_num [ev] at z; linarith
  · norm_num [ev] at w; linarith

/-- The frequencies for b = 16. -/
theorem value (F0 : Fr 116 d 0 15 0 f0) (F1 : Fr 116 d 0 15 1 f1) (F2 : Fr 116 d 0 15 2 f2) :
    (0.4799055 < f0 ∧ f0 < 0.4799065) ∧ (0.4771475 < f1 ∧ f1 < 0.4771485) ∧
      0.5220095 < f2 ∧ f2 < 0.5220105 := by
  have h := val
  rw [both_eq] at h
  have h := of_decide_eq_true h
  simp only [Nat.blt_eq] at h
  have a := ok.gt_at cls 3 4799055 10000000 (by decide) cph F0 fun c hc e => ((h ⟨c,hc⟩).1 e).1
  have a' := ok.lt_at cls 3 4799065 10000000 (by decide) cph F0 fun c hc e => ((h ⟨c,hc⟩).1 e).2
  have b := ok.gt_at cls 3 4771475 10000000 (by decide) cph F1 fun c hc e => ((h ⟨c,hc⟩).2.1 e).1
  have b' := ok.lt_at cls 3 4771485 10000000 (by decide) cph F1 fun c hc e => ((h ⟨c,hc⟩).2.1 e).2
  have c := ok.gt_at cls 3 5220095 10000000 (by decide) cph F2 fun c hc e => ((h ⟨c,hc⟩).2.2 e).1
  have c' := ok.lt_at cls 3 5220105 10000000 (by decide) cph F2 fun c hc e => ((h ⟨c,hc⟩).2.2 e).2
  norm_num at a a' b b' c c' ⊢
  exact ⟨⟨a,a'⟩,⟨b,b'⟩,c,c'⟩

/-- The rows for b = 16+16u. -/
noncomputable def Y (u i : ℕ) : ℕ → ℕ := Row (d.sg (n := 116) u) (d.p u) 15 (z 116 d) i

/-- A cycle of three derivatives over {1,b} with the first letters b, 1, 1. -/
def Is (b : ℕ) (Y : ℕ → ℕ → ℕ) : Prop := (∀ i, Y (i+3) = Y i) ∧ (∀ i r, Y i r = 1 ∨ Y i r = b) ∧
  (∀ i, MA.IsD (Y (i+1)) (Y i)) ∧ Y 0 0 = b ∧ Y 1 0 = 1 ∧ Y 2 0 = 1

lemma is_Y (u : ℕ) : Is (16+16*u) (Y u) := by
  have e : ∀ i, Y u i 0 = d.p u (z 116 d i) := row_zero (ok.cyc u)
  refine ⟨fun i => row_of ?_,fun i r => Dat.p_two u _,(ok.cyc u).der,?_,?_,?_⟩
  · unfold z
    rw [show (i+3)%d.c = i%d.c from Nat.add_mod_right i 3]
  · rw [e]; rfl
  · rw [e]; rfl
  · rw [e]; rfl

lemma per3 {b : ℕ} {Y Y' : ℕ → ℕ → ℕ} (h : Is b Y) (h' : Is b Y') : ∀ i, Y i 0 = Y' i 0
  | 0 => h.2.2.2.1.trans h'.2.2.2.1.symm
  | 1 => h.2.2.2.2.1.trans h'.2.2.2.2.1.symm
  | 2 => h.2.2.2.2.2.trans h'.2.2.2.2.2.symm
  | i+3 => by rw [h.1,h'.1]; exact per3 h h' i

theorem unique {b : ℕ} {Y Y' : ℕ → ℕ → ℕ} (h : Is b Y) (h' : Is b Y') : Y = Y' :=
  cycle_unique (by decide) h.1 h'.1 h.2.2.1 h'.2.2.1 h.2.1 h'.2.1 (per3 h h')

end Three

open Kol.Cy.Three in
/-- **Theorem 2.** Rows are indexed by ℕ with period 3. -/
theorem theorem_two (k : ℕ) (k1 : 1 ≤ k) : ∃ Y : ℕ → ℕ → ℕ, Is (16*k) Y ∧
    (∀ Y', Is (16*k) Y' → Y' = Y) ∧ (∀ i, MA.Smooth (16*k) (Y i) ∧ MA.Morphic (Y i)) ∧
    ∃ f0 f1 f2 : ℝ, MA.UFreq (16*k) (Y 0) f0 ∧ MA.UFreq (16*k) (Y 1) f1 ∧
      MA.UFreq (16*k) (Y 2) f2 ∧ f1 < f0 ∧ f0 < 1/2 ∧ 1/2 < f2 ∧
      (k = 1 → (0.4799055 < f0 ∧ f0 < 0.4799065) ∧ (0.4771475 < f1 ∧ f1 < 0.4771485) ∧
        0.5220095 < f2 ∧ f2 < 0.5220105) := by
  obtain ⟨u,rfl⟩ : ∃ u, k = u+1 := ⟨k-1,by omega⟩
  rw [show 16*(u+1) = 16+16*u by ring]
  obtain ⟨f0,F0⟩ := ok.fr u 0
  obtain ⟨f1,F1⟩ := ok.fr u 1
  obtain ⟨f2,F2⟩ := ok.fr u 2
  have C := ok.cyc u
  obtain ⟨a,b,c⟩ := order F0 F1 F2
  refine ⟨Y u,is_Y u,fun Y' h => unique h (is_Y u),fun i => ⟨C.smooth (fun x => Dat.p_two u x) i,C.morphic i⟩,
    f0,f1,f2,C.ufreq F0,C.ufreq F1,C.ufreq F2,a,b,c,fun e => ?_⟩
  obtain rfl : u = 0 := by omega
  exact value F0 F1 F2

#print axioms theorem_two
end Kol.Cy
