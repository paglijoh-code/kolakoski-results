import TrNine
import TrConf
import MorIff

/-! first-repeats: the remarks around the theorems (standard axioms). -/
namespace Kol.Fr
open List Filter Function Kol.Hist
variable {n m x y p q N : ℕ}

/-- first-repeats, §1: equal columns, said with the parities of the lengths of all expansions. -/
theorem col_even (h : x ≤ y) : Col x = Col y ↔ ∀ j, (seg (P^[j] x) (P^[j] y)).length%2 = 0 := by
  constructor
  · intro e j
    have a : (P^[j] x).bodd = (P^[j] y).bodd := congrFun e j
    have l := P_iter_mono j h
    have := Nat.mod_two_of_bodd (P^[j] x)
    have := Nat.mod_two_of_bodd (P^[j] y)
    rw [length_seg]
    rw [a] at *
    omega
  · intro e
    funext j
    have a := e j
    have l := P_iter_mono j h
    rw [length_seg] at a
    change (P^[j] x).bodd = (P^[j] y).bodd
    have u := Nat.mod_two_of_bodd (P^[j] x)
    have v := Nat.mod_two_of_bodd (P^[j] y)
    cases c : (P^[j] x).bodd <;> cases d : (P^[j] y).bodd <;> rw [c] at u <;> rw [d] at v
    · change _ = 0 at u; change _ = 1 at v; omega
    · change _ = 1 at u; change _ = 0 at v; omega

/-- first-repeats, the pair lemma: equal words W_j(p) = W_j(q), followed by different letters. -/
theorem pair_lemma (nd : ¬ DC) : ∃ p q, 1 ≤ p ∧ p < q ∧ Col p = Col q ∧ k p ≠ k q ∧ ∀ j,
    F^[j] p < F^[j] q ∧ ell j p = ell j q ∧ seg (P^[j] p) (F^[j] p) = seg (P^[j] q) (F^[j] q) ∧
    Col (F^[j] p) = Col (F^[j] q) ∧ k (F^[j] p) ≠ k (F^[j] q) := by
  obtain ⟨p,q,hp,l,e,ne⟩ := branch_pair nd
  exact ⟨p,q,hp,l,e,ne,fun j => ⟨F_iter_lt l j,(word_eq e j).1,(word_eq e j).2,pair_persist e ne j⟩⟩

/-- The remark in Theorem 4: at n = 3 there is no word with both next letters, but L(3) > R(3). -/
theorem at_three : R 3 = 9 ∧ L 3 = 11 ∧ bn 3 = 0 := by
  have hL : L 3 = (11:ℕ) := L_eq (a := 5) (b := 8) (by omega) rfl (by decide +kernel) (by decide)
    (by decide +kernel)
  refine ⟨R_eq (a := 0) (b := 6) (by omega) rfl (by decide +kernel) (by decide +kernel),hL,?_⟩
  rw [bn,Bw_eq (N := 10) hL,Set.ncard_eq_zero (Both_finite _ _)]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro u ⟨x,y,hx,hy,rfl,e,ne⟩
  have : ∀ x < 7, ∀ y < 7, seg y (y+3) = seg x (x+3) → k (x+3) = k (y+3) := by decide +kernel
  exact ne (this x (by omega) y (by omega) e)

/-- p(m, N): the number of words of m letters in K₁…K_N. -/
noncomputable def pn (m N : ℕ) : ℕ := ((fun x => seg x (x+m)) '' {x | x+m ≤ N}).ncard

/-- The remark after Theorem 4: min(N, R(n)) - n ≤ p(n+1, N). -/
theorem words_count (n N : ℕ) : min N (R n)-n ≤ pn (n+1) N := by
  have inj : Set.InjOn (fun x => seg x (x+(n+1))) (Set.Iio (min N (R n)-n)) := by
    intro x hx y hy e
    rw [Set.mem_Iio] at hx hy
    exact words_differ (show x < R n-n by omega) (show y < R n-n by omega) (win_le (Nat.le_succ n) e)
  have c := inj.ncard_image
  have c' : (Set.Iio (min N (R n)-n)).ncard = min N (R n)-n := by
    rw [← Finset.coe_Iio,Set.ncard_coe_finset,Nat.card_Iio]
  rw [c'] at c
  rw [← c]
  refine Set.ncard_le_ncard (Set.image_mono fun x hx => ?_) ?_
  · rw [Set.mem_Iio] at hx
    change x+(n+1) ≤ N; omega
  · refine (words_finite (n+1)).subset ?_
    rintro _ ⟨x,-,rfl⟩; exact len_win x _

/-- first-repeats, §1: there is a conflict of every length if and only if K is not morphic. -/
theorem conflicts_iff : ¬ PL.Morphic k ↔ ∀ n, L n ≠ ⊤ := by
  rw [Mor.morphic_iff]
  constructor
  · intro h n
    by_contra c
    refine h ⟨n,fun a b w => ?_⟩
    by_contra p
    exact (conf_iff.1 ⟨a,b,w,p⟩) c
  · rintro h ⟨n,l⟩
    obtain ⟨a,b,w,p⟩ := conf_iff.2 (h n)
    exact p (l a b w)

end Kol.Fr

namespace Kol.Tr
open List Filter Function Kol.Hist Kol.Fr

/-- The rate that Theorem 4 gives for first-conflict, Theorem 1. -/
theorem four_rate (hs : Summable Dl) (hd : ¬ Mean 0) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ l : ℕ, Fr.L n = l →
    Real.logb 2 ((l:ℝ)/n)-C ≤ bn n := by
  obtain ⟨m,-,h1,h2⟩ := six_density hs
  exact rate (six_types hs h1 fun e => hd (e ▸ h2))

/-- Under Σν_a < ∞ statement (v) of Theorem 9 implies (DC). -/
theorem five_of_nu (hs : Summable nu) (h : ∃ b0 : ℕ, ∃ᶠ n in atTop, Fr.L n ≠ ⊤ ∧ bn n ≤ b0) : DC := by
  by_contra nd
  obtain ⟨b,hb⟩ := h
  obtain ⟨n,⟨a,c⟩,e⟩ := (hb.and_eventually (((proposition_eight (.inl hs)).2 hs nd).2 b)).exists
  exact (e a).not_ge c

end Kol.Tr
