import RpFirst
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-! split-recovery-path: distinct remaining lifetimes are paid for by past low ages. -/
namespace Kol.Rp
open Kol.OM Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Ages hiding one
open Kol.RO Kol.FC Kol.MR Kol.Pairs Kol.Place Function
variable {a b c x y i j k q r s t d m n p L M N e : ℕ}

open Classical in
/-- Number of marked indices from i through n. -/
noncomputable def cost (ch : ℕ → Prop) (i n : ℕ) : ℕ := ((Finset.Ico i (n+1)).filter ch).card

lemma cost_top (ch : ℕ → Prop) (n : ℕ) : cost ch (n+1) n = 0 := by simp [cost]

lemma cost_step (ch : ℕ → Prop) (i n : ℕ) : cost ch (i+1) n ≤ cost ch i n := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left (by omega)))

lemma cost_hit (ch : ℕ → Prop) (h : i ≤ n) (g : ch i) : cost ch i n = cost ch (i+1) n+1 := by
  classical
  unfold cost
  rw [← Finset.insert_Ico_add_one_left_eq_Ico (show i < n+1 by omega),Finset.filter_insert,
    ite_eq_left g,Finset.card_insert_of_notMem (by simp)]

/-- **The prefix tree bound.** If any two members first differ at a bit that both of them pay
for, and members agreeing through bit n are equal, then the masses 2^(-cost) add up to at most 1. -/
theorem kraft (bit : ℕ → ℕ → Bool) (ch : ℕ → ℕ → Prop) (n : ℕ) (F : Finset ℕ)
    (br : ∀ x ∈ F, ∀ y ∈ F, ∀ i ≤ n, (∀ j < i, bit x j = bit y j) → bit x i ≠ bit y i → ch x i)
    (eq : ∀ x ∈ F, ∀ y ∈ F, (∀ j ≤ n, bit x j = bit y j) → x = y) (i : ℕ) (hi : i ≤ n+1) :
    ∀ G ⊆ F, (∀ x ∈ G, ∀ y ∈ G, ∀ j < i, bit x j = bit y j) →
      ∑ x ∈ G, ((1:ℚ)/2)^(cost (ch x) i n) ≤ 1 := by
  classical
  induction hm : n+1-i generalizing i with
  | zero =>
    obtain rfl : i = n+1 := by omega
    intro G hG ag
    have card : G.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy =>
      eq x (hG hx) y (hG hy) fun j hj => ag x hx y hy j (by omega)
    simp only [cost_top,pow_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card
  | succ m ih =>
    intro G hG ag
    have hi : i ≤ n := by omega
    have part (b : Bool) := ih (i+1) (by omega) (by omega) (G.filter fun x => bit x i = b)
      ((Finset.filter_subset _ _).trans hG) (fun x hx y hy j hj => by
        rw [Finset.mem_filter] at hx hy
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with g | rfl
        · exact ag x hx.1 y hy.1 j g
        · rw [hx.2,hy.2])
    by_cases c : ∃ x ∈ G, ∃ y ∈ G, bit x i ≠ bit y i
    · obtain ⟨u,hu,v,hv,ne⟩ := c
      have pay : ∀ x ∈ G, ch x i := by
        intro x hx
        by_cases g : bit x i = bit u i
        · exact br x (hG hx) v (hG hv) i hi (ag x hx v hv) (by rw [g]; exact ne)
        · exact br x (hG hx) u (hG hu) i hi (ag x hx u hu) g
      have e : ∑ x ∈ G, ((1:ℚ)/2)^(cost (ch x) i n) =
          (1/2)*∑ x ∈ G, ((1:ℚ)/2)^(cost (ch x) (i+1) n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [cost_hit _ hi (pay x hx),pow_succ,mul_comm]
      have sp := Finset.sum_filter_add_sum_filter_not G (fun x => bit x i = true)
        (fun x => ((1:ℚ)/2)^(cost (ch x) (i+1) n))
      have e2 : (G.filter fun x => ¬ bit x i = true) = G.filter fun x => bit x i = false := by
        refine Finset.filter_congr fun x _ => ?_
        simp
      rw [e2] at sp
      have p1 := part true
      have p2 := part false
      rw [e,← sp]
      linarith
    · push Not at c
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) (ih (i+1) (by omega) (by omega) G hG
        fun x hx y hy j hj => ?_)
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (cost_step _ i n)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with g | rfl
        · exact ag x hx y hy j g
        · exact c x hx y hy

open Classical in
/-- Number of low ages before n of the interval (x,x+e]. -/
noncomputable def lows (s e x n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => ¬ Hi s P P x (x+e) i).card

/-- Occurrences agreeing in all phase bits through n, and high at n, have one remaining lifetime. -/
lemma same_loss (S : Unb) (T : Top s) (hx : Bd i x (x+e)) (hy : Bd j y (y+e))
    (h : At (n+1) x (x+e) y) (N : ℕ) (H : Loss s x (x+e) n N) : Loss s y (y+e) n N := by
  have xe : x ≤ x+e := Nat.le_add_right _ _
  obtain ⟨g1,g2⟩ := P_it (r := 1) (j := n) xe (by rwa [Nat.add_comm])
  rw [Nat.add_sub_cancel_left] at g2
  have b1 := whole.bands hx n
  have b2 := whole.bands hy n
  rw [← g2] at b2
  have sh (u v m : ℕ) (hm : n ≤ m) : Hi s P P (P^[n] u) (P^[n] v) (m-n) ↔ Hi s P P u v m := by
    unfold Hi
    rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel hm]
  have l : Life s P P (P^[n] x) (P^[n] (x+e)) (N-n) :=
    ⟨fun m hm => by
      have := (sh x (x+e) (m+n) (by omega)).2 (H.2.1 (m+n) (by omega) (by omega))
      rwa [Nat.add_sub_cancel] at this,fun g => H.2.2 ((sh _ _ N H.1).1 g)⟩
  have l' := life_eq S T whole b1 b2 g1 l
  rw [g2] at l'
  exact ⟨H.1,fun m h1 h2 => (sh _ _ m h1).1 (l'.1 _ (by omega)),fun g => l'.2 ((sh _ _ N H.1).2 g)⟩

/-- **Remaining lifetimes conditioned on past low ages.** F represents distinct remaining
lifetimes at age n among high images of one word with one start parity. -/
theorem count (S : Unb) (T : Top s) (F : Finset ℕ) (bd : ∀ x ∈ F, ∃ i, Bd i x (x+e))
    (word : ∀ x ∈ F, ∀ y ∈ F, seg x (x+e) = seg y (y+e)) (par : ∀ x ∈ F, ∀ y ∈ F, x.bodd = y.bodd)
    (high : ∀ x ∈ F, Hi s P P x (x+e) n)
    (dist : ∀ x ∈ F, ∀ y ∈ F, ∀ N, Loss s x (x+e) n N → Loss s y (y+e) n N → x = y) :
    ∑ x ∈ F, ((1:ℚ)/2)^(lows s e x n) ≤ 1 := by
  classical
  -- agreement of phases before bit i
  have mk {x y i : ℕ} (hx : x ∈ F) (hy : y ∈ F)
      (h : ∀ j < i, (P^[j] x).bodd = (P^[j] y).bodd) : At i x (x+e) y := by
    refine ⟨by rw [Nat.add_sub_cancel_left]; exact word y hy x hx,?_⟩
    unfold phs
    exact List.map_congr_left fun j hj => (h j (List.mem_range.1 hj)).symm
  have eqh {x y i r : ℕ} (hx : x ∈ F) (hy : y ∈ F) (h : At (r+i) x (x+e) y)
      (H : Hi s P P x (x+e) i) : At r (P^[i] x) (P^[i] (x+e)) (P^[i] y) ∧
      EqH s (P^[i] (x+e)-P^[i] x) (P^[i] x) (P^[i] y) := by
    obtain ⟨u,hu⟩ := bd x hx
    obtain ⟨v,hv⟩ := bd y hy
    obtain ⟨g1,g2⟩ := P_it (Nat.le_add_right x e) h
    rw [Nat.add_sub_cancel_left] at g2
    have b1 := whole.bands hu i
    have b2 := whole.bands hv i
    have c := Nat.add_sub_cancel' b1.le
    exact ⟨g1,⟨_,by rw [c]; exact b1⟩,⟨_,by rw [g2]; exact b2⟩,by rw [c]; exact g1.word,
      by rw [c]; exact H⟩
  have eq : ∀ x ∈ F, ∀ y ∈ F, (∀ j ≤ n, (P^[j] x).bodd = (P^[j] y).bodd) → x = y := by
    intro x hx y hy h
    obtain ⟨u,hu⟩ := bd x hx
    obtain ⟨v,hv⟩ := bd y hy
    obtain ⟨N,hN⟩ := loss_exists S T hu n
    exact dist x hx y hy N hN (same_loss S T hu hv (mk hx hy fun j hj => h j (by omega)) N hN)
  rcases line S T with V | V
  · let ch := fun x i => i < n ∧ ¬ Hi s P P x (x+e) i
    have k := kraft (fun x j => (P^[j] x).bodd) ch n F (by
      intro x hx y hy i hi ag ne
      have low : ¬ Hi s P P x (x+e) i := fun H =>
        ne (V _ _ _ (eqh (r := 0) hx hy (by rw [Nat.zero_add]; exact mk hx hy ag) H).2)
      refine ⟨lt_of_le_of_ne hi ?_,low⟩
      rintro rfl
      exact low (high x hx)) eq 0 (Nat.zero_le _) F (Finset.Subset.refl _)
      (fun _ _ _ _ j hj => by omega)
    have e1 (x : ℕ) : cost (ch x) 0 n = lows s e x n := by
      unfold cost lows
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_Ico,Finset.mem_range,ch]
      constructor
      · rintro ⟨-,h1,h2⟩; exact ⟨h1,h2⟩
      · rintro ⟨h1,h2⟩; exact ⟨⟨by omega,by omega⟩,h1,h2⟩
    simpa only [e1] using k
  · let ch := fun x i => 1 ≤ i ∧ ¬ Hi s P P x (x+e) (i-1)
    have k := kraft (fun x j => (P^[j] x).bodd) ch n F (by
      intro x hx y hy i hi ag ne
      rcases i with - | i
      · exact (ne (par x hx y hy)).elim
      refine ⟨by omega,fun H => ne ?_⟩
      rw [Nat.add_sub_cancel] at H
      obtain ⟨g1,g2⟩ := eqh (r := 1) hx hy (by rw [Nat.add_comm]; exact mk hx hy ag) H
      have := V _ _ _ g2 (ag i (Nat.lt_succ_self _))
      rwa [iterate_succ_apply',iterate_succ_apply']) eq 0 (Nat.zero_le _) F (Finset.Subset.refl _)
      (fun _ _ _ _ j hj => by omega)
    have e1 (x : ℕ) : cost (ch x) 0 n = lows s e x n := by
      unfold cost lows
      refine Finset.card_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter,Finset.mem_Ico,Finset.mem_range,ch] at hi ⊢
        exact ⟨by omega,hi.2.2⟩
      · intro i hi
        simp only [Finset.mem_filter,Finset.mem_Ico,Finset.mem_range,ch] at hi ⊢
        exact ⟨by omega,by omega,by rw [Nat.add_sub_cancel]; exact hi.2⟩
      · intro i hi
        simp only [Finset.mem_filter,Finset.mem_Ico,ch] at hi
        omega
      · intro i _
        omega
    simpa only [e1] using k

/-- At most 2^p different remaining lifetimes occur with at most p low ages each. -/
theorem count_pow (S : Unb) (T : Top s) (F : Finset ℕ) (bd : ∀ x ∈ F, ∃ i, Bd i x (x+e))
    (word : ∀ x ∈ F, ∀ y ∈ F, seg x (x+e) = seg y (y+e)) (par : ∀ x ∈ F, ∀ y ∈ F, x.bodd = y.bodd)
    (high : ∀ x ∈ F, Hi s P P x (x+e) n)
    (dist : ∀ x ∈ F, ∀ y ∈ F, ∀ N, Loss s x (x+e) n N → Loss s y (y+e) n N → x = y)
    (few : ∀ x ∈ F, lows s e x n ≤ p) : F.card ≤ 2^p := by
  have h := count S T F bd word par high dist
  have l : ∑ _x ∈ F, ((1:ℚ)/2)^p ≤ ∑ x ∈ F, ((1:ℚ)/2)^(lows s e x n) :=
    Finset.sum_le_sum fun x hx => pow_le_pow_of_le_one (by norm_num) (by norm_num) (few x hx)
  have l := l.trans h
  rw [Finset.sum_const,nsmul_eq_mul,one_div,inv_pow] at l
  have pos : (0:ℚ) < 2^p := by positivity
  have := mul_le_mul_of_nonneg_right l pos.le
  rw [mul_assoc,inv_mul_cancel₀ pos.ne',mul_one,one_mul] at this
  exact_mod_cast this

end Kol.Rp
