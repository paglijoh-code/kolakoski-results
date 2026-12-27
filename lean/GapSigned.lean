import GapFlanks
import GapLocal
import StrongRows
import EndFour

/-! signed-gaps: the theorem of the note, for both kinds of supply. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
open Finset Filter
variable {a b c d x y z r q n m N M B K L t i j s u v : ℕ} {S : ℕ → ℕ → Prop}

/-- The bands of cut 3 overlap by a growing amount. -/
lemma bands (h : Strong 3 3) (t : ℕ) : Strong (left^[t+1] 3) (right^[t+1] 3) ∧
    4 ≤ left^[t+1] 3 ∧ left^[t+2] 3+2*t+1 ≤ right^[t+1] 3 := by
  induction t with
  | zero =>
    refine ⟨Strong.pad h (by decide) le_rfl,by decide,by decide⟩
  | succ t ih =>
    obtain ⟨s,f,g⟩ := ih
    have e : left (left^[t+1] 3) = left^[t+2] 3 := (Function.iterate_succ_apply' _ _ _).symm
    have e' : left (left^[t+2] 3) = left^[t+3] 3 := (Function.iterate_succ_apply' _ _ _).symm
    have e'' : right (right^[t+1] 3) = right^[t+2] 3 := (Function.iterate_succ_apply' _ _ _).symm
    have l := left_grows (show 3 ≤ left^[t+1] 3 by omega)
    rw [show t+1+1 = t+2 by omega,show t+1+2 = t+3 by omega]
    refine ⟨by rw [← e,← e'']; exact s.pad (by omega) (by omega),by omega,?_⟩
    have p := SQ.P_add_ge (show left^[t+2] 3 ≤ right^[t+1] 3 by omega)
    have q := le_P (left^[t+2] 3)
    rw [← e',← e'']
    generalize left^[t+2] 3 = v at *
    generalize right^[t+1] 3 = w at *
    unfold left right
    omega

/-- If cut 3 has supply then every late interval of bounded width is strong. -/
theorem all_late (h : Supply 3 3) (L : ℕ) : ∃ Z, ∀ a b, Z ≤ a → a ≤ b → b ≤ a+L →
    Strong a b := by
  have h : Strong 3 3 := forwardThree.mp h
  refine ⟨left^[L+1] 3,fun a b l ab bL => ?_⟩
  have ex : ∃ n, a < left^[L+1+n] 3 := ⟨a,by have := left_iter_ge (le_refl 3) (L+1+a); omega⟩
  have m := Nat.find_spec ex
  have pos : 0 < Nat.find ex := by
    by_contra! w
    rw [Nat.le_zero.mp w] at m
    exact (not_le.mpr m) l
  obtain ⟨n,hn⟩ : ∃ n, Nat.find ex = n+1 := ⟨Nat.find ex-1,by omega⟩
  rw [hn] at m
  have lo : left^[L+1+n] 3 ≤ a := not_lt.mp (Nat.find_min ex (by omega))
  obtain ⟨s,_,g⟩ := bands h (L+n)
  rw [show L+n+1 = L+1+n by omega] at s g
  rw [show L+n+2 = L+1+(n+1) by omega] at g
  exact s.sub lo ab (by omega)

/-! Conclusion 1. -/

theorem cube (up : ∀ a b, a ≤ b → Strong a b → S a b) (H : ¬ Supply 3 3 → Sup S)
    (R : Rows S B) : ∃ N, ∀ x ≥ N, S (P^[3] x) (P^[3] x) := by
  by_cases A : Supply 3 3
  · obtain ⟨Z,h⟩ := all_late A 0
    refine ⟨Z,fun x hx => up _ _ le_rfl (h _ _ ?_ le_rfl le_rfl)⟩
    exact hx.le.trans ((le_P x).trans ((le_P _).trans (le_P _)))
  · obtain ⟨M,G⟩ := good A (H A) R
    exact third_sum (H A) G

theorem orbits (up : ∀ a b, a ≤ b → Strong a b → S a b) (H : ¬ Supply 3 3 → Sup S)
    (R : Rows S B) (hx : 2 ≤ x) : ∃ I, ∀ i ≥ I, S (P^[i] x) (P^[i] x) := by
  obtain ⟨N,hN⟩ := cube up H R
  have far (t : ℕ) : x+t ≤ P^[t] x := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have := PR.P_gt (show 2 ≤ P^[t] x by omega)
      omega
  refine ⟨N+3,fun i hi => ?_⟩
  have := hN (P^[i-3] x) (by have := far (i-3); omega)
  rwa [← Function.iterate_add_apply,show 3+(i-3) = i by omega] at this

lemma left_two_le (hx : 2 ≤ x) (t : ℕ) : 2 ≤ left^[t] x := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := PR.P_gt ih
    show 2 ≤ P (left^[t] x)-1
    omega

/-- Every iterated pad of a strong interval is strong. -/
theorem strong_pads (ha : 2 ≤ a) (ab : a ≤ b) (h : Strong a b) (t : ℕ) :
    Strong (left^[t] a) (right^[t] b) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.pad (by have := left_two_le ha t; omega) (pads_le ab t)

/-- A cut supplied elsewhere is supplied at a cut beyond the first two. -/
lemma away_start (hx : 2 ≤ x) (h : Other x x) (r : ℕ) : ∃ c ≥ 2, c ≠ x ∧ At r x x c := by
  by_contra! no
  obtain ⟨R,hR⟩ := settle x 1
  obtain ⟨c,ne,p⟩ := h (r+R)
  have c1 : c ≤ 1 := by
    by_contra! w
    exact no c w ne (p.weaken (by omega))
  have e := hR c c1 (p.weaken (by omega)).bits
  have f : ceq (P x) x := by
    have g := ceq_P e
    have fix : P c = c := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp c1 with rfl | rfl <;> decide
    rw [fix] at g
    exact fun i => (g i).symm.trans (e i)
  have gt := PR.P_gt hx
  exact no (P x) (by omega) (by omega) (full_iff.mpr f r)

lemma pads_at (ha : 2 ≤ a) (ab : a ≤ b) (hc : 2 ≤ c) (t : ℕ) : ∀ r, At (r+t) a b c →
    At r (left^[t] a) (right^[t] b) (left^[t] c) := by
  induction t with
  | zero => exact fun r h => h
  | succ t ih =>
    intro r h
    simp only [Function.iterate_succ_apply']
    have p := left_two_le ha t
    have q := left_two_le hc t
    exact pad_at (by omega) (pads_le ab t) (by omega)
      (ih (r+1) (by rwa [show r+1+t = r+(t+1) by omega]))

lemma left_ne (ha : 2 ≤ a) (hc : 2 ≤ c) (ne : c ≠ a) (t : ℕ) : left^[t] c ≠ left^[t] a := by
  induction t with
  | zero => exact ne
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have p := left_two_le ha t
    have q := left_two_le hc t
    exact fun e => ih (left_inj (by omega) (by omega) e)

/-- Every iterated pad of a cut supplied elsewhere is supplied elsewhere. -/
theorem other_pads (hx : 2 ≤ x) (h : Other x x) (t : ℕ) :
    Other (left^[t] x) (right^[t] x) := fun r => by
  obtain ⟨c,c2,ne,p⟩ := away_start hx h (r+t)
  exact ⟨left^[t] c,left_ne hx c2 ne t,pads_at hx le_rfl c2 t r p⟩

/-! Conclusion 2. -/

/-- At least one of the two sites after the right orbits is eventually supplied. -/
theorem right_flank (up : ∀ a b, a ≤ b → Strong a b → S a b) (H : ¬ Supply 3 3 → Sup S)
    (R : Rows S B) (hb : 3 ≤ b) (hc : 3 ≤ c) (h : ceq b c) (ne : k b ≠ k c) :
    ∃ d, (d = b ∨ d = c) ∧ ∃ I, ∀ i ≥ I, S (right^[i] d) (right^[i] d+1) := by
  by_cases A : Supply 3 3
  · obtain ⟨Z,g⟩ := all_late A 1
    refine ⟨b,Or.inl rfl,Z,fun i hi => up _ _ (Nat.le_succ _) (g _ _ ?_ (Nat.le_succ _) le_rfl)⟩
    have := right_far' b i
    omega
  · obtain ⟨M,G⟩ := good A (H A) R
    exact flank_right A (H A) G hb hc h ne

theorem left_flank (up : ∀ a b, a ≤ b → Strong a b → S a b) (H : ¬ Supply 3 3 → Sup S)
    (R : Rows S B) (hb : 3 ≤ b) (hc : 3 ≤ c) (h : ceq b c) (ne : k (b-1) ≠ k (c-1)) :
    ∃ d, (d = b ∨ d = c) ∧ ∃ I, ∀ i ≥ I, S (left^[i] d-1) (left^[i] d) := by
  by_cases A : Supply 3 3
  · obtain ⟨Z,g⟩ := all_late A 1
    refine ⟨b,Or.inl rfl,Z+1,fun i hi => up _ _ (Nat.sub_le _ _)
      (g _ _ ?_ (Nat.sub_le _ _) (by omega))⟩
    have := left_iter_ge hb i
    omega
  · obtain ⟨M,G⟩ := good A (H A) R
    exact flank_left A (H A) G hb hc h ne

/-! Conclusion 3. -/

theorem local_strong (R : Rows Strong B) (L : ℕ) :
    ∃ Z, ∀ a b, Z ≤ a → a ≤ b → b ≤ a+L → (∀ r, ∃ c, At r a b c ∧ Differ L a b c) →
      Strong a b := by
  by_cases A : Supply 3 3
  · obtain ⟨Z,g⟩ := all_late A L
    exact ⟨Z,fun a b l ab w _ => g a b l ab w⟩
  · exact local_test A R L

/-- One exact match with a different neighbour suffices. -/
theorem local_exact (R : Rows Strong B) (L : ℕ) :
    ∃ Z, ∀ a b c, Z ≤ a → a ≤ b → b ≤ a+L → Full a b c → Differ L a b c → Strong a b := by
  obtain ⟨Z,g⟩ := local_strong R L
  exact ⟨Z,fun a b c l ab w f d => g a b l ab w fun r => ⟨c,f r,d⟩⟩

/-- The three conclusions for one kind of supply. -/
structure Conclusions (S : ℕ → ℕ → Prop) : Prop where
  cube : ∃ N, ∀ x ≥ N, S (P^[3] x) (P^[3] x)
  orbits : ∀ x ≥ 2, ∃ I, ∀ i ≥ I, S (P^[i] x) (P^[i] x)
  pads : ∀ x ≥ 2, S x x → ∀ t, S (left^[t] x) (right^[t] x)
  after : ∀ b c, 3 ≤ b → 3 ≤ c → ceq b c → k b ≠ k c → ∃ d, (d = b ∨ d = c) ∧
    ∃ I, ∀ i ≥ I, S (right^[i] d) (right^[i] d+1) ∧ ∀ r, ∃ y, y ≠ right^[i] b ∧
      y ≠ right^[i] c ∧ At r (right^[i] d) (right^[i] d+1) y
  before : ∀ b c, 3 ≤ b → 3 ≤ c → ceq b c → k (b-1) ≠ k (c-1) → ∃ d, (d = b ∨ d = c) ∧
    ∃ I, ∀ i ≥ I, S (left^[i] d-1) (left^[i] d) ∧ ∀ r, ∃ y, y ≠ left^[i] b-1 ∧
      y ≠ left^[i] c-1 ∧ At r (left^[i] d-1) (left^[i] d) y

theorem conclusions (up : ∀ a b, a ≤ b → Strong a b → S a b)
    (o : ∀ a b, a ≤ b → S a b → Other a b) (H : ¬ Supply 3 3 → Sup S)
    (p : ∀ x ≥ 2, S x x → ∀ t, S (left^[t] x) (right^[t] x)) (R : Rows S B) :
    Conclusions S where
  cube := cube up H R
  orbits _ hx := orbits up H R hx
  pads := p
  after b c hb hc h ne := by
    obtain ⟨d,e,I,g⟩ := right_flank up H R hb hc h ne
    exact ⟨d,e,I,fun i hi => ⟨g i hi,away_right o h ne e (g i hi)⟩⟩
  before b c hb hc h ne := by
    obtain ⟨d,e,I,g⟩ := left_flank up H R hb hc h ne
    exact ⟨d,e,I,fun i hi => ⟨g i hi,away_left o hb hc h ne e (g i hi)⟩⟩

theorem strong_conclusions (R : Rows Strong B) : Conclusions Strong :=
  conclusions (fun _ _ _ h => h) (fun _ _ ab h => strong_other ab h) (fun _ => sup_strong)
    (fun _ hx h t => strong_pads hx le_rfl h t) R

theorem other_conclusions (R : Rows Other B) : Conclusions Other :=
  conclusions (fun _ _ ab h => strong_other ab h) (fun _ _ _ h => h) sup_other
    (fun _ hx h t => other_pads hx h t) R

/-- The theorem of the note under the count hypotheses. -/
theorem signed_gaps_strong {L : NNReal}
    (h : liminf (fun n : ℕ => (F n : ENNReal)/n) atTop = L) :
    Conclusions Strong ∧ ∀ W, ∃ Z, ∀ a b, Z ≤ a → a ≤ b → b ≤ a+W →
      (∀ r, ∃ c, At r a b c ∧ Differ W a b c) → Strong a b := by
  obtain ⟨B,R⟩ := strong_rows h
  exact ⟨strong_conclusions R,local_strong R⟩

theorem signed_gaps_other {L : NNReal}
    (h : liminf (fun n : ℕ => (U n : ENNReal)/n) atTop = L) : Conclusions Other := by
  obtain ⟨B,R⟩ := other_rows h
  exact other_conclusions R

#print axioms local_exact
#print axioms strong_conclusions
#print axioms other_conclusions
#print axioms signed_gaps_strong
#print axioms signed_gaps_other
end Kol.Pairs
