import EndBase

/-! Marked copies on either side of the original, compared by absolute cuts. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c x y z r q n m N : ℕ}

/-- The word of [a,b] and the first r bits at a recur at cut c, on either side or at a. -/
structure At (r a b c : ℕ) : Prop where
  word : seg c (c+(b-a)) = seg a b
  bits : phs r c = phs r a

def Full (a b c : ℕ) := ∀ r, At r a b c
/-- Supply from a different cut on either side. -/
def Other (a b : ℕ) := ∀ r, ∃ c ≠ a, At r a b c
def Weak (a b : ℕ) := Other a b ∧ ¬ Strong a b

lemma At.weaken (h : At r a b c) (le : q ≤ r) : At q a b c :=
  ⟨h.word,truncBits le h.bits⟩

lemma At.sub (h : At r a b c) (lo : a ≤ x) (xz : x ≤ z) (hi : z ≤ b) :
    At r x z (c+(x-a)) := by
  have e : seg a (a+(b-a)) = seg c (c+(b-a)) := by
    rw [h.word,show a+(b-a) = b by omega]
  have w := seg_sub e lo (show x+(z-x) ≤ a+(b-a) by omega)
  have t := transport e h.bits.symm (show x-a ≤ b-a by omega)
  rw [show a+(x-a) = x by omega] at t
  rw [show x+(z-x) = z by omega,show x-a+c = c+(x-a) by omega] at w
  exact ⟨w.symm,t.symm⟩

lemma At.letter (h : At r a b c) (lo : a ≤ x) (hi : x < b) : k (c+(x-a)) = k x := by
  have e := (h.sub lo (Nat.le_succ x) hi).word
  rw [show x+1-x = 1 by omega,seg_single,seg_single] at e
  exact (List.cons.inj e).1

lemma At.right (h : At r a b c) (ab : a ≤ b) (e : k (c+(b-a)) = k b) : At r a (b+1) c := by
  refine ⟨?_,h.bits⟩
  rw [show c+(b+1-a) = c+(b-a)+1 by omega,seg_snoc (by omega),seg_snoc ab,h.word,e]

lemma At.left (h : At r a b c) (ha : 1 ≤ a) (hc : 1 ≤ c) (ab : a ≤ b)
    (e : k (c-1) = k (a-1)) : At r (a-1) b (c-1) := by
  constructor
  · rw [show c-1+(b-(a-1)) = c+(b-a) by omega,seg_cons (show c-1 < c+(b-a) by omega),
      seg_cons (show a-1 < b by omega),Nat.sub_add_cancel ha,Nat.sub_add_cancel hc,h.word,e]
  · apply (Dek.phs_step_iff e).mp
    rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hc,h.bits]

lemma At.trans (h : At r a b c) (g : At r c (c+(b-a)) y) : At r a b y := by
  refine ⟨?_,g.bits.trans h.bits⟩
  have w := g.word
  rwa [show c+(b-a)-c = b-a by omega,h.word] at w

lemma At.symm (ab : a ≤ b) (h : At r a b c) : At r c (c+(b-a)) a := by
  refine ⟨?_,h.bits.symm⟩
  rw [show c+(b-a)-c = b-a by omega,show a+(b-a) = b by omega,h.word]

lemma shift_at (ab : a ≤ b) (d : ℕ) (pos : 0 < d) : Shift r a b d ↔ At r a b (a+d) := by
  constructor
  · intro h
    exact ⟨by rw [show a+d+(b-a) = b+d by omega,h.eq],h.bits.symm⟩
  · intro h
    refine ⟨pos,?_,h.bits.symm⟩
    rw [← h.word,show a+d+(b-a) = b+d by omega]

lemma At.shift (ab : a ≤ b) (h : At r a b c) (l : a < c) : Shift r a b (c-a) :=
  (shift_at ab _ (by omega)).mpr (by rwa [Nat.add_sub_of_le l.le])

lemma pad_at (ha : 1 ≤ a) (ab : a ≤ b) (hc : 1 ≤ c) (h : At (r+1) a b c) :
    At r (left a) (right b) (left c) := by
  have m : Match false (r+1) a b c (c+(b-a)) := ⟨h.word,h.bits⟩
  have p := m.pad ha ab hc (by omega)
  have w : seg (left c) (right (c+(b-a))) = seg (left a) (right b) := p.word
  have len := congrArg List.length w
  rw [length_seg,length_seg] at len
  have u := P_mono ab
  have v := P_mono (show c ≤ c+(b-a) by omega)
  refine ⟨?_,p.hist⟩
  rw [← w]
  congr 1
  unfold left right at *
  omega

lemma unpad_at (ha : 1 ≤ a) (ab : a ≤ b) (h : At r (left a) (right b) y) :
    ∃ c, 1 ≤ c ∧ left c = y ∧ At (r+1) a b c := by
  have m : Match false r (left a) (right b) y (y+(right b-left a)) := ⟨h.word,h.bits⟩
  obtain ⟨c,e,hc,ce,l,_,p⟩ := descend_one m ha ab (by omega)
  have w : seg c e = seg a b := p.word
  have len := congrArg List.length w
  rw [length_seg,length_seg] at len
  exact ⟨c,hc,l,⟨by rw [← w]; congr 1; omega,p.hist⟩⟩

lemma left_inj (ha : 1 ≤ a) (hc : 1 ≤ c) (h : left a = left c) : a = c := by
  have := le_P a
  have := le_P c
  exact P_strictMono.injective (by unfold left at h; omega)

/-! Cuts at most three. -/

lemma padR (ab : a ≤ b) (s : Shift (q+1) a b n) :
    ∃ e, Shift q (P a) (right b) e ∧ P a+e = P (a+n) := by
  have pos := s.pos
  have bit := s.bits
  rw [phs_succ,phs_succ,List.cons.injEq] at bit
  have w : seg (P a) (P b) = seg (P (a+n)) (P (b+n)) := by
    rw [← E_seg ab,← E_seg (show a+n ≤ b+n by omega),bit.1,s.eq]
  have len := congrArg List.length w
  rw [length_seg,length_seg] at len
  have u := P_mono ab
  have v := P_mono (show a+n ≤ b+n by omega)
  have g := P_lt_iff.mpr (show a < a+n by omega)
  have ends : b.bodd = (b+n).bodd := by
    rw [← bodd_sub ab,← bodd_sub (show a+n ≤ b+n by omega),bit.1,
      show b+n-(a+n) = b-a by omega]
  refine ⟨P (a+n)-P a,⟨by omega,?_,?_⟩,by omega⟩
  · unfold right
    rw [show P b+1+(P (a+n)-P a) = P (b+n)+1 by omega,show P a+(P (a+n)-P a) = P (a+n) by omega,
      seg_snoc u,seg_snoc v,w,k_P,k_P,ends]
  · rw [show P a+(P (a+n)-P a) = P (a+n) by omega,bit.2]

lemma rays (fix : P y = y) (lt : y < x) (h : ceq y x) (i q : ℕ) :
    ∃ d, Shift q y (right^[i] y) d := by
  induction i generalizing q with
  | zero =>
    exact ⟨x-y,by omega,by simp [seg_self],by rw [Nat.add_sub_of_le lt.le]; exact ceq_col h q⟩
  | succ i ih =>
    obtain ⟨d,s⟩ := ih (q+1)
    have l : y ≤ right^[i] y := by
      clear ih s
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        have := le_P (right^[i] y)
        unfold right at *; omega
    obtain ⟨e,t,_⟩ := padR l s
    rw [fix] at t
    rw [Function.iterate_succ_apply']
    exact ⟨e,t⟩

lemma right_far (y i : ℕ) : i ≤ right^[i] y := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := le_P (right^[i] y)
    unfold right at *; omega

/-- A long enough word with a later copy contains a deep pad of cut 3. -/
lemma three_of_long (y : ℕ) (h : ∀ M, ∃ b ≥ M, ∃ d, Shift 0 y b d) : Supply 3 3 := by
  intro r
  obtain ⟨b,hb,d,s⟩ := h (right^[r+y] 3)
  have l : y ≤ left^[r+y] 3 := by have := grows (le_refl 3) (r+y); omega
  obtain ⟨e,t,_⟩ := pull (le_refl 3) (le_refl 3) (s.inner l (iter_order le_rfl _) hb)
  exact Copy.weaken ⟨e,t⟩ (by omega)

lemma ceq_P (h : ceq x y) : ceq (P x) (P y) := fun i => by
  simpa only [← Function.iterate_succ_apply] using h (i+1)

lemma settle (x M : ℕ) : ∃ R, ∀ c ≤ M, phs R c = phs R x → ceq c x := by
  induction M with
  | zero =>
    by_cases h : ceq 0 x
    · exact ⟨0,fun c hc _ => by rwa [show c = 0 by omega]⟩
    rw [all_bits] at h
    push Not at h
    obtain ⟨R,h⟩ := h
    exact ⟨R,fun c hc e => (h (by rwa [show c = 0 by omega] at e)).elim⟩
  | succ M ih =>
    obtain ⟨R,h⟩ := ih
    by_cases g : ceq (M+1) x
    · refine ⟨R,fun c hc e => ?_⟩
      rcases Nat.lt_or_ge M c with l | l
      · rwa [show c = M+1 by omega]
      exact h c l e
    rw [all_bits] at g
    push Not at g
    obtain ⟨S,g⟩ := g
    refine ⟨R+S,fun c hc e => ?_⟩
    rcases Nat.lt_or_ge M c with l | l
    · rw [show c = M+1 by omega] at e
      exact (g (truncBits (Nat.le_add_left S R) e)).elim
    exact h c l (truncBits (Nat.le_add_right R S) e)

variable (A : ¬ Supply 3 3)
include A

lemma not_three (l : 3 < x) : ¬ ceq 3 x := fun h =>
  A fun r => ⟨x-3,by omega,by simp [seg_self],by rw [Nat.add_sub_of_le l.le]; exact ceq_col h r⟩

theorem early (hx : 4 ≤ x) (hy : y ≤ 3) : ¬ ceq y x := by
  intro h
  have far (y : ℕ) (fix : P y = y) (lt : y < x) (h : ceq y x) : False := by
    apply A
    apply three_of_long y
    intro M
    exact ⟨right^[M] y,right_far y M,rays fix lt h M 0⟩
  interval_cases y
  · exact far 0 (by decide) (by omega) h
  · exact far 1 (by decide) (by omega) h
  · have t := ceq_P h
    rw [show P 2 = 3 by decide] at t
    exact not_three A (by have := le_P x; omega) t
  · exact not_three A hx h

/-- One precision excludes all four initial cuts. -/
theorem early_cut (hx : 4 ≤ x) : ∃ R, ∀ c, phs R c = phs R x → 4 ≤ c := by
  obtain ⟨R,h⟩ := settle x 3
  refine ⟨R,fun c e => ?_⟩
  by_contra! l
  exact early A hx (by omega) (h c (by omega) e)

lemma Full.late (hx : 4 ≤ a) (h : Full a b c) : 4 ≤ c := by
  obtain ⟨R,e⟩ := early_cut A hx
  exact e c (h R).bits

theorem lengths (a : ℕ) (_ha : 4 ≤ a) : ∃ B, ∀ b ≥ a, Other a b → b ≤ B := by
  by_contra! bad
  apply A
  intro r
  let j := r+a
  have low := grows (le_refl 3) j
  have ord := iter_order (le_refl 3) j
  obtain ⟨b,ab,s,hb⟩ := bad (a+right^[j] 3)
  obtain ⟨c,ne,t⟩ := s 0
  have go {u v d : ℕ} (p : Shift 0 u v d) (l : u ≤ left^[j] 3) (h : right^[j] 3 ≤ v) :
      Copy r 3 3 := by
    obtain ⟨e,t,_⟩ := pull (le_refl 3) (le_refl 3) (p.inner l ord h)
    exact Copy.weaken ⟨e,t⟩ (by unfold j; omega)
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · have p := t.symm ab
    exact go (p.shift (by omega) l) (by omega) (by omega)
  · exact go (t.shift ab l) (by omega) (by omega)

theorem lengths_upto (M : ℕ) : ∃ B, ∀ a, 4 ≤ a → a ≤ M → ∀ b ≥ a, Other a b → b ≤ B := by
  induction M with
  | zero => exact ⟨0,fun a h g => by omega⟩
  | succ M ih =>
    obtain ⟨B,h⟩ := ih
    by_cases l : 4 ≤ M+1
    · obtain ⟨C,g⟩ := lengths A (M+1) l
      refine ⟨B+C,fun a ha hm b ab s => ?_⟩
      by_cases e : a = M+1
      · subst e; have := g b ab s; omega
      have := h a ha (by omega) b ab s
      omega
    exact ⟨0,fun a h g => by omega⟩

omit A

lemma strong_at (ab : a ≤ b) (h : Full a b c) (s : Strong c (c+(b-a))) : Strong a b := by
  intro q N
  obtain ⟨d,hd,t⟩ := s q (N+a+1)
  have p := (h q).trans ((shift_at (by omega) d t.pos).mp t)
  exact ⟨c+d-a,by omega,p.shift ab (by omega)⟩

theorem finite_full (ab : a ≤ b) (h : ¬ Strong a b) :
    ∃ R M, ∀ c, At R a b c → c ≤ M ∧ Full a b c := by
  unfold Strong Late at h
  push Not at h
  obtain ⟨q,N,h⟩ := h
  obtain ⟨R,t⟩ := settle a (a+N)
  refine ⟨q+R,a+N,fun c p => ?_⟩
  have small : c ≤ a+N := by
    by_contra! l
    exact h (c-a) (by omega) ((p.weaken (by omega)).shift ab (by omega))
  exact ⟨small,fun r => ⟨p.word,ceq_col (t c small (truncBits (by omega) p.bits)) r⟩⟩

/-- A distinct full match supplies both intervals. -/
lemma Full.other (ne : c ≠ a) (h : Full a b c) : Other a b := fun r => ⟨c,ne,h r⟩

lemma Full.symm (ab : a ≤ b) (h : Full a b c) : Full c (c+(b-a)) a := fun r => (h r).symm ab
lemma Full.trans (h : Full a b c) (g : Full c (c+(b-a)) y) : Full a b y :=
  fun r => (h r).trans (g r)

#print axioms early
#print axioms lengths
#print axioms finite_full
end Kol.Pairs
